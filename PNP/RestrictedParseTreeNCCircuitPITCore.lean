/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.AJMRSparseAndPlusMinusRegularNCPIT
import PNP.RazShpilkaDeterministicNCPIT
import PNP.ROABPAndEvalDimensionCore
import PNP.IdealProofSystemAndValiant
/-!
# Restricted Parse-Tree Non-Commutative Circuits, Lower Bounds, and Deterministic PIT

This module formalizes the structural theory, unconditional lower bounds, strict hierarchy
separations, and deterministic polynomial/quasipolynomial identity testing algorithms for
non-commutative algebraic circuits with restricted parse trees, following Lagarde, Limaye, and
Srinivasan (*MFCS '17*, `doi:10.4230/LIPIcs.MFCS.2017.41`; *Computational Complexity* 28:1–47,
2019, `doi:10.1007/s00037-018-0171-9`):

1. **Parse Shapes, Centroid Balancing, and Interval Split Rank (`Section 1`):**
   - Defines binary parse-tree shapes `ParseShape` and one-hole tree contexts `ShapeCtxt`,
     proving weighted centroid balancing (`parseShape_weighted_balanced_subtree`) and unweighted
     `1/3`-`2/3` balancing (`parseShape_balanced_subtree`).
   - Defines `intervalSplitMat f d a m` and proves subadditivity of interval-cut matrix rank
     (`intervalSplitMat_rank_finset_sum_le`), feeding the `UPT` and `k-RPT` cut-rank bounds.
2. **`ParseNCCircuit`, `UPT`, `2-RPT`, Exponential LBs, & `HomogNCABP ⊊ UPT ⊊ 2-RPT` (`Section 2`):**
   - Formalizes `ParseNCCircuit F n`, per-shape decomposition `evalGate_eq_sum_parseSet`,
     Unambiguous Parse-Tree circuits (`IsUPT`), and `k`-Restricted Parse-Tree circuits (`IsKRPT k`).
   - Proves the `C.size` interval-cut rank bound `evalShapeGate_intervalSplitMat_rank_le` and
     derives unconditional `2 ^ (n / 3)` `UPT` lower bounds for `ncPerm` and `ncDet` over every
     field `F`, plus the strict exponential hierarchy `HomogNCABP ⊊ UPT ⊊ 2-RPT`.
3. **Multi-Tree `k`-RPT Lower Bounds & `n^{Ω(log d)}` `VNP` Separation (`Section 3`):**
   - Proves common multi-tree balanced separation `krpt_common_balanced_split` across arbitrary `k`
     parse shapes and derives `2 ^ (n / 3 ^ k) ≤ k * C.size` for `ncPerm` and `ncDet`.
   - Introduces the `VNP` family `coloredPermFamily` / `ncColoredPerm`, proves
     `coloredPermFamily_in_vnp` unconditionally over every `[CommRing R]`, and establishes an
     `n^{Ω(log d)}` lower bound (`krpt_vnp_n_pow_log_d_separation`) separating `VNP` from
     `k`-RPT NC circuits.
4. **Deterministic `P`-Time White-Box `UPT-PIT` & Concrete Witnesses (`Section 4`):**
   - Proves heterogeneous non-commutative tensor independence `homog_linIndep_mul_prod_het`.
   - Computes canonical DAG shape classes (`stripToGen`, `sameShape`, `uptCls`) without
     materializing exponential parse trees and implements polynomial-time white-box
     `uptWhiteBoxPIT` with exact soundness/completeness (`uptWhiteBoxPIT_iff_evalOut_eq_zero`)
     and polynomial op-count bound `uptWhiteBoxPIT_opCount_bound` (`≤ 4 s^2 + 6 s^3 n + 7 s^5`,
     independent of degree `d`) over every `[Field F] [DecidableEq F]`.
   - Verifies concrete kernel-checked `decide` witnesses over `ZMod 2` and `ZMod 3`
     (`uptWhiteBoxPIT_concrete_witnesses`) and packages the module in
     `lls19_parse_tree_nc_circuit_capstone`.

## Credits and Prior Formalizations

This formalization builds directly on `PNP.HWYNCStructureAndTensorDecompCore` and
`PNP.AJMRSparseAndPlusMinusRegularNCPIT`, and gratefully credits prior Lean 4 interval
decomposition and non-commutative ABP hitting-set infrastructure in
`https://github.com/cslib-community/cslib-frontier/commit/14a426c5` (`#11728`
`IntervalDecomposition.lean`, `#11743` `HittingSet/NoncommABP.lean`).
-/

set_option autoImplicit false

namespace PNP.RestrictedParseTreeNCCircuitPITCore
open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.AJMRSparseAndPlusMinusRegularNCPIT
open PNP.RazShpilkaDeterministicNCPIT
open PNP.ROABPAndEvalDimension
open PNP.IdealProofSystem

/-! ## Section 1: `ParseShape`, `ShapeCtxt`, Centroid Balancing, & Interval Split Rank -/
/-- Binary parse-tree skeleton capturing parenthesization of non-associative products without
storing variable labels at the leaves. -/
inductive ParseShape : Type where
  | leaf : ParseShape
  | node : ParseShape → ParseShape → ParseShape
  deriving DecidableEq, Repr
/-- Number of leaves (syntactic homogeneous degree) of a `ParseShape`. -/
def ParseShape.deg : ParseShape → Nat
  | .leaf => 1
  | .node l r => l.deg + r.deg
/-- Every `ParseShape` has degree at least `1`. -/
theorem ParseShape.one_le_deg : ∀ T : ParseShape, 1 ≤ T.deg
  | .leaf => Nat.le_refl 1
  | .node l r => by
      have hl := l.one_le_deg
      simp only [ParseShape.deg]
      omega
/-- One-hole context inside a binary `ParseShape` tree. -/
inductive ShapeCtxt : Type where
  | hole : ShapeCtxt
  | inLeft : ShapeCtxt → ParseShape → ShapeCtxt
  | inRight : ParseShape → ShapeCtxt → ShapeCtxt
  deriving DecidableEq, Repr
/-- Plug a subtree `S` into a one-hole `ShapeCtxt`. -/
def ShapeCtxt.plug (S : ParseShape) : ShapeCtxt → ParseShape
  | .hole => S
  | .inLeft c r => c.plug (.node S r)
  | .inRight l c => c.plug (.node l S)
/-- Total leaf count strictly to the left of the hole of `c : ShapeCtxt`. -/
def ShapeCtxt.leftDeg : ShapeCtxt → Nat
  | .hole => 0
  | .inLeft c _ => c.leftDeg
  | .inRight l c => c.leftDeg + l.deg
/-- Total leaf count strictly to the right of the hole of `c : ShapeCtxt`. -/
def ShapeCtxt.rightDeg : ShapeCtxt → Nat
  | .hole => 0
  | .inLeft c r => r.deg + c.rightDeg
  | .inRight _ c => c.rightDeg
/-- Plugging preserves additive leaf counts: `(c.plug S).deg = c.leftDeg + S.deg + c.rightDeg`. -/
theorem ShapeCtxt.plug_deg (S : ParseShape) (c : ShapeCtxt) :
    (c.plug S).deg = c.leftDeg + S.deg + c.rightDeg := by
  induction c generalizing S with
  | hole => simp [ShapeCtxt.plug, ShapeCtxt.leftDeg, ShapeCtxt.rightDeg]
  | inLeft c r ih =>
      simp only [ShapeCtxt.plug, ShapeCtxt.leftDeg, ShapeCtxt.rightDeg, ih, ParseShape.deg]
      ring
  | inRight l c ih =>
      simp only [ShapeCtxt.plug, ShapeCtxt.leftDeg, ShapeCtxt.rightDeg, ih, ParseShape.deg]
      ring
/-- Plugging into a fixed context `c` is injective on the plugged subtree. -/
theorem ShapeCtxt.plug_inj_right (c : ShapeCtxt) {S₁ S₂ : ParseShape}
    (h : c.plug S₁ = c.plug S₂) : S₁ = S₂ := by
  induction c generalizing S₁ S₂ with
  | hole => exact h
  | inLeft c r ih => exact (ParseShape.node.inj (ih h)).1
  | inRight l c ih => exact (ParseShape.node.inj (ih h)).2
/-- Leaf-position weight of subtree `S` placed at leaf offset `off` relative to active subset
`U : Finset Nat`. -/
def shapeWt (U : Finset Nat) (off : Nat) : ParseShape → Nat
  | .leaf => if off ∈ U then 1 else 0
  | .node l r => shapeWt U off l + shapeWt U (off + l.deg) r
/-- `shapeWt` at `U = Finset.range T.deg` from offset `0` recovers `T.deg`. -/
theorem shapeWt_range_self (U : Finset Nat) :
    ∀ (S : ParseShape) (off : Nat),
      (∀ i, off ≤ i → i < off + S.deg → i ∈ U) →
      shapeWt U off S = S.deg
  | .leaf, off, hU => by
      simp only [shapeWt, ParseShape.deg]
      have hmem : off ∈ U := hU off (le_refl _) (by simp [ParseShape.deg])
      simp [hmem]
  | .node l r, off, hU => by
      simp only [shapeWt, ParseShape.deg]
      have hd : (ParseShape.node l r).deg = l.deg + r.deg := rfl
      rw [shapeWt_range_self U l off (fun i hi1 hi2 => hU i hi1 (by rw [hd]; omega)),
        shapeWt_range_self U r (off + l.deg) (fun i hi1 hi2 => hU i (by omega) (by rw [hd]; omega))]
/-- Total weight `shapeWt U 0 T` never exceeds `T.deg`. -/
theorem shapeWt_le_deg (U : Finset Nat) :
    ∀ (S : ParseShape) (off : Nat), shapeWt U off S ≤ S.deg
  | .leaf, off => by
      simp only [shapeWt, ParseShape.deg]
      split_ifs <;> omega
  | .node l r, off => by
      simp only [shapeWt, ParseShape.deg]
      exact Nat.add_le_add (shapeWt_le_deg U l off) (shapeWt_le_deg U r (off + l.deg))
private theorem descend_weighted_balanced (U : Finset Nat) (T : ParseShape)
    (hW : 3 ≤ shapeWt U 0 T) :
    ∀ (cur : ParseShape) (c : ShapeCtxt),
      c.plug cur = T →
      2 * (shapeWt U 0 T) / 3 < shapeWt U c.leftDeg cur →
      ∃ (c' : ShapeCtxt) (S : ParseShape), c'.plug S = T ∧
        shapeWt U 0 T / 3 < shapeWt U c'.leftDeg S ∧
        shapeWt U c'.leftDeg S ≤ 2 * (shapeWt U 0 T) / 3
  | .leaf, c, _, hgt => by
      have hle : shapeWt U c.leftDeg .leaf ≤ 1 := by simp [shapeWt]; split_ifs <;> omega
      omega
  | .node l r, c, hplug, hgt => by
      let W := shapeWt U 0 T
      have hcur : shapeWt U c.leftDeg (.node l r) =
          shapeWt U c.leftDeg l + shapeWt U (c.leftDeg + l.deg) r := rfl
      have hW_pos : 2 * W / 3 < shapeWt U c.leftDeg l + shapeWt U (c.leftDeg + l.deg) r :=
        hcur ▸ hgt
      have hl_deg : l.deg < (ParseShape.node l r).deg := by
        have := r.one_le_deg; simp [ParseShape.deg]; omega
      have hr_deg : r.deg < (ParseShape.node l r).deg := by
        have := l.one_le_deg; simp [ParseShape.deg]; omega
      by_cases hl_ub : shapeWt U c.leftDeg l ≤ 2 * W / 3
      · by_cases hl_lb : W / 3 < shapeWt U c.leftDeg l
        · exact ⟨c.inLeft r, l, hplug, hl_lb, hl_ub⟩
        · have hr_lb : W / 3 < shapeWt U (c.leftDeg + l.deg) r := by omega
          by_cases hr_ub : shapeWt U (c.leftDeg + l.deg) r ≤ 2 * W / 3
          · exact ⟨c.inRight l, r, hplug, hr_lb, hr_ub⟩
          · exact descend_weighted_balanced U T hW r (c.inRight l) hplug
              (by simpa [ShapeCtxt.leftDeg] using (by omega : 2 * W / 3 < shapeWt U (c.leftDeg + l.deg) r))
      · exact descend_weighted_balanced U T hW l (c.inLeft r) hplug
          (by simpa [ShapeCtxt.leftDeg] using (by omega : 2 * W / 3 < shapeWt U c.leftDeg l))
termination_by cur => cur.deg
/-- **Weighted Centroid Tree Balancing (`parseShape_weighted_balanced_subtree`):**
For any `ParseShape T` and any leaf-weight subset `U : Finset Nat` with total weight `≥ 3`,
there exists a subtree `T = c.plug S` capturing strictly more than `W / 3` and at most `2 * W / 3`
of the total weight `W = shapeWt U 0 T`. -/
theorem parseShape_weighted_balanced_subtree (U : Finset Nat) (T : ParseShape)
    (hW : 3 ≤ shapeWt U 0 T) :
    ∃ (c : ShapeCtxt) (S : ParseShape),
      c.plug S = T ∧
      shapeWt U 0 T / 3 < shapeWt U c.leftDeg S ∧
      shapeWt U c.leftDeg S ≤ 2 * (shapeWt U 0 T) / 3 := by
  exact descend_weighted_balanced U T hW T .hole rfl (by simp [ShapeCtxt.leftDeg]; omega)
/-- **Unweighted `1/3`-`2/3` Parse-Tree Centroid Balancing (`parseShape_balanced_subtree`):**
Every `ParseShape T` of degree `2 ≤ T.deg` decomposes as `T = c.plug S` with
`T.deg / 3 < S.deg ≤ 2 * T.deg / 3`. -/
theorem parseShape_balanced_subtree (T : ParseShape) (hdeg : 2 ≤ T.deg) :
    ∃ (c : ShapeCtxt) (S : ParseShape),
      c.plug S = T ∧ T.deg / 3 < S.deg ∧ S.deg ≤ 2 * T.deg / 3 := by
  by_cases h2 : T.deg = 2
  · cases T with
    | leaf => simp [ParseShape.deg] at h2
    | node l r =>
        have hl := l.one_le_deg
        have hr := r.one_le_deg
        have hl1 : l.deg = 1 := by simp [ParseShape.deg] at h2; omega
        refine ⟨.inLeft .hole r, l, rfl, ?_, ?_⟩ <;> omega
  · let U := Finset.range T.deg
    have hW_eq : shapeWt U 0 T = T.deg :=
      shapeWt_range_self U T 0 (fun i _ hi => Finset.mem_range.mpr (by simpa using hi))
    have hW3 : 3 ≤ shapeWt U 0 T := by rw [hW_eq]; omega
    obtain ⟨c, S, hplug, h1, h2'⟩ := parseShape_weighted_balanced_subtree U T hW3
    have hS_eq : shapeWt U c.leftDeg S = S.deg := by
      apply shapeWt_range_self U S c.leftDeg
      intro i hi1 hi2
      rw [Finset.mem_range]
      have hd := c.plug_deg S
      rw [hplug] at hd
      omega
    rw [hW_eq, hS_eq] at h1 h2'
    exact ⟨c, S, hplug, h1, h2'⟩
/-- Two-sided interval coefficient matrix `intervalSplitMat f d a m`, indexing rows by outer
context words `(wL : Fin a → Fin n, wR : Fin (d - (a + m)) → Fin n)` and columns by inner words
`wM : Fin m → Fin n`, storing `ncCoeff (wL ++ wM ++ wR) f`. -/
def intervalSplitMat {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (d a m : Nat) :
    Matrix ((Fin a → Fin n) × (Fin (d - (a + m)) → Fin n)) (Fin m → Fin n) F :=
  fun p wM => ncCoeff (List.ofFn p.1 ++ List.ofFn wM ++ List.ofFn p.2) f
/-- `intervalSplitMat` of `0` is `0`. -/
@[simp] theorem intervalSplitMat_zero {F : Type*} [Semiring F] {n : Nat} (d a m : Nat) :
    intervalSplitMat (0 : NCPoly F n) d a m = 0 := by
  ext p wM; simp [intervalSplitMat]
/-- `intervalSplitMat` distributes over addition. -/
theorem intervalSplitMat_add {F : Type*} [Semiring F] {n : Nat} (f g : NCPoly F n)
    (d a m : Nat) :
    intervalSplitMat (f + g) d a m = intervalSplitMat f d a m + intervalSplitMat g d a m := by
  ext p wM; simp [intervalSplitMat]
/-- `intervalSplitMat` commutes with scalar multiplication. -/
theorem intervalSplitMat_smul {F : Type*} [Semiring F] {n : Nat} (c : F) (f : NCPoly F n)
    (d a m : Nat) :
    intervalSplitMat (c • f) d a m = c • intervalSplitMat f d a m := by
  ext p wM; simp [intervalSplitMat]
private theorem matrix_rank_add_le {α β F : Type*} [Fintype α] [Fintype β] [Field F]
    (A B : Matrix α β F) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _))
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
/-- Subadditivity of `intervalSplitMat` rank over finite sums. -/
theorem intervalSplitMat_rank_finset_sum_le {F : Type*} [Field F] {n : Nat} {ι : Type*}
    (s : Finset ι) (g : ι → NCPoly F n) (d a m : Nat) :
    (intervalSplitMat (∑ i ∈ s, g i) d a m).rank ≤
      ∑ i ∈ s, (intervalSplitMat (g i) d a m).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, intervalSplitMat_add]
      exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add_left ih _)
private theorem list_ofFn_append_split {α : Type*} {m₁ m₂ : Nat}
    (f : Fin (m₁ + m₂) → α) (g₁ : Fin m₁ → α) (g₂ : Fin m₂ → α)
    (h1 : ∀ i : Fin m₁, f ⟨i.val, by omega⟩ = g₁ i)
    (h2 : ∀ j : Fin m₂, f ⟨m₁ + j.val, by omega⟩ = g₂ j) :
    List.ofFn f = List.ofFn g₁ ++ List.ofFn g₂ := by
  apply List.ext_getElem (by simp)
  intro i hi1 _; have hi' : i < m₁ + m₂ := by simpa using hi1
  rw [List.getElem_ofFn, List.getElem_append]; split_ifs with hlt
  · rw [List.getElem_ofFn, ← h1 ⟨i, by simpa using hlt⟩]
  · have hm1 : m₁ ≤ i := by simpa using hlt
    have hj : i - m₁ < m₂ := by omega
    have hsub : i - (List.ofFn g₁).length = i - m₁ := by simp
    rw [List.getElem_ofFn]
    exact (congrArg f (Fin.ext (by dsimp; omega))).trans ((h2 ⟨i - m₁, hj⟩).trans
      (congrArg g₂ (Fin.ext (by dsimp; exact hsub.symm))))
private theorem list_ofFn3_getElem {α : Type*} {a b c : Nat}
    (f₁ : Fin a → α) (f₂ : Fin b → α) (f₃ : Fin c → α) (i : Nat) (hi : i < a + b + c) :
    let xs := List.ofFn f₁ ++ List.ofFn f₂ ++ List.ofFn f₃
    xs[i]'(by simp [xs]; omega) =
      if h1 : i < a then f₁ ⟨i, h1⟩ else if h2 : i < a + b then f₂ ⟨i - a, by omega⟩
      else f₃ ⟨i - (a + b), by omega⟩ := by
  intro xs; simp only [xs, List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn]
  split_ifs <;> first | omega | rfl

/-! ## Section 2: `ParseNCCircuit`, `UPT`, `2-RPT`, Exponential `UPT` LBs, & Strict Hierarchy -/
/-- A single gate in a topologically ordered homogeneous-per-tree non-commutative circuit at index
`k`: `zero`, variable `var i`, scalar multiple `smul c a`, sum `add a b`, or product `mul a b`. -/
inductive ParseGate (F : Type*) (n k : Nat) : Type _ where
  | zero : ParseGate F n k
  | var (i : Fin n) : ParseGate F n k
  | smul (c : F) (a : Fin k) : ParseGate F n k
  | add (a b : Fin k) : ParseGate F n k
  | mul (a b : Fin k) : ParseGate F n k
/-- DAG-structured non-commutative circuit tracking its parse-tree shapes (`ParseNCCircuit F n`).
A circuit is `UPT` if `(parseSet out).card ≤ 1` and `k-RPT` if `(parseSet out).card ≤ k`. -/
structure ParseNCCircuit (F : Type*) (n : Nat) : Type _ where
  -- Number of gates in the DAG (`size ≥ 1`).
  size : Nat
  -- Gate definition at index `v : Fin size`, referencing only `< v.val`.
  gate : (v : Fin size) → ParseGate F n v.val
  -- Designated output gate.
  out : Fin size
/-- Syntactic evaluation of gate `k` in `ParseNCCircuit`. -/
noncomputable def ParseNCCircuit.evalGateAux {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) : (k : Nat) → (hk : k < C.size) → NCPoly F n
  | k, hk => match C.gate ⟨k, hk⟩ with
      | .zero => 0 | .var i => ncVar F i
      | .smul c a => c • C.evalGateAux a.val (Nat.lt_trans a.isLt hk)
      | .add a b => C.evalGateAux a.val (Nat.lt_trans a.isLt hk) + C.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b => C.evalGateAux a.val (Nat.lt_trans a.isLt hk) * C.evalGateAux b.val (Nat.lt_trans b.isLt hk)
/-- Non-commutative polynomial computed at gate `v` of `C : ParseNCCircuit F n`. -/
noncomputable def ParseNCCircuit.evalGate {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) : NCPoly F n := C.evalGateAux v.val v.isLt
/-- Non-commutative polynomial computed at the output gate of `C : ParseNCCircuit F n`. -/
noncomputable def ParseNCCircuit.evalOut {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) : NCPoly F n := C.evalGate C.out
/-- Unfolding lemma for `ParseNCCircuit.evalGate` at `.zero`. -/
theorem ParseNCCircuit.evalGate_zero {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (h : C.gate v = .zero) : C.evalGate v = 0 := by
  unfold evalGate; cases v; rw [evalGateAux]; simp [h]
/-- Unfolding lemma for `ParseNCCircuit.evalGate` at `.var`. -/
theorem ParseNCCircuit.evalGate_var {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (i : Fin n) (h : C.gate v = .var i) : C.evalGate v = ncVar F i := by
  unfold evalGate; cases v; rw [evalGateAux]; simp [h]
/-- Unfolding lemma for `ParseNCCircuit.evalGate` at `.smul`. -/
theorem ParseNCCircuit.evalGate_smul {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (c : F) (a : Fin v.val) (h : C.gate v = .smul c a) :
    C.evalGate v = c • C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ := by
  unfold evalGate; cases v; rw [evalGateAux]; simp [h]
/-- Unfolding lemma for `ParseNCCircuit.evalGate` at `.add`. -/
theorem ParseNCCircuit.evalGate_add {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (a b : Fin v.val) (h : C.gate v = .add a b) :
    C.evalGate v = C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ +
      C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ := by
  unfold evalGate; cases v; rw [evalGateAux]; simp [h]
/-- Unfolding lemma for `ParseNCCircuit.evalGate` at `.mul`. -/
theorem ParseNCCircuit.evalGate_mul {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (a b : Fin v.val) (h : C.gate v = .mul a b) :
    C.evalGate v = C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ *
      C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ := by
  unfold evalGate; cases v; rw [evalGateAux]; simp [h]
/-- Finite set of all `ParseShape`s syntactically generated at gate `k`. -/
def ParseNCCircuit.parseSetAux {F : Type*} {n : Nat} (C : ParseNCCircuit F n) :
    (k : Nat) → k < C.size → Finset ParseShape
  | k, hk => match C.gate ⟨k, hk⟩ with
      | .zero => ∅ | .var _ => {.leaf} | .smul _ a => C.parseSetAux a.val (Nat.lt_trans a.isLt hk)
      | .add a b => C.parseSetAux a.val (Nat.lt_trans a.isLt hk) ∪ C.parseSetAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b => (C.parseSetAux a.val (Nat.lt_trans a.isLt hk) ×ˢ
          C.parseSetAux b.val (Nat.lt_trans b.isLt hk)).image (fun p => .node p.1 p.2)
/-- Finite set of parse-tree shapes reaching gate `v` of `C`. -/
def ParseNCCircuit.parseSet {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (v : Fin C.size) :
    Finset ParseShape := C.parseSetAux v.val v.isLt
/-- Unique Parse-Tree (`UPT`) predicate: the output gate has at most `1` syntactic parse shape. -/
def ParseNCCircuit.IsUPT {F : Type*} {n : Nat} (C : ParseNCCircuit F n) : Prop := (C.parseSet C.out).card ≤ 1
/-- `k`-Restricted Parse-Tree (`k-RPT`) predicate: the output gate has at most `k` shapes. -/
def ParseNCCircuit.IsKRPT {F : Type*} {n : Nat} (k : Nat) (C : ParseNCCircuit F n) : Prop :=
  (C.parseSet C.out).card ≤ k
private theorem ParseNCCircuit.parseSet_zero {F : Type*} {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (h : C.gate v = .zero) : C.parseSet v = ∅ := by
  unfold parseSet; cases v; rw [parseSetAux]; simp [h]
private theorem ParseNCCircuit.parseSet_var {F : Type*} {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (i : Fin n) (h : C.gate v = .var i) : C.parseSet v = {.leaf} := by
  unfold parseSet; cases v; rw [parseSetAux]; simp [h]
private theorem ParseNCCircuit.parseSet_smul {F : Type*} {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (c : F) (a : Fin v.val) (h : C.gate v = .smul c a) :
    C.parseSet v = C.parseSet ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ := by
  unfold parseSet; cases v; rw [parseSetAux]; simp [h]
private theorem ParseNCCircuit.parseSet_add {F : Type*} {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (a b : Fin v.val) (h : C.gate v = .add a b) :
    C.parseSet v = C.parseSet ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ ∪
      C.parseSet ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ := by
  unfold parseSet; cases v; rw [parseSetAux]; simp [h]
private theorem ParseNCCircuit.parseSet_mul {F : Type*} {n : Nat} (C : ParseNCCircuit F n)
    (v : Fin C.size) (a b : Fin v.val) (h : C.gate v = .mul a b) :
    C.parseSet v = (C.parseSet ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ ×ˢ
      C.parseSet ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩).image (fun p => .node p.1 p.2) := by
  unfold parseSet; cases v; rw [parseSetAux]; simp [h]
/-- Extract the polynomial component of gate `k` corresponding strictly to parse shape `S`. -/
noncomputable def ParseNCCircuit.evalShapeAux {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) : (k : Nat) → k < C.size → ParseShape → NCPoly F n
  | k, hk, S => match C.gate ⟨k, hk⟩ with
      | .zero => 0 | .var i => if S = .leaf then ncVar F i else 0
      | .smul c a => c • C.evalShapeAux a.val (Nat.lt_trans a.isLt hk) S
      | .add a b => C.evalShapeAux a.val (Nat.lt_trans a.isLt hk) S +
          C.evalShapeAux b.val (Nat.lt_trans b.isLt hk) S
      | .mul a b => match S with
          | .leaf => 0
          | .node L R => C.evalShapeAux a.val (Nat.lt_trans a.isLt hk) L *
              C.evalShapeAux b.val (Nat.lt_trans b.isLt hk) R
/-- Per-shape polynomial component `evalShapeGate C v S` at gate `v`. -/
noncomputable def ParseNCCircuit.evalShapeGate {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (S : ParseShape) : NCPoly F n :=
  C.evalShapeAux v.val v.isLt S
private theorem ParseNCCircuit.evalShapeGate_zero {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (S : ParseShape) (h : C.gate v = .zero) :
    C.evalShapeGate v S = 0 := by unfold evalShapeGate; cases v; rw [evalShapeAux]; simp [h]
private theorem ParseNCCircuit.evalShapeGate_var {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (i : Fin n) (S : ParseShape)
    (h : C.gate v = .var i) : C.evalShapeGate v S = if S = .leaf then ncVar F i else 0 := by
  unfold evalShapeGate; cases v; rw [evalShapeAux]; simp [h]
private theorem ParseNCCircuit.evalShapeGate_smul {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (c : F) (a : Fin v.val) (S : ParseShape)
    (h : C.gate v = .smul c a) :
    C.evalShapeGate v S = c • C.evalShapeGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ S := by
  unfold evalShapeGate; cases v; rw [evalShapeAux]; simp [h]
private theorem ParseNCCircuit.evalShapeGate_add {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (a b : Fin v.val) (S : ParseShape)
    (h : C.gate v = .add a b) :
    C.evalShapeGate v S = C.evalShapeGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ S +
      C.evalShapeGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ S := by
  unfold evalShapeGate; cases v; rw [evalShapeAux]; simp [h]
private theorem ParseNCCircuit.evalShapeGate_mul_leaf {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (a b : Fin v.val) (h : C.gate v = .mul a b) :
    C.evalShapeGate v .leaf = 0 := by unfold evalShapeGate; cases v; rw [evalShapeAux]; simp [h]
private theorem ParseNCCircuit.evalShapeGate_mul_node {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (a b : Fin v.val) (L R : ParseShape)
    (h : C.gate v = .mul a b) :
    C.evalShapeGate v (.node L R) = C.evalShapeGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ L *
      C.evalShapeGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ R := by
  unfold evalShapeGate; cases v; rw [evalShapeAux]; simp [h]
/-- Every `evalShapeGate C v S` is homogeneous of degree `S.deg` and vanishes for
`S ∉ C.parseSet v`. -/
theorem ParseNCCircuit.evalShapeGate_spec {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) :
    ∀ (v : Fin C.size) (S : ParseShape),
      IsHomogNCPoly S.deg (C.evalShapeGate v S) ∧ (S ∉ C.parseSet v → C.evalShapeGate v S = 0) := by
  rintro ⟨k, hk⟩ S; induction k using Nat.strong_induction_on generalizing S with | h k ih =>
    cases hg : C.gate ⟨k, hk⟩ with
    | zero => rw [C.evalShapeGate_zero _ S hg]; exact ⟨isHomogNCPoly_zero _, fun _ => rfl⟩
    | var i =>
        rw [C.evalShapeGate_var _ i S hg, C.parseSet_var _ i hg]; split_ifs with hS
        · subst hS; exact ⟨by simp [ParseShape.deg, ncVar]; exact isHomogNCPoly_ncMonomial [i] 1,
            fun h => absurd (Finset.mem_singleton_self _) h⟩
        · exact ⟨isHomogNCPoly_zero _, fun _ => rfl⟩
    | smul c a =>
        rw [C.evalShapeGate_smul _ c a S hg, C.parseSet_smul _ c a hg]
        have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk) S
        exact ⟨fun w hw => iha.1 w (fun h0 => by rw [ncCoeff_smul, h0, mul_zero] at hw; exact hw rfl),
          fun h => by rw [iha.2 h, smul_zero]⟩
    | add a b =>
        rw [C.evalShapeGate_add _ a b S hg, C.parseSet_add _ a b hg]
        have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk) S
        have ihb := ih b.val b.isLt (Nat.lt_trans b.isLt hk) S
        exact ⟨isHomogNCPoly_add iha.1 ihb.1, fun h => by
          rw [Finset.mem_union, not_or] at h; rw [iha.2 h.1, ihb.2 h.2, add_zero]⟩
    | mul a b =>
        rw [C.parseSet_mul _ a b hg]; cases S with
        | leaf => rw [C.evalShapeGate_mul_leaf _ a b hg]; exact ⟨isHomogNCPoly_zero _, fun _ => rfl⟩
        | node L R =>
            rw [C.evalShapeGate_mul_node _ a b L R hg]
            have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk) L
            have ihb := ih b.val b.isLt (Nat.lt_trans b.isLt hk) R
            refine ⟨by rw [ParseShape.deg]; exact isHomogNCPoly_mul iha.1 ihb.1, fun h => ?_⟩
            have hnot : ¬ (L ∈ C.parseSet ⟨a.val, Nat.lt_trans a.isLt hk⟩ ∧
                R ∈ C.parseSet ⟨b.val, Nat.lt_trans b.isLt hk⟩) :=
              fun ⟨hl, hr⟩ => h (Finset.mem_image.mpr ⟨(L, R), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩)
            rcases not_and_or.mp hnot with hl | hr <;> simp [iha.2, ihb.2, *]
/-- Exact sum decomposition of `ParseNCCircuit.evalGate` into its `parseSet` shapes. -/
theorem ParseNCCircuit.evalGate_eq_sum_parseSet {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) :
    ∀ v : Fin C.size, C.evalGate v = ∑ S ∈ C.parseSet v, C.evalShapeGate v S := by
  rintro ⟨k, hk⟩; induction k using Nat.strong_induction_on with | h k ih =>
    cases hg : C.gate ⟨k, hk⟩ with
    | zero => rw [C.evalGate_zero _ hg, C.parseSet_zero _ hg, Finset.sum_empty]
    | var i => rw [C.evalGate_var _ i hg, C.parseSet_var _ i hg, Finset.sum_singleton,
      C.evalShapeGate_var _ i .leaf hg]; simp
    | smul c a =>
        rw [C.evalGate_smul _ c a hg, C.parseSet_smul _ c a hg, ih a.val a.isLt (Nat.lt_trans a.isLt hk),
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun S _ => (C.evalShapeGate_smul _ c a S hg).symm
    | add a b =>
        rw [C.evalGate_add _ a b hg, C.parseSet_add _ a b hg,
          ih a.val a.isLt (Nat.lt_trans a.isLt hk), ih b.val b.isLt (Nat.lt_trans b.isLt hk)]
        let sA := C.parseSet ⟨a.val, Nat.lt_trans a.isLt hk⟩
        let sB := C.parseSet ⟨b.val, Nat.lt_trans b.isLt hk⟩
        have hsubA : (∑ S ∈ sA, C.evalShapeGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ S) =
            ∑ S ∈ sA ∪ sB, C.evalShapeGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ S :=
          Finset.sum_subset Finset.subset_union_left fun S _ hna =>
            (C.evalShapeGate_spec ⟨a.val, Nat.lt_trans a.isLt hk⟩ S).2 hna
        have hsubB : (∑ S ∈ sB, C.evalShapeGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ S) =
            ∑ S ∈ sA ∪ sB, C.evalShapeGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ S :=
          Finset.sum_subset Finset.subset_union_right fun S _ hnb =>
            (C.evalShapeGate_spec ⟨b.val, Nat.lt_trans b.isLt hk⟩ S).2 hnb
        rw [hsubA, hsubB, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => (C.evalShapeGate_add _ a b S hg).symm
    | mul a b =>
        rw [C.evalGate_mul _ a b hg, C.parseSet_mul _ a b hg,
          ih a.val a.isLt (Nat.lt_trans a.isLt hk), ih b.val b.isLt (Nat.lt_trans b.isLt hk), Finset.sum_mul]
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; symm
        rw [Finset.sum_image fun ⟨l₁, r₁⟩ _ ⟨l₂, r₂⟩ _ h => by
          have hi := ParseShape.node.inj h; exact Prod.ext hi.1 hi.2]
        exact Finset.sum_congr rfl fun ⟨L, R⟩ _ => C.evalShapeGate_mul_node _ a b L R hg
private def mulStepCoeffAux {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (w : Fin C.size) : (k : Nat) → k < C.size → F
  | k, hk =>
      if k = w.val then match C.gate ⟨k, hk⟩ with | .mul _ _ => 1 | _ => 0
      else match C.gate ⟨k, hk⟩ with
        | .smul c a => c * mulStepCoeffAux C w a.val (Nat.lt_trans a.isLt hk)
        | .add a b => mulStepCoeffAux C w a.val (Nat.lt_trans a.isLt hk) +
            mulStepCoeffAux C w b.val (Nat.lt_trans b.isLt hk)
        | _ => 0
private def mulStepCoeff {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) (u w : Fin C.size) : F :=
  mulStepCoeffAux C w u.val u.isLt
private noncomputable def gateMulLeft {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (w : Fin C.size) (A : ParseShape) : NCPoly F n :=
  match C.gate w with | .mul a _ => C.evalShapeGate ⟨a.val, Nat.lt_trans a.isLt w.isLt⟩ A | _ => 0
private noncomputable def gateMulRight {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (w : Fin C.size) (B : ParseShape) : NCPoly F n :=
  match C.gate w with | .mul _ b => C.evalShapeGate ⟨b.val, Nat.lt_trans b.isLt w.isLt⟩ B | _ => 0
private theorem mulStepCoeff_lt_zero {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) (w : Fin C.size) :
    ∀ (j : Nat) (hj : j < C.size), j < w.val → mulStepCoeffAux C w j hj = 0 := by
  intro j hj hjl; induction j using Nat.strong_induction_on with | h j ihj =>
    rw [mulStepCoeffAux]; simp only [show j ≠ w.val by omega, ↓reduceIte]
    cases hg : C.gate ⟨j, hj⟩ with
    | zero | var _ | mul _ _ => rfl
    | smul c a => dsimp; rw [ihj a.val a.isLt (Nat.lt_trans a.isLt hj) (Nat.lt_trans a.isLt hjl), mul_zero]
    | add a b =>
        dsimp; rw [ihj a.val a.isLt (Nat.lt_trans a.isLt hj) (Nat.lt_trans a.isLt hjl),
          ihj b.val b.isLt (Nat.lt_trans b.isLt hj) (Nat.lt_trans b.isLt hjl), add_zero]
private theorem evalShapeGate_node_eq_sum {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (u : Fin C.size) (A B : ParseShape) :
    C.evalShapeGate u (.node A B) =
      ∑ w : Fin C.size, mulStepCoeff C u w • (gateMulLeft C w A * gateMulRight C w B) := by
  rcases u with ⟨k, hk⟩; induction k using Nat.strong_induction_on with | h k ih =>
    have hstep : ∀ w : Fin C.size, mulStepCoeff C ⟨k, hk⟩ w =
        if w.val = k then match C.gate ⟨k, hk⟩ with | .mul _ _ => 1 | _ => 0
        else match C.gate ⟨k, hk⟩ with
          | .smul c a => c * mulStepCoeff C ⟨a.val, Nat.lt_trans a.isLt hk⟩ w
          | .add a b => mulStepCoeff C ⟨a.val, Nat.lt_trans a.isLt hk⟩ w +
              mulStepCoeff C ⟨b.val, Nat.lt_trans b.isLt hk⟩ w
          | _ => 0 := fun w => by
      unfold mulStepCoeff; rw [mulStepCoeffAux]
      by_cases heq : w.val = k <;> simp [heq, Ne.symm]
    simp_rw [hstep]
    cases hg : C.gate ⟨k, hk⟩ with
    | zero => rw [C.evalShapeGate_zero _ _ hg]; simp
    | var i => rw [C.evalShapeGate_var _ i _ hg]; simp
    | smul c a =>
        rw [C.evalShapeGate_smul _ c a _ hg, ih a.val a.isLt (Nat.lt_trans a.isLt hk), Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwk : w.val = k
        · simp [hwk, mulStepCoeff, mulStepCoeff_lt_zero C w a.val _ (hwk ▸ a.isLt)]
        · simp [hwk, smul_smul]
    | add a b =>
        rw [C.evalShapeGate_add _ a b _ hg, ih a.val a.isLt (Nat.lt_trans a.isLt hk),
          ih b.val b.isLt (Nat.lt_trans b.isLt hk), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwk : w.val = k
        · simp [hwk, mulStepCoeff, mulStepCoeff_lt_zero C w a.val _ (hwk ▸ a.isLt),
            mulStepCoeff_lt_zero C w b.val _ (hwk ▸ b.isLt)]
        · simp [hwk, add_smul]
    | mul a b =>
        rw [C.evalShapeGate_mul_node _ a b A B hg, Finset.sum_eq_single ⟨k, hk⟩]
        · simp [gateMulLeft, gateMulRight, hg]
        · intro w _ hne; simp [show w.val ≠ k from fun h => hne (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
private def ctxtMulStep {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) : ShapeCtxt → Fin C.size → Fin C.size → F
  | .hole, u, w => mulStepCoeff C u w
  | .inLeft _ _, u, w => match C.gate u with | .mul a _ => mulStepCoeff C ⟨a.val, Nat.lt_trans a.isLt u.isLt⟩ w | _ => 0
  | .inRight _ _, u, w => match C.gate u with
      | .mul _ b => mulStepCoeff C ⟨b.val, Nat.lt_trans b.isLt u.isLt⟩ w | _ => 0
private noncomputable def ctxtFactorU {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) :
    (c : ShapeCtxt) → ParseShape → ((Fin c.leftDeg → Fin n) × (Fin c.rightDeg → Fin n)) → Fin C.size → F
  | .hole, _, _, w => if w = v then 1 else 0
  | .inLeft c₀ R₀, S, (wL, wR), w =>
      let R_split : Fin R₀.deg → Fin n := fun i => wR ⟨i.val, by have := i.isLt; simp [ShapeCtxt.rightDeg]; omega⟩
      let R_outer : Fin c₀.rightDeg → Fin n := fun i =>
        wR ⟨R₀.deg + i.val, by simp [ShapeCtxt.rightDeg, Nat.add_lt_add_left i.isLt R₀.deg]⟩
      (∑ u : Fin C.size, ctxtFactorU C v c₀ (.node S R₀) (wL, R_outer) u * ctxtMulStep C c₀ u w) *
        ncCoeff (List.ofFn R_split) (gateMulRight C w R₀)
  | .inRight L₀ c₀, S, (wL, wR), w =>
      let L_outer : Fin c₀.leftDeg → Fin n := fun i => wL ⟨i.val, by have := i.isLt; simp [ShapeCtxt.leftDeg]; omega⟩
      let L_split : Fin L₀.deg → Fin n := fun i =>
        wL ⟨c₀.leftDeg + i.val, by simp [ShapeCtxt.leftDeg, Nat.add_lt_add_left i.isLt c₀.leftDeg]⟩
      (∑ u : Fin C.size, ctxtFactorU C v c₀ (.node L₀ S) (L_outer, wR) u * ctxtMulStep C c₀ u w) *
        ncCoeff (List.ofFn L_split) (gateMulLeft C w L₀)
private noncomputable def ctxtFactorV {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) : ShapeCtxt → (S : ParseShape) → Fin C.size → (Fin S.deg → Fin n) → F
  | .hole, S, w, wM => ncCoeff (List.ofFn wM) (C.evalShapeGate w S)
  | .inLeft _ _, S, w, wM => ncCoeff (List.ofFn wM) (gateMulLeft C w S)
  | .inRight _ _, S, w, wM => ncCoeff (List.ofFn wM) (gateMulRight C w S)
private theorem ncCoeff_evalShape_node {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (u : Fin C.size) (S₁ S₂ : ParseShape)
    (w₁ : Fin S₁.deg → Fin n) (w₂ : Fin S₂.deg → Fin n) :
    ncCoeff (List.ofFn w₁ ++ List.ofFn w₂) (C.evalShapeGate u (.node S₁ S₂)) =
      ∑ w : Fin C.size, mulStepCoeff C u w *
        (ncCoeff (List.ofFn w₁) (gateMulLeft C w S₁) * ncCoeff (List.ofFn w₂) (gateMulRight C w S₂)) := by
  rw [evalShapeGate_node_eq_sum C u S₁ S₂, ncCoeff_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [ncCoeff_smul]
  have hl : IsHomogNCPoly S₁.deg (gateMulLeft C w S₁) := by
    unfold gateMulLeft
    cases C.gate w with | mul a _ => exact (C.evalShapeGate_spec _ S₁).1 | _ => exact isHomogNCPoly_zero _
  have hr : IsHomogNCPoly S₂.deg (gateMulRight C w S₂) := by
    unfold gateMulRight
    cases C.gate w with | mul _ b => exact (C.evalShapeGate_spec _ S₂).1 | _ => exact isHomogNCPoly_zero _
  rw [ncCoeff_mul_of_isHomog hl hr (by simp)]; simp
private theorem ctxtFactorV_node_step {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (c₀ : ShapeCtxt) (S₁ S₂ : ParseShape) (u : Fin C.size)
    (w₁ : Fin S₁.deg → Fin n) (w₂ : Fin S₂.deg → Fin n) (wM' : Fin (ParseShape.node S₁ S₂).deg → Fin n)
    (hof : List.ofFn wM' = List.ofFn w₁ ++ List.ofFn w₂) :
    ctxtFactorV C c₀ (.node S₁ S₂) u wM' = ∑ w : Fin C.size, ctxtMulStep C c₀ u w *
      (ncCoeff (List.ofFn w₁) (gateMulLeft C w S₁) * ncCoeff (List.ofFn w₂) (gateMulRight C w S₂)) := by
  cases c₀ with
  | hole => dsimp [ctxtFactorV, ctxtMulStep]; rw [hof]; exact ncCoeff_evalShape_node C u S₁ S₂ w₁ w₂
  | inLeft _ _ =>
      dsimp [ctxtFactorV, ctxtMulStep]; conv_lhs => unfold gateMulLeft
      cases hg : C.gate u with
      | mul a _ => dsimp only; rw [hof, ncCoeff_evalShape_node]
      | _ => simp [ncCoeff_zero]
  | inRight _ _ =>
      dsimp [ctxtFactorV, ctxtMulStep]; conv_lhs => unfold gateMulRight
      cases hg : C.gate u with
      | mul _ b => dsimp only; rw [hof, ncCoeff_evalShape_node]
      | _ => simp [ncCoeff_zero]
private theorem ctxtFactorUV_spec {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (c : ShapeCtxt) (S : ParseShape)
    (wL : Fin c.leftDeg → Fin n) (wR : Fin c.rightDeg → Fin n) (wM : Fin S.deg → Fin n) :
    ncCoeff (List.ofFn wL ++ List.ofFn wM ++ List.ofFn wR) (C.evalShapeGate v (c.plug S)) =
      ∑ w : Fin C.size, ctxtFactorU C v c S (wL, wR) w * ctxtFactorV C c S w wM := by
  induction c generalizing S with
  | hole =>
      have hL0 : List.ofFn wL = [] := by
        cases h : List.ofFn wL with
        | nil => rfl
        | cons _ _ => have := congrArg List.length h; rw [List.length_ofFn] at this; simp [ShapeCtxt.leftDeg] at this
      have hR0 : List.ofFn wR = [] := by
        cases h : List.ofFn wR with
        | nil => rfl
        | cons _ _ => have := congrArg List.length h; rw [List.length_ofFn] at this; simp [ShapeCtxt.rightDeg] at this
      simp only [ShapeCtxt.plug, ctxtFactorU, ctxtFactorV, hL0, hR0, List.nil_append, List.append_nil]
      rw [Finset.sum_eq_single v] <;> simp_all
  | inLeft c₀ R₀ ih =>
      rw [ShapeCtxt.plug]
      let R_split : Fin R₀.deg → Fin n := fun i => wR ⟨i.val, by have := i.isLt; simp [ShapeCtxt.rightDeg]; omega⟩
      let R_outer : Fin c₀.rightDeg → Fin n := fun i =>
        wR ⟨R₀.deg + i.val, by simp [ShapeCtxt.rightDeg, Nat.add_lt_add_left i.isLt R₀.deg]⟩
      let wM' : Fin (ParseShape.node S R₀).deg → Fin n := fun i =>
        if h : i.val < S.deg then wM ⟨i.val, h⟩
        else R_split ⟨i.val - S.deg, by have := i.isLt; simp [ParseShape.deg] at this; omega⟩
      have hof : List.ofFn wM' = List.ofFn wM ++ List.ofFn R_split :=
        list_ofFn_append_split (fun i => wM' ⟨i.val, by change i.val < S.deg + R₀.deg; exact i.isLt⟩)
          wM R_split (fun i => by simp [wM']) (fun j => by simp [wM'])
      have hR_of : List.ofFn wR = List.ofFn R_split ++ List.ofFn R_outer :=
        list_ofFn_append_split (fun i => wR ⟨i.val, by simp [ShapeCtxt.rightDeg]⟩)
          R_split R_outer (fun _ => rfl) (fun _ => rfl)
      let wL' : Fin c₀.leftDeg → Fin n := wL
      have hconc : List.ofFn wL ++ List.ofFn wM ++ List.ofFn wR =
        List.ofFn wL' ++ List.ofFn wM' ++ List.ofFn R_outer := by
        rw [hR_of, hof]; simp only [List.append_assoc, wL']; rfl
      rw [hconc, ih (.node S R₀) wL' R_outer wM']
      simp_rw [fun u => ctxtFactorV_node_step C c₀ S R₀ u wM R_split wM' hof, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
      simp only [ctxtFactorU, ctxtFactorV, Finset.sum_mul, wL']; exact Finset.sum_congr rfl fun u _ => by ring
  | inRight L₀ c₀ ih =>
      rw [ShapeCtxt.plug]
      let L_outer : Fin c₀.leftDeg → Fin n := fun i => wL ⟨i.val, by have := i.isLt; simp [ShapeCtxt.leftDeg]; omega⟩
      let L_split : Fin L₀.deg → Fin n := fun i =>
        wL ⟨c₀.leftDeg + i.val, by simp [ShapeCtxt.leftDeg, Nat.add_lt_add_left i.isLt c₀.leftDeg]⟩
      let wM' : Fin (ParseShape.node L₀ S).deg → Fin n := fun i =>
        if h : i.val < L₀.deg then L_split ⟨i.val, h⟩
        else wM ⟨i.val - L₀.deg, by have := i.isLt; simp [ParseShape.deg] at this; omega⟩
      have hof : List.ofFn wM' = List.ofFn L_split ++ List.ofFn wM :=
        list_ofFn_append_split (fun i => wM' ⟨i.val, by change i.val < L₀.deg + S.deg; exact i.isLt⟩)
          L_split wM (fun i => by simp [wM']) (fun j => by simp [wM'])
      have hL_of : List.ofFn wL = List.ofFn L_outer ++ List.ofFn L_split :=
        list_ofFn_append_split (fun i => wL ⟨i.val, by simp [ShapeCtxt.leftDeg]⟩)
          L_outer L_split (fun _ => rfl) (fun _ => rfl)
      let wR' : Fin c₀.rightDeg → Fin n := wR
      have hconc : List.ofFn wL ++ List.ofFn wM ++ List.ofFn wR =
        List.ofFn L_outer ++ List.ofFn wM' ++ List.ofFn wR' := by
        rw [hL_of, hof]; simp only [List.append_assoc, wR']; rfl
      rw [hconc, ih (.node L₀ S) L_outer wR' wM']
      simp_rw [fun u => ctxtFactorV_node_step C c₀ L₀ S u L_split wM wM' hof, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
      simp only [ctxtFactorU, ctxtFactorV, Finset.sum_mul, wR']; exact Finset.sum_congr rfl fun u _ => by ring
/-- **Per-Shape Interval Cut Rank Bound (`evalShapeGate_intervalSplitMat_rank_le`):**
For any `ParseNCCircuit C` of size `s`, any gate `v`, any shape `T = c.plug S`, the interval-split
matrix of `C.evalShapeGate v T` across `[c.leftDeg, c.leftDeg + S.deg)` has rank at most `C.size`. -/
theorem evalShapeGate_intervalSplitMat_rank_le {F : Type*} [Field F] {n : Nat}
    (C : ParseNCCircuit F n) (v : Fin C.size) (c : ShapeCtxt) (S : ParseShape) :
    (intervalSplitMat (C.evalShapeGate v (c.plug S)) (c.plug S).deg c.leftDeg S.deg).rank ≤ C.size := by
  have hcast : (c.plug S).deg - (c.leftDeg + S.deg) = c.rightDeg := by rw [c.plug_deg]; omega
  let eR := Equiv.piCongrLeft (fun _ => Fin n) (Fin.castOrderIso hcast).toEquiv
  let U : Matrix ((Fin c.leftDeg → Fin n) × (Fin ((c.plug S).deg - (c.leftDeg + S.deg)) → Fin n))
      (Fin C.size) F := fun p w => ctxtFactorU C v c S (p.1, eR p.2) w
  let V : Matrix (Fin C.size) (Fin S.deg → Fin n) F := fun w wM => ctxtFactorV C c S w wM
  have hfac : intervalSplitMat (C.evalShapeGate v (c.plug S)) (c.plug S).deg c.leftDeg S.deg = U * V := by
    ext p wM
    have hspec := ctxtFactorUV_spec C v c S p.1 (eR p.2) wM
    have hof : List.ofFn (eR p.2) = List.ofFn p.2 := by
      apply List.ext_getElem (by simp [hcast]); intro i _ _; rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
    change ncCoeff (List.ofFn p.1 ++ List.ofFn wM ++ List.ofFn p.2) _ = ∑ w : Fin C.size, U p w * V w wM
    rwa [← hof]
  rw [hfac]; exact le_trans (Matrix.rank_mul_le_left U V) (by simpa using Matrix.rank_le_card_width U)
/-- **`UPT` Interval Cut Rank Bound (`upt_intervalSplitMat_rank_le`):**
For any `UPT` circuit `C` (`(C.parseSet C.out).card ≤ 1`), if `T = c.plug S ∈ C.parseSet C.out`,
then `intervalSplitMat C.evalOut` has rank at most `C.size` across `[c.leftDeg, c.leftDeg + S.deg)`. -/
theorem upt_intervalSplitMat_rank_le {F : Type*} [Field F] {n : Nat}
    (C : ParseNCCircuit F n) (hUPT : C.IsUPT) (c : ShapeCtxt) (S : ParseShape)
    (hmem : c.plug S ∈ C.parseSet C.out) :
    (intervalSplitMat C.evalOut (c.plug S).deg c.leftDeg S.deg).rank ≤ C.size := by
  have hsing : C.parseSet C.out = {c.plug S} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun T' hT' => by
    by_contra hne
    have hcard : 2 ≤ (C.parseSet C.out).card := Finset.one_lt_card.mpr ⟨c.plug S, hmem, T', hT', fun h => hne h.symm⟩
    exact absurd hUPT (by dsimp [ParseNCCircuit.IsUPT]; omega)⟩
  have hev : C.evalOut = C.evalShapeGate C.out (c.plug S) := by
    unfold ParseNCCircuit.evalOut; rw [C.evalGate_eq_sum_parseSet C.out, hsing, Finset.sum_singleton]
  rw [hev]; exact evalShapeGate_intervalSplitMat_rank_le C C.out c S
/-- Helper: if `C.parseSet C.out = ∅`, then `C.evalOut = 0`. -/
theorem ParseNCCircuit.evalOut_eq_zero_of_parseSet_empty {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (hemp : C.parseSet C.out = ∅) : C.evalOut = 0 := by
  unfold ParseNCCircuit.evalOut; rw [C.evalGate_eq_sum_parseSet C.out, hemp, Finset.sum_empty]
/-- Tree-structured non-commutative formula over `{zero, var, smul, add, mul}`. -/
inductive ParseFormula (F : Type*) (n : Nat) : Type _ where
  | zero : ParseFormula F n
  | var (i : Fin n) : ParseFormula F n
  | smul (c : F) (a : ParseFormula F n) : ParseFormula F n
  | add (a b : ParseFormula F n) : ParseFormula F n
  | mul (a b : ParseFormula F n) : ParseFormula F n
/-- Syntactic gate count of a `ParseFormula`. -/
def ParseFormula.size {F : Type*} {n : Nat} : ParseFormula F n → Nat
  | .zero => 1 | .var _ => 1 | .smul _ a => 1 + a.size
  | .add a b => 1 + a.size + b.size | .mul a b => 1 + a.size + b.size
/-- Non-commutative polynomial denoted by a `ParseFormula`. -/
noncomputable def ParseFormula.eval {F : Type*} [Semiring F] {n : Nat} : ParseFormula F n → NCPoly F n
  | .zero => 0 | .var i => ncVar F i | .smul c a => c • a.eval
  | .add a b => a.eval + b.eval | .mul a b => a.eval * b.eval
/-- Set of syntactic parse shapes generated by a `ParseFormula`. -/
def ParseFormula.parseSet {F : Type*} {n : Nat} : ParseFormula F n → Finset ParseShape
  | .zero => ∅ | .var _ => {.leaf} | .smul _ a => a.parseSet | .add a b => a.parseSet ∪ b.parseSet
  | .mul a b => (a.parseSet ×ˢ b.parseSet).image fun p => .node p.1 p.2
/-- Fold a list of `ParseFormula`s into a right-nested sum. -/
def ParseFormula.sumList {F : Type*} {n : Nat} : List (ParseFormula F n) → ParseFormula F n
  | [] => .zero | x :: xs => .add x (sumList xs)
/-- `ParseFormula.sumList` evaluates to the list sum of evaluations. -/
theorem ParseFormula.eval_sumList {F : Type*} [Semiring F] {n : Nat} :
    ∀ xs : List (ParseFormula F n), (ParseFormula.sumList xs).eval = (xs.map ParseFormula.eval).sum
  | [] => rfl | x :: xs => by simp [ParseFormula.sumList, ParseFormula.eval, eval_sumList xs]
/-- If every summand has `parseSet ⊆ {T}`, so does `sumList xs`. -/
theorem ParseFormula.parseSet_sumList_subset {F : Type*} {n : Nat} (T : ParseShape) :
    ∀ xs : List (ParseFormula F n),
      (∀ x ∈ xs, x.parseSet ⊆ {T}) → (ParseFormula.sumList xs).parseSet ⊆ {T}
  | [], _ => by simp [ParseFormula.sumList, ParseFormula.parseSet]
  | x :: xs, hx => Finset.union_subset (hx x List.mem_cons_self)
      (parseSet_sumList_subset T xs fun y hy => hx y (List.mem_cons_of_mem _ hy))
/-- Size upper bound for `ParseFormula.sumList`. -/
theorem ParseFormula.size_sumList_le {F : Type*} {n : Nat} (M : Nat) :
    ∀ xs : List (ParseFormula F n),
      (∀ x ∈ xs, x.size ≤ M) → (ParseFormula.sumList xs).size ≤ xs.length * (M + 1) + 1
  | [], _ => by simp [ParseFormula.sumList, ParseFormula.size]
  | x :: xs, hx => by
      have ih := size_sumList_le M xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
      have hx0 := hx x List.mem_cons_self
      simp only [ParseFormula.sumList, ParseFormula.size, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
private def ParseGate.mapRef {F : Type*} {n k m : Nat} (f : Fin k → Fin m) : ParseGate F n k → ParseGate F n m
  | .zero => .zero | .var i => .var i | .smul c a => .smul c (f a)
  | .add a b => .add (f a) (f b) | .mul a b => .mul (f a) (f b)
private theorem parseGate_mapRef_gate_eq {F : Type*} {n : Nat} (C : ParseNCCircuit F n)
    {m k₁ k₂ : Nat} (h1 : k₁ < C.size) (h2 : k₂ < C.size) (hk : k₁ = k₂)
    (f₁ : Fin k₁ → Fin m) (f₂ : Fin k₂ → Fin m)
    (hf : ∀ (a : Nat) (ha : a < k₁), f₁ ⟨a, ha⟩ = f₂ ⟨a, hk ▸ ha⟩) :
    (C.gate ⟨k₁, h1⟩).mapRef f₁ = (C.gate ⟨k₂, h2⟩).mapRef f₂ := by
  subst hk; have heq : f₁ = f₂ := funext fun a => hf a.val a.isLt; subst heq; rfl
private theorem ParseGate.mapRef_id_eq {F : Type*} {n k : Nat} (g : ParseGate F n k) :
    g.mapRef (fun a => ⟨a.val + 0, a.isLt⟩) = g := by cases g <;> rfl
/-- Constant zero `ParseNCCircuit` of size `1`. -/
def ParseNCCircuit.ofZero (F : Type*) (n : Nat) : ParseNCCircuit F n :=
  { size := 1, gate _ := .zero, out := ⟨0, Nat.one_pos⟩ }
/-- Single-variable `ParseNCCircuit` of size `1`. -/
def ParseNCCircuit.ofVar (F : Type*) {n : Nat} (i : Fin n) : ParseNCCircuit F n :=
  { size := 1, gate _ := .var i, out := ⟨0, Nat.one_pos⟩ }
private def ParseNCCircuit.extend {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (k : Nat)
    (extra : ∀ v, C.size ≤ v → v < C.size + k → ParseGate F n v)
    (out : Fin (C.size + k)) : ParseNCCircuit F n :=
  { size := C.size + k
    gate v := if hv : v.val < C.size then C.gate ⟨v.val, hv⟩ else extra v.val (Nat.le_of_not_lt hv) v.isLt
    out := out }
private theorem evalGate_parseSet_of_shift {F : Type*} [Semiring F] {n : Nat}
    (C D : ParseNCCircuit F n) (off : Nat) (hoff : C.size + off ≤ D.size)
    (hgate : ∀ (k : Nat) (hk : k < C.size),
      D.gate ⟨k + off, by omega⟩ =
        (C.gate ⟨k, hk⟩).mapRef (fun a => ⟨a.val + off, Nat.add_lt_add_right a.isLt off⟩)) :
    ∀ (k : Nat) (hk : k < C.size),
      D.evalGate ⟨k + off, by omega⟩ = C.evalGate ⟨k, hk⟩ ∧
      D.parseSet ⟨k + off, by omega⟩ = C.parseSet ⟨k, hk⟩ := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hgD := hgate k hk
      cases hgC : C.gate ⟨k, hk⟩ with
      | zero =>
          simp only [hgC, ParseGate.mapRef] at hgD
          exact ⟨by rw [D.evalGate_zero _ hgD, C.evalGate_zero _ hgC],
            by rw [D.parseSet_zero _ hgD, C.parseSet_zero _ hgC]⟩
      | var i =>
          simp only [hgC, ParseGate.mapRef] at hgD
          exact ⟨by rw [D.evalGate_var _ i hgD, C.evalGate_var _ i hgC],
            by rw [D.parseSet_var _ i hgD, C.parseSet_var _ i hgC]⟩
      | smul c a =>
          simp only [hgC, ParseGate.mapRef] at hgD
          have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          exact ⟨by rw [D.evalGate_smul _ c _ hgD, C.evalGate_smul _ c _ hgC]; exact congrArg (c • ·) iha.1,
            by rw [D.parseSet_smul _ c _ hgD, C.parseSet_smul _ c _ hgC]; exact iha.2⟩
      | add a b =>
          simp only [hgC, ParseGate.mapRef] at hgD
          have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have ihb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          exact ⟨by rw [D.evalGate_add _ _ _ hgD, C.evalGate_add _ _ _ hgC]; exact congrArg₂ (· + ·) iha.1 ihb.1,
            by rw [D.parseSet_add _ _ _ hgD, C.parseSet_add _ _ _ hgC]; exact congrArg₂ (· ∪ ·) iha.2 ihb.2⟩
      | mul a b =>
          simp only [hgC, ParseGate.mapRef] at hgD
          have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have ihb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          exact ⟨by rw [D.evalGate_mul _ _ _ hgD, C.evalGate_mul _ _ _ hgC]; exact congrArg₂ (· * ·) iha.1 ihb.1,
            by rw [D.parseSet_mul _ _ _ hgD, C.parseSet_mul _ _ _ hgC]
               exact congrArg (Finset.image fun p => ParseShape.node p.1 p.2) (congrArg₂ Finset.product iha.2 ihb.2)⟩
private theorem evalGate_parseSet_extend {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) (k : Nat)
    (extra : ∀ v, C.size ≤ v → v < C.size + k → ParseGate F n v)
    (out : Fin (C.size + k)) (j : Nat) (hj : j < C.size) :
    (C.extend k extra out).evalGate ⟨j, by dsimp [ParseNCCircuit.extend]; omega⟩ = C.evalGate ⟨j, hj⟩ ∧
    (C.extend k extra out).parseSet ⟨j, by dsimp [ParseNCCircuit.extend]; omega⟩ = C.parseSet ⟨j, hj⟩ :=
  evalGate_parseSet_of_shift C (C.extend k extra out) 0 (by dsimp [ParseNCCircuit.extend]; omega)
    (fun i hi => by simp only [ParseNCCircuit.extend, Nat.add_zero, hi, ↓reduceDIte]
                    exact (C.gate ⟨i, hi⟩).mapRef_id_eq.symm) j hj
/-- Scalar-multiple combinator on `ParseNCCircuit` (`size = C.size + 1`). -/
def ParseNCCircuit.mapSmul {F : Type*} {n : Nat} (c : F) (C : ParseNCCircuit F n) : ParseNCCircuit F n :=
  C.extend 1 (fun v hv _ => .smul c ⟨C.out.val, lt_of_lt_of_le C.out.isLt hv⟩) ⟨C.size, by omega⟩
private theorem ParseNCCircuit.mapSmul_spec {F : Type*} [Semiring F] {n : Nat}
    (c : F) (C : ParseNCCircuit F n) :
    (C.mapSmul c).size = C.size + 1 ∧ (C.mapSmul c).evalOut = c • C.evalOut ∧
    (C.mapSmul c).parseSet (C.mapSmul c).out = C.parseSet C.out := by
  have hpre := evalGate_parseSet_extend C 1
    (fun v hv _ => .smul c ⟨C.out.val, lt_of_lt_of_le C.out.isLt hv⟩) ⟨C.size, by omega⟩ C.out.val C.out.isLt
  have hg : (C.mapSmul c).gate (C.mapSmul c).out = .smul c ⟨C.out.val, C.out.isLt⟩ := by
    simp [ParseNCCircuit.mapSmul, ParseNCCircuit.extend]
  refine ⟨rfl, ?_, ?_⟩
  · change (C.mapSmul c).evalGate (C.mapSmul c).out = _
    rw [(C.mapSmul c).evalGate_smul _ c _ hg]; exact congrArg (c • ·) hpre.1
  · rw [(C.mapSmul c).parseSet_smul _ c _ hg]; exact hpre.2
/-- Binary combinator on `ParseNCCircuit` (`isMul = true` yields `.mul`, `false` yields `.add`),
with `size = C₁.size + C₂.size + 1`. -/
def ParseNCCircuit.combine {F : Type*} {n : Nat} (isMul : Bool)
    (C₁ C₂ : ParseNCCircuit F n) : ParseNCCircuit F n where
  size := C₁.size + C₂.size + 1
  gate v :=
    if h1 : v.val < C₁.size then C₁.gate ⟨v.val, h1⟩
    else if h2 : v.val < C₁.size + C₂.size then
      (C₂.gate ⟨v.val - C₁.size, by omega⟩).mapRef fun a => ⟨a.val + C₁.size, Nat.lt_sub_iff_add_lt.mp a.isLt⟩
    else
      let o₁ : Fin v.val := ⟨C₁.out.val, by have := C₁.out.isLt; omega⟩
      let o₂ : Fin v.val := ⟨C₂.out.val + C₁.size, by have := C₂.out.isLt; omega⟩
      if isMul then .mul o₁ o₂ else .add o₁ o₂
  out := ⟨C₁.size + C₂.size, by omega⟩
private theorem ParseNCCircuit.combine_spec {F : Type*} [Semiring F] {n : Nat}
    (isMul : Bool) (C₁ C₂ : ParseNCCircuit F n) :
    (C₁.combine isMul C₂).size = C₁.size + C₂.size + 1 ∧
    (C₁.combine isMul C₂).evalOut =
      (if isMul then C₁.evalOut * C₂.evalOut else C₁.evalOut + C₂.evalOut) ∧
    (C₁.combine isMul C₂).parseSet (C₁.combine isMul C₂).out =
      if isMul then (C₁.parseSet C₁.out ×ˢ C₂.parseSet C₂.out).image fun p => .node p.1 p.2
      else C₁.parseSet C₁.out ∪ C₂.parseSet C₂.out := by
  let D := C₁.combine isMul C₂
  have hn1 : ¬ (C₁.size + C₂.size < C₁.size) := by omega
  have hlo1 : C₁.out.val < D.out.val := by have := C₁.out.isLt; dsimp [D, ParseNCCircuit.combine]; omega
  have hlo2 : C₂.out.val + C₁.size < D.out.val := by
    have := C₂.out.isLt; dsimp [D, ParseNCCircuit.combine]; omega
  have hpre1 := evalGate_parseSet_of_shift C₁ D 0 (by dsimp [D, ParseNCCircuit.combine]; omega)
    (fun k hk => by simp only [D, ParseNCCircuit.combine, Nat.add_zero, hk, ↓reduceDIte]
                    exact (C₁.gate ⟨k, hk⟩).mapRef_id_eq.symm) C₁.out.val C₁.out.isLt
  change D.evalGate ⟨C₁.out.val, by dsimp [D, ParseNCCircuit.combine]; omega⟩ = C₁.evalGate C₁.out ∧
    D.parseSet ⟨C₁.out.val, by dsimp [D, ParseNCCircuit.combine]; omega⟩ = C₁.parseSet C₁.out at hpre1
  have hpre2 := evalGate_parseSet_of_shift C₂ D C₁.size (by dsimp [D, ParseNCCircuit.combine]; omega)
    (fun k hk => by simp only [D, ParseNCCircuit.combine, show ¬ (k + C₁.size < C₁.size) by omega,
                      show k + C₁.size < C₁.size + C₂.size by omega, ↓reduceDIte]
                    exact parseGate_mapRef_gate_eq C₂ (by omega) hk (by omega) _ _ fun _ _ => rfl)
    C₂.out.val C₂.out.isLt
  refine ⟨rfl, ?_, ?_⟩ <;> cases isMul
  · have hg : D.gate D.out = .add ⟨C₁.out.val, hlo1⟩ ⟨C₂.out.val + C₁.size, hlo2⟩ := by
      simp [D, ParseNCCircuit.combine, hn1]
    change D.evalGate D.out = C₁.evalGate C₁.out + C₂.evalGate C₂.out
    rw [D.evalGate_add _ _ _ hg, hpre1.1, hpre2.1]
  · have hg : D.gate D.out = .mul ⟨C₁.out.val, hlo1⟩ ⟨C₂.out.val + C₁.size, hlo2⟩ := by
      simp [D, ParseNCCircuit.combine, hn1]
    change D.evalGate D.out = C₁.evalGate C₁.out * C₂.evalGate C₂.out
    rw [D.evalGate_mul _ _ _ hg, hpre1.1, hpre2.1]
  · have hg : D.gate D.out = .add ⟨C₁.out.val, hlo1⟩ ⟨C₂.out.val + C₁.size, hlo2⟩ := by
      simp [D, ParseNCCircuit.combine, hn1]
    change D.parseSet D.out = C₁.parseSet C₁.out ∪ C₂.parseSet C₂.out
    rw [D.parseSet_add _ _ _ hg, hpre1.2, hpre2.2]
  · have hg : D.gate D.out = .mul ⟨C₁.out.val, hlo1⟩ ⟨C₂.out.val + C₁.size, hlo2⟩ := by
      simp [D, ParseNCCircuit.combine, hn1]
    change D.parseSet D.out = (C₁.parseSet C₁.out ×ˢ C₂.parseSet C₂.out).image _
    rw [D.parseSet_mul _ _ _ hg, hpre1.2, hpre2.2]
/-- Compile any `ParseFormula F n` into a `ParseNCCircuit F n` preserving size, evaluation, and
`parseSet`. -/
def ParseFormula.toCircuit {F : Type*} {n : Nat} : ParseFormula F n → ParseNCCircuit F n
  | .zero => ParseNCCircuit.ofZero F n | .var i => ParseNCCircuit.ofVar F i
  | .smul c a => a.toCircuit.mapSmul c
  | .add a b => a.toCircuit.combine false b.toCircuit
  | .mul a b => a.toCircuit.combine true b.toCircuit
/-- Exact specification of `ParseFormula.toCircuit`: `size = φ.size`, `evalOut = φ.eval`, and
`parseSet out = φ.parseSet`. -/
theorem ParseFormula.toCircuit_spec {F : Type*} [Semiring F] {n : Nat} (φ : ParseFormula F n) :
    φ.toCircuit.size = φ.size ∧ φ.toCircuit.evalOut = φ.eval ∧
    φ.toCircuit.parseSet φ.toCircuit.out = φ.parseSet := by
  induction φ with
  | zero => exact ⟨rfl, ParseNCCircuit.evalGate_zero _ _ rfl, ParseNCCircuit.parseSet_zero _ _ rfl⟩
  | var i => exact ⟨rfl, ParseNCCircuit.evalGate_var _ _ i rfl, ParseNCCircuit.parseSet_var _ _ i rfl⟩
  | smul c a ih =>
      have h := ParseNCCircuit.mapSmul_spec c a.toCircuit
      exact ⟨by simp [ParseFormula.toCircuit, ParseFormula.size, h.1, ih.1]; omega,
        by simp [ParseFormula.toCircuit, ParseFormula.eval, h.2.1, ih.2.1],
        by simp [ParseFormula.toCircuit, ParseFormula.parseSet, h.2.2, ih.2.2]⟩
  | add a b iha ihb =>
      have h := ParseNCCircuit.combine_spec false a.toCircuit b.toCircuit
      exact ⟨by simp [ParseFormula.toCircuit, ParseFormula.size, h.1, iha.1, ihb.1]; omega,
        by simp [ParseFormula.toCircuit, ParseFormula.eval, h.2.1, iha.2.1, ihb.2.1],
        by simp [ParseFormula.toCircuit, ParseFormula.parseSet, h.2.2, iha.2.2, ihb.2.2]⟩
  | mul a b iha ihb =>
      have h := ParseNCCircuit.combine_spec true a.toCircuit b.toCircuit
      exact ⟨by simp [ParseFormula.toCircuit, ParseFormula.size, h.1, iha.1, ihb.1]; omega,
        by simp [ParseFormula.toCircuit, ParseFormula.eval, h.2.1, iha.2.1, ihb.2.1],
        by simp [ParseFormula.toCircuit, ParseFormula.parseSet, h.2.2, iha.2.2, ihb.2.2]⟩
/-- Left-comb `ParseShape` of depth `k`. -/
def leftCombShape : Nat → ParseShape
  | 0 => .leaf | k + 1 => .node (leftCombShape k) .leaf
private theorem list_sum_map_finRange {M : Type*} [AddCommMonoid M] :
    ∀ (m : Nat) (f : Fin m → M), ((List.finRange m).map f).sum = ∑ i : Fin m, f i
  | 0, _ => by simp
  | k + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (list_sum_map_finRange k (fun i => f i.succ))
private theorem list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (xs : List α) (g : α → List β) (h : β → M) :
    ((xs.flatMap g).map h).sum = (xs.map fun a => ((g a).map h).sum).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
private def abpLayerFormula {F : Type*} [CommSemiring F] {n d : Nat}
    (B : NCABP F n d) : (k : Nat) → (hk : k < d) → Fin (B.width ⟨k + 1, Nat.succ_lt_succ hk⟩) → ParseFormula F n
  | 0, hk0, q₁ =>
      ParseFormula.sumList ((List.finRange n).map fun i =>
        .smul (∑ q₀ : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩), B.init q₀ * B.edge 0 hk0 i q₀ q₁) (.var i))
  | k + 1, hk, q' =>
      ParseFormula.sumList ((List.finRange (B.width ⟨k + 1, Nat.lt_succ_of_lt hk⟩)).flatMap fun q =>
        (List.finRange n).map fun i =>
          .smul (B.edge (k + 1) hk i q q') (.mul (abpLayerFormula B k (Nat.lt_of_succ_lt hk) q) (.var i)))
private theorem abpLayerFormula_parseSet {F : Type*} [CommSemiring F] {n d : Nat} (B : NCABP F n d) :
    ∀ (k : Nat) (hk : k < d) (q : Fin (B.width ⟨k + 1, Nat.succ_lt_succ hk⟩)),
      (abpLayerFormula B k hk q).parseSet ⊆ {leftCombShape k}
  | 0, _, _ => ParseFormula.parseSet_sumList_subset _ _ fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; simp [ParseFormula.parseSet, leftCombShape]
  | k + 1, hk, _ => ParseFormula.parseSet_sumList_subset _ _ fun x hx => by
      rw [List.mem_flatMap] at hx; rcases hx with ⟨q, _, hx'⟩; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx'
      intro T hT; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hT
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 := abpLayerFormula_parseSet B k (Nat.lt_of_succ_lt hk) q hp1
      simp only [Finset.mem_singleton, ParseFormula.parseSet] at h1 hp2 ⊢
      rw [h1, hp2, leftCombShape]
private theorem abpLayerFormula_eval {F : Type*} [CommSemiring F] {n d : Nat} (B : NCABP F n d) :
    ∀ (k : Nat) (hk : k < d) (q : Fin (B.width ⟨k + 1, Nat.succ_lt_succ hk⟩)),
      (abpLayerFormula B k hk q).eval =
        ∑ u : Fin (k + 1) → Fin n, (B.prefixVec (k + 1) (Nat.succ_le_of_lt hk) u q) • ncMonomial (List.ofFn u) 1
  | 0, hk0, q₁ => by
      dsimp only [abpLayerFormula]; rw [ParseFormula.eval_sumList, List.map_map, list_sum_map_finRange]
      let e1 : Fin n ≃ (Fin 1 → Fin n) :=
        { toFun := fun i _ => i, invFun := fun u => u 0, left_inv := fun _ => rfl,
          right_inv := fun u => funext fun i => by fin_cases i; rfl }
      rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun i _ => ?_
      have hof : List.ofFn (e1 i) = [i] := rfl
      rw [hof]; dsimp [Function.comp_def, ParseFormula.eval]; change _ • ncVar F i = _
      congr 1; dsimp only [NCABP.prefixVec, NCABP.evalPrefix, e1]
      rw [Matrix.one_mul]; simp [vecMul, dotProduct]
  | k + 1, hk, q' => by
      dsimp only [abpLayerFormula]; rw [ParseFormula.eval_sumList]
      let innerFn : Fin (B.width ⟨k + 1, Nat.lt_succ_of_lt hk⟩) → List (ParseFormula F n) := fun q =>
        (List.finRange n).map fun i =>
          .smul (B.edge (k + 1) hk i q q') (.mul (abpLayerFormula B k (Nat.lt_of_succ_lt hk) q) (.var i))
      have hf := list_sum_map_flatMap (List.finRange (B.width ⟨k + 1, Nat.lt_succ_of_lt hk⟩))
        innerFn ParseFormula.eval
      change (((List.finRange _).flatMap innerFn).map ParseFormula.eval).sum = _
      rw [hf, list_sum_map_finRange]; dsimp only [innerFn]
      simp_rw [List.map_map, list_sum_map_finRange, Function.comp_def, ParseFormula.eval,
        abpLayerFormula_eval B k (Nat.lt_of_succ_lt hk), Finset.sum_mul, Finset.smul_sum]
      let eSplit : ((Fin (k + 1) → Fin n) × Fin n) ≃ (Fin (k + 2) → Fin n) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun u => (fun i => u i.castSucc, u ⟨k + 1, Nat.lt_succ_self _⟩)
          left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by simp [Fin.snoc, Nat.le_of_lt_succ j.isLt])
            (by simp [Fin.snoc])
          right_inv := fun u => Fin.snoc_init_self u }
      have hsnoc : ∀ (u : Fin (k + 1) → Fin n) (i : Fin n),
          List.ofFn (Fin.snoc (α := fun _ => Fin n) u i) = List.ofFn u ++ [i] := by
        intro u i; apply List.ext_getElem (by simp); intro j h1 h2; rw [List.getElem_ofFn, List.getElem_append]
        by_cases hj : j < (List.ofFn u).length
        · have hj' : j < k + 1 := by simpa using hj
          simp only [hj, ↓reduceDIte, List.getElem_ofFn, Fin.snoc, hj']; rfl
        · have hj' : j = k + 1 := by simp at h1 hj; omega
          subst hj'; simp [Fin.snoc]
      have hstep : ∀ (u : Fin (k + 1) → Fin n) (i : Fin n),
          B.prefixVec (k + 2) (Nat.succ_le_of_lt hk) (Fin.snoc (α := fun _ => Fin n) u i) q' =
            ∑ q : Fin (B.width ⟨k + 1, Nat.lt_succ_of_lt hk⟩),
              B.prefixVec (k + 1) (Nat.succ_le_of_lt (Nat.lt_of_succ_lt hk)) u q * B.edge (k + 1) hk i q q' := by
        intro u i
        have hcast : (fun j : Fin (k + 1) => Fin.snoc (α := fun _ => Fin n) u i j.castSucc) = u := by
          ext j; simp [Fin.snoc, Nat.le_of_lt_succ j.isLt]
        have hlast : Fin.snoc (α := fun _ => Fin n) u i ⟨k + 1, Nat.lt_succ_self _⟩ = i := by simp [Fin.snoc]
        change (B.init ᵥ* (B.evalPrefix (k + 1) (Nat.le_of_succ_le (Nat.succ_le_of_lt hk))
              (fun j => Fin.snoc (α := fun _ => Fin n) u i j.castSucc) *
              B.edge (k + 1) hk (Fin.snoc (α := fun _ => Fin n) u i ⟨k + 1, Nat.lt_succ_self _⟩))) q' = _
        rw [hcast, hlast]; simp only [vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [NCABP.prefixVec, vecMul, dotProduct]; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      trans ∑ q : Fin (B.width ⟨k + 1, Nat.lt_succ_of_lt hk⟩), ∑ i : Fin n, ∑ u : Fin (k + 1) → Fin n,
          (B.prefixVec (k + 1) (Nat.succ_le_of_lt (Nat.lt_of_succ_lt hk)) u q * B.edge (k + 1) hk i q q') •
            ncMonomial (List.ofFn (Fin.snoc (α := fun _ => Fin n) u i)) (1 : F)
      · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
        rw [Algebra.smul_mul_assoc, ncVar, ncMonomial_mul_ncMonomial, mul_one, smul_smul, hsnoc u i, mul_comm]
      · rw [Finset.sum_comm]
        have hswap : (∑ i : Fin n, ∑ q : Fin (B.width ⟨k + 1, Nat.lt_succ_of_lt hk⟩), ∑ u : Fin (k + 1) → Fin n,
            (B.prefixVec (k + 1) (Nat.succ_le_of_lt (Nat.lt_of_succ_lt hk)) u q * B.edge (k + 1) hk i q q') •
              ncMonomial (List.ofFn (Fin.snoc (α := fun _ => Fin n) u i)) (1 : F)) =
            ∑ i : Fin n, ∑ u : Fin (k + 1) → Fin n, ∑ q : Fin (B.width ⟨k + 1, Nat.lt_succ_of_lt hk⟩),
              (B.prefixVec (k + 1) (Nat.succ_le_of_lt (Nat.lt_of_succ_lt hk)) u q * B.edge (k + 1) hk i q q') •
                ncMonomial (List.ofFn (Fin.snoc (α := fun _ => Fin n) u i)) (1 : F) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, ← hstep u i]; rfl
private theorem ncMonomial_eq_smul_one {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) (c : F) :
    ncMonomial w c = c • ncMonomial w (1 : F) := by
  apply ncCoeff_ext; intro u; simp [ncCoeff_smul, ncCoeff_ncMonomial]
private theorem ncabp_prefixVec_cast {F : Type*} [Semiring F] {n d k : Nat}
    (hk : k ≤ d) (heq : k = d) (B : NCABP F n d) (u : Fin d → Fin n)
    (q : Fin (B.width ⟨d, Nat.lt_succ_self d⟩)) :
    B.prefixVec k hk (fun j => u ⟨j.val, heq ▸ j.isLt⟩)
      (Fin.cast (by congr 1; apply Fin.ext; exact heq.symm) q) = B.prefixVec d (le_refl d) u q := by
  subst heq; rfl
/-- **Strict Hierarchy (`HomogNCABP ⊆ UPT`):**
Every layered homogeneous `NCABP F n d` (`1 ≤ d`) compiles into a left-comb `UPT` circuit
computing `B.evalPoly` identically. -/
theorem homogNCABP_to_upt {F : Type*} [CommSemiring F] {n d : Nat} (hd : 1 ≤ d)
    (B : NCABP F n d) : ∃ C : ParseNCCircuit F n, C.IsUPT ∧ C.evalOut = B.evalPoly := by
  have hd1 : d - 1 < d := by omega
  have heq_d : d - 1 + 1 = d := by omega
  let outForm : ParseFormula F n :=
    ParseFormula.sumList ((List.finRange (B.width ⟨d, Nat.lt_succ_self d⟩)).map fun q =>
      .smul (B.final q) (abpLayerFormula B (d - 1) hd1 (Fin.cast (by congr 1; apply Fin.ext; exact heq_d.symm) q)))
  refine ⟨outForm.toCircuit, ?_, ?_⟩
  · dsimp only [ParseNCCircuit.IsUPT]; rw [outForm.toCircuit_spec.2.2]
    have hsub : outForm.parseSet ⊆ {leftCombShape (d - 1)} :=
      ParseFormula.parseSet_sumList_subset _ _ fun x hx => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact abpLayerFormula_parseSet B (d - 1) hd1 _
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · rw [outForm.toCircuit_spec.2.1]; dsimp only [outForm]
    rw [ParseFormula.eval_sumList, List.map_map, list_sum_map_finRange]
    simp only [Function.comp_def, ParseFormula.eval]
    simp_rw [abpLayerFormula_eval B (d - 1) hd1, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    unfold NCABP.evalPoly
    let hCast : (Fin (d - 1 + 1) → Fin n) ≃ (Fin d → Fin n) :=
      Equiv.piCongrLeft (fun _ => Fin n) (Fin.castOrderIso heq_d).toEquiv
    rw [← Equiv.sum_comp hCast.symm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_smul, ncMonomial_eq_smul_one (List.ofFn u) (B.evalWordCoeff u)]
    have hof : List.ofFn (hCast.symm u) = List.ofFn u := by
      apply List.ext_getElem (by simp [heq_d]); intro i _ _; rw [List.getElem_ofFn, List.getElem_ofFn]; simp [hCast]
    rw [hof]; congr 1
    have hev : ∀ q : Fin (B.width ⟨d, Nat.lt_succ_self d⟩),
        B.prefixVec (d - 1 + 1) (Nat.succ_le_of_lt hd1) (hCast.symm u)
          (Fin.cast (by congr 1; apply Fin.ext; exact heq_d.symm) q) = B.prefixVec d (le_refl d) u q := fun q =>
      ncabp_prefixVec_cast (Nat.succ_le_of_lt hd1) heq_d B u q
    simp_rw [hev]; unfold NCABP.evalWordCoeff NCABP.prefixVec
    simp only [vecMul, dotProduct, mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
/-- Binary-alphabet nested palindrome formula on variables `(a, b : Fin n)` of half-length `r`
(`1 ≤ r`), with `parseSet` equal to a single nested tree `palShape r`. -/
def pairPalFormula (F : Type*) {n : Nat} (a b : Fin n) : Nat → ParseFormula F n
  | 0 => .zero | 1 => .add (.mul (.var a) (.var a)) (.mul (.var b) (.var b))
  | r + 1 => .add (.mul (.var a) (.mul (pairPalFormula F a b r) (.var a)))
               (.mul (.var b) (.mul (pairPalFormula F a b r) (.var b)))
/-- Symmetric palindrome `ParseShape` of half-length `r` (`1 ≤ r`). -/
def palShape : Nat → ParseShape
  | 0 => .leaf | 1 => .node .leaf .leaf | r + 1 => .node .leaf (.node (palShape r) .leaf)
/-- `pairPalFormula F a b r` (`1 ≤ r`) has unique `ParseShape` `{palShape r}`. -/
theorem pairPalFormula_parseSet (F : Type*) {n : Nat} (a b : Fin n) {r : Nat} (hr : 1 ≤ r) :
    (pairPalFormula F a b r).parseSet = {palShape r} := by
  induction r with
  | zero => omega
  | succ k ih => cases k with
    | zero => simp [pairPalFormula, ParseFormula.parseSet, palShape]
    | succ _ => simp only [pairPalFormula, ParseFormula.parseSet, ih (by omega), palShape]; ext T; simp
/-- Exact polynomial evaluation of `pairPalFormula F a b r` (`1 ≤ r`, distinct `a ≠ b`):
it computes `∑ w : Fin r → Bool, ncMonomial (word(w) ++ (word(w)).reverse) 1`. -/
theorem pairPalFormula_eval {F : Type*} [Semiring F] {n : Nat} {a b : Fin n} (hab : a ≠ b)
    {r : Nat} (hr : 1 ≤ r) :
    (pairPalFormula F a b r).eval =
      ∑ w : Fin r → Bool,
        ncMonomial (List.ofFn (fun i => if w i then b else a) ++
          (List.ofFn (fun i => if w i then b else a)).reverse) 1 := by
  have _ := hab
  induction r with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          let eB : Bool ≃ (Fin 1 → Bool) :=
            { toFun := fun c _ => c, invFun := fun t => t 0, left_inv := fun _ => rfl,
              right_inv := fun t => funext fun i => by fin_cases i; rfl }
          change ncVar F a * ncVar F a + ncVar F b * ncVar F b = _
          rw [← Equiv.sum_comp eB, Fintype.sum_bool, add_comm]
          simp [eB, ncVar, ncMonomial_mul_ncMonomial, List.ofFn_succ, List.ofFn_zero]
      | succ m =>
          have ih' := ih (by omega)
          simp only [pairPalFormula, ParseFormula.eval, ih', Finset.sum_mul, Finset.mul_sum,
            ncVar, ncMonomial_mul_ncMonomial, mul_one]
          let eSplit : (Bool × (Fin (m + 1) → Bool)) ≃ (Fin (m + 2) → Bool) :=
            { toFun := fun p => Fin.cons p.1 p.2, invFun := fun f => (f 0, fun i => f i.succ),
              left_inv := fun ⟨_, _⟩ => by ext <;> simp,
              right_inv := fun f => by ext i; exact Fin.cases rfl (fun _ => rfl) i }
          conv_rhs => rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
          congr 1 <;> refine Finset.sum_congr rfl fun g _ => congrArg (fun l => ncMonomial l 1) ?_
          · have hof : (List.ofFn fun i : Fin (m + 2) => if eSplit (false, g) i then b else a) =
                a :: List.ofFn fun i => if g i then b else a := by rw [List.ofFn_succ]; simp [eSplit]
            rw [hof, List.reverse_cons, List.cons_append, List.append_assoc]; rfl
          · have hof : (List.ofFn fun i : Fin (m + 2) => if eSplit (true, g) i then b else a) =
                b :: List.ofFn fun i => if g i then b else a := by rw [List.ofFn_succ]; simp [eSplit]
            rw [hof, List.reverse_cons, List.cons_append, List.append_assoc]; rfl
private def basePalCircuit (F : Type*) {n : Nat} (a b : Fin n) : ParseNCCircuit F n where
  size := 5
  gate v :=
    if _ : v.val = 0 then .var a else if _ : v.val = 1 then .var b
    else if _ : v.val = 2 then .mul ⟨0, by omega⟩ ⟨0, by omega⟩
    else if _ : v.val = 3 then .mul ⟨1, by omega⟩ ⟨1, by omega⟩
    else .add ⟨2, by have := v.isLt; omega⟩ ⟨3, by have := v.isLt; omega⟩
  out := ⟨4, by omega⟩
private def wrapPalExtra {F : Type*} {n : Nat} (a b : Fin n) (C : ParseNCCircuit F n)
    (v : Nat) (hv : C.size ≤ v) (_ : v < C.size + 7) : ParseGate F n v :=
  if _ : v = C.size then .var a else if _ : v = C.size + 1 then .var b
  else if _ : v = C.size + 2 then .mul ⟨C.out.val, lt_of_lt_of_le C.out.isLt hv⟩ ⟨C.size, by omega⟩
  else if _ : v = C.size + 3 then .mul ⟨C.size, by omega⟩ ⟨C.size + 2, by omega⟩
  else if _ : v = C.size + 4 then .mul ⟨C.out.val, lt_of_lt_of_le C.out.isLt hv⟩ ⟨C.size + 1, by omega⟩
  else if _ : v = C.size + 5 then .mul ⟨C.size + 1, by omega⟩ ⟨C.size + 4, by omega⟩
  else .add ⟨C.size + 3, by omega⟩ ⟨C.size + 5, by omega⟩
private def wrapPalStep {F : Type*} {n : Nat} (a b : Fin n) (C : ParseNCCircuit F n) :
    ParseNCCircuit F n :=
  C.extend 7 (wrapPalExtra a b C) ⟨C.size + 6, by omega⟩
private def pairPalCircuit (F : Type*) {n : Nat} (a b : Fin n) : Nat → ParseNCCircuit F n
  | 0 => ParseNCCircuit.ofZero F n
  | 1 => basePalCircuit F a b
  | r + 2 => wrapPalStep a b (pairPalCircuit F a b (r + 1))
private theorem pairPalCircuit_spec (F : Type*) [Semiring F] {n : Nat} (a b : Fin n) :
    ∀ (r : Nat) (_hr : 1 ≤ r),
      (pairPalCircuit F a b r).size ≤ 7 * r ∧
      (pairPalCircuit F a b r).evalOut = (pairPalFormula F a b r).eval ∧
      (pairPalCircuit F a b r).parseSet (pairPalCircuit F a b r).out = (pairPalFormula F a b r).parseSet
  | 0, hr => by omega
  | 1, _ => by
      let B := basePalCircuit F a b
      have h0 : B.gate ⟨0, by change 0 < 5; omega⟩ = .var a := rfl
      have h1 : B.gate ⟨1, by change 1 < 5; omega⟩ = .var b := rfl
      have h2 : B.gate ⟨2, by change 2 < 5; omega⟩ = .mul ⟨0, by change 0 < 2; omega⟩ ⟨0, by change 0 < 2; omega⟩ := rfl
      have h3 : B.gate ⟨3, by change 3 < 5; omega⟩ = .mul ⟨1, by change 1 < 3; omega⟩ ⟨1, by change 1 < 3; omega⟩ := rfl
      have h4 : B.gate B.out = .add ⟨2, by change 2 < 4; omega⟩ ⟨3, by change 3 < 4; omega⟩ := rfl
      dsimp only [pairPalCircuit, ParseNCCircuit.evalOut]
      refine ⟨by dsimp [B, basePalCircuit]; omega, ?_, ?_⟩
      · rw [B.evalGate_add _ _ _ h4, B.evalGate_mul _ _ _ h2, B.evalGate_mul _ _ _ h3,
          B.evalGate_var _ _ h0, B.evalGate_var _ _ h1]; rfl
      · rw [B.parseSet_add _ _ _ h4, B.parseSet_mul _ _ _ h2, B.parseSet_mul _ _ _ h3,
          B.parseSet_var _ _ h0, B.parseSet_var _ _ h1]; rfl
  | k + 2, _ => by
      have ih := pairPalCircuit_spec F a b (k + 1) (by omega)
      let C := pairPalCircuit F a b (k + 1); let D := wrapPalStep a b C; let s := C.size
      have hpre := evalGate_parseSet_extend C 7 (wrapPalExtra a b C) ⟨s + 6, by omega⟩ C.out.val C.out.isLt
      have hDs : D.size = s + 7 := rfl; have hDo : D.out.val = s + 6 := rfl
      have hco2 : C.out.val < s + 2 := lt_trans C.out.isLt (by omega)
      have hco4 : C.out.val < s + 4 := lt_trans C.out.isLt (by omega)
      have hg0 : D.gate ⟨s, hDs ▸ by omega⟩ = .var a := by simp [D, wrapPalStep, ParseNCCircuit.extend, wrapPalExtra, s]
      have hg1 : D.gate ⟨s + 1, hDs ▸ by omega⟩ = .var b :=
        by simp [D, wrapPalStep, ParseNCCircuit.extend, wrapPalExtra, s]
      have hg2 : D.gate ⟨s + 2, hDs ▸ by omega⟩ = .mul ⟨C.out.val, by dsimp; exact hco2⟩ ⟨s, by dsimp; omega⟩ := by
        simp [D, wrapPalStep, ParseNCCircuit.extend, wrapPalExtra, s]
      have hg3 : D.gate ⟨s + 3, hDs ▸ by omega⟩ = .mul ⟨s, by dsimp; omega⟩ ⟨s + 2, by dsimp; omega⟩ := by
        simp [D, wrapPalStep, ParseNCCircuit.extend, wrapPalExtra, s]
      have hg4 : D.gate ⟨s + 4, hDs ▸ by omega⟩ = .mul ⟨C.out.val, by dsimp; exact hco4⟩ ⟨s + 1, by dsimp; omega⟩ := by
        simp [D, wrapPalStep, ParseNCCircuit.extend, wrapPalExtra, s]
      have hg5 : D.gate ⟨s + 5, hDs ▸ by omega⟩ = .mul ⟨s + 1, by dsimp; omega⟩ ⟨s + 4, by dsimp; omega⟩ := by
        simp [D, wrapPalStep, ParseNCCircuit.extend, wrapPalExtra, s]
      have hg6 : D.gate D.out = .add ⟨s + 3, hDo ▸ by omega⟩ ⟨s + 5, hDo ▸ by omega⟩ := by
        simp [D, wrapPalStep, ParseNCCircuit.extend, wrapPalExtra, s]
      dsimp only [pairPalCircuit, ParseNCCircuit.evalOut]
      refine ⟨by dsimp [wrapPalStep, ParseNCCircuit.extend]; have := ih.1; omega, ?_, ?_⟩
      · rw [D.evalGate_add _ _ _ hg6, D.evalGate_mul _ _ _ hg3, D.evalGate_mul _ _ _ hg5,
          D.evalGate_mul _ _ _ hg2, D.evalGate_mul _ _ _ hg4, D.evalGate_var _ _ hg0, D.evalGate_var _ _ hg1]
        have he1 : D.evalGate ⟨C.out.val, lt_trans C.out.isLt (hDs ▸ by omega)⟩ = (pairPalFormula F a b (k + 1)).eval :=
          hpre.1.trans ih.2.1
        change ncVar F a * (D.evalGate ⟨C.out.val, lt_trans C.out.isLt (hDs ▸ by omega)⟩ * ncVar F a) +
            ncVar F b * (D.evalGate ⟨C.out.val, lt_trans C.out.isLt (hDs ▸ by omega)⟩ * ncVar F b) = _
        rw [he1]; rfl
      · rw [D.parseSet_add _ _ _ hg6, D.parseSet_mul _ _ _ hg3, D.parseSet_mul _ _ _ hg5,
          D.parseSet_mul _ _ _ hg2, D.parseSet_mul _ _ _ hg4, D.parseSet_var _ _ hg0, D.parseSet_var _ _ hg1]
        have hp1 : D.parseSet ⟨C.out.val, lt_trans C.out.isLt (hDs ▸ by omega)⟩ =
          (pairPalFormula F a b (k + 1)).parseSet :=
          hpre.2.trans ih.2.2
        change (({ParseShape.leaf} ×ˢ (D.parseSet ⟨C.out.val, lt_trans C.out.isLt (hDs ▸ by omega)⟩ ×ˢ
            {ParseShape.leaf}).image (fun p => ParseShape.node p.1 p.2)).image (fun p => ParseShape.node p.1 p.2)) ∪
          (({ParseShape.leaf} ×ˢ (D.parseSet ⟨C.out.val, lt_trans C.out.isLt (hDs ▸ by omega)⟩ ×ˢ
            {ParseShape.leaf}).image (fun p => ParseShape.node p.1 p.2)).image (fun p => ParseShape.node p.1 p.2)) = _
        rw [hp1]; rfl
/-- Specialization of `pairPalCircuit` on `Fin 2` recovering `ncPal F 2 m` (`1 ≤ m`) in `O(m)` size. -/
def pal01UPTCircuit (F : Type*) (m : Nat) : ParseNCCircuit F 2 :=
  pairPalCircuit F (0 : Fin 2) 1 m
/-- **Strict Hierarchy (`HomogNCABP ⊊ UPT`):**
For every `1 ≤ m` and every field `F`, `pal01UPT F m` is a `UPT` circuit of linear size `≤ 9 * m + 1`
computing `ncPal F 2 m`, whereas any `NCABP F 2 (2 * m)` computing `ncPal F 2 m` requires size
at least `2 ^ m`. -/
theorem ncPal_in_upt_beats_homogNCABP (F : Type*) [Field F] {m : Nat} (hm : 1 ≤ m) :
    (pal01UPTCircuit F m).IsUPT ∧ (pal01UPTCircuit F m).size ≤ 9 * m + 1 ∧
    (pal01UPTCircuit F m).evalOut = ncPal F 2 m ∧
    (∀ B : NCABP F 2 (2 * m), B.evalPoly = ncPal F 2 m → 2 ^ m ≤ B.totalSize) := by
  have hsp := pairPalCircuit_spec F (0 : Fin 2) 1 m hm
  refine ⟨?_, by dsimp [pal01UPTCircuit]; omega, ?_, fun B hB => (nisan91_pal_abp_lb B hB).2⟩
  · dsimp only [ParseNCCircuit.IsUPT, pal01UPTCircuit]; rw [hsp.2.2, pairPalFormula_parseSet F 0 1 hm]; simp
  · dsimp only [pal01UPTCircuit]; rw [hsp.2.1, pairPalFormula_eval (by decide) hm]; unfold ncPal
    let eB : (Fin m → Bool) ≃ (Fin m → Fin 2) := Equiv.piCongrRight fun _ =>
      { toFun := fun b => if b then 1 else 0, invFun := fun i => decide (i = 1)
        left_inv := fun b => by cases b <;> decide, right_inv := fun i => by fin_cases i <;> decide }
    rw [← Equiv.sum_comp eB]; rfl
/-- Repeated power formula `x_v ^ k` (`1 ≤ k`) in `ParseFormula F n`. -/
def varPowFormula (F : Type*) {n : Nat} (v : Fin n) : Nat → ParseFormula F n
  | 0 => .zero
  | 1 => .var v
  | k + 1 => .mul (varPowFormula F v k) (.var v)
private theorem varPowFormula_size_le (F : Type*) {n : Nat} (v : Fin n) (k : Nat) :
    (varPowFormula F v k).size ≤ 2 * k + 1 := by
  induction k with | zero => simp [varPowFormula, ParseFormula.size] | succ m ih =>
    cases m <;> simp_all [varPowFormula, ParseFormula.size]; omega
private theorem varPowFormula_parseSet (F : Type*) {n : Nat} (v : Fin n) {k : Nat} (hk : 1 ≤ k) :
    (varPowFormula F v k).parseSet = {leftCombShape (k - 1)} := by
  induction k with | zero => omega | succ m ih =>
    cases m with | zero => simp [varPowFormula, ParseFormula.parseSet, leftCombShape] | succ r =>
      have ih' := ih (by omega); simp only [varPowFormula, ParseFormula.parseSet, ih']; ext T; simp [leftCombShape]
private theorem varPowFormula_eval {F : Type*} [Semiring F] {n : Nat} (v : Fin n) {k : Nat} (hk : 1 ≤ k) :
    (varPowFormula F v k).eval = ncMonomial (List.replicate k v) 1 := by
  induction k with | zero => omega | succ m ih =>
    cases m with | zero => simp [varPowFormula, ParseFormula.eval, ncVar] | succ r =>
      simp only [varPowFormula, ParseFormula.eval, ih (by omega), ncVar, ncMonomial_mul_ncMonomial,
        one_mul, List.replicate_succ']
/-- Explicit `2-RPT` separating circuit `twoPalSepCircuit F m` (`1 ≤ m`) in `6` variables and
degree `12 * m`: sums `pal01(4m) * x_2^{4m}` and `x_3^{4m} * pal45(4m)` in size `≤ 88 * m + 7`. -/
def twoPalSepFormula (F : Type*) (m : Nat) : ParseFormula F 6 :=
  .add (.mul (pairPalFormula F 0 1 (4 * m)) (varPowFormula F 2 (4 * m)))
       (.mul (varPowFormula F 3 (4 * m)) (pairPalFormula F 4 5 (4 * m)))
/-- Concrete `ParseNCCircuit` realizing `twoPalSepFormula F m` with shared palindrome DAGs. -/
def twoPalSepCircuit (F : Type*) (m : Nat) : ParseNCCircuit F 6 :=
  ((pairPalCircuit F (0 : Fin 6) 1 (4 * m)).combine true (varPowFormula F 2 (4 * m)).toCircuit).combine
    false ((varPowFormula F (3 : Fin 6) (4 * m)).toCircuit.combine true (pairPalCircuit F (4 : Fin 6) 5 (4 * m)))
private theorem twoPalSepCircuit_spec (F : Type*) [Semiring F] {m : Nat} (hm : 1 ≤ m) :
    (twoPalSepCircuit F m).size ≤ 88 * m + 7 ∧ (twoPalSepCircuit F m).evalOut = (twoPalSepFormula F m).eval ∧
    (twoPalSepCircuit F m).parseSet (twoPalSepCircuit F m).out = (twoPalSepFormula F m).parseSet := by
  have h4m : 1 ≤ 4 * m := by omega
  have hp1 := pairPalCircuit_spec F (0 : Fin 6) 1 (4 * m) h4m
  have hp2 := pairPalCircuit_spec F (4 : Fin 6) 5 (4 * m) h4m
  have hv1 := (varPowFormula F (2 : Fin 6) (4 * m)).toCircuit_spec
  have hv2 := (varPowFormula F (3 : Fin 6) (4 * m)).toCircuit_spec
  have hs1 := varPowFormula_size_le F (2 : Fin 6) (4 * m); have hs2 := varPowFormula_size_le F (3 : Fin 6) (4 * m)
  have hc1 := ParseNCCircuit.combine_spec true (pairPalCircuit F (0 : Fin 6) 1 (4 * m))
    (varPowFormula F 2 (4 * m)).toCircuit
  have hc2 := ParseNCCircuit.combine_spec true (varPowFormula F (3 : Fin 6) (4 * m)).toCircuit
    (pairPalCircuit F (4 : Fin 6) 5 (4 * m))
  have hc3 := ParseNCCircuit.combine_spec false
    ((pairPalCircuit F (0 : Fin 6) 1 (4 * m)).combine true (varPowFormula F 2 (4 * m)).toCircuit)
    ((varPowFormula F (3 : Fin 6) (4 * m)).toCircuit.combine true (pairPalCircuit F (4 : Fin 6) 5 (4 * m)))
  refine ⟨by dsimp [twoPalSepCircuit] at *; omega, ?_, ?_⟩ <;> dsimp [twoPalSepCircuit]
  · rw [hc3.2.1, hc1.2.1, hc2.2.1]; simp [hp1.2.1, hp2.2.1, hv1.2.1, hv2.2.1]; rfl
  · rw [hc3.2.2, hc1.2.2, hc2.2.2]; simp [hp1.2.2, hp2.2.2, hv1.2.2, hv2.2.2]; rfl
private def twoPalBlockWord (isFirst : Bool) (m : Nat) (w : Fin (4 * m) → Bool) : List (Fin 6) :=
  if isFirst then
    List.ofFn (fun i => if w i then (1 : Fin 6) else 0) ++
    (List.ofFn (fun i => if w i then (1 : Fin 6) else 0)).reverse ++ List.replicate (4 * m) 2
  else
    List.replicate (4 * m) 3 ++
    (List.ofFn (fun i => if w i then (5 : Fin 6) else 4) ++
      (List.ofFn (fun i => if w i then (5 : Fin 6) else 4)).reverse)
private theorem twoPalBlockWord_length (isFirst : Bool) (m : Nat) (w : Fin (4 * m) → Bool) :
    (twoPalBlockWord isFirst m w).length = 12 * m := by
  cases isFirst <;> simp [twoPalBlockWord] <;> ring
private theorem twoPalBlock_eval (F : Type*) [Semiring F] (isFirst : Bool) {m : Nat} (hm : 1 ≤ m) :
    (if isFirst then ((pairPalFormula F (0 : Fin 6) 1 (4 * m)).mul (varPowFormula F 2 (4 * m))).eval
     else ((varPowFormula F (3 : Fin 6) (4 * m)).mul (pairPalFormula F 4 5 (4 * m))).eval) =
      ∑ w : Fin (4 * m) → Bool, ncMonomial (twoPalBlockWord isFirst m w) (1 : F) := by
  have h4m : 1 ≤ 4 * m := by omega
  cases isFirst
  · simp only [Bool.false_eq_true, ↓reduceIte, ParseFormula.eval, varPowFormula_eval _ h4m,
      pairPalFormula_eval (a := (4 : Fin 6)) (b := 5) (by decide) h4m, Finset.mul_sum, twoPalBlockWord]
    exact Finset.sum_congr rfl fun w _ => by rw [ncMonomial_mul_ncMonomial, one_mul]
  · simp only [↓reduceIte, ParseFormula.eval, varPowFormula_eval _ h4m,
      pairPalFormula_eval (a := (0 : Fin 6)) (b := 1) (by decide) h4m, Finset.sum_mul, twoPalBlockWord]
    exact Finset.sum_congr rfl fun w _ => by rw [ncMonomial_mul_ncMonomial, one_mul]
private theorem twoPalBlockWord_getElem_of (isFirst : Bool) (m : Nat) (w : Fin (4 * m) → Bool)
    (idx : Nat) (hidx : idx < 12 * m) (off : Nat) (c0 c1 cG : Fin 6)
    (hoff : off = if isFirst then 0 else 4 * m) (hc0 : c0 = if isFirst then 0 else 4)
    (hc1 : c1 = if isFirst then 1 else 5) (hcG : cG = if isFirst then 2 else 3) :
    getElem (twoPalBlockWord isFirst m w) idx (by rw [twoPalBlockWord_length]; exact hidx) =
      if h1 : off ≤ idx ∧ idx < off + 4 * m then if w ⟨idx - off, by omega⟩ then c1 else c0
      else if h2 : off + 4 * m ≤ idx ∧ idx < off + 8 * m then
        if w ⟨off + 8 * m - 1 - idx, by omega⟩ then c1 else c0
      else cG := by
  subst hoff hc0 hc1 hcG
  cases isFirst <;> simp only [twoPalBlockWord, Bool.false_eq_true, ↓reduceIte, List.getElem_append,
      List.length_append, List.length_replicate, List.length_ofFn, List.length_reverse,
      List.getElem_replicate, List.getElem_reverse, List.getElem_ofFn]
  · by_cases h1 : 4 * m ≤ idx ∧ idx < 4 * m + 4 * m
    · simp only [h1.1, h1.2, and_self, show ¬ idx < 4 * m by omega, show idx - 4 * m < 4 * m by omega, ↓reduceDIte]
    · by_cases h2 : 4 * m + 4 * m ≤ idx ∧ idx < 4 * m + 8 * m
      · simp only [h1, h2.1, h2.2, and_self, show ¬ idx < 4 * m by omega,
          show ¬ idx - 4 * m < 4 * m by omega, ↓reduceDIte]
        congr 2; exact congrArg w (Fin.ext (by dsimp; omega))
      · simp only [h1, h2, show idx < 4 * m by omega, ↓reduceDIte]
  · by_cases h1 : 0 ≤ idx ∧ idx < 0 + 4 * m
    · simp only [h1.1, h1.2, and_self, show idx < 4 * m + 4 * m by omega, show idx < 4 * m by omega, ↓reduceDIte]
      congr 2
    · by_cases h2 : 0 + 4 * m ≤ idx ∧ idx < 0 + 8 * m
      · simp only [h1, h2.1, h2.2, and_self, show idx < 4 * m + 4 * m by omega,
          show ¬ idx < 4 * m by omega, ↓reduceDIte]
        congr 2; exact congrArg w (Fin.ext (by dsimp; omega))
      · simp only [h1, h2, show ¬ idx < 4 * m + 4 * m by omega, ↓reduceDIte]
private theorem twoPalSep_slice_rank (F : Type*) [Field F] {m : Nat} (hm : 1 ≤ m)
    (isFirst : Bool) {a dS inStart Csize : Nat} (hfit : a + dS ≤ 12 * m)
    (h_in : a ≤ inStart ∧ inStart + m ≤ a + dS)
    (h_half : ((if isFirst then 0 else 4 * m) ≤ inStart ∧ inStart + m ≤ (if isFirst then 0 else 4 * m) + 4 * m) ∨
      ((if isFirst then 0 else 4 * m) + 4 * m ≤ inStart ∧ inStart + m ≤ (if isFirst then 0 else 4 * m) + 8 * m))
    (h_out : (if isFirst then 8 * m else 16 * m) - inStart ≤ a ∨
      a + dS ≤ (if isFirst then 8 * m else 16 * m) - (inStart + m))
    (hcut : (intervalSplitMat (twoPalSepCircuit F m).evalOut (12 * m) a dS).rank ≤ Csize) : 2 ^ m ≤ Csize := by
  have hsp := twoPalSepCircuit_spec F hm
  have hev1 := twoPalBlock_eval F true hm; have hev2 := twoPalBlock_eval F false hm
  simp only [↓reduceIte, Bool.false_eq_true] at hev1 hev2
  let off := if isFirst then 0 else 4 * m; let sym := 2 * off + 8 * m
  let c0 : Fin 6 := if isFirst then 0 else 4; let c1 : Fin 6 := if isFirst then 1 else 5
  let cG : Fin 6 := if isFirst then 2 else 3
  have h_half' : (off ≤ inStart ∧ inStart + m ≤ off + 4 * m) ∨
      (off + 4 * m ≤ inStart ∧ inStart + m ≤ off + 8 * m) := h_half
  have hsym_eq : sym = if isFirst then 8 * m else 16 * m := by cases isFirst <;> dsimp [sym, off] <;> ring
  have hc_ne : c0 ≠ c1 ∧ cG ≠ c0 ∧ cG ≠ c1 := by cases isFirst <;> decide
  let wBase : (Fin m → Bool) → Nat → Fin 6 := fun u pos =>
    if ¬ (off ≤ pos ∧ pos < off + 8 * m) then cG
    else if h1 : inStart ≤ pos ∧ pos < inStart + m then if u ⟨pos - inStart, by omega⟩ then c1 else c0
    else if h2 : sym - (inStart + m) ≤ pos ∧ pos < sym - inStart then
      if u ⟨(sym - 1 - pos) - inStart, by omega⟩ then c1 else c0
    else c0
  let wBool : (Fin m → Bool) → Fin (4 * m) → Bool := fun u i =>
    let pos := if inStart + m ≤ off + 4 * m then off + i.val else off + 8 * m - 1 - i.val
    if h : inStart ≤ pos ∧ pos < inStart + m then u ⟨pos - inStart, by omega⟩ else false
  have hpal_match : ∀ u : Fin m → Bool,
      (List.ofFn fun idx : Fin (12 * m) => wBase u idx.val) = twoPalBlockWord isFirst m (wBool u) := by
    intro u; apply List.ext_getElem (by simp [twoPalBlockWord_length]); intro idx h1 _
    have hidx : idx < 12 * m := by simp at h1; exact h1
    rw [List.getElem_ofFn, twoPalBlockWord_getElem_of isFirst m (wBool u) idx hidx off c0 c1 cG rfl rfl rfl rfl]
    dsimp only [wBase]
    by_cases hoff : off ≤ idx ∧ idx < off + 8 * m
    · simp only [hoff.1, hoff.2, and_self, not_true_eq_false, ↓reduceIte]
      by_cases h1st : idx < off + 4 * m
      · simp only [h1st, and_self, ↓reduceDIte]
        rcases h_half' with ⟨_, hlo⟩ | ⟨hhi, _⟩
        · by_cases hin : inStart ≤ idx ∧ idx < inStart + m
          · simp only [hin.1, hin.2, ↓reduceDIte, wBool, hlo, ↓reduceIte,
              show inStart ≤ off + (idx - off) ∧ off + (idx - off) < inStart + m by omega, and_self]
            congr 2; exact congrArg u (Fin.ext (by dsimp; omega))
          · simp only [hin, show ¬ (sym - (inStart + m) ≤ idx ∧ idx < sym - inStart) by dsimp [sym]; omega,
              ↓reduceDIte, wBool, hlo, show ¬ (inStart ≤ off + (idx - off) ∧ off + (idx - off) < inStart + m) by omega,
              Bool.false_eq_true, ↓reduceIte]
        · have hns : ¬ (inStart + m ≤ off + 4 * m) := by omega
          have hnin : ¬ (inStart ≤ idx ∧ idx < inStart + m) := by omega
          by_cases hmir : sym - (inStart + m) ≤ idx ∧ idx < sym - inStart
          · simp only [hnin, hmir.1, hmir.2, and_self, ↓reduceDIte, wBool, hns, ↓reduceIte,
              show inStart ≤ off + 8 * m - 1 - (idx - off) ∧ off + 8 * m - 1 - (idx - off) < inStart + m by
                dsimp [sym] at hmir; omega]
            congr 2; exact congrArg u (Fin.ext (by dsimp [sym]; omega))
          · simp only [hnin, hmir, ↓reduceDIte, wBool, hns,
              show ¬ (inStart ≤ off + 8 * m - 1 - (idx - off) ∧ off + 8 * m - 1 - (idx - off) < inStart + m) by
                dsimp [sym] at hmir; omega, Bool.false_eq_true, ↓reduceIte]
      · simp only [h1st, and_false, show off + 4 * m ≤ idx by omega, and_self, ↓reduceDIte]
        rcases h_half' with ⟨_, hlo⟩ | ⟨hhi, _⟩
        · have hnin : ¬ (inStart ≤ idx ∧ idx < inStart + m) := by omega
          by_cases hmir : sym - (inStart + m) ≤ idx ∧ idx < sym - inStart
          · simp only [hnin, hmir.1, hmir.2, and_self, ↓reduceDIte, wBool, hlo, ↓reduceIte,
              show inStart ≤ off + (off + 8 * m - 1 - idx) ∧ off + (off + 8 * m - 1 - idx) < inStart + m by
                dsimp [sym] at hmir; omega]
            congr 2; exact congrArg u (Fin.ext (by dsimp [sym]; omega))
          · simp only [hnin, hmir, ↓reduceDIte, wBool, hlo,
              show ¬ (inStart ≤ off + (off + 8 * m - 1 - idx) ∧ off + (off + 8 * m - 1 - idx) < inStart + m) by
                dsimp [sym] at hmir; omega, Bool.false_eq_true, ↓reduceIte]
        · have hns : ¬ (inStart + m ≤ off + 4 * m) := by omega
          have hnm : ¬ (sym - (inStart + m) ≤ idx ∧ idx < sym - inStart) := by dsimp [sym]; omega
          by_cases hin : inStart ≤ idx ∧ idx < inStart + m
          · simp only [hin.1, hin.2, ↓reduceDIte, wBool, hns, ↓reduceIte,
              show inStart ≤ off + 8 * m - 1 - (off + 8 * m - 1 - idx) ∧
                off + 8 * m - 1 - (off + 8 * m - 1 - idx) < inStart + m by omega, and_self]
            congr 2; exact congrArg u (Fin.ext (by dsimp; omega))
          · simp only [hin, hnm, ↓reduceDIte, wBool, hns,
              show ¬ (inStart ≤ off + 8 * m - 1 - (off + 8 * m - 1 - idx) ∧
                off + 8 * m - 1 - (off + 8 * m - 1 - idx) < inStart + m) by omega, Bool.false_eq_true, ↓reduceIte]
    · simp only [hoff, not_false_eq_true, ↓reduceIte, show ¬ (off ≤ idx ∧ idx < off + 4 * m) by omega,
        show ¬ (off + 4 * m ≤ idx ∧ idx < off + 8 * m) by omega, ↓reduceDIte]
  let rowFn : (Fin m → Bool) → (Fin a → Fin 6) × (Fin (12 * m - (a + dS)) → Fin 6) :=
    fun v => (fun i => wBase v i.val, fun j => wBase v (a + dS + j.val))
  let colFn : (Fin m → Bool) → (Fin dS → Fin 6) := fun u i => wBase u (a + i.val)
  let sub := (intervalSplitMat (twoPalSepCircuit F m).evalOut (12 * m) a dS).submatrix rowFn colFn
  have hsub_one : sub = 1 := by
    ext v u; simp only [sub, Matrix.submatrix_apply, intervalSplitMat, Matrix.one_apply, rowFn, colFn]
    let wMix : List (Fin 6) := List.ofFn (fun i : Fin a => wBase v i.val) ++
      List.ofFn (fun i : Fin dS => wBase u (a + i.val)) ++
      List.ofFn (fun j : Fin (12 * m - (a + dS)) => wBase v (a + dS + j.val))
    have hwMix_len : wMix.length = 12 * m := by dsimp [wMix]; simp; omega
    have hwMix_half : ∀ idx (hidx : idx < 12 * m), wMix[idx]'(by rw [hwMix_len]; exact hidx) =
        if inStart ≤ idx ∧ idx < inStart + m then wBase u idx
        else if sym - (inStart + m) ≤ idx ∧ idx < sym - inStart then wBase v idx else wBase u idx := by
      intro idx hidx; rw [list_ofFn3_getElem _ _ _ idx (by omega)]
      by_cases ha : idx < a
      · have hnot : ¬ (inStart ≤ idx ∧ idx < inStart + m) := by omega
        simp only [ha, ↓reduceDIte, hnot, ↓reduceIte]
        by_cases hmir : sym - (inStart + m) ≤ idx ∧ idx < sym - inStart
        · simp [hmir]
        · dsimp [wBase]; simp only [hnot, hmir, ↓reduceDIte, ↓reduceIte]
      · by_cases hab : idx < a + dS
        · have hnm : ¬ (sym - (inStart + m) ≤ idx ∧ idx < sym - inStart) := by
            rw [hsym_eq]; rcases h_out with h1 | h2 <;> omega
          simp only [ha, hab, ↓reduceDIte, show a + (idx - a) = idx by omega, hnm, ↓reduceIte]; split_ifs <;> rfl
        · have hnot : ¬ (inStart ≤ idx ∧ idx < inStart + m) := by omega
          simp only [ha, hab, ↓reduceDIte, show a + dS + (idx - (a + dS)) = idx by omega, hnot, ↓reduceIte]
          by_cases hmir : sym - (inStart + m) ≤ idx ∧ idx < sym - inStart
          · simp [hmir]
          · dsimp [wBase]; simp only [hnot, hmir, ↓reduceDIte, ↓reduceIte]
    have hother_zero :
        ncCoeff wMix (∑ w : Fin (4 * m) → Bool, ncMonomial (twoPalBlockWord (!isFirst) m w) (1 : F)) = 0 := by
      rw [ncCoeff_sum]; apply Finset.sum_eq_zero; intro w _; rw [ncCoeff_ncMonomial]
      have hne : twoPalBlockWord (!isFirst) m w ≠ wMix := fun heq => by
        let chkPos := if isFirst then 12 * m - 1 else 0
        have hchk_lt : chkPos < 12 * m := by cases isFirst <;> dsimp [chkPos] <;> omega
        have heq_chk := congrArg (fun l => l[chkPos]?) heq
        rw [List.getElem?_eq_getElem (by rw [twoPalBlockWord_length]; exact hchk_lt),
          List.getElem?_eq_getElem (by omega)] at heq_chk
        have hno : ¬ (off ≤ chkPos ∧ chkPos < off + 8 * m) := by cases isFirst <;> dsimp [off, chkPos] <;> omega
        let twO := twoPalBlockWord (!isFirst) m w
        have htwO : twO[chkPos]'(by rw [twoPalBlockWord_length]; exact hchk_lt) = cG := by
          have hval := Option.some.inj heq_chk; rw [hwMix_half chkPos hchk_lt] at hval
          exact hval.trans (by split_ifs <;> simp [wBase, hno])
        rw [twoPalBlockWord_getElem_of (!isFirst) m w chkPos hchk_lt (if !isFirst then 0 else 4 * m)
          (if !isFirst then 0 else 4) (if !isFirst then 1 else 5) (if !isFirst then 2 else 3) rfl rfl rfl rfl] at htwO
        cases isFirst
        · have h1 : 0 ≤ chkPos ∧ chkPos < 0 + 4 * m := by dsimp [chkPos]; omega
          simp only [Bool.not_false, ↓reduceIte, chkPos, cG, h1.1, h1.2, and_self, ↓reduceDIte] at htwO
          cases hwb : w ⟨0, by omega⟩ <;> simp [hwb] at htwO
        · have hcp : chkPos = 12 * m - 1 := rfl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, cG,
            show ¬ (4 * m ≤ chkPos ∧ chkPos < 4 * m + 4 * m) by
            rw [hcp]; omega, show 4 * m + 4 * m ≤ chkPos ∧ chkPos < 4 * m + 8 * m by rw [hcp]; omega,
            and_self, ↓reduceDIte] at htwO
          cases hwb : w ⟨4 * m + 8 * m - 1 - chkPos, by rw [hcp]; omega⟩ <;> simp [hwb] at htwO
      simp [hne]
    have hev_mix : ncCoeff wMix (twoPalSepCircuit F m).evalOut =
        ∑ w : Fin (4 * m) → Bool, ncCoeff wMix (ncMonomial (twoPalBlockWord isFirst m w) (1 : F)) := by
      rw [hsp.2.1, twoPalSepFormula, ParseFormula.eval, hev1, hev2]
      cases isFirst
      · change ncCoeff wMix ((∑ w, ncMonomial (twoPalBlockWord (!false) m w) 1) +
            ∑ w, ncMonomial (twoPalBlockWord false m w) 1) = _
        rw [ncCoeff_add, hother_zero, zero_add, ncCoeff_sum]
      · change ncCoeff wMix ((∑ w, ncMonomial (twoPalBlockWord true m w) 1) +
            ∑ w, ncMonomial (twoPalBlockWord (!true) m w) 1) = _
        rw [ncCoeff_add, hother_zero, add_zero, ncCoeff_sum]
    rw [hev_mix]
    by_cases hvu : v = u
    · subst hvu
      have hw_eq : wMix = List.ofFn (fun idx : Fin (12 * m) => wBase v idx.val) :=
        List.ext_getElem (by rw [hwMix_len, List.length_ofFn]) fun idx _ h2 => by
          rw [List.getElem_ofFn, hwMix_half idx (by simp at h2; exact h2)]; split_ifs <;> rfl
      rw [hw_eq, hpal_match v]; simp only [↓reduceIte]; rw [Finset.sum_eq_single (wBool v)]
      · simp [ncCoeff_ncMonomial]
      · intro w _ hw; rw [ncCoeff_ncMonomial]
        have hne : twoPalBlockWord isFirst m w ≠ twoPalBlockWord isFirst m (wBool v) :=
          fun heq => hw (funext fun i => by
          have hpos : off + i.val < 12 * m := by cases isFirst <;> dsimp [off] <;> omega
          have he := congrArg (fun l => l[off + i.val]?) heq
          rw [List.getElem?_eq_getElem (by rw [twoPalBlockWord_length]; exact hpos),
            List.getElem?_eq_getElem (by rw [twoPalBlockWord_length]; exact hpos)] at he
          have htw := Option.some.inj he
          rw [twoPalBlockWord_getElem_of isFirst m w (off + i.val) hpos off c0 c1 cG rfl rfl rfl rfl,
            twoPalBlockWord_getElem_of isFirst m (wBool v) (off + i.val) hpos off c0 c1 cG rfl rfl rfl rfl] at htw
          simp only [show off ≤ off + i.val ∧ off + i.val < off + 4 * m by omega, and_self, ↓reduceDIte] at htw
          rw [show (⟨off + i.val - off, by omega⟩ : Fin (4 * m)) = i from Fin.ext (by dsimp; omega)] at htw
          cases h1b : w i <;> cases h2b : wBool v i <;> simp [h1b, h2b] at htw ⊢
          · exact absurd htw hc_ne.1
          · exact absurd htw hc_ne.1.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hvu, ↓reduceIte]; apply Finset.sum_eq_zero; intro w _; rw [ncCoeff_ncMonomial]
      have hne : twoPalBlockWord isFirst m w ≠ wMix := fun heq => hvu (funext fun k => by
        let pos1 := inStart + k.val; let pos2 := sym - 1 - pos1
        have hp1_lt : pos1 < 12 * m :=
          by cases isFirst <;> rcases h_half with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [off, pos1] at * <;> omega
        have hp2_lt : pos2 < 12 * m :=
          by cases isFirst <;> rcases h_half with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [off, sym, pos1, pos2] at * <;> omega
        have he1 := congrArg (fun l => l[pos1]?) heq; have he2 := congrArg (fun l => l[pos2]?) heq
        rw [List.getElem?_eq_getElem (by rw [twoPalBlockWord_length]; exact hp1_lt),
          List.getElem?_eq_getElem (by rw [hwMix_len]; exact hp1_lt)] at he1
        rw [List.getElem?_eq_getElem (by rw [twoPalBlockWord_length]; exact hp2_lt),
          List.getElem?_eq_getElem (by rw [hwMix_len]; exact hp2_lt)] at he2
        let tw := twoPalBlockWord isFirst m w
        have hv1 : tw[pos1]'(by rw [twoPalBlockWord_length]; exact hp1_lt) =
            wMix[pos1]'(by rw [hwMix_len]; exact hp1_lt) := Option.some.inj he1
        have hv2 : tw[pos2]'(by rw [twoPalBlockWord_length]; exact hp2_lt) =
            wMix[pos2]'(by rw [hwMix_len]; exact hp2_lt) := Option.some.inj he2
        have h1_rhs : wMix[pos1]'(by rw [hwMix_len]; exact hp1_lt) = if u k then c1 else c0 := by
          rw [hwMix_half pos1 hp1_lt]
          simp only [show inStart ≤ pos1 ∧ pos1 < inStart + m by dsimp [pos1]; omega,
            show off ≤ pos1 ∧ pos1 < off + 8 * m by rcases h_half' with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [pos1] at * <;> omega,
            and_self, ↓reduceIte, wBase, not_true_eq_false, ↓reduceDIte]
          congr 2; exact congrArg u (Fin.ext (by dsimp [pos1]; omega))
        have h2_rhs : wMix[pos2]'(by rw [hwMix_len]; exact hp2_lt) = if v k then c1 else c0 := by
          rw [hwMix_half pos2 hp2_lt]
          simp only [show ¬ (inStart ≤ pos2 ∧ pos2 < inStart + m) by
              rcases h_half' with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [sym, pos1, pos2] at * <;> omega,
            show sym - (inStart + m) ≤ pos2 ∧ pos2 < sym - inStart by dsimp [pos2, pos1]; omega,
            show off ≤ pos2 ∧ pos2 < off + 8 * m by
              rcases h_half' with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [sym, pos1, pos2] at * <;> omega,
            and_self, ↓reduceIte, wBase, not_true_eq_false, ↓reduceDIte]
          congr 2; exact congrArg v (Fin.ext (by dsimp [pos2, pos1]; omega))
        have hpal_eq : tw[pos1]'(by rw [twoPalBlockWord_length]; exact hp1_lt) =
            tw[pos2]'(by rw [twoPalBlockWord_length]; exact hp2_lt) := by
          rw [twoPalBlockWord_getElem_of isFirst m w pos1 hp1_lt off c0 c1 cG rfl rfl rfl rfl,
            twoPalBlockWord_getElem_of isFirst m w pos2 hp2_lt off c0 c1 cG rfl rfl rfl rfl]
          rcases h_half' with ⟨_, _⟩ | ⟨_, _⟩
          · simp only [show off ≤ pos1 ∧ pos1 < off + 4 * m by dsimp [pos1]; omega,
              show ¬ (off ≤ pos2 ∧ pos2 < off + 4 * m) by dsimp [sym, pos2, pos1]; omega,
              show off + 4 * m ≤ pos2 ∧ pos2 < off + 8 * m by dsimp [sym, pos2, pos1]; omega, and_self, ↓reduceDIte]
            exact congrArg (fun j => if w j then c1 else c0) (Fin.ext (by dsimp [sym, pos2, pos1]; omega))
          · simp only [show ¬ (off ≤ pos1 ∧ pos1 < off + 4 * m) by dsimp [pos1]; omega,
              show off + 4 * m ≤ pos1 ∧ pos1 < off + 8 * m by dsimp [pos1]; omega,
              show off ≤ pos2 ∧ pos2 < off + 4 * m by dsimp [sym, pos2, pos1]; omega, and_self, ↓reduceDIte]
            exact congrArg (fun j => if w j then c1 else c0) (Fin.ext (by dsimp [sym, pos2, pos1]; omega))
        have hvu_val : (if u k then c1 else c0) = if v k then c1 else c0 :=
          by rw [← h1_rhs, ← h2_rhs, ← hv1, ← hv2, hpal_eq]
        cases hvk : v k <;> cases huk : u k <;> simp [hvk, huk] at hvu_val ⊢
        · exact absurd hvu_val hc_ne.1.symm
        · exact absurd hvu_val hc_ne.1)
      simp [hne]
  have hrk := Matrix.rank_submatrix_le (intervalSplitMat (twoPalSepCircuit F m).evalOut (12 * m) a dS) rowFn colFn
  rw [show sub =
    (intervalSplitMat (twoPalSepCircuit F m).evalOut (12 * m) a dS).submatrix rowFn colFn from rfl] at hsub_one
  rw [hsub_one, Matrix.rank_one] at hrk; exact le_trans (by simpa using hrk) hcut
/-- **Strict Hierarchy (`UPT ⊊ 2-RPT` Exponential Separation, `twoPalSep_in_2rpt_beats_upt`):**
Over **every** field `F` and every `1 ≤ m`:
1. `twoPalSepCircuit F m` is a `2-RPT` circuit (`IsKRPT 2`) of linear size `≤ 88 * m + 7` computing
   degree-`12 * m` polynomial `P₁ + P₂`.
2. Every `UPT` circuit `C` computing `(twoPalSepCircuit F m).evalOut` requires exponential size
   `2 ^ m ≤ C.size`. -/
theorem twoPalSep_in_2rpt_beats_upt (F : Type*) [Field F] {m : Nat} (hm : 1 ≤ m) :
    (twoPalSepCircuit F m).IsKRPT 2 ∧ (twoPalSepCircuit F m).size ≤ 88 * m + 7 ∧
    (twoPalSepCircuit F m).evalOut ≠ 0 ∧
    ∀ C : ParseNCCircuit F 6, C.IsUPT → C.evalOut = (twoPalSepCircuit F m).evalOut → 2 ^ m ≤ C.size := by
  have hsp := twoPalSepCircuit_spec F hm; have h4m : 1 ≤ 4 * m := by omega
  let wTest : List (Fin 6) := List.replicate (4 * m) (0 : Fin 6) ++ List.replicate (4 * m) 0 ++ List.replicate (4 * m) 2
  have htest_coeff : ncCoeff wTest (twoPalSepCircuit F m).evalOut = 1 := by
    have hev1 := twoPalBlock_eval F true hm; have hev2 := twoPalBlock_eval F false hm
    simp only [↓reduceIte, Bool.false_eq_true] at hev1 hev2
    rw [hsp.2.1, twoPalSepFormula, ParseFormula.eval, hev1, hev2, ncCoeff_add, ncCoeff_sum, ncCoeff_sum]
    have h1 : (∑ w : Fin (4 * m) → Bool, ncCoeff wTest (ncMonomial (twoPalBlockWord true m w) (1 : F))) = 1 := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · have hrep : (List.ofFn fun _ : Fin (4 * m) => (0 : Fin 6)) = List.replicate (4 * m) 0 :=
          List.ext_getElem (by simp) fun _ _ _ => by simp
        rw [show twoPalBlockWord true m (fun _ => false) = wTest by
          simp only [twoPalBlockWord, ↓reduceIte, Bool.false_eq_true]; rw [hrep, List.reverse_replicate],
          ncCoeff_ncMonomial]; simp
      · intro w _ hw; rw [ncCoeff_ncMonomial]
        have hne : twoPalBlockWord true m w ≠ wTest := fun heq => hw (funext fun i => by
          have he := congrArg (fun l => l[i.val]?) (List.append_inj_left (List.append_inj_left heq (by simp)) (by simp))
          simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, List.getElem?_replicate, ↓reduceIte,
            Option.some.injEq] at he
          cases hwi : w i <;> simp [hwi] at he ⊢)
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ w : Fin (4 * m) → Bool, ncCoeff wTest (ncMonomial (twoPalBlockWord false m w) (1 : F))) = 0 :=
      Finset.sum_eq_zero fun w _ => by
        rw [ncCoeff_ncMonomial]; exact ite_eq_right_iff.mpr fun heq => by
          have h0 := congrArg (fun l => l[0]?) heq; have h4m_pos : 0 < 4 * m := by omega
          simp only [twoPalBlockWord, wTest, Bool.false_eq_true, ↓reduceIte, List.getElem?_append_left,
            List.length_replicate, List.length_append, h4m_pos, List.getElem?_replicate,
            Option.some.injEq, Nat.lt_add_right] at h0
          exact absurd h0 (by decide)
    rw [h1, h2, add_zero]
  refine ⟨?_, hsp.1, fun hz => by rw [hz, ncCoeff_zero] at htest_coeff; exact one_ne_zero htest_coeff.symm, ?_⟩
  · dsimp only [ParseNCCircuit.IsKRPT]; rw [hsp.2.2]
    simp only [twoPalSepFormula, ParseFormula.parseSet, pairPalFormula_parseSet F (0 : Fin 6) 1 h4m,
      pairPalFormula_parseSet F (4 : Fin 6) 5 h4m, varPowFormula_parseSet F (2 : Fin 6) h4m,
      varPowFormula_parseSet F (3 : Fin 6) h4m, Finset.singleton_product_singleton, Finset.image_singleton]
    exact (Finset.card_union_le _ _).trans (by simp)
  · intro C hUPT hC
    by_cases hemp : C.parseSet C.out = ∅
    · exfalso; rw [← hC, C.evalOut_eq_zero_of_parseSet_empty hemp, ncCoeff_zero] at htest_coeff
      exact one_ne_zero htest_coeff.symm
    · obtain ⟨T, hT⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsing : C.parseSet C.out = {T} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hT, fun T' hT' => by
        by_contra hne; have := Finset.one_lt_card.mpr ⟨T, hT, T', hT', fun h => hne h.symm⟩
        exact absurd hUPT (by dsimp [ParseNCCircuit.IsUPT]; omega)⟩
      have hhom_T : IsHomogNCPoly T.deg (twoPalSepCircuit F m).evalOut := by
        rw [← hC, ParseNCCircuit.evalOut, C.evalGate_eq_sum_parseSet C.out, hsing, Finset.sum_singleton]
        exact (C.evalShapeGate_spec C.out T).1
      have hdeg : T.deg = 12 * m := by
        have hw := hhom_T wTest (by rw [htest_coeff]; exact one_ne_zero)
        have hlen : wTest.length = 12 * m := by simp [wTest]; ring
        rw [hlen] at hw; exact hw.symm
      obtain ⟨c, S, hplug, hlb_S, hub_S⟩ := parseShape_balanced_subtree T (by omega)
      have hcut := upt_intervalSplitMat_rank_le C hUPT c S (hplug.symm ▸ hT); rw [hC, hplug, hdeg] at hcut
      let a := c.leftDeg; let b := a + S.deg
      have hfit : b ≤ 12 * m := by have hd := c.plug_deg S; rw [hplug, hdeg] at hd; dsimp [b, a]; omega
      have hda : 4 * m < b - a := by rw [hdeg] at hlb_S; dsimp [b, a]; omega
      have hdb : b - a ≤ 8 * m := by rw [hdeg] at hub_S; dsimp [b, a]; omega
      by_cases ha3 : a ≤ 3 * m
      · by_cases hab7 : a + b ≤ 7 * m
        · exact twoPalSep_slice_rank F hm true (inStart := a) hfit ⟨le_refl a, by omega⟩
            (Or.inl (by simp; omega)) (Or.inr (by simp; omega)) hcut
        · exact twoPalSep_slice_rank F hm false (inStart := 4 * m) hfit ⟨by omega, by omega⟩
            (Or.inl (by simp; omega)) (Or.inr (by simp; omega)) hcut
      · by_cases ha4 : a ≤ 4 * m
        · exact twoPalSep_slice_rank F hm true (inStart := 6 * m) hfit ⟨by omega, by omega⟩
            (Or.inr (by simp; omega)) (Or.inl (by simp; omega)) hcut
        · by_cases ha7 : a ≤ 7 * m
          · exact twoPalSep_slice_rank F hm true (inStart := a) hfit ⟨le_refl a, by omega⟩
              (Or.inr (by simp; omega)) (Or.inl (by simp; omega)) hcut
          · exact twoPalSep_slice_rank F hm false (inStart := 10 * m) hfit ⟨by omega, by omega⟩
              (Or.inr (by simp; omega)) (Or.inl (by simp; omega)) hcut

/-! ## Section 3: Multi-Tree `k`-RPT Lower Bounds & `n^{Ω(log d)}` `VNP` Separation -/
/-- Leaf-position interval `[c.leftDeg, c.leftDeg + S.deg)` in `Fin d` covered by `S` inside
context `c`. -/
def shapeInterval {d : Nat} (c : ShapeCtxt) (S : ParseShape) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => c.leftDeg ≤ i.val ∧ i.val < c.leftDeg + S.deg
private theorem shapeWt_finset_eq {d : Nat} (U : Finset (Fin d)) :
    ∀ (S : ParseShape) (off : Nat), off + S.deg ≤ d →
      shapeWt (U.image Fin.val) off S =
        (U.filter fun i : Fin d => off ≤ i.val ∧ i.val < off + S.deg).card
  | .leaf, off, h => by
      have hld : ParseShape.leaf.deg = 1 := rfl
      rw [hld] at h ⊢; dsimp only [shapeWt]
      let i0 : Fin d := ⟨off, by omega⟩
      by_cases hi : i0 ∈ U
      · have hmem : off ∈ U.image Fin.val := Finset.mem_image.mpr ⟨i0, hi, rfl⟩
        have hflt : U.filter (fun i : Fin d => off ≤ i.val ∧ i.val < off + 1) = {i0} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h1, h2⟩ => Fin.ext (by dsimp [i0]; omega),
            fun he => he ▸ ⟨hi, le_refl _, by dsimp [i0]; omega⟩⟩
        simp only [hmem, ↓reduceIte, hflt, Finset.card_singleton]
      · have hnmem : off ∉ U.image Fin.val := by
          rw [Finset.mem_image, not_exists]; rintro j ⟨hj, hjv⟩
          have hj0 : j = i0 := Fin.ext (by dsimp [i0]; exact hjv)
          exact hi (hj0 ▸ hj)
        have hflt : U.filter (fun i : Fin d => off ≤ i.val ∧ i.val < off + 1) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hj h1 h2; have hj0 : j = i0 := Fin.ext (by dsimp [i0]; omega); exact hi (hj0 ▸ hj)
        simp only [hnmem, ↓reduceIte, hflt, Finset.card_empty]
  | .node l r, off, h => by
      have hnd : (ParseShape.node l r).deg = l.deg + r.deg := rfl
      dsimp only [shapeWt]
      rw [shapeWt_finset_eq U l off (by omega), shapeWt_finset_eq U r (off + l.deg) (by omega)]
      have hlt : ∀ i : Fin d, (off ≤ i.val ∧ i.val < off + (ParseShape.node l r).deg) ↔
          (off ≤ i.val ∧ i.val < off + l.deg) ∨
          (off + l.deg ≤ i.val ∧ i.val < off + l.deg + r.deg) := fun i => by rw [hnd]; omega
      have hpart : U.filter (fun i : Fin d => off ≤ i.val ∧ i.val < off + (ParseShape.node l r).deg) =
          U.filter (fun i : Fin d => off ≤ i.val ∧ i.val < off + l.deg) ∪
          U.filter (fun i : Fin d => off + l.deg ≤ i.val ∧ i.val < off + l.deg + r.deg) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union, hlt]; tauto
      have hdisj : Disjoint
          (U.filter fun i : Fin d => off ≤ i.val ∧ i.val < off + l.deg)
          (U.filter fun i : Fin d => off + l.deg ≤ i.val ∧ i.val < off + l.deg + r.deg) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
private theorem shapeWt_univ_fin {d : Nat} (U : Finset (Fin d)) {T : ParseShape}
    (hdeg : T.deg = d) : shapeWt (U.image Fin.val) 0 T = U.card := by
  rw [shapeWt_finset_eq U T 0 (by omega), hdeg, Nat.zero_add]
  congr 1; ext i; simp only [Finset.mem_filter, Nat.zero_le, i.isLt, and_self, and_true]
private theorem shapeWt_interval_fin {d : Nat} (U : Finset (Fin d)) {T : ParseShape}
    (hdeg : T.deg = d) (c : ShapeCtxt) (S : ParseShape) (hplug : c.plug S = T) :
    shapeWt (U.image Fin.val) c.leftDeg S = (U ∩ shapeInterval c S).card := by
  have hd := c.plug_deg S; rw [hplug, hdeg] at hd
  rw [shapeWt_finset_eq U S c.leftDeg (by omega)]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_inter, shapeInterval, Finset.mem_univ, true_and]
/-- **Common Multi-Tree Balanced Separation (`krpt_common_balanced_split`, LLS '17/'19):**
For any `1 ≤ k`, `3 ^ k ≤ d`, and any family `shapes : Fin k → ParseShape` of `k` parse shapes of
equal degree `d`, there exist disjoint `A, B : Finset (Fin d)` of size `d / 3 ^ k` simultaneously
separated by a subtree interval `shapeInterval c S` of **every** shape `shapes i`. -/
theorem krpt_common_balanced_split {d k : Nat} (hk : 1 ≤ k) (hd : 3 ^ k ≤ d)
    (shapes : Fin k → ParseShape) (hdeg : ∀ i : Fin k, (shapes i).deg = d) :
    ∃ A B : Finset (Fin d), A.card = d / 3 ^ k ∧ B.card = d / 3 ^ k ∧ Disjoint A B ∧
      ∀ i : Fin k, ∃ c : ShapeCtxt, ∃ S : ParseShape, c.plug S = shapes i ∧
        ((A ⊆ shapeInterval c S ∧ Disjoint B (shapeInterval c S)) ∨
         (B ⊆ shapeInterval c S ∧ Disjoint A (shapeInterval c S))) := by
  have hprefix : ∀ (m : Nat), m ≤ k → ∃ A B : Finset (Fin d), d / 3 ^ m ≤ A.card ∧ d / 3 ^ m ≤ B.card ∧
      (1 ≤ m → Disjoint A B) ∧ ∀ i : Fin k, i.val < m → ∃ c : ShapeCtxt, ∃ S : ParseShape, c.plug S = shapes i ∧
        ((A ⊆ shapeInterval c S ∧ Disjoint B (shapeInterval c S)) ∨
         (B ⊆ shapeInterval c S ∧ Disjoint A (shapeInterval c S))) := fun m hm => by
    induction m with
    | zero => exact ⟨Finset.univ, Finset.univ, by simp, by simp, fun h => by omega, fun i hi => by omega⟩
    | succ m ih =>
        obtain ⟨A, B, hAc, hBc, _, hsep⟩ := ih (Nat.le_of_succ_le hm)
        have h3m1_le : 3 ^ (m + 1) ≤ d := le_trans (Nat.pow_le_pow_right (by omega) hm) hd
        have hd3m : 3 ≤ d / 3 ^ m :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega) m)).mpr (by simpa [pow_succ, mul_comm] using h3m1_le)
        obtain ⟨c, S, hplug, hlo, hhi⟩ := parseShape_weighted_balanced_subtree (A.image Fin.val) (shapes ⟨m, hm⟩)
          (by rw [shapeWt_univ_fin A (hdeg _)]; omega)
        rw [shapeWt_univ_fin A (hdeg _), shapeWt_interval_fin A (hdeg _) c S hplug] at hlo hhi
        let I : Finset (Fin d) := shapeInterval c S
        have hlo' : A.card / 3 < (A ∩ I).card := hlo; have hhi' : (A ∩ I).card ≤ 2 * A.card / 3 := hhi
        have hpartA := Finset.card_inter_add_card_sdiff A I; have hpartB := Finset.card_inter_add_card_sdiff B I
        have hstep_div : d / 3 ^ (m + 1) = (d / 3 ^ m) / 3 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
        have hA_div : d / 3 ^ (m + 1) ≤ A.card / 3 := hstep_div ▸ Nat.div_le_div_right hAc
        have hB_div : d / 3 ^ (m + 1) ≤ B.card / 2 :=
          hstep_div ▸ le_trans (Nat.div_le_div_right hBc) (Nat.div_le_div_left (by omega) (by omega))
        have hstep_sub : ∀ (A' B' : Finset (Fin d)), A' ⊆ A → B' ⊆ B →
            ((A' ⊆ I ∧ Disjoint B' I) ∨ (B' ⊆ I ∧ Disjoint A' I)) →
            ∀ i : Fin k, i.val < m + 1 → ∃ c' : ShapeCtxt, ∃ S' : ParseShape, c'.plug S' = shapes i ∧
              ((A' ⊆ shapeInterval c' S' ∧ Disjoint B' (shapeInterval c' S')) ∨
               (B' ⊆ shapeInterval c' S' ∧ Disjoint A' (shapeInterval c' S'))) := fun A' B' hAs hBs hAB i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
          · obtain ⟨c', S', hp', hs'⟩ := hsep i hilt
            exact ⟨c', S', hp', hs'.imp (fun ⟨h1, h2⟩ => ⟨hAs.trans h1, Finset.disjoint_of_subset_left hBs h2⟩)
              (fun ⟨h1, h2⟩ => ⟨hBs.trans h1, Finset.disjoint_of_subset_left hAs h2⟩)⟩
          · have hi_eq : i = ⟨m, hm⟩ := Fin.ext hieq; subst hi_eq; exact ⟨c, S, hplug, hAB⟩
        by_cases hBI : B.card / 2 ≤ (B ∩ I).card
        · exact ⟨A \ I, B ∩ I, by omega, by omega,
            fun _ => Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_sdiff_self_left,
            hstep_sub (A \ I) (B ∩ I) Finset.sdiff_subset Finset.inter_subset_left
              (Or.inr ⟨Finset.inter_subset_right, disjoint_sdiff_self_left⟩)⟩
        · exact ⟨A ∩ I, B \ I, by omega, by omega,
            fun _ => Finset.disjoint_of_subset_left Finset.inter_subset_right disjoint_sdiff_self_right,
            hstep_sub (A ∩ I) (B \ I) Finset.inter_subset_left Finset.sdiff_subset
              (Or.inl ⟨Finset.inter_subset_right, disjoint_sdiff_self_left⟩)⟩
  obtain ⟨A₀, B₀, hAc, hBc, hDisj₀, hsep₀⟩ := hprefix k (le_refl k)
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hAc
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hBc
  refine ⟨A, B, hAcard, hBcard, (hDisj₀ hk).mono hAsub hBsub, fun i => ?_⟩
  obtain ⟨c, S, hp, hs⟩ := hsep₀ i i.isLt
  exact ⟨c, S, hp, hs.imp (fun ⟨h1, h2⟩ => ⟨hAsub.trans h1, Finset.disjoint_of_subset_left hBsub h2⟩)
    (fun ⟨h1, h2⟩ => ⟨hBsub.trans h1, Finset.disjoint_of_subset_left hAsub h2⟩)⟩
/-- Assemble a degree-`d` word placing `u` on `A`, `v` on `B`, and `fill` elsewhere. -/
def pairSplitWord {n d : Nat} (A B : Finset (Fin d)) (fill : Fin d → Fin n)
    (u : A → Fin n) (v : B → Fin n) : List (Fin n) :=
  List.ofFn fun idx : Fin d =>
    if hA : idx ∈ A then u ⟨idx, hA⟩ else if hB : idx ∈ B then v ⟨idx, hB⟩ else fill idx
@[simp] private theorem pairSplitWord_length {n d : Nat} (A B : Finset (Fin d))
    (fill : Fin d → Fin n) (u : A → Fin n) (v : B → Fin n) :
    (pairSplitWord A B fill u v).length = d := by
  simp [pairSplitWord]
private theorem pairSplitWord_getElem {n d : Nat} (A B : Finset (Fin d)) (fill : Fin d → Fin n)
    (u : A → Fin n) (v : B → Fin n) (i : Nat) (hi : i < (pairSplitWord A B fill u v).length) :
    getElem (pairSplitWord A B fill u v) i hi =
      let idx : Fin d := ⟨i, by simpa using hi⟩
      if hA : idx ∈ A then u ⟨idx, hA⟩ else if hB : idx ∈ B then v ⟨idx, hB⟩ else fill idx := by
  simp [pairSplitWord]
/-- Disjointness-separated coordinate evaluation matrix `pairSplitMat f A B fill`. -/
def pairSplitMat {F : Type*} [Semiring F] {n d : Nat}
    (f : NCPoly F n) (A B : Finset (Fin d)) (fill : Fin d → Fin n) :
    Matrix (A → Fin n) (B → Fin n) F :=
  fun u v => ncCoeff (pairSplitWord A B fill u v) f
private theorem pairSplitMat_rank_add_le {F : Type*} [Field F] {n d : Nat}
    (A B : Finset (Fin d)) (fill : Fin d → Fin n) (s : Finset ParseShape)
    (g : ParseShape → NCPoly F n) :
    (pairSplitMat (∑ T ∈ s, g T) A B fill).rank ≤ ∑ T ∈ s, (pairSplitMat (g T) A B fill).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => have hz : pairSplitMat (0 : NCPoly F n) A B fill = 0 := by ext u v; simp [pairSplitMat]
             simp [hz]
  | insert T s hT ih =>
      have hadd : pairSplitMat (g T + ∑ S ∈ s, g S) A B fill =
          pairSplitMat (g T) A B fill + pairSplitMat (∑ S ∈ s, g S) A B fill := by
        ext u v; simp [pairSplitMat]
      rw [Finset.sum_insert hT, Finset.sum_insert hT, hadd]
      exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add_left ih _)
private theorem pairSplitWord_eq_interval_left {n d : Nat} {A B : Finset (Fin d)}
    (fill : Fin d → Fin n) (c : ShapeCtxt) (S : ParseShape) (hle : c.leftDeg + S.deg ≤ d)
    (hA : A ⊆ shapeInterval c S) (hB : Disjoint B (shapeInterval c S)) (u : A → Fin n) (v : B → Fin n) :
    List.ofFn (fun i : Fin c.leftDeg => let idx : Fin d := ⟨i.val, by omega⟩
    if h : idx ∈ B then v ⟨idx, h⟩ else fill idx) ++
      List.ofFn (fun i : Fin S.deg => let idx : Fin d := ⟨c.leftDeg + i.val, by omega⟩
      if h : idx ∈ A then u ⟨idx, h⟩ else fill idx) ++
      List.ofFn (fun j : Fin (d - (c.leftDeg + S.deg)) =>
        let idx : Fin d := ⟨c.leftDeg + S.deg + j.val, by have := j.isLt; omega⟩
        if h : idx ∈ B then v ⟨idx, h⟩ else fill idx) =
      pairSplitWord A B fill u v := by
  apply List.ext_getElem (by simp; omega); intro i hi1 _
  have hi : i < c.leftDeg + S.deg + (d - (c.leftDeg + S.deg)) := by simp at hi1; omega
  rw [list_ofFn3_getElem _ _ _ i hi, pairSplitWord_getElem]; let idx : Fin d := ⟨i, by omega⟩
  have hnotA : idx ∉ shapeInterval c S → idx ∉ A := fun h1 h2 => h1 (hA h2)
  have hnotB : idx ∈ shapeInterval c S → idx ∉ B := fun h1 h2 => Finset.disjoint_left.mp hB h2 h1
  change (if h1 : i < c.leftDeg then if h : idx ∈ B then v ⟨idx, h⟩ else fill idx
    else if h2 : i < c.leftDeg + S.deg then
      if h : (⟨c.leftDeg + (i - c.leftDeg), by omega⟩ : Fin d) ∈ A then
        u ⟨⟨c.leftDeg + (i - c.leftDeg), by omega⟩, h⟩ else fill ⟨c.leftDeg + (i - c.leftDeg), by omega⟩
    else if h : (⟨c.leftDeg + S.deg + (i - (c.leftDeg + S.deg)), by omega⟩ : Fin d) ∈ B then
        v ⟨⟨c.leftDeg + S.deg + (i - (c.leftDeg + S.deg)), by omega⟩, h⟩
      else fill ⟨c.leftDeg + S.deg + (i - (c.leftDeg + S.deg)), by omega⟩) =
    if hA : idx ∈ A then u ⟨idx, hA⟩ else if hB : idx ∈ B then v ⟨idx, hB⟩ else fill idx
  by_cases h1 : i < c.leftDeg
  · simp only [h1, hnotA (by simp [shapeInterval, idx]; omega), ↓reduceDIte]
  · by_cases h2 : i < c.leftDeg + S.deg
    · have hnb := hnotB (by simp [shapeInterval, idx]; omega)
      have heq : (⟨c.leftDeg + (i - c.leftDeg), by omega⟩ : Fin d) = idx := Fin.ext (by dsimp [idx]; omega)
      simp only [h1, h2, ↓reduceDIte]
      have hcast : (if h : (⟨c.leftDeg + (i - c.leftDeg), by omega⟩ : Fin d) ∈ A then
          u ⟨⟨c.leftDeg + (i - c.leftDeg), by omega⟩, h⟩ else fill ⟨c.leftDeg + (i - c.leftDeg), by omega⟩) =
        if h : idx ∈ A then u ⟨idx, h⟩ else fill idx := heq ▸ rfl
      rw [hcast]
      by_cases hmem : idx ∈ A <;> simp [hmem, hnb]
    · have heq : (⟨c.leftDeg + S.deg + (i - (c.leftDeg + S.deg)), by omega⟩ : Fin d) = idx :=
      Fin.ext (by dsimp [idx]; omega)
      simp only [h1, h2, ↓reduceDIte, hnotA (by simp [shapeInterval, idx]; omega)]; exact heq ▸ rfl
private theorem pairSplitMat_rank_le_left {F : Type*} [Field F] {n d : Nat}
    (C : ParseNCCircuit F n) (A B : Finset (Fin d)) (fill : Fin d → Fin n)
    (T : ParseShape) (hdeg : T.deg = d) (c : ShapeCtxt) (S : ParseShape) (hplug : c.plug S = T)
    (hA : A ⊆ shapeInterval c S) (hB : Disjoint B (shapeInterval c S)) :
    (pairSplitMat (C.evalShapeGate C.out T) A B fill).rank ≤ C.size := by
  have hd : c.leftDeg + S.deg ≤ d := by have := c.plug_deg S; rw [hplug, hdeg] at this; omega
  have hcast : (c.plug S).deg - (c.leftDeg + S.deg) = d - (c.leftDeg + S.deg) := by rw [hplug, hdeg]
  let eCast := finCongr hcast
  let rowMap : (B → Fin n) → (Fin c.leftDeg → Fin n) ×
      (Fin ((c.plug S).deg - (c.leftDeg + S.deg)) → Fin n) := fun v =>
    (fun i => let idx : Fin d := ⟨i.val, by omega⟩; if h : idx ∈ B then v ⟨idx, h⟩ else fill idx,
     fun j => let idx : Fin d := ⟨c.leftDeg + S.deg + (eCast j).val, by have := (eCast j).isLt; omega⟩
       if h : idx ∈ B then v ⟨idx, h⟩ else fill idx)
  let colMap : (A → Fin n) → (Fin S.deg → Fin n) := fun u i =>
    let idx : Fin d := ⟨c.leftDeg + i.val, by omega⟩; if h : idx ∈ A then u ⟨idx, h⟩ else fill idx
  have hsub : (pairSplitMat (C.evalShapeGate C.out T) A B fill)ᵀ =
      (intervalSplitMat (C.evalShapeGate C.out (c.plug S)) (c.plug S).deg c.leftDeg S.deg).submatrix
        rowMap colMap := by
    ext v u
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, pairSplitMat, intervalSplitMat, rowMap, colMap]
    have hofR : List.ofFn (fun j : Fin ((c.plug S).deg - (c.leftDeg + S.deg)) =>
        let idx : Fin d := ⟨c.leftDeg + S.deg + (eCast j).val, by have := (eCast j).isLt; omega⟩
        if h : idx ∈ B then v ⟨idx, h⟩ else fill idx) =
        List.ofFn (fun j : Fin (d - (c.leftDeg + S.deg)) =>
          let idx : Fin d := ⟨c.leftDeg + S.deg + j.val, by have := j.isLt; omega⟩
          if h : idx ∈ B then v ⟨idx, h⟩ else fill idx) := by
      apply List.ext_getElem (by simp [hcast]); intro i _ _; rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
    rw [hofR, pairSplitWord_eq_interval_left fill c S hd hA hB u v, hplug]
  rw [← Matrix.rank_transpose, hsub]
  exact le_trans (Matrix.rank_submatrix_le _ rowMap colMap) (evalShapeGate_intervalSplitMat_rank_le C C.out c S)
private theorem pairSplitMat_rank_le_shapeGate {F : Type*} [Field F] {n d : Nat}
    (C : ParseNCCircuit F n) (A B : Finset (Fin d)) (fill : Fin d → Fin n)
    (T : ParseShape) (hdeg : T.deg = d) (c : ShapeCtxt) (S : ParseShape) (hplug : c.plug S = T)
    (hsep : (A ⊆ shapeInterval c S ∧ Disjoint B (shapeInterval c S)) ∨
            (B ⊆ shapeInterval c S ∧ Disjoint A (shapeInterval c S))) :
    (pairSplitMat (C.evalShapeGate C.out T) A B fill).rank ≤ C.size := by
  rcases hsep with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact pairSplitMat_rank_le_left C A B fill T hdeg c S hplug hA hB
  · have htr : pairSplitMat (C.evalShapeGate C.out T) A B fill =
        (pairSplitMat (C.evalShapeGate C.out T) B A fill)ᵀ := by
      ext u v; simp only [Matrix.transpose_apply, pairSplitMat]; congr 1
      apply List.ext_getElem (by simp)
      intro i hi _; rw [pairSplitWord_getElem, pairSplitWord_getElem]
      let idx : Fin d := ⟨i, by simpa using hi⟩
      change (if hA : idx ∈ A then u ⟨idx, hA⟩ else if hB : idx ∈ B then v ⟨idx, hB⟩ else fill idx) =
        if hB : idx ∈ B then v ⟨idx, hB⟩ else if hA : idx ∈ A then u ⟨idx, hA⟩ else fill idx
      by_cases h1 : idx ∈ A <;> by_cases h2 : idx ∈ B
      · exact absurd (Finset.disjoint_left.mp (Finset.disjoint_of_subset_right hB hA) h1 h2) id
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [htr, Matrix.rank_transpose]
    exact pairSplitMat_rank_le_left C B A fill T hdeg c S hplug hB hA
private theorem pairSplitMat_eq_zero_of_deg_ne {F : Type*} [Semiring F] {n d : Nat}
    {f : NCPoly F n} {k : Nat} (hf : IsHomogNCPoly k f) (hne : k ≠ d)
    (A B : Finset (Fin d)) (fill : Fin d → Fin n) :
    pairSplitMat f A B fill = 0 := by
  ext u v; simp only [pairSplitMat, Matrix.zero_apply]; by_contra hnz
  have hlen : (pairSplitWord A B fill u v).length = k := hf _ hnz
  simp only [pairSplitWord_length] at hlen; exact hne hlen.symm
/-- Disjoint-pair cut rank bound for `k-RPT` circuits: if every active degree-`d` parse shape
separates `(A, B)`, then `(pairSplitMat C.evalOut A B fill).rank ≤ k * C.size`. -/
theorem krpt_pairSplitMat_rank_le {F : Type*} [Field F] {n d k : Nat}
    (C : ParseNCCircuit F n) (hk : C.IsKRPT k) (A B : Finset (Fin d)) (fill : Fin d → Fin n)
    (hsep : ∀ T ∈ C.parseSet C.out, T.deg = d → ∃ c : ShapeCtxt, ∃ S : ParseShape,
      c.plug S = T ∧
      ((A ⊆ shapeInterval c S ∧ Disjoint B (shapeInterval c S)) ∨
       (B ⊆ shapeInterval c S ∧ Disjoint A (shapeInterval c S)))) :
    (pairSplitMat C.evalOut A B fill).rank ≤ k * C.size := by
  rw [ParseNCCircuit.evalOut, C.evalGate_eq_sum_parseSet C.out]
  refine le_trans (pairSplitMat_rank_add_le A B fill (C.parseSet C.out) (C.evalShapeGate C.out)) ?_
  calc ∑ T ∈ C.parseSet C.out, (pairSplitMat (C.evalShapeGate C.out T) A B fill).rank
      ≤ ∑ _T ∈ C.parseSet C.out, C.size := Finset.sum_le_sum fun T hT => by
          by_cases hdeg : T.deg = d
          · obtain ⟨c, S, hplug, hs⟩ := hsep T hT hdeg
            exact pairSplitMat_rank_le_shapeGate C A B fill T hdeg c S hplug hs
          · rw [pairSplitMat_eq_zero_of_deg_ne (C.evalShapeGate_spec C.out T).1 hdeg A B fill]; simp
    _ = (C.parseSet C.out).card * C.size := Finset.sum_const C.size
    _ ≤ k * C.size := Nat.mul_le_mul_right C.size hk
/-- Universal `k-RPT` common balanced split rank bound: for any `1 ≤ k`, `3 ^ k ≤ d`, and any
`k-RPT` circuit `C`, there exist disjoint `A, B : Finset (Fin d)` of size `d / 3 ^ k` such that
`(pairSplitMat C.evalOut A B fill).rank ≤ k * C.size` for every outer filler `fill`. -/
theorem krpt_exists_pairSplitMat_rank_le {F : Type*} [Field F] {n d k : Nat}
    (hk : 1 ≤ k) (hd : 3 ^ k ≤ d) (C : ParseNCCircuit F n) (hkrpt : C.IsKRPT k) :
    ∃ A B : Finset (Fin d), A.card = d / 3 ^ k ∧ B.card = d / 3 ^ k ∧ Disjoint A B ∧
      ∀ fill : Fin d → Fin n, (pairSplitMat C.evalOut A B fill).rank ≤ k * C.size := by
  let act := (C.parseSet C.out).filter fun T => T.deg = d
  by_cases hemp : act = ∅
  · let q := d / 3 ^ k
    have hq2 : 2 * q ≤ d := by
      have h3 : 3 ≤ 3 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hk)
      have hq3 : q ≤ d / 3 := Nat.div_le_div_left h3 (by omega)
      omega
    let A : Finset (Fin d) := Finset.univ.image fun i : Fin q => ⟨i.val, by omega⟩
    let B : Finset (Fin d) := Finset.univ.image fun i : Fin q => ⟨q + i.val, by omega⟩
    refine ⟨A, B,
      by rw [Finset.card_image_of_injective _ (fun _ _ h =>
        Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin],
      by rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin],
      Finset.disjoint_left.mpr fun x hxA hxB => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxA; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hxB
        have := congrArg Fin.val hb; dsimp at this; omega,
      fun fill => krpt_pairSplitMat_rank_le C hkrpt A B fill fun T hT hdeg =>
        absurd (hemp ▸ Finset.mem_filter.mpr ⟨hT, hdeg⟩) (Finset.notMem_empty T)⟩
  · have hm_pos : 1 ≤ act.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
    have hm_le : act.card ≤ k := le_trans (Finset.card_filter_le _ _) hkrpt
    let m := act.card
    let shapes : Fin m → ParseShape := fun i => act.toList[i.val]'(by rw [Finset.length_toList]; exact i.isLt)
    have hdeg_s : ∀ i : Fin m, (shapes i).deg = d := fun i =>
      (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; exact i.isLt)))).2
    obtain ⟨A₀, B₀, hAc, hBc, hDisj₀, hsep₀⟩ :=
      krpt_common_balanced_split hm_pos (le_trans (Nat.pow_le_pow_right (by omega) hm_le) hd) shapes hdeg_s
    have hq_le : d / 3 ^ k ≤ d / 3 ^ m :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) hm_le) (pow_pos (by omega : 0 < 3) m)
    obtain ⟨A, hAsub, hA⟩ := Finset.exists_subset_card_eq (hAc ▸ hq_le)
    obtain ⟨B, hBsub, hB⟩ := Finset.exists_subset_card_eq (hBc ▸ hq_le)
    refine ⟨A, B, hA, hB, hDisj₀.mono hAsub hBsub, fun fill =>
      krpt_pairSplitMat_rank_le C hkrpt A B fill fun T hT hdeg => ?_⟩
    have hTmem : T ∈ act := Finset.mem_filter.mpr ⟨hT, hdeg⟩
    obtain ⟨idx, hidx, hTeq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hTmem)
    obtain ⟨c, S, hplug, hs⟩ := hsep₀ ⟨idx, by simpa [Finset.length_toList, m] using hidx⟩
    exact ⟨c, S, hplug.trans hTeq, hs.imp (fun ⟨h1, h2⟩ => ⟨hAsub.trans h1, Finset.disjoint_of_subset_left hBsub h2⟩)
      (fun ⟨h1, h2⟩ => ⟨hBsub.trans h1, Finset.disjoint_of_subset_left hAsub h2⟩)⟩
private def swapPairsFun {d m : Nat} {A B : Finset (Fin d)}
    (eA : Fin m ≃ A) (eB : Fin m ≃ B) (bit : Fin m → Bool) (x : Fin d) : Fin d :=
  if hA : x ∈ A then if bit (eA.symm ⟨x, hA⟩) then (eB (eA.symm ⟨x, hA⟩)).1 else x
  else if hB : x ∈ B then if bit (eB.symm ⟨x, hB⟩) then (eA (eB.symm ⟨x, hB⟩)).1 else x
  else x
private theorem swapPairsFun_invol {d m : Nat} {A B : Finset (Fin d)} (hDisj : Disjoint A B)
    (eA : Fin m ≃ A) (eB : Fin m ≃ B) (bit : Fin m → Bool) :
    Function.Involutive (swapPairsFun eA eB bit) := by
  intro x; unfold swapPairsFun
  by_cases hA : x ∈ A
  · have hnB : ∀ j : Fin m, (eB j).1 ∉ A := fun j h => Finset.disjoint_left.mp hDisj h (eB j).2
    by_cases hb : bit (eA.symm ⟨x, hA⟩)
    · have hB' : (eB (eA.symm ⟨x, hA⟩)).1 ∈ B := (eB _).2
      simp only [hA, hb, hnB, hB', ↓reduceDIte, ↓reduceIte, Subtype.coe_eta,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [hA, hb, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  · by_cases hB : x ∈ B
    · by_cases hb : bit (eB.symm ⟨x, hB⟩)
      · have hA' : (eA (eB.symm ⟨x, hB⟩)).1 ∈ A := (eA _).2
        simp only [hA, hB, hb, hA', ↓reduceDIte, ↓reduceIte, Subtype.coe_eta,
          Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      · simp only [hA, hB, hb, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · simp only [hA, hB, ↓reduceDIte]
private noncomputable def swapPairsPerm {d m : Nat} {A B : Finset (Fin d)}
    (hDisj : Disjoint A B) (eA : Fin m ≃ A) (eB : Fin m ≃ B)
    (bit : Fin m → Bool) : Equiv.Perm (Fin d) :=
  (swapPairsFun_invol hDisj eA eB bit).toPerm (swapPairsFun eA eB bit)
private theorem pairSplitWord_swapPairs {n m : Nat} {A B : Finset (Fin n)}
    (hDisj : Disjoint A B) (eA : Fin m ≃ A) (eB : Fin m ≃ B) (bit₁ bit₂ : Fin m → Bool) :
    let uFn : A → Fin (n * n) := fun a => matVarIdx n a.1 (swapPairsPerm hDisj eA eB bit₁ a.1)
    let vFn : B → Fin (n * n) := fun b => matVarIdx n b.1 (swapPairsPerm hDisj eA eB bit₂ b.1)
    let fill : Fin n → Fin (n * n) := fun r => matVarIdx n r r
    (bit₁ = bit₂ → pairSplitWord A B fill uFn vFn = List.ofFn (permWord n (swapPairsPerm hDisj eA eB bit₁))) ∧
    (bit₁ ≠ bit₂ → ∀ σ : Equiv.Perm (Fin n), List.ofFn (permWord n σ) ≠ pairSplitWord A B fill uFn vFn) := by
  intro uFn vFn fill
  refine ⟨fun h => by
      subst h; refine List.ext_getElem (by simp) fun i hi _ => ?_
      rw [pairSplitWord_getElem, List.getElem_ofFn]; let x : Fin n := ⟨i, by simpa using hi⟩
      dsimp only [uFn, vFn, fill, permWord, swapPairsPerm, Function.Involutive.coe_toPerm, swapPairsFun]
      by_cases hA : x ∈ A
      · simp [x, hA]
      · by_cases hB : x ∈ B <;> simp [x, hA, hB],
    fun hne σ heq => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin m, bit₁ j ≠ bit₂ j := by by_contra hall; push Not at hall; exact hne (funext hall)
  let xa : Fin n := (eA j).1; let xb : Fin n := (eB j).1
  have hxa_A : xa ∈ A := (eA j).2; have hxb_B : xb ∈ B := (eB j).2
  have hxb_nA : xb ∉ A := fun h => Finset.disjoint_left.mp hDisj h hxb_B
  have hxa_ne_xb : xa ≠ xb := fun h => hxb_nA (h ▸ hxa_A)
  have hget : ∀ r : Fin n, permWord n σ r = getElem (pairSplitWord A B fill uFn vFn) r.val (by simp) := fun r => by
    have hr := congrArg (fun l => l[r.val]?) heq
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hr; simpa using Option.some.inj hr
  have hga := hget xa; have hgb := hget xb; rw [pairSplitWord_getElem] at hga hgb
  dsimp only [uFn, vFn, fill, permWord, swapPairsPerm, Function.Involutive.coe_toPerm, swapPairsFun] at hga hgb
  simp only [hxa_A, hxb_nA, hxb_B, ↓reduceDIte] at hga hgb
  have hσa := (matVarIdx_injective n hga).2; have hσb := (matVarIdx_injective n hgb).2
  cases h1 : bit₁ j <;> cases h2 : bit₂ j <;> simp [h1, h2, xa, xb] at hj hσa hσb <;>
    exact hxa_ne_xb (σ.injective (hσa.trans hσb.symm))
/-- **LLS '17/'19 Exponential `k`-RPT Lower Bound for `ncPerm` and `ncDet` (`krpt_ncPerm_ncDet_exp_lb`):**
Over **every** field `F`, for every `1 ≤ k` and `3 ^ k ≤ n`, any `k-RPT` circuit
`C : ParseNCCircuit F (n * n)` computing `ncPerm F n` or `ncDet F n` must satisfy
`2 ^ (n / 3 ^ k) ≤ k * C.size`. -/
theorem krpt_ncPerm_ncDet_exp_lb {F : Type*} [Field F] {n k : Nat} (hk : 1 ≤ k) (hn : 3 ^ k ≤ n)
    (C : ParseNCCircuit F (n * n)) (hkrpt : C.IsKRPT k) :
    (C.evalOut = ncPerm F n → 2 ^ (n / 3 ^ k) ≤ k * C.size) ∧
    (C.evalOut = ncDet F n → 2 ^ (n / 3 ^ k) ≤ k * C.size) := by
  obtain ⟨A, B, hA, hB, hDisj, hrank⟩ := krpt_exists_pairSplitMat_rank_le hk hn C hkrpt
  let m := n / 3 ^ k
  let eA : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let fill : Fin n → Fin (n * n) := fun r => matVarIdx n r r
  let uFn : (Fin m → Bool) → (A → Fin (n * n)) := fun bit a => matVarIdx n a.1 (swapPairsPerm hDisj eA eB bit a.1)
  let vFn : (Fin m → Bool) → (B → Fin (n * n)) := fun bit b => matVarIdx n b.1 (swapPairsPerm hDisj eA eB bit b.1)
  have hweight : ∀ (ε : F) (bit₁ bit₂ : Fin m → Bool),
      ncCoeff (pairSplitWord A B fill (uFn bit₁) (vFn bit₂)) (ncWeightPerm F n ε) =
        if bit₁ = bit₂ then invWeight ε (swapPairsPerm hDisj eA eB bit₁) else 0 := fun ε bit₁ bit₂ => by
    rw [ncWeightPerm, ncCoeff_sum]; have hsw := pairSplitWord_swapPairs hDisj eA eB bit₁ bit₂
    by_cases heq : bit₁ = bit₂
    · subst heq; simp only [↓reduceIte]; rw [hsw.1 rfl, Finset.sum_eq_single (swapPairsPerm hDisj eA eB bit₁)]
      · simp [ncCoeff_ncMonomial]
      · intro σ _ hσ; rw [ncCoeff_ncMonomial]
        exact ite_eq_right_iff.mpr fun h => absurd (list_ofFn_permWord_injective n h) hσ
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [heq, ↓reduceIte]; exact Finset.sum_eq_zero fun σ _ => by
        rw [ncCoeff_ncMonomial]; exact ite_eq_right_iff.mpr fun h => absurd h (hsw.2 heq σ)
  let sub := (pairSplitMat C.evalOut A B fill).submatrix uFn vFn
  refine ⟨fun hC => ?_, fun hC => ?_⟩
  · have hsub : sub = 1 := by
      ext bit₁ bit₂; simp only [sub, Matrix.submatrix_apply, pairSplitMat, Matrix.one_apply, hC,
        ← ncWeightPerm_one, hweight (1 : F)]; split_ifs <;> simp [invWeight_one]
    have hrk : 2 ^ m ≤ sub.rank := by rw [hsub, Matrix.rank_one]; simp
    exact le_trans hrk (le_trans (Matrix.rank_submatrix_le _ uFn vFn) (hrank fill))
  · have hsq : sub * sub = 1 := by
      ext bit₁ bit₂; simp only [Matrix.mul_apply, sub, Matrix.submatrix_apply, pairSplitMat, Matrix.one_apply, hC,
        ← ncWeightPerm_neg_one, hweight (-1 : F)]
      by_cases h12 : bit₁ = bit₂
      · subst h12; simp only [↓reduceIte]; rw [Finset.sum_eq_single bit₁]
        · simp only [↓reduceIte]; exact invWeight_mul_self (by ring) _
        · intro r _ hr; simp [hr, Ne.symm hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h12, ↓reduceIte]; exact Finset.sum_eq_zero fun r _ => by split_ifs <;> simp_all
    have h1 := Matrix.rank_mul_le_left sub sub; rw [hsq, Matrix.rank_one] at h1
    exact le_trans (by simpa using h1) (le_trans (Matrix.rank_submatrix_le _ uFn vFn) (hrank fill))
/-- **LLS '17/'19 Exponential `UPT` Determinant & Permanent Lower Bound (`lls_upt_exp_ncPerm_ncDet_lb`):**
Over **every** field `F` and every `3 ≤ n`, any `UPT` circuit `C : ParseNCCircuit F (n * n)`
computing `ncPerm F n` or `ncDet F n` requires size at least `2 ^ (n / 3)`. -/
theorem lls_upt_exp_ncPerm_ncDet_lb {F : Type*} [Field F] {n : Nat} (hn : 3 ≤ n)
    (C : ParseNCCircuit F (n * n)) (hUPT : C.IsUPT) :
    (C.evalOut = ncPerm F n → 2 ^ (n / 3) ≤ C.size) ∧
    (C.evalOut = ncDet F n → 2 ^ (n / 3) ≤ C.size) := by
  have h := krpt_ncPerm_ncDet_exp_lb (k := 1) (le_refl 1) (by simpa using hn) C hUPT
  simpa using h
/-- Color-matched `d × d` variable encoding `(r, c, col) ↦ Fin (d * d * m)`. -/
def colPermVar (d m : Nat) (r c : Fin d) (col : Fin m) : Fin (d * d * m) :=
  ⟨(r.val * d + c.val) * m + col.val, by
    have hr := r.isLt; have hc := c.isLt; have hcol := col.isLt
    calc (r.val * d + c.val) * m + col.val
        < (r.val * d + c.val + 1) * m := by nlinarith
      _ ≤ (d * d) * m := Nat.mul_le_mul_right m (by
          calc r.val * d + c.val + 1 ≤ r.val * d + d := by omega
            _ = (r.val + 1) * d := by ring
            _ ≤ d * d := Nat.mul_le_mul_right d hr)
      _ = d * d * m := rfl⟩
private theorem colPermVar_injective (d m : Nat) {r₁ r₂ c₁ c₂ : Fin d} {k₁ k₂ : Fin m}
    (h : colPermVar d m r₁ c₁ k₁ = colPermVar d m r₂ c₂ k₂) :
    r₁ = r₂ ∧ c₁ = c₂ ∧ k₁ = k₂ := by
  have hv := congrArg Fin.val h; dsimp only [colPermVar] at hv
  have hk : k₁ = k₂ := Fin.ext (by
    have := congrArg (· % m) hv
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k₁.isLt,
      Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k₂.isLt] at this
    exact this)
  subst hk
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hz => by subst hz; exact Nat.not_lt_zero _ k₁.isLt)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun hz => by subst hz; exact Nat.not_lt_zero _ r₁.isLt)
  have hrc : r₁.val * d + c₁.val = r₂.val * d + c₂.val := Nat.eq_of_mul_eq_mul_right hm_pos (by omega)
  have hc : c₁ = c₂ := Fin.ext (by
    have := congrArg (· % d) hrc
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt c₁.isLt,
      Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt c₂.isLt] at this
    exact this)
  subst hc
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos (by omega)), rfl, rfl⟩
/-- Color-matched `d × d` non-commutative permanent polynomial `ncColoredPerm F d m` over
`d * d * m` variables. -/
noncomputable def ncColoredPerm (F : Type*) [Semiring F] (d m : Nat) : NCPoly F (d * d * m) :=
  ∑ σ : Equiv.Perm (Fin d), ∑ z : Fin d → Fin m,
    if _ : ∀ r : Fin d, z (σ r) = z r then
      ncMonomial (List.ofFn fun r : Fin d => colPermVar d m r (σ r) (z r)) 1
    else 0
private def finPowTwoEquivBool : ∀ L : Nat, Fin (2 ^ L) ≃ (Fin L → Bool)
  | 0 =>
      { toFun := fun _ i => i.elim0
        invFun := fun _ => ⟨0, by decide⟩
        left_inv := fun a => Fin.ext (by have := a.isLt; omega)
        right_inv := fun f => funext fun i => i.elim0 }
  | L + 1 =>
      let e := finPowTwoEquivBool L
      { toFun := fun a => Fin.cons (decide (a.val % 2 = 1))
          (e ⟨a.val / 2, Nat.div_lt_of_lt_mul (by
            have ha' : a.val < 2 * 2 ^ L := by rw [Nat.mul_comm]; exact Nat.pow_succ 2 L ▸ a.isLt
            exact ha')⟩)
        invFun := fun f => ⟨(if f 0 then 1 else 0) + 2 * (e.symm fun i => f i.succ).val, by
          have h1 := (e.symm fun i => f i.succ).isLt
          have h0 : (if f 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          rw [pow_succ']; omega⟩
        left_inv := fun a => Fin.ext (by
          dsimp only
          simp only [Fin.cons_zero, Fin.cons_succ, Equiv.symm_apply_apply]
          cases ha : decide (a.val % 2 = 1)
          · have hm : a.val % 2 = 0 := by simp only [decide_eq_false_iff_not] at ha; omega
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; omega
          · have hm : a.val % 2 = 1 := by simp only [decide_eq_true_eq] at ha; exact ha
            simp only [↓reduceIte]; omega)
        right_inv := fun f => funext fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · dsimp only; rw [Fin.cons_zero]
            by_cases hf0 : f 0 <;> simp [hf0, Nat.add_mul_mod_self_left]
          · dsimp only; rw [Fin.cons_succ]
            have h0 : (if f 0 then 1 else 0) < 2 := by split_ifs <;> omega
            have hdiv : ((if f 0 then 1 else 0) + 2 * (e.symm fun i => f i.succ).val) / 2 =
                (e.symm fun i => f i.succ).val := by
              rw [Nat.add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h0, Nat.add_zero]
            have heq : (⟨((if f 0 then 1 else 0) + 2 * (e.symm fun i => f i.succ).val) / 2,
                Nat.div_lt_of_lt_mul (by omega)⟩ : Fin (2 ^ L)) =
                e.symm fun i => f i.succ := Fin.ext hdiv
            rw [heq, Equiv.apply_symm_apply] }
private def colBitMem (L : Nat) (a : Fin (2 ^ L)) (ℓ : Fin L) : Bool :=
  finPowTwoEquivBool L a ℓ
private def colorBitLen (n : Nat) : Nat := Nat.log2 n + 1
private abbrev numColorVals (n : Nat) : Nat := 2 ^ colorBitLen n
/-- Witness size for `coloredPermFamily`: `n` Ryser bits plus `n * (Nat.log2 n + 1)` color bits. -/
abbrev coloredPermWitnessVars (n : Nat) : Nat := n + n * colorBitLen n
private theorem map_list_sum_loc {S T : Type} [CommSemiring S] [CommSemiring T] (φ : S →+* T)
    {α : Type} (xs : List α) (f : α → S) :
    φ (xs.map f).sum = (xs.map fun a => φ (f a)).sum := by
  induction xs with | nil => exact map_zero φ | cons x xs ih => simp [map_add, ih]
private theorem map_list_prod_loc {S T : Type} [CommSemiring S] [CommSemiring T] (φ : S →+* T)
    {α : Type} (xs : List α) (f : α → S) :
    φ (xs.map f).prod = (xs.map fun a => φ (f a)).prod := by
  induction xs with | nil => exact map_one φ | cons x xs ih => simp [map_mul, ih]
private theorem list_sum_swap_loc {S : Type} [CommSemiring S] {α β : Type}
    (xs : List α) (ys : List β) (f : α → β → S) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; induction ys <;> simp_all [List.map_cons]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ← ihy]; ring
private theorem list_mul_sum_loc {S : Type} [CommSemiring S] {α : Type}
    (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
private theorem list_sum_mul_loc {S : Type} [CommSemiring S] {α : Type}
    (xs : List α) (f : α → S) (c : S) :
    (xs.map f).sum * c = (xs.map fun a => f a * c).sum := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
private theorem list_prod_mul_loc {S : Type} [CommRing S] {α : Type}
    (xs : List α) (g₁ g₂ : α → S) :
    (xs.map fun a => g₁ a * g₂ a).prod = (xs.map g₁).prod * (xs.map g₂).prod := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.prod_cons, ih]; ring
private theorem list_sum_allAssignments_eq_fintype_sum {S : Type} [AddCommMonoid S] :
    ∀ (w : Nat) (f : (Fin w → Bool) → S),
      ((allAssignments w).map f).sum = ∑ e : Fin w → Bool, f e
  | 0, f => by
      simp only [allAssignments, List.map_singleton, List.sum_singleton]
      rw [Fintype.sum_unique]; congr 1
  | w + 1, f => by
      simp only [allAssignments, List.map_append, List.sum_append, List.map_map]
      rw [list_sum_allAssignments_eq_fintype_sum w, list_sum_allAssignments_eq_fintype_sum w]
      let eCons : (Bool × (Fin w → Bool)) ≃ (Fin (w + 1) → Bool) :=
        { toFun := fun p => consAssign p.1 p.2
          invFun := fun g => (g 0, fun i => g i.succ)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun g => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl
private theorem prod_sum_allFinFns_loc {S : Type} [CommRing S] :
    ∀ (m n : Nat) (A : Fin m → Fin n → S),
      ((List.finRange m).map fun i => ((List.finRange n).map fun j => A i j).sum).prod =
        ((allFinFns m n).map fun f => ((List.finRange m).map fun i => A i (f i)).prod).sum
  | 0, _, _ => by simp [allFinFns]
  | m + 1, n, A => by
      simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      rw [show (List.map ((fun i => (List.map (A i) (List.finRange n)).sum) ∘ Fin.succ)
            (List.finRange m)).prod =
          ((List.finRange m).map fun i => ((List.finRange n).map (A i.succ)).sum).prod from rfl,
        prod_sum_allFinFns_loc m n (fun i => A i.succ)]
      dsimp only [allFinFns]
      have hflat : ∀ {α β : Type} (xs : List α) (g : α → List β) (h : β → S),
          ((xs.flatMap g).map h).sum = (xs.map fun a => ((g a).map h).sum).sum := by
        intro α β xs g h; induction xs <;> simp_all [List.flatMap_cons]
      rw [hflat, list_sum_mul_loc]
      apply congrArg List.sum; apply List.map_congr_left; intro f _
      rw [List.map_map, list_mul_sum_loc]
      apply congrArg List.sum; apply List.map_congr_left; intro j _; rfl
private theorem sum_bool_prod_fin {S : Type} [CommSemiring S] :
    ∀ (n : Nat) (g : Fin n → Bool → S),
      (∑ e : Fin n → Bool, ∏ j : Fin n, g j (e j)) = ∏ j : Fin n, (g j false + g j true)
  | 0, _ => by simp
  | n + 1, g => by
      let eCons : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
      have hstep : ∀ (b : Bool) (f : Fin n → Bool),
          (∏ j : Fin (n + 1), g j (eCons (b, f) j)) =
            g 0 b * ∏ j : Fin n, g j.succ (f j) := fun b f => by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hstep, ← Finset.mul_sum, sum_bool_prod_fin n (fun j => g j.succ)]
      rw [Fintype.sum_bool, ← add_mul, Fin.prod_univ_succ, add_comm]
private theorem ryser_perm_coeff_loc {S : Type} [CommRing S] (n : Nat) (f : Fin n → Fin n) :
    ((allAssignments n).map fun e => ((List.finRange n).map fun j => if e j then (1 : S) else -1).prod *
      ((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod).sum = if isSurjBool n f then 1 else 0 := by
  let p : Fin n → Bool := fun j => (List.finRange n).any fun i => decide (f i = j)
  have hprod_one : ∀ (xs : List (Fin n)) (q : Fin n → Bool),
      (xs.map fun a => if q a then (1 : S) else 0).prod = if xs.all q then 1 else 0 := fun xs q => by
    induction xs with | nil => simp | cons a as ih =>
      rw [List.map_cons, List.prod_cons, List.all_cons, ih]; cases q a <;> simp
  have he_im : ∀ e : Fin n → Bool, ((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod =
      ((List.finRange n).map fun j => if p j then (if e j then (1 : S) else 0) else 1).prod := fun e => by
    rw [hprod_one, show (fun j => if p j then (if e j then (1 : S) else 0) else 1) =
        fun j => if (!p j || e j) then (1 : S) else 0 from funext fun j => by cases p j <;> simp,
      hprod_one (List.finRange n) (fun j => !p j || e j)]
    congr 2; rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', p, List.any_eq_false, decide_eq_true_eq]
    exact ⟨fun he j => if hex : ∃ i, f i = j then Or.inr (hex.choose_spec ▸ he hex.choose)
        else Or.inl fun i hi => hex ⟨i, hi⟩,
      fun h i => (h (f i)).elim (fun hno => absurd rfl (hno i)) id⟩
  have hrew : ∀ e : Fin n → Bool, ((List.finRange n).map fun j => if e j then (1 : S) else -1).prod *
      ((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod =
      ∏ j : Fin n, (if e j then (1 : S) else -1) * (if p j then (if e j then (1 : S) else 0) else 1) := fun e => by
    rw [he_im e, ← list_prod_mul_loc, ← Fin.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp
  simp_rw [hrew]; rw [list_sum_allAssignments_eq_fintype_sum, sum_bool_prod_fin n
    (fun j b => (if b then (1 : S) else -1) * if p j then (if b then (1 : S) else 0) else 1)]
  rw [Finset.prod_congr rfl fun j _ => show ((if (false : Bool) then (1 : S) else -1) *
      (if p j then (if (false : Bool) then 1 else 0) else 1) + (if (true : Bool) then (1 : S) else -1) *
      (if p j then (if (true : Bool) then 1 else 0) else 1)) = if p j then 1 else 0 by cases p j <;> simp]
  unfold isSurjBool; rw [← hprod_one (List.finRange n) p, ← Fin.prod_ofFn]
  congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp [p]
/-- **The Color-Matched `VNP` Family (`coloredPermFamily R`):**
At index `n`, computes `ncColoredPerm R n (2 ^ (Nat.log2 n + 1))` evaluated over commutative
variables `Fin (n * n * 2 ^ (Nat.log2 n + 1))`. -/
def coloredPermFamily (R : Type) [CommRing R] : PolyFamily R where
  numVars n := n * n * numColorVals n
  evalHom := fun _ n X =>
    ((allPermFns n).map fun σ =>
      ∑ z : Fin n → Fin (numColorVals n),
        if _ : ∀ r : Fin n, z (σ r) = z r then
          ((List.finRange n).map fun r => X (colPermVar n (numColorVals n) r (σ r) (z r))).prod
        else 0).sum
  map_evalHom := fun _ φ n X => by
    rw [map_list_sum_loc]; apply congrArg List.sum; apply List.map_congr_left; intro σ _
    rw [map_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp [map_list_prod_loc, map_zero]
private abbrev cPermTotalVars (n : Nat) : Nat := n * n * numColorVals n + coloredPermWitnessVars n
private theorem cPermColorVar_lt (n : Nat) (r : Fin n) (ℓ : Fin (colorBitLen n)) :
    n * n * numColorVals n + (n + r.val * colorBitLen n + ℓ.val) < cPermTotalVars n := by
  have hr := r.isLt; have hℓ := ℓ.isLt
  dsimp only [cPermTotalVars, coloredPermWitnessVars]
  calc n * n * numColorVals n + (n + r.val * colorBitLen n + ℓ.val)
      < n * n * numColorVals n + (n + r.val * colorBitLen n + colorBitLen n) := by omega
    _ = n * n * numColorVals n + (n + (r.val + 1) * colorBitLen n) := by ring
    _ ≤ n * n * numColorVals n + (n + n * colorBitLen n) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _) _
private def colorIndStepExpr (R : Type) [CommRing R] (n : Nat)
    (r : Fin n) (a : Fin (numColorVals n)) (ℓ : Fin (colorBitLen n)) :
    AlgExpr R (cPermTotalVars n) :=
  let zvar : AlgExpr R (cPermTotalVars n) :=
    .var ⟨n * n * numColorVals n + (n + r.val * colorBitLen n + ℓ.val), cPermColorVar_lt n r ℓ⟩
  if colBitMem (colorBitLen n) a ℓ then zvar else zvar.oneSub
private def colorIndExpr (R : Type) [CommRing R] (n : Nat)
    (r : Fin n) (a : Fin (numColorVals n)) : AlgExpr R (cPermTotalVars n) :=
  AlgExpr.prod ((List.finRange (colorBitLen n)).map (colorIndStepExpr R n r a))
private def colorSignStepExpr (R : Type) [CommRing R] (n : Nat) (j : Fin n) :
    AlgExpr R (cPermTotalVars n) :=
  let ej : AlgExpr R (cPermTotalVars n) :=
    .var ⟨n * n * numColorVals n + j.val, by dsimp [cPermTotalVars, coloredPermWitnessVars]; omega⟩
  AlgExpr.sub (.add ej ej) (.const 1)
private def colorSignExpr (R : Type) [CommRing R] (n : Nat) : AlgExpr R (cPermTotalVars n) :=
  AlgExpr.prod ((List.finRange n).map (colorSignStepExpr R n))
private def colorEntryTermExpr (R : Type) [CommRing R] (n : Nat) (r c : Fin n)
    (a : Fin (numColorVals n)) : AlgExpr R (cPermTotalVars n) :=
  .mul (colorIndExpr R n r a)
    (.mul (colorIndExpr R n c a)
      (.var ⟨(colPermVar n (numColorVals n) r c a).val,
        Nat.lt_of_lt_of_le (colPermVar n (numColorVals n) r c a).isLt (Nat.le_add_right _ _)⟩))
private def colorEntryExpr (R : Type) [CommRing R] (n : Nat) (r c : Fin n) :
    AlgExpr R (cPermTotalVars n) :=
  AlgExpr.sum ((List.finRange (numColorVals n)).map (colorEntryTermExpr R n r c))
private def colorColTermExpr (R : Type) [CommRing R] (n : Nat) (r c : Fin n) :
    AlgExpr R (cPermTotalVars n) :=
  let ec : AlgExpr R (cPermTotalVars n) :=
    .var ⟨n * n * numColorVals n + c.val, by dsimp [cPermTotalVars, coloredPermWitnessVars]; omega⟩
  .mul ec (colorEntryExpr R n r c)
private def colorRowStepExpr (R : Type) [CommRing R] (n : Nat) (r : Fin n) :
    AlgExpr R (cPermTotalVars n) :=
  AlgExpr.sum ((List.finRange n).map (colorColTermExpr R n r))
private def colorRowExpr (R : Type) [CommRing R] (n : Nat) : AlgExpr R (cPermTotalVars n) :=
  AlgExpr.prod ((List.finRange n).map (colorRowStepExpr R n))
private def coloredPermSummandExpr (R : Type) [CommRing R] (n : Nat) :
    AlgExpr R (cPermTotalVars n) :=
  .mul (colorSignExpr R n) (colorRowExpr R n)
private theorem evalHom_loc_sub {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) (e₁ e₂ : AlgExpr R K) :
    (e₁.sub e₂).evalHom ι x = e₁.evalHom ι x - e₂.evalHom ι x := by
  simp only [AlgExpr.sub, AlgExpr.neg, AlgExpr.evalHom, map_neg, map_one, neg_mul, one_mul,
    sub_eq_add_neg]
private theorem evalHom_loc_oneSub {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) (e : AlgExpr R K) :
    e.oneSub.evalHom ι x = 1 - e.evalHom ι x := by
  simp only [AlgExpr.oneSub, evalHom_loc_sub, AlgExpr.evalHom, map_one]
private theorem evalHom_loc_sum {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) :
    ∀ es : List (AlgExpr R K), (AlgExpr.sum es).evalHom ι x = (es.map fun e => e.evalHom ι x).sum
  | [] => by simp [AlgExpr.sum, AlgExpr.evalHom]
  | e :: es => by simp [AlgExpr.sum, AlgExpr.evalHom, evalHom_loc_sum ι x es]
private theorem evalHom_loc_prod {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) :
    ∀ es : List (AlgExpr R K), (AlgExpr.prod es).evalHom ι x = (es.map fun e => e.evalHom ι x).prod
  | [] => by simp [AlgExpr.prod, AlgExpr.evalHom]
  | e :: es => by simp [AlgExpr.prod, AlgExpr.evalHom, evalHom_loc_prod ι x es]
private theorem algExpr_loc_sum_bounds {R : Type} [CommRing R] {K : Nat} :
    ∀ (es : List (AlgExpr R K)) (G D : Nat),
      (∀ e ∈ es, e.numGates ≤ G ∧ e.deg ≤ D) →
      (AlgExpr.sum es).numGates ≤ es.length * (G + 1) + 1 ∧ (AlgExpr.sum es).deg ≤ D
  | [], _, _, _ => ⟨by simp [AlgExpr.sum, AlgExpr.numGates], by simp [AlgExpr.sum, AlgExpr.deg]⟩
  | e :: es, G, D, h => by
      have he := h e List.mem_cons_self
      have ht := algExpr_loc_sum_bounds es G D fun a ha => h a (List.mem_cons_of_mem e ha)
      dsimp only [AlgExpr.sum, AlgExpr.numGates, AlgExpr.deg]
      refine ⟨by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
        Nat.max_le.mpr ⟨he.2, ht.2⟩⟩
private theorem algExpr_loc_prod_bounds {R : Type} [CommRing R] {K : Nat} :
    ∀ (es : List (AlgExpr R K)) (G D : Nat),
      (∀ e ∈ es, e.numGates ≤ G ∧ e.deg ≤ D) →
      (AlgExpr.prod es).numGates ≤ es.length * (G + 1) + 1 ∧
      (AlgExpr.prod es).deg ≤ es.length * D
  | [], _, _, _ => ⟨by simp [AlgExpr.prod, AlgExpr.numGates], by simp [AlgExpr.prod, AlgExpr.deg]⟩
  | e :: es, G, D, h => by
      have he := h e List.mem_cons_self
      have ht := algExpr_loc_prod_bounds es G D fun a ha => h a (List.mem_cons_of_mem e ha)
      dsimp only [AlgExpr.prod, AlgExpr.numGates, AlgExpr.deg]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
private theorem colorBitLen_ub (n : Nat) : colorBitLen n ≤ n + 2 := by
  dsimp only [colorBitLen]; cases n with
  | zero => decide
  | succ m =>
      rw [Nat.log2_eq_log_two]
      have h1 := Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0)
      have h2 := Nat.lt_pow_self (a := 2) (n := Nat.log 2 (m + 1)) (by decide)
      omega
private theorem numColorVals_ub (n : Nat) : numColorVals n ≤ 2 * (n + 2) := by
  dsimp only [numColorVals, colorBitLen]; rw [pow_succ']
  cases n with
  | zero => decide
  | succ m =>
      rw [Nat.log2_eq_log_two]
      have := Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0); omega
private theorem colorIndExpr_bounds (R : Type) [CommRing R] (n : Nat)
    (r : Fin n) (a : Fin (numColorVals n)) :
    (colorIndExpr R n r a).numGates ≤ 6 * (n + 2) + 1 ∧ (colorIndExpr R n r a).deg ≤ n + 2 := by
  have hb := colorBitLen_ub n
  have h1 := algExpr_loc_prod_bounds ((List.finRange (colorBitLen n)).map (colorIndStepExpr R n r a))
    5 1 (fun t ht => by
      obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp ht
      dsimp only [colorIndStepExpr]
      split_ifs <;> simp [AlgExpr.oneSub, AlgExpr.sub, AlgExpr.neg, AlgExpr.numGates, AlgExpr.deg])
  rw [List.length_map, List.length_finRange] at h1
  dsimp only [colorIndExpr]; exact ⟨by nlinarith, by nlinarith⟩
private theorem colorSignExpr_bounds (R : Type) [CommRing R] (n : Nat) :
    (colorSignExpr R n).numGates ≤ 8 * (n + 2) + 1 ∧ (colorSignExpr R n).deg ≤ n + 2 := by
  have h1 := algExpr_loc_prod_bounds ((List.finRange n).map (colorSignStepExpr R n)) 7 1
    (fun t ht => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      simp [colorSignStepExpr, AlgExpr.sub, AlgExpr.neg, AlgExpr.numGates, AlgExpr.deg])
  rw [List.length_map, List.length_finRange] at h1
  dsimp only [colorSignExpr]; exact ⟨by omega, by omega⟩
private theorem colorRowExpr_bounds (R : Type) [CommRing R] (n : Nat) :
    (colorRowExpr R n).numGates ≤ 64 * (n + 2) ^ 4 ∧ (colorRowExpr R n).deg ≤ 3 * (n + 2) ^ 2 := by
  have hc := numColorVals_ub n
  have hp := algExpr_loc_prod_bounds ((List.finRange n).map (colorRowStepExpr R n))
    (38 * (n + 2) ^ 3) (3 * (n + 2)) (fun rt hrt => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrt
      have hs1 := algExpr_loc_sum_bounds ((List.finRange n).map (colorColTermExpr R n r))
        (36 * (n + 2) ^ 2) (3 * (n + 2)) (fun ct hct => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hct
          have hs2 := algExpr_loc_sum_bounds
            ((List.finRange (numColorVals n)).map (colorEntryTermExpr R n r c))
            (12 * (n + 2) + 5) (2 * (n + 2) + 1) (fun at_ hat => by
              obtain ⟨a, _, rfl⟩ := List.mem_map.mp hat
              have hr1 := colorIndExpr_bounds R n r a
              have hc1 := colorIndExpr_bounds R n c a
              simp only [colorEntryTermExpr, AlgExpr.numGates, AlgExpr.deg]
              exact ⟨by omega, by omega⟩)
          rw [List.length_map, List.length_finRange] at hs2
          simp only [colorColTermExpr, colorEntryExpr, AlgExpr.numGates, AlgExpr.deg]
          constructor <;> nlinarith)
      rw [List.length_map, List.length_finRange] at hs1
      dsimp only [colorRowStepExpr]; exact ⟨by nlinarith, hs1.2⟩)
  rw [List.length_map, List.length_finRange] at hp
  dsimp only [colorRowExpr]; exact ⟨by nlinarith, by nlinarith⟩
private def colorWitEquiv (n : Nat) :
    ((Fin n → Bool) × (Fin n → Fin (colorBitLen n) → Bool)) ≃ (Fin (coloredPermWitnessVars n) → Bool) where
  toFun p idx :=
    if h : idx.val < n then p.1 ⟨idx.val, h⟩
    else
      have hlt : idx.val - n < n * colorBitLen n := by
        have hi := idx.isLt; dsimp only [coloredPermWitnessVars] at hi; omega
      have hLp : 0 < colorBitLen n := by dsimp [colorBitLen]; omega
      p.2 ⟨(idx.val - n) / colorBitLen n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩
        ⟨(idx.val - n) % colorBitLen n, Nat.mod_lt _ hLp⟩
  invFun w := (fun j => w ⟨j.val, by dsimp [coloredPermWitnessVars]; omega⟩,
    fun r ℓ => w ⟨n + r.val * colorBitLen n + ℓ.val, by
      have hr := r.isLt; have hℓ := ℓ.isLt; dsimp only [coloredPermWitnessVars]
      calc n + r.val * colorBitLen n + ℓ.val < n + r.val * colorBitLen n + colorBitLen n := by omega
        _ = n + (r.val + 1) * colorBitLen n := by ring
        _ ≤ n + n * colorBitLen n := Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _⟩)
  left_inv := fun ⟨e, zb⟩ => Prod.ext (funext fun j => by simp [j.isLt]) (funext fun r =>
    funext fun ℓ => by
      have hn : ¬ (n + r.val * colorBitLen n + ℓ.val < n) := by omega
      have hLp : 0 < colorBitLen n := by dsimp [colorBitLen]; omega
      have hsub : n + r.val * colorBitLen n + ℓ.val - n = r.val * colorBitLen n + ℓ.val := by omega
      have hdiv : (r.val * colorBitLen n + ℓ.val) / colorBitLen n = r.val := by
        rw [Nat.mul_comm r.val _, Nat.mul_add_div hLp, Nat.div_eq_of_lt ℓ.isLt, Nat.add_zero]
      have hmod : (r.val * colorBitLen n + ℓ.val) % colorBitLen n = ℓ.val := by
        rw [Nat.mul_comm r.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
      dsimp only; simp only [hn, ↓reduceDIte]
      congr 1
      · apply Fin.ext; dsimp only; rw [hsub]; exact hdiv
      · apply Fin.ext; dsimp only; rw [hsub]; exact hmod)
  right_inv := fun w => funext fun idx => by
    by_cases h : idx.val < n
    · simp only [h, ↓reduceDIte, Fin.eta]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only
      have hda := Nat.div_add_mod (idx.val - n) (colorBitLen n)
      rw [Nat.mul_comm (colorBitLen n) _] at hda; omega
private theorem list_finRange_prod_colorInd {S : Type} [CommRing S] (L : Nat)
    (a : Fin (2 ^ L)) (f : Fin L → Bool) :
    ((List.finRange L).map fun ℓ =>
      if colBitMem L a ℓ then (if f ℓ then (1 : S) else 0)
      else (if f ℓ then 0 else 1)).prod =
      if a = (finPowTwoEquivBool L).symm f then 1 else 0 := by
  classical
  have hprod : ((List.finRange L).map fun ℓ =>
      if colBitMem L a ℓ then (if f ℓ then (1 : S) else 0)
      else (if f ℓ then 0 else 1)).prod =
      ∏ ℓ : Fin L, if colBitMem L a ℓ then (if f ℓ then (1 : S) else 0)
        else (if f ℓ then 0 else 1) := by
    rw [← Fin.prod_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i _ _; simp
  rw [hprod]
  by_cases ha : a = (finPowTwoEquivBool L).symm f
  · subst ha; simp only [↓reduceIte]
    apply Finset.prod_eq_one; intro ℓ _
    have hb : colBitMem L ((finPowTwoEquivBool L).symm f) ℓ = f ℓ := by
      simp [colBitMem, Equiv.apply_symm_apply]
    rw [hb]; cases f ℓ <;> simp
  · simp only [ha, ↓reduceIte]
    have hne_f : finPowTwoEquivBool L a ≠ f := fun heq =>
      ha ((finPowTwoEquivBool L).eq_symm_apply.mpr heq)
    have hex : ∃ ℓ : Fin L, colBitMem L a ℓ ≠ f ℓ := by
      by_contra hall; push Not at hall; exact hne_f (funext hall)
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
    cases hb : colBitMem L a ℓ₀ <;> cases hf : f ℓ₀ <;> simp_all
private theorem colorIndExpr_eval {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) (n : Nat)
    (X : Fin (n * n * numColorVals n) → S) (e : Fin n → Bool)
    (zb : Fin n → Fin (colorBitLen n) → Bool) (r : Fin n) (a : Fin (numColorVals n)) :
    (colorIndExpr R n r a).evalHom ι (concatBoolWitness X (colorWitEquiv n (e, zb))) =
      if a = (finPowTwoEquivBool (colorBitLen n)).symm (zb r) then 1 else 0 := by
  classical
  dsimp only [colorIndExpr]; rw [evalHom_loc_prod, List.map_map]
  have hcon : ((List.finRange (colorBitLen n)).map
      ((AlgExpr.evalHom ι (concatBoolWitness X (colorWitEquiv n (e, zb)))) ∘
        colorIndStepExpr R n r a)) =
      ((List.finRange (colorBitLen n)).map fun ℓ =>
        if colBitMem (colorBitLen n) a ℓ then (if zb r ℓ then (1 : S) else 0)
        else (if zb r ℓ then 0 else 1)) := by
    apply List.map_congr_left; intro ℓ _; dsimp only [Function.comp_def, colorIndStepExpr]
    have hzv : (AlgExpr.var ⟨n * n * numColorVals n + (n + r.val * colorBitLen n + ℓ.val),
          cPermColorVar_lt n r ℓ⟩ : AlgExpr R (cPermTotalVars n)).evalHom ι
          (concatBoolWitness X (colorWitEquiv n (e, zb))) = if zb r ℓ then (1 : S) else 0 := by
      dsimp only [AlgExpr.evalHom, concatBoolWitness]
      have hn1 : ¬ (n * n * numColorVals n + (n + r.val * colorBitLen n + ℓ.val) <
          n * n * numColorVals n) := by omega
      simp only [hn1, ↓reduceDIte]
      have hs1 : n * n * numColorVals n + (n + r.val * colorBitLen n + ℓ.val) -
          n * n * numColorVals n = n + r.val * colorBitLen n + ℓ.val := by omega
      have hn2 : ¬ (n + r.val * colorBitLen n + ℓ.val < n) := by omega
      have hs2 : n + r.val * colorBitLen n + ℓ.val - n = r.val * colorBitLen n + ℓ.val := by omega
      have hLp : 0 < colorBitLen n := by dsimp [colorBitLen]; omega
      have hdiv : (r.val * colorBitLen n + ℓ.val) / colorBitLen n = r.val := by
        rw [Nat.mul_comm r.val _, Nat.mul_add_div hLp, Nat.div_eq_of_lt ℓ.isLt, Nat.add_zero]
      have hmod : (r.val * colorBitLen n + ℓ.val) % colorBitLen n = ℓ.val := by
        rw [Nat.mul_comm r.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
      have hbound : n + r.val * colorBitLen n + ℓ.val < coloredPermWitnessVars n := by
        have := cPermColorVar_lt n r ℓ; dsimp [cPermTotalVars, coloredPermWitnessVars] at this ⊢; omega
      have hidx : (⟨n * n * numColorVals n + (n + r.val * colorBitLen n + ℓ.val) -
          n * n * numColorVals n, by omega⟩ : Fin (coloredPermWitnessVars n)) =
          ⟨n + r.val * colorBitLen n + ℓ.val, hbound⟩ := Fin.ext hs1
      rw [hidx]; refine congrArg (fun b : Bool => if b then (1 : S) else 0) ?_
      simp only [colorWitEquiv, Equiv.coe_fn_mk, hn2, ↓reduceDIte]
      congr 1
      · apply Fin.ext; dsimp only; rw [hs2]; exact hdiv
      · apply Fin.ext; dsimp only; rw [hs2]; exact hmod
    cases colBitMem (colorBitLen n) a ℓ <;> (simp [evalHom_loc_oneSub, hzv]; try (cases zb r ℓ <;> simp))
  rw [hcon]; exact list_finRange_prod_colorInd (colorBitLen n) a (zb r)
/-- **Valiant `VNP` Membership of `coloredPermFamily` (`coloredPermFamily_in_vnp`):**
Over **every** commutative ring `R` (including `ℤ`, `ℚ`, `ZMod 2`, and arbitrary prime fields),
`coloredPermFamily R ∈ InVNP R`. -/
theorem coloredPermFamily_in_vnp (R : Type) [CommRing R] : InVNP R (coloredPermFamily R) := by
  classical
  refine ⟨⟨2, 3, fun n => by
      dsimp only [coloredPermFamily]; have hc := numColorVals_ub n
      calc n * n * numColorVals n ≤ (n + 2) * (n + 2) * (2 * (n + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hc
        _ = 2 * (n + 2) ^ 3 := by ring⟩,
    coloredPermWitnessVars, (fun n => (coloredPermSummandExpr R n).toCircuit), 256, 4, 16, 2,
    ⟨2, 2, fun n => by
      dsimp only [coloredPermWitnessVars]; have hb := colorBitLen_ub n
      calc n + n * colorBitLen n ≤ (n + 2) + (n + 2) * (n + 2) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hb)
        _ ≤ 2 * (n + 2) ^ 2 := by nlinarith⟩,
    fun n => by
      have hsp := (coloredPermSummandExpr R n).toCircuit_spec
      have hs := (colorSignExpr_bounds R n).1; have hr := (colorRowExpr_bounds R n).1
      have : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      dsimp only [coloredPermFamily]; rw [hsp.1]; dsimp only [coloredPermSummandExpr, AlgExpr.numGates]; nlinarith,
    fun n => by
      have hsp := (coloredPermSummandExpr R n).toCircuit_spec
      have hs := (colorSignExpr_bounds R n).2; have hr := (colorRowExpr_bounds R n).2
      dsimp only [coloredPermFamily]; rw [hsp.2.1]; dsimp only [coloredPermSummandExpr, AlgExpr.deg]; nlinarith,
    ?_⟩
  intro S _ ι n X
  dsimp only [coloredPermFamily] at X ⊢; let V := n * n * numColorVals n; let L := colorBitLen n
  have hev : ∀ (e : Fin n → Bool) (zb : Fin n → Fin L → Bool),
      (coloredPermSummandExpr R n).toCircuit.evalHom ι (concatBoolWitness X (colorWitEquiv n (e, zb))) =
        ((allFinFns n n).map fun f =>
          (((List.finRange n).map fun j => if e j then (1 : S) else -1).prod *
            ((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod) *
          ((List.finRange n).map fun r =>
            let zr := (finPowTwoEquivBool L).symm (zb r); let zfr := (finPowTwoEquivBool L).symm (zb (f r))
            if zfr = zr then X (colPermVar n (numColorVals n) r (f r) zr) else 0).prod).sum := fun e zb => by
    rw [(coloredPermSummandExpr R n).toCircuit_spec.2.2]
    dsimp only [coloredPermSummandExpr, colorSignExpr, colorRowExpr, AlgExpr.evalHom]
    rw [evalHom_loc_prod, evalHom_loc_prod, List.map_map, List.map_map]
    have hvar_e : ∀ j : Fin n, concatBoolWitness X (colorWitEquiv n (e, zb))
        ⟨V + j.val, by dsimp [cPermTotalVars, coloredPermWitnessVars, V]; omega⟩ =
        if e j then (1 : S) else 0 := fun j => by
      dsimp only [concatBoolWitness]; have hn : ¬ (V + j.val < n * n * numColorVals n) := by dsimp [V]; omega
      simp only [hn, ↓reduceDIte]; have hsub : V + j.val - n * n * numColorVals n = j.val := by dsimp [V]; omega
      have hlt : V + j.val - n * n * numColorVals n < n := by omega
      refine congrArg (fun b : Bool => if b then (1 : S) else 0) ?_
      simp only [colorWitEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
      exact congrArg e (Fin.ext hsub)
    have hsign : ((List.finRange n).map ((AlgExpr.evalHom ι (concatBoolWitness X (colorWitEquiv n (e, zb)))) ∘
        colorSignStepExpr R n)) = ((List.finRange n).map fun j => if e j then (1 : S) else -1) :=
      List.map_congr_left fun j _ => by
        dsimp only [Function.comp_def, colorSignStepExpr]; rw [evalHom_loc_sub]; dsimp only [AlgExpr.evalHom]
        rw [show concatBoolWitness X (colorWitEquiv n (e, zb))
          ⟨n * n * numColorVals n + j.val, by dsimp [cPermTotalVars, coloredPermWitnessVars]; omega⟩ =
          if e j then (1 : S) else 0 from hvar_e j, map_one]; cases e j <;> simp
    have hrows : ((List.finRange n).map ((AlgExpr.evalHom ι (concatBoolWitness X (colorWitEquiv n (e, zb)))) ∘
        colorRowStepExpr R n)) = ((List.finRange n).map fun r => ((List.finRange n).map fun c =>
        (if e c then (1 : S) else 0) * if (finPowTwoEquivBool L).symm (zb c) = (finPowTwoEquivBool L).symm (zb r) then
          X (colPermVar n (numColorVals n) r c ((finPowTwoEquivBool L).symm (zb r))) else 0).sum) :=
      List.map_congr_left fun r _ => by
        dsimp only [Function.comp_def, colorRowStepExpr]; rw [evalHom_loc_sum, List.map_map]
        apply congrArg List.sum; apply List.map_congr_left; intro c _
        dsimp only [Function.comp_def, colorColTermExpr, AlgExpr.evalHom, colorEntryExpr]
        rw [evalHom_loc_sum, List.map_map]
        have hcon : ((List.finRange (numColorVals n)).map ((AlgExpr.evalHom ι (concatBoolWitness X (colorWitEquiv
          n (e, zb)))) ∘
            colorEntryTermExpr R n r c)) = ((List.finRange (numColorVals n)).map fun a =>
            if a = (finPowTwoEquivBool L).symm (zb r) then
              (if (finPowTwoEquivBool L).symm (zb c) = (finPowTwoEquivBool L).symm (zb r) then
                X (colPermVar n (numColorVals n) r c ((finPowTwoEquivBool L).symm (zb r))) else 0) else 0) :=
          List.map_congr_left fun a _ => by
            dsimp only [Function.comp_def, colorEntryTermExpr, AlgExpr.evalHom]
            simp only [concatBoolWitness, (colPermVar n (numColorVals n) r c a).isLt, ↓reduceDIte, Fin.eta]
            rw [colorIndExpr_eval ι n X e zb r a, colorIndExpr_eval ι n X e zb c a]; dsimp only [L]
            by_cases ha : a = (finPowTwoEquivBool (colorBitLen n)).symm (zb r)
            · by_cases hcr : (finPowTwoEquivBool (colorBitLen n)).symm (zb c) =
                  (finPowTwoEquivBool (colorBitLen n)).symm (zb r) <;> simp [ha, hcr, Ne.symm]
            · simp [ha]
        have hsum_f : ∀ g : Fin (numColorVals n) → S, ((List.finRange (numColorVals n)).map g).sum = ∑ a, g a :=
          fun g => by
          rw [← Fin.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp
        rw [show concatBoolWitness X (colorWitEquiv n (e, zb))
          ⟨n * n * numColorVals n + c.val, by dsimp [cPermTotalVars, coloredPermWitnessVars]; omega⟩ =
          if e c then (1 : S) else 0 from hvar_e c, hcon, hsum_f, Finset.sum_ite_eq']; simp
    rw [hsign, hrows, prod_sum_allFinFns_loc, list_mul_sum_loc]
    exact congrArg List.sum (List.map_congr_left fun f _ => by rw [list_prod_mul_loc]; ring)
  rw [list_sum_allAssignments_eq_fintype_sum, ← Equiv.sum_comp (colorWitEquiv n), Fintype.sum_prod_type,
    Finset.sum_comm]
  have heach_zb : ∀ zb : Fin n → Fin L → Bool,
      (∑ e : Fin n → Bool,
        (coloredPermSummandExpr R n).toCircuit.evalHom ι (concatBoolWitness X (colorWitEquiv n (e, zb)))) =
      ((allPermFns n).map fun σ => let z := fun r => (finPowTwoEquivBool L).symm (zb r)
        if _ : ∀ r : Fin n, z (σ r) = z r then
          ((List.finRange n).map fun r => X (colPermVar n (numColorVals n) r (σ r) (z r))).prod else 0).sum :=
            fun zb => by
    rw [← list_sum_allAssignments_eq_fintype_sum n,
      show ((allAssignments n).map fun e => (coloredPermSummandExpr R n).toCircuit.evalHom ι
        (concatBoolWitness X (colorWitEquiv n (e, zb)))) = _ from List.map_congr_left fun e _ =>
          hev e zb, list_sum_swap_loc]
    have hff : ((allFinFns n n).map fun f => ((allAssignments n).map fun e =>
          (((List.finRange n).map fun j => if e j then (1 : S) else -1).prod *
            ((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod) *
          ((List.finRange n).map fun r =>
            let zr := (finPowTwoEquivBool L).symm (zb r); let zfr := (finPowTwoEquivBool L).symm (zb (f r))
            if zfr = zr then X (colPermVar n (numColorVals n) r (f r) zr) else 0).prod).sum) =
        ((allFinFns n n).map fun f => if isSurjBool n f then
          ((List.finRange n).map fun r =>
            let zr := (finPowTwoEquivBool L).symm (zb r); let zfr := (finPowTwoEquivBool L).symm (zb (f r))
            if zfr = zr then X (colPermVar n (numColorVals n) r (f r) zr) else 0).prod else 0) :=
      List.map_congr_left fun f _ => by rw [← list_sum_mul_loc, ryser_perm_coeff_loc]; cases isSurjBool n f <;> simp
    have hflt : ∀ (xs : List (Fin n → Fin n)) (p : (Fin n → Fin n) → Bool) (g : (Fin n → Fin n) → S),
        ((xs.filter p).map g).sum = (xs.map fun a => if p a then g a else 0).sum := fun xs p g => by
      induction xs with | nil => simp | cons x xs ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]; cases p x <;> simp [ih]
    rw [hff]; unfold allPermFns; rw [hflt]
    refine congrArg List.sum (List.map_congr_left fun σ _ => ?_)
    cases isSurjBool n σ
    · simp
    · simp only [↓reduceIte]
      by_cases hz : ∀ r : Fin n, (finPowTwoEquivBool L).symm (zb (σ r)) = (finPowTwoEquivBool L).symm (zb r)
      · rw [dite_eq_left_iff.mpr fun h => absurd hz h]
        exact congrArg List.prod (List.map_congr_left fun r _ => by simp [hz r])
      · rw [dite_eq_right_iff.mpr fun h => absurd h hz]
        have hex : ∃ r : Fin n, (finPowTwoEquivBool L).symm (zb (σ r)) ≠ (finPowTwoEquivBool L).symm (zb r) := by
          by_contra hall; push Not at hall; exact hz hall
        obtain ⟨r₀, hr₀⟩ := hex
        exact List.prod_eq_zero (List.mem_map.mpr ⟨r₀, List.mem_finRange r₀, by simp [hr₀]⟩)
  simp_rw [heach_zb]
  have hfin_zb : ∀ (xs : List (Fin n → Fin n)) (f : (Fin n → Fin L → Bool) → (Fin n → Fin n) → S),
      (∑ zb : Fin n → Fin L → Bool, (xs.map fun σ => f zb σ).sum) = (xs.map fun σ => ∑ zb, f zb σ).sum := fun xs f => by
    induction xs with | nil => simp | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hfin_zb]; apply congrArg List.sum; apply List.map_congr_left; intro σ _
  exact (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin n => (finPowTwoEquivBool L).symm)
    (fun z : Fin n → Fin (numColorVals n) => if _ : ∀ r : Fin n, z (σ r) = z r then
      ((List.finRange n).map fun r => X (colPermVar n (numColorVals n) r (σ r) (z r))).prod else 0)).symm
/-- **LLS '17/'19 Parametric `k`-RPT Lower Bound for `ncColoredPerm` (`krpt_ncColoredPerm_lb`):**
Over **every** field `F`, for every `1 ≤ k`, `3 ^ k ≤ d`, and `1 ≤ m`, any `k-RPT` circuit
`C : ParseNCCircuit F (d * d * m)` computing `ncColoredPerm F d m` requires size
`m ^ (d / 3 ^ k) ≤ k * C.size`. -/
theorem krpt_ncColoredPerm_lb {F : Type*} [Field F] {d m k : Nat} (hk : 1 ≤ k) (hd : 3 ^ k ≤ d)
    (hm : 1 ≤ m) (C : ParseNCCircuit F (d * d * m)) (hkrpt : C.IsKRPT k)
    (hC : C.evalOut = ncColoredPerm F d m) : m ^ (d / 3 ^ k) ≤ k * C.size := by
  obtain ⟨A, B, hA, hB, hDisj, hrank⟩ := krpt_exists_pairSplitMat_rank_le hk hd C hkrpt
  let t := d / 3 ^ k
  let eA : Fin t ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let σ₀ := swapPairsPerm hDisj eA eB (fun _ => true)
  let c0 : Fin m := ⟨0, hm⟩; let fill : Fin d → Fin (d * d * m) := fun r => colPermVar d m r r c0
  let uFn : (Fin t → Fin m) → (A → Fin (d * d * m)) := fun vec a => colPermVar d m a.1 (σ₀ a.1) (vec (eA.symm a))
  let vFn : (Fin t → Fin m) → (B → Fin (d * d * m)) := fun vec b => colPermVar d m b.1 (σ₀ b.1) (vec (eB.symm b))
  let sub := (pairSplitMat C.evalOut A B fill).submatrix uFn vFn
  have hsub : sub = 1 := by
    ext vec₁ vec₂
    simp only [sub, Matrix.submatrix_apply, pairSplitMat, Matrix.one_apply, hC, ncColoredPerm, ncCoeff_sum]
    let zOf : Fin d → Fin m := fun r =>
      if hA : r ∈ A then vec₁ (eA.symm ⟨r, hA⟩) else if hB : r ∈ B then vec₂ (eB.symm ⟨r, hB⟩) else c0
    have hσ₀_A : ∀ j : Fin t, σ₀ (eA j).1 = (eB j).1 := fun j => by
      dsimp only [σ₀, swapPairsPerm, Function.Involutive.coe_toPerm, swapPairsFun]; simp [(eA j).2]
    have hσ₀_B : ∀ j : Fin t, σ₀ (eB j).1 = (eA j).1 := fun j => by
      have hnA : (eB j).1 ∉ A := fun h => Finset.disjoint_left.mp hDisj h (eB j).2
      dsimp only [σ₀, swapPairsPerm, Function.Involutive.coe_toPerm, swapPairsFun]; simp [hnA, (eB j).2]
    have hσ₀_out : ∀ r : Fin d, r ∉ A → r ∉ B → σ₀ r = r := fun r hrA hrB => by
      dsimp only [σ₀, swapPairsPerm, Function.Involutive.coe_toPerm, swapPairsFun]; simp [hrA, hrB]
    have hw_eq : pairSplitWord A B fill (uFn vec₁) (vFn vec₂) =
        List.ofFn fun r : Fin d => colPermVar d m r (σ₀ r) (zOf r) :=
      List.ext_getElem (by simp [pairSplitWord]) fun i hi _ => by
        rw [pairSplitWord_getElem, List.getElem_ofFn]; let r : Fin d := ⟨i, by simpa [pairSplitWord] using hi⟩
        change (if hA : r ∈ A then uFn vec₁ ⟨r, hA⟩ else if hB : r ∈ B then vFn vec₂ ⟨r, hB⟩ else fill r) =
          colPermVar d m r (σ₀ r) (zOf r)
        by_cases hrA : r ∈ A
        · simp [hrA, uFn, zOf]
        · by_cases hrB : r ∈ B <;> simp [hrA, hrB, vFn, fill, zOf, hσ₀_out]
    have huniq : ∀ (σ : Equiv.Perm (Fin d)) (z : Fin d → Fin m),
        List.ofFn (fun r : Fin d => colPermVar d m r (σ r) (z r)) =
          pairSplitWord A B fill (uFn vec₁) (vFn vec₂) → σ = σ₀ ∧ z = zOf := fun σ z heq => by
      rw [hw_eq] at heq
      have hpos : ∀ r : Fin d, colPermVar d m r (σ r) (z r) = colPermVar d m r (σ₀ r) (zOf r) := fun r => by
        have hr := congrArg (fun l => l[r.val]?) heq
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hr
        simpa using Option.some.inj hr
      exact ⟨Equiv.ext fun r => (colPermVar_injective d m (hpos r)).2.1,
        funext fun r => (colPermVar_injective d m (hpos r)).2.2⟩
    by_cases hv : vec₁ = vec₂
    · subst hv; simp only [↓reduceIte]
      have hz_inv : ∀ r : Fin d, zOf (σ₀ r) = zOf r := fun r => by
        by_cases hrA : r ∈ A
        · let j := eA.symm ⟨r, hrA⟩; have hσr : σ₀ r = (eB j).1 := by rw [show r = (eA j).1 by simp [j], hσ₀_A j]
          have hnA : (eB j).1 ∉ A := fun h => Finset.disjoint_left.mp hDisj h (eB j).2
          simp only [hσr, zOf, hnA, (eB j).2, hrA, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl
        · by_cases hrB : r ∈ B
          · let j := eB.symm ⟨r, hrB⟩; have hσr : σ₀ r = (eA j).1 := by rw [show r = (eB j).1 by simp [j], hσ₀_B j]
            simp only [hσr, zOf, (eA j).2, hrA, hrB, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl
          · rw [hσ₀_out r hrA hrB]
      rw [Finset.sum_eq_single σ₀]
      · rw [Finset.sum_eq_single zOf]
        · rw [dite_eq_left_iff.mpr fun h => absurd hz_inv h, ← hw_eq, ncCoeff_ncMonomial]; simp
        · intro z _ hz; split_ifs with hzi
          · rw [ncCoeff_ncMonomial]; exact ite_eq_right_iff.mpr fun h => absurd (huniq σ₀ z h).2 hz
          · simp
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · intro σ _ hσ; apply Finset.sum_eq_zero; intro z _; split_ifs with hzi
        · rw [ncCoeff_ncMonomial]; exact ite_eq_right_iff.mpr fun h => absurd (huniq σ z h).1 hσ
        · simp
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · simp only [hv, ↓reduceIte]; apply Finset.sum_eq_zero; intro σ _; apply Finset.sum_eq_zero
      intro z _; split_ifs with hzi
      · rw [ncCoeff_ncMonomial]; refine ite_eq_right_iff.mpr fun h => ?_
        rcases huniq σ z h with ⟨rfl, rfl⟩; exfalso; apply hv; funext j
        have h1 := hzi (eA j).1; have hnA : (eB j).1 ∉ A := fun h => Finset.disjoint_left.mp hDisj h (eB j).2
        simp only [hσ₀_A j, zOf, hnA, (eB j).2, (eA j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h1
        exact h1.symm
      · simp
  have hcard : m ^ t ≤ sub.rank := by rw [hsub, Matrix.rank_one]; simp
  exact le_trans hcard (le_trans (Matrix.rank_submatrix_le _ uFn vFn) (hrank fill))
/-- **`VNP` Separation from `k`-RPT NC Circuits (`krpt_vnp_n_pow_log_d_separation`, LLS '17/'19):**
1. For every `[CommRing R]`, `coloredPermFamily R ∈ InVNP R` unconditionally.
2. Over every `[Field F]`, for every `1 ≤ k` and `n ≥ 3 ^ k`, any `k-RPT` circuit computing
   `ncColoredPerm F n (2 ^ (Nat.log2 n + 1))` requires size `(n + 1) ^ (n / 3 ^ k) ≤ k * C.size`;
   in particular, whenever `3 ^ k * (Nat.log2 n + 1) ≤ n`, size is at least
   `(n + 1) ^ (Nat.log2 n + 1) / k` (`n^{Ω(log d)}`). -/
theorem krpt_vnp_n_pow_log_d_separation :
    (∀ (R : Type) [CommRing R], InVNP R (coloredPermFamily R)) ∧
    (∀ (F : Type*) [Field F] {n k : Nat}, 1 ≤ k → 3 ^ k ≤ n →
      ∀ C : ParseNCCircuit F (n * n * numColorVals n), C.IsKRPT k →
        C.evalOut = ncColoredPerm F n (numColorVals n) →
        (n + 1) ^ (n / 3 ^ k) ≤ k * C.size ∧
        (3 ^ k * (Nat.log2 n + 1) ≤ n → (n + 1) ^ (Nat.log2 n + 1) ≤ k * C.size)) := by
  refine ⟨fun R _ => coloredPermFamily_in_vnp R, fun F _ n k hk hn C hkrpt hC => ?_⟩
  have hcol_lb : n + 1 ≤ numColorVals n := by
    dsimp only [numColorVals, colorBitLen]; cases n with
    | zero => decide
    | succ m =>
        have hlt : m + 1 < 2 ^ (Nat.log2 (m + 1) + 1) := by
          rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) (m + 1)
        omega
  have hmain : (n + 1) ^ (n / 3 ^ k) ≤ k * C.size :=
    le_trans (Nat.pow_le_pow_left hcol_lb _) (krpt_ncColoredPerm_lb hk hn (by omega) C hkrpt hC)
  refine ⟨hmain, fun hlog => ?_⟩
  have hdiv : Nat.log2 n + 1 ≤ n / 3 ^ k :=
    (Nat.le_div_iff_mul_le (pow_pos (by omega) k)).mpr (by rw [mul_comm]; exact hlog)
  exact le_trans (Nat.pow_le_pow_right (by omega) hdiv) hmain

/-! ## Section 4: Deterministic `P`-Time White-Box & Quasipolynomial Black-Box `UPT-PIT` -/
/-- **Heterogeneous Non-Commutative Tensor Independence (`homog_linIndep_mul_prod_het`):**
If `b₁ : Fin r₁ → NCPoly F n` is `F`-linearly independent and homogeneous of degree `d₁`, and
`b₂ : Fin r₂ → NCPoly F n` is `F`-linearly independent and homogeneous of degree `d₂`, then the
`r₁ * r₂` products `(i, j) ↦ b₁ i * b₂ j` are `F`-linearly independent over **every** field `F`. -/
theorem homog_linIndep_mul_prod_het {F : Type*} [Field F] {n d₁ d₂ r₁ r₂ : Nat}
    {b₁ : Fin r₁ → NCPoly F n} {b₂ : Fin r₂ → NCPoly F n}
    (hdeg₁ : ∀ i, IsHomogNCPoly d₁ (b₁ i)) (hdeg₂ : ∀ j, IsHomogNCPoly d₂ (b₂ j))
    (hli₁ : LinearIndependent F b₁) (hli₂ : LinearIndependent F b₂) :
    LinearIndependent F (fun p : Fin r₁ × Fin r₂ => b₁ p.1 * b₂ p.2) := by
  rw [Fintype.linearIndependent_iff] at hli₁ hli₂ ⊢; intro c hc
  have hrow : ∀ (v : List (Fin n)), v.length = d₂ →
      ∀ i : Fin r₁, ∑ j : Fin r₂, c (i, j) * ncCoeff v (b₂ j) = 0 := by
    intro v hv; apply hli₁ (fun i => ∑ j : Fin r₂, c (i, j) * ncCoeff v (b₂ j))
    apply ncCoeff_ext; intro u; rw [ncCoeff_zero, ncCoeff_sum]
    by_cases hu : u.length = d₁
    · have hcomb := congrArg (ncCoeff (u ++ v)) hc
      rw [ncCoeff_zero, ncCoeff_sum, Fintype.sum_prod_type] at hcomb
      have hlhs : (∑ i : Fin r₁, ncCoeff u ((∑ j : Fin r₂, c (i, j) * ncCoeff v (b₂ j)) • b₁ i)) =
          ∑ i : Fin r₁, ∑ j : Fin r₂, ncCoeff (u ++ v) (c (i, j) • (b₁ i * b₂ j)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [ncCoeff_smul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ncCoeff_smul, ncCoeff_mul_of_isHomog (hdeg₁ i) (hdeg₂ j) (by rw [List.length_append, hu, hv]),
            show (u ++ v).take d₁ = u by rw [← hu]; exact List.take_left,
            show (u ++ v).drop d₁ = v by rw [← hu]; exact List.drop_left]; ring
      rw [hlhs, hcomb]
    · exact Finset.sum_eq_zero fun i _ => by
        rw [ncCoeff_smul, show ncCoeff u (b₁ i) = 0 from by_contra fun hne => hu (hdeg₁ i u hne), mul_zero]
  intro ⟨i, j⟩
  refine hli₂ (fun j' => c (i, j')) (ncCoeff_ext fun v => ?_) j
  rw [ncCoeff_zero, ncCoeff_sum]
  by_cases hv : v.length = d₂
  · simpa [ncCoeff_smul] using hrow v hv i
  · exact Finset.sum_eq_zero fun j' _ => by
      rw [ncCoeff_smul, show ncCoeff v (b₂ j') = 0 from by_contra fun hne => hv (hdeg₂ j' v hne), mul_zero]
/-- Strict every-gate `UPT` predicate (`LLS '17/'19` Def. 2.3): every gate `v` of `C` has at most
one parse-tree shape (`(C.parseSet v).card ≤ 1`). Implies `C.IsUPT`. -/
def ParseNCCircuit.IsEveryGateUPT {F : Type*} {n : Nat} (C : ParseNCCircuit F n) : Prop :=
  ∀ v : Fin C.size, (C.parseSet v).card ≤ 1
/-- Bottom-up non-emptiness test `C.isNonEmpty v`: `true` iff `(C.parseSet v).Nonempty`. -/
def ParseNCCircuit.isNonEmpty {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (v : Fin C.size) : Bool :=
  match C.gate v with
  | .zero => false | .var _ => true
  | .smul _ a => C.isNonEmpty ⟨a.val, lt_trans a.isLt v.isLt⟩
  | .add a b => C.isNonEmpty ⟨a.val, lt_trans a.isLt v.isLt⟩ || C.isNonEmpty ⟨b.val, lt_trans b.isLt v.isLt⟩
  | .mul a b => C.isNonEmpty ⟨a.val, lt_trans a.isLt v.isLt⟩ && C.isNonEmpty ⟨b.val, lt_trans b.isLt v.isLt⟩
termination_by v.val
private theorem isNonEmpty_iff {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (v : Fin C.size) :
    C.isNonEmpty v = true ↔ (C.parseSet v).Nonempty := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    subst hv; unfold ParseNCCircuit.isNonEmpty
    cases hg : C.gate v with
    | zero => rw [C.parseSet_zero v hg]; simp
    | var i => rw [C.parseSet_var v i hg]; simp
    | smul c a => rw [C.parseSet_smul v c a hg]; exact ih a.val a.isLt _ rfl
    | add a b =>
        rw [C.parseSet_add v a b hg, Bool.or_eq_true, Finset.union_nonempty,
          ih a.val a.isLt _ rfl, ih b.val b.isLt _ rfl]
    | mul a b =>
        rw [C.parseSet_mul v a b hg, Bool.and_eq_true, ih a.val a.isLt _ rfl, ih b.val b.isLt _ rfl]
        exact ⟨fun ⟨⟨Ta, hTa⟩, ⟨Tb, hTb⟩⟩ =>
          ⟨.node Ta Tb, Finset.mem_image.mpr ⟨(Ta, Tb), Finset.mem_product.mpr ⟨hTa, hTb⟩, rfl⟩⟩,
          fun ⟨_, h⟩ => by obtain ⟨⟨Ta, Tb⟩, hab, _⟩ := Finset.mem_image.mp h
                           exact ⟨⟨Ta, (Finset.mem_product.mp hab).1⟩, ⟨Tb, (Finset.mem_product.mp hab).2⟩⟩⟩
private theorem evalGate_eq_zero_of_isNonEmpty_false {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) {v : Fin C.size} (h : C.isNonEmpty v = false) : C.evalGate v = 0 := by
  have hemp : C.parseSet v = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne => by
    rw [(isNonEmpty_iff C v).mpr hne] at h; exact Bool.noConfusion h
  rw [C.evalGate_eq_sum_parseSet v, hemp, Finset.sum_empty]
private theorem everyGateUPT_card_eq_one {F : Type*} {n : Nat} {C : ParseNCCircuit F n}
    (hUPT : C.IsEveryGateUPT) {v : Fin C.size} (h : C.isNonEmpty v = true) : (C.parseSet v).card = 1 := by
  have h1 := Finset.card_pos.mpr ((isNonEmpty_iff C v).mp h); have h2 := hUPT v; omega
private def isGenGate {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (w : Fin C.size) : Bool :=
  match C.gate w with | .var _ | .mul _ _ => true | _ => false
/-- Strip unary `.smul` and `.add` gates down to a non-empty generator (`.var` or `.mul`) gate. -/
def ParseNCCircuit.stripToGen {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (u : Fin C.size) : Fin C.size :=
  match C.gate u with
  | .smul _ a => C.stripToGen ⟨a.val, lt_trans a.isLt u.isLt⟩
  | .add a b =>
      if C.isNonEmpty ⟨a.val, lt_trans a.isLt u.isLt⟩ then C.stripToGen ⟨a.val, lt_trans a.isLt u.isLt⟩
      else C.stripToGen ⟨b.val, lt_trans b.isLt u.isLt⟩
  | _ => u
termination_by u.val
private theorem stripToGen_le {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (u : Fin C.size) :
    (C.stripToGen u).val ≤ u.val := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    subst hu; unfold ParseNCCircuit.stripToGen
    cases hg : C.gate u with
    | smul _ a => exact le_trans (ih a.val a.isLt _ rfl) (le_of_lt a.isLt)
    | add a b =>
        dsimp only; split_ifs
        · exact le_trans (ih a.val a.isLt _ rfl) (le_of_lt a.isLt)
        · exact le_trans (ih b.val b.isLt _ rfl) (le_of_lt b.isLt)
    | _ => exact le_refl _
private theorem stripToGen_spec {F : Type*} {n : Nat} {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT)
    {u : Fin C.size} (hne : C.isNonEmpty u = true) :
    C.isNonEmpty (C.stripToGen u) = true ∧ C.parseSet (C.stripToGen u) = C.parseSet u ∧
      isGenGate C (C.stripToGen u) = true := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    subst hu; have hc1 := everyGateUPT_card_eq_one hUPT hne; unfold ParseNCCircuit.stripToGen
    cases hg : C.gate u with
    | zero => exfalso; unfold ParseNCCircuit.isNonEmpty at hne; rw [hg] at hne; exact Bool.noConfusion hne
    | var _ | mul _ _ => exact ⟨hne, rfl, by simp [isGenGate, hg]⟩
    | smul c a =>
        have ha : C.isNonEmpty ⟨a.val, lt_trans a.isLt u.isLt⟩ = true := by
          unfold ParseNCCircuit.isNonEmpty at hne; rwa [hg] at hne
        obtain ⟨h1, h2, h3⟩ := ih a.val a.isLt ha rfl
        exact ⟨h1, h2.trans (C.parseSet_smul u c a hg).symm, h3⟩
    | add a b =>
        have hps := C.parseSet_add u a b hg
        have hor : C.isNonEmpty ⟨a.val, lt_trans a.isLt u.isLt⟩ = true ∨
            C.isNonEmpty ⟨b.val, lt_trans b.isLt u.isLt⟩ = true := by
          unfold ParseNCCircuit.isNonEmpty at hne; rwa [hg, Bool.or_eq_true] at hne
        dsimp only; split_ifs with ha
        · obtain ⟨h1, h2, h3⟩ := ih a.val a.isLt ha rfl
          exact ⟨h1, h2.trans (Finset.eq_of_subset_of_card_le (hps ▸ Finset.subset_union_left)
            (by have := Finset.card_pos.mpr ((isNonEmpty_iff C _).mp ha); omega)), h3⟩
        · have hb := hor.resolve_left ha; obtain ⟨h1, h2, h3⟩ := ih b.val b.isLt hb rfl
          exact ⟨h1, h2.trans (Finset.eq_of_subset_of_card_le (hps ▸ Finset.subset_union_right)
            (by have := Finset.card_pos.mpr ((isNonEmpty_iff C _).mp hb); omega)), h3⟩
/-- DAG-level shape equality `C.sameShape u v` without materializing exponential parse trees. -/
def ParseNCCircuit.sameShape {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (u v : Fin C.size) : Bool :=
  if !C.isNonEmpty u || !C.isNonEmpty v then false
  else
    let gu := C.stripToGen u; let gv := C.stripToGen v
    match C.gate gu, C.gate gv with
    | .var _, .var _ => true
    | .mul a₁ b₁, .mul a₂ b₂ =>
        C.sameShape ⟨a₁.val, lt_trans a₁.isLt gu.isLt⟩ ⟨a₂.val, lt_trans a₂.isLt gv.isLt⟩ &&
        C.sameShape ⟨b₁.val, lt_trans b₁.isLt gu.isLt⟩ ⟨b₂.val, lt_trans b₂.isLt gv.isLt⟩
    | _, _ => false
termination_by u.val + v.val
decreasing_by
  · have := stripToGen_le C u; have := stripToGen_le C v; have := a₁.isLt; have := a₂.isLt; omega
  · have := stripToGen_le C u; have := stripToGen_le C v; have := b₁.isLt; have := b₂.isLt; omega
private theorem sameShape_iff {F : Type*} {n : Nat} {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT)
    {u v : Fin C.size} (hu : C.isNonEmpty u = true) (hv : C.isNonEmpty v = true) :
    C.sameShape u v = true ↔ C.parseSet u = C.parseSet v := by
  induction hm : u.val + v.val using Nat.strong_induction_on generalizing u v with
  | _ m ih =>
    subst hm; obtain ⟨hgu_ne, hgup, hgug⟩ := stripToGen_spec hUPT hu
    obtain ⟨hgv_ne, hgvp, hgvg⟩ := stripToGen_spec hUPT hv
    have hgu_le := stripToGen_le C u; have hgv_le := stripToGen_le C v
    unfold ParseNCCircuit.sameShape
    simp only [hu, hv, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [← hgup, ← hgvp]
    cases h1 : C.gate (C.stripToGen u) <;> cases h2 : C.gate (C.stripToGen v) <;>
      try (unfold isGenGate at hgug hgvg; simp [h1, h2] at hgug hgvg)
    · rw [C.parseSet_var _ _ h1, C.parseSet_var _ _ h2]; simp
    · rename_i i a₂ b₂
      obtain ⟨T, hT⟩ := (isNonEmpty_iff C _).mp hgv_ne
      rw [C.parseSet_mul _ a₂ b₂ h2] at hT; obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp hT
      rw [C.parseSet_var _ _ h1, C.parseSet_mul _ a₂ b₂ h2]; simp only [Bool.false_eq_true, false_iff]
      intro heq; exact ParseShape.noConfusion (Finset.mem_singleton.mp (heq ▸ hT))
    · rename_i a₁ b₁ i
      obtain ⟨T, hT⟩ := (isNonEmpty_iff C _).mp hgu_ne
      rw [C.parseSet_mul _ a₁ b₁ h1] at hT; obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp hT
      rw [C.parseSet_mul _ a₁ b₁ h1, C.parseSet_var _ _ h2]; simp only [Bool.false_eq_true, false_iff]
      intro heq; exact ParseShape.noConfusion (Finset.mem_singleton.mp (heq.symm ▸ hT))
    · rename_i a₁ b₁ a₂ b₂
      unfold ParseNCCircuit.isNonEmpty at hgu_ne hgv_ne
      rw [h1, Bool.and_eq_true] at hgu_ne; rw [h2, Bool.and_eq_true] at hgv_ne
      rw [Bool.and_eq_true, ih (a₁.val + a₂.val) (by have := a₁.isLt; have := a₂.isLt; omega) hgu_ne.1 hgv_ne.1 rfl,
        ih (b₁.val + b₂.val) (by have := b₁.isLt; have := b₂.isLt; omega) hgu_ne.2 hgv_ne.2 rfl]
      obtain ⟨Ta1, hTa1⟩ := Finset.card_eq_one.mp (everyGateUPT_card_eq_one hUPT hgu_ne.1)
      obtain ⟨Tb1, hTb1⟩ := Finset.card_eq_one.mp (everyGateUPT_card_eq_one hUPT hgu_ne.2)
      obtain ⟨Ta2, hTa2⟩ := Finset.card_eq_one.mp (everyGateUPT_card_eq_one hUPT hgv_ne.1)
      obtain ⟨Tb2, hTb2⟩ := Finset.card_eq_one.mp (everyGateUPT_card_eq_one hUPT hgv_ne.2)
      rw [C.parseSet_mul _ a₁ b₁ h1, C.parseSet_mul _ a₂ b₂ h2, hTa1, hTb1, hTa2, hTb2]
      simp [Finset.image_singleton, Finset.singleton_inj]
/-- Canonical generator class `C.uptCls v`: smallest non-empty `.var`/`.mul` gate sharing `v`'s
unique parse shape (`none` for empty gates). -/
def ParseNCCircuit.uptCls {F : Type*} {n : Nat} (C : ParseNCCircuit F n) (v : Fin C.size) : Option (Fin C.size) :=
  if !C.isNonEmpty v then none
  else (List.finRange C.size).find? fun u => C.isNonEmpty u && isGenGate C u && C.sameShape u v
private theorem uptCls_spec {F : Type*} {n : Nat} {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT) (v : Fin C.size) :
    (C.isNonEmpty v = false → C.uptCls v = none) ∧
    (C.isNonEmpty v = true → ∃ r : Fin C.size, C.uptCls v = some r ∧ r.val ≤ v.val ∧
      C.isNonEmpty r = true ∧ isGenGate C r = true ∧ C.parseSet r = C.parseSet v ∧ C.uptCls r = some r) := by
  refine ⟨fun hf => by unfold ParseNCCircuit.uptCls; simp [hf], fun hne => ?_⟩
  unfold ParseNCCircuit.uptCls; simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let p : Fin C.size → Bool := fun u => C.isNonEmpty u && isGenGate C u && C.sameShape u v
  obtain ⟨hgne, hgp, hgg⟩ := stripToGen_spec hUPT hne
  have hpg : p (C.stripToGen v) = true := by simp [p, hgne, hgg, (sameShape_iff hUPT hgne hne).mpr hgp]
  cases hfind : (List.finRange C.size).find? p with
  | none => exact absurd hpg (by simp [List.find?_eq_none.mp hfind _ (List.mem_finRange _)])
  | some r =>
      have hpr := List.find?_some hfind; simp only [p, Bool.and_eq_true] at hpr
      have hrp := (sameShape_iff hUPT hpr.1.1 hne).mp hpr.2
      obtain ⟨_, idx, hidx, hget, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hr_le : r.val ≤ (C.stripToGen v).val := by
        by_contra hlt; have hidx_eq : idx = r.val := by simpa using congrArg Fin.val hget
        have hbad := hfirst (C.stripToGen v).val (by omega)
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, hpg, Bool.not_true] at hbad; exact Bool.noConfusion hbad
      have hpr_eq : (fun u : Fin C.size => C.isNonEmpty u && isGenGate C u && C.sameShape u r) = p := by
        funext u; dsimp only [p]; cases hu : C.isNonEmpty u <;> simp
        cases isGenGate C u <;> simp
        exact Bool.eq_iff_iff.mpr ((sameShape_iff hUPT hu hpr.1.1).trans
          (by rw [hrp]; exact (sameShape_iff hUPT hu hne).symm))
      exact ⟨r, rfl, le_trans hr_le (stripToGen_le C v), hpr.1.1, hpr.1.2, hrp, by
        simp only [hpr.1.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpr_eq, hfind]⟩
private theorem uptCls_eq_iff {F : Type*} {n : Nat} {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT)
    {u v : Fin C.size} (hu : C.isNonEmpty u = true) (hv : C.isNonEmpty v = true) :
    C.uptCls u = C.uptCls v ↔ C.parseSet u = C.parseSet v := by
  constructor
  · intro heq
    obtain ⟨ru, hru, _, _, _, hrup, _⟩ := (uptCls_spec hUPT u).2 hu
    obtain ⟨rv, hrv, _, _, _, hrvp, _⟩ := (uptCls_spec hUPT v).2 hv
    rw [hru, hrv] at heq; rw [← hrup, Option.some.inj heq, hrvp]
  · intro hp; unfold ParseNCCircuit.uptCls; simp only [hu, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext w; cases hw : C.isNonEmpty w <;> simp
    cases isGenGate C w <;> simp
    exact Bool.eq_iff_iff.mpr ((sameShape_iff hUPT hw hu).trans (by rw [hp]; exact (sameShape_iff hUPT hw hv).symm))
/-- Compressed linearly independent basis coordinates for one canonical shape class `r` of a `UPT`
circuit of size `s`: active rank `rk ≤ s` and per-gate coordinate map `coords`. -/
structure UPTClassBasis (F : Type*) (s : Nat) : Type _ where
  -- Active basis dimension for this shape class (`rk ≤ s`).
  rk : Nat
  -- Coordinate vector `coords u : Fin rk → F` of gate `u` in the class basis.
  coords : Fin s → Fin rk → F
/-- Bottom-up linear-form vectors in `F^n` for all gates belonging to leaf shape class `r`. -/
def uptLeafVecs {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) (r : Fin C.size)
    (u : Fin C.size) : Fin n → F :=
  if C.uptCls u != some r then fun _ => 0
  else match C.gate u with
    | .var i => fun j => if j = i then 1 else 0
    | .smul c a => fun j => c * uptLeafVecs C r ⟨a.val, lt_trans a.isLt u.isLt⟩ j
    | .add a b => fun j =>
        uptLeafVecs C r ⟨a.val, lt_trans a.isLt u.isLt⟩ j + uptLeafVecs C r ⟨b.val, lt_trans b.isLt u.isLt⟩ j
    | _ => fun _ => 0
termination_by u.val
/-- Bottom-up tensor vectors in `F^{rkL * rkR}` for all gates in `.mul` shape class `r`. -/
def uptMulVecs {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) (r : Fin C.size)
    (stL stR : UPTClassBasis F C.size) (u : Fin C.size) : Fin (stL.rk * stR.rk) → F :=
  if C.uptCls u != some r then fun _ => 0
  else match C.gate u with
    | .mul a b => fun p =>
        let ab := finProdFinEquiv.symm p
        stL.coords ⟨a.val, lt_trans a.isLt u.isLt⟩ ab.1 * stR.coords ⟨b.val, lt_trans b.isLt u.isLt⟩ ab.2
    | .smul c a => fun p => c * uptMulVecs C r stL stR ⟨a.val, lt_trans a.isLt u.isLt⟩ p
    | .add a b => fun p =>
        uptMulVecs C r stL stR ⟨a.val, lt_trans a.isLt u.isLt⟩ p +
        uptMulVecs C r stL stR ⟨b.val, lt_trans b.isLt u.isLt⟩ p
    | _ => fun _ => 0
termination_by u.val
/-- Bottom-up homogeneous basis compression `C.uptClassBasis r` for canonical shape class `r`
using `ajmrBuildBasis` and `ajmrCoords`. -/
def ParseNCCircuit.uptClassBasis {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : ParseNCCircuit F n) (r : Fin C.size) : UPTClassBasis F C.size :=
  if C.uptCls r != some r then ⟨0, fun _ i => i.elim0⟩
  else match C.gate r with
    | .var _ =>
        let vecs := uptLeafVecs C r; let B := ajmrBuildBasis vecs
        ⟨B.length, fun u => ajmrCoords B (vecs u)⟩
    | .mul a₀ b₀ =>
        match C.uptCls ⟨a₀.val, lt_trans a₀.isLt r.isLt⟩, C.uptCls ⟨b₀.val, lt_trans b₀.isLt r.isLt⟩ with
        | some cL, some cR =>
            if _hL : cL.val < r.val then
              if _hR : cR.val < r.val then
                let stL := C.uptClassBasis cL; let stR := C.uptClassBasis cR
                let vecs := uptMulVecs C r stL stR; let B := ajmrBuildBasis vecs
                ⟨B.length, fun u => ajmrCoords B (vecs u)⟩
              else ⟨0, fun _ i => i.elim0⟩
            else ⟨0, fun _ i => i.elim0⟩
        | _, _ => ⟨0, fun _ i => i.elim0⟩
    | _ => ⟨0, fun _ i => i.elim0⟩
termination_by r.val
private theorem uptClassBasis_var {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : ParseNCCircuit F n) {r : Fin C.size} {i : Fin n} (hr : C.uptCls r = some r)
    (hg : C.gate r = .var i) :
    C.uptClassBasis r = ⟨(ajmrBuildBasis (uptLeafVecs C r)).length,
      fun u => ajmrCoords (ajmrBuildBasis (uptLeafVecs C r)) (uptLeafVecs C r u)⟩ := by
  rw [ParseNCCircuit.uptClassBasis]; simp [hr, hg]
private theorem uptClassBasis_mul {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : ParseNCCircuit F n) {r cL cR : Fin C.size} {a₀ b₀ : Fin r.val} (hr : C.uptCls r = some r)
    (hg : C.gate r = .mul a₀ b₀) (hcL : C.uptCls ⟨a₀.val, lt_trans a₀.isLt r.isLt⟩ = some cL)
    (hcR : C.uptCls ⟨b₀.val, lt_trans b₀.isLt r.isLt⟩ = some cR) (hL : cL.val < r.val) (hR : cR.val < r.val) :
    let vecs := uptMulVecs C r (C.uptClassBasis cL) (C.uptClassBasis cR)
    C.uptClassBasis r = ⟨(ajmrBuildBasis vecs).length, fun u => ajmrCoords (ajmrBuildBasis vecs) (vecs u)⟩ := by
  intro vecs; rw [ParseNCCircuit.uptClassBasis]; simp [hr, hg, hcL, hcR, hL, hR, vecs]
/-- **Deterministic Polynomial-Time White-Box `UPT-PIT` Algorithm (`uptWhiteBoxPIT`, LLS '17/'19):**
Returns `true` iff `C.out` is empty or has zero coordinates in its canonical shape-class
compressed linearly independent basis. -/
def uptWhiteBoxPIT {F : Type*} [Field F] [DecidableEq F] {n : Nat} (C : ParseNCCircuit F n) : Bool :=
  match C.uptCls C.out with
  | none => true
  | some r => let st := C.uptClassBasis r; decide (∀ t : Fin st.rk, st.coords C.out t = 0)
private theorem uptCls_some_isNonEmpty {F : Type*} {n : Nat} {C : ParseNCCircuit F n}
    (hUPT : C.IsEveryGateUPT) {u r : Fin C.size} (hu : C.uptCls u = some r) : C.isNonEmpty u = true := by
  cases h : C.isNonEmpty u
  · rw [(uptCls_spec hUPT u).1 h] at hu; exact absurd hu (by simp)
  · rfl
private theorem upt_add_child_cls {F : Type*} {n : Nat} {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT)
    {u r : Fin C.size} (hu : C.uptCls u = some r) {a b : Fin u.val} (hg : C.gate u = .add a b) :
    (C.isNonEmpty ⟨a.val, lt_trans a.isLt u.isLt⟩ = true → C.uptCls ⟨a.val, lt_trans a.isLt u.isLt⟩ = some r) ∧
    (C.isNonEmpty ⟨b.val, lt_trans b.isLt u.isLt⟩ = true → C.uptCls ⟨b.val, lt_trans b.isLt u.isLt⟩ = some r) := by
  have hune := uptCls_some_isNonEmpty hUPT hu
  have hc1 := everyGateUPT_card_eq_one hUPT hune; have hps := C.parseSet_add u a b hg
  constructor <;> intro hne
  · rw [← hu]; exact (uptCls_eq_iff hUPT hne hune).mpr (Finset.eq_of_subset_of_card_le (hps ▸ Finset.subset_union_left)
      (by have := Finset.card_pos.mpr ((isNonEmpty_iff C _).mp hne); omega))
  · rw [← hu]; exact (uptCls_eq_iff hUPT hne hune).mpr (Finset.eq_of_subset_of_card_le (hps ▸ Finset.subset_union_right)
      (by have := Finset.card_pos.mpr ((isNonEmpty_iff C _).mp hne); omega))
private theorem uptClassBasis_invariant {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT) :
    ∀ (k : Nat) (hk : k < C.size),
      let r : Fin C.size := ⟨k, hk⟩
      C.uptCls r = some r → (C.uptClassBasis r).rk ≤ C.size ∧
      ∃ (T : ParseShape) (poly : Fin (C.uptClassBasis r).rk → NCPoly F n),
        C.parseSet r = {T} ∧ (∀ t, IsHomogNCPoly T.deg (poly t)) ∧ LinearIndependent F poly ∧
        ∀ u : Fin C.size, C.uptCls u = some r →
          C.evalGate u = ∑ t : Fin (C.uptClassBasis r).rk, (C.uptClassBasis r).coords u t • poly t := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk r hr; have hrne := uptCls_some_isNonEmpty hUPT hr
    obtain ⟨r', hr', _, _, hrg, _, _⟩ := (uptCls_spec hUPT r).2 hrne
    rw [hr] at hr'; cases Option.some.inj hr'
    cases hgr : C.gate r with
    | var i₀ =>
        rw [uptClassBasis_var C hr hgr]; dsimp only
        let vecs := uptLeafVecs C r; let B := ajmrBuildBasis vecs
        let poly : Fin B.length → NCPoly F n := fun t => ∑ j : Fin n, (B[t.val]).2 j • ncVar F j
        have hvec_eval : ∀ u : Fin C.size, C.uptCls u = some r →
            C.evalGate u = ∑ j : Fin n, vecs u j • ncVar F j := by
          intro u hu; induction hu' : u.val using Nat.strong_induction_on generalizing u with
          | _ m ihm =>
            subst hu'; have hune := uptCls_some_isNonEmpty hUPT hu
            have hup : C.parseSet u = {.leaf} := by
              rw [(uptCls_eq_iff hUPT hune hrne).mp (hu.trans hr.symm), C.parseSet_var r i₀ hgr]
            dsimp only [vecs]; unfold uptLeafVecs; simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            cases hgu : C.gate u with
            | zero => exfalso; rw [C.parseSet_zero u hgu] at hup; exact Finset.empty_ne_singleton _ hup
            | var i =>
                rw [C.evalGate_var u i hgu, Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [hji]
                · intro h; exact absurd (Finset.mem_univ _) h
            | smul c a =>
                have ha_ne : C.isNonEmpty ⟨a.val, lt_trans a.isLt u.isLt⟩ = true := by
                  unfold ParseNCCircuit.isNonEmpty at hune; rwa [hgu] at hune
                have hac : C.uptCls ⟨a.val, lt_trans a.isLt u.isLt⟩ = some r := by
                  rw [← hu]; exact (uptCls_eq_iff hUPT ha_ne hune).mpr (C.parseSet_smul u c a hgu).symm
                rw [C.evalGate_smul u c a hgu, ihm a.val a.isLt _ hac rfl, Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
            | add a b =>
                obtain ⟨ha_cls, hb_cls⟩ := upt_add_child_cls hUPT hu hgu
                have hside : ∀ (w : Fin C.size), w.val < u.val → (C.isNonEmpty w = true → C.uptCls w = some r) →
                    C.evalGate w = ∑ j : Fin n, uptLeafVecs C r w j • ncVar F j := fun w hlt hw => by
                  by_cases hne : C.isNonEmpty w = true
                  · exact ihm w.val hlt w (hw hne) rfl
                  · have hf := Bool.eq_false_iff.mpr hne; rw [evalGate_eq_zero_of_isNonEmpty_false C hf]; symm
                    exact Finset.sum_eq_zero fun j _ => by unfold uptLeafVecs; simp [(uptCls_spec hUPT w).1 hf]
                rw [C.evalGate_add u a b hgu, hside _ a.isLt ha_cls, hside _ b.isLt hb_cls, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by rw [← add_smul]
            | mul a b =>
                exfalso; unfold ParseNCCircuit.isNonEmpty at hune; rw [hgu, Bool.and_eq_true] at hune
                obtain ⟨Ta, hTa⟩ := (isNonEmpty_iff C _).mp hune.1; obtain ⟨Tb, hTb⟩ := (isNonEmpty_iff C _).mp hune.2
                have hm : ParseShape.node Ta Tb ∈ C.parseSet u := by
                  rw [C.parseSet_mul u a b hgu]
                  exact Finset.mem_image.mpr ⟨(Ta, Tb), Finset.mem_product.mpr ⟨hTa, hTb⟩, rfl⟩
                rw [hup] at hm; exact ParseShape.noConfusion (Finset.mem_singleton.mp hm)
        refine ⟨ajmrBuildBasis_length_le vecs, .leaf, poly, C.parseSet_var r i₀ hgr,
          fun t => isHomogNCPoly_sum _ _ fun j _ => fun w hw => by
            rw [ncCoeff_smul] at hw
            exact isHomogNCPoly_ncMonomial [j] (1 : F) w fun h0 => hw (by rw [ncVar, h0, mul_zero]),
          linearIndependent_linComb_poly (validBasis_ajmrBuildBasis vecs).linearIndependent
            (linearIndependent_ncVar F n),
          fun u hu => ?_⟩
        rw [hvec_eval u hu]; dsimp only [poly]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul, ← ajmrCoords_reconstruct vecs u j]
    | mul a₀ b₀ =>
        have hrne' := hrne; unfold ParseNCCircuit.isNonEmpty at hrne'; rw [hgr, Bool.and_eq_true] at hrne'
        obtain ⟨cL, hcL, hcL_le, hcL_ne, _, hcL_p, hcL_self⟩ :=
          (uptCls_spec hUPT ⟨a₀.val, lt_trans a₀.isLt r.isLt⟩).2 hrne'.1
        obtain ⟨cR, hcR, hcR_le, hcR_ne, _, hcR_p, hcR_self⟩ :=
          (uptCls_spec hUPT ⟨b₀.val, lt_trans b₀.isLt r.isLt⟩).2 hrne'.2
        have hLlt : cL.val < r.val := lt_of_le_of_lt hcL_le a₀.isLt
        have hRlt : cR.val < r.val := lt_of_le_of_lt hcR_le b₀.isLt
        rw [uptClassBasis_mul C hr hgr hcL hcR hLlt hRlt]; dsimp only
        obtain ⟨_, TL, polyL, hTL, hdegL, hliL, hrepL⟩ := ih cL.val hLlt cL.isLt hcL_self
        obtain ⟨_, TR, polyR, hTR, hdegR, hliR, hrepR⟩ := ih cR.val hRlt cR.isLt hcR_self
        let stL := C.uptClassBasis cL; let stR := C.uptClassBasis cR
        let vecs := uptMulVecs C r stL stR; let B := ajmrBuildBasis vecs
        let eProd : Fin (stL.rk * stR.rk) → NCPoly F n := fun p =>
          polyL (finProdFinEquiv.symm p).1 * polyR (finProdFinEquiv.symm p).2
        let poly : Fin B.length → NCPoly F n := fun t => ∑ p, (B[t.val]).2 p • eProd p
        have hr_ps : C.parseSet r = {.node TL TR} := by
          rw [C.parseSet_mul r a₀ b₀ hgr, ← hcL_p, hTL, ← hcR_p, hTR]; ext T; simp
        have hvec_eval : ∀ u : Fin C.size, C.uptCls u = some r → C.evalGate u = ∑ p, vecs u p • eProd p := by
          intro u hu; induction hu' : u.val using Nat.strong_induction_on generalizing u with
          | _ m ihm =>
            subst hu'; have hune := uptCls_some_isNonEmpty hUPT hu
            have hup : C.parseSet u = {.node TL TR} := by
              rw [(uptCls_eq_iff hUPT hune hrne).mp (hu.trans hr.symm), hr_ps]
            dsimp only [vecs]; unfold uptMulVecs; simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            cases hgu : C.gate u with
            | zero => exfalso; rw [C.parseSet_zero u hgu] at hup; exact Finset.empty_ne_singleton _ hup
            | var i =>
                exfalso; rw [C.parseSet_var u i hgu] at hup
                exact ParseShape.noConfusion (Finset.singleton_injective hup)
            | smul c a =>
                have ha_ne : C.isNonEmpty ⟨a.val, lt_trans a.isLt u.isLt⟩ = true := by
                  unfold ParseNCCircuit.isNonEmpty at hune; rwa [hgu] at hune
                have hac : C.uptCls ⟨a.val, lt_trans a.isLt u.isLt⟩ = some r := by
                  rw [← hu]; exact (uptCls_eq_iff hUPT ha_ne hune).mpr (C.parseSet_smul u c a hgu).symm
                rw [C.evalGate_smul u c a hgu, ihm a.val a.isLt _ hac rfl, Finset.smul_sum]
                exact Finset.sum_congr rfl fun p _ => by rw [smul_smul]
            | add a b =>
                obtain ⟨ha_cls, hb_cls⟩ := upt_add_child_cls hUPT hu hgu
                have hside : ∀ (w : Fin C.size), w.val < u.val → (C.isNonEmpty w = true → C.uptCls w = some r) →
                    C.evalGate w = ∑ p, uptMulVecs C r stL stR w p • eProd p := fun w hlt hw => by
                  by_cases hne : C.isNonEmpty w = true
                  · exact ihm w.val hlt w (hw hne) rfl
                  · have hf := Bool.eq_false_iff.mpr hne; rw [evalGate_eq_zero_of_isNonEmpty_false C hf]; symm
                    exact Finset.sum_eq_zero fun p _ => by unfold uptMulVecs; simp [(uptCls_spec hUPT w).1 hf]
                rw [C.evalGate_add u a b hgu, hside _ a.isLt ha_cls, hside _ b.isLt hb_cls, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun p _ => by rw [← add_smul]
            | mul a b =>
                unfold ParseNCCircuit.isNonEmpty at hune; rw [hgu, Bool.and_eq_true] at hune
                obtain ⟨Ta, hTa⟩ := Finset.card_eq_one.mp (everyGateUPT_card_eq_one hUPT hune.1)
                obtain ⟨Tb, hTb⟩ := Finset.card_eq_one.mp (everyGateUPT_card_eq_one hUPT hune.2)
                have hsing : ({.node Ta Tb} : Finset ParseShape) = {.node TL TR} := by
                  rw [← hup, C.parseSet_mul u a b hgu, hTa, hTb]; ext T; simp
                have hnd := ParseShape.node.inj (Finset.singleton_injective hsing)
                have ha_cls : C.uptCls ⟨a.val, lt_trans a.isLt u.isLt⟩ = some cL := by
                  rw [← hcL_self]; exact (uptCls_eq_iff hUPT hune.1 hcL_ne).mpr (by rw [hTa, hTL, hnd.1])
                have hb_cls : C.uptCls ⟨b.val, lt_trans b.isLt u.isLt⟩ = some cR := by
                  rw [← hcR_self]; exact (uptCls_eq_iff hUPT hune.2 hcR_ne).mpr (by rw [hTb, hTR, hnd.2])
                rw [C.evalGate_mul u a b hgu, hrepL _ ha_cls, hrepR _ hb_cls, Finset.sum_mul]
                simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
                rw [← Fintype.sum_prod_type']; symm
                exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun p => by dsimp only [eProd, stL, stR]
        refine ⟨ajmrBuildBasis_length_le vecs, .node TL TR, poly, hr_ps,
          fun t => isHomogNCPoly_sum _ _ fun p _ => fun w hw => by
            rw [ncCoeff_smul] at hw; exact isHomogNCPoly_mul (hdegL _) (hdegR _) w fun h0 => hw (by rw [h0, mul_zero]),
          linearIndependent_linComb_poly (validBasis_ajmrBuildBasis vecs).linearIndependent
            ((homog_linIndep_mul_prod_het hdegL hdegR hliL hliR).comp finProdFinEquiv.symm
              finProdFinEquiv.symm.injective),
          fun u hu => ?_⟩
        rw [hvec_eval u hu]; dsimp only [poly]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_smul, ← ajmrCoords_reconstruct vecs u p]
    | _ => exfalso; unfold isGenGate at hrg; simp [hgr] at hrg
/-- **Soundness & Completeness of `uptWhiteBoxPIT` (`uptWhiteBoxPIT_iff_evalOut_eq_zero`, LLS '17/'19):**
Over **every** field `F` with decidable equality (including `ZMod 2`), for any every-gate `UPT`
circuit `C`, `uptWhiteBoxPIT C = true ↔ C.evalOut = 0`. -/
theorem uptWhiteBoxPIT_iff_evalOut_eq_zero {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT) : uptWhiteBoxPIT C = true ↔ C.evalOut = 0 := by
  unfold uptWhiteBoxPIT ParseNCCircuit.evalOut
  by_cases hne : C.isNonEmpty C.out = true
  · obtain ⟨r, hr, _, _, _, _, hr_self⟩ := (uptCls_spec hUPT C.out).2 hne
    obtain ⟨_, _, poly, _, _, hli, hrep⟩ := uptClassBasis_invariant hUPT r.val r.isLt hr_self
    rw [hr, hrep C.out hr, decide_eq_true_eq]
    rw [Fintype.linearIndependent_iff] at hli
    exact ⟨fun h => Finset.sum_eq_zero fun t _ => by rw [h t, zero_smul], fun h => hli _ h⟩
  · have hf := Bool.eq_false_iff.mpr hne
    rw [(uptCls_spec hUPT C.out).1 hf, evalGate_eq_zero_of_isNonEmpty_false C hf]; simp
/-- Explicit field-operation budget `uptWhiteBoxPITOpCount C` across all canonical shape classes
(DAG preprocessing + leaf basis compression + per-mul-class tensor basis compression). -/
def uptWhiteBoxPITOpCount {F : Type*} [Field F] [DecidableEq F] {n : Nat} (C : ParseNCCircuit F n) : Nat :=
  4 * C.size ^ 2 + ∑ r : Fin C.size,
    if C.uptCls r != some r then 0
    else match C.gate r with
      | .var _ => 6 * C.size ^ 2 * n
      | .mul a₀ b₀ =>
          match C.uptCls ⟨a₀.val, lt_trans a₀.isLt r.isLt⟩, C.uptCls ⟨b₀.val, lt_trans b₀.isLt r.isLt⟩ with
          | some cL, some cR =>
              C.size * (C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk +
                6 * C.size ^ 2 * ((C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk)
          | _, _ => 0
      | _ => 0
/-- **Polynomial Runtime Bound (`uptWhiteBoxPIT_opCount_bound`):**
For every every-gate `UPT` circuit `C : ParseNCCircuit F n`, the total field-operation count of
`uptWhiteBoxPIT` is bounded by `4 * s^2 + 6 * s^3 * n + 7 * s^5`, strictly polynomial in `(n, s)`
and independent of the polynomial degree `d` (even when `d = 2^s`). -/
theorem uptWhiteBoxPIT_opCount_bound {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    {C : ParseNCCircuit F n} (hUPT : C.IsEveryGateUPT) :
    uptWhiteBoxPITOpCount C ≤ 4 * C.size ^ 2 + 6 * C.size ^ 3 * n + 7 * C.size ^ 5 := by
  unfold uptWhiteBoxPITOpCount
  have hterm : ∀ r : Fin C.size, (if C.uptCls r != some r then 0 else match C.gate r with
      | .var _ => 6 * C.size ^ 2 * n
      | .mul a₀ b₀ => match C.uptCls ⟨a₀.val, lt_trans a₀.isLt r.isLt⟩,
          C.uptCls ⟨b₀.val, lt_trans b₀.isLt r.isLt⟩ with
          | some cL, some cR => C.size * (C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk +
              6 * C.size ^ 2 * ((C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk)
          | _, _ => 0
      | _ => 0) ≤ 6 * C.size ^ 2 * n + 7 * C.size ^ 4 := fun r => by
    by_cases hcls : C.uptCls r = some r
    · simp only [hcls, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hrne := uptCls_some_isNonEmpty hUPT hcls
      cases hg : C.gate r with
      | var _ => dsimp only; exact Nat.le_add_right _ _
      | mul a₀ b₀ =>
          dsimp only; unfold ParseNCCircuit.isNonEmpty at hrne; rw [hg, Bool.and_eq_true] at hrne
          obtain ⟨cL, hcL, _, _, _, _, hcLs⟩ := (uptCls_spec hUPT _).2 hrne.1
          obtain ⟨cR, hcR, _, _, _, _, hcRs⟩ := (uptCls_spec hUPT _).2 hrne.2
          rw [hcL, hcR]; dsimp only
          have hLR : (C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk ≤ C.size * C.size :=
            Nat.mul_le_mul (uptClassBasis_invariant hUPT cL.val cL.isLt hcLs).1
              (uptClassBasis_invariant hUPT cR.val cR.isLt hcRs).1
          have hs_pos : 0 < C.size := Nat.pos_of_ne_zero fun h0 => absurd r.isLt (by omega)
          have h1 : C.size * (C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk ≤ C.size ^ 4 := by
            calc C.size * (C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk
                = C.size * ((C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk) := by ring
              _ ≤ C.size * (C.size * C.size) := Nat.mul_le_mul_left _ hLR
              _ ≤ C.size * (C.size * C.size) * C.size := Nat.le_mul_of_pos_right _ hs_pos
              _ = C.size ^ 4 := by ring
          have h2 : 6 * C.size ^ 2 * ((C.uptClassBasis cL).rk * (C.uptClassBasis cR).rk) ≤ 6 * C.size ^ 4 :=
            le_trans (Nat.mul_le_mul_left _ hLR) (by ring_nf; exact le_refl _)
          exact le_trans (Nat.add_le_add h1 h2) (by ring_nf; exact Nat.le_add_left _ _)
      | _ => dsimp only; omega
    · simp only [bne_iff_ne, ne_eq, hcls, not_false_eq_true, ↓reduceIte]; omega
  calc 4 * C.size ^ 2 + ∑ r : Fin C.size, _
      ≤ 4 * C.size ^ 2 + ∑ _r : Fin C.size, (6 * C.size ^ 2 * n + 7 * C.size ^ 4) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun r _ => hterm r) _
    _ = 4 * C.size ^ 2 + 6 * C.size ^ 3 * n + 7 * C.size ^ 5 := by simp; ring


private def commUPTCircuit (F : Type*) [Ring F] : ParseNCCircuit F 2 where
  size := 6
  gate v := if _ : v.val = 0 then .var 0 else if _ : v.val = 1 then .var 1
    else if _ : v.val = 2 then .mul ⟨0, by omega⟩ ⟨1, by omega⟩
    else if _ : v.val = 3 then .mul ⟨1, by omega⟩ ⟨0, by omega⟩
    else if _ : v.val = 4 then .smul (-1) ⟨3, by omega⟩
    else .add ⟨2, by have := v.isLt; omega⟩ ⟨4, by have := v.isLt; omega⟩
  out := ⟨5, by omega⟩
private def zeroCancelUPTCircuit (F : Type*) [Ring F] : ParseNCCircuit F 2 where
  size := 5
  gate v := if _ : v.val = 0 then .var 0 else if _ : v.val = 1 then .var 1
    else if _ : v.val = 2 then .mul ⟨0, by omega⟩ ⟨1, by omega⟩
    else if _ : v.val = 3 then .smul (-1) ⟨2, by omega⟩
    else .add ⟨2, by have := v.isLt; omega⟩ ⟨3, by have := v.isLt; omega⟩
  out := ⟨4, by omega⟩

/-- Concrete kernel-verified witnesses for `uptWhiteBoxPIT` over `ZMod 2` and `ZMod 3` plus
`decide`-verified parse-shape hierarchy witnesses: nonzero commutator `x_0 x_1 - x_1 x_0`,
identically-zero `x_0 x_1 - x_0 x_1` cancellation, `UPT` (`card = 1`) vs `2-RPT` (`card = 2`). -/
theorem uptWhiteBoxPIT_concrete_witnesses :
    (palShape 2).deg = 4 ∧ (leftCombShape 3).deg = 4 ∧
    ((pairPalFormula (ZMod 2) (0 : Fin 2) 1 2).parseSet).card = 1 ∧
    ((twoPalSepFormula (ZMod 2) 1).parseSet).card = 2 ∧
    uptWhiteBoxPIT (commUPTCircuit (ZMod 3)) = false ∧
    uptWhiteBoxPIT (zeroCancelUPTCircuit (ZMod 2)) = true := by
  have hdec : (palShape 2).deg = 4 ∧ (leftCombShape 3).deg = 4 ∧
      ((pairPalFormula (ZMod 2) (0 : Fin 2) 1 2).parseSet).card = 1 ∧
      ((twoPalSepFormula (ZMod 2) 1).parseSet).card = 2 := by decide
  refine ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, ?_, ?_⟩
  · let C := commUPTCircuit (ZMod 3)
    have h0' : C.gate ⟨0, by decide⟩ = .var 0 := rfl
    have h1' : C.gate ⟨1, by decide⟩ = .var 1 := rfl
    have h2' : C.gate ⟨2, by decide⟩ = .mul ⟨0, by decide⟩ ⟨1, by decide⟩ := rfl
    have h3' : C.gate ⟨3, by decide⟩ = .mul ⟨1, by decide⟩ ⟨0, by decide⟩ := rfl
    have h4' : C.gate ⟨4, by decide⟩ = .smul (-1) ⟨3, by decide⟩ := rfl
    have h5' : C.gate ⟨5, by decide⟩ = .add ⟨2, by decide⟩ ⟨4, by decide⟩ := rfl
    have hp0 : C.parseSet ⟨0, by decide⟩ = {.leaf} := C.parseSet_var _ _ h0'
    have hp1 : C.parseSet ⟨1, by decide⟩ = {.leaf} := C.parseSet_var _ _ h1'
    have hp2 : C.parseSet ⟨2, by decide⟩ = {.node .leaf .leaf} := by
      rw [C.parseSet_mul _ _ _ h2', hp0, hp1]; decide
    have hp3 : C.parseSet ⟨3, by decide⟩ = {.node .leaf .leaf} := by
      rw [C.parseSet_mul _ _ _ h3', hp1, hp0]; decide
    have hp4 : C.parseSet ⟨4, by decide⟩ = {.node .leaf .leaf} := by rw [C.parseSet_smul _ _ _ h4', hp3]
    have hp5 : C.parseSet ⟨5, by decide⟩ = {.node .leaf .leaf} := by rw [C.parseSet_add _ _ _ h5', hp2, hp4]; simp
    have hUPT : C.IsEveryGateUPT := fun v => by
      fin_cases v <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
    rw [Bool.eq_false_iff]; intro ht
    have h0 := (uptWhiteBoxPIT_iff_evalOut_eq_zero hUPT).mp ht
    have hev : C.evalOut = ncVar (ZMod 3) (0 : Fin 2) * ncVar (ZMod 3) 1 +
          (-1 : ZMod 3) • (ncVar (ZMod 3) 1 * ncVar (ZMod 3) 0) := by
      change C.evalGate ⟨5, by decide⟩ = _
      rw [C.evalGate_add _ _ _ h5', C.evalGate_mul _ _ _ h2', C.evalGate_smul _ _ _ h4',
        C.evalGate_mul _ _ _ h3', C.evalGate_var _ _ h0', C.evalGate_var _ _ h1']
    have hc := congrArg (ncCoeff [(0 : Fin 2), 1]) (hev.symm.trans h0)
    simp only [ncVar, ncMonomial_mul_ncMonomial, mul_one, ncCoeff_add, ncCoeff_smul,
      ncCoeff_ncMonomial, ncCoeff_zero] at hc
    exact absurd hc (by decide)
  · let C := zeroCancelUPTCircuit (ZMod 2)
    have h0' : C.gate ⟨0, by decide⟩ = .var 0 := rfl
    have h1' : C.gate ⟨1, by decide⟩ = .var 1 := rfl
    have h2' : C.gate ⟨2, by decide⟩ = .mul ⟨0, by decide⟩ ⟨1, by decide⟩ := rfl
    have h3' : C.gate ⟨3, by decide⟩ = .smul (-1) ⟨2, by decide⟩ := rfl
    have h4' : C.gate ⟨4, by decide⟩ = .add ⟨2, by decide⟩ ⟨3, by decide⟩ := rfl
    have hp0 : C.parseSet ⟨0, by decide⟩ = {.leaf} := C.parseSet_var _ _ h0'
    have hp1 : C.parseSet ⟨1, by decide⟩ = {.leaf} := C.parseSet_var _ _ h1'
    have hp2 : C.parseSet ⟨2, by decide⟩ = {.node .leaf .leaf} := by
      rw [C.parseSet_mul _ _ _ h2', hp0, hp1]; decide
    have hp3 : C.parseSet ⟨3, by decide⟩ = {.node .leaf .leaf} := by rw [C.parseSet_smul _ _ _ h3', hp2]
    have hp4 : C.parseSet ⟨4, by decide⟩ = {.node .leaf .leaf} := by rw [C.parseSet_add _ _ _ h4', hp2, hp3]; simp
    have hUPT : C.IsEveryGateUPT := fun v => by
      fin_cases v <;> simp [hp0, hp1, hp2, hp3, hp4]
    rw [uptWhiteBoxPIT_iff_evalOut_eq_zero hUPT]
    change C.evalGate ⟨4, by decide⟩ = 0
    rw [C.evalGate_add _ _ _ h4', C.evalGate_smul _ _ _ h3', C.evalGate_mul _ _ _ h2',
      C.evalGate_var _ _ h0', C.evalGate_var _ _ h1', neg_one_smul, add_neg_cancel]

/-- **Lagarde–Limaye–Srinivasan (`MFCS '17` / `CC '19`) Restricted Parse-Tree Synthesis
(`lls19_parse_tree_nc_circuit_capstone`):**
Packages the four headline results of this module over arbitrary fields:
1. Strict exponential hierarchy `HomogNCABP ⊊ UPT ⊊ 2-RPT`.
2. Exponential `k`-RPT and `UPT` lower bounds for `ncPerm` and `ncDet`.
3. `VNP` separation `coloredPermFamily ∈ VNP` with `n^{Ω(log d)}` `k`-RPT lower bounds.
4. Deterministic polynomial-time white-box `UPT-PIT` (`uptWhiteBoxPIT`) independent of degree `d`,
   with exact soundness/completeness and `4 s^2 + 6 s^3 n + 7 s^5` field-operation bound. -/
theorem lls19_parse_tree_nc_circuit_capstone :
    (∀ (F : Type*) [Field F] {m : Nat}, 1 ≤ m →
      (twoPalSepCircuit F m).IsKRPT 2 ∧ (twoPalSepCircuit F m).size ≤ 88 * m + 7 ∧
      (twoPalSepCircuit F m).evalOut ≠ 0 ∧
      ∀ C : ParseNCCircuit F 6, C.IsUPT → C.evalOut = (twoPalSepCircuit F m).evalOut →
        2 ^ m ≤ C.size) ∧
    (∀ (F : Type*) [Field F] {n k : Nat}, 1 ≤ k → 3 ^ k ≤ n →
      ∀ C : ParseNCCircuit F (n * n), C.IsKRPT k →
        (C.evalOut = ncPerm F n → 2 ^ (n / 3 ^ k) ≤ k * C.size) ∧
        (C.evalOut = ncDet F n → 2 ^ (n / 3 ^ k) ≤ k * C.size)) ∧
    ((∀ (R : Type) [CommRing R], InVNP R (coloredPermFamily R)) ∧
      (∀ (F : Type*) [Field F] {n k : Nat}, 1 ≤ k → 3 ^ k ≤ n →
        ∀ C : ParseNCCircuit F (n * n * numColorVals n), C.IsKRPT k →
          C.evalOut = ncColoredPerm F n (numColorVals n) →
          (n + 1) ^ (n / 3 ^ k) ≤ k * C.size ∧
          (3 ^ k * (Nat.log2 n + 1) ≤ n → (n + 1) ^ (Nat.log2 n + 1) ≤ k * C.size))) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] {n : Nat} (C : ParseNCCircuit F n),
      C.IsEveryGateUPT →
      (uptWhiteBoxPIT C = true ↔ C.evalOut = 0) ∧
      uptWhiteBoxPITOpCount C ≤ 4 * C.size ^ 2 + 6 * C.size ^ 3 * n + 7 * C.size ^ 5) :=
  ⟨fun F _ _ hm => twoPalSep_in_2rpt_beats_upt F hm,
   fun _ _ _ _ hk hn C hkrpt => krpt_ncPerm_ncDet_exp_lb hk hn C hkrpt,
   krpt_vnp_n_pow_log_d_separation,
   fun _ _ _ _ _ hUPT => ⟨uptWhiteBoxPIT_iff_evalOut_eq_zero hUPT, uptWhiteBoxPIT_opCount_bound hUPT⟩⟩

end PNP.RestrictedParseTreeNCCircuitPITCore
