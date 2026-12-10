/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.NearMaxCircuitAndLinearBounds

/-!
# GKW '21 Linear Circuit Rigidity Core (`Claim 4.1`, `Theorem 1.2`, `Remark 4.3`, `Lemma 5.6`, & GV)

Formalizes the `𝔽₂` linear-circuit depth-reduction and matrix-rigidity theory of
Alexander Golovnev, Alexander S. Kulikov, and R. Ryan Williams, *Circuit Depth Reductions*,
*12th Innovations in Theoretical Computer Science Conference (ITCS 2021)*, LIPIcs Vol. 185,
Art. 24, pp. 24:1–24:20 (`https://doi.org/10.4230/LIPIcs.ITCS.2021.24`; preprint
`arXiv:1811.04828`):

1. **Section 1 — `F2LinearCircuit`, Wire Vectors, Depth-`≤ 4` Sparsity, & `B₂` Embedding:**
   - Defines multi-output `𝔽₂` linear DAG circuits (`F2LinearCircuit`) with wire `0` as constant `0`,
     wires `1 .. n` as inputs `x₀ .. x_{n-1}`, and wires `n + 1 .. n + s` as internal `⊕` gates.
   - Proves wire-vector linearity (`evalWire_eq_dot`), depth-`≤ d → 2^d`-sparsity
     (`vecWeight_wireVec_le_pow_depth`, giving `16`-sparsity at depth `≤ 4`), the DAG ancestor
     support bound (`vecWeight_wireVec_le_size_add_one`, giving `16`-sparsity for `size < 16`),
     and single-output embedding into `NearMaxCircuitAndLinearBounds.B2Circuit`.
2. **Section 2 — Gate Removal (`removeGate`), Unused-Gate Drop, & Size-Optimality:**
   - Proves `removeGate_size`, `removeGate_wellFormed`, `removeGate_eval_of_eq`,
     `dropUnusedGate_eval`, and optimality invariants (`lhs ≠ rhs`, `lhs ≠ 0`, `rhs ≠ 0`,
     `wireUses > 0`).
3. **Section 3 — Repaired `Claim 4.1`, `Theorem 1.2` (`R_M(⌊s/4⌋) ≤ 16`), & `Remark 4.3`:**
   - Fixes the `Claim 4.1` Case 1 topological-order acyclicity guard by eliminating
     `max(B, C) > min(B, C)` and applying all `4` gate removals in reverse topological index order
     (`jE > jD > jG > jHigh` in Case 1; `jE > jG > jB > jC` in Case 2).
   - Proves the `𝔽₂` rank-1 kernel-inclusion lemma (`kernel_sub_imp_outerProd`), unified
     `Theorem 1.2` + `Remark 4.3` factorization `M = A + C · D` with both `A` and `D` `16`-sparse
     and inner dimension `r ≤ ⌊s / 4⌋`, matrix rigidity `R_M(⌊s / 4⌋) ≤ 16`, and the
     `(m + ⌊s / 4⌋)` `16`-sparse outer-dimension bound.
4. **Section 4 — Parametric Exact Finite `Lemma 5.6` (`2^{rank(A ⊕ B)} ≥ C(a, ⌊k / 2⌋)`):**
   - Uses exact `16 (m - n)` total sparsity of `B ∈ 𝔽₂^{(m - n) × n}` (avoiding the loose `16 m`
     estimate) and pairwise distinctness of weight-`⌊k / 2⌋` combinations over the `a` sparsest
     columns of `B`.
5. **Section 5 — Existential Systematic Gilbert–Varshamov Codes & Infinite Rigidity Family:**
   - Proves greedy systematic Gilbert–Varshamov code existence starting from `I_{m - n}` with zero
     unformalized Justesen black-boxes, verifies the concrete `(200, 30, 16)` GV threshold
     (`∑_{i < 16} C(200, i) < 2^170`), proves the infinite `(200 t, 30 t, 16 t)` family
     (`R = 0.15, δ = 0.08`), and instantiates `Lemma 5.6` via Vandermonde supermultiplicativity to
     yield an infinite family of matrices with `R_A(57 q) > 16` at `n = 3300 q` (`r > n / 58 > n / 64`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.GKW21LinearCircuitRigidityCore

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: `F2LinearCircuit`, Wire Vectors, Depth Sparsity, & `B₂` Embedding -/

/-- Hamming weight of an `𝔽₂` vector `v : Fin n → ZMod 2`. -/
def vecWeight {n : Nat} (v : Fin n → ZMod 2) : Nat :=
  (Finset.univ.filter fun i : Fin n => v i ≠ 0).card

/-- A matrix `M : Matrix (Fin m) (Fin n) (ZMod 2)` is `s`-row-sparse if every row has Hamming
weight at most `s`. -/
def RowSparse {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Nat) : Prop :=
  ∀ i : Fin m, vecWeight (M i) ≤ s

/-- Row rigidity upper bound `R_M(r) ≤ s`: there exists an `s`-row-sparse matrix `A` such that
`Matrix.rank (M + A) ≤ r` over `𝔽₂`. -/
def RowRigidityLe {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (r s : Nat) : Prop :=
  ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), RowSparse A s ∧ Matrix.rank (M + A) ≤ r

/-- Outer product `t · gᵀ` of `t : Fin m → ZMod 2` and `g : Fin n → ZMod 2`. -/
def outerProd {m n : Nat} (t : Fin m → ZMod 2) (g : Fin n → ZMod 2) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => t i * g j

/-- Helper: every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.isLt
  have h01 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h01 with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

/-- Helper: in `ZMod 2`, `a + a = 0`. -/
@[simp] theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Helper: in `ZMod 2`, `a = b ↔ a + b = 0`. -/
theorem zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- Helper: in `ZMod 2`, `a ≠ 0 ↔ a = 1`. -/
theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Weight of the zero vector is `0`. -/
@[simp] theorem vecWeight_zero (n : Nat) : vecWeight (0 : Fin n → ZMod 2) = 0 := by
  simp [vecWeight]

/-- Subadditivity of Hamming weight on `𝔽₂^n`. -/
theorem vecWeight_add_le {n : Nat} (u v : Fin n → ZMod 2) :
    vecWeight (u + v) ≤ vecWeight u + vecWeight v := by
  dsimp only [vecWeight]
  calc
    (Finset.univ.filter fun i : Fin n => (u + v) i ≠ 0).card
        ≤ ((Finset.univ.filter fun i : Fin n => u i ≠ 0) ∪
            (Finset.univ.filter fun i : Fin n => v i ≠ 0)).card := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
            Finset.mem_union] at hi ⊢
          by_contra h
          push Not at h
          rw [h.1, h.2, add_zero] at hi
          exact hi rfl
    _ ≤ (Finset.univ.filter fun i : Fin n => u i ≠ 0).card +
        (Finset.univ.filter fun i : Fin n => v i ≠ 0).card :=
          Finset.card_union_le _ _

/-- Reverse triangle inequality for Hamming weight over `𝔽₂^n`. -/
theorem vecWeight_sub_le_add {n : Nat} (u v : Fin n → ZMod 2) :
    vecWeight u ≤ vecWeight (u + v) + vecWeight v := by
  have h := vecWeight_add_le (u + v) v
  have heq : (u + v) + v = u := by
    funext i
    simp [add_assoc]
  rwa [heq] at h

/-- A vector has weight `0` iff it is identically `0`. -/
theorem vecWeight_eq_zero_iff {n : Nat} (v : Fin n → ZMod 2) :
    vecWeight v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    by_contra hne
    have hne' : v i ≠ 0 := hne
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => v j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
    have hpos : 0 < vecWeight v := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · intro h
    subst h
    exact vecWeight_zero n

/-- Weight of a single standard basis vector is `1`. -/
theorem vecWeight_single {n : Nat} (i : Fin n) :
    vecWeight (fun j : Fin n => if j = i then (1 : ZMod 2) else 0) = 1 := by
  dsimp only [vecWeight]
  have hfilt : (Finset.univ.filter fun j : Fin n =>
      (if j = i then (1 : ZMod 2) else 0) ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfilt, Finset.card_singleton]

/-- A binary `⊕` gate in an `𝔽₂` linear circuit taking two wire indices `(lhs, rhs)`. -/
structure F2LinGate where
  -- Left input wire index.
  lhs : Nat
  -- Right input wire index.
  rhs : Nat
  deriving DecidableEq, Repr

/-- Multi-output `𝔽₂` linear DAG circuit: wire `0` is constant `0`, wires `1 .. varCount` are
input variables `x₀ .. x_{varCount - 1}`, and wires `1 + varCount + j` are internal `⊕` gates. -/
structure F2LinearCircuit where
  -- Number of input variables `n`.
  varCount : Nat
  -- Number of output coordinates `m`.
  outCount : Nat
  -- Topologically ordered internal `⊕` gates.
  gates : List F2LinGate
  -- Output wire index for each output coordinate `o : Fin outCount`.
  outputs : Fin outCount → Nat

/-- Gate count (`s(C)`) of an `F2LinearCircuit`. -/
def F2LinearCircuit.size (C : F2LinearCircuit) : Nat :=
  C.gates.length

/-- Topological well-formedness of an `F2LinearCircuit`. -/
def F2LinearCircuit.WellFormed (C : F2LinearCircuit) : Prop :=
  (∀ o : Fin C.outCount, C.outputs o < 1 + C.varCount + C.gates.length) ∧
  ∀ (j : Nat) (hj : j < C.gates.length),
    (C.gates[j]'hj).lhs < 1 + C.varCount + j ∧
    (C.gates[j]'hj).rhs < 1 + C.varCount + j

/-- Lookup wire `w` in a `List (ZMod 2)` wire table, defaulting to `0` out of bounds. -/
def lookupZ2 (vals : List (ZMod 2)) (w : Nat) : ZMod 2 :=
  (vals[w]?).getD 0

/-- Initial wire table `[0, x 0, ..., x (n - 1)]` of length `1 + n`. -/
def initLinVals {n : Nat} (x : Fin n → ZMod 2) : List (ZMod 2) :=
  0 :: (List.finRange n).map x

/-- Length of `initLinVals x` is `1 + n`. -/
@[simp] theorem initLinVals_length {n : Nat} (x : Fin n → ZMod 2) :
    (initLinVals x).length = 1 + n := by
  simp [initLinVals, Nat.add_comm]

/-- Wire `0` of `initLinVals x` evaluates to `0`. -/
@[simp] theorem lookupZ2_initLinVals_zero {n : Nat} (x : Fin n → ZMod 2) :
    lookupZ2 (initLinVals x) 0 = 0 := rfl

/-- Wire `1 + i` (`i : Fin n`) of `initLinVals x` evaluates to `x i`. -/
theorem lookupZ2_initLinVals_input {n : Nat} (x : Fin n → ZMod 2) (i : Fin n) :
    lookupZ2 (initLinVals x) (1 + i.val) = x i := by
  dsimp only [lookupZ2, initLinVals]
  rw [Nat.add_comm 1 i.val]
  simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem
    (by simp [i.isLt] : i.val < (List.finRange n).length), List.getElem_finRange,
    Option.map_some, Option.getD_some]
  rfl

/-- Sequentially evaluate a list of `F2LinGate`s onto a wire-value prefix. -/
def evalLinGates : List F2LinGate → List (ZMod 2) → List (ZMod 2)
  | [], vals => vals
  | g :: gs, vals =>
      evalLinGates gs (vals ++ [lookupZ2 vals g.lhs + lookupZ2 vals g.rhs])

/-- Length of `evalLinGates gs vals` equals `vals.length + gs.length`. -/
theorem evalLinGates_length (gs : List F2LinGate) (vals : List (ZMod 2)) :
    (evalLinGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalLinGates]
  | cons g gs ih =>
      simp only [evalLinGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalLinGates` composes across list concatenation. -/
theorem evalLinGates_append (gs₁ gs₂ : List F2LinGate) (vals : List (ZMod 2)) :
    evalLinGates (gs₁ ++ gs₂) vals = evalLinGates gs₂ (evalLinGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => simp only [List.cons_append, evalLinGates, ih]

/-- Looking up an index `k < vals.length` in `vals ++ ys` reads from `vals`. -/
theorem lookupZ2_append_left {vals ys : List (ZMod 2)} {k : Nat} (hk : k < vals.length) :
    lookupZ2 (vals ++ ys) k = lookupZ2 vals k := by
  simp only [lookupZ2, List.getElem?_append_left hk]

/-- Looking up `vals.length` in `vals ++ [v]` returns `v`. -/
theorem lookupZ2_append_singleton_eq {vals : List (ZMod 2)} {v : ZMod 2} {k : Nat}
    (hk : vals.length = k) :
    lookupZ2 (vals ++ [v]) k = v := by
  subst hk
  simp only [lookupZ2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- Appending gates never overwrites earlier wire values. -/
theorem evalLinGates_prefix (gs : List F2LinGate) (vals : List (ZMod 2)) {k : Nat}
    (hk : k < vals.length) :
    lookupZ2 (evalLinGates gs vals) k = lookupZ2 vals k := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalLinGates]
      rw [ih (vals ++ [_]) (by simp; omega)]
      exact lookupZ2_append_left hk

/-- Wire value of wire `w` in `C` on input `x : Fin C.varCount → ZMod 2`. -/
def F2LinearCircuit.evalWire (C : F2LinearCircuit) (x : Fin C.varCount → ZMod 2) (w : Nat) :
    ZMod 2 :=
  lookupZ2 (evalLinGates C.gates (initLinVals x)) w

/-- Output vector of `C` on input `x : Fin C.varCount → ZMod 2`. -/
def F2LinearCircuit.eval (C : F2LinearCircuit) (x : Fin C.varCount → ZMod 2) :
    Fin C.outCount → ZMod 2 :=
  fun o => C.evalWire x (C.outputs o)

/-- `C` computes the binary matrix `M : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
def F2LinearCircuit.ComputesMatrix {m n : Nat} (C : F2LinearCircuit)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  ∃ (hvc : C.varCount = n) (hoc : C.outCount = m),
    ∀ (x : Fin n → ZMod 2) (o : Fin m),
      C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ = M.mulVec x o

/-- Fixed-dimension specialization: `C` with `C.varCount = n` and `C.outCount = m` computes `M`. -/
def ComputesMatrixExact {m n : Nat} (C : F2LinearCircuit) (hvc : C.varCount = n)
    (hoc : C.outCount = m) (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  ∀ (x : Fin n → ZMod 2) (o : Fin m),
    C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ = M.mulVec x o

/-- Evaluation of gate `j` in `C` equals the sum of its left and right wire values. -/
theorem F2LinearCircuit.evalWire_gate {C : F2LinearCircuit} (hwf : C.WellFormed)
    (x : Fin C.varCount → ZMod 2) {j : Nat} (hj : j < C.gates.length) :
    C.evalWire x (1 + C.varCount + j) =
      C.evalWire x (C.gates[j]'hj).lhs + C.evalWire x (C.gates[j]'hj).rhs := by
  let pfx := evalLinGates (C.gates.take j) (initLinVals x)
  have hpfx_len : pfx.length = 1 + C.varCount + j := by
    dsimp only [pfx]
    rw [evalLinGates_length, initLinVals_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  have hall : evalLinGates C.gates (initLinVals x) =
      evalLinGates (C.gates.drop (j + 1))
        (pfx ++ [lookupZ2 pfx (C.gates[j]'hj).lhs + lookupZ2 pfx (C.gates[j]'hj).rhs]) := by
    conv_lhs => rw [hsp]
    rw [evalLinGates_append, evalLinGates_append]
    rfl
  have hwf_j := hwf.2 j hj
  have hpre : ∀ w < 1 + C.varCount + j, C.evalWire x w = lookupZ2 pfx w := by
    intro w hw
    dsimp only [F2LinearCircuit.evalWire]
    rw [hall, evalLinGates_prefix _ _ (by simp [hpfx_len]; omega),
      lookupZ2_append_left (hpfx_len.symm ▸ hw)]
  rw [hpre _ hwf_j.1, hpre _ hwf_j.2]
  dsimp only [F2LinearCircuit.evalWire]
  rw [hall, evalLinGates_prefix _ _ (by simp [hpfx_len]),
    lookupZ2_append_singleton_eq hpfx_len]

/-- Wire `0` always evaluates to `0`. -/
theorem F2LinearCircuit.evalWire_zero (C : F2LinearCircuit) (x : Fin C.varCount → ZMod 2) :
    C.evalWire x 0 = 0 := by
  dsimp only [F2LinearCircuit.evalWire]
  rw [evalLinGates_prefix _ _ (by simp), lookupZ2_initLinVals_zero]

/-- Wire `1 + i` (`i : Fin C.varCount`) always evaluates to `x i`. -/
theorem F2LinearCircuit.evalWire_input (C : F2LinearCircuit) (x : Fin C.varCount → ZMod 2)
    (i : Fin C.varCount) :
    C.evalWire x (1 + i.val) = x i := by
  dsimp only [F2LinearCircuit.evalWire]
  rw [evalLinGates_prefix _ _ (by rw [initLinVals_length]; omega)]
  exact lookupZ2_initLinVals_input x i

/-- Characteristic linear-form vector computed at wire `w` of `C`. -/
def F2LinearCircuit.wireVec (C : F2LinearCircuit) (w : Nat) : Fin C.varCount → ZMod 2 :=
  fun i => C.evalWire (fun j => if j = i then 1 else 0) w

/-- Every wire `w` of a well-formed `F2LinearCircuit` computes the `𝔽₂` inner product with its
characteristic vector `C.wireVec w`. -/
theorem F2LinearCircuit.evalWire_eq_dot {C : F2LinearCircuit} (hwf : C.WellFormed)
    (x : Fin C.varCount → ZMod 2) :
    ∀ w < 1 + C.varCount + C.gates.length,
      C.evalWire x w = ∑ i : Fin C.varCount, C.wireVec w i * x i := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases h0 : w = 0
      · subst h0
        simp [F2LinearCircuit.evalWire_zero, F2LinearCircuit.wireVec]
      · by_cases hin : w < 1 + C.varCount
        · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
          have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
          rw [hw_eq, F2LinearCircuit.evalWire_input]
          have hvec : ∀ i : Fin C.varCount, C.wireVec (1 + i₀.val) i = if i₀ = i then 1 else 0 := by
            intro i
            dsimp only [F2LinearCircuit.wireVec]
            rw [F2LinearCircuit.evalWire_input]
          simp [hvec]
        · let j : Nat := w - (1 + C.varCount)
          have hj : j < C.gates.length := by omega
          have hw_eq : w = 1 + C.varCount + j := by dsimp only [j]; omega
          rw [hw_eq]
          have hwf_j := hwf.2 j hj
          have hl : (C.gates[j]'hj).lhs < w := by omega
          have hr : (C.gates[j]'hj).rhs < w := by omega
          rw [F2LinearCircuit.evalWire_gate hwf x hj,
            ih _ hl (by omega), ih _ hr (by omega), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [F2LinearCircuit.wireVec]
          rw [F2LinearCircuit.evalWire_gate hwf _ hj, add_mul]

/-- The matrix computed by a well-formed `F2LinearCircuit` `C` (`C.matrix o i = C.wireVec (C.outputs o) i`). -/
def F2LinearCircuit.toMatrix (C : F2LinearCircuit) :
    Matrix (Fin C.outCount) (Fin C.varCount) (ZMod 2) :=
  Matrix.of fun o i => C.wireVec (C.outputs o) i

/-- Every well-formed `F2LinearCircuit` computes `C.toMatrix`. -/
theorem F2LinearCircuit.eval_eq_toMatrix_mulVec {C : F2LinearCircuit} (hwf : C.WellFormed)
    (x : Fin C.varCount → ZMod 2) :
    C.eval x = C.toMatrix.mulVec x := by
  funext o
  dsimp only [F2LinearCircuit.eval, F2LinearCircuit.toMatrix, Matrix.mulVec, dotProduct]
  exact C.evalWire_eq_dot hwf x (C.outputs o) (hwf.1 o)

/-- Depth table for all wires of `C`: wire `0` and inputs `1 .. n` have depth `0`, and internal
gate `j` has depth `1 + max(depth(lhs), depth(rhs))`. -/
def evalDepthTable : List F2LinGate → List Nat → List Nat
  | [], ds => ds
  | g :: gs, ds =>
      let dl := ds.getD g.lhs 0
      let dr := ds.getD g.rhs 0
      evalDepthTable gs (ds ++ [1 + max dl dr])

/-- Length of `evalDepthTable gs ds`. -/
theorem evalDepthTable_length (gs : List F2LinGate) (ds : List Nat) :
    (evalDepthTable gs ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp [evalDepthTable]
  | cons g gs ih =>
      simp only [evalDepthTable, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalDepthTable` composes across list concatenation. -/
theorem evalDepthTable_append (gs₁ gs₂ : List F2LinGate) (ds : List Nat) :
    evalDepthTable (gs₁ ++ gs₂) ds = evalDepthTable gs₂ (evalDepthTable gs₁ ds) := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => simp only [List.cons_append, evalDepthTable, ih]

private theorem list_getD_append_left {α : Type} (xs ys : List α) {k : Nat} (d : α)
    (hk : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem list_getD_append_singleton_eq {α : Type} (xs : List α) (v d : α) {k : Nat}
    (hk : xs.length = k) :
    (xs ++ [v]).getD k d = v := by
  subst hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Earlier entries of `evalDepthTable` are preserved as later gates are appended. -/
theorem evalDepthTable_prefix (gs : List F2LinGate) (ds : List Nat) {k : Nat}
    (hk : k < ds.length) :
    (evalDepthTable gs ds).getD k 0 = ds.getD k 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalDepthTable]
      rw [ih (ds ++ [_]) (by simp; omega), list_getD_append_left _ _ _ hk]

/-- Depth of wire `w` in `C` (`0` for constant `0` and input variables, `1 + max(dl, dr)` for gates). -/
def F2LinearCircuit.wireDepth (C : F2LinearCircuit) (w : Nat) : Nat :=
  (evalDepthTable C.gates (List.replicate (1 + C.varCount) 0)).getD w 0

/-- Constant `0` and all input wires `< 1 + C.varCount` have depth `0`. -/
theorem F2LinearCircuit.wireDepth_base (C : F2LinearCircuit) {w : Nat}
    (hw : w < 1 + C.varCount) :
    C.wireDepth w = 0 := by
  dsimp only [F2LinearCircuit.wireDepth]
  rw [evalDepthTable_prefix _ _ (by simp [hw])]
  simp [hw]

/-- Depth recurrence for internal gate `j` of a well-formed `F2LinearCircuit`. -/
theorem F2LinearCircuit.wireDepth_gate {C : F2LinearCircuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) :
    C.wireDepth (1 + C.varCount + j) =
      1 + max (C.wireDepth (C.gates[j]'hj).lhs) (C.wireDepth (C.gates[j]'hj).rhs) := by
  let pfx := evalDepthTable (C.gates.take j) (List.replicate (1 + C.varCount) 0)
  have hpfx_len : pfx.length = 1 + C.varCount + j := by
    dsimp only [pfx]
    rw [evalDepthTable_length, List.length_replicate, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  have hall : evalDepthTable C.gates (List.replicate (1 + C.varCount) 0) =
      evalDepthTable (C.gates.drop (j + 1))
        (pfx ++ [1 + max (pfx.getD (C.gates[j]'hj).lhs 0)
          (pfx.getD (C.gates[j]'hj).rhs 0)]) := by
    conv_lhs => rw [hsp]
    rw [evalDepthTable_append, evalDepthTable_append]
    rfl
  have hwf_j := hwf.2 j hj
  have hpre : ∀ w < 1 + C.varCount + j, C.wireDepth w = pfx.getD w 0 := by
    intro w hw
    dsimp only [F2LinearCircuit.wireDepth]
    rw [hall, evalDepthTable_prefix _ _ (by simp [hpfx_len]; omega),
      list_getD_append_left _ _ _ (hpfx_len.symm ▸ hw)]
  rw [hpre _ hwf_j.1, hpre _ hwf_j.2]
  dsimp only [F2LinearCircuit.wireDepth]
  rw [hall, evalDepthTable_prefix _ _ (by simp [hpfx_len]),
    list_getD_append_singleton_eq _ _ _ hpfx_len]

/-- Every internal gate of a well-formed `F2LinearCircuit` has depth at least `1`. -/
theorem F2LinearCircuit.wireDepth_gate_pos {C : F2LinearCircuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) :
    1 ≤ C.wireDepth (1 + C.varCount + j) := by
  rw [C.wireDepth_gate hwf hj]; omega

/-- **Depth-`d` Sparsity Lemma:** Every wire `w` of a well-formed `F2LinearCircuit` has
characteristic vector weight `≤ 2 ^ (C.wireDepth w)`. In particular, depth `≤ 4` implies
`16`-sparsity. -/
theorem F2LinearCircuit.vecWeight_wireVec_le_pow_depth {C : F2LinearCircuit} (hwf : C.WellFormed) :
    ∀ w < 1 + C.varCount + C.gates.length,
      vecWeight (C.wireVec w) ≤ 2 ^ C.wireDepth w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases h0 : w = 0
      · subst h0
        have hz : C.wireVec 0 = 0 := by
          funext i; exact C.evalWire_zero _
        rw [hz, vecWeight_zero]; exact Nat.zero_le _
      · by_cases hin : w < 1 + C.varCount
        · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
          have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
          have hvec : C.wireVec w = fun i => if i = i₀ then 1 else 0 := by
            funext i
            dsimp only [F2LinearCircuit.wireVec]
            rw [hw_eq, F2LinearCircuit.evalWire_input]
            by_cases h : i = i₀
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [hvec, vecWeight_single, C.wireDepth_base hin]
          norm_num
        · let j : Nat := w - (1 + C.varCount)
          have hj : j < C.gates.length := by omega
          have hw_eq : w = 1 + C.varCount + j := by dsimp only [j]; omega
          have hwf_j := hwf.2 j hj
          have hadd : C.wireVec w =
              C.wireVec (C.gates[j]'hj).lhs + C.wireVec (C.gates[j]'hj).rhs := by
            funext i
            dsimp only [F2LinearCircuit.wireVec, Pi.add_apply]
            rw [hw_eq, C.evalWire_gate hwf _ hj]
          have h1 := ih (C.gates[j]'hj).lhs (by omega) (by omega)
          have h2 := ih (C.gates[j]'hj).rhs (by omega) (by omega)
          have hd : C.wireDepth w =
              1 + max (C.wireDepth (C.gates[j]'hj).lhs) (C.wireDepth (C.gates[j]'hj).rhs) := by
            rw [hw_eq]; exact C.wireDepth_gate hwf hj
          rw [hadd, hd]
          have hm1 : 2 ^ C.wireDepth (C.gates[j]'hj).lhs ≤
              2 ^ max (C.wireDepth (C.gates[j]'hj).lhs) (C.wireDepth (C.gates[j]'hj).rhs) :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have hm2 : 2 ^ C.wireDepth (C.gates[j]'hj).rhs ≤
              2 ^ max (C.wireDepth (C.gates[j]'hj).lhs) (C.wireDepth (C.gates[j]'hj).rhs) :=
            Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          have htri := vecWeight_add_le (C.wireVec (C.gates[j]'hj).lhs) (C.wireVec (C.gates[j]'hj).rhs)
          have hpow : 2 ^ (1 + max (C.wireDepth (C.gates[j]'hj).lhs)
              (C.wireDepth (C.gates[j]'hj).rhs)) =
              2 ^ max (C.wireDepth (C.gates[j]'hj).lhs) (C.wireDepth (C.gates[j]'hj).rhs) +
              2 ^ max (C.wireDepth (C.gates[j]'hj).lhs) (C.wireDepth (C.gates[j]'hj).rhs) := by
            rw [Nat.add_comm 1, Nat.pow_succ]; omega
          omega

/-- Corollary: any wire of depth `≤ 4` in a well-formed `F2LinearCircuit` has Hamming weight `≤ 16`. -/
theorem F2LinearCircuit.vecWeight_wireVec_le_16_of_depth_le_4 {C : F2LinearCircuit}
    (hwf : C.WellFormed) {w : Nat} (hw : w < 1 + C.varCount + C.gates.length)
    (hd : C.wireDepth w ≤ 4) :
    vecWeight (C.wireVec w) ≤ 16 := by
  calc
    vecWeight (C.wireVec w) ≤ 2 ^ C.wireDepth w := C.vecWeight_wireVec_le_pow_depth hwf w hw
    _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hd
    _ = 16 := by norm_num

private def linReachStep (C : F2LinearCircuit) (S : Finset Nat) : Finset Nat :=
  S ∪ (Finset.univ.filter fun j : Fin C.gates.length => 1 + C.varCount + j.val ∈ S).biUnion
    (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs})

private def linReachIter (C : F2LinearCircuit) : Nat → Finset Nat → Finset Nat
  | 0, S => S
  | k + 1, S => linReachIter C k (linReachStep C S)

private theorem linReachIter_succ (C : F2LinearCircuit) (k : Nat) (S : Finset Nat) :
    linReachIter C (k + 1) S = linReachStep C (linReachIter C k S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => exact ih (linReachStep C S)

/-- **DAG Ancestor Support Bound (`size + 1` Sparsity):** In any well-formed `F2LinearCircuit` of
size `s`, every wire `w` has characteristic vector weight at most `s + 1`. In particular, `s < 16`
implies `16`-sparsity of every wire. -/
theorem F2LinearCircuit.vecWeight_wireVec_le_size_add_one {C : F2LinearCircuit}
    (hwf : C.WellFormed) {w : Nat} (hw : w < 1 + C.varCount + C.gates.length) :
    vecWeight (C.wireVec w) ≤ C.size + 1 := by
  by_cases hsmall : w < 1 + C.varCount
  · by_cases h0 : w = 0
    · subst h0
      have hz : C.wireVec 0 = 0 := funext fun _ => C.evalWire_zero _
      rw [hz, vecWeight_zero]; omega
    · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
      have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
      have hvec : C.wireVec w = fun i => if i = i₀ then 1 else 0 := by
        funext i; dsimp only [F2LinearCircuit.wireVec]
        rw [hw_eq, F2LinearCircuit.evalWire_input]
        by_cases h : i = i₀
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hvec, vecWeight_single]; omega
  · have hstep_sub : ∀ S, S ⊆ linReachStep C S := fun _ => Finset.subset_union_left
    have hiter_sub : ∀ k S, S ⊆ linReachIter C k S := by
      intro k
      induction k with
      | zero => intro S; exact Finset.Subset.rfl
      | succ k ih => intro S; exact (hstep_sub S).trans (ih _)
    have hstep_bound : ∀ S, (∀ u ∈ S, u < 1 + C.varCount + C.gates.length) →
        ∀ u ∈ linReachStep C S, u < 1 + C.varCount + C.gates.length := by
      intro S hS u hu
      rcases Finset.mem_union.mp hu with huS | huB
      · exact hS u huS
      · rcases Finset.mem_biUnion.mp huB with ⟨j, _, hj⟩
        rcases Finset.mem_insert.mp hj with rfl | h2
        · exact Nat.lt_trans (hwf.2 j.val j.isLt).1 (by omega)
        · rw [Finset.mem_singleton.mp h2]
          exact Nat.lt_trans (hwf.2 j.val j.isLt).2 (by omega)
    let N := 1 + C.varCount + C.gates.length
    have hiter_bound : ∀ k, ∀ u ∈ linReachIter C k {w}, u < N := by
      intro k
      induction k with
      | zero => intro u hu; rw [Finset.mem_singleton.mp hu]; exact hw
      | succ k ih =>
          intro u hu
          rw [linReachIter_succ] at hu
          exact hstep_bound _ ih u hu
    have hex_fp : ∃ k ≤ N, linReachStep C (linReachIter C k {w}) = linReachIter C k {w} := by
      by_contra hno
      push Not at hno
      have hcard_ge : ∀ k ≤ N + 1, k + 1 ≤ (linReachIter C k {w}).card := by
        intro k
        induction k with
        | zero => intro _; simp [linReachIter]
        | succ k ih =>
            intro hk
            have hne : linReachStep C (linReachIter C k {w}) ≠ linReachIter C k {w} := hno k (by omega)
            have hss : linReachIter C k {w} ⊂ linReachStep C (linReachIter C k {w}) :=
              lt_of_le_of_ne (hstep_sub _) hne.symm
            have hlt := Finset.card_lt_card hss
            have ih' := ih (by omega)
            rw [linReachIter_succ]
            omega
      have hle : (linReachIter C (N + 1) {w}).card ≤ N := by
        calc
          (linReachIter C (N + 1) {w}).card ≤ (Finset.range N).card :=
            Finset.card_le_card fun u hu => Finset.mem_range.mpr (hiter_bound (N + 1) u hu)
          _ = N := Finset.card_range N
      have hge := hcard_ge (N + 1) (Nat.le_refl _)
      omega
    obtain ⟨k0, _, hfp⟩ := hex_fp
    let R := linReachIter C k0 {w}
    have hwR : w ∈ R := hiter_sub k0 {w} (Finset.mem_singleton_self w)
    have hR_closed : ∀ j : Fin C.gates.length, 1 + C.varCount + j.val ∈ R →
        (C.gates[j.val]'j.isLt).lhs ∈ R ∧ (C.gates[j.val]'j.isLt).rhs ∈ R := by
      intro j hj
      have hsub : {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs} ⊆ linReachStep C R := by
        refine (Finset.subset_biUnion_of_mem
          (fun t : Fin C.gates.length =>
            {(C.gates[t.val]'t.isLt).lhs, (C.gates[t.val]'t.isLt).rhs}) ?_).trans
          Finset.subset_union_right
        simp [hj]
      rw [hfp] at hsub
      exact ⟨hsub (by simp), hsub (by simp)⟩
    let A : Finset (Fin C.gates.length) :=
      Finset.univ.filter fun j : Fin C.gates.length => 1 + C.varCount + j.val ∈ R
    let I : Finset (Fin C.varCount) :=
      Finset.univ.filter fun i : Fin C.varCount => 1 + i.val ∈ R
    have hsupp_sub : (Finset.univ.filter fun i : Fin C.varCount => C.wireVec w i ≠ 0) ⊆ I := by
      have hind : ∀ u < N, u ∈ R → ∀ i : Fin C.varCount, C.wireVec u i ≠ 0 → i ∈ I := by
        intro u
        induction u using Nat.strongRecOn with
        | ind u ih =>
            intro huN huR i hi
            by_cases hu0 : u = 0
            · subst hu0
              exact absurd (C.evalWire_zero _) hi
            · by_cases huin : u < 1 + C.varCount
              · let i₀ : Fin C.varCount := ⟨u - 1, by omega⟩
                have hu_eq : u = 1 + i₀.val := by dsimp only [i₀]; omega
                dsimp only [F2LinearCircuit.wireVec] at hi
                rw [hu_eq, C.evalWire_input] at hi
                have hieq : i₀ = i := by
                  by_contra hne; simp [hne] at hi
                subst hieq
                simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
                rwa [← hu_eq]
              · let j : Nat := u - (1 + C.varCount)
                have hj : j < C.gates.length := by dsimp only [N] at huN; omega
                have hu_eq : u = 1 + C.varCount + j := by dsimp only [j]; omega
                dsimp only [F2LinearCircuit.wireVec] at hi
                rw [hu_eq, C.evalWire_gate hwf _ hj] at hi
                have hcl := hR_closed ⟨j, hj⟩ (hu_eq ▸ huR)
                have hwf_j := hwf.2 j hj
                have hl_lt_u : (C.gates[j]'hj).lhs < u := by omega
                have hr_lt_u : (C.gates[j]'hj).rhs < u := by omega
                by_cases hl : C.wireVec (C.gates[j]'hj).lhs i ≠ 0
                · exact ih _ hl_lt_u (Nat.lt_trans hl_lt_u huN) hcl.1 i hl
                · push Not at hl
                  have hr : C.wireVec (C.gates[j]'hj).rhs i ≠ 0 := by
                    intro hrz
                    dsimp only [F2LinearCircuit.wireVec] at hl hrz
                    rw [hl, hrz, add_zero] at hi
                    exact hi rfl
                  exact ih _ hr_lt_u (Nat.lt_trans hr_lt_u huN) hcl.2 i hr
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hind w hw hwR i hi
    have hpin : ∀ u ∈ R, u ≠ w →
        u ∈ A.biUnion (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs}) := by
      have haux : ∀ k, ∀ u ∈ linReachIter C k {w}, u ≠ w →
          ∃ j : Fin C.gates.length, 1 + C.varCount + j.val ∈ linReachIter C k {w} ∧
            (u = (C.gates[j.val]'j.isLt).lhs ∨ u = (C.gates[j.val]'j.isLt).rhs) := by
        intro k
        induction k with
        | zero =>
            intro u hu hne
            exact absurd (Finset.mem_singleton.mp hu) hne
        | succ k ih =>
            intro u hu hne
            rw [linReachIter_succ] at hu
            rcases Finset.mem_union.mp hu with hu' | huB
            · obtain ⟨j, hj, hpin'⟩ := ih u hu' hne
              exact ⟨j, by rw [linReachIter_succ]; exact hstep_sub _ hj, hpin'⟩
            · rcases Finset.mem_biUnion.mp huB with ⟨j, hj, hmem⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨j, by rw [linReachIter_succ]; exact hstep_sub _ hj, ?_⟩
              rcases Finset.mem_insert.mp hmem with rfl | h2
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_singleton.mp h2)
      intro u hu hne
      obtain ⟨j, hj, hlr⟩ := haux k0 u hu hne
      refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
      · simp [A, R, hj]
      · rcases hlr with rfl | rfl <;> simp
    let Iw : Finset Nat := I.image (fun i : Fin C.varCount => 1 + i.val)
    let Aw : Finset Nat := (A.image (fun j : Fin C.gates.length => 1 + C.varCount + j.val)).erase w
    have hdisj : Disjoint Iw Aw := by
      rw [Finset.disjoint_left]
      intro u huI huA
      rcases Finset.mem_image.mp huI with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase huA) with ⟨j, _, heq⟩
      omega
    have hsub_pins : Iw ∪ Aw ⊆
        A.biUnion (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs}) := by
      intro u hu
      rcases Finset.mem_union.mp hu with huI | huA
      · rcases Finset.mem_image.mp huI with ⟨i, hi, rfl⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hpin _ hi (by omega)
      · have hne : u ≠ w := Finset.ne_of_mem_erase huA
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase huA) with ⟨j, hj, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hpin _ hj hne
    have hcard_Iw : Iw.card = I.card := Finset.card_image_of_injective I (fun a b h => Fin.ext (by omega))
    have hcard_Aimg : (A.image (fun j : Fin C.gates.length => 1 + C.varCount + j.val)).card = A.card :=
      Finset.card_image_of_injective A (fun a b h => Fin.ext (by omega))
    have hw_in_Aimg : w ∈ A.image (fun j : Fin C.gates.length => 1 + C.varCount + j.val) := by
      have hw_sub : w - (1 + C.varCount) < C.gates.length := by omega
      refine Finset.mem_image.mpr ⟨⟨w - (1 + C.varCount), hw_sub⟩, ?_, by dsimp; omega⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have : 1 + C.varCount + (w - (1 + C.varCount)) = w := by omega
      rwa [this]
    have hcard_Aw : Aw.card = A.card - 1 := by
      dsimp only [Aw]
      rw [Finset.card_erase_of_mem hw_in_Aimg, hcard_Aimg]
    have hA_pos : 1 ≤ A.card := by
      rw [← hcard_Aimg]; exact Finset.card_pos.mpr ⟨w, hw_in_Aimg⟩
    have hA_le_s : A.card ≤ C.size := by
      calc
        A.card ≤ (Finset.univ : Finset (Fin C.gates.length)).card := Finset.card_le_univ _
        _ = C.size := by simp [F2LinearCircuit.size]
    have hpins_card :
        (A.biUnion (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs})).card ≤
          2 * A.card := by
      calc
        (A.biUnion (fun j => {(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs})).card
            ≤ ∑ j ∈ A, ({(C.gates[j.val]'j.isLt).lhs, (C.gates[j.val]'j.isLt).rhs} : Finset Nat).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ A, 2 := Finset.sum_le_sum fun j _ => Finset.card_le_two
        _ = 2 * A.card := by simp [Nat.mul_comm]
    have hI_le : I.card ≤ A.card + 1 := by
      have h1 : I.card + (A.card - 1) = (Iw ∪ Aw).card := by
        rw [Finset.card_union_of_disjoint hdisj, hcard_Iw, hcard_Aw]
      have h2 : (Iw ∪ Aw).card ≤ 2 * A.card :=
        (Finset.card_le_card hsub_pins).trans hpins_card
      omega
    have hwt_le_I : vecWeight (C.wireVec w) ≤ I.card := Finset.card_le_card hsupp_sub
    omega

/-- Convert a single output coordinate `o` of an `F2LinearCircuit` (with `1 ≤ C.varCount`) into a
full-basis `B2Circuit` using only `B2Op.xorOp` gates (plus one constant-`0` dummy wire shift) of
size at most `C.size + 1` (and exact size `C.size` whenever wire `0` is unused in `C.gates`). -/
def F2LinearCircuit.toB2Circuit (C : F2LinearCircuit) (o : Fin C.outCount) : B2Circuit :=
  -- Wire `0` of `C` is constant `0` -> materialize it as gate `0` (`x_0 ⊕ x_0` or `constOp false`)
  -- placed at index `0` (wire `C.varCount`), shifting gate `j` to wire `C.varCount + 1 + j`.
  let mapW : Nat → Nat := fun w =>
    if w = 0 then C.varCount
    else if w ≤ C.varCount then w - 1
    else w
  { varCount := C.varCount
    gates := ⟨B2Op.constOp false, 0, 0⟩ :: C.gates.map fun g => ⟨B2Op.xorOp, mapW g.lhs, mapW g.rhs⟩
    out := .wire (mapW (C.outputs o)) false }

/-- Evaluating `C.toB2Circuit o` on a `Word` of length `C.varCount` matches `C.eval` on the
corresponding `ZMod 2` input vector. -/
theorem F2LinearCircuit.toB2Circuit_spec {C : F2LinearCircuit} (hwf : C.WellFormed)
    (hvc : 1 ≤ C.varCount) (o : Fin C.outCount) :
    (C.toB2Circuit o).WellFormed ∧
    (C.toB2Circuit o).size = C.size + 1 ∧
    ∀ (z : Word), z.length = C.varCount →
      ((C.toB2Circuit o).eval z) =
        decide (C.eval (fun i => if OracleCircuit.lookup z i.val then 1 else 0) o = 1) := by
  let mapW : Nat → Nat := fun w =>
    if w = 0 then C.varCount
    else if w ≤ C.varCount then w - 1
    else w
  have hmapW_lt : ∀ w k, w < 1 + C.varCount + k → mapW w < C.varCount + (k + 1) := by
    intro w k hw
    dsimp only [mapW]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · apply B2Circuit.wellFormed_of_forall
    · dsimp only [F2LinearCircuit.toB2Circuit, B2Out.valid]
      rw [List.length_cons, List.length_map, decide_eq_true_eq]
      exact hmapW_lt _ _ (hwf.1 o)
    · intro i hi
      dsimp only [F2LinearCircuit.toB2Circuit] at hi ⊢
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero]
          exact ⟨by omega, by omega⟩
      | succ j =>
          simp only [List.length_cons, List.length_map] at hi
          simp only [List.getElem_cons_succ, List.getElem_map]
          have hwf_j := hwf.2 j (by omega)
          exact ⟨hmapW_lt _ _ hwf_j.1, hmapW_lt _ _ hwf_j.2⟩
  · simp [F2LinearCircuit.toB2Circuit, B2Circuit.size, F2LinearCircuit.size]
  · intro z hz
    let x : Fin C.varCount → ZMod 2 := fun i => if OracleCircuit.lookup z i.val then 1 else 0
    have hmap_eval : ∀ (m : Nat) (hm : m ≤ C.gates.length),
        let b2v := evalB2Gates
          (⟨B2Op.constOp false, 0, 0⟩ ::
            (C.gates.take m).map fun g => ⟨B2Op.xorOp, mapW g.lhs, mapW g.rhs⟩)
          (padInput C.varCount z)
        let zv := evalLinGates (C.gates.take m) (initLinVals x)
        b2v.length = C.varCount + 1 + m ∧
        zv.length = 1 + C.varCount + m ∧
        ∀ w < 1 + C.varCount + m,
          OracleCircuit.lookup b2v (mapW w) = decide (lookupZ2 zv w = 1) := by
      intro m
      induction m with
      | zero =>
          intro _
          simp only [List.take_zero, List.map_nil, evalLinGates]
          have hb2 : evalB2Gates [⟨B2Op.constOp false, 0, 0⟩] (padInput C.varCount z) =
              padInput C.varCount z ++ [false] := by simp [evalB2Gates, B2Op.eval_constOp]
          rw [hb2]
          refine ⟨by simp [padInput_length], by simp [initLinVals_length], fun w hw => ?_⟩
          by_cases h0 : w = 0
          · subst h0
            simp only [mapW, ↓reduceIte, lookupZ2_initLinVals_zero]
            rw [lookup_append_singleton_eq (padInput_length C.varCount z)]
            change false = decide ((0 : ZMod 2) = 1)
            decide
          · have hle : w ≤ C.varCount := by omega
            have hlt : w - 1 < C.varCount := by omega
            have hmw : mapW w = w - 1 := by simp [mapW, h0, hle]
            rw [hmw, lookup_append_left_lt (by rw [padInput_length]; exact hlt),
              lookup_padInput z hlt]
            let i₀ : Fin C.varCount := ⟨w - 1, hlt⟩
            have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
            rw [hw_eq, lookupZ2_initLinVals_input]
            have hsub : 1 + i₀.val - 1 = w - 1 := by dsimp only [i₀]; omega
            rw [hsub]
            dsimp only [x, i₀]
            by_cases hb : OracleCircuit.lookup z (w - 1) = true
            · simp only [hb, ↓reduceIte]; change true = decide ((1 : ZMod 2) = 1); decide
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              change false = decide ((0 : ZMod 2) = 1); decide
      | succ m ih =>
          intro hm
          have hm0 : m < C.gates.length := by omega
          rcases ih (by omega) with ⟨hlb, hlz, hagree⟩
          have htk : C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]'hm0] :=
            List.take_succ_eq_append_getElem hm0
          dsimp only
          rw [htk, List.map_append, List.map_singleton, ← List.cons_append,
            evalB2Gates_append, evalLinGates_append]
          set b2p := evalB2Gates
            (⟨B2Op.constOp false, 0, 0⟩ ::
              (C.gates.take m).map fun g => ⟨B2Op.xorOp, mapW g.lhs, mapW g.rhs⟩)
            (padInput C.varCount z)
          set zp := evalLinGates (C.gates.take m) (initLinVals x)
          have hwf_m := hwf.2 m hm0
          have hstep :
              B2Op.xorOp.eval (OracleCircuit.lookup b2p (mapW (C.gates[m]'hm0).lhs))
                (OracleCircuit.lookup b2p (mapW (C.gates[m]'hm0).rhs)) =
              decide (lookupZ2 zp (C.gates[m]'hm0).lhs + lookupZ2 zp (C.gates[m]'hm0).rhs = 1) := by
            rw [hagree _ hwf_m.1, hagree _ hwf_m.2]
            generalize lookupZ2 zp (C.gates[m]'hm0).lhs = a
            generalize lookupZ2 zp (C.gates[m]'hm0).rhs = b
            rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
          dsimp only [evalB2Gates, evalLinGates]
          refine ⟨by rw [List.length_append, List.length_singleton, hlb]; omega,
            by rw [List.length_append, List.length_singleton, hlz]; omega, fun w hw => ?_⟩
          by_cases hlast : w = 1 + C.varCount + m
          · subst hlast
            have hmw : mapW (1 + C.varCount + m) = C.varCount + 1 + m := by
              dsimp only [mapW]
              split_ifs <;> omega
            rw [hmw, lookup_append_singleton_eq hlb]
            simp only [lookupZ2_append_singleton_eq hlz]
            exact hstep
          · have hw_lt : w < 1 + C.varCount + m := by omega
            have hmw_lt : mapW w < C.varCount + 1 + m := by have := hmapW_lt w m hw_lt; omega
            rw [lookup_append_left_lt (hlb.symm ▸ hmw_lt)]
            simp only [lookupZ2_append_left (hlz.symm ▸ hw_lt)]
            exact hagree w hw_lt
    have hall := hmap_eval C.gates.length (Nat.le_refl _)
    rw [List.take_length] at hall
    rcases hall with ⟨_, _, hagree⟩
    dsimp only [F2LinearCircuit.toB2Circuit, B2Circuit.eval, B2Out.eval, F2LinearCircuit.eval,
      F2LinearCircuit.evalWire]
    rw [Bool.xor_false]
    exact hagree (C.outputs o) (hwf.1 o)

/-! ## Section 2: `removeGate`, Unused-Gate Drop, & Size-Optimality Invariants -/

/-- Substitute wire `k` with `rep` in a wire index, shifting wires `> k` down by `1`. -/
def substLinWire (k rep w : Nat) : Nat :=
  if w = k then rep else if w < k then w else w - 1

/-- Substitute wire `k` with `rep` inside an `F2LinGate`, shifting wires `> k` down by `1`. -/
def substLinGate (k rep : Nat) (g : F2LinGate) : F2LinGate :=
  ⟨substLinWire k rep g.lhs, substLinWire k rep g.rhs⟩

/-- Remove gate `j` (`j < C.gates.length`) replacing wire `1 + C.varCount + j` by earlier wire
`rep < 1 + C.varCount + j`. -/
def F2LinearCircuit.removeGate (C : F2LinearCircuit) (j rep : Nat) : F2LinearCircuit :=
  let k := 1 + C.varCount + j
  { varCount := C.varCount
    outCount := C.outCount
    gates := C.gates.take j ++ (C.gates.drop (j + 1)).map (substLinGate k rep)
    outputs := fun o => substLinWire k rep (C.outputs o) }

/-- Removing an in-bounds gate `j` decreases `size` by exactly `1`. -/
theorem F2LinearCircuit.removeGate_size {C : F2LinearCircuit} {j : Nat} (hj : j < C.gates.length)
    (rep : Nat) :
    (C.removeGate j rep).size + 1 = C.size := by
  simp only [F2LinearCircuit.removeGate, F2LinearCircuit.size, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

/-- Helper: `substLinWire k rep w < b` when `rep < k ≤ b` and `w < b + 1`. -/
private theorem substLinWire_lt {k rep b w : Nat} (hrep : rep < k) (hkb : k ≤ b)
    (hw : w < b + 1) :
    substLinWire k rep w < b := by
  dsimp only [substLinWire]
  split_ifs <;> omega

/-- Removing gate `j` with `rep < 1 + C.varCount + j` preserves `WellFormed`. -/
theorem F2LinearCircuit.removeGate_wellFormed {C : F2LinearCircuit} (hwf : C.WellFormed)
    {j rep : Nat} (hj : j < C.gates.length) (hrep : rep < 1 + C.varCount + j) :
    (C.removeGate j rep).WellFormed := by
  have hlen : (C.removeGate j rep).gates.length = C.gates.length - 1 := by
    have := C.removeGate_size hj rep; dsimp only [F2LinearCircuit.size] at this; omega
  constructor
  · intro o
    dsimp only [F2LinearCircuit.removeGate]
    rw [show (C.gates.take j ++ (C.gates.drop (j + 1)).map (substLinGate (1 + C.varCount + j) rep)).length =
        C.gates.length - 1 from hlen]
    exact substLinWire_lt hrep (by omega) (by have := hwf.1 o; omega)
  · intro i hi
    dsimp only [F2LinearCircuit.removeGate] at hi ⊢
    have htk : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
    by_cases hij : i < j
    · rw [List.getElem_append_left (htk.symm ▸ hij), List.getElem_take]
      exact hwf.2 i (Nat.lt_trans hij hj)
    · have hi_ge : j ≤ i := Nat.le_of_not_lt hij
      rw [List.getElem_append_right (htk.symm ▸ hi_ge), List.getElem_map, List.getElem_drop]
      have hi1 : i + 1 < C.gates.length := by
        simp only [List.length_append, htk, List.length_map, List.length_drop] at hi; omega
      have hidx : j + 1 + (i - (C.gates.take j).length) = i + 1 := by rw [htk]; omega
      have hg : C.gates[j + 1 + (i - (C.gates.take j).length)]'(hidx.symm ▸ hi1) = C.gates[i + 1]'hi1 := by
        congr 1
      rw [hg]
      have hwf_i1 := hwf.2 (i + 1) hi1
      exact ⟨substLinWire_lt hrep (by omega) (by omega),
        substLinWire_lt hrep (by omega) (by omega)⟩

/-- Helper: shifted lookup lemma matching `evalLinGates` before and after `removeGate`. -/
private theorem lookupZ2_shift_eq {k : Nat} {v₁ v₂ : List (ZMod 2)}
    (hl1 : k ≤ v₁.length) (hl2 : v₂.length = v₁.length + 1)
    (hagree : ∀ w < v₁.length, lookupZ2 v₁ w = lookupZ2 v₂ (if w < k then w else w + 1))
    {w : Nat} (hne : w ≠ k) :
    lookupZ2 v₁ (if w < k then w else w - 1) = lookupZ2 v₂ w := by
  by_cases hlt : w < k
  · simp only [hlt, ↓reduceIte]
    simpa only [hlt, ↓reduceIte] using hagree w (Nat.lt_of_lt_of_le hlt hl1)
  · simp only [hlt, ↓reduceIte]
    have hgt : k < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    by_cases hwb : w < v₂.length
    · have ha := hagree (w - 1) (by omega)
      have hnot : ¬ (w - 1 < k) := by omega
      simp only [hnot, ↓reduceIte] at ha
      rwa [Nat.sub_add_cancel (by omega)] at ha
    · have hge1 : v₁.length ≤ w - 1 := by omega
      simp only [lookupZ2, List.getElem?_eq_none hge1, List.getElem?_eq_none (Nat.le_of_not_lt hwb)]

/-- **Pointwise Wire-Value & Evaluation Preservation for `removeGate`:**
For any fixed input `x`, if wire `1 + C.varCount + j` equals wire `rep` on `x`, then
`(C.removeGate j rep)` agrees with `C` on every wire `< 1 + C.varCount + j` (unchanged index),
on every wire `> 1 + C.varCount + j` (shifted down by `1`), and on all outputs `C.eval x`. -/
theorem F2LinearCircuit.removeGate_evalWire_of_eq {C : F2LinearCircuit}
    {j rep : Nat} (hj : j < C.gates.length) (hrep : rep < 1 + C.varCount + j)
    (x : Fin C.varCount → ZMod 2)
    (heq : C.evalWire x (1 + C.varCount + j) = C.evalWire x rep) :
    (∀ w < 1 + C.varCount + j, (C.removeGate j rep).evalWire x w = C.evalWire x w) ∧
    (∀ w, 1 + C.varCount + j < w →
      (C.removeGate j rep).evalWire x (w - 1) = C.evalWire x w) ∧
    (C.removeGate j rep).eval x = C.eval x := by
  let k := 1 + C.varCount + j
  let pfx := evalLinGates (C.gates.take j) (initLinVals x)
  have hpfx_len : pfx.length = k := by
    dsimp only [pfx, k]
    rw [evalLinGates_length, initLinVals_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  let vj := lookupZ2 pfx (C.gates[j]'hj).lhs + lookupZ2 pfx (C.gates[j]'hj).rhs
  have hR : evalLinGates C.gates (initLinVals x) =
      evalLinGates (C.gates.drop (j + 1)) (pfx ++ [vj]) := by
    conv_lhs => rw [hsp]
    rw [evalLinGates_append, evalLinGates_append]
    rfl
  have hvj_eq : vj = lookupZ2 pfx rep := by
    have h1 : C.evalWire x k = vj := by
      dsimp only [F2LinearCircuit.evalWire]
      rw [hR, evalLinGates_prefix _ _ (by simp [hpfx_len]),
        lookupZ2_append_singleton_eq hpfx_len]
    have h2 : C.evalWire x rep = lookupZ2 pfx rep := by
      dsimp only [F2LinearCircuit.evalWire]
      rw [hR, evalLinGates_prefix _ _ (by simp [hpfx_len]; omega),
        lookupZ2_append_left (hpfx_len.symm ▸ hrep)]
    rw [← h1, heq, h2]
  have hind : ∀ (tail : List F2LinGate) (v₁ v₂ : List (ZMod 2)),
      k ≤ v₁.length → v₂.length = v₁.length + 1 →
      lookupZ2 v₁ rep = lookupZ2 v₂ k →
      (∀ w < v₁.length, lookupZ2 v₁ w = lookupZ2 v₂ (if w < k then w else w + 1)) →
      let r₁ := evalLinGates (tail.map (substLinGate k rep)) v₁
      let r₂ := evalLinGates tail v₂
      r₁.length = v₁.length + tail.length ∧ r₂.length = v₂.length + tail.length ∧
      lookupZ2 r₁ rep = lookupZ2 r₂ k ∧
      (∀ w < r₁.length, lookupZ2 r₁ w = lookupZ2 r₂ (if w < k then w else w + 1)) := by
    intro tail
    induction tail with
    | nil => intro v₁ v₂ _ _ hrv hagree; exact ⟨rfl, rfl, hrv, hagree⟩
    | cons g gs ih =>
        intro v₁ v₂ hkv1 hv2 hrv hagree
        have hsub_val : ∀ u, lookupZ2 v₁ (substLinWire k rep u) = lookupZ2 v₂ u := by
          intro u
          dsimp only [substLinWire]
          by_cases huk : u = k
          · subst huk; simp [hrv]
          · simp only [huk, ↓reduceIte]
            exact lookupZ2_shift_eq hkv1 hv2 hagree huk
        let b₁ := lookupZ2 v₁ (substLinGate k rep g).lhs + lookupZ2 v₁ (substLinGate k rep g).rhs
        let b₂ := lookupZ2 v₂ g.lhs + lookupZ2 v₂ g.rhs
        have hbit : b₁ = b₂ := by
          dsimp only [b₁, b₂, substLinGate]
          rw [hsub_val g.lhs, hsub_val g.rhs]
        have hkv1' : k ≤ (v₁ ++ [b₁]).length := by simp; omega
        have hv2' : (v₂ ++ [b₂]).length = (v₁ ++ [b₁]).length + 1 := by simp [hv2]
        have hrv' : lookupZ2 (v₁ ++ [b₁]) rep = lookupZ2 (v₂ ++ [b₂]) k := by
          rw [lookupZ2_append_left (by omega), lookupZ2_append_left (by omega), hrv]
        have hagree' : ∀ w < (v₁ ++ [b₁]).length,
            lookupZ2 (v₁ ++ [b₁]) w = lookupZ2 (v₂ ++ [b₂]) (if w < k then w else w + 1) := by
          intro w hw
          rw [List.length_append, List.length_singleton] at hw
          by_cases hlast : w = v₁.length
          · subst hlast
            simp only [Nat.not_lt_of_ge hkv1, ↓reduceIte]
            rw [lookupZ2_append_singleton_eq rfl, lookupZ2_append_singleton_eq hv2, hbit]
          · have hlt : w < v₁.length := by omega
            have hlt2 : (if w < k then w else w + 1) < v₂.length := by
              rw [hv2]; split_ifs <;> omega
            rw [lookupZ2_append_left hlt, lookupZ2_append_left hlt2]
            exact hagree w hlt
        rcases ih (v₁ ++ [b₁]) (v₂ ++ [b₂]) hkv1' hv2' hrv' hagree' with ⟨hl1, hl2, hlk, hag⟩
        refine ⟨?_, ?_, ?_, hag⟩
        · rw [List.map_cons]; dsimp only [evalLinGates]; rw [hl1]; simp; omega
        · dsimp only [evalLinGates]; rw [hl2]; simp; omega
        · rw [List.map_cons]; dsimp only [evalLinGates]; exact hlk
  have hbase_agree : ∀ w < pfx.length,
      lookupZ2 pfx w = lookupZ2 (pfx ++ [vj]) (if w < k then w else w + 1) := by
    intro w hw
    simp only [hpfx_len ▸ hw, ↓reduceIte]
    exact (lookupZ2_append_left hw).symm
  have hbase_rep : lookupZ2 pfx rep = lookupZ2 (pfx ++ [vj]) k := by
    rw [lookupZ2_append_singleton_eq hpfx_len, hvj_eq]
  rcases hind (C.gates.drop (j + 1)) pfx (pfx ++ [vj]) (Nat.le_of_eq hpfx_len.symm)
      (by simp) hbase_rep hbase_agree with ⟨hl1, hl2, hlk, hagree⟩
  have hL : evalLinGates (C.removeGate j rep).gates (initLinVals x) =
      evalLinGates ((C.gates.drop (j + 1)).map (substLinGate k rep)) pfx := by
    dsimp only [F2LinearCircuit.removeGate]
    rw [evalLinGates_append]
  have hlen1 : (evalLinGates ((C.gates.drop (j + 1)).map (substLinGate k rep)) pfx).length =
      k + (C.gates.drop (j + 1)).length := by rw [hl1, hpfx_len]
  have hlen2 : (evalLinGates (C.gates.drop (j + 1)) (pfx ++ [vj])).length =
      (evalLinGates ((C.gates.drop (j + 1)).map (substLinGate k rep)) pfx).length + 1 := by
    rw [hl1, hl2, List.length_append, List.length_singleton]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    dsimp only [F2LinearCircuit.evalWire, F2LinearCircuit.removeGate]
    rw [evalLinGates_append, hR]
    have hwk : w < k := hw
    simpa only [hwk, ↓reduceIte] using hagree w (by rw [hlen1]; omega)
  · intro w hw
    dsimp only [F2LinearCircuit.evalWire, F2LinearCircuit.removeGate]
    rw [evalLinGates_append, hR]
    have hnot : ¬ (w < k) := by omega
    have h := lookupZ2_shift_eq (by rw [hlen1]; omega) hlen2 hagree (by omega : w ≠ k)
    simpa only [hnot, ↓reduceIte] using h
  · funext o
    dsimp only [F2LinearCircuit.eval, F2LinearCircuit.evalWire, F2LinearCircuit.removeGate]
    rw [evalLinGates_append, hR]
    dsimp only [substLinWire]
    by_cases ho : C.outputs o = k
    · have ho' : C.outputs o = 1 + C.varCount + j := ho
      simp only [ho', ↓reduceIte]
      exact hlk
    · have ho' : C.outputs o ≠ 1 + C.varCount + j := ho
      simp only [ho', ↓reduceIte]
      exact lookupZ2_shift_eq (by rw [hlen1]; omega) hlen2 hagree ho

/-- Count how many times wire `w` is referenced by gates or outputs in `C`. -/
def F2LinearCircuit.wireUses (C : F2LinearCircuit) (w : Nat) : Nat :=
  (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum +
  (Finset.univ.filter fun o : Fin C.outCount => C.outputs o = w).card

/-- Count how many gates in `C.gates` reference wire `w` on `lhs` or `rhs`. -/
def F2LinearCircuit.gateRefCount (C : F2LinearCircuit) (w : Nat) : Nat :=
  (C.gates.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length

/-- If `C.wireUses w = 0`, no gate reads wire `w` and no output equals `w`. -/
theorem F2LinearCircuit.wireUses_eq_zero_iff {C : F2LinearCircuit} {w : Nat} :
    C.wireUses w = 0 ↔
      (∀ g ∈ C.gates, g.lhs ≠ w ∧ g.rhs ≠ w) ∧ (∀ o : Fin C.outCount, C.outputs o ≠ w) := by
  dsimp only [F2LinearCircuit.wireUses]
  constructor
  · intro h
    have hsum : (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum = 0 := by
      omega
    have hout : (Finset.univ.filter fun o : Fin C.outCount => C.outputs o = w).card = 0 := by omega
    constructor
    · intro g hg
      have hle : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) ≤
          (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
      have hz : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) = 0 := by omega
      constructor <;> intro heq <;> (rw [heq] at hz; simp at hz)
    · intro o ho
      have hmem : o ∈ Finset.univ.filter (fun o' : Fin C.outCount => C.outputs o' = w) := by
        simp [ho]
      have hpos := Finset.card_pos.mpr ⟨o, hmem⟩
      omega
  · rintro ⟨hg, ho⟩
    have hsum : (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum = 0 := by
      have : ∀ x ∈ C.gates.map (fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)),
          x = 0 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨g, hgm, rfl⟩
        obtain ⟨hl, hr⟩ := hg g hgm
        simp [hl, hr]
      exact List.sum_eq_zero this
    have hout : (Finset.univ.filter fun o : Fin C.outCount => C.outputs o = w).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro o _; exact ho o
    omega

/-- Dropping an unused gate `j` (`wireUses = 0`) via `C.removeGate j 0` preserves evaluation on
EVERY input `x` and leaves every earlier wire value unchanged. -/
theorem F2LinearCircuit.dropUnusedGate_eval {C : F2LinearCircuit}
    {j : Nat} (hj : j < C.gates.length) (hun : C.wireUses (1 + C.varCount + j) = 0)
    (x : Fin C.varCount → ZMod 2) :
    (∀ w < 1 + C.varCount + j, (C.removeGate j 0).evalWire x w = C.evalWire x w) ∧
    (C.removeGate j 0).eval x = C.eval x := by
  obtain ⟨hzero_gates, hzero_out⟩ := C.wireUses_eq_zero_iff.mp hun
  let k := 1 + C.varCount + j
  let pfx := evalLinGates (C.gates.take j) (initLinVals x)
  have hpfx_len : pfx.length = k := by
    dsimp only [pfx, k]
    rw [evalLinGates_length, initLinVals_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  let vj := lookupZ2 pfx (C.gates[j]'hj).lhs + lookupZ2 pfx (C.gates[j]'hj).rhs
  have hR : evalLinGates C.gates (initLinVals x) =
      evalLinGates (C.gates.drop (j + 1)) (pfx ++ [vj]) := by
    conv_lhs => rw [hsp]
    rw [evalLinGates_append, evalLinGates_append]
    rfl
  have hind : ∀ (tail : List F2LinGate) (v₁ v₂ : List (ZMod 2)),
      (∀ g ∈ tail, g.lhs ≠ k ∧ g.rhs ≠ k) →
      k ≤ v₁.length → v₂.length = v₁.length + 1 →
      (∀ w < v₁.length, lookupZ2 v₁ w = lookupZ2 v₂ (if w < k then w else w + 1)) →
      let r₁ := evalLinGates (tail.map (substLinGate k 0)) v₁
      let r₂ := evalLinGates tail v₂
      r₁.length = v₁.length + tail.length ∧ r₂.length = v₂.length + tail.length ∧
      (∀ w < r₁.length, lookupZ2 r₁ w = lookupZ2 r₂ (if w < k then w else w + 1)) := by
    intro tail
    induction tail with
    | nil => intro v₁ v₂ _ _ _ hag; exact ⟨rfl, rfl, hag⟩
    | cons g gs ih =>
        intro v₁ v₂ hzg hkv1 hv2 hag
        obtain ⟨hl_ne, hr_ne⟩ := hzg g List.mem_cons_self
        let b₁ := lookupZ2 v₁ (substLinGate k 0 g).lhs + lookupZ2 v₁ (substLinGate k 0 g).rhs
        let b₂ := lookupZ2 v₂ g.lhs + lookupZ2 v₂ g.rhs
        have hbit : b₁ = b₂ := by
          dsimp only [b₁, b₂, substLinGate, substLinWire]
          simp only [hl_ne, hr_ne, ↓reduceIte]
          rw [lookupZ2_shift_eq hkv1 hv2 hag hl_ne, lookupZ2_shift_eq hkv1 hv2 hag hr_ne]
        have hkv1' : k ≤ (v₁ ++ [b₁]).length := by simp; omega
        have hv2' : (v₂ ++ [b₂]).length = (v₁ ++ [b₁]).length + 1 := by simp [hv2]
        have hag' : ∀ w < (v₁ ++ [b₁]).length,
            lookupZ2 (v₁ ++ [b₁]) w = lookupZ2 (v₂ ++ [b₂]) (if w < k then w else w + 1) := by
          intro w hw
          rw [List.length_append, List.length_singleton] at hw
          by_cases hlast : w = v₁.length
          · subst hlast
            simp only [Nat.not_lt_of_ge hkv1, ↓reduceIte]
            rw [lookupZ2_append_singleton_eq rfl, lookupZ2_append_singleton_eq hv2, hbit]
          · have hlt : w < v₁.length := by omega
            have hlt2 : (if w < k then w else w + 1) < v₂.length := by
              rw [hv2]; split_ifs <;> omega
            rw [lookupZ2_append_left hlt, lookupZ2_append_left hlt2]
            exact hag w hlt
        rcases ih (v₁ ++ [b₁]) (v₂ ++ [b₂])
            (fun g' hg' => hzg g' (List.mem_cons_of_mem g hg')) hkv1' hv2' hag' with ⟨hl1, hl2, hag2⟩
        refine ⟨?_, ?_, hag2⟩
        · rw [List.map_cons]; dsimp only [evalLinGates]; rw [hl1]; simp; omega
        · dsimp only [evalLinGates]; rw [hl2]; simp; omega
  have hzg : ∀ g ∈ C.gates.drop (j + 1), g.lhs ≠ k ∧ g.rhs ≠ k :=
    fun g hg => hzero_gates g (List.mem_of_mem_drop hg)
  have hbase_ag : ∀ w < pfx.length,
      lookupZ2 pfx w = lookupZ2 (pfx ++ [vj]) (if w < k then w else w + 1) := by
    intro w hw
    have hwk : w < k := hpfx_len ▸ hw
    simp only [hwk, ↓reduceIte]
    exact (lookupZ2_append_left hw).symm
  rcases hind (C.gates.drop (j + 1)) pfx (pfx ++ [vj]) hzg (Nat.le_of_eq hpfx_len.symm)
      (by simp) hbase_ag with ⟨hl1, hl2, hagree⟩
  have hlen1 : (evalLinGates ((C.gates.drop (j + 1)).map (substLinGate k 0)) pfx).length =
      k + (C.gates.drop (j + 1)).length := by rw [hl1, hpfx_len]
  have hlen2 : (evalLinGates (C.gates.drop (j + 1)) (pfx ++ [vj])).length =
      (evalLinGates ((C.gates.drop (j + 1)).map (substLinGate k 0)) pfx).length + 1 := by
    rw [hl1, hl2, List.length_append, List.length_singleton]; omega
  refine ⟨?_, ?_⟩
  · intro w hw
    dsimp only [F2LinearCircuit.evalWire, F2LinearCircuit.removeGate]
    rw [evalLinGates_append, hR]
    have hwk : w < k := hw
    simpa only [hwk, ↓reduceIte] using hagree w (by rw [hlen1]; omega)
  · funext o
    dsimp only [F2LinearCircuit.eval, F2LinearCircuit.evalWire, F2LinearCircuit.removeGate]
    rw [evalLinGates_append, hR]
    have hne := hzero_out o
    dsimp only [substLinWire]
    simp only [hne, ↓reduceIte]
    exact lookupZ2_shift_eq (by rw [hlen1]; omega) hlen2 hagree hne

/-- An `F2LinearCircuit` `C` is size-optimal for `C.toMatrix` if no strictly smaller well-formed
`F2LinearCircuit` of the same dimensions computes `C.toMatrix`. -/
def F2LinearCircuit.IsOptimal (C : F2LinearCircuit) : Prop :=
  C.WellFormed ∧
  ∀ (C' : F2LinearCircuit), C'.WellFormed →
    ∀ (hvc : C'.varCount = C.varCount) (hoc : C'.outCount = C.outCount),
    (∀ (x : Fin C.varCount → ZMod 2) (o : Fin C.outCount),
      C'.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ = C.eval x o) →
    C.size ≤ C'.size

/-- Every well-formed `F2LinearCircuit` admits a size-optimal equivalent circuit of size `≤ C.size`. -/
theorem exists_optimal_linear_circuit (C : F2LinearCircuit) (hwf : C.WellFormed) :
    ∃ (C' : F2LinearCircuit) (hvc : C'.varCount = C.varCount) (hoc : C'.outCount = C.outCount),
      C'.IsOptimal ∧ C'.size ≤ C.size ∧
      (∀ (x : Fin C.varCount → ZMod 2) (o : Fin C.outCount),
        C'.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ = C.eval x o) := by
  classical
  let P : Nat → Prop := fun s =>
    ∃ (D : F2LinearCircuit) (hvc : D.varCount = C.varCount) (hoc : D.outCount = C.outCount),
      D.WellFormed ∧ D.size = s ∧
      ∀ (x : Fin C.varCount → ZMod 2) (o : Fin C.outCount),
        D.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ = C.eval x o
  have hex : ∃ s, P s := ⟨C.size, C, rfl, rfl, hwf, rfl, fun _ _ => rfl⟩
  let sMin := Nat.find hex
  obtain ⟨D, hDvc, hDoc, hDwf, hDsz, hDeval⟩ := Nat.find_spec hex
  have hle : sMin ≤ C.size := Nat.find_min' hex ⟨C, rfl, rfl, hwf, rfl, fun _ _ => rfl⟩
  refine ⟨D, hDvc, hDoc, ⟨hDwf, ?_⟩, by omega, hDeval⟩
  intro D' hD'wf hD'vc hD'oc hD'eval
  have hP' : P D'.size := by
    refine ⟨D', hD'vc.trans hDvc, hD'oc.trans hDoc, hD'wf, rfl, fun x o => ?_⟩
    have h1 := hD'eval (fun i => x ⟨i.val, hDvc ▸ i.isLt⟩) ⟨o.val, hDoc.symm ▸ o.isLt⟩
    have h2 := hDeval x o
    exact h1.trans h2
  have hmin := Nat.find_min' hex hP'
  omega

/-- Size-optimality invariants: every gate has distinct nonzero inputs and positive `wireUses`. -/
theorem F2LinearCircuit.optimal_invariants {C : F2LinearCircuit} (hopt : C.IsOptimal)
    {j : Nat} (hj : j < C.gates.length) :
    (C.gates[j]'hj).lhs ≠ (C.gates[j]'hj).rhs ∧
    (C.gates[j]'hj).lhs ≠ 0 ∧
    (C.gates[j]'hj).rhs ≠ 0 ∧
    0 < C.wireUses (1 + C.varCount + j) := by
  have hwf := hopt.1
  have hwf_j := hwf.2 j hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    let C' := C.removeGate j 0
    have hsz : C'.size + 1 = C.size := C.removeGate_size hj 0
    have hwf' : C'.WellFormed := C.removeGate_wellFormed hwf hj (rep := 0) (by omega)
    have hle := hopt.2 C' hwf' rfl rfl fun x o => by
      have hgate := C.evalWire_gate hwf x hj
      rw [heq, zmod2_add_self, ← C.evalWire_zero x] at hgate
      exact congrFun (C.removeGate_evalWire_of_eq hj (rep := 0) (by omega) x hgate).2.2 o
    omega
  · intro heq
    let C' := C.removeGate j (C.gates[j]'hj).rhs
    have hsz : C'.size + 1 = C.size := C.removeGate_size hj (C.gates[j]'hj).rhs
    have hwf' : C'.WellFormed := C.removeGate_wellFormed hwf hj hwf_j.2
    have hle := hopt.2 C' hwf' rfl rfl fun x o => by
      have hgate := C.evalWire_gate hwf x hj
      rw [heq, C.evalWire_zero, zero_add] at hgate
      exact congrFun (C.removeGate_evalWire_of_eq hj hwf_j.2 x hgate).2.2 o
    omega
  · intro heq
    let C' := C.removeGate j (C.gates[j]'hj).lhs
    have hsz : C'.size + 1 = C.size := C.removeGate_size hj (C.gates[j]'hj).lhs
    have hwf' : C'.WellFormed := C.removeGate_wellFormed hwf hj hwf_j.1
    have hle := hopt.2 C' hwf' rfl rfl fun x o => by
      have hgate := C.evalWire_gate hwf x hj
      rw [heq, C.evalWire_zero, add_zero] at hgate
      exact congrFun (C.removeGate_evalWire_of_eq hj hwf_j.1 x hgate).2.2 o
    omega
  · by_contra h0
    have hz : C.wireUses (1 + C.varCount + j) = 0 := by omega
    let C' := C.removeGate j 0
    have hsz : C'.size + 1 = C.size := C.removeGate_size hj 0
    have hwf' : C'.WellFormed := C.removeGate_wellFormed hwf hj (rep := 0) (by omega)
    have hle := hopt.2 C' hwf' rfl rfl fun x o =>
      congrFun (C.dropUnusedGate_eval hj hz x).2 o
    omega

/-- In an optimal circuit with `size ≥ 1`, `outCount ≥ 1` (otherwise the empty circuit suffices). -/
theorem F2LinearCircuit.optimal_outCount_pos {C : F2LinearCircuit} (hopt : C.IsOptimal)
    (hsz : 1 ≤ C.size) :
    1 ≤ C.outCount := by
  by_contra h0
  have hoc : C.outCount = 0 := by omega
  let C' : F2LinearCircuit := ⟨C.varCount, C.outCount, [], fun o => Fin.elim0 (hoc ▸ o)⟩
  have hwf' : C'.WellFormed :=
    ⟨fun o => Fin.elim0 (hoc ▸ o), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hle := hopt.2 C' hwf' rfl rfl fun _ o => Fin.elim0 (hoc ▸ o)
  dsimp only [C', F2LinearCircuit.size] at hle hsz
  simp only [List.length_nil] at hle
  omega

/-! ## Section 3: Repaired `Claim 4.1`, `Theorem 1.2`, & `Remark 4.3` -/

/-- Helper: if wire `w` is not an output wire and `j` is its unique gate user (`wireUses C w = 1`
with `j` reading `w` on `lhs` or `rhs`, and `j` has `lhs ≠ rhs`), then after removing gate `j` with
a replacement wire `rep ≠ w` (`w < 1 + C.varCount + j`), wire `w` has `wireUses = 0`. -/
private theorem wireUses_zero_after_remove_sole_user {C : F2LinearCircuit}
    {j rep w : Nat} (hj : j < C.gates.length)
    (hw_lt : w < 1 + C.varCount + j) (hrep_ne : rep ≠ w)
    (hsole : C.wireUses w = 1)
    (hj_reads : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) :
    (C.removeGate j rep).wireUses w = 0 := by
  -- Since `C.wireUses w = 1` and gate `j` already contributes `≥ 1`, no other gate and no output
  -- can reference `w`.
  have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  have hcontrib_j :
      1 ≤ (if (C.gates[j]'hj).lhs = w then 1 else 0) +
          (if (C.gates[j]'hj).rhs = w then 1 else 0) := by
    rcases hj_reads with h | h <;> simp [h]
  dsimp only [F2LinearCircuit.wireUses] at hsole
  rw [hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsole
  have htake0 : (List.map (fun g : F2LinGate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)) (C.gates.take j)).sum = 0 := by omega
  have hdrop0 : (List.map (fun g : F2LinGate => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)) (C.gates.drop (j + 1))).sum = 0 := by omega
  have hout0 : (Finset.univ.filter fun o : Fin C.outCount => C.outputs o = w).card = 0 := by omega
  have hno_drop : ∀ g ∈ C.gates.drop (j + 1), g.lhs ≠ w ∧ g.rhs ≠ w := by
    intro g hg
    have hle : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) ≤
        (List.map (fun g' : F2LinGate => (if g'.lhs = w then 1 else 0) +
          (if g'.rhs = w then 1 else 0)) (C.gates.drop (j + 1))).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have hz : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) = 0 := by omega
    constructor <;> intro heq <;> (rw [heq] at hz; simp at hz)
  have hno_out : ∀ o : Fin C.outCount, C.outputs o ≠ w := by
    intro o ho
    have hpos : 0 < (Finset.univ.filter fun o' : Fin C.outCount => C.outputs o' = w).card :=
      Finset.card_pos.mpr ⟨o, by simp [ho]⟩
    omega
  let k := 1 + C.varCount + j
  have hsubst_ne : ∀ u, u ≠ w → substLinWire k rep u ≠ w := by
    intro u hu
    dsimp only [substLinWire]
    by_cases huk : u = k
    · simp only [huk, ↓reduceIte]; exact hrep_ne
    · by_cases hlt : u < k
      · simp only [huk, hlt, ↓reduceIte]; exact hu
      · simp only [huk, hlt, ↓reduceIte]; omega
  rw [F2LinearCircuit.wireUses_eq_zero_iff]
  constructor
  · intro g hg
    dsimp only [F2LinearCircuit.removeGate] at hg
    rcases List.mem_append.mp hg with hpre | hpost
    · have hle : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) ≤
          (List.map (fun g' : F2LinGate => (if g'.lhs = w then 1 else 0) +
            (if g'.rhs = w then 1 else 0)) (C.gates.take j)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨g, hpre, rfl⟩)
      have hz : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) = 0 := by omega
      constructor <;> intro heq <;> (rw [heq] at hz; simp at hz)
    · rcases List.mem_map.mp hpost with ⟨g0, hg0, rfl⟩
      obtain ⟨hl, hr⟩ := hno_drop g0 hg0
      exact ⟨hsubst_ne g0.lhs hl, hsubst_ne g0.rhs hr⟩
  · intro o
    dsimp only [F2LinearCircuit.removeGate]
    exact hsubst_ne (C.outputs o) (hno_out o)

/-- Helper: if `C` is optimal, `w = 1 + n + jG` is not an output wire, and `2 ≤ C.wireUses w`,
then there exist two distinct successor gates `jD < jE` (`jG < jD < jE`) that both read `w`. -/
private theorem exists_two_successors_of_wireUses_ge_two {C : F2LinearCircuit}
    (hopt : C.IsOptimal) {jG : Nat} (_hjG : jG < C.gates.length)
    (hno_out : ∀ o : Fin C.outCount, C.outputs o ≠ 1 + C.varCount + jG)
    (hge2 : 2 ≤ C.wireUses (1 + C.varCount + jG)) :
    ∃ jD jE : Nat, ∃ (hjD : jD < C.gates.length) (hjE : jE < C.gates.length),
      jG < jD ∧ jD < jE ∧
      ((C.gates[jD]'hjD).lhs = 1 + C.varCount + jG ∨ (C.gates[jD]'hjD).rhs = 1 + C.varCount + jG) ∧
      ((C.gates[jE]'hjE).lhs = 1 + C.varCount + jG ∨ (C.gates[jE]'hjE).rhs = 1 + C.varCount + jG) := by
  let w := 1 + C.varCount + jG
  let S := (List.finRange C.gates.length).filter fun t : Fin C.gates.length =>
    decide ((C.gates[t.val]'t.isLt).lhs = w ∨ (C.gates[t.val]'t.isLt).rhs = w)
  have hout0 : (Finset.univ.filter fun o : Fin C.outCount => C.outputs o = w).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro o _; exact hno_out o
  have hsum_le : (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum ≤
      S.length := by
    -- Every gate has `lhs ≠ rhs`, so each gate contributes at most `1` iff it belongs to `S`.
    have hmap : (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)) =
        (List.finRange C.gates.length).map fun t : Fin C.gates.length =>
          (if (C.gates[t.val]'t.isLt).lhs = w then 1 else 0) +
          (if (C.gates[t.val]'t.isLt).rhs = w then 1 else 0) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp [List.getElem_map, List.getElem_finRange]
    rw [hmap]
    have haux : ∀ (l : List (Fin C.gates.length)),
        (l.map fun t : Fin C.gates.length =>
          (if (C.gates[t.val]'t.isLt).lhs = w then 1 else 0) +
          (if (C.gates[t.val]'t.isLt).rhs = w then 1 else 0)).sum ≤
        (l.filter fun t : Fin C.gates.length =>
          decide ((C.gates[t.val]'t.isLt).lhs = w ∨ (C.gates[t.val]'t.isLt).rhs = w)).length := by
      intro l
      induction l with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          have hne := (C.optimal_invariants hopt t.isLt).1
          by_cases hl : (C.gates[t.val]'t.isLt).lhs = w
          · have hr : (C.gates[t.val]'t.isLt).rhs ≠ w := fun h => hne (hl.trans h.symm)
            have hdec : decide ((C.gates[t.val]'t.isLt).lhs = w ∨
                (C.gates[t.val]'t.isLt).rhs = w) = true := decide_eq_true (Or.inl hl)
            rw [hdec]
            simp only [hl, hr, ↓reduceIte, List.length_cons]
            omega
          · by_cases hr : (C.gates[t.val]'t.isLt).rhs = w
            · have hdec : decide ((C.gates[t.val]'t.isLt).lhs = w ∨
                  (C.gates[t.val]'t.isLt).rhs = w) = true := decide_eq_true (Or.inr hr)
              rw [hdec]
              simp only [hl, hr, ↓reduceIte, List.length_cons]
              omega
            · have hdec : decide ((C.gates[t.val]'t.isLt).lhs = w ∨
                  (C.gates[t.val]'t.isLt).rhs = w) = false :=
                decide_eq_false (by intro h; rcases h with h | h <;> [exact hl h; exact hr h])
              rw [hdec]
              simp only [hl, hr, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
              exact ih
    exact haux (List.finRange C.gates.length)
  dsimp only [F2LinearCircuit.wireUses] at hge2
  dsimp only [w] at hsum_le hout0
  have hS_ge2 : 2 ≤ S.length := by omega
  have hS_pw : S.Pairwise (fun a b : Fin C.gates.length => a.val < b.val) := by
    refine List.Pairwise.filter _ ?_
    have hrg : (List.finRange C.gates.length).Pairwise (fun a b : Fin C.gates.length => a.val < b.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [List.getElem_finRange, hij]
    exact hrg
  cases hS_eq : S with
  | nil => rw [hS_eq] at hS_ge2; simp at hS_ge2
  | cons a rest =>
      cases hrest : rest with
      | nil => rw [hS_eq, hrest] at hS_ge2; simp at hS_ge2
      | cons b rest' =>
          rw [hS_eq, hrest] at hS_pw
          have hab : a.val < b.val := (List.pairwise_cons.mp hS_pw).1 b List.mem_cons_self
          have ha_mem : a ∈ S := by rw [hS_eq]; exact List.mem_cons_self
          have hb_mem : b ∈ S := by rw [hS_eq, hrest]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have ha_read : (C.gates[a.val]'a.isLt).lhs = w ∨ (C.gates[a.val]'a.isLt).rhs = w :=
            of_decide_eq_true (List.mem_filter.mp ha_mem).2
          have hb_read : (C.gates[b.val]'b.isLt).lhs = w ∨ (C.gates[b.val]'b.isLt).rhs = w :=
            of_decide_eq_true (List.mem_filter.mp hb_mem).2
          have hjG_lt_a : jG < a.val := by
            have hwfa := hopt.1.2 a.val a.isLt
            rcases ha_read with h | h <;> omega
          exact ⟨a.val, b.val, a.isLt, b.isLt, hjG_lt_a, hab, ha_read, hb_read⟩

/-- Helper: walking backwards along max-depth inputs from any wire `w` of depth `d + 1` reaches a
predecessor internal gate of depth `d` (when `1 ≤ d`). -/
private theorem exists_pred_of_depth {C : F2LinearCircuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) {d : Nat}
    (hd : C.wireDepth (1 + C.varCount + j) = d + 1) (hd1 : 1 ≤ d) :
    ∃ (jP : Nat), jP < C.gates.length ∧
      jP < j ∧
      ((C.gates[j]'hj).lhs = 1 + C.varCount + jP ∨ (C.gates[j]'hj).rhs = 1 + C.varCount + jP) ∧
      C.wireDepth (1 + C.varCount + jP) = d := by
  rw [C.wireDepth_gate hwf hj] at hd
  have hmax : max (C.wireDepth (C.gates[j]'hj).lhs) (C.wireDepth (C.gates[j]'hj).rhs) = d := by
    omega
  have hwf_j := hwf.2 j hj
  by_cases hl : C.wireDepth (C.gates[j]'hj).lhs = d
  · have hge : 1 + C.varCount ≤ (C.gates[j]'hj).lhs := by
      by_contra hlt
      have := C.wireDepth_base (by omega : (C.gates[j]'hj).lhs < 1 + C.varCount)
      omega
    let jP := (C.gates[j]'hj).lhs - (1 + C.varCount)
    refine ⟨jP, by omega, by omega, Or.inl (by omega), ?_⟩
    have heq : 1 + C.varCount + jP = (C.gates[j]'hj).lhs := by omega
    rwa [heq]
  · have hr : C.wireDepth (C.gates[j]'hj).rhs = d := by omega
    have hge : 1 + C.varCount ≤ (C.gates[j]'hj).rhs := by
      by_contra hlt
      have := C.wireDepth_base (by omega : (C.gates[j]'hj).rhs < 1 + C.varCount)
      omega
    let jP := (C.gates[j]'hj).rhs - (1 + C.varCount)
    refine ⟨jP, by omega, by omega, Or.inr (by omega), ?_⟩
    have heq : 1 + C.varCount + jP = (C.gates[j]'hj).rhs := by omega
    rwa [heq]

/-- **Repaired `Claim 4.1` (GKW '21, §4.1):**
Let `C` be a size-optimal `F2LinearCircuit` with `16 ≤ C.size` and no output wire of depth `≤ 4`.
Then there exist a gate `wG` of depth `≤ 4` and a well-formed `F2LinearCircuit` `C'` of the same
dimensions with `C'.size + 4 ≤ C.size` such that `C.evalWire x wG = 0 → C'.eval x = C.eval x`.
Incorporates the topological acyclicity repair in Case 1 (`wHigh = max(B, C) > wLow = min(B, C)`
with reverse-order removals `jE > jD > jG > jHigh`). -/
theorem gkw21_claim_4_1 {C : F2LinearCircuit} (hopt : C.IsOptimal)
    (hsz : 16 ≤ C.size) (hdeep : ∀ o : Fin C.outCount, 5 ≤ C.wireDepth (C.outputs o)) :
    ∃ (wG : Nat) (C' : F2LinearCircuit) (hvc : C'.varCount = C.varCount) (hoc : C'.outCount = C.outCount),
      wG < 1 + C.varCount + C.gates.length ∧
      C.wireDepth wG ≤ 4 ∧
      C'.WellFormed ∧
      C'.size + 4 ≤ C.size ∧
      ∀ (x : Fin C.varCount → ZMod 2), C.evalWire x wG = 0 →
        ∀ o : Fin C.outCount,
          C'.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ = C.eval x o := by
  have hwf := hopt.1
  have hno_out_le4 : ∀ w, C.wireDepth w ≤ 4 → ∀ o : Fin C.outCount, C.outputs o ≠ w := by
    intro w hw o ho
    have := hdeep o
    rw [ho] at this
    omega
  by_cases hcase1 : ∃ jG : Nat, ∃ _ : jG < C.gates.length,
      2 ≤ C.wireDepth (1 + C.varCount + jG) ∧ C.wireDepth (1 + C.varCount + jG) ≤ 4 ∧
      2 ≤ C.wireUses (1 + C.varCount + jG)
  · -- **Case 1:** Gate `G` has depth `2 ≤ d ≤ 4` and out-degree `≥ 2`.
    obtain ⟨jG, hjG, hd_ge2, hd_le4, huse2⟩ := hcase1
    let wG := 1 + C.varCount + jG
    have hno_outG := hno_out_le4 wG hd_le4
    obtain ⟨jD, jE, hjD, hjE, hjG_lt_D, hjD_lt_E, hD_reads, hE_reads⟩ :=
      exists_two_successors_of_wireUses_ge_two hopt hjG hno_outG huse2
    let wB := (C.gates[jG]'hjG).lhs
    let wC := (C.gates[jG]'hjG).rhs
    have hG_inv := C.optimal_invariants hopt hjG
    have hBC_ne : wB ≠ wC := hG_inv.1
    -- Acyclicity repair: take `wHigh = max wB wC` and `wLow = min wB wC` so `wLow < wHigh`!
    let wHigh := max wB wC
    let wLow := min wB wC
    have hLow_lt_High : wLow < wHigh := by
      dsimp only [wLow, wHigh]; omega
    have hHigh_ge : 1 + C.varCount ≤ wHigh := by
      by_contra hlt
      have hB_lt : wB < 1 + C.varCount := by dsimp only [wHigh] at hlt; omega
      have hC_lt : wC < 1 + C.varCount := by dsimp only [wHigh] at hlt; omega
      have hdg := C.wireDepth_gate hwf hjG
      rw [C.wireDepth_base hB_lt, C.wireDepth_base hC_lt] at hdg
      omega
    have hHigh_lt_G : wHigh < wG := by
      have hwfG := hwf.2 jG hjG
      dsimp only [wHigh, wB, wC, wG]; omega
    let jHigh := wHigh - (1 + C.varCount)
    have hjHigh_lt_G : jHigh < jG := by omega
    have hwHigh_eq : 1 + C.varCount + jHigh = wHigh := by omega
    have hLow_lt_jHigh : wLow < 1 + C.varCount + jHigh := by omega
    have hLow_lt_G : wLow < 1 + C.varCount + jG := by omega
    -- Choose the other input of `jE` (`wFE < 1 + n + jE`) and of `jD` (`wFD < 1 + n + jD`).
    let wFE := if (C.gates[jE]'hjE).lhs = wG then (C.gates[jE]'hjE).rhs else (C.gates[jE]'hjE).lhs
    let wFD := if (C.gates[jD]'hjD).lhs = wG then (C.gates[jD]'hjD).rhs else (C.gates[jD]'hjD).lhs
    have hwFE_lt : wFE < 1 + C.varCount + jE := by
      have := hwf.2 jE hjE; dsimp only [wFE]; split_ifs <;> omega
    have hwFD_lt : wFD < 1 + C.varCount + jD := by
      have := hwf.2 jD hjD; dsimp only [wFD]; split_ifs <;> omega
    -- Apply all 4 removals in strictly DECREASING index order: `jE > jD > jG > jHigh`!
    let C1 := C.removeGate jE wFE
    have hC1_wf : C1.WellFormed := C.removeGate_wellFormed hwf hjE hwFE_lt
    have hC1_sz : C1.size + 1 = C.size := C.removeGate_size hjE wFE
    have hjD1 : jD < C1.gates.length := by dsimp only [F2LinearCircuit.size] at hC1_sz; omega
    let C2 := C1.removeGate jD wFD
    have hC2_wf : C2.WellFormed := C1.removeGate_wellFormed hC1_wf hjD1 hwFD_lt
    have hC2_sz : C2.size + 1 = C1.size := C1.removeGate_size hjD1 wFD
    have hjG2 : jG < C2.gates.length := by
      dsimp only [F2LinearCircuit.size] at hC1_sz hC2_sz; omega
    let C3 := C2.removeGate jG 0
    have hC3_wf : C3.WellFormed := C2.removeGate_wellFormed hC2_wf hjG2 (by change 0 < 1 + C.varCount + jG; omega)
    have hC3_sz : C3.size + 1 = C2.size := C2.removeGate_size hjG2 0
    have hjHigh3 : jHigh < C3.gates.length := by
      dsimp only [F2LinearCircuit.size] at hC1_sz hC2_sz hC3_sz; omega
    let C4 := C3.removeGate jHigh wLow
    have hC4_wf : C4.WellFormed := C3.removeGate_wellFormed hC3_wf hjHigh3 hLow_lt_jHigh
    have hC4_sz : C4.size + 1 = C3.size := C3.removeGate_size hjHigh3 wLow
    refine ⟨wG, C4, rfl, rfl, by omega, hd_le4, hC4_wf, by omega, fun x hxG o => ?_⟩
    -- Step 1 (`jE`): `evalWire C x (1 + n + jE) = evalWire C x wFE`.
    have heqE : C.evalWire x (1 + C.varCount + jE) = C.evalWire x wFE := by
      rw [C.evalWire_gate hwf x hjE]
      dsimp only [wFE, wG] at hxG ⊢
      rcases hE_reads with hl | hr
      · simp only [hl, ↓reduceIte]; rw [hxG, zero_add]
      · by_cases hl : (C.gates[jE]'hjE).lhs = 1 + C.varCount + jG
        · simp only [hl, ↓reduceIte]; rw [hxG, zero_add]
        · simp only [hl, ↓reduceIte]; rw [hr, hxG, add_zero]
    obtain ⟨hC1_pre, _, hC1_ev⟩ := C.removeGate_evalWire_of_eq hjE hwFE_lt x heqE
    -- Step 2 (`jD`): `evalWire C1 x (1 + n + jD) = evalWire C1 x wFD`.
    have heqD : C1.evalWire x (1 + C1.varCount + jD) = C1.evalWire x wFD := by
      change C1.evalWire x (1 + C.varCount + jD) = C1.evalWire x wFD
      rw [hC1_pre _ (by omega), hC1_pre _ (by omega), C.evalWire_gate hwf x hjD]
      dsimp only [wFD, wG] at hxG ⊢
      rcases hD_reads with hl | hr
      · simp only [hl, ↓reduceIte]; rw [hxG, zero_add]
      · by_cases hl : (C.gates[jD]'hjD).lhs = 1 + C.varCount + jG
        · simp only [hl, ↓reduceIte]; rw [hxG, zero_add]
        · simp only [hl, ↓reduceIte]; rw [hr, hxG, add_zero]
    obtain ⟨hC2_pre, _, hC2_ev⟩ := C1.removeGate_evalWire_of_eq hjD1 hwFD_lt x heqD
    -- Step 3 (`jG`): `evalWire C2 x wG = 0 = evalWire C2 x 0`.
    have heqG : C2.evalWire x (1 + C2.varCount + jG) = C2.evalWire x 0 := by
      have h0 : C2.evalWire x 0 = 0 := C2.evalWire_zero x
      change C2.evalWire x wG = C2.evalWire x 0
      rw [hC2_pre wG (by change wG < 1 + C.varCount + jD; omega),
        hC1_pre wG (by omega), hxG, h0]
    obtain ⟨hC3_pre, _, hC3_ev⟩ := C2.removeGate_evalWire_of_eq hjG2 (by change 0 < 1 + C.varCount + jG; omega) x heqG
    -- Step 4 (`jHigh`): `evalWire C3 x wHigh = evalWire C3 x wLow`.
    have heqHigh : C3.evalWire x (1 + C3.varCount + jHigh) = C3.evalWire x wLow := by
      change C3.evalWire x (1 + C.varCount + jHigh) = C3.evalWire x wLow
      rw [hwHigh_eq,
        hC3_pre wHigh (by change wHigh < 1 + C.varCount + jG; exact hHigh_lt_G),
        hC2_pre wHigh (by change wHigh < 1 + C.varCount + jD; omega),
        hC1_pre wHigh (by omega),
        hC3_pre wLow (by change wLow < 1 + C.varCount + jG; exact hLow_lt_G),
        hC2_pre wLow (by change wLow < 1 + C.varCount + jD; omega),
        hC1_pre wLow (by omega)]
      have hG_eq := C.evalWire_gate hwf x hjG
      rw [hxG] at hG_eq
      have hBC : C.evalWire x wB = C.evalWire x wC :=
        (zmod2_eq_iff_add_eq_zero _ _).mpr hG_eq.symm
      dsimp only [wHigh, wLow]
      by_cases hle : wB ≤ wC
      · rw [max_eq_right hle, min_eq_left hle, hBC]
      · rw [max_eq_left (by omega), min_eq_right (by omega), hBC]
    obtain ⟨_, _, hC4_ev⟩ := C3.removeGate_evalWire_of_eq hjHigh3 hLow_lt_jHigh x heqHigh
    exact congrFun (hC4_ev.trans (hC3_ev.trans (hC2_ev.trans hC1_ev))) o
  · -- **Case 2:** Every gate of depth `2 ≤ d ≤ 4` has `wireUses ≤ 1` (hence `= 1`).
    push Not at hcase1
    have huse1 : ∀ j (hj : j < C.gates.length),
        2 ≤ C.wireDepth (1 + C.varCount + j) → C.wireDepth (1 + C.varCount + j) ≤ 4 →
        C.wireUses (1 + C.varCount + j) = 1 := by
      intro j hj h2 h4
      have hlt := hcase1 j hj h2 h4
      have hpos := (C.optimal_invariants hopt hj).2.2.2
      omega
    -- Step down from output `0` (depth `≥ 5`) to find gate `jE` of depth `5`.
    have hout_pos : 1 ≤ C.outCount := C.optimal_outCount_pos hopt (by omega)
    let o0 : Fin C.outCount := ⟨0, hout_pos⟩
    have hd_o0 : 5 ≤ C.wireDepth (C.outputs o0) := hdeep o0
    have hex_depth5 : ∃ jE : Nat, ∃ hjE : jE < C.gates.length,
        C.wireDepth (1 + C.varCount + jE) = 5 := by
      -- Walk down from `w0 = C.outputs o0` (depth `≥ 5`) by induction on `depth w - 5`.
      have hwalk : ∀ k, ∀ w < 1 + C.varCount + C.gates.length,
          C.wireDepth w = 5 + k →
          ∃ jE : Nat, ∃ hjE : jE < C.gates.length, C.wireDepth (1 + C.varCount + jE) = 5 := by
        intro k
        induction k with
        | zero =>
            intro w hw hd
            have hge : 1 + C.varCount ≤ w := by
              by_contra hlt; have := C.wireDepth_base (by omega : w < 1 + C.varCount); omega
            let jE := w - (1 + C.varCount)
            refine ⟨jE, by omega, ?_⟩
            have heq : 1 + C.varCount + jE = w := by omega
            rw [heq, hd]
        | succ k ih =>
            intro w hw hd
            have hge : 1 + C.varCount ≤ w := by
              by_contra hlt; have := C.wireDepth_base (by omega : w < 1 + C.varCount); omega
            let j := w - (1 + C.varCount)
            have hj : j < C.gates.length := by omega
            have heq : 1 + C.varCount + j = w := by omega
            obtain ⟨jP, hjP, _, _, hdP⟩ :=
              exists_pred_of_depth hwf hj (d := 5 + k) (by rw [heq, hd]; omega) (by omega)
            exact ih (1 + C.varCount + jP) (by omega) hdP
      exact hwalk (C.wireDepth (C.outputs o0) - 5) (C.outputs o0) (hwf.1 o0) (by omega)
    obtain ⟨jE, hjE, hdE⟩ := hex_depth5
    obtain ⟨jG, hjG, hjG_lt_E, hE_reads_G, hdG⟩ :=
      exists_pred_of_depth hwf hjE (d := 4) hdE (by omega)
    obtain ⟨jB, hjB, hjB_lt_G, hG_reads_B, hdB⟩ :=
      exists_pred_of_depth hwf hjG (d := 3) hdG (by omega)
    obtain ⟨jC, hjC, hjC_lt_B, hB_reads_C, hdC⟩ :=
      exists_pred_of_depth hwf hjB (d := 2) hdB (by omega)
    let wG := 1 + C.varCount + jG
    let wB := 1 + C.varCount + jB
    let wC := 1 + C.varCount + jC
    have huseG : C.wireUses wG = 1 := huse1 jG hjG (by omega) (by omega)
    have huseB : C.wireUses wB = 1 := huse1 jB hjB (by omega) (by omega)
    have huseC : C.wireUses wC = 1 := huse1 jC hjC (by omega) (by omega)
    let wFE := if (C.gates[jE]'hjE).lhs = wG then (C.gates[jE]'hjE).rhs else (C.gates[jE]'hjE).lhs
    have hwFE_lt : wFE < 1 + C.varCount + jE := by
      have := hwf.2 jE hjE; dsimp only [wFE]; split_ifs <;> omega
    have hwFE_ne_G : wFE ≠ wG := by
      have hne := (C.optimal_invariants hopt hjE).1
      dsimp only [wFE, wG]
      rcases hE_reads_G with hl | hr
      · simp only [hl, ↓reduceIte]; exact fun h => hne (hl.trans h.symm)
      · by_cases hl : (C.gates[jE]'hjE).lhs = 1 + C.varCount + jG
        · simp only [hl, ↓reduceIte]; exact fun h => hne (hl.trans h.symm)
        · simp only [hl, ↓reduceIte]; exact hl
    -- `wFE` cannot be `wB` or `wC`, since `B` is used solely by `G` (`≠ E`) and `C` solely by `B` (`≠ E`)!
    have hE_ne_B : (C.gates[jE]'hjE).lhs ≠ wB ∧ (C.gates[jE]'hjE).rhs ≠ wB := by
      have hG_uses_B : 1 ≤ (if (C.gates[jG]'hjG).lhs = wB then 1 else 0) +
          (if (C.gates[jG]'hjG).rhs = wB then 1 else 0) := by
        dsimp only [wB]; rcases hG_reads_B with h | h <;> simp [h]
      have hsp : C.gates = C.gates.take jE ++ C.gates[jE]'hjE :: C.gates.drop (jE + 1) := by
        have h1 := List.take_append_drop jE C.gates
        rw [List.drop_eq_getElem_cons hjE] at h1; exact h1.symm
      have hG_in_take : C.gates[jG]'hjG ∈ C.gates.take jE := by
        let tk := C.gates.take jE
        have htk : jG < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
        have h1 : tk[jG]'htk = C.gates[jG]'hjG := List.getElem_take
        rw [← h1]; exact List.getElem_mem htk
      have htake_ge : 1 ≤ (List.map (fun g : F2LinGate => (if g.lhs = wB then 1 else 0) +
          (if g.rhs = wB then 1 else 0)) (C.gates.take jE)).sum :=
        le_trans hG_uses_B (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hG_in_take, rfl⟩))
      dsimp only [F2LinearCircuit.wireUses] at huseB
      rw [hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at huseB
      have hE0 : (if (C.gates[jE]'hjE).lhs = wB then 1 else 0) +
          (if (C.gates[jE]'hjE).rhs = wB then 1 else 0) = 0 := by omega
      constructor <;> intro h <;> (rw [h] at hE0; simp at hE0)
    have hE_ne_C : (C.gates[jE]'hjE).lhs ≠ wC ∧ (C.gates[jE]'hjE).rhs ≠ wC := by
      have hB_uses_C : 1 ≤ (if (C.gates[jB]'hjB).lhs = wC then 1 else 0) +
          (if (C.gates[jB]'hjB).rhs = wC then 1 else 0) := by
        dsimp only [wC]; rcases hB_reads_C with h | h <;> simp [h]
      have hsp : C.gates = C.gates.take jE ++ C.gates[jE]'hjE :: C.gates.drop (jE + 1) := by
        have h1 := List.take_append_drop jE C.gates
        rw [List.drop_eq_getElem_cons hjE] at h1; exact h1.symm
      have hB_in_take : C.gates[jB]'hjB ∈ C.gates.take jE := by
        let tk := C.gates.take jE
        have htk : jB < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
        have h1 : tk[jB]'htk = C.gates[jB]'hjB := List.getElem_take
        rw [← h1]; exact List.getElem_mem htk
      have htake_ge : 1 ≤ (List.map (fun g : F2LinGate => (if g.lhs = wC then 1 else 0) +
          (if g.rhs = wC then 1 else 0)) (C.gates.take jE)).sum :=
        le_trans hB_uses_C (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hB_in_take, rfl⟩))
      dsimp only [F2LinearCircuit.wireUses] at huseC
      rw [hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at huseC
      have hE0 : (if (C.gates[jE]'hjE).lhs = wC then 1 else 0) +
          (if (C.gates[jE]'hjE).rhs = wC then 1 else 0) = 0 := by omega
      constructor <;> intro h <;> (rw [h] at hE0; simp at hE0)
    have hwFE_ne_B : wFE ≠ wB := by dsimp only [wFE]; split_ifs <;> [exact hE_ne_B.2; exact hE_ne_B.1]
    have hwFE_ne_C : wFE ≠ wC := by dsimp only [wFE]; split_ifs <;> [exact hE_ne_C.2; exact hE_ne_C.1]
    have huse_keep : ∀ (D : F2LinearCircuit) (j0 rep0 w0 : Nat) (hj0 : j0 < D.gates.length),
        w0 < 1 + D.varCount + j0 → rep0 ≠ w0 →
        (D.gates[j0]'hj0).lhs ≠ w0 → (D.gates[j0]'hj0).rhs ≠ w0 →
        D.wireUses w0 = 1 →
        (∃ (jU : Nat) (hjU : jU < j0),
          (D.gates[jU]'(Nat.lt_trans hjU hj0)).lhs = w0 ∨
          (D.gates[jU]'(Nat.lt_trans hjU hj0)).rhs = w0) →
        (D.removeGate j0 rep0).wireUses w0 = 1 := by
      intro D j0 rep0 w0 hj0 hw0 hrep0 hl0 hr0 hu1 ⟨jU, hjU, hU_reads⟩
      have hU_contrib : 1 ≤ (if (D.gates[jU]'(Nat.lt_trans hjU hj0)).lhs = w0 then 1 else 0) +
          (if (D.gates[jU]'(Nat.lt_trans hjU hj0)).rhs = w0 then 1 else 0) := by
        rcases hU_reads with h | h <;> simp [h]
      have hU_mem : D.gates[jU]'(Nat.lt_trans hjU hj0) ∈ D.gates.take j0 := by
        let tk := D.gates.take j0
        have htk : jU < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
        have h1 : tk[jU]'htk = D.gates[jU]'(Nat.lt_trans hjU hj0) := List.getElem_take
        rw [← h1]; exact List.getElem_mem htk
      have htake_ge : 1 ≤ (List.map (fun g : F2LinGate => (if g.lhs = w0 then 1 else 0) +
          (if g.rhs = w0 then 1 else 0)) (D.gates.take j0)).sum :=
        le_trans hU_contrib (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hU_mem, rfl⟩))
      have hsp : D.gates = D.gates.take j0 ++ D.gates[j0]'hj0 :: D.gates.drop (j0 + 1) := by
        have h1 := List.take_append_drop j0 D.gates
        rw [List.drop_eq_getElem_cons hj0] at h1; exact h1.symm
      dsimp only [F2LinearCircuit.wireUses] at hu1
      rw [hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hu1
      have htake_eq : (List.map (fun g : F2LinGate => (if g.lhs = w0 then 1 else 0) +
          (if g.rhs = w0 then 1 else 0)) (D.gates.take j0)).sum = 1 := by omega
      have hdrop0 : (List.map (fun g : F2LinGate => (if g.lhs = w0 then 1 else 0) +
          (if g.rhs = w0 then 1 else 0)) (D.gates.drop (j0 + 1))).sum = 0 := by omega
      have hout0 : (Finset.univ.filter fun o : Fin D.outCount => D.outputs o = w0).card = 0 := by
        omega
      let k0 := 1 + D.varCount + j0
      have hsub_ne : ∀ u, u ≠ w0 → substLinWire k0 rep0 u ≠ w0 := by
        intro u hu; dsimp only [substLinWire]
        by_cases h1 : u = k0
        · simp [h1, hrep0]
        · by_cases h2 : u < k0
          · simp [h1, h2, hu]
          · simp [h1, h2]; omega
      have hdrop_map0 : (List.map (fun g : F2LinGate => (if g.lhs = w0 then 1 else 0) +
          (if g.rhs = w0 then 1 else 0))
          ((D.gates.drop (j0 + 1)).map (substLinGate k0 rep0))).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨g', hg', rfl⟩
        rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
        have hle : (if g.lhs = w0 then 1 else 0) + (if g.rhs = w0 then 1 else 0) ≤
            (List.map (fun g1 : F2LinGate => (if g1.lhs = w0 then 1 else 0) +
              (if g1.rhs = w0 then 1 else 0)) (D.gates.drop (j0 + 1))).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
        have hgl : g.lhs ≠ w0 := fun h => by
          rw [h] at hle; simp only [↓reduceIte] at hle; omega
        have hgr : g.rhs ≠ w0 := fun h => by
          rw [h] at hle; simp only [↓reduceIte] at hle; omega
        dsimp only [substLinGate]
        simp [hsub_ne g.lhs hgl, hsub_ne g.rhs hgr]
      have hout_map0 : (Finset.univ.filter fun o : Fin D.outCount =>
          substLinWire k0 rep0 (D.outputs o) = w0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro o _
        have ho_ne : D.outputs o ≠ w0 := fun h => by
          have hpos : 0 < (Finset.univ.filter fun o' : Fin D.outCount => D.outputs o' = w0).card :=
            Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          omega
        exact hsub_ne (D.outputs o) ho_ne
      dsimp only [F2LinearCircuit.wireUses, F2LinearCircuit.removeGate]
      rw [List.map_append, List.sum_append, htake_eq, hdrop_map0, hout_map0]
    let C1 := C.removeGate jE wFE
    have hC1_wf : C1.WellFormed := C.removeGate_wellFormed hwf hjE hwFE_lt
    have hC1_sz : C1.size + 1 = C.size := C.removeGate_size hjE wFE
    have hjG1 : jG < C1.gates.length := by dsimp only [F2LinearCircuit.size] at hC1_sz; omega
    have hC1_G0 : C1.wireUses wG = 0 :=
      wireUses_zero_after_remove_sole_user hjE (by omega) hwFE_ne_G huseG hE_reads_G
    have hC1_B1 : C1.wireUses wB = 1 :=
      huse_keep C jE wFE wB hjE (by omega) hwFE_ne_B hE_ne_B.1 hE_ne_B.2 huseB ⟨jG, hjG_lt_E, hG_reads_B⟩
    have hC1_C1 : C1.wireUses wC = 1 :=
      huse_keep C jE wFE wC hjE (by omega) hwFE_ne_C hE_ne_C.1 hE_ne_C.2 huseC ⟨jB, by omega, hB_reads_C⟩
    have hrem_get : ∀ (D : F2LinearCircuit) (j0 rep0 i0 : Nat) (hi0 : i0 < j0)
        (hj0 : j0 < D.gates.length) (hi' : i0 < (D.removeGate j0 rep0).gates.length),
        (D.removeGate j0 rep0).gates[i0]'hi' = D.gates[i0]'(Nat.lt_trans hi0 hj0) := by
      intro D j0 rep0 i0 hi0 hj0 hi'
      let tk := D.gates.take j0
      have htake_lt : i0 < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
      let gs' := tk ++ (D.gates.drop (j0 + 1)).map (substLinGate (1 + D.varCount + j0) rep0)
      have h1 : gs'[i0]'hi' = tk[i0]'htake_lt := List.getElem_append_left htake_lt
      exact h1.trans List.getElem_take
    have hC1_gG : C1.gates[jG]'hjG1 = C.gates[jG]'hjG := hrem_get C jE wFE jG hjG_lt_E hjE hjG1
    have hC1_gB : C1.gates[jB]'(Nat.lt_trans hjB_lt_G hjG1) = C.gates[jB]'hjB :=
      hrem_get C jE wFE jB (by omega) hjE (Nat.lt_trans hjB_lt_G hjG1)
    let C2 := C1.removeGate jG 0
    have hC2_wf : C2.WellFormed := C1.removeGate_wellFormed hC1_wf hjG1 (by change 0 < 1 + C.varCount + jG; omega)
    have hC2_sz : C2.size + 1 = C1.size := C1.removeGate_size hjG1 0
    have hjB2 : jB < C2.gates.length := by dsimp only [F2LinearCircuit.size] at hC1_sz hC2_sz; omega
    have hC2_B0 : C2.wireUses wB = 0 :=
      wireUses_zero_after_remove_sole_user hjG1 (by change wB < 1 + C.varCount + jG; omega)
        (by dsimp only [wB]; omega) hC1_B1 (hC1_gG.symm ▸ hG_reads_B)
    have hG_ne_C : (C1.gates[jG]'hjG1).lhs ≠ wC ∧ (C1.gates[jG]'hjG1).rhs ≠ wC := by
      rw [hC1_gG]
      have hB_uses_C : 1 ≤ (if (C.gates[jB]'hjB).lhs = wC then 1 else 0) +
          (if (C.gates[jB]'hjB).rhs = wC then 1 else 0) := by
        dsimp only [wC]; rcases hB_reads_C with h | h <;> simp [h]
      have hsp : C.gates = C.gates.take jG ++ C.gates[jG]'hjG :: C.gates.drop (jG + 1) := by
        have h1 := List.take_append_drop jG C.gates
        rw [List.drop_eq_getElem_cons hjG] at h1; exact h1.symm
      have hB_in_take : C.gates[jB]'hjB ∈ C.gates.take jG := by
        let tk := C.gates.take jG
        have htk : jB < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
        have h1 : tk[jB]'htk = C.gates[jB]'hjB := List.getElem_take
        rw [← h1]; exact List.getElem_mem htk
      have htake_ge : 1 ≤ (List.map (fun g : F2LinGate => (if g.lhs = wC then 1 else 0) +
          (if g.rhs = wC then 1 else 0)) (C.gates.take jG)).sum :=
        le_trans hB_uses_C (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hB_in_take, rfl⟩))
      dsimp only [F2LinearCircuit.wireUses] at huseC
      rw [hsp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at huseC
      have hG0 : (if (C.gates[jG]'hjG).lhs = wC then 1 else 0) +
          (if (C.gates[jG]'hjG).rhs = wC then 1 else 0) = 0 := by omega
      constructor <;> intro h <;> (rw [h] at hG0; simp at hG0)
    have hC2_C1 : C2.wireUses wC = 1 :=
      huse_keep C1 jG 0 wC hjG1 (by change wC < 1 + C.varCount + jG; omega)
        (by dsimp only [wC]; omega) hG_ne_C.1 hG_ne_C.2 hC1_C1
        ⟨jB, hjB_lt_G, hC1_gB.symm ▸ hB_reads_C⟩
    have hC2_gB : C2.gates[jB]'hjB2 = C.gates[jB]'hjB :=
      (hrem_get C1 jG 0 jB hjB_lt_G hjG1 hjB2).trans hC1_gB
    let C3 := C2.removeGate jB 0
    have hC3_wf : C3.WellFormed := C2.removeGate_wellFormed hC2_wf hjB2 (by change 0 < 1 + C.varCount + jB; omega)
    have hC3_sz : C3.size + 1 = C2.size := C2.removeGate_size hjB2 0
    have hjC3 : jC < C3.gates.length := by
      dsimp only [F2LinearCircuit.size] at hC1_sz hC2_sz hC3_sz; omega
    have hC3_C0 : C3.wireUses wC = 0 :=
      wireUses_zero_after_remove_sole_user hjB2 (by change wC < 1 + C.varCount + jB; omega)
        (by dsimp only [wC]; omega) hC2_C1 (hC2_gB.symm ▸ hB_reads_C)
    let C4 := C3.removeGate jC 0
    have hC4_wf : C4.WellFormed := C3.removeGate_wellFormed hC3_wf hjC3 (by change 0 < 1 + C.varCount + jC; omega)
    have hC4_sz : C4.size + 1 = C3.size := C3.removeGate_size hjC3 0
    refine ⟨wG, C4, rfl, rfl, by omega, by dsimp only [wG]; omega, hC4_wf, by omega, fun x hxG o => ?_⟩
    have heqE : C.evalWire x (1 + C.varCount + jE) = C.evalWire x wFE := by
      rw [C.evalWire_gate hwf x hjE]
      dsimp only [wFE, wG] at hxG ⊢
      rcases hE_reads_G with hl | hr
      · simp only [hl, ↓reduceIte]; rw [hxG, zero_add]
      · by_cases hl : (C.gates[jE]'hjE).lhs = 1 + C.varCount + jG
        · simp only [hl, ↓reduceIte]; rw [hxG, zero_add]
        · simp only [hl, ↓reduceIte]; rw [hr, hxG, add_zero]
    have h1 := (C.removeGate_evalWire_of_eq hjE hwFE_lt x heqE).2.2
    have h2 := (C1.dropUnusedGate_eval hjG1 hC1_G0 x).2
    have h3 := (C2.dropUnusedGate_eval hjB2 hC2_B0 x).2
    have h4 := (C3.dropUnusedGate_eval hjC3 hC3_C0 x).2
    exact congrFun (h4.trans (h3.trans (h2.trans h1))) o

/-- **`𝔽₂` Kernel-Inclusion → Rank-1 Outer Product Lemma:**
If `g : Fin n → ZMod 2` and `M, M' : Matrix (Fin m) (Fin n) (ZMod 2)` satisfy
`∑ i, g i * x i = 0 → M.mulVec x = M'.mulVec x` for all `x`, then there exists
`t : Fin m → ZMod 2` such that `M + M' = outerProd t g`. -/
theorem kernel_sub_imp_outerProd {m n : Nat}
    (M M' : Matrix (Fin m) (Fin n) (ZMod 2)) (g : Fin n → ZMod 2)
    (hker : ∀ x : Fin n → ZMod 2, (∑ i : Fin n, g i * x i) = 0 → M.mulVec x = M'.mulVec x) :
    ∃ t : Fin m → ZMod 2, M + M' = outerProd t g := by
  by_cases hg0 : ∀ i : Fin n, g i = 0
  · refine ⟨0, ?_⟩
    ext o j
    have hzero : (∑ i : Fin n, g i * (if i = j then (1 : ZMod 2) else 0)) = 0 := by
      simp [hg0]
    have heq := congrFun (hker (fun i => if i = j then 1 else 0) hzero) o
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at heq
    simp only [Matrix.add_apply, outerProd, Matrix.of_apply, Pi.zero_apply, zero_mul]
    exact (zmod2_eq_iff_add_eq_zero _ _).mp heq
  · push Not at hg0
    obtain ⟨i0, hi0_ne⟩ := hg0
    have hi0 : g i0 = 1 := (zmod2_ne_zero_iff (g i0)).mp hi0_ne
    let t : Fin m → ZMod 2 := fun o => M o i0 + M' o i0
    refine ⟨t, ?_⟩
    ext o j
    let x : Fin n → ZMod 2 := fun i =>
      (if i = j then (1 : ZMod 2) else 0) + g j * (if i = i0 then (1 : ZMod 2) else 0)
    have hgx : (∑ i : Fin n, g i * x i) = 0 := by
      dsimp only [x]
      rw [Finset.sum_congr rfl fun i _ => mul_add (g i) _ _, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, g i * if i = j then (1 : ZMod 2) else 0) = g j := by
        simp [mul_ite]
      have h2 : (∑ i : Fin n, g i * (g j * if i = i0 then (1 : ZMod 2) else 0)) =
          g i0 * g j := by
        simp [mul_ite]
      rw [h1, h2, hi0, one_mul, zmod2_add_self]
    have heq := congrFun (hker x hgx) o
    have hrow : ∀ (R : Matrix (Fin m) (Fin n) (ZMod 2)),
        R.mulVec x o = R o j + R o i0 * g j := by
      intro R
      dsimp only [Matrix.mulVec, dotProduct, x]
      rw [Finset.sum_congr rfl fun i _ => mul_add (R o i) _ _, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, R o i * if i = j then (1 : ZMod 2) else 0) = R o j := by
        simp [mul_ite]
      have h2 : (∑ i : Fin n, R o i * (g j * if i = i0 then (1 : ZMod 2) else 0)) =
          R o i0 * g j := by
        simp [mul_ite]
      rw [h1, h2]
    rw [hrow M, hrow M'] at heq
    have hsum : (M o j + M o i0 * g j) + (M' o j + M' o i0 * g j) = 0 :=
      (zmod2_eq_iff_add_eq_zero _ _).mp heq
    have hrearr : M o j + M' o j = (M o i0 + M' o i0) * g j := by
      rw [zmod2_eq_iff_add_eq_zero]
      have hring : (M o j + M' o j) + (M o i0 + M' o i0) * g j =
          (M o j + M o i0 * g j) + (M' o j + M' o i0 * g j) := by ring
      rw [hring, hsum]
    simpa only [Matrix.add_apply, outerProd, Matrix.of_apply, t] using hrearr

/-- Adding a rank-1 outer product `outerProd t g` extends a factorization `C * D` by one column/row. -/
private theorem factor_add_outerProd {m n r : Nat}
    (C_mat : Matrix (Fin m) (Fin r) (ZMod 2)) (D_mat : Matrix (Fin r) (Fin n) (ZMod 2))
    (t : Fin m → ZMod 2) (g : Fin n → ZMod 2) :
    let C' : Matrix (Fin m) (Fin (r + 1)) (ZMod 2) :=
      Matrix.of fun o k => if hk : k.val < r then C_mat o ⟨k.val, hk⟩ else t o
    let D' : Matrix (Fin (r + 1)) (Fin n) (ZMod 2) :=
      Matrix.of fun k j => if hk : k.val < r then D_mat ⟨k.val, hk⟩ j else g j
    C_mat * D_mat + outerProd t g = C' * D' := by
  intro C' D'
  ext o j
  simp only [Matrix.add_apply, Matrix.mul_apply, outerProd, Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [C', D', k.isLt]
  · simp [C', D']

/-- Restrict an `F2LinearCircuit` to a subset of output indices specified by `keep : Fin m' → Fin C.outCount`. -/
private def restrictOutputs (C : F2LinearCircuit) {m' : Nat} (keep : Fin m' → Fin C.outCount) :
    F2LinearCircuit :=
  { varCount := C.varCount
    outCount := m'
    gates := C.gates
    outputs := fun o => C.outputs (keep o) }

/-- **Unified `Theorem 1.2` & `Remark 4.3` (GKW '21, §4.1):**
Every `m × n` binary matrix `M` computable by a well-formed `F2LinearCircuit` of size `s` admits a
decomposition `M = A + C · D` where `A ∈ 𝔽₂^{m × n}` is `16`-row-sparse, `r ≤ s / 4`,
`C ∈ 𝔽₂^{m × r}`, and `D ∈ 𝔽₂^{r × n}` is **also `16`-row-sparse**. -/
theorem gkw21_thm_1_2_and_remark_4_3 :
    ∀ (s m n : Nat) (C : F2LinearCircuit),
      C.WellFormed → ∀ (hvc : C.varCount = n) (hoc : C.outCount = m), C.size ≤ s →
      ∃ (r : Nat) (A : Matrix (Fin m) (Fin n) (ZMod 2))
        (C_mat : Matrix (Fin m) (Fin r) (ZMod 2))
        (D_mat : Matrix (Fin r) (Fin n) (ZMod 2)),
        r ≤ s / 4 ∧ RowSparse A 16 ∧ RowSparse D_mat 16 ∧
        (∀ (x : Fin n → ZMod 2) (o : Fin m),
          C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ =
            (A + C_mat * D_mat).mulVec x o) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
          intro n C hwf hvc hoc hsz
          obtain ⟨C0, hvc0, hoc0, hopt, hsz0, heval0⟩ := exists_optimal_linear_circuit C hwf
          have hvc0_n : C0.varCount = n := hvc0.trans hvc
          have hoc0_m : C0.outCount = m := hoc0.trans hoc
          have hsz0_s : C0.size ≤ s := le_trans hsz0 hsz
          let M : Matrix (Fin m) (Fin n) (ZMod 2) :=
            Matrix.of fun o i =>
              C0.wireVec (C0.outputs ⟨o.val, hoc0_m.symm ▸ o.isLt⟩) ⟨i.val, hvc0_n.symm ▸ i.isLt⟩
          have hM_eval : ∀ (x : Fin n → ZMod 2) (o : Fin m),
              C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ = M.mulVec x o := by
            intro x o
            rw [← heval0 (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩]
            dsimp only [F2LinearCircuit.eval]
            rw [C0.evalWire_eq_dot hopt.1 _ _ (hopt.1.1 _)]
            dsimp only [M, Matrix.mulVec, dotProduct]
            refine Fintype.sum_equiv (finCongr hvc0_n) _ _ fun i => ?_
            dsimp only [finCongr, Equiv.coe_fn_mk, Fin.cast]; rfl
          by_cases hsmall : C0.size < 16
          · refine ⟨0, M, Matrix.of fun _ k => Fin.elim0 k, Matrix.of fun k _ => Fin.elim0 k,
              Nat.zero_le _, ?_, fun k => Fin.elim0 k, fun x o => ?_⟩
            · intro o
              have hw := C0.vecWeight_wireVec_le_size_add_one hopt.1
                (hopt.1.1 ⟨o.val, hoc0_m.symm ▸ o.isLt⟩)
              have hweq : vecWeight (M o) =
                  vecWeight (C0.wireVec (C0.outputs ⟨o.val, hoc0_m.symm ▸ o.isLt⟩)) := by
                dsimp only [vecWeight]
                refine Finset.card_bij (fun i _ => (⟨i.val, hvc0_n.symm ▸ i.isLt⟩ : Fin C0.varCount))
                  ?_ ?_ ?_
                · intro i hi
                  rw [Finset.mem_filter] at hi ⊢
                  exact ⟨Finset.mem_univ _, hi.2⟩
                · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro b hb
                  rw [Finset.mem_filter] at hb
                  refine ⟨⟨b.val, hvc0_n ▸ b.isLt⟩, ?_, Fin.ext rfl⟩
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, hb.2⟩
              omega
            · have hmul0 : (Matrix.of (fun (_ : Fin m) (k : Fin 0) => Fin.elim0 k) *
                  Matrix.of (fun (k : Fin 0) (_ : Fin n) => Fin.elim0 k)) =
                  (0 : Matrix (Fin m) (Fin n) (ZMod 2)) := by
                ext o j; simp [Matrix.mul_apply]
              rw [hmul0, add_zero]
              exact hM_eval x o
          · by_cases hshallow : ∃ o0 : Fin C0.outCount, C0.wireDepth (C0.outputs o0) ≤ 4
            · obtain ⟨o0, ho0_le4⟩ := hshallow
              have ho0_lt : o0.val < m := hoc0_m ▸ o0.isLt
              have hm_pos : 1 ≤ m := by omega
              let dropIdx : Fin (m - 1) → Fin C0.outCount := fun k =>
                ⟨if k.val < o0.val then k.val else k.val + 1, by have := k.isLt; split_ifs <;> omega⟩
              let Csub := restrictOutputs C0 dropIdx
              have hCsub_wf : Csub.WellFormed := ⟨fun k => hopt.1.1 (dropIdx k), hopt.1.2⟩
              obtain ⟨r, Asub, Csub_m, Dsub_m, hr_le, hAsub_sp, hDsub_sp, hsub_ev⟩ :=
                ihm (m - 1) (by omega) n Csub hCsub_wf hvc0_n rfl hsz0_s
              let Afull : Matrix (Fin m) (Fin n) (ZMod 2) :=
                Matrix.of fun o i =>
                  if ho : o.val = o0.val then M o i
                  else Asub ⟨if o.val < o0.val then o.val else o.val - 1,
                    by have := o.isLt; split_ifs <;> omega⟩ i
              let Cfull : Matrix (Fin m) (Fin r) (ZMod 2) :=
                Matrix.of fun o k =>
                  if ho : o.val = o0.val then 0
                  else Csub_m ⟨if o.val < o0.val then o.val else o.val - 1,
                    by have := o.isLt; split_ifs <;> omega⟩ k
              refine ⟨r, Afull, Cfull, Dsub_m, hr_le, ?_, hDsub_sp, fun x o => ?_⟩
              · intro o
                by_cases ho : o.val = o0.val
                · have hrow : Afull o = M o := by
                    funext i; simp [Afull, ho]
                  rw [hrow]
                  have hw := C0.vecWeight_wireVec_le_16_of_depth_le_4 hopt.1
                    (hopt.1.1 o0) ho0_le4
                  have hweq : vecWeight (M o) = vecWeight (C0.wireVec (C0.outputs o0)) := by
                    have ho_fin : (⟨o.val, hoc0_m.symm ▸ o.isLt⟩ : Fin C0.outCount) = o0 :=
                      Fin.ext ho
                    dsimp only [vecWeight]
                    refine Finset.card_bij (fun i _ => (⟨i.val, hvc0_n.symm ▸ i.isLt⟩ : Fin C0.varCount))
                      ?_ ?_ ?_
                    · intro i hi
                      rw [Finset.mem_filter] at hi ⊢
                      have h2 := hi.2
                      dsimp only [M, Matrix.of_apply] at h2
                      rw [ho_fin] at h2
                      exact ⟨Finset.mem_univ _, h2⟩
                    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                    · intro b hb
                      rw [Finset.mem_filter] at hb
                      refine ⟨⟨b.val, hvc0_n ▸ b.isLt⟩, ?_, Fin.ext rfl⟩
                      rw [Finset.mem_filter]
                      refine ⟨Finset.mem_univ _, ?_⟩
                      dsimp only [M, Matrix.of_apply]
                      rw [ho_fin]; exact hb.2
                  omega
                · have hrow : Afull o =
                      Asub ⟨if o.val < o0.val then o.val else o.val - 1,
                        by have := o.isLt; split_ifs <;> omega⟩ := by
                    funext i; simp [Afull, ho]
                  rw [hrow]; exact hAsub_sp _
              · by_cases ho : o.val = o0.val
                · rw [hM_eval x o]
                  dsimp only [Matrix.mulVec, dotProduct]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hC0row : (Cfull * Dsub_m) o i = 0 := by
                    simp [Matrix.mul_apply, Cfull, ho]
                  simp [Matrix.add_apply, Afull, ho, hC0row]
                · let o' : Fin (m - 1) :=
                    ⟨if o.val < o0.val then o.val else o.val - 1,
                      by have := o.isLt; split_ifs <;> omega⟩
                  have hdrop_eq : dropIdx o' = ⟨o.val, hoc0_m.symm ▸ o.isLt⟩ := by
                    apply Fin.ext
                    dsimp only [dropIdx, o']
                    split_ifs <;> omega
                  have h1 := hsub_ev x o'
                  have h2 : Csub.eval (fun i => x ⟨i.val, hvc0_n ▸ i.isLt⟩) ⟨o'.val, o'.isLt⟩ =
                      C.eval (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩ := by
                    rw [← heval0 (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩]
                    dsimp only [Csub, restrictOutputs, F2LinearCircuit.eval]
                    have ho'_eq : (⟨o'.val, o'.isLt⟩ : Fin (m - 1)) = o' := Fin.ext rfl
                    rw [ho'_eq, hdrop_eq]
                    rfl
                  rw [← h2, h1]
                  dsimp only [Matrix.mulVec, dotProduct]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  congr 1
                  simp only [Matrix.add_apply, Matrix.mul_apply, Afull, Cfull, Matrix.of_apply,
                    ho, ↓reduceDIte]
                  rfl
            · push Not at hshallow
              have hdeep : ∀ o : Fin C0.outCount, 5 ≤ C0.wireDepth (C0.outputs o) := fun o =>
                by have := hshallow o; omega
              obtain ⟨wG, C', hC'vc, hC'oc, hwG_lt, hdG_le4, hC'wf, hC'sz, hC'eq⟩ :=
                gkw21_claim_4_1 hopt (by omega) hdeep
              have hC'vc_n : C'.varCount = n := hC'vc.trans hvc0_n
              have hC'oc_m : C'.outCount = m := hC'oc.trans hoc0_m
              have hs_ge4 : 4 ≤ s := by omega
              have hC'sz_lt : C'.size ≤ s - 4 := by omega
              obtain ⟨r', A', C_mat', D_mat', hr'_le, hA'_sp, hD'_sp, hC'_ev⟩ :=
                ihs (s - 4) (by omega) m n C' hC'wf hC'vc_n hC'oc_m hC'sz_lt
              let M' : Matrix (Fin m) (Fin n) (ZMod 2) := A' + C_mat' * D_mat'
              let g : Fin n → ZMod 2 := fun i => C0.wireVec wG ⟨i.val, hvc0_n.symm ▸ i.isLt⟩
              have hg_sp : vecWeight g ≤ 16 := by
                have hw := C0.vecWeight_wireVec_le_16_of_depth_le_4 hopt.1 hwG_lt hdG_le4
                have hweq : vecWeight g = vecWeight (C0.wireVec wG) := by
                  dsimp only [vecWeight]
                  refine Finset.card_bij (fun i _ => (⟨i.val, hvc0_n.symm ▸ i.isLt⟩ : Fin C0.varCount))
                    ?_ ?_ ?_
                  · intro i hi
                    rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
                  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro b hb
                    rw [Finset.mem_filter] at hb
                    refine ⟨⟨b.val, hvc0_n ▸ b.isLt⟩, ?_, Fin.ext rfl⟩
                    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hb.2⟩
                omega
              have hker : ∀ x : Fin n → ZMod 2, (∑ i : Fin n, g i * x i) = 0 →
                  M.mulVec x = M'.mulVec x := by
                intro x hgx
                let x0 : Fin C0.varCount → ZMod 2 := fun i => x ⟨i.val, hvc0_n ▸ i.isLt⟩
                have hxG0 : C0.evalWire x0 wG = 0 := by
                  rw [C0.evalWire_eq_dot hopt.1 x0 wG hwG_lt, ← hgx]
                  refine Fintype.sum_equiv (finCongr hvc0_n) _ _ fun i => ?_
                  dsimp only [g, x0, finCongr, Equiv.coe_fn_mk, Fin.cast]
                have hC'x := hC'eq x0 hxG0
                funext o
                have hL : M.mulVec x o = C0.eval x0 ⟨o.val, hoc0_m.symm ▸ o.isLt⟩ := by
                  rw [← hM_eval x o, ← heval0 (fun i => x ⟨i.val, hvc ▸ i.isLt⟩) ⟨o.val, hoc.symm ▸ o.isLt⟩]
                have hR : M'.mulVec x o =
                    C'.eval (fun i => x ⟨i.val, hC'vc_n ▸ i.isLt⟩) ⟨o.val, hC'oc_m.symm ▸ o.isLt⟩ :=
                  (hC'_ev x o).symm
                rw [hL, hR]
                exact (hC'x ⟨o.val, hoc0_m.symm ▸ o.isLt⟩).symm
              obtain ⟨t, hMM'⟩ := kernel_sub_imp_outerProd M M' g hker
              have hM_eq : M = A' + (C_mat' * D_mat' + outerProd t g) := by
                have h1 : M = M' + outerProd t g := by
                  have h2 := congrArg (fun X => X + M') hMM'
                  have hcancel : (M + M') + M' = M := by
                    ext o j; simp [add_assoc]
                  rw [hcancel] at h2
                  rw [h2, add_comm]
                rw [h1]; dsimp only [M']; rw [add_assoc]
              let C_new : Matrix (Fin m) (Fin (r' + 1)) (ZMod 2) :=
                Matrix.of fun o k => if hk : k.val < r' then C_mat' o ⟨k.val, hk⟩ else t o
              let D_new : Matrix (Fin (r' + 1)) (Fin n) (ZMod 2) :=
                Matrix.of fun k j => if hk : k.val < r' then D_mat' ⟨k.val, hk⟩ j else g j
              have hfac : C_mat' * D_mat' + outerProd t g = C_new * D_new :=
                factor_add_outerProd C_mat' D_mat' t g
              refine ⟨r' + 1, A', C_new, D_new, by omega, hA'_sp, ?_, fun x o => ?_⟩
              · intro k
                by_cases hk : k.val < r'
                · have hrow : D_new k = D_mat' ⟨k.val, hk⟩ := by
                    funext j; simp [D_new, hk]
                  rw [hrow]; exact hD'_sp _
                · have hrow : D_new k = g := by
                    funext j; simp [D_new, hk]
                  rw [hrow]; exact hg_sp
              · rw [hM_eval x o, hM_eq, hfac]

/-- Helper: `Matrix.rank (C_mat * D_mat) ≤ r` for `C_mat : Matrix (Fin m) (Fin r) (ZMod 2)` and
`D_mat : Matrix (Fin r) (Fin n) (ZMod 2)`. -/
theorem matrix_rank_mul_le {m n r : Nat}
    (C_mat : Matrix (Fin m) (Fin r) (ZMod 2)) (D_mat : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Matrix.rank (C_mat * D_mat) ≤ r :=
  le_trans (Matrix.rank_mul_le_left C_mat D_mat) (Matrix.rank_le_width C_mat)

/-- **`Theorem 1.2` (GKW '21, §4.1):**
For every matrix `M ∈ 𝔽₂^{m × n}` computed by a well-formed `F2LinearCircuit` of size `s`,
its `𝔽₂` row rigidity satisfies `R_M(⌊s / 4⌋) ≤ 16`. -/
theorem gkw21_theorem_1_2 {m n s : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : F2LinearCircuit) (hwf : C.WellFormed) (hvc : C.varCount = n) (hoc : C.outCount = m)
    (hsz : C.size ≤ s) (hcomp : ComputesMatrixExact C hvc hoc M) :
    RowRigidityLe M (s / 4) 16 := by
  obtain ⟨r, A, C_mat, D_mat, hr, hAsp, _, hev⟩ :=
    gkw21_thm_1_2_and_remark_4_3 s m n C hwf hvc hoc hsz
  have hM_eq : M = A + C_mat * D_mat := by
    ext o j
    have h1 := hev (fun i => if i = j then 1 else 0) o
    have h2 := hcomp (fun i => if i = j then 1 else 0) o
    have heq := h2.symm.trans h1
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heq
    exact heq
  refine ⟨A, hAsp, ?_⟩
  have hsum : M + A = C_mat * D_mat := by
    rw [hM_eq]
    ext o j
    simp only [Matrix.add_apply]
    rw [add_comm (A o j), add_assoc, zmod2_add_self, add_zero]
  rw [hsum]
  exact le_trans (matrix_rank_mul_le C_mat D_mat) hr

/-- **`Remark 4.3` (GKW '21, §4.1 — Outer Dimension `≤ m + ⌊s / 4⌋`):**
Every matrix `M ∈ 𝔽₂^{m × n}` of linear circuit size `≤ s` has its row space contained in the
`𝔽₂`-span of at most `m + ⌊s / 4⌋` vectors of Hamming weight at most `16`. -/
theorem gkw21_remark_4_3_outer_dimension {m n s : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : F2LinearCircuit) (hwf : C.WellFormed) (hvc : C.varCount = n) (hoc : C.outCount = m)
    (hsz : C.size ≤ s) (hcomp : ComputesMatrixExact C hvc hoc M) :
    ∃ (k : Nat) (V : Fin k → (Fin n → ZMod 2)),
      k ≤ m + s / 4 ∧
      (∀ t : Fin k, vecWeight (V t) ≤ 16) ∧
      ∀ o : Fin m, M o ∈ Submodule.span (ZMod 2) (Set.range V) := by
  obtain ⟨r, A, C_mat, D_mat, hr, hAsp, hDsp, hev⟩ :=
    gkw21_thm_1_2_and_remark_4_3 s m n C hwf hvc hoc hsz
  have hM_eq : M = A + C_mat * D_mat := by
    ext o j
    have heq := (hcomp (fun i => if i = j then 1 else 0) o).symm.trans
      (hev (fun i => if i = j then 1 else 0) o)
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heq
    exact heq
  let V : Fin (m + r) → (Fin n → ZMod 2) := fun t =>
    if ht : t.val < m then A ⟨t.val, ht⟩ else D_mat ⟨t.val - m, by omega⟩
  refine ⟨m + r, V, by omega, ?_, ?_⟩
  · intro t
    dsimp only [V]
    split_ifs with ht
    · exact hAsp _
    · exact hDsp _
  · intro o
    have hrow : M o = A o + ∑ q : Fin r, C_mat o q • D_mat q := by
      funext j
      rw [hM_eq]
      simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_apply]
    rw [hrow]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨⟨o.val, by omega⟩, by simp [V, o.isLt]⟩
    · exact Submodule.subset_span ⟨⟨m + q.val, by omega⟩, by
        have hnot : ¬ (m + q.val < m) := by omega
        simp [V, hnot]⟩

/-! ## Section 4: Parametric Exact Finite `Lemma 5.6` (`2^{rank(A ⊕ B)} ≥ C(a, ⌊k / 2⌋)`) -/

/-- Systematic binary linear code minimum distance predicate: the generator matrix `[I_n; A]`
(`A ∈ 𝔽₂^{(m - n) × n}`) maps every nonzero `x ∈ 𝔽₂^n` to a codeword `(x, A x)` of Hamming
weight at least `d`. -/
def SystematicCodeMinDist {m n : Nat} (A : Matrix (Fin (m - n)) (Fin n) (ZMod 2)) (d : Nat) : Prop :=
  ∀ x : Fin n → ZMod 2, x ≠ 0 → d ≤ vecWeight x + vecWeight (A.mulVec x)

/-- Column Hamming weight of column `j` of a binary matrix `B`. -/
def colWeight {r n : Nat} (B : Matrix (Fin r) (Fin n) (ZMod 2)) (j : Fin n) : Nat :=
  (Finset.univ.filter fun i : Fin r => B i j ≠ 0).card

/-- Double-counting total nonzeros: `∑_j colWeight B j = ∑_i vecWeight (B i)`. -/
theorem sum_colWeight_eq_sum_rowWeight {r n : Nat} (B : Matrix (Fin r) (Fin n) (ZMod 2)) :
    ∑ j : Fin n, colWeight B j = ∑ i : Fin r, vecWeight (B i) := by
  dsimp only [colWeight, vecWeight]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- A `16`-row-sparse `r × n` matrix has total nonzero sum at most `16 * r`. -/
theorem sum_colWeight_le_of_rowSparse {r n s : Nat} (B : Matrix (Fin r) (Fin n) (ZMod 2))
    (hsp : RowSparse B s) :
    ∑ j : Fin n, colWeight B j ≤ s * r := by
  rw [sum_colWeight_eq_sum_rowWeight]
  calc
    ∑ i : Fin r, vecWeight (B i) ≤ ∑ _i : Fin r, s := Finset.sum_le_sum fun i _ => hsp i
    _ = r * s := by simp
    _ = s * r := Nat.mul_comm _ _

/-- **Sparsest-`a`-Columns Markov Selection Lemma:**
For any `f : Fin n → Nat` with `∑ j, f j ≤ T` and any `1 ≤ a ≤ n`, there exists a subset
`S ⊆ Fin n` of cardinality `a` such that every `j ∈ S` satisfies `(n - a + 1) * f j ≤ T`. -/
theorem exists_sparse_subset_markov {n a T : Nat} (f : Fin n → Nat)
    (hsum : ∑ j : Fin n, f j ≤ T) (_ha1 : 1 ≤ a) (han : a ≤ n) :
    ∃ S : Finset (Fin n), S.card = a ∧ ∀ j ∈ S, (n - a + 1) * f j ≤ T := by
  let M : Finset (Fin n) := Finset.univ.filter fun j : Fin n => (n - a + 1) * f j ≤ T
  have hM_ge : a ≤ M.card := by
    by_contra hlt
    let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n => ¬ ((n - a + 1) * f j ≤ T)
    have hsplit : M.card + B.card = n := by
      have hdisj : Disjoint M B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : M ∪ B = Finset.univ := by
        ext j; simp only [M, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, em]
      rw [hun, Finset.card_fin]
    have hB_ge : n - a + 1 ≤ B.card := by omega
    have h1 : (n - a + 1) * (T + 1) ≤ ∑ j ∈ B, (n - a + 1) * f j := by
      calc
        (n - a + 1) * (T + 1) ≤ B.card * (T + 1) := Nat.mul_le_mul_right _ hB_ge
        _ = ∑ _j ∈ B, (T + 1) := by simp
        _ ≤ ∑ j ∈ B, (n - a + 1) * f j := Finset.sum_le_sum fun j hj => by
            have := (Finset.mem_filter.mp hj).2; omega
    have h2 : ∑ j ∈ B, (n - a + 1) * f j ≤ (n - a + 1) * T := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _
        (le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) hsum)
    have hpos : 0 < n - a + 1 := by omega
    have : T + 1 ≤ T := Nat.le_of_mul_le_mul_left (le_trans h1 h2) hpos
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hM_ge
  exact ⟨S, hScard, fun j hj => (Finset.mem_filter.mp (hSsub hj)).2⟩

/-- Weight bound on `B.mulVec x`: `vecWeight (B.mulVec x) ≤ ∑ j with x j ≠ 0, colWeight B j`. -/
theorem vecWeight_mulVec_le_sum_colWeight {r n : Nat}
    (B : Matrix (Fin r) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    vecWeight (B.mulVec x) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0), colWeight B j := by
  -- Express `B.mulVec x` as the sum of columns `j` with `x j ≠ 0`.
  have hcol : B.mulVec x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0), (fun i : Fin r => B i j) := by
    funext i
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_apply, ← Finset.sum_filter_ne_zero]
    have hfilt : (Finset.univ.filter fun j : Fin n => B i j * x j ≠ 0) ⊆
        (Finset.univ.filter fun j : Fin n => x j ≠ 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro hx0; exact hj (by simp [hx0])
    rw [Finset.sum_subset hfilt]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hx1 : x j = 1 := (zmod2_ne_zero_iff (x j)).mp hj
      rw [hx1, mul_one]
    · intro j hj hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj hnot
      exact hnot
  rw [hcol]
  -- Induct on the finset of active columns using `vecWeight_add_le`.
  have haux : ∀ (S : Finset (Fin n)),
      vecWeight (∑ j ∈ S, (fun i : Fin r => B i j)) ≤ ∑ j ∈ S, colWeight B j := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (vecWeight_add_le _ _) (Nat.add_le_add_left ih _)
  exact haux _

-- Local `Fact (Nat.Prime 2)` instance for `ZMod 2` linear-algebra rank theorems.
private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Cardinality of the range of `M.mulVecLin` over `ZMod 2` equals `2 ^ Matrix.rank M`. -/
theorem card_range_mulVecLin_eq_two_pow_rank {r n : Nat}
    (M : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Nat.card (LinearMap.range M.mulVecLin) = 2 ^ Matrix.rank M := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range M.mulVecLin)
  have hz2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card 2]
  rw [hz2] at h
  simpa [Matrix.rank] using h

/-- **Parametric Exact Finite `Lemma 5.6` (GKW '21, §5.3):**
Let `A ∈ 𝔽₂^{(m - n) × n}` be the parity part of a systematic `(m, n, d)` linear code `[I_n; A]`,
and let `B ∈ 𝔽₂^{(m - n) × n}` be `16`-row-sparse (`nnz(B) ≤ 16 (m - n)`). For any `1 ≤ a ≤ n`
and `k ≥ 1` with `k * (1 + (16 * (m - n)) / (n - a + 1)) < d`:
`Nat.choose a (k / 2) ≤ 2 ^ Matrix.rank (A + B)`. -/
theorem gkw21_lemma_5_6_parametric {m n d a k : Nat}
    (A B : Matrix (Fin (m - n)) (Fin n) (ZMod 2))
    (hcode : SystematicCodeMinDist A d)
    (hBsp : RowSparse B 16)
    (ha1 : 1 ≤ a) (han : a ≤ n)
    (hk : k * (1 + (16 * (m - n)) / (n - a + 1)) < d) :
    Nat.choose a (k / 2) ≤ 2 ^ Matrix.rank (A + B) := by
  let wMax := (16 * (m - n)) / (n - a + 1)
  obtain ⟨S, hScard, hSbound⟩ :=
    exists_sparse_subset_markov (colWeight B) (sum_colWeight_le_of_rowSparse B hBsp) ha1 han
  have hcol_le : ∀ j ∈ S, colWeight B j ≤ wMax := by
    intro j hj
    have hmul := hSbound j hj
    exact (Nat.le_div_iff_mul_le (by omega : 0 < n - a + 1)).mpr (by rw [Nat.mul_comm]; exact hmul)
  -- Non-vanishing on all nonzero `x` supported in `S` with `vecWeight x ≤ k`.
  have hnonvanish : ∀ x : Fin n → ZMod 2,
      (∀ j, x j ≠ 0 → j ∈ S) → x ≠ 0 → vecWeight x ≤ k → (A + B).mulVec x ≠ 0 := by
    intro x hsupp hxne hwt
    have hd_le := hcode x hxne
    have hB_le : vecWeight (B.mulVec x) ≤ vecWeight x * wMax := by
      calc
        vecWeight (B.mulVec x)
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0), colWeight B j :=
              vecWeight_mulVec_le_sum_colWeight B x
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0), wMax :=
              Finset.sum_le_sum fun j hj => hcol_le j (hsupp j (Finset.mem_filter.mp hj).2)
        _ = vecWeight x * wMax := by simp [vecWeight]
    have htri : vecWeight (A.mulVec x) ≤ vecWeight ((A + B).mulVec x) + vecWeight (B.mulVec x) := by
      have := vecWeight_sub_le_add (A.mulVec x) (B.mulVec x)
      rwa [← Matrix.add_mulVec] at this
    have hpos : 0 < vecWeight ((A + B).mulVec x) := by
      have hmul : vecWeight x * (1 + wMax) ≤ k * (1 + wMax) :=
        Nat.mul_le_mul_right _ hwt
      have h1 : vecWeight x + vecWeight x * wMax = vecWeight x * (1 + wMax) := by ring
      have hkw : k * (1 + wMax) < d := hk
      omega
    intro h0
    rw [h0, vecWeight_zero] at hpos
    omega
  -- Map every `(k / 2)`-subset `T ⊆ S` to `(A + B).mulVec (indicator T)` inside `range((A+B).mulVecLin)`.
  let indVec : Finset (Fin n) → (Fin n → ZMod 2) := fun T j => if j ∈ T then 1 else 0
  have hind_wt : ∀ T : Finset (Fin n), vecWeight (indVec T) = T.card := by
    intro T
    dsimp only [vecWeight, indVec]
    have hfilt : (Finset.univ.filter fun j : Fin n => (if j ∈ T then (1 : ZMod 2) else 0) ≠ 0) = T := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ T <;> simp [hj]
    rw [hfilt]
  let fMap : {T : Finset (Fin n) // T ∈ S.powersetCard (k / 2)} →
      LinearMap.range (A + B).mulVecLin :=
    fun T => ⟨(A + B).mulVec (indVec T.val), ⟨indVec T.val, rfl⟩⟩
  have hinj : Function.Injective fMap := by
    intro T1 T2 hEq
    by_contra hne
    have hTne : T1.val ≠ T2.val := fun h => hne (Subtype.ext h)
    let x := indVec T1.val + indVec T2.val
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hTne
      ext j
      have hj := congrFun hx0 j
      simp only [x, Pi.add_apply, Pi.zero_apply, indVec] at hj
      by_cases h1 : j ∈ T1.val <;> by_cases h2 : j ∈ T2.val <;> simp [h1, h2] at hj ⊢
    have hx_supp : ∀ j, x j ≠ 0 → j ∈ S := by
      intro j hj
      have hT1S := (Finset.mem_powersetCard.mp T1.property).1
      have hT2S := (Finset.mem_powersetCard.mp T2.property).1
      by_cases h1 : j ∈ T1.val
      · exact hT1S h1
      · by_cases h2 : j ∈ T2.val
        · exact hT2S h2
        · exfalso; apply hj; simp [x, indVec, h1, h2]
    have hx_wt : vecWeight x ≤ k := by
      have h1 := (Finset.mem_powersetCard.mp T1.property).2
      have h2 := (Finset.mem_powersetCard.mp T2.property).2
      calc
        vecWeight x ≤ vecWeight (indVec T1.val) + vecWeight (indVec T2.val) :=
          vecWeight_add_le _ _
        _ = T1.val.card + T2.val.card := by rw [hind_wt, hind_wt]
        _ ≤ k := by omega
    have hmv0 : (A + B).mulVec x = 0 := by
      dsimp only [x]
      rw [Matrix.mulVec_add]
      have hval : (A + B).mulVec (indVec T1.val) = (A + B).mulVec (indVec T2.val) :=
        congrArg Subtype.val hEq
      rw [hval]
      funext i; exact zmod2_add_self _
    exact hnonvanish x hx_supp hx_ne hx_wt hmv0
  have : Finite (LinearMap.range (A + B).mulVecLin) := Finite.of_fintype _
  have hcard_le := Nat.card_le_card_of_injective fMap hinj
  rw [card_range_mulVecLin_eq_two_pow_rank, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, hScard] at hcard_le
  exact hcard_le

/-- Rigidity lower-bound corollary of parametric `Lemma 5.6`: if `2 ^ r < C(a, k / 2)`, then
`¬ RowRigidityLe A r 16` (i.e., `R_A(r) > 16`). -/
theorem gkw21_lemma_5_6_rigidity_lb {m n d a k r : Nat}
    (A : Matrix (Fin (m - n)) (Fin n) (ZMod 2))
    (hcode : SystematicCodeMinDist A d)
    (ha1 : 1 ≤ a) (han : a ≤ n)
    (hk : k * (1 + (16 * (m - n)) / (n - a + 1)) < d)
    (hr : 2 ^ r < Nat.choose a (k / 2)) :
    ¬ RowRigidityLe A r 16 := by
  rintro ⟨B, hBsp, hrank⟩
  have h1 := gkw21_lemma_5_6_parametric A B hcode hBsp ha1 han hk
  have h2 : 2 ^ Matrix.rank (A + B) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hrank
  omega

/-! ## Section 5: Existential Systematic Gilbert–Varshamov Codes & Infinite Rigidity Family -/

/-- Cardinality of the Hamming ball `{v : Fin k → ZMod 2 | vecWeight v ≤ t}` equals
`∑ i ∈ Finset.range (t + 1), Nat.choose k i`. -/
theorem card_hammingBall_eq_sum_choose (k t : Nat) :
    (Finset.univ.filter fun v : Fin k → ZMod 2 => vecWeight v ≤ t).card =
      ∑ i ∈ Finset.range (t + 1), Nat.choose k i := by
  -- Biject `v : Fin k → ZMod 2` with its support `S ⊆ Fin k`.
  let supp : (Fin k → ZMod 2) → Finset (Fin k) := fun v =>
    Finset.univ.filter fun j : Fin k => v j ≠ 0
  have hcard_eq : (Finset.univ.filter fun v : Fin k → ZMod 2 => vecWeight v ≤ t).card =
      (Finset.univ.filter fun S : Finset (Fin k) => S.card ≤ t).card := by
    refine Finset.card_bij (fun v _ => supp v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, hv.2⟩
    · intro u _ v _ heq
      funext j
      have hiff : u j ≠ 0 ↔ v j ≠ 0 := by
        have := Finset.ext_iff.mp heq j
        simpa [supp] using this
      rcases zmod2_eq_zero_or_one (u j) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (v j) with hv | hv
      · rw [hu, hv]
      · exfalso; have := hiff.mpr (by rw [hv]; decide); exact this hu
      · exfalso; have := hiff.mp (by rw [hu]; decide); exact this hv
      · rw [hu, hv]
    · intro S hS
      refine ⟨fun j => if j ∈ S then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        have : vecWeight (fun j : Fin k => if j ∈ S then (1 : ZMod 2) else 0) = S.card := by
          dsimp only [vecWeight]
          have hf : (Finset.univ.filter fun j : Fin k =>
              (if j ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
            ext j; by_cases hj : j ∈ S <;> simp [hj]
          rw [hf]
        rwa [this]
      · ext j; by_cases hj : j ∈ S <;> simp [supp, hj]
  rw [hcard_eq]
  have hunion : (Finset.univ.filter fun S : Finset (Fin k) => S.card ≤ t) =
      (Finset.range (t + 1)).biUnion (fun i => (Finset.univ : Finset (Fin k)).powersetCard i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- **Existential Systematic Gilbert–Varshamov Code Theorem (`[P2-GKW21-GV]`):**
Whenever `n ≤ m`, `1 ≤ d`, and `∑ i ∈ Finset.range d, Nat.choose m i < 2 ^ (m - n)`, there exists
`A : Matrix (Fin (m - n)) (Fin n) (ZMod 2)` such that the systematic generator `[I_n; A]` has
minimum Hamming distance `≥ d` (`SystematicCodeMinDist A d`).
Constructed by greedy parity-check column extension starting from `H₀ = I_{m - n}`. -/
theorem exists_systematic_gv_code {m n d : Nat} (hnm : n ≤ m) (hd : 1 ≤ d)
    (hgv : ∑ i ∈ Finset.range d, Nat.choose m i < 2 ^ (m - n)) :
    ∃ A : Matrix (Fin (m - n)) (Fin n) (ZMod 2), SystematicCodeMinDist A d := by
  let r := m - n
  -- Greedy induction: for every `k ≤ n`, build `H : Matrix (Fin r) (Fin (r + k)) (ZMod 2)`
  -- whose first `r` columns are `I_r` and whose kernel has no nonzero vector of weight `< d`.
  have hbuild : ∀ k ≤ n,
      ∃ H : Matrix (Fin r) (Fin (r + k)) (ZMod 2),
        (∀ i : Fin r, ∀ j : Fin r, H i ⟨j.val, by omega⟩ = if i = j then 1 else 0) ∧
        (∀ v : Fin (r + k) → ZMod 2, v ≠ 0 → vecWeight v < d → H.mulVec v ≠ 0) := by
    intro k
    induction k with
    | zero =>
        intro _
        let H0 : Matrix (Fin r) (Fin (r + 0)) (ZMod 2) :=
          Matrix.of fun i j => if i.val = j.val then 1 else 0
        refine ⟨H0, fun i j => ?_, fun v hv _ hmv => ?_⟩
        · simp only [H0, Matrix.of_apply]
          by_cases h : i = j
          · subst h; simp
          · have hval : i.val ≠ j.val := fun hv => h (Fin.ext hv)
            simp [h, hval]
        · apply hv
          funext j
          have hj := congrFun hmv ⟨j.val, by omega⟩
          simp only [H0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
          have hsum : (∑ t : Fin (r + 0), (if j.val = t.val then (1 : ZMod 2) else 0) * v t) = v j := by
            have heq : ∀ t : Fin (r + 0),
                (if j.val = t.val then (1 : ZMod 2) else 0) * v t = if t = j then v j else 0 := by
              intro t
              by_cases ht : t = j
              · subst ht; simp
              · have hne : j.val ≠ t.val := fun h => ht (Fin.ext h.symm)
                simp [ht, hne]
            simp [heq]
          rwa [hsum] at hj
    | succ k ih =>
        intro hk
        obtain ⟨H, hHI, hHmin⟩ := ih (by omega)
        -- Count syndromes of vectors of weight `≤ d - 1` in `𝔽₂^{r + k}`: strictly `< 2 ^ r`!
        let ball := Finset.univ.filter fun v : Fin (r + k) → ZMod 2 => vecWeight v ≤ d - 1
        have hball_lt : ball.card < 2 ^ r := by
          rw [card_hammingBall_eq_sum_choose, Nat.sub_add_cancel hd]
          have hle : ∑ i ∈ Finset.range d, Nat.choose (r + k) i ≤
              ∑ i ∈ Finset.range d, Nat.choose m i :=
            Finset.sum_le_sum fun i _ => Nat.choose_le_choose i (by omega)
          exact lt_of_le_of_lt hle hgv
        have himg_lt : (ball.image H.mulVec).card < (Finset.univ : Finset (Fin r → ZMod 2)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
          exact lt_of_le_of_lt Finset.card_image_le hball_lt
        have hex_s : ∃ s : Fin r → ZMod 2, s ∉ ball.image H.mulVec := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin r → ZMod 2)) ⊆ ball.image H.mulVec :=
            fun s _ => hall s
          have := Finset.card_le_card hsub
          omega
        obtain ⟨s, hs_not⟩ := hex_s
        -- Append column `s` at index `r + k`.
        let H' : Matrix (Fin r) (Fin (r + (k + 1))) (ZMod 2) :=
          Matrix.of fun i j => if hj : j.val < r + k then H i ⟨j.val, hj⟩ else s i
        refine ⟨H', ?_, ?_⟩
        · intro i j
          simp only [H', Matrix.of_apply, show j.val < r + k by omega, ↓reduceDIte]
          exact hHI i j
        · intro v hv_ne hv_wt hmv0
          let vInit : Fin (r + k) → ZMod 2 := fun j => v ⟨j.val, by omega⟩
          let last : Fin (r + (k + 1)) := ⟨r + k, by omega⟩
          have hsum_split : ∀ {α : Type} [AddCommMonoid α] (f : Fin (r + (k + 1)) → α),
              (∑ j : Fin (r + (k + 1)), f j) =
                (∑ j : Fin (r + k), f ⟨j.val, by omega⟩) + f last := by
            intro α _ f
            have heq : r + (k + 1) = (r + k) + 1 := (Nat.add_assoc r k 1).symm
            rw [Fintype.sum_equiv (finCongr heq) f (fun j => f ⟨j.val, by omega⟩) (fun j => rfl)]
            rw [Fin.sum_univ_castSucc]
            rfl
          -- Split `H'.mulVec v` and `vecWeight v` at coordinate `last`.
          have hmv_split : H'.mulVec v = H.mulVec vInit + v last • s := by
            funext i
            dsimp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [hsum_split]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              simp [H', vInit, j.isLt]
            · simp [H', last]; rw [mul_comm]
          have hwt_split : vecWeight v = vecWeight vInit + (if v last ≠ 0 then 1 else 0) := by
            dsimp only [vecWeight]
            simp only [Finset.card_filter]
            rw [hsum_split]
          by_cases hlast0 : v last = 0
          · have hvInit_ne : vInit ≠ 0 := by
              intro h0
              apply hv_ne
              funext j
              by_cases hj : j.val < r + k
              · exact congrFun h0 ⟨j.val, hj⟩
              · have hjeq : j = last := Fin.ext (by have := j.isLt; dsimp only [last]; omega)
                rw [hjeq, hlast0]; rfl
            have hvInit_wt : vecWeight vInit < d := by
              rw [hlast0] at hwt_split; simp at hwt_split; omega
            rw [hmv_split, hlast0, zero_smul, add_zero] at hmv0
            exact hHmin vInit hvInit_ne hvInit_wt hmv0
          · have hlast1 : v last = 1 := (zmod2_ne_zero_iff (v last)).mp hlast0
            have hvInit_wt : vecWeight vInit ≤ d - 1 := by
              simp [hlast0] at hwt_split; omega
            rw [hmv_split, hlast1, one_smul] at hmv0
            have hs_eq : H.mulVec vInit = s := by
              funext i
              exact (zmod2_eq_iff_add_eq_zero _ _).mpr (congrFun hmv0 i)
            exact hs_not (Finset.mem_image.mpr ⟨vInit, by simp [ball, hvInit_wt], hs_eq⟩)
  obtain ⟨H, hHI, hHmin⟩ := hbuild n (Nat.le_refl n)
  let A : Matrix (Fin (m - n)) (Fin n) (ZMod 2) :=
    Matrix.of fun i j => H i ⟨r + j.val, by omega⟩
  refine ⟨A, fun x hx_ne => ?_⟩
  -- For nonzero `x`, build `v = (A x, x) ∈ 𝔽₂^{r + n}`: `H v = I (A x) + A x = 0`, so `wt(v) ≥ d`!
  let Ax := A.mulVec x
  let v : Fin (r + n) → ZMod 2 := fun j =>
    if hj : j.val < r then Ax ⟨j.val, hj⟩ else x ⟨j.val - r, by omega⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hx_ne
    funext j
    have := congrFun h0 ⟨r + j.val, by omega⟩
    have hnot : ¬ (r + j.val < r) := by omega
    simpa [v, hnot] using this
  have hHv0 : H.mulVec v = 0 := by
    funext i
    dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    -- Split `Fin (r + n)` via `Fin.sum_univ_add`.
    rw [Fin.sum_univ_add]
    have hL : (∑ j : Fin r, H i (Fin.castAdd n j) * v (Fin.castAdd n j)) = Ax i := by
      have hterm : ∀ j : Fin r, H i (Fin.castAdd n j) * v (Fin.castAdd n j) =
          if i = j then Ax i else 0 := by
        intro j
        have h1 := hHI i j
        have hcast : Fin.castAdd n j = ⟨j.val, by omega⟩ := Fin.ext rfl
        rw [hcast, h1]
        simp only [v, j.isLt, ↓reduceDIte]
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      simp [hterm]
    have hR : (∑ j : Fin n, H i (Fin.natAdd r j) * v (Fin.natAdd r j)) = Ax i := by
      dsimp only [Ax, Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (r + j.val < r) := by omega
      have hsub : r + j.val - r = j.val := by omega
      simp [Fin.natAdd, v, hnot, hsub]
    rw [hL, hR, zmod2_add_self]
  have hwt_v : vecWeight v = vecWeight Ax + vecWeight x := by
    dsimp only [vecWeight]
    simp only [Finset.card_filter, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by simp [Fin.castAdd, v, j.isLt]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (r + j.val < r) := by omega
      have hsub : r + j.val - r = j.val := by omega
      simp [Fin.natAdd, v, hnot, hsub]
  by_contra hlt
  have hlt_v : vecWeight v < d := by dsimp only [Ax] at hwt_v; rw [hwt_v]; omega
  exact hHmin v hv_ne hlt_v hHv0

/-- Elementary `Nat` binomial tail upper bound: for `a ≥ 1`, `b ≥ 1`, `a ≤ b`,
`a ^ d * ∑ i ∈ Finset.range (d + 1), C(m, i) * b ^ (m - d) ≤ (a + b) ^ m` when `d ≤ m`.
Specialized at `a = 1, b = 10`: `10 ^ (m - d) * ∑_{i ≤ d} C(m, i) ≤ 11 ^ m`. -/
theorem sum_choose_mul_ten_pow_le_eleven_pow {m d : Nat} (hdm : d ≤ m) :
    (∑ i ∈ Finset.range (d + 1), Nat.choose m i) * 10 ^ (m - d) ≤ 11 ^ m := by
  have hbin : (1 + 10) ^ m = ∑ i ∈ Finset.range (m + 1), 1 ^ i * 10 ^ (m - i) * Nat.choose m i :=
    add_pow 1 10 m
  have h11 : (1 + 10 : Nat) ^ m = 11 ^ m := by norm_num
  rw [h11] at hbin
  rw [hbin, Finset.sum_mul]
  have hsub : Finset.range (d + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (by omega)
  calc
    ∑ i ∈ Finset.range (d + 1), Nat.choose m i * 10 ^ (m - d)
        ≤ ∑ i ∈ Finset.range (d + 1), 1 ^ i * 10 ^ (m - i) * Nat.choose m i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [one_pow, one_mul, Nat.mul_comm (10 ^ (m - i))]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ∑ i ∈ Finset.range (m + 1), 1 ^ i * 10 ^ (m - i) * Nat.choose m i :=
          Finset.sum_le_sum_of_subset hsub

/-- Exact pure-`Nat` inequality `11 ^ 200 < 2 ^ 170 * 10 ^ 184`, proved via `11 ^ 10 < 2 ^ 8 * 10 ^ 9`
raised to the 20th power so the kernel never expands 200-digit numerals. -/
private theorem eleven_pow_200_lt : 11 ^ 200 < 2 ^ 170 * 10 ^ 184 := by
  have h10 : 11 ^ 10 < 2 ^ 8 * 10 ^ 9 := by norm_num
  have h20 : (11 ^ 10) ^ 20 < (2 ^ 8 * 10 ^ 9) ^ 20 := Nat.pow_lt_pow_left h10 (by omega)
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h20
  have hle : 2 ^ 160 * 10 ^ 180 ≤ 2 ^ 170 * 10 ^ 184 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact lt_of_lt_of_le h20 hle

/-- Core parametric GV counting bound: for every `t ≥ 1`,
`∑_{i < 16 t} C(200 t, i) < 2 ^ (170 t)`. -/
private theorem gv_count_family (t : Nat) (ht : 1 ≤ t) :
    ∑ i ∈ Finset.range (16 * t), Nat.choose (200 * t) i < 2 ^ (170 * t) := by
  have hpow : (11 ^ 200) ^ t < (2 ^ 170 * 10 ^ 184) ^ t :=
    Nat.pow_lt_pow_left eleven_pow_200_lt (by omega)
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have htail := sum_choose_mul_ten_pow_le_eleven_pow (m := 200 * t) (d := 16 * t) (by omega)
  have hsub : ∑ i ∈ Finset.range (16 * t), Nat.choose (200 * t) i ≤
      ∑ i ∈ Finset.range (16 * t + 1), Nat.choose (200 * t) i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hmul : (∑ i ∈ Finset.range (16 * t), Nat.choose (200 * t) i) * 10 ^ (184 * t) <
      2 ^ (170 * t) * 10 ^ (184 * t) := by
    have h184 : 200 * t - 16 * t = 184 * t := by omega
    rw [h184] at htail
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hsub) (lt_of_le_of_lt htail hpow)
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Concrete Finite GV Witness (`m = 200, n = 30, d = 16`):**
`R = 30 / 200 = 0.15`, `δ = 16 / 200 = 0.08 > 0.077`, and `∑_{i < 16} C(200, i) < 2^170`. -/
theorem gv_finite_200_30_16_count :
    ∑ i ∈ Finset.range 16, Nat.choose 200 i < 2 ^ 170 := by
  have h := gv_count_family 1 (Nat.le_refl 1)
  rw [Nat.mul_one, Nat.mul_one, Nat.mul_one] at h
  exact h

/-- Existence of a concrete systematic `(200, 30, 16)` Gilbert–Varshamov code (`R = 0.15, δ = 0.08`). -/
theorem exists_gv_code_200_30_16 :
    ∃ A : Matrix (Fin (200 - 30)) (Fin 30) (ZMod 2), SystematicCodeMinDist A 16 :=
  exists_systematic_gv_code (by omega) (by omega) gv_finite_200_30_16_count

/-- **Infinite Systematic GV Code Family (`R = 0.15, δ = 0.08`):**
For every `t ≥ 1`, `∑_{i < 16 t} C(200 t, i) < 2 ^ (170 t)`, yielding an infinite family of
systematic `(200 t, 30 t, 16 t)` binary linear codes with zero external black-boxes. -/
theorem exists_gv_infinite_family (t : Nat) (ht : 1 ≤ t) :
    ∃ A : Matrix (Fin (200 * t - 30 * t)) (Fin (30 * t)) (ZMod 2),
      SystematicCodeMinDist A (16 * t) := by
  refine exists_systematic_gv_code (by omega) (by omega) ?_
  have h170 : 200 * t - 30 * t = 170 * t := by omega
  rw [h170]
  exact gv_count_family t ht

/-- Vandermonde supermultiplicativity: `C(x, r) * C(y, s) ≤ C(x + y, r + s)`. -/
theorem choose_mul_choose_le_choose_add (x y r s : Nat) :
    Nat.choose x r * Nat.choose y s ≤ Nat.choose (x + y) (r + s) := by
  induction x generalizing r with
  | zero =>
      cases r with
      | zero => simp
      | succ r => simp
  | succ x ih =>
      cases r with
      | zero =>
          simpa using Nat.choose_le_choose s (by omega : y ≤ x + 1 + y)
      | succ r =>
          rw [Nat.choose_succ_succ, Nat.add_mul]
          have h1 := ih r
          have h2 := ih (r + 1)
          have h3 : Nat.choose (x + 1 + y) (r + 1 + s) =
              Nat.choose (x + y) (r + s) + Nat.choose (x + y) (r + 1 + s) := by
            have he1 : x + 1 + y = (x + y) + 1 := by omega
            have he2 : r + 1 + s = (r + s) + 1 := by omega
            rw [he1, he2, Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one] at *
          omega

/-- Power supermultiplicativity of binomial coefficients: `C(a, h) ^ q ≤ C(a * q, h * q)`. -/
theorem choose_pow_le_choose_mul (a h q : Nat) :
    Nat.choose a h ^ q ≤ Nat.choose (a * q) (h * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_succ]
      exact le_trans (Nat.mul_le_mul_right _ ih) (choose_mul_choose_le_choose_add _ _ _ _)

/-- **Infinite Explicit-Parameter Rigidity Family via `Lemma 5.6` + Existential GV (`r > n / 58 > n / 64`):**
For every `q ≥ 1`, setting `m = 22000 q`, `n = 3300 q`, `d = 1760 q` (`R = 0.15, δ = 0.08`),
there exists a `(18700 q) × (3300 q)` binary matrix `A` whose `16`-sparse rigidity rank strictly
exceeds `57 q` (`57 q > n / 58 > n / 64`, beating the `n / 65` upper-triangular benchmark for all `q ≥ 1`). -/
theorem gkw21_lemma_5_6_gv_infinite_rigidity (q : Nat) (hq : 1 ≤ q) :
    ∃ A : Matrix (Fin (22000 * q - 3300 * q)) (Fin (3300 * q)) (ZMod 2),
      ¬ RowRigidityLe A (57 * q) 16 ∧
      (3300 * q) / 58 < 57 * q ∧
      (3300 * q) / 64 < 57 * q := by
  have ht : 1 ≤ 110 * q := by omega
  obtain ⟨A, hcode⟩ := exists_gv_infinite_family (110 * q) ht
  have hm : 200 * (110 * q) = 22000 * q := by omega
  have hn : 30 * (110 * q) = 3300 * q := by omega
  have hd : 16 * (110 * q) = 1760 * q := by omega
  -- Cast `A` across the arithmetic equalities `hm, hn`.
  let A' : Matrix (Fin (22000 * q - 3300 * q)) (Fin (3300 * q)) (ZMod 2) :=
    Matrix.of fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hcode' : SystematicCodeMinDist A' (1760 * q) := by
    intro x hx
    let x0 : Fin (30 * (110 * q)) → ZMod 2 := fun j => x ⟨j.val, by omega⟩
    have hx0 : x0 ≠ 0 := by
      intro h0; apply hx; funext j; exact congrFun h0 ⟨j.val, by omega⟩
    have h1 := hcode x0 hx0
    have hwx : vecWeight x0 = vecWeight x := by
      dsimp only [vecWeight]
      refine Finset.card_bij (fun j _ => (⟨j.val, hn ▸ j.isLt⟩ : Fin (3300 * q))) ?_ ?_ ?_
      · intro j hj; simpa [x0] using hj
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb; exact ⟨⟨b.val, hn.symm ▸ b.isLt⟩, by simpa [x0] using hb, Fin.ext rfl⟩
    have hmn : 200 * (110 * q) - 30 * (110 * q) = 22000 * q - 3300 * q := by omega
    have hwA : vecWeight (A.mulVec x0) = vecWeight (A'.mulVec x) := by
      dsimp only [vecWeight]
      refine Finset.card_bij (fun i _ => (⟨i.val, hmn ▸ i.isLt⟩ : Fin (22000 * q - 3300 * q))) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsum : (∑ j : Fin (3300 * q), A' ⟨i.val, hmn ▸ i.isLt⟩ j * x j) =
            ∑ j : Fin (30 * (110 * q)), A i j * x0 j := by
          refine Fintype.sum_equiv (finCongr hn.symm) _ _ fun j => ?_
          dsimp only [A', x0, Matrix.of_apply, finCongr, Equiv.coe_fn_mk, Fin.cast]
        dsimp only [Matrix.mulVec, dotProduct] at hi ⊢
        rw [hsum]; exact hi.2
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb
        rw [Finset.mem_filter] at hb
        refine ⟨⟨b.val, hmn.symm ▸ b.isLt⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsum : (∑ j : Fin (30 * (110 * q)), A ⟨b.val, hmn.symm ▸ b.isLt⟩ j * x0 j) =
            ∑ j : Fin (3300 * q), A' b j * x j := by
          refine Fintype.sum_equiv (finCongr hn) _ _ fun j => ?_
          dsimp only [A', x0, Matrix.of_apply, finCongr, Equiv.coe_fn_mk, Fin.cast]
        dsimp only [Matrix.mulVec, dotProduct] at hb ⊢
        rw [hsum]; exact hb.2
    omega
  refine ⟨A', ?_, by omega, by omega⟩
  have hwMax : (16 * (22000 * q - 3300 * q)) / (3300 * q - 550 * q + 1) ≤ 108 := by
    have hlt : (16 * (22000 * q - 3300 * q)) / (3300 * q - 550 * q + 1) < 109 :=
      Nat.div_lt_of_lt_mul (by omega)
    omega
  have hk_lt : (16 * q) * (1 + (16 * (22000 * q - 3300 * q)) / (3300 * q - 550 * q + 1)) < 1760 * q := by
    calc
      (16 * q) * (1 + (16 * (22000 * q - 3300 * q)) / (3300 * q - 550 * q + 1))
          ≤ (16 * q) * (1 + 108) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hwMax 1)
      _ = 1744 * q := by ring
      _ < 1760 * q := by omega
  have hbase_c : 2 ^ 57 < Nat.choose 550 8 := by
    have hstep : ∀ n k : Nat, Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k := by
      intro n
      induction n with
      | zero =>
          intro k
          cases k with
          | zero => simp
          | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
      | succ n ih =>
          intro k
          cases k with
          | zero => simp [Nat.choose_one_right]
          | succ k =>
              rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.add_mul]
              have h1 := ih k
              have h2 := ih (k + 1)
              have h3 : Nat.choose (n + 1) (k + 1) * (k + 2) =
                  Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
              rw [h3, h1, h2, Nat.choose_succ_succ n k]
              ring
    have c1 : Nat.choose 543 1 = 543 := Nat.choose_one_right 543
    have c2 : Nat.choose 544 2 = 147696 := by
      have h := hstep 543 1; rw [c1] at h; linarith
    have c3 : Nat.choose 545 3 = 26831440 := by
      have h := hstep 544 2; rw [c2] at h; linarith
    have c4 : Nat.choose 546 4 = 3662491560 := by
      have h := hstep 545 3; rw [c3] at h; linarith
    have c5 : Nat.choose 547 5 = 400676576664 := by
      have h := hstep 546 4; rw [c4] at h; linarith
    have c6 : Nat.choose 548 6 = 36595127335312 := by
      have h := hstep 547 5; rw [c5] at h; linarith
    have c7 : Nat.choose 549 7 = 2870103558155184 := by
      have h := hstep 548 6; rw [c6] at h; linarith
    have c8 : Nat.choose 550 8 = 197319619623168900 := by
      have h := hstep 549 7; rw [c7] at h; linarith
    rw [c8]; norm_num
  have hr_lt : 2 ^ (57 * q) < Nat.choose (550 * q) ((16 * q) / 2) := by
    have h8 : (16 * q) / 2 = 8 * q := by omega
    rw [h8, Nat.pow_mul]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_left hbase_c (by omega)) (choose_pow_le_choose_mul 550 8 q)
  exact gkw21_lemma_5_6_rigidity_lb A' hcode' (by omega) (by omega) hk_lt hr_lt

end PNP.GKW21LinearCircuitRigidityCore
