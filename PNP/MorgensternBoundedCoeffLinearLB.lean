/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring

/-!
# Morgenstern Bounded-Coefficient Linear Circuit Lower Bound (`Θ(N log N)`)

This module mechanizes Jacques Morgenstern's unconditional `Ω(N log N)` lower bound for
bounded-coefficient linear straight-line circuits (*J. ACM* 20(2):305–306, 1973, *"Note on a
lower bound of the linear complexity of the fast Fourier transform"*), together with the matching
`O(N log N)` Sylvester Walsh–Hadamard butterfly upper bound and an `O(N)` unbounded-coefficient
scaling contrast:

1. **Linear Straight-Line Circuits (`LinFormGate`, `LinFormCirc`):**
   - DAG circuits with `N` input wires `0 .. N - 1` and linear combination gates `.lin α u β v`
     computing `α * w_u + β * w_v`, along with `size` (gate count), `WellFormed`, `evalVec`,
     and exact row-vector matrix semantics `toMatrix : Matrix (Fin m) (Fin N) R` satisfying
     `C.evalVec x = C.toMatrix *ᵥ x`.
2. **Morgenstern Determinant Potential Theorem (`morgenstern_det_potential`):**
   - Over any linearly ordered commutative ring `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`,
     every `N × N` submatrix formed from any `N` wires of `C` satisfies
     `|det A| ≤ ∏ g ∈ C.gates, max 1 (|g.α| + |g.β|)`.
   - Specializes uniformly to asymmetric `(1 + M)^t` (`|α| ≤ 1 ∧ |β| ≤ M`, or `|α| ≤ M ∧ β = 0`
     with `1 ≤ M`) and symmetric `(2 * M)^t` (`|α|, |β| ≤ M`) circuit determinant bounds.
3. **Sylvester Walsh–Hadamard `Θ(N log N)` Dichotomy:**
   - Constructs `sylvesterHad k : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R`, proves row orthogonality
     `H_k * H_kᵀ = (2 ^ k : R) • 1` and `(det H_k) ^ 2 = 2 ^ (k * 2 ^ k)`.
   - Derives the unconditional `k * 2 ^ k ≤ 2 * C.size` lower bound for unit-bounded circuits
     (`M = 1`), algebraic `2 ^ b` bounds over arbitrary ordered rings, and the general
     real-logarithmic bound `(k * 2 ^ k) * Real.log 2 ≤ 2 * C.size * Real.log (1 + M)` for any
     coefficient bound `1 ≤ M`.
   - Constructs the recursive butterfly circuit `fastWHTCirc k` of exact size `k * 2 ^ k` with
     `{+1, -1}` coefficients (`M = 1`) computing `sylvesterHad k *ᵥ x`.
4. **Unbounded-Coefficient Contrast (`diagScaleCirc`):**
   - Exhibits an `N`-gate linear circuit computing `(2 ^ k : R) • 1 *ᵥ x` in size `N = 2 ^ k`
     with determinant `(2 ^ k) ^ (2 ^ k) = 2 ^ (k * 2 ^ k)`, demonstrating that bounded
     coefficients are essential for the `Ω(N log N)` lower bound.
-/

namespace PNP.MorgensternBoundedCoeffLinearLB

open scoped BigOperators Matrix

/-! ## Section 1: Linear Straight-Line Circuits & Matrix Semantics -/

/-- A two-input linear combination gate `.lin α u β v` computing `α * w_u + β * w_v` from
earlier wires `u` and `v`. -/
inductive LinFormGate (R : Type) : Type
  | lin (α : R) (u : Nat) (β : R) (v : Nat) : LinFormGate R
  deriving Repr, DecidableEq

/-- Left scalar coefficient of a linear gate. -/
def LinFormGate.coeffL {R : Type} : LinFormGate R → R
  | .lin α _ _ _ => α

/-- Right scalar coefficient of a linear gate. -/
def LinFormGate.coeffR {R : Type} : LinFormGate R → R
  | .lin _ _ β _ => β

/-- Acyclic wire-index validity check for a linear gate emitted at wire `idx`. -/
def LinFormGate.valid {R : Type} (idx : Nat) : LinFormGate R → Bool
  | .lin _ u _ v => decide (u < idx) && decide (v < idx)

/-- Weight `max 1 (|α| + |β|)` controlling determinant growth across one gate. -/
def LinFormGate.detWeight {R : Type} [LinearOrder R] [Ring R] : LinFormGate R → R
  | .lin α _ β _ => max 1 (|α| + |β|)

/-- Asymmetric coefficient bound `|g| ≤ M` (`M ≥ 1`): either `|α| ≤ 1 ∧ |β| ≤ M`
(such as `w_u ± c w_v`) or unary scaling `|α| ≤ M ∧ β = 0`. -/
def LinFormGate.AsymBounded {R : Type} [LinearOrder R] [Ring R] (M : R) :
    LinFormGate R → Prop
  | .lin α _ β _ => (|α| ≤ 1 ∧ |β| ≤ M) ∨ (|α| ≤ M ∧ β = 0)

/-- Symmetric coefficient bound `|α| ≤ M ∧ |β| ≤ M` on both inputs of a linear gate. -/
def LinFormGate.SymBounded {R : Type} [LinearOrder R] [Ring R] (M : R) :
    LinFormGate R → Prop
  | .lin α _ β _ => |α| ≤ M ∧ |β| ≤ M

/-- Boolean validity predicate over a list of linear gates starting at wire offset `idx`. -/
def linFormGatesValidFrom {R : Type} (idx : Nat) : List (LinFormGate R) → Bool
  | []      => true
  | g :: gs => g.valid idx && linFormGatesValidFrom (idx + 1) gs

/-- Validity of concatenated linear gate lists splits at `idx + gs₁.length`. -/
theorem linFormGatesValidFrom_append {R : Type} (idx : Nat)
    (gs₁ gs₂ : List (LinFormGate R)) :
    linFormGatesValidFrom idx (gs₁ ++ gs₂) =
      (linFormGatesValidFrom idx gs₁ && linFormGatesValidFrom (idx + gs₁.length) gs₂) := by
  induction gs₁ generalizing idx with
  | nil => simp [linFormGatesValidFrom]
  | cons g gs₁ ih =>
      simp only [List.cons_append, linFormGatesValidFrom, List.length_cons, ih, Bool.and_assoc]
      rw [Nat.add_right_comm, Nat.add_assoc]

/-- Each gate `gs[k]` in a valid linear gate list satisfies `valid (idx + k)`. -/
theorem linFormGatesValidFrom_getElem {R : Type} {idx : Nat}
    {gs : List (LinFormGate R)} (h : linFormGatesValidFrom idx gs = true)
    {k : Nat} (hk : k < gs.length) :
    (gs[k]'hk).valid (idx + k) = true := by
  induction gs generalizing idx k with
  | nil => simp at hk
  | cons g gs ih =>
      simp only [linFormGatesValidFrom, Bool.and_eq_true] at h
      cases k with
      | zero => simpa using h.1
      | succ k =>
          have hk' : k < gs.length := Nat.lt_of_succ_lt_succ hk
          have hrec := ih h.2 hk'
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec

/-- Multi-output linear straight-line DAG with `N` inputs (`Fin N`) and `m` outputs (`Fin m`).
Wires `0 .. N - 1` hold the `N` inputs `x_0, ..., x_{N-1}`, and wire `N + k` holds the result
of `gates[k]`. -/
structure LinFormCirc (R : Type) (N m : Nat) : Type where
  gates   : List (LinFormGate R)
  outputs : Fin m → Nat

/-- Number of linear arithmetic gates in the circuit (excluding free input wires). -/
def LinFormCirc.size {R : Type} {N m : Nat} (C : LinFormCirc R N m) : Nat :=
  C.gates.length

/-- Structural well-formedness: all gates reference earlier wires and all outputs are in range. -/
def LinFormCirc.WellFormed {R : Type} {N m : Nat} (C : LinFormCirc R N m) : Bool :=
  linFormGatesValidFrom N C.gates &&
    (List.finRange m).all fun j => decide (C.outputs j < N + C.gates.length)

/-- Asymmetric coefficient bound `M` across every gate in the circuit. -/
def LinFormCirc.AllAsymBounded {R : Type} [LinearOrder R] [Ring R] {N m : Nat}
    (M : R) (C : LinFormCirc R N m) : Prop :=
  ∀ g ∈ C.gates, g.AsymBounded M

/-- Symmetric coefficient bound `M` across every gate in the circuit. -/
def LinFormCirc.AllSymBounded {R : Type} [LinearOrder R] [Ring R] {N m : Nat}
    (M : R) (C : LinFormCirc R N m) : Prop :=
  ∀ g ∈ C.gates, g.SymBounded M

/-- Canonical initial wire scalars `[x 0, ..., x (N - 1)]`. -/
def initWireVals {R : Type} {N : Nat} (x : Fin N → R) : List R :=
  (List.finRange N).map x

/-- Execute linear gates sequentially starting from an existing wire-value list. -/
def evalLinFormWiresFrom {R : Type} [Ring R]
    (ws : List R) (gs : List (LinFormGate R)) : List R :=
  gs.foldl
    (fun acc g =>
      match g with
      | .lin α u β v => acc ++ [α * acc.getD u 0 + β * acc.getD v 0])
    ws

/-- Output vector computed by `C` on input `x : Fin N → R`. -/
def LinFormCirc.evalVec {R : Type} [Ring R] {N m : Nat}
    (C : LinFormCirc R N m) (x : Fin N → R) : Fin m → R :=
  let ws := evalLinFormWiresFrom (initWireVals x) C.gates
  fun j => ws.getD (C.outputs j) 0

/-- Canonical basis row vectors `[e_0, ..., e_{N-1}]` in `R^N`. -/
def initWireRows (R : Type) [Zero R] [One R] (N : Nat) : List (Fin N → R) :=
  (List.finRange N).map fun i j => if i = j then 1 else 0

/-- Single-gate row-vector update appending `α • row_u + β • row_v` to `rows`. -/
def stepWireRows {R : Type} [Ring R] {N : Nat}
    (rows : List (Fin N → R)) (g : LinFormGate R) : List (Fin N → R) :=
  match g with
  | .lin α u β v =>
      rows ++ [fun k => α * rows.getD u 0 k + β * rows.getD v 0 k]

/-- Compute all `N + gs.length` wire row vectors for a list of linear gates. -/
def evalWireRowsFrom {R : Type} [Ring R] {N : Nat}
    (rows : List (Fin N → R)) (gs : List (LinFormGate R)) : List (Fin N → R) :=
  gs.foldl stepWireRows rows

/-- `m × N` linear transformation matrix computed by `C`. -/
def LinFormCirc.toMatrix {R : Type} [Ring R] {N m : Nat}
    (C : LinFormCirc R N m) : Matrix (Fin m) (Fin N) R :=
  let rows := evalWireRowsFrom (initWireRows R N) C.gates
  Matrix.of fun j k => rows.getD (C.outputs j) 0 k

private theorem list_getD_append_left {α : Type} (xs ys : List α) (d : α)
    {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem list_getD_snoc_self {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem evalLinFormWiresFrom_length {R : Type} [Ring R]
    (ws : List R) (gs : List (LinFormGate R)) :
    (evalLinFormWiresFrom ws gs).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp [evalLinFormWiresFrom]
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalLinFormWiresFrom, List.foldl_cons, List.length_cons]
      change (evalLinFormWiresFrom _ gs).length = _
      rw [ih, List.length_append, List.length_singleton]; omega

private theorem evalWireRowsFrom_length {R : Type} [Ring R] {N : Nat}
    (rows : List (Fin N → R)) (gs : List (LinFormGate R)) :
    (evalWireRowsFrom rows gs).length = rows.length + gs.length := by
  induction gs generalizing rows with
  | nil => simp [evalWireRowsFrom]
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalWireRowsFrom, List.foldl_cons, stepWireRows, List.length_cons]
      change (evalWireRowsFrom _ gs).length = _
      rw [ih, List.length_append, List.length_singleton]; omega

private theorem evalLinFormWiresFrom_append {R : Type} [Ring R]
    (ws : List R) (gs₁ gs₂ : List (LinFormGate R)) :
    evalLinFormWiresFrom ws (gs₁ ++ gs₂) =
      evalLinFormWiresFrom (evalLinFormWiresFrom ws gs₁) gs₂ := by
  simp [evalLinFormWiresFrom, List.foldl_append]

private theorem evalLinFormWiresFrom_prefix {R : Type} [Ring R]
    (ws : List R) (gs : List (LinFormGate R)) {w : Nat} (hw : w < ws.length) :
    (evalLinFormWiresFrom ws gs).getD w 0 = ws.getD w 0 := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalLinFormWiresFrom, List.foldl_cons]
      have hw' : w < (ws ++ [α * ws.getD u 0 + β * ws.getD v 0]).length := by
        rw [List.length_append]; omega
      change (evalLinFormWiresFrom _ gs).getD w 0 = _
      rw [ih _ hw', list_getD_append_left ws _ 0 hw]

private theorem evalLinFormWiresFrom_eq_dotProduct {R : Type} [CommRing R] {N : Nat}
    (x : Fin N → R) (ws : List R) (rows : List (Fin N → R))
    (hlen : ws.length = rows.length)
    (hpref : ∀ w < rows.length, ws.getD w 0 = ∑ k : Fin N, rows.getD w 0 k * x k)
    (gs : List (LinFormGate R)) :
    ∀ w < (evalWireRowsFrom rows gs).length,
      (evalLinFormWiresFrom ws gs).getD w 0 =
        ∑ k : Fin N, (evalWireRowsFrom rows gs).getD w 0 k * x k := by
  induction gs generalizing ws rows with
  | nil => exact hpref
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalLinFormWiresFrom, evalWireRowsFrom, List.foldl_cons, stepWireRows]
      apply ih
      · simp [hlen]
      · intro w hw
        rw [List.length_append, List.length_singleton] at hw
        by_cases hlt : w < rows.length
        · have hlt_ws : w < ws.length := hlen ▸ hlt
          rw [list_getD_append_left ws _ 0 hlt_ws, list_getD_append_left rows _ 0 hlt]
          exact hpref w hlt
        · have heq : w = rows.length := by omega
          subst heq
          have heq_ws : rows.length = ws.length := hlen.symm
          rw [heq_ws, list_getD_snoc_self, ← heq_ws, list_getD_snoc_self]
          have hu_dot : ws.getD u 0 = ∑ k : Fin N, rows.getD u 0 k * x k := by
            by_cases hu : u < rows.length
            · exact hpref u hu
            · have hu_ws : ws.length ≤ u := by omega
              have hn1 : ws.getD u 0 = 0 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hu_ws]
              have hn2 : rows.getD u 0 = 0 := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by omega : rows.length ≤ u)]
              rw [hn1, hn2]; simp
          have hv_dot : ws.getD v 0 = ∑ k : Fin N, rows.getD v 0 k * x k := by
            by_cases hv : v < rows.length
            · exact hpref v hv
            · have hv_ws : ws.length ≤ v := by omega
              have hn1 : ws.getD v 0 = 0 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hv_ws]
              have hn2 : rows.getD v 0 = 0 := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by omega : rows.length ≤ v)]
              rw [hn1, hn2]; simp
          rw [hu_dot, hv_dot]
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- Exact linear-algebraic semantics: every well-formed `LinFormCirc R N m` computes the matrix-
vector product `C.toMatrix *ᵥ x` on every input `x : Fin N → R`. -/
theorem LinFormCirc.evalVec_eq_mulVec {R : Type} [CommRing R] {N m : Nat}
    (C : LinFormCirc R N m) (hWF : C.WellFormed = true) (x : Fin N → R) :
    C.evalVec x = C.toMatrix *ᵥ x := by
  have hWF' := hWF
  simp only [LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  have hlen : (initWireVals x).length = (initWireRows R N).length := by
    simp [initWireVals, initWireRows]
  have hpref : ∀ w < (initWireRows R N).length,
      (initWireVals x).getD w 0 = ∑ k : Fin N, (initWireRows R N).getD w 0 k * x k := by
    intro w hw
    simp only [initWireRows, List.length_map, List.length_finRange] at hw
    have hw_vals : w < (initWireVals x).length := by simp [initWireVals, hw]
    have hw_rows : w < (initWireRows R N).length := by simp [initWireRows, hw]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_vals,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_rows]
    simp [initWireVals, initWireRows, List.getElem_finRange]
  have hall := evalLinFormWiresFrom_eq_dotProduct x (initWireVals x) (initWireRows R N)
    hlen hpref C.gates
  ext j
  dsimp only [LinFormCirc.evalVec, LinFormCirc.toMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  apply hall
  rw [evalWireRowsFrom_length]
  simpa [initWireRows] using hWF'.2 j

/-! ## Section 2: Morgenstern Determinant Potential Theorem -/

/-- Determinant potential predicate on a wire-row list `rows : List (Fin N → R)`:
every `N × N` matrix whose rows are chosen arbitrarily from `rows` has absolute determinant `≤ B`. -/
def DetPotential {R : Type} [CommRing R] [LinearOrder R] (N : Nat)
    (rows : List (Fin N → R)) (B : R) : Prop :=
  ∀ π : Fin N → Nat, (∀ r : Fin N, π r < rows.length) →
    |Matrix.det (Matrix.of fun r c => rows.getD (π r) 0 c)| ≤ B

private theorem initWireRows_detPotential {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (N : Nat) :
    DetPotential N (initWireRows R N) 1 := by
  intro π hπ
  simp only [initWireRows, List.length_map, List.length_finRange] at hπ
  let p : Fin N → Fin N := fun r => ⟨π r, hπ r⟩
  by_cases hinj : Function.Injective p
  · have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hinj
    let σ : Equiv.Perm (Fin N) := Equiv.ofBijective p hbij
    have hmat : Matrix.of (fun r c => (initWireRows R N).getD (π r) 0 c) =
        (1 : Matrix (Fin N) (Fin N) R).submatrix σ id := by
      ext r c
      have hr : π r < (initWireRows R N).length := by simp [initWireRows, hπ r]
      rw [Matrix.of_apply, Matrix.submatrix_apply, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hr]
      have hσr : σ r = ⟨π r, hπ r⟩ := rfl
      simp [initWireRows, List.getElem_finRange, Matrix.one_apply, hσr]
    rw [hmat, Matrix.det_permute σ 1, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simp [hσ]
    · simp [hσ]
  · simp only [Function.Injective, not_forall, exists_prop] at hinj
    obtain ⟨r₁, r₂, hp, hne⟩ := hinj
    have hπeq : π r₁ = π r₂ := Fin.mk.inj hp
    have hdet0 : Matrix.det (Matrix.of fun r c => (initWireRows R N).getD (π r) 0 c) = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      ext c
      simp [hπeq]
    rw [hdet0, abs_zero]
    exact zero_le_one

private theorem fin_index_dichotomy {N : Nat} (π : Fin N → Nat) (w : Nat) :
    (∀ r : Fin N, π r ≠ w) ∨
    (∃ r₁ r₂ : Fin N, r₁ ≠ r₂ ∧ π r₁ = w ∧ π r₂ = w) ∨
    (∃ r₀ : Fin N, π r₀ = w ∧ ∀ r : Fin N, r ≠ r₀ → π r ≠ w) := by
  let S : Finset (Fin N) := Finset.univ.filter fun r => π r = w
  rcases Nat.lt_trichotomy S.card 1 with hlt | heq1 | hgt
  · left
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
    intro r hr
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    rw [h0] at hrS
    exact Finset.notMem_empty r hrS
  · right; right
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp heq1
    have hr₀_mem : r₀ ∈ S := by rw [hr₀]; exact Finset.mem_singleton_self r₀
    refine ⟨r₀, (Finset.mem_filter.mp hr₀_mem).2, fun r hne hrw => ?_⟩
    have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrw⟩
    rw [hr₀, Finset.mem_singleton] at hr_mem
    exact hne hr_mem
  · right; left
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hgt
    exact ⟨r₁, r₂, hne, (Finset.mem_filter.mp hr₁).2, (Finset.mem_filter.mp hr₂).2⟩

private theorem stepWireRows_detPotential {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {N : Nat} {rows : List (Fin N → R)} {B : R}
    (hB : 0 ≤ B) (hpot : DetPotential N rows B) (g : LinFormGate R) :
    DetPotential N (stepWireRows rows g) (g.detWeight * B) := by
  rcases g with ⟨α, u, β, v⟩
  have hW_ge1 : (1 : R) ≤ (LinFormGate.lin α u β v).detWeight := le_max_left 1 _
  have hW_sum : |α| + |β| ≤ (LinFormGate.lin α u β v).detWeight := le_max_right 1 _
  have hW_nonneg : (0 : R) ≤ (LinFormGate.lin α u β v).detWeight :=
    le_trans zero_le_one hW_ge1
  intro π hπ
  simp only [stepWireRows, List.length_append, List.length_singleton] at hπ
  let w := rows.length
  rcases fin_index_dichotomy π w with hnone | ⟨r₁, r₂, hne, hr₁, hr₂⟩ | ⟨r₀, hr₀, huniq⟩
  · have hπ' : ∀ r, π r < rows.length := fun r => by
      have hr := hπ r; have hne' := hnone r; omega
    have hmat : Matrix.of (fun r c => (stepWireRows rows (.lin α u β v)).getD (π r) 0 c) =
        Matrix.of (fun r c => rows.getD (π r) 0 c) := by
      ext r c
      simp only [Matrix.of_apply, stepWireRows, list_getD_append_left rows _ 0 (hπ' r)]
    rw [hmat]
    calc |Matrix.det (Matrix.of fun r c => rows.getD (π r) 0 c)|
        ≤ B := hpot π hπ'
      _ = 1 * B := (one_mul B).symm
      _ ≤ (LinFormGate.lin α u β v).detWeight * B :=
          mul_le_mul_of_nonneg_right hW_ge1 hB
  · have hdet0 :
        Matrix.det (Matrix.of fun r c =>
          (stepWireRows rows (.lin α u β v)).getD (π r) 0 c) = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      ext c
      simp [hr₁, hr₂]
    rw [hdet0, abs_zero]
    exact mul_nonneg hW_nonneg hB
  · let baseM : Matrix (Fin N) (Fin N) R := Matrix.of fun r c => rows.getD (π r) 0 c
    have hmat : Matrix.of (fun r c => (stepWireRows rows (.lin α u β v)).getD (π r) 0 c) =
        baseM.updateRow r₀ (α • rows.getD u 0 + β • rows.getD v 0) := by
      ext r c
      by_cases hr : r = r₀
      · subst hr
        simp only [Matrix.of_apply, Matrix.updateRow_self, stepWireRows, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hr₀]
        rw [show w = rows.length from rfl, list_getD_snoc_self]
      · have hlt : π r < rows.length := by
          have := hπ r; have := huniq r hr; omega
        simp only [Matrix.of_apply, Matrix.updateRow_ne hr, baseM, stepWireRows]
        rw [list_getD_append_left rows _ 0 hlt]
    have hmat_u : baseM.updateRow r₀ (rows.getD u 0) =
        Matrix.of fun r c => rows.getD (Function.update π r₀ u r) 0 c := by
      ext r c
      by_cases hr : r = r₀
      · subst hr; simp
      · simp [baseM, hr]
    have hmat_v : baseM.updateRow r₀ (rows.getD v 0) =
        Matrix.of fun r c => rows.getD (Function.update π r₀ v r) 0 c := by
      ext r c
      by_cases hr : r = r₀
      · subst hr; simp
      · simp [baseM, hr]
    by_cases hu : u < rows.length <;> by_cases hv : v < rows.length
    · have hπu : ∀ r, Function.update π r₀ u r < rows.length := fun r => by
        by_cases hr : r = r₀
        · subst hr; simpa using hu
        · have := hπ r; have := huniq r hr; simp only [Function.update_of_ne hr]; omega
      have hπv : ∀ r, Function.update π r₀ v r < rows.length := fun r => by
        by_cases hr : r = r₀
        · subst hr; simpa using hv
        · have := hπ r; have := huniq r hr; simp only [Function.update_of_ne hr]; omega
      rw [hmat, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.det_updateRow_smul, hmat_u, hmat_v]
      calc |α * Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ u r) 0 c) +
            β * Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ v r) 0 c)|
          ≤ |α * Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ u r) 0 c)| +
            |β * Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ v r) 0 c)| :=
              abs_add_le _ _
        _ = |α| * |Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ u r) 0 c)| +
            |β| * |Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ v r) 0 c)| := by
              rw [abs_mul, abs_mul]
        _ ≤ |α| * B + |β| * B :=
              add_le_add (mul_le_mul_of_nonneg_left (hpot _ hπu) (abs_nonneg α))
                (mul_le_mul_of_nonneg_left (hpot _ hπv) (abs_nonneg β))
        _ = (|α| + |β|) * B := by ring
        _ ≤ (LinFormGate.lin α u β v).detWeight * B :=
              mul_le_mul_of_nonneg_right hW_sum hB
    · have hv_none : rows.getD v 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : rows.length ≤ v)]
      have hdet_v : (baseM.updateRow r₀ (rows.getD v 0)).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero r₀
        intro c; rw [hv_none]; simp
      have hπu : ∀ r, Function.update π r₀ u r < rows.length := fun r => by
        by_cases hr : r = r₀
        · subst hr; simpa using hu
        · have := hπ r; have := huniq r hr; simp only [Function.update_of_ne hr]; omega
      rw [hmat, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.det_updateRow_smul, hdet_v, mul_zero, add_zero, hmat_u, abs_mul]
      calc |α| * |Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ u r) 0 c)|
          ≤ |α| * B := mul_le_mul_of_nonneg_left (hpot _ hπu) (abs_nonneg α)
        _ ≤ (|α| + |β|) * B :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg β)) hB
        _ ≤ (LinFormGate.lin α u β v).detWeight * B :=
              mul_le_mul_of_nonneg_right hW_sum hB
    · have hu_none : rows.getD u 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : rows.length ≤ u)]
      have hdet_u : (baseM.updateRow r₀ (rows.getD u 0)).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero r₀
        intro c; rw [hu_none]; simp
      have hπv : ∀ r, Function.update π r₀ v r < rows.length := fun r => by
        by_cases hr : r = r₀
        · subst hr; simpa using hv
        · have := hπ r; have := huniq r hr; simp only [Function.update_of_ne hr]; omega
      rw [hmat, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.det_updateRow_smul, hdet_u, mul_zero, zero_add, hmat_v, abs_mul]
      calc |β| * |Matrix.det (Matrix.of fun r c => rows.getD (Function.update π r₀ v r) 0 c)|
          ≤ |β| * B := mul_le_mul_of_nonneg_left (hpot _ hπv) (abs_nonneg β)
        _ ≤ (|α| + |β|) * B :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg α)) hB
        _ ≤ (LinFormGate.lin α u β v).detWeight * B :=
              mul_le_mul_of_nonneg_right hW_sum hB
    · have hu_none : rows.getD u 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : rows.length ≤ u)]
      have hv_none : rows.getD v 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : rows.length ≤ v)]
      have hdet_u : (baseM.updateRow r₀ (rows.getD u 0)).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero r₀; intro c; rw [hu_none]; simp
      have hdet_v : (baseM.updateRow r₀ (rows.getD v 0)).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero r₀; intro c; rw [hv_none]; simp
      rw [hmat, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.det_updateRow_smul, hdet_u, hdet_v, mul_zero, mul_zero, add_zero, abs_zero]
      exact mul_nonneg hW_nonneg hB

private theorem evalWireRowsFrom_detPotential {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {N : Nat} (rows : List (Fin N → R)) {B : R}
    (hB : 0 ≤ B) (hpot : DetPotential N rows B) (gs : List (LinFormGate R)) :
    DetPotential N (evalWireRowsFrom rows gs)
      (B * (gs.map LinFormGate.detWeight).prod) := by
  induction gs generalizing rows B with
  | nil => simpa [evalWireRowsFrom] using hpot
  | cons g gs ih =>
      simp only [evalWireRowsFrom, List.foldl_cons, List.map_cons, List.prod_cons]
      have hW_nonneg : (0 : R) ≤ g.detWeight := by
        rcases g with ⟨α, u, β, v⟩
        exact le_trans zero_le_one (le_max_left 1 _)
      have hrec := ih (stepWireRows rows g) (mul_nonneg hW_nonneg hB)
        (stepWireRows_detPotential hB hpot g)
      change DetPotential N (evalWireRowsFrom (stepWireRows rows g) gs) _
      simpa [mul_assoc, mul_left_comm, mul_comm] using hrec

/-- **Morgenstern (1973) General Determinant Potential Theorem (`morgenstern_det_potential`):**
For every well-formed square linear circuit `C : LinFormCirc R N N` over any ordered commutative
ring `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`,
`|Matrix.det C.toMatrix| ≤ (C.gates.map LinFormGate.detWeight).prod`. -/
theorem morgenstern_det_potential {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {N : Nat} (C : LinFormCirc R N N) (hWF : C.WellFormed = true) :
    |Matrix.det C.toMatrix| ≤ (C.gates.map LinFormGate.detWeight).prod := by
  have hWF' := hWF
  simp only [LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  have hpot := evalWireRowsFrom_detPotential (initWireRows R N) zero_le_one
    (initWireRows_detPotential N) C.gates
  rw [one_mul] at hpot
  have hlen : (evalWireRowsFrom (initWireRows R N) C.gates).length = N + C.gates.length := by
    rw [evalWireRowsFrom_length]
    simp [initWireRows]
  have hπ : ∀ r : Fin N, C.outputs r < (evalWireRowsFrom (initWireRows R N) C.gates).length :=
    fun r => hlen ▸ hWF'.2 r
  exact hpot C.outputs hπ

private theorem list_prod_le_pow {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (W : R) (hW : 0 ≤ W) (xs : List R) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ W) :
    xs.prod ≤ W ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ']
      have hx0 := hx x List.mem_cons_self
      have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ W := fun y hy => hx y (List.mem_cons_of_mem x hy)
      exact mul_le_mul hx0.2 (ih hxs) (List.prod_nonneg fun y hy => (hxs y hy).1) hW

/-- **Morgenstern Asymmetric Bounded-Coefficient Bound (`morgenstern_det_asym_bound`):**
If every gate in `C : LinFormCirc R N N` satisfies `|α| ≤ 1 ∧ |β| ≤ M` (or unary `|α| ≤ M ∧ β = 0`)
with `1 ≤ M`, then `|Matrix.det C.toMatrix| ≤ (1 + M) ^ C.size`. -/
theorem morgenstern_det_asym_bound {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {N : Nat} (C : LinFormCirc R N N) (hWF : C.WellFormed = true)
    (M : R) (hM : 1 ≤ M) (hb : C.AllAsymBounded M) :
    |Matrix.det C.toMatrix| ≤ (1 + M) ^ C.size := by
  have h1 : |Matrix.det C.toMatrix| ≤ (C.gates.map LinFormGate.detWeight).prod :=
    morgenstern_det_potential C hWF
  have h1M_nonneg : 0 ≤ 1 + M := by linarith
  have hprod : (C.gates.map LinFormGate.detWeight).prod ≤ (1 + M) ^ C.size := by
    have := list_prod_le_pow (1 + M) h1M_nonneg (C.gates.map LinFormGate.detWeight) fun w hw => by
      simp only [List.mem_map] at hw
      obtain ⟨g, hg, rfl⟩ := hw
      have hgb := hb g hg
      rcases g with ⟨α, u, β, v⟩
      refine ⟨le_trans zero_le_one (le_max_left 1 _), max_le (by linarith) ?_⟩
      rcases hgb with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
      · exact add_le_add hα hβ
      · simp only [hβ, abs_zero, add_zero]
        exact le_trans hα (le_add_of_nonneg_left zero_le_one)
    simpa [LinFormCirc.size, List.length_map] using this
  exact h1.trans hprod

/-- **Morgenstern Symmetric Bounded-Coefficient Bound (`morgenstern_det_sym_bound`):**
If every gate in `C : LinFormCirc R N N` satisfies `|α| ≤ M` and `|β| ≤ M` with `1 ≤ M`,
then `|Matrix.det C.toMatrix| ≤ (2 * M) ^ C.size`. -/
theorem morgenstern_det_sym_bound {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {N : Nat} (C : LinFormCirc R N N) (hWF : C.WellFormed = true)
    (M : R) (hM : 1 ≤ M) (hb : C.AllSymBounded M) :
    |Matrix.det C.toMatrix| ≤ (2 * M) ^ C.size := by
  have h1 : |Matrix.det C.toMatrix| ≤ (C.gates.map LinFormGate.detWeight).prod :=
    morgenstern_det_potential C hWF
  have h2M_nonneg : 0 ≤ 2 * M := by linarith
  have hprod : (C.gates.map LinFormGate.detWeight).prod ≤ (2 * M) ^ C.size := by
    have := list_prod_le_pow (2 * M) h2M_nonneg (C.gates.map LinFormGate.detWeight) fun w hw => by
      simp only [List.mem_map] at hw
      obtain ⟨g, hg, rfl⟩ := hw
      have hgb := hb g hg
      rcases g with ⟨α, u, β, v⟩
      refine ⟨le_trans zero_le_one (le_max_left 1 _), max_le (by linarith) ?_⟩
      linarith [hgb.1, hgb.2]
    simpa [LinFormCirc.size, List.length_map] using this
  exact h1.trans hprod

/-! ## Section 3: Sylvester Walsh–Hadamard Matrices & `Ω(N log N)` Lower Bounds -/

/-- Sylvester Walsh–Hadamard matrix `H_{2^k}` of order `2^k × 2^k` over an arbitrary ring `R`,
defined recursively by `H_0 = [[1]]` and `H_{k+1} = [[H_k, H_k], [H_k, -H_k]]`. -/
def sylvesterHad {R : Type} [Ring R] :
    (k : Nat) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => Matrix.of fun i j =>
      let h := 2 ^ k
      let sgn : R := if h ≤ i.val ∧ h ≤ j.val then -1 else 1
      let i' : Fin h := ⟨i.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      let j' : Fin h := ⟨j.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      sgn * sylvesterHad k i' j'

private theorem sum_fin_pow_two_split {M : Type} [AddCommMonoid M] (k : Nat)
    (f : Fin (2 ^ (k + 1)) → M) :
    (∑ x : Fin (2 ^ (k + 1)), f x) =
      ∑ x : Fin (2 ^ k),
        (f ⟨x.val, lt_trans x.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))⟩ +
         f ⟨2 ^ k + x.val, by
           rw [Nat.pow_succ, Nat.mul_two]
           exact Nat.add_lt_add_left x.isLt _⟩) := by
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  let e : Fin (2 ^ k + 2 ^ k) ≃ Fin (2 ^ (k + 1)) := finCongr h2.symm
  rw [← Fintype.sum_equiv e _ f (fun _ => rfl)]
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => rfl

private theorem fin_pow2_eq_iff {k : Nat} (i j : Fin (2 ^ (k + 1))) :
    i = j ↔ (2 ^ k ≤ i.val ↔ 2 ^ k ≤ j.val) ∧ i.val % 2 ^ k = j.val % 2 ^ k := by
  have hk_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · rintro rfl; exact ⟨Iff.rfl, rfl⟩
  · rintro ⟨hhalf, hmod⟩
    apply Fin.ext
    have hi : i.val < 2 * 2 ^ k := h2 ▸ i.isLt
    have hj : j.val < 2 * 2 ^ k := h2 ▸ j.isLt
    have hdiv : i.val / 2 ^ k = j.val / 2 ^ k := by
      by_cases hi_h : 2 ^ k ≤ i.val
      · have hj_h : 2 ^ k ≤ j.val := hhalf.mp hi_h
        have hdi : i.val / 2 ^ k = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        have hdj : j.val / 2 ^ k = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hdi, hdj]
      · have hj_h : ¬ 2 ^ k ≤ j.val := fun h => hi_h (hhalf.mpr h)
        rw [Nat.div_eq_of_lt (not_le.mp hi_h), Nat.div_eq_of_lt (not_le.mp hj_h)]
    rw [← Nat.div_add_mod i.val (2 ^ k), ← Nat.div_add_mod j.val (2 ^ k), hdiv, hmod]

private theorem hadamard_pair_sum {R : Type} [CommRing R] (a b : R) (p q : Prop)
    [Decidable p] [Decidable q] :
    ((1 : R) * a * ((1 : R) * b) +
      (if p then (-1 : R) else 1) * a * ((if q then (-1 : R) else 1) * b)) =
      if (p ↔ q) then 2 * (a * b) else 0 := by
  by_cases hp : p <;> by_cases hq : q
  · simp only [hp, hq, iff_self, ↓reduceIte]; ring
  · simp only [hp, hq, true_iff, ↓reduceIte]; ring
  · simp only [hp, hq, false_iff, not_true_eq_false, ↓reduceIte]; ring
  · simp only [hp, hq, iff_self, ↓reduceIte]; ring

/-- Orthogonality of Sylvester Walsh–Hadamard matrices: `H_k * H_kᵀ = (2 ^ k : R) • 1`
over every commutative ring `[CommRing R]`. -/
theorem sylvesterHad_mul_transpose {R : Type} [CommRing R] :
    ∀ k : Nat, sylvesterHad (R := R) k * (sylvesterHad (R := R) k)ᵀ =
      ((2 ^ k : Nat) : R) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
  | 0 => by
      ext i j
      fin_cases i; fin_cases j
      simp [sylvesterHad, Matrix.mul_apply]
  | k + 1 => by
      have ih := sylvesterHad_mul_transpose (R := R) k
      have hk_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      ext i j
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp only [Matrix.transpose_apply, sylvesterHad, Matrix.of_apply]
      rw [sum_fin_pow_two_split k]
      let i' : Fin (2 ^ k) := ⟨i.val % 2 ^ k, Nat.mod_lt _ hk_pos⟩
      let j' : Fin (2 ^ k) := ⟨j.val % 2 ^ k, Nat.mod_lt _ hk_pos⟩
      have hterm : (∑ x : Fin (2 ^ k),
          ((if 2 ^ k ≤ i.val ∧ 2 ^ k ≤ x.val then (-1 : R) else 1) *
              sylvesterHad (R := R) k i' ⟨x.val % 2 ^ k, Nat.mod_lt _ hk_pos⟩ *
            ((if 2 ^ k ≤ j.val ∧ 2 ^ k ≤ x.val then (-1 : R) else 1) *
              sylvesterHad (R := R) k j' ⟨x.val % 2 ^ k, Nat.mod_lt _ hk_pos⟩) +
           (if 2 ^ k ≤ i.val ∧ 2 ^ k ≤ 2 ^ k + x.val then (-1 : R) else 1) *
              sylvesterHad (R := R) k i' ⟨(2 ^ k + x.val) % 2 ^ k, Nat.mod_lt _ hk_pos⟩ *
            ((if 2 ^ k ≤ j.val ∧ 2 ^ k ≤ 2 ^ k + x.val then (-1 : R) else 1) *
              sylvesterHad (R := R) k j' ⟨(2 ^ k + x.val) % 2 ^ k, Nat.mod_lt _ hk_pos⟩))) =
          if (2 ^ k ≤ i.val ↔ 2 ^ k ≤ j.val) then
            2 * ∑ x : Fin (2 ^ k), sylvesterHad (R := R) k i' x * sylvesterHad (R := R) k j' x
          else 0 := by
        have hstep : ∀ x : Fin (2 ^ k),
            ((if 2 ^ k ≤ i.val ∧ 2 ^ k ≤ x.val then (-1 : R) else 1) *
                sylvesterHad (R := R) k i' ⟨x.val % 2 ^ k, Nat.mod_lt _ hk_pos⟩ *
              ((if 2 ^ k ≤ j.val ∧ 2 ^ k ≤ x.val then (-1 : R) else 1) *
                sylvesterHad (R := R) k j' ⟨x.val % 2 ^ k, Nat.mod_lt _ hk_pos⟩) +
             (if 2 ^ k ≤ i.val ∧ 2 ^ k ≤ 2 ^ k + x.val then (-1 : R) else 1) *
                sylvesterHad (R := R) k i' ⟨(2 ^ k + x.val) % 2 ^ k, Nat.mod_lt _ hk_pos⟩ *
              ((if 2 ^ k ≤ j.val ∧ 2 ^ k ≤ 2 ^ k + x.val then (-1 : R) else 1) *
                sylvesterHad (R := R) k j' ⟨(2 ^ k + x.val) % 2 ^ k, Nat.mod_lt _ hk_pos⟩)) =
              if (2 ^ k ≤ i.val ↔ 2 ^ k ≤ j.val) then
                2 * (sylvesterHad (R := R) k i' x * sylvesterHad (R := R) k j' x)
              else 0 := fun x => by
          have hnot : ¬ (2 ^ k ≤ x.val) := not_le.mpr x.isLt
          have hge : 2 ^ k ≤ 2 ^ k + x.val := Nat.le_add_right _ _
          have hx1 : (⟨x.val % 2 ^ k, Nat.mod_lt _ hk_pos⟩ : Fin (2 ^ k)) = x :=
            Fin.ext (Nat.mod_eq_of_lt x.isLt)
          have hx2 : (⟨(2 ^ k + x.val) % 2 ^ k, Nat.mod_lt _ hk_pos⟩ : Fin (2 ^ k)) = x :=
            Fin.ext (by simp only [Nat.add_mod_left]; exact Nat.mod_eq_of_lt x.isLt)
          rw [hx1, hx2]
          have hnot1 : (2 ^ k ≤ i.val ∧ 2 ^ k ≤ x.val) = False := eq_false fun h => hnot h.2
          have hnot2 : (2 ^ k ≤ j.val ∧ 2 ^ k ≤ x.val) = False := eq_false fun h => hnot h.2
          have hpi : (2 ^ k ≤ i.val ∧ 2 ^ k ≤ 2 ^ k + x.val) ↔ 2 ^ k ≤ i.val :=
            ⟨fun h => h.1, fun h => ⟨h, hge⟩⟩
          have hpj : (2 ^ k ≤ j.val ∧ 2 ^ k ≤ 2 ^ k + x.val) ↔ 2 ^ k ≤ j.val :=
            ⟨fun h => h.1, fun h => ⟨h, hge⟩⟩
          simp only [hnot1, hnot2, hpi, hpj, ↓reduceIte]
          exact hadamard_pair_sum (sylvesterHad (R := R) k i' x) (sylvesterHad (R := R) k j' x)
            (2 ^ k ≤ i.val) (2 ^ k ≤ j.val)
        rw [Finset.sum_congr rfl (fun x _ => hstep x)]
        split_ifs
        · rw [← Finset.mul_sum]
        · rw [Finset.sum_const_zero]
      rw [hterm]
      have hih_entry := congrArg (fun M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R => M i' j') ih
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hih_entry
      simp only [Matrix.transpose_apply] at hih_entry
      rw [hih_entry]
      have heq_iff := fin_pow2_eq_iff i j
      by_cases hij : i = j
      · subst hij
        dsimp only [i', j']
        have hi_eq : (if i = i then (1 : R) else 0) = 1 :=
          ite_eq_left_iff.mpr (fun h => absurd rfl h)
        rw [hi_eq]
        simp only [↓reduceIte, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
        ring
      · simp only [hij, ↓reduceIte, mul_zero]
        by_cases hhalf : (2 ^ k ≤ i.val ↔ 2 ^ k ≤ j.val)
        · have hmod_ne : i' ≠ j' := by
            intro h
            apply hij
            exact heq_iff.mpr ⟨hhalf, by simpa [i', j', Fin.ext_iff] using h⟩
          simp only [hhalf, hmod_ne, ↓reduceIte, mul_zero]
        · simp only [hhalf, ↓reduceIte]

/-- Exact determinant-squared formula for the Sylvester Walsh–Hadamard matrix:
`(Matrix.det (sylvesterHad k)) ^ 2 = (2 : R) ^ (k * 2 ^ k)`. -/
theorem sylvesterHad_det_sq {R : Type} [CommRing R] (k : Nat) :
    (Matrix.det (sylvesterHad (R := R) k)) ^ 2 = (2 : R) ^ (k * 2 ^ k) := by
  have h := congrArg Matrix.det (sylvesterHad_mul_transpose (R := R) k)
  rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin] at h
  rw [h, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm k (2 ^ k)]

/-- **Morgenstern Sylvester Power Inequality (`morgenstern_sylvester_pow_bound`):**
Over every ordered commutative ring `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`,
any well-formed `M`-asymmetric-bounded linear circuit `C` (`1 ≤ M`) computing `sylvesterHad k`
satisfies `(2 : R) ^ (k * 2 ^ k) ≤ (1 + M) ^ (2 * C.size)`. -/
theorem morgenstern_sylvester_pow_bound {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : Nat} (C : LinFormCirc R (2 ^ k) (2 ^ k))
    (hWF : C.WellFormed = true) (M : R) (hM : 1 ≤ M) (hb : C.AllAsymBounded M)
    (hmat : C.toMatrix = sylvesterHad k) :
    (2 : R) ^ (k * 2 ^ k) ≤ (1 + M) ^ (2 * C.size) := by
  have hdet := morgenstern_det_asym_bound C hWF M hM hb
  rw [hmat] at hdet
  have hsq : (Matrix.det (sylvesterHad (R := R) k)) ^ 2 ≤ ((1 + M) ^ C.size) ^ 2 := by
    rw [← sq_abs]
    have hnonneg : 0 ≤ (1 + M) ^ C.size := pow_nonneg (by linarith) _
    exact pow_le_pow_left₀ (abs_nonneg _) hdet 2
  rw [sylvesterHad_det_sq, ← pow_mul, mul_comm C.size 2] at hsq
  exact hsq

/-- **Morgenstern Unit-Coefficient Exact `Ω(N log N)` Bound (`morgenstern_sylvester_unit_lb`):**
When `M = 1` (arbitrary additions, subtractions, and unit scalings), every well-formed linear
circuit computing `sylvesterHad k` satisfies `k * 2 ^ k ≤ 2 * C.size` (with `N = 2 ^ k` and
`log₂ N = k`) over any `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`. -/
theorem morgenstern_sylvester_unit_lb {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : Nat} (C : LinFormCirc R (2 ^ k) (2 ^ k))
    (hWF : C.WellFormed = true) (hb : C.AllAsymBounded 1)
    (hmat : C.toMatrix = sylvesterHad k) :
    k * 2 ^ k ≤ 2 * C.size := by
  have hpow := morgenstern_sylvester_pow_bound C hWF 1 le_rfl hb hmat
  rw [one_add_one_eq_two] at hpow
  by_contra hlt
  have hgt : 2 * C.size < k * 2 ^ k := Nat.lt_of_not_le hlt
  have hstrict : ((2 : R) ^ (2 * C.size)) < (2 : R) ^ (k * 2 ^ k) :=
    pow_lt_pow_right₀ (by norm_num) hgt
  exact not_lt_of_ge hpow hstrict

/-- **Morgenstern Power-of-Two Algebraic Bound (`morgenstern_sylvester_dyadic_lb`):**
Over any ordered commutative ring, if `1 + M ≤ 2 ^ b`, then every `M`-bounded linear circuit
computing `sylvesterHad k` satisfies `k * 2 ^ k ≤ 2 * b * C.size`. -/
theorem morgenstern_sylvester_dyadic_lb {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k b : Nat} (C : LinFormCirc R (2 ^ k) (2 ^ k))
    (hWF : C.WellFormed = true) (M : R) (hM : 1 ≤ M) (hbM : 1 + M ≤ (2 : R) ^ b)
    (hb : C.AllAsymBounded M) (hmat : C.toMatrix = sylvesterHad k) :
    k * 2 ^ k ≤ 2 * b * C.size := by
  have hpow := morgenstern_sylvester_pow_bound C hWF M hM hb hmat
  have hbound : (1 + M) ^ (2 * C.size) ≤ ((2 : R) ^ b) ^ (2 * C.size) :=
    pow_le_pow_left₀ (by linarith) hbM _
  have hpow2 : (2 : R) ^ (k * 2 ^ k) ≤ (2 : R) ^ (b * (2 * C.size)) := by
    simpa [pow_mul] using hpow.trans hbound
  by_contra hlt
  have hgt : b * (2 * C.size) < k * 2 ^ k := by
    have : 2 * b * C.size = b * (2 * C.size) := by ring
    omega
  have hstrict : ((2 : R) ^ (b * (2 * C.size))) < (2 : R) ^ (k * 2 ^ k) :=
    pow_lt_pow_right₀ (by norm_num) hgt
  exact not_lt_of_ge hpow2 hstrict

/-- **Morgenstern Unconditional `Ω(N log N)` Real-Logarithmic Lower Bound
(`morgenstern_sylvester_real_lb`):**
For every well-formed `M`-bounded linear circuit `C : LinFormCirc ℝ (2 ^ k) (2 ^ k)` (`1 ≤ M`)
computing the Walsh–Hadamard transform `sylvesterHad k`,
`((k : ℝ) * (2 ^ k : ℝ)) * Real.log 2 ≤ 2 * (C.size : ℝ) * Real.log (1 + M)` and
`((k : ℝ) * (2 ^ k : ℝ)) / (2 * Real.logb 2 (1 + M)) ≤ C.size`. -/
theorem morgenstern_sylvester_real_lb {k : Nat} (C : LinFormCirc ℝ (2 ^ k) (2 ^ k))
    (hWF : C.WellFormed = true) (M : ℝ) (hM : 1 ≤ M) (hb : C.AllAsymBounded M)
    (hmat : C.toMatrix = sylvesterHad k) :
    ((k : ℝ) * ((2 ^ k : Nat) : ℝ)) * Real.log 2 ≤
        2 * (C.size : ℝ) * Real.log (1 + M) ∧
      ((k : ℝ) * ((2 ^ k : Nat) : ℝ)) / (2 * Real.logb 2 (1 + M)) ≤ (C.size : ℝ) := by
  have hpow := morgenstern_sylvester_pow_bound C hWF M hM hb hmat
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k * 2 ^ k) := by positivity
  have hlog := Real.log_le_log hpos1 hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog1M_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  have h1 : ((k : ℝ) * ((2 ^ k : Nat) : ℝ)) * Real.log 2 ≤
      2 * (C.size : ℝ) * Real.log (1 + M) := by
    simpa [mul_assoc] using hlog
  refine ⟨h1, ?_⟩
  have hdiv_pos : 0 < 2 * Real.logb 2 (1 + M) := by
    rw [Real.logb]
    positivity
  rw [div_le_iff₀ hdiv_pos]
  rw [Real.logb]
  have hre : (C.size : ℝ) * (2 * (Real.log (1 + M) / Real.log 2)) =
      (2 * (C.size : ℝ) * Real.log (1 + M)) / Real.log 2 := by ring
  rw [hre, le_div_iff₀ hlog2_pos]
  exact h1

/-! ## Section 4: Matching `O(N log N)` Fast Walsh–Hadamard Butterfly Circuit -/

/-- Recursive butterfly circuit builder for order `2^k` starting at wire offset `base`
on an input wire map `ins : Fin (2 ^ k) → Nat`. -/
def fastWHTBuild {R : Type} [One R] [Neg R] :
    (k base : Nat) → (Fin (2 ^ k) → Nat) → List (LinFormGate R) × (Fin (2 ^ k) → Nat)
  | 0, _, ins => ([], ins)
  | k + 1, base, ins =>
      let h := 2 ^ k
      let insL : Fin h → Nat := fun i =>
        ins ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))⟩
      let insR : Fin h → Nat := fun i =>
        ins ⟨h + i.val, by
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.add_lt_add_left i.isLt _⟩
      let (gsL, outL) := fastWHTBuild k base insL
      let (gsR, outR) := fastWHTBuild k (base + gsL.length) insR
      let b2 := base + gsL.length + gsR.length
      let adds := (List.finRange h).map fun i => LinFormGate.lin 1 (outL i) 1 (outR i)
      let subs := (List.finRange h).map fun i => LinFormGate.lin 1 (outL i) (-1) (outR i)
      (gsL ++ gsR ++ adds ++ subs, fun j => b2 + j.val)

/-- Fast Walsh–Hadamard butterfly circuit `fastWHTCirc k : LinFormCirc R (2 ^ k) (2 ^ k)`
using unit `{+1, -1}` additions/subtractions and exact size `k * 2 ^ k`. -/
def fastWHTCirc (R : Type) [One R] [Neg R] (k : Nat) : LinFormCirc R (2 ^ k) (2 ^ k) :=
  let res := fastWHTBuild k (2 ^ k) Fin.val
  { gates := res.1, outputs := res.2 }

private theorem fastWHTBuild_spec {R : Type} [CommRing R] :
    ∀ (k base : Nat) (ins : Fin (2 ^ k) → Nat),
      (∀ i : Fin (2 ^ k), ins i < base) →
      let res := fastWHTBuild (R := R) k base ins
      res.1.length = k * 2 ^ k ∧
      (∀ j : Fin (2 ^ k), res.2 j < base + res.1.length) ∧
      linFormGatesValidFrom base res.1 = true ∧
      (∀ g ∈ res.1, ∃ sgn : R, (sgn = 1 ∨ sgn = -1) ∧ ∃ u v, g = .lin 1 u sgn v) ∧
      (∀ (ws : List R) (x : Fin (2 ^ k) → R),
        ws.length = base →
        (∀ i : Fin (2 ^ k), ws.getD (ins i) 0 = x i) →
        ∀ j : Fin (2 ^ k),
          (evalLinFormWiresFrom ws res.1).getD (res.2 j) 0 = (sylvesterHad k *ᵥ x) j)
  | 0, base, ins, hins => by
      refine ⟨by simp [fastWHTBuild], ?_, by simp [fastWHTBuild, linFormGatesValidFrom], ?_, ?_⟩
      · intro j; simpa [fastWHTBuild] using hins j
      · intro g hg; simp [fastWHTBuild] at hg
      · intro ws x _ hws j
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; change j.val < 1 at *; omega)
        subst hj0
        simp only [fastWHTBuild, evalLinFormWiresFrom, List.foldl_nil, Matrix.mulVec, dotProduct,
          sylvesterHad, Matrix.of_apply, one_mul]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · exact hws ⟨0, by decide⟩
        · intro b _ hb
          exfalso; exact hb (Fin.ext (by have := b.isLt; change b.val < 1 at *; omega))
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
  | k + 1, base, ins, hins => by
      dsimp only [fastWHTBuild]
      set h := 2 ^ k
      let insL : Fin h → Nat := fun i =>
        ins ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))⟩
      let insR : Fin h → Nat := fun i =>
        ins ⟨h + i.val, by
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.add_lt_add_left i.isLt _⟩
      have hinsL : ∀ i : Fin h, insL i < base := fun i => hins _
      have ihL := fastWHTBuild_spec (R := R) k base insL hinsL
      dsimp only at ihL
      set resL := fastWHTBuild (R := R) k base insL
      have hinsR : ∀ i : Fin h, insR i < base + resL.1.length := fun i =>
        Nat.lt_of_lt_of_le (hins _) (Nat.le_add_right _ _)
      have ihR := fastWHTBuild_spec (R := R) k (base + resL.1.length) insR hinsR
      dsimp only at ihR
      set resR := fastWHTBuild (R := R) k (base + resL.1.length) insR
      set b2 := base + resL.1.length + resR.1.length
      set adds := (List.finRange h).map fun i => LinFormGate.lin (1 : R) (resL.2 i) 1 (resR.2 i)
      set subs := (List.finRange h).map fun i => LinFormGate.lin (1 : R) (resL.2 i) (-1) (resR.2 i)
      have hlen_adds : adds.length = h := by simp [adds]
      have hlen_subs : subs.length = h := by simp [subs]
      have hlen_all : (resL.1 ++ resR.1 ++ adds ++ subs).length = (k + 1) * 2 ^ (k + 1) := by
        simp only [List.length_append, ihL.1, ihR.1, hlen_adds, hlen_subs]
        rw [Nat.pow_succ, Nat.mul_two]
        have h' : h = 2 ^ k := rfl
        rw [h']; ring
      refine ⟨hlen_all, ?_, ?_, ?_, ?_⟩
      · intro j
        simp only [List.length_append, hlen_adds, hlen_subs]
        have hj := j.isLt
        have h2 : 2 ^ (k + 1) = h + h := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      · rw [linFormGatesValidFrom_append, linFormGatesValidFrom_append,
          linFormGatesValidFrom_append]
        have hvalid_map : ∀ (sgn : R) (off : Nat) (xs : List (Fin h)),
            b2 ≤ base + off →
            linFormGatesValidFrom (base + off)
              (xs.map fun i => LinFormGate.lin (1 : R) (resL.2 i) sgn (resR.2 i)) = true := by
          intro sgn off xs hoff
          induction xs generalizing off with
          | nil => rfl
          | cons i xs ih =>
              simp only [List.map_cons, linFormGatesValidFrom, Bool.and_eq_true]
              refine ⟨?_, ih (off + 1) (by omega)⟩
              simp only [LinFormGate.valid, Bool.and_eq_true, decide_eq_true_eq]
              have hl : resL.2 i < base + resL.1.length := ihL.2.1 i
              have hr : resR.2 i < base + resL.1.length + resR.1.length := ihR.2.1 i
              omega
        have hlenL : base + resL.1.length + resR.1.length = b2 := rfl
        have hlen_L : (resL.1 ++ resR.1).length = resL.1.length + resR.1.length :=
          List.length_append
        simp only [ihL.2.2.1, Bool.true_and, ihR.2.2.1, hlen_L, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · simpa [Nat.add_assoc] using
            hvalid_map 1 (resL.1.length + resR.1.length) (List.finRange h) (by omega)
        · simpa [hlen_L, Nat.add_assoc] using
            hvalid_map (-1) (resL.1.length + resR.1.length + adds.length) (List.finRange h)
              (by omega)
      · intro g hg
        simp only [List.mem_append] at hg
        rcases hg with ((hg | hg) | hg) | hg
        · exact ihL.2.2.2.1 g hg
        · exact ihR.2.2.2.1 g hg
        · simp only [adds, List.mem_map, List.mem_finRange, true_and] at hg
          obtain ⟨i, rfl⟩ := hg
          exact ⟨1, Or.inl rfl, resL.2 i, resR.2 i, rfl⟩
        · simp only [subs, List.mem_map, List.mem_finRange, true_and] at hg
          obtain ⟨i, rfl⟩ := hg
          exact ⟨-1, Or.inr rfl, resL.2 i, resR.2 i, rfl⟩
      · intro ws x hws_len hws j
        let xL : Fin h → R := fun i =>
          x ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))⟩
        let xR : Fin h → R := fun i =>
          x ⟨h + i.val, by
            rw [Nat.pow_succ, Nat.mul_two]
            exact Nat.add_lt_add_left i.isLt _⟩
        set wsL := evalLinFormWiresFrom ws resL.1
        set wsR := evalLinFormWiresFrom wsL resR.1
        set wsA := evalLinFormWiresFrom wsR adds
        have hwsL_len : wsL.length = base + resL.1.length := by
          simp [wsL, evalLinFormWiresFrom_length, hws_len]
        have hwsR_len : wsR.length = b2 := by
          simp [wsR, evalLinFormWiresFrom_length, hwsL_len, b2, Nat.add_assoc]
        have hwsA_len : wsA.length = b2 + h := by
          simp [wsA, evalLinFormWiresFrom_length, hwsR_len, hlen_adds]
        have hxL_out : ∀ i : Fin h, wsL.getD (resL.2 i) 0 = (sylvesterHad k *ᵥ xL) i :=
          ihL.2.2.2.2 ws xL hws_len (fun i => hws _)
        have hwsR_in : ∀ i : Fin h, wsL.getD (insR i) 0 = xR i := fun i => by
          rw [show wsL = evalLinFormWiresFrom ws resL.1 from rfl,
            evalLinFormWiresFrom_prefix ws resL.1 (hws_len ▸ hins _)]
          exact hws _
        have hxR_out : ∀ i : Fin h, wsR.getD (resR.2 i) 0 = (sylvesterHad k *ᵥ xR) i :=
          ihR.2.2.2.2 wsL xR hwsL_len hwsR_in
        have hxL_outR : ∀ i : Fin h, wsR.getD (resL.2 i) 0 = (sylvesterHad k *ᵥ xL) i := fun i => by
          have hlt : resL.2 i < wsL.length := hwsL_len ▸ ihL.2.1 i
          rw [show wsR = evalLinFormWiresFrom wsL resR.1 from rfl,
            evalLinFormWiresFrom_prefix wsL resR.1 hlt]
          exact hxL_out i
        have eval_map_step : ∀ (sgn : R) (w0 : List R) (xs : List (Fin h))
            (hw0 : ∀ i : Fin h, w0.getD (resL.2 i) 0 = (sylvesterHad k *ᵥ xL) i ∧
              w0.getD (resR.2 i) 0 = (sylvesterHad k *ᵥ xR) i)
            (hlb : ∀ i : Fin h, resL.2 i < w0.length ∧ resR.2 i < w0.length)
            {idx : Nat} (hidx : idx < xs.length),
            let gs := xs.map fun i => LinFormGate.lin (1 : R) (resL.2 i) sgn (resR.2 i)
            (evalLinFormWiresFrom w0 gs).getD (w0.length + idx) 0 =
              (sylvesterHad k *ᵥ xL) (xs[idx]'hidx) +
                sgn * (sylvesterHad k *ᵥ xR) (xs[idx]'hidx) := by
          intro sgn w0 xs hw0 hlb idx hidx
          induction xs generalizing w0 idx with
          | nil => simp at hidx
          | cons i xs ih =>
              simp only [List.map_cons, evalLinFormWiresFrom, List.foldl_cons]
              set w1 := w0 ++ [1 * w0.getD (resL.2 i) 0 + sgn * w0.getD (resR.2 i) 0]
              cases idx with
              | zero =>
                  simp only [Nat.add_zero, List.getElem_cons_zero]
                  have hlt : w0.length < w1.length := by simp [w1]
                  change (evalLinFormWiresFrom w1 _).getD w0.length 0 = _
                  rw [evalLinFormWiresFrom_prefix w1 _ hlt]
                  simp only [w1, list_getD_snoc_self, one_mul, (hw0 i).1, (hw0 i).2]
              | succ idx =>
                  have hidx' : idx < xs.length := Nat.lt_of_succ_lt_succ hidx
                  have hw1_len : w1.length = w0.length + 1 := by simp [w1]
                  have hw1_vals : ∀ j' : Fin h,
                      w1.getD (resL.2 j') 0 = (sylvesterHad k *ᵥ xL) j' ∧
                      w1.getD (resR.2 j') 0 = (sylvesterHad k *ᵥ xR) j' := fun j' => by
                    have hl := (hlb j').1; have hr := (hlb j').2
                    simp only [w1, list_getD_append_left w0 _ 0 hl,
                      list_getD_append_left w0 _ 0 hr, (hw0 j').1, (hw0 j').2, and_self]
                  have hlb1 : ∀ j' : Fin h, resL.2 j' < w1.length ∧ resR.2 j' < w1.length :=
                    fun j' => ⟨by rw [hw1_len]; exact Nat.lt_succ_of_lt (hlb j').1,
                      by rw [hw1_len]; exact Nat.lt_succ_of_lt (hlb j').2⟩
                  have hrec := ih w1 hw1_vals hlb1 (idx := idx) hidx'
                  rw [hw1_len, Nat.add_assoc, Nat.add_comm 1 idx] at hrec
                  exact hrec
        rw [evalLinFormWiresFrom_append, evalLinFormWiresFrom_append, evalLinFormWiresFrom_append]
        have hlbR : ∀ i : Fin h, resL.2 i < wsR.length ∧ resR.2 i < wsR.length := fun i =>
          ⟨by rw [hwsR_len]; exact Nat.lt_of_lt_of_le (ihL.2.1 i) (Nat.le_add_right _ _),
           by rw [hwsR_len]; exact ihR.2.1 i⟩
        have hadd_sum : (sylvesterHad (R := R) (k + 1) *ᵥ x) j =
            (sylvesterHad k *ᵥ xL) ⟨j.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
            (if h ≤ j.val then (-1 : R) else 1) *
              (sylvesterHad k *ᵥ xR) ⟨j.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
          rw [Matrix.mulVec, dotProduct]
          simp only [sylvesterHad, Matrix.of_apply]
          rw [sum_fin_pow_two_split k]
          simp only [Matrix.mulVec, dotProduct, xL, xR]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmt : t.val % 2 ^ k = t.val := Nat.mod_eq_of_lt t.isLt
          have hnt : ¬ 2 ^ k ≤ t.val := not_le.mpr t.isLt
          have hmt2 : (2 ^ k + t.val) % 2 ^ k = t.val := by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt t.isLt]
          have hgt2 : 2 ^ k ≤ 2 ^ k + t.val := Nat.le_add_right _ _
          have ht1 : (⟨t.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ k)) = t :=
            Fin.ext hmt
          have ht2 :
              (⟨(2 ^ k + t.val) % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ k)) =
                t := Fin.ext hmt2
          by_cases hj : h ≤ j.val
          · have hj' : 2 ^ k ≤ j.val := hj
            simp only [hj, hj', hnt, hgt2, and_false, and_true, ↓reduceIte, ht1, ht2]
            ring
          · have hj' : ¬ 2 ^ k ≤ j.val := hj
            simp only [hj, hj', hnt, hgt2, false_and, ↓reduceIte, ht1, ht2]
            ring
        rw [hadd_sum]
        by_cases hj : j.val < h
        · have hj_not : ¬ h ≤ j.val := not_le.mpr hj
          simp only [hj_not, ↓reduceIte]
          have hsubs_lt : b2 + j.val < wsA.length := by rw [hwsA_len]; omega
          rw [evalLinFormWiresFrom_prefix wsA subs hsubs_lt]
          have hev := eval_map_step (1 : R) wsR (List.finRange h)
            (fun i => ⟨hxL_outR i, hxR_out i⟩) hlbR (idx := j.val) (by simp [hj])
          rw [hwsR_len] at hev
          have hidx_eq : (List.finRange h)[j.val]'(by simp [hj]) =
              ⟨j.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
            simp [List.getElem_finRange, Nat.mod_eq_of_lt hj]
          rw [hidx_eq, one_mul] at hev
          simpa [wsA, adds] using hev
        · have hj_ge : h ≤ j.val := Nat.le_of_not_lt hj
          simp only [hj_ge, ↓reduceIte]
          have h2 : 2 ^ (k + 1) = h + h := by rw [Nat.pow_succ, Nat.mul_two]
          have hj_sub : j.val - h < h := by have := j.isLt; omega
          have heq_idx : b2 + j.val = wsA.length + (j.val - h) := by
            rw [hwsA_len]; omega
          rw [heq_idx]
          have hev := eval_map_step (-1 : R) wsA (List.finRange h)
            (fun i => by
              have hlt : resL.2 i < wsA.length ∧ resR.2 i < wsA.length :=
                ⟨Nat.lt_of_lt_of_le (hlbR i).1 (by rw [hwsA_len, hwsR_len]; exact Nat.le_add_right _ _),
                 Nat.lt_of_lt_of_le (hlbR i).2 (by rw [hwsA_len, hwsR_len]; exact Nat.le_add_right _ _)⟩
              have hl1 : resL.2 i < wsR.length := (hlbR i).1
              have hr1 : resR.2 i < wsR.length := (hlbR i).2
              exact ⟨by rw [show wsA = evalLinFormWiresFrom wsR adds from rfl,
                evalLinFormWiresFrom_prefix wsR adds hl1, hxL_outR i],
                by rw [show wsA = evalLinFormWiresFrom wsR adds from rfl,
                  evalLinFormWiresFrom_prefix wsR adds hr1, hxR_out i]⟩)
            (fun i => ⟨Nat.lt_of_lt_of_le (hlbR i).1
              (by rw [hwsA_len, hwsR_len]; exact Nat.le_add_right _ _),
              Nat.lt_of_lt_of_le (hlbR i).2
              (by rw [hwsA_len, hwsR_len]; exact Nat.le_add_right _ _)⟩)
            (idx := j.val - h) (by simp [hj_sub])
          have hmod : j.val % h = j.val - h := by
            rw [Nat.mod_eq_sub_mod hj_ge, Nat.mod_eq_of_lt hj_sub]
          have hidx_eq : (List.finRange h)[j.val - h]'(by simp [hj_sub]) =
              ⟨j.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
            simp [List.getElem_finRange, hmod]
          rw [hidx_eq] at hev
          simpa [wsA, subs] using hev

/-- **Fast Walsh–Hadamard Butterfly Upper Bound (`fastWHTCirc_spec`):**
`fastWHTCirc k` is well-formed, uses `size = k * 2 ^ k` unit `{+1, -1}` linear gates
(`AllAsymBounded 1`), computes `sylvesterHad k *ᵥ x` on every input vector `x`, and realizes
`toMatrix = sylvesterHad k`. -/
theorem fastWHTCirc_spec {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (k : Nat) :
    let W := fastWHTCirc R k
    W.WellFormed = true ∧
    W.size = k * 2 ^ k ∧
    W.AllAsymBounded 1 ∧
    W.toMatrix = sylvesterHad k ∧
    (∀ x : Fin (2 ^ k) → R, W.evalVec x = sylvesterHad k *ᵥ x) := by
  have hsp := fastWHTBuild_spec (R := R) k (2 ^ k) Fin.val (fun i => i.isLt)
  dsimp only at hsp
  have hWF : (fastWHTCirc R k).WellFormed = true := by
    simp only [fastWHTCirc, LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    exact ⟨hsp.2.2.1, fun j => decide_eq_true (hsp.2.1 j)⟩
  have hbnd : (fastWHTCirc R k).AllAsymBounded 1 := by
    intro g hg
    obtain ⟨sgn, hsgn, u, v, rfl⟩ := hsp.2.2.2.1 g hg
    left
    refine ⟨by simp, ?_⟩
    rcases hsgn with rfl | rfl <;> simp
  have heval : ∀ x : Fin (2 ^ k) → R, (fastWHTCirc R k).evalVec x = sylvesterHad k *ᵥ x := by
    intro x
    ext j
    apply hsp.2.2.2.2 (initWireVals x) x (by simp [initWireVals])
    intro i
    simp [initWireVals, List.getD_eq_getElem?_getD, List.getElem_finRange]
  have hmat : (fastWHTCirc R k).toMatrix = sylvesterHad k := by
    ext i j
    let e : Fin (2 ^ k) → R := fun t => if t = j then 1 else 0
    have h1 := congrArg (fun v : Fin (2 ^ k) → R => v i) (heval e)
    rw [LinFormCirc.evalVec_eq_mulVec _ hWF] at h1
    simpa [Matrix.mulVec, dotProduct, e] using h1
  exact ⟨hWF, hsp.1, hbnd, hmat, heval⟩

/-- **Tight `Θ(N log N)` Morgenstern Dichotomy (`morgenstern_sylvester_theta_n_log_n`):**
For unit-bounded linear circuits (`M = 1`), the Fast Walsh–Hadamard butterfly achieves
`size = k * 2 ^ k`, while every well-formed unit-bounded circuit computing `sylvesterHad k`
requires `k * 2 ^ k ≤ 2 * C.size`. -/
theorem morgenstern_sylvester_theta_n_log_n {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Nat) :
    (fastWHTCirc R k).size = k * 2 ^ k ∧
    (fastWHTCirc R k).toMatrix = sylvesterHad k ∧
    (∀ C : LinFormCirc R (2 ^ k) (2 ^ k),
      C.WellFormed = true → C.AllAsymBounded 1 → C.toMatrix = sylvesterHad k →
      k * 2 ^ k ≤ 2 * C.size) := by
  have hw := fastWHTCirc_spec (R := R) k
  exact ⟨hw.2.1, hw.2.2.2.1, fun C hWF hb hm => morgenstern_sylvester_unit_lb C hWF hb hm⟩

/-! ## Section 5: Unbounded-Coefficient `O(N)` Scaling Contrast -/

/-- Unary diagonal scaling circuit `diagScaleCirc c` of size `N` computing
`Matrix.diagonal c *ᵥ x` in `N` linear gates `.lin (c i) i 0 0`. -/
def diagScaleCirc {R : Type} [Zero R] {N : Nat} (c : Fin N → R) : LinFormCirc R N N where
  gates   := (List.finRange N).map fun i => LinFormGate.lin (c i) i.val 0 0
  outputs := fun i => N + i.val

/-- Specification of `diagScaleCirc`: well-formed with exact `size = N` and
`toMatrix = Matrix.diagonal c`. -/
theorem diagScaleCirc_spec {R : Type} [CommRing R] {N : Nat} (c : Fin N → R) :
    let D := diagScaleCirc c
    D.WellFormed = true ∧
    D.size = N ∧
    D.toMatrix = Matrix.diagonal c ∧
    (∀ x : Fin N → R, D.evalVec x = fun i => c i * x i) := by
  have hWF : (diagScaleCirc c).WellFormed = true := by
    simp only [diagScaleCirc, LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, decide_eq_true_eq, List.length_map, List.length_finRange, true_implies]
    refine ⟨?_, fun j => by omega⟩
    have hsub : ∀ (k : Nat) (xs : List (Fin N)),
        (∀ i ∈ xs, i.val < N + k) →
        linFormGatesValidFrom (N + k)
          (xs.map fun i => LinFormGate.lin (c i) i.val 0 0) = true := by
      intro k xs hxs
      induction xs generalizing k with
      | nil => rfl
      | cons i xs ih =>
          have hi := hxs i List.mem_cons_self
          simp only [List.map_cons, linFormGatesValidFrom, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · simp only [LinFormGate.valid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hi, by omega⟩
          · rw [Nat.add_assoc]
            exact ih (k + 1) (fun j hj => by
              have := hxs j (List.mem_cons_of_mem i hj); omega)
    simpa using hsub 0 (List.finRange N) (fun i _ => i.isLt)
  have heval : ∀ x : Fin N → R, (diagScaleCirc c).evalVec x = fun i => c i * x i := by
    intro x
    ext i
    dsimp only [diagScaleCirc, LinFormCirc.evalVec]
    set gs := (List.finRange N).map fun j => LinFormGate.lin (c j) j.val (0 : R) 0
    have hprefix_in : ∀ (ws : List R) (xs : List (Fin N)),
        ws.length ≥ N →
        (∀ t : Fin N, ws.getD t.val 0 = x t) →
        ∀ (idx : Nat) (hidx : idx < xs.length),
          (evalLinFormWiresFrom ws
            (xs.map fun j => LinFormGate.lin (c j) j.val (0 : R) 0)).getD (ws.length + idx) 0 =
              c (xs[idx]'hidx) * x (xs[idx]'hidx) := by
      intro ws xs hws hx_ws idx hidx
      induction xs generalizing ws idx with
      | nil => simp at hidx
      | cons j xs ih =>
          simp only [List.map_cons, evalLinFormWiresFrom, List.foldl_cons]
          set ws1 := ws ++ [c j * ws.getD j.val 0 + 0 * ws.getD 0 0]
          cases idx with
          | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              change (evalLinFormWiresFrom ws1 _).getD ws.length 0 = _
              rw [evalLinFormWiresFrom_prefix ws1 _ (by simp [ws1])]
              dsimp only [ws1]
              rw [list_getD_snoc_self, hx_ws j, zero_mul, add_zero]
          | succ idx =>
              have hidx' : idx < xs.length := Nat.lt_of_succ_lt_succ hidx
              have hlen1 : ws1.length = ws.length + 1 := by simp [ws1]
              have hx1 : ∀ t : Fin N, ws1.getD t.val 0 = x t := fun t => by
                have ht : t.val < ws.length := lt_of_lt_of_le t.isLt hws
                rw [show ws1 = _ from rfl, list_getD_append_left ws _ 0 ht, hx_ws t]
              have hrec := ih ws1 (by omega) hx1 idx hidx'
              rw [hlen1, Nat.add_assoc, Nat.add_comm 1 idx] at hrec
              exact hrec
    have h0_len : (initWireVals x).length ≥ N := by simp [initWireVals]
    have h0_in : ∀ t : Fin N, (initWireVals x).getD t.val 0 = x t := fun t => by
      simp [initWireVals, List.getD_eq_getElem?_getD, List.getElem_finRange]
    have hres := hprefix_in (initWireVals x) (List.finRange N) h0_len h0_in i.val
      (by simp [i.isLt])
    simp only [initWireVals, List.length_map, List.length_finRange, List.getElem_finRange] at hres
    simpa [initWireVals] using hres
  have hmat : (diagScaleCirc c).toMatrix = Matrix.diagonal c := by
    ext i j
    let e : Fin N → R := fun t => if t = j then 1 else 0
    have h1 := congrArg (fun v : Fin N → R => v i) (heval e)
    rw [LinFormCirc.evalVec_eq_mulVec _ hWF] at h1
    simpa [Matrix.mulVec, dotProduct, e, Matrix.diagonal_apply] using h1
  exact ⟨hWF, by simp [diagScaleCirc, LinFormCirc.size], hmat, heval⟩

/-- **Bounded vs. Unbounded Linear Complexity Separation (`morgenstern_bounded_vs_unbounded_contrast`):**
The scaled identity `(2 ^ k : ℝ) • 1` has `det = (2 : ℝ) ^ (k * 2 ^ k)`:
1. With **unbounded scalars**, `diagScaleCirc (fun _ => (2 ^ k : ℝ))` computes it in linear
   size `N = 2 ^ k`.
2. With **bounded scalars (`|c| ≤ M`, `1 ≤ M`)**, any linear circuit whose output matrix achieves
   the same determinant magnitude `2 ^ (k * 2 ^ k)` requires
   `((k : ℝ) * (2 ^ k : ℝ)) * Real.log 2 ≤ (C.size : ℝ) * Real.log (1 + M)`, i.e., `Ω(N log N)`. -/
theorem morgenstern_bounded_vs_unbounded_contrast (k : Nat) :
    let N := 2 ^ k
    let D := diagScaleCirc (fun _ : Fin N => ((2 ^ k : Nat) : ℝ))
    D.WellFormed = true ∧
    D.size = N ∧
    Matrix.det D.toMatrix = (2 : ℝ) ^ (k * N) ∧
    (∀ (C : LinFormCirc ℝ N N) (M : ℝ),
      C.WellFormed = true → 1 ≤ M → C.AllAsymBounded M →
      |Matrix.det C.toMatrix| = (2 : ℝ) ^ (k * N) →
      ((k : ℝ) * (N : ℝ)) * Real.log 2 ≤ (C.size : ℝ) * Real.log (1 + M)) := by
  have hd := diagScaleCirc_spec (fun _ : Fin (2 ^ k) => ((2 ^ k : Nat) : ℝ))
  dsimp only at hd
  refine ⟨hd.1, hd.2.1, ?_, ?_⟩
  · rw [hd.2.2.1, Matrix.det_diagonal]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k (2 ^ k)]
  · intro C M hWF hM hb hdet
    have hm := morgenstern_det_asym_bound C hWF M hM hb
    rw [hdet] at hm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k * 2 ^ k) := by positivity
    have hlog := Real.log_le_log hpos hm
    rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlog
    simpa [mul_assoc] using hlog

end PNP.MorgensternBoundedCoeffLinearLB
