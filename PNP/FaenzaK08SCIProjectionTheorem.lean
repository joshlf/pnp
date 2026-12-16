/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import PNP.FaenzaK08OrbitopeDigraphCore
import PNP.FaenzaK08ExtendedFormulationCore
import Mathlib.Tactic.NormNum

/-!
# Shifted-Column Inequality Projection Theorem and Refutations

This module formalizes Section 4 (`Theorems 11` and `12`) of Yuri Faenza and Volker Kaibel,
*"Extended Formulations for Packing and Partitioning Orbitopes"*, *Mathematics of Operations
Research* **34**(3):686–697 (2009), `doi:10.1287/moor.1090.0392`, `arXiv:0806.0233v1`, together
with machine-checked refutations of all seven published errata and the `q = 1` sharpness boundary:

1. **Shifted-Column Inequality Systems `Q_{p,q}` and `Q^{=}_{p,q}` (`Section 1`, `[FaenzaK08-E5]`):**
   - Defines shifted columns `S(Γ)` via directed `(ℓ, ℓ)-(i - 1, j - 1)`-paths in `D_{p,q}`
     (`i ≥ 2, j ≥ 2, ℓ ≥ 1`), the polytopes `Q_{p,q}` and `Q^{=}_{p,q}`, and their finite
     rational `H`-representations (`IsRationalPolyhedron`).
   - Proves `O^{\le}_{p,q} ⊆ Q_{p,q}` (`packingOrbitope_subset_Q`) and `O^{=}_{p,q} ⊆ Q^{=}_{p,q}`
     directly from `Theorem 6`, `Remark 3`, and `Lemma 2(1)` with zero external black boxes.
2. **Greedy Flow `greedyFlow` and Repaired Backwards Residual Path (`Section 2`, `Theorem 12`,
   `[FaenzaK08-E4]`, `[FaenzaK08-E7]`):**
   - Constructs the unique unit `s-t`-flow `y ∈ F_{p,q}` satisfying capacity bound `(5)` and
     greedy saturation `(20)` by forward row-by-row recursion (`greedyNodeFlow` / `greedyFlow`).
   - Constructs the repaired backwards residual path `residualBackPath` that stops at column `0`
     or at a diagonal node `(k, k)` whose incoming diagonal arc is saturated (`y(k-1,k-1)↘ = x_{k,k}`),
     handles all boundary cases (`i = j`, `i = 1`, `j = 1`, `j = q(i)`), uses repaired
     `Lemma 2(2)` (`[FaenzaK08-E7]`), and proves `Theorem 12`: `∀ x ∈ Q_{p,q}, (x, greedyFlow x) ∈ P_{p,q}`.
3. **Complete Linear Description `O^{\le}_{p,q} = Q_{p,q}` and `O^{=}_{p,q} = Q^{=}_{p,q}`
   (`Section 3`, `Theorem 11`):**
   - Combines `Theorem 6`, `Corollary 8`, `packingOrbitope_subset_Q`, and `Theorem 12` to prove
     `Theorem 11` and `IsIntegerPolyhedron` for `Q_{p,q}` and `Q^{=}_{p,q}`.
4. **Concrete Refutations & Sharpness Witnesses (`Section 4`, `[FaenzaK08-E1..E7]`, `[FaenzaK08-P2-1]`):**
   - Machine-checked counterexamples refuting the literal published misstatements in `Remark 1`,
     `Lemma 2(2)`, `Theorem 4` (all-negative objective), `Theorem 6` (multi-one column),
     `Theorem 10` (`w_{1,1} = 1` face and `q = 1` count equality), and `Theorem 12` (unguarded
     diagonal stopping).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08OrbitopeDigraphCore
open PNP.FaenzaK08ExtendedFormulationCore

namespace PNP.FaenzaK08SCIProjectionTheorem

/-! ## Section 1: Shifted-Column Systems `Q_{p,q}`, `Q^{=}_{p,q}` and `O^{\le}_{p,q} ⊆ Q_{p,q}` -/

section ShiftedColumnSystem

/-- Predicate characterizing when `S ⊆ I_{p,q}` is a shifted column associated to `e = (i, j) ∈ I_{p,q}`
(Section 2, p. 4): `2 ≤ j` and `S = S(Γ)` for some `(ℓ, ℓ)-(i - 1, j - 1)`-path `Γ` in `D_{p,q}`
with `1 ≤ ℓ`. -/
def IsShiftedColumnFor {p q : ℕ} (e : Idx p q) (S : Finset (Idx p q)) : Prop :=
  2 ≤ e.col ∧ ∃ Γ : GridPath p q,
    Γ.startNode.row = Γ.startNode.col ∧ 1 ≤ Γ.startNode.col ∧
    Γ.endNode = e.diagTail ∧ Γ.sIdxSet = S

/-- **Shifted-column inequality system `Q_{p,q}` (Section 4, p. 13):** nonnegativity `x ≥ 0`,
row-sum inequalities `x(row_i) ≤ 1`, and all shifted-column inequalities `x(bar_{i,j}) ≤ x(S)`
for `(i, j) ∈ I_{p,q}` with `j ≥ 2`. -/
def InQ (p q : ℕ) (x : Idx p q → ℚ) : Prop :=
  (∀ e : Idx p q, 0 ≤ x e) ∧
  (∀ i : ℕ, ∑ e ∈ rowSet p q i, x e ≤ 1) ∧
  (∀ (e : Idx p q) (S : Finset (Idx p q)),
    IsShiftedColumnFor e S → ∑ u ∈ barSet p q e.row e.col, x u ≤ ∑ u ∈ S, x u)

/-- **Shifted-column polytope `Q_{p,q} ⊆ ℚ^{I_{p,q}}`.** -/
def PolytopeQ (p q : ℕ) : Set (Idx p q → ℚ) :=
  {x | InQ p q x}

/-- **Partitioning shifted-column system `Q^{=}_{p,q}`:** `x ∈ Q_{p,q}` with row-sum equations
`x(row_i) = 1` for all `i ∈ [p]`. -/
def InQEq (p q : ℕ) (x : Idx p q → ℚ) : Prop :=
  InQ p q x ∧ ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, x e = 1

/-- **Partitioning shifted-column polytope `Q^{=}_{p,q} ⊆ ℚ^{I_{p,q}}`.** -/
def PolytopeQEq (p q : ℕ) : Set (Idx p q → ℚ) :=
  {x | InQEq p q x}

/-- Helper: indicator sum `∑ e, (if e ∈ S then 1 else 0) * x e = ∑ e ∈ S, x e`. -/
private theorem sum_ite_one_idx {p q : ℕ} (S : Finset (Idx p q)) (x : Idx p q → ℚ) :
    (∑ e : Idx p q, (if e ∈ S then (1 : ℚ) else 0) * x e) = ∑ e ∈ S, x e := by
  have hc : (∑ e : Idx p q, (if e ∈ S then (1 : ℚ) else 0) * x e) =
      ∑ e : Idx p q, if e ∈ S then x e else 0 :=
    Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [hc, ← Finset.sum_filter]
  have hf : (Finset.univ : Finset (Idx p q)).filter (fun e => e ∈ S) = S := by ext e; simp
  rw [hf]

/-- Helper: build the finite list of linear inequalities defining `packIdx p q '' PolytopeQ p q`. -/
private theorem polytopeQ_eq_list (p q : ℕ) :
    ∃ L : List (LinIneq (Fintype.card (Idx p q))),
      packIdx p q '' PolytopeQ p q = {v | ∀ ineq ∈ L, ineq.coeff ⬝ᵥ v ≤ ineq.rhs} := by
  classical
  let d := Fintype.card (Idx p q)
  let negX (e : Idx p q) : LinIneq d :=
    ⟨packIdx p q (fun u => if u = e then -1 else 0), 0⟩
  let rowLe (i : ℕ) : LinIneq d :=
    ⟨packIdx p q (fun u => if u ∈ rowSet p q i then 1 else 0), 1⟩
  let sciIneq (es : Idx p q × Finset (Idx p q)) : LinIneq d :=
    ⟨packIdx p q (fun u =>
      (if u ∈ barSet p q es.1.row es.1.col then (1 : ℚ) else 0) -
      (if u ∈ es.2 then (1 : ℚ) else 0)), 0⟩
  let sciPairs : Finset (Idx p q × Finset (Idx p q)) :=
    Finset.univ.filter fun es => IsShiftedColumnFor es.1 es.2
  let L : List (LinIneq d) :=
    Finset.univ.toList.map negX ++
    (Finset.Icc 1 p).toList.map rowLe ++
    sciPairs.toList.map sciIneq
  refine ⟨L, ?_⟩
  ext v
  let x := (packIdx p q).symm v
  have hxv : packIdx p q x = v := (packIdx p q).apply_symm_apply v
  rw [← hxv]
  simp only [(packIdx p q).injective.mem_set_image, PolytopeQ, Set.mem_ofPred_eq]
  have hneg_eval : ∀ e : Idx p q, (negX e).coeff ⬝ᵥ packIdx p q x = -x e := by
    intro e
    rw [dotProduct_packIdx, Finset.sum_eq_single e]
    · simp
    · intro u _ hne; simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ e))
  have hrow_eval : ∀ i : ℕ, (rowLe i).coeff ⬝ᵥ packIdx p q x = ∑ u ∈ rowSet p q i, x u := by
    intro i; rw [dotProduct_packIdx]; exact sum_ite_one_idx (rowSet p q i) x
  have hsci_eval : ∀ es : Idx p q × Finset (Idx p q),
      (sciIneq es).coeff ⬝ᵥ packIdx p q x =
        (∑ u ∈ barSet p q es.1.row es.1.col, x u) - ∑ u ∈ es.2, x u := by
    intro es
    rw [dotProduct_packIdx]
    calc _ = (∑ u : Idx p q, (if u ∈ barSet p q es.1.row es.1.col then (1 : ℚ) else 0) * x u) -
          (∑ u : Idx p q, (if u ∈ es.2 then (1 : ℚ) else 0) * x u) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = _ := by rw [sum_ite_one_idx, sum_ite_one_idx]
  constructor
  · intro hx ineq hineq
    simp only [L, sciPairs, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      Finset.mem_Icc, Finset.mem_filter, true_and] at hineq
    rcases hineq with (⟨e, rfl⟩ | ⟨i, _, rfl⟩) | ⟨es, hsci, rfl⟩
    · rw [hneg_eval]; linarith [hx.1 e]
    · rw [hrow_eval]; exact hx.2.1 i
    · rw [hsci_eval]; linarith [hx.2.2 es.1 es.2 hsci]
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · intro e
      have h := hv (negX e) (by simp [L])
      rw [hneg_eval] at h; linarith
    · intro i
      by_cases hi : 1 ≤ i ∧ i ≤ p
      · have h := hv (rowLe i) (by
          simp only [L, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_Icc]
          left; right; exact ⟨i, hi, rfl⟩)
        rw [hrow_eval] at h; exact h
      · have hemp : rowSet p q i = ∅ := by
          ext e; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
          intro hr; exact hi ⟨hr ▸ e.row_pos, hr ▸ e.row_le⟩
        simp [hemp]
    · intro e S hsci
      have hmem : sciIneq (e, S) ∈ L := by
        simp only [L, sciPairs, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_filter, Finset.mem_univ, true_and]
        right; exact ⟨(e, S), hsci, rfl⟩
      have h := hv (sciIneq (e, S)) hmem
      rw [hsci_eval] at h; linarith

/-- `Q_{p,q}` is a rational polyhedron (`IsRationalPolyhedron`). -/
theorem polytopeQ_isRationalPolyhedron (p q : ℕ) :
    IsRationalPolyhedron (packIdx p q '' PolytopeQ p q) := by
  obtain ⟨L, hL⟩ := polytopeQ_eq_list p q
  rw [hL]
  exact isRationalPolyhedron_of_list L

/-- `Q^{=}_{p,q}` is a rational polyhedron (`IsRationalPolyhedron`). -/
theorem polytopeQEq_isRationalPolyhedron (p q : ℕ) :
    IsRationalPolyhedron (packIdx p q '' PolytopeQEq p q) := by
  obtain ⟨LQ, hLQ⟩ := polytopeQ_eq_list p q
  let d := Fintype.card (Idx p q)
  let rowGe (i : ℕ) : LinIneq d :=
    ⟨packIdx p q (fun u => if u ∈ rowSet p q i then -1 else 0), -1⟩
  let L : List (LinIneq d) := LQ ++ (Finset.Icc 1 p).toList.map rowGe
  have hset : packIdx p q '' PolytopeQEq p q = {v | ∀ ineq ∈ L, ineq.coeff ⬝ᵥ v ≤ ineq.rhs} := by
    ext v
    let x := (packIdx p q).symm v
    have hxv : packIdx p q x = v := (packIdx p q).apply_symm_apply v
    rw [← hxv]
    have hQ_iff : x ∈ PolytopeQ p q ↔ ∀ ineq ∈ LQ, ineq.coeff ⬝ᵥ packIdx p q x ≤ ineq.rhs := by
      have hmem := Set.ext_iff.mp hLQ (packIdx p q x)
      simpa [(packIdx p q).injective.mem_set_image] using hmem
    have hge_eval : ∀ i : ℕ, (rowGe i).coeff ⬝ᵥ packIdx p q x = -(∑ u ∈ rowSet p q i, x u) := by
      intro i
      rw [dotProduct_packIdx]
      calc _ = ∑ u : Idx p q, -((if u ∈ rowSet p q i then (1 : ℚ) else 0) * x u) :=
            Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        _ = -(∑ u : Idx p q, (if u ∈ rowSet p q i then (1 : ℚ) else 0) * x u) :=
            Finset.sum_neg_distrib _
        _ = -(∑ u ∈ rowSet p q i, x u) := by rw [sum_ite_one_idx]
    simp only [(packIdx p q).injective.mem_set_image, PolytopeQEq, InQEq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxQ, hrows⟩ ineq hineq
      simp only [L, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_Icc] at hineq
      rcases hineq with hl | ⟨i, ⟨hi1, hip⟩, rfl⟩
      · exact hQ_iff.mp hxQ ineq hl
      · rw [hge_eval, hrows i hi1 hip]
    · intro hv
      have hxQ : x ∈ PolytopeQ p q := hQ_iff.mpr fun ineq hl => hv ineq (List.mem_append_left _ hl)
      refine ⟨hxQ, fun i hi1 hip => ?_⟩
      have hle := hxQ.2.1 i
      have hge := hv (rowGe i) (List.mem_append_right _ (List.mem_map_of_mem
        (Finset.mem_toList.mpr (Finset.mem_Icc.mpr ⟨hi1, hip⟩))))
      rw [hge_eval] at hge
      linarith
  rw [hset]
  exact isRationalPolyhedron_of_list L

/-- Extend a directed path `Γ` ending at `e.diagTail = (e.row - 1, e.col - 1)` by one diagonal arc
to end at `e = (e.row, e.col)`. -/
def snocDiag {p q : ℕ} (Γ : GridPath p q) (e : Idx p q)
    (hend : Γ.endNode = e.diagTail) : GridPath p q where
  startRow := Γ.startRow
  endRow := e.row
  start_le_end := by
    have hr := congrArg GridNode.row hend
    simp only [GridPath.endNode, Idx.diagTail] at hr
    have := Γ.start_le_end
    omega
  end_le_p := e.row_le
  col r h1 h2 := if h : r ≤ Γ.endRow then Γ.col r h1 h else e.col
  col_le_row r h1 h2 := by
    split_ifs with h
    · exact Γ.col_le_row r h1 h
    · have hr := congrArg GridNode.row hend
      simp only [GridPath.endNode, Idx.diagTail] at hr
      have := e.row_pos; have := e.col_le_row
      omega
  col_le_q r h1 h2 := by
    split_ifs with h
    · exact Γ.col_le_q r h1 h
    · exact e.col_le_q
  step r h1 h2 := by
    have hr := congrArg GridNode.row hend
    have hc := congrArg GridNode.col hend
    simp only [GridPath.endNode, Idx.diagTail] at hr hc
    have hpos := e.row_pos
    have hcpos := e.col_pos
    by_cases hlt : r + 1 ≤ Γ.endRow
    · have hrle : r ≤ Γ.endRow := by omega
      simp only [hlt, hrle, ↓reduceDIte]
      exact Γ.step r h1 hlt
    · have hreq : r = Γ.endRow := by omega
      have hrle : r ≤ Γ.endRow := le_of_eq hreq
      simp only [hlt, hrle, ↓reduceDIte]
      right
      have hcol_eq : Γ.col r h1 hrle = e.col - 1 := by
        calc Γ.col r h1 hrle = Γ.col Γ.endRow Γ.start_le_end le_rfl := by congr 1
          _ = e.col - 1 := hc
      omega

/-- `snocDiag` preserves `startNode`. -/
theorem snocDiag_startNode {p q : ℕ} (Γ : GridPath p q) (e : Idx p q)
    (hend : Γ.endNode = e.diagTail) : (snocDiag Γ e hend).startNode = Γ.startNode := by
  ext
  · rfl
  · simp only [GridPath.startNode, snocDiag, Γ.start_le_end, ↓reduceDIte]

/-- `snocDiag` has `endNode = e.toGridNode`. -/
theorem snocDiag_endNode {p q : ℕ} (Γ : GridPath p q) (e : Idx p q)
    (hend : Γ.endNode = e.diagTail) : (snocDiag Γ e hend).endNode = e.toGridNode := by
  have hr := congrArg GridNode.row hend
  simp only [GridPath.endNode, Idx.diagTail] at hr
  have hnot : ¬ (e.row ≤ Γ.endRow) := by have := e.row_pos; omega
  ext
  · rfl
  · simp only [GridPath.endNode, snocDiag, Idx.toGridNode, hnot, ↓reduceDIte]

/-- Extending a path by one diagonal arc leaves `S(Γ)` unchanged: `(snocDiag Γ e hend).sIdxSet = Γ.sIdxSet`. -/
theorem snocDiag_sIdxSet {p q : ℕ} (Γ : GridPath p q) (e : Idx p q)
    (hend : Γ.endNode = e.diagTail) : (snocDiag Γ e hend).sIdxSet = Γ.sIdxSet := by
  have hr := congrArg GridNode.row hend
  have hc := congrArg GridNode.col hend
  simp only [GridPath.endNode, Idx.diagTail] at hr hc
  have hpos := e.row_pos
  have hcpos := e.col_pos
  have hstart_le : Γ.startRow ≤ e.row - 1 := hr ▸ Γ.start_le_end
  ext u
  simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Idx.toGridNode]
  dsimp only [snocDiag]
  constructor
  · rintro ⟨h1, h2, hcol, hsr | ⟨hprev, hprev_eq⟩⟩
    · have hle : u.row ≤ Γ.endRow := by omega
      simp only [hle, ↓reduceDIte] at hcol
      exact ⟨h1, hle, hcol, Or.inl hsr⟩
    · by_cases hle : u.row ≤ Γ.endRow
      · have hple : u.row - 1 ≤ Γ.endRow := by omega
        simp only [hle, hple, ↓reduceDIte] at hcol hprev_eq
        exact ⟨h1, hle, hcol, Or.inr ⟨hprev, hprev_eq⟩⟩
      · exfalso
        have hureq : u.row = e.row := by omega
        have hple : u.row - 1 ≤ Γ.endRow := by omega
        simp only [hle, hple, ↓reduceDIte] at hcol hprev_eq
        have hpeq : Γ.col (u.row - 1) hprev hple = e.col - 1 := by
          calc Γ.col (u.row - 1) hprev hple = Γ.col Γ.endRow Γ.start_le_end le_rfl := by
                congr 1; omega
            _ = e.col - 1 := hc
        omega
  · rintro ⟨h1, h2, hcol, hsr | ⟨hprev, hprev_eq⟩⟩
    · have hle : u.row ≤ e.row := by omega
      refine ⟨h1, hle, by simp only [h2, ↓reduceDIte]; exact hcol, Or.inl hsr⟩
    · have hle : u.row ≤ e.row := by omega
      have hple : u.row - 1 ≤ Γ.endRow := by omega
      refine ⟨h1, hle, by simp only [h2, ↓reduceDIte]; exact hcol, Or.inr ⟨hprev, ?_⟩⟩
      simp only [hple, ↓reduceDIte]
      exact hprev_eq

/-- **Explicit `0`-BB inclusion `O^{\le}_{p,q} ⊆ Q_{p,q}` (Section 4, `[FaenzaK08-E5]`):**
Every point `x ∈ O^{\le}_{p,q}` lifts via `Theorem 6` to `(x, y) ∈ P_{p,q}` and satisfies every
shifted-column inequality directly by `Remark 3` and `Lemma 2(1)`. -/
theorem packingOrbitope_subset_Q {p q : ℕ} (hpq : q ≤ p) :
    PackingOrbitope p q ⊆ PolytopeQ p q := by
  intro x hx
  rw [← theorem6_projection_packing hpq] at hx
  rcases hx with ⟨⟨x', y⟩, hxy, rfl⟩
  have hbd := inP_bounds hxy
  refine ⟨fun e => (hbd.1 e).1, hbd.2, fun e S ⟨he2, Γ, hdiag, hpos, hend, hS⟩ => ?_⟩
  let Γext := snocDiag Γ e hend
  have hstart_eq := snocDiag_startNode Γ e hend
  have hend_eq := snocDiag_endNode Γ e hend
  have hlem := lemma2_part1 (hpq := hpq) Γext
    (by rw [hstart_eq]; exact hdiag)
    (by rw [hstart_eq]; exact hpos)
    (by rw [hend_eq]; exact e.col_pos)
    hxy.1
  have ht_nn : 0 ≤ ∑ v ∈ Γext.tVertSet, y (Arc.vert v) :=
    Finset.sum_nonneg fun v _ => hxy.1.1 (Arc.vert v)
  have h6 := hxy.2.2 e
  rw [remark3_col_eq_bar hxy.1 e] at h6
  have hbar_eq : flowOnSubset y (barSet p q Γext.endNode.row Γext.endNode.col) =
      flowOnSubset y (barSet p q e.row e.col) := by
    rw [hend_eq]; rfl
  rw [hbar_eq] at hlem
  have hs_eq : Γext.sIdxSet = S := (snocDiag_sIdxSet Γ e hend).trans hS
  have h5_sum : ∑ u ∈ S, y (Arc.diag u) ≤ ∑ u ∈ S, x' u :=
    Finset.sum_le_sum fun u _ => hxy.2.1 u
  rw [hs_eq] at hlem
  linarith

/-- Explicit inclusion `O^{=}_{p,q} ⊆ Q^{=}_{p,q}` on the partitioning face. -/
theorem partitioningOrbitope_subset_QEq {p q : ℕ} (hpq : q ≤ p) :
    PartitioningOrbitope p q ⊆ PolytopeQEq p q := by
  intro x hx
  rw [partitioningOrbitope_eq_face] at hx
  exact ⟨packingOrbitope_subset_Q hpq hx.1, hx.2⟩

end ShiftedColumnSystem

/-! ## Section 2: Greedy Flow `(20)`, Repaired Backwards Residual Path, and Theorem 12 -/

section GreedyFlowAndTheorem12

/-- Diagonal outflow assigned by the greedy flow at grid node `(r, c)` with incoming flow `f`:
sends `min(f, x_{r + 1, c + 1})` when `(r + 1, c + 1) ∈ I_{p,q}` and `0` otherwise. -/
def greedyDiagOf {p q : ℕ} (x : Idx p q → ℚ) (r c : ℕ) (f : ℚ) : ℚ :=
  if h : r + 1 ≤ p ∧ c + 1 ≤ r + 1 ∧ c + 1 ≤ q then
    min f (x ⟨r + 1, c + 1, Nat.succ_pos r, h.1, Nat.succ_pos c, h.2.1, h.2.2⟩)
  else 0

/-- Vertical outflow assigned by the greedy flow at grid node `(r, c)` with incoming flow `f`:
sends the remaining `f - greedyDiagOf x r c f`. -/
def greedyVertOf {p q : ℕ} (x : Idx p q → ℚ) (r c : ℕ) (f : ℚ) : ℚ :=
  f - greedyDiagOf x r c f

/-- Total flow entering grid node `(r, c)` in the greedy Eq. `(20)` unit flow, computed by forward
row-by-row recursion along the strictly layered DAG `D_{p,q}`. -/
def greedyNodeFlow {p q : ℕ} (x : Idx p q → ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, 0 => greedyVertOf x r 0 (greedyNodeFlow x r 0)
  | r + 1, c + 1 =>
      greedyDiagOf x r c (greedyNodeFlow x r c) +
        (if c + 1 ≤ r ∧ c + 1 ≤ q then
          greedyVertOf x r (c + 1) (greedyNodeFlow x r (c + 1))
        else 0)

/-- **Constructive Eq. `(20)` greedy unit `s-t`-flow `greedyFlow x` on `D_{p,q}` (Theorem 12,
p. 14):** pushes flow diagonally as much as capacity `x_{i,j}` allows at every node, spilling only
the residual excess vertically. -/
def greedyFlow {p q : ℕ} (x : Idx p q → ℚ) : Arc p q → ℚ
  | .source => 1
  | .diag e => greedyDiagOf x (e.row - 1) (e.col - 1) (greedyNodeFlow x (e.row - 1) (e.col - 1))
  | .vert v => greedyVertOf x v.row v.col (greedyNodeFlow x v.row v.col)
  | .sink k => greedyNodeFlow x p k.val

/-- Helper: `0 ≤ greedyDiagOf x r c f ≤ f` whenever `0 ≤ f` and `x ≥ 0`. -/
private theorem greedyDiagOf_bounds {p q : ℕ} {x : Idx p q → ℚ} (hx : ∀ e, 0 ≤ x e)
    (r c : ℕ) {f : ℚ} (hf : 0 ≤ f) :
    0 ≤ greedyDiagOf x r c f ∧ greedyDiagOf x r c f ≤ f := by
  unfold greedyDiagOf
  split_ifs with h
  · exact ⟨le_min hf (hx _), min_le_left _ _⟩
  · exact ⟨le_rfl, hf⟩

/-- Nonnegativity of `greedyNodeFlow x r c` for all `r, c` when `x ≥ 0`. -/
theorem greedyNodeFlow_nonneg {p q : ℕ} {x : Idx p q → ℚ} (hx : ∀ e, 0 ≤ x e) :
    ∀ r c : ℕ, 0 ≤ greedyNodeFlow x r c
  | 0, 0 => by simp [greedyNodeFlow]
  | 0, _ + 1 => by simp [greedyNodeFlow]
  | r + 1, 0 => by
      simp only [greedyNodeFlow, greedyVertOf]
      have h := greedyDiagOf_bounds hx r 0 (greedyNodeFlow_nonneg hx r 0)
      linarith
  | r + 1, c + 1 => by
      simp only [greedyNodeFlow, greedyVertOf]
      have hd := (greedyDiagOf_bounds hx r c (greedyNodeFlow_nonneg hx r c)).1
      split_ifs
      · have hv := (greedyDiagOf_bounds hx r (c + 1) (greedyNodeFlow_nonneg hx r (c + 1))).2
        linarith
      · linarith

/-- `greedyFlow x` is a valid unit `s-t`-flow in `F_{p,q}` whenever `x ≥ 0`. -/
theorem greedyFlow_isUnitFlow {p q : ℕ} (hpq : q ≤ p) {x : Idx p q → ℚ} (hx : ∀ e, 0 ≤ x e) :
    IsUnitFlow hpq (greedyFlow x) := by
  refine ⟨?_, rfl, ?_⟩
  · intro a
    cases a with
    | source => norm_num [greedyFlow]
    | diag e =>
      exact (greedyDiagOf_bounds hx (e.row - 1) (e.col - 1)
        (greedyNodeFlow_nonneg hx (e.row - 1) (e.col - 1))).1
    | vert v =>
      simp only [greedyFlow, greedyVertOf]
      linarith [(greedyDiagOf_bounds hx v.row v.col (greedyNodeFlow_nonneg hx v.row v.col)).2]
    | sink k => exact greedyNodeFlow_nonneg hx p k.val
  · intro v
    have hin : ∑ a ∈ inArcsV (Vertex.grid v), greedyFlow x a = greedyNodeFlow x v.row v.col := by
      rcases Nat.eq_zero_or_pos v.row with hr0 | hrpos
      · have hv0 : v = GridNode.origin p q := by
          ext
          · exact hr0
          · have := v.col_le_row; simp only [GridNode.origin]; omega
        subst hv0
        rw [inArcsV_origin, Finset.sum_singleton]
        rfl
      · rcases Nat.eq_zero_or_pos v.col with hc0 | hcpos
        · rw [inArcsV_grid_col0 hrpos hc0, Finset.sum_singleton]
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v.row ≠ 0)
          rw [Nat.succ_eq_add_one] at hr'
          simp only [greedyFlow, hc0, hr', Nat.add_sub_cancel, greedyNodeFlow]
        · let e : Idx p q := v.toIdx hcpos
          have hv_eq : v = e.toGridNode := by ext <;> rfl
          rw [hv_eq]
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by have := e.row_pos; omega : e.row ≠ 0)
          obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (by have := e.col_pos; omega : e.col ≠ 0)
          rw [Nat.succ_eq_add_one] at hr' hc'
          by_cases hdiag : e.col = e.row
          · rw [inArcsV_idx_diag e hdiag, Finset.sum_singleton]
            simp only [greedyFlow, Idx.toGridNode, hr', hc', Nat.add_sub_cancel, greedyNodeFlow]
            have hnot : ¬ (c' + 1 ≤ r' ∧ c' + 1 ≤ q) := by omega
            simp only [hnot, ↓reduceIte, add_zero]
          · have hlt : e.col < e.row := lt_of_le_of_ne e.col_le_row hdiag
            rw [inArcsV_idx_below_diag e hlt, Finset.sum_pair (by intro h; cases h)]
            simp only [greedyFlow, Idx.toGridNode, hr', hc', Nat.add_sub_cancel, greedyNodeFlow]
            have hcond : c' + 1 ≤ r' ∧ c' + 1 ≤ q := ⟨by omega, by have := e.col_le_q; omega⟩
            simp only [hcond, and_self, ↓reduceIte]
    have hout : ∑ a ∈ outArcsV hpq (Vertex.grid v), greedyFlow x a =
        greedyNodeFlow x v.row v.col := by
      by_cases hrp : v.row = p
      · rw [outArcsV_grid_row_p hpq hrp, Finset.sum_singleton]
        simp only [greedyFlow, hrp]
      · have hrl : v.row < p := lt_of_le_of_ne v.row_le hrp
        by_cases hcq : v.col = q
        · rw [outArcsV_grid_col_q hpq hrl hcq, Finset.sum_singleton]
          simp only [greedyFlow, greedyVertOf, greedyDiagOf]
          have hnot : ¬ (v.row + 1 ≤ p ∧ v.col + 1 ≤ v.row + 1 ∧ v.col + 1 ≤ q) := by omega
          simp only [hnot, ↓reduceDIte, sub_zero]
        · have hcl : v.col < q := lt_of_le_of_ne v.col_le_q hcq
          rw [outArcsV_grid_interior hpq hrl hcl, Finset.sum_pair (by intro h; cases h)]
          simp only [greedyFlow, greedyVertOf, Nat.add_sub_cancel]
          ring
    rw [hin, hout]

/-- `greedyFlow x` satisfies capacity bound `(5)`: `y_{(i - 1, j - 1)↘} ≤ x_{i, j}` for every
`(i, j) ∈ I_{p,q}`. -/
theorem greedyFlow_le_cap {p q : ℕ} (x : Idx p q → ℚ) (e : Idx p q) :
    greedyFlow x (Arc.diag e) ≤ x e := by
  simp only [greedyFlow, greedyDiagOf]
  have hr : e.row - 1 + 1 = e.row := by have := e.row_pos; omega
  have hc : e.col - 1 + 1 = e.col := by have := e.col_pos; omega
  have hcond : e.row - 1 + 1 ≤ p ∧ e.col - 1 + 1 ≤ e.row - 1 + 1 ∧ e.col - 1 + 1 ≤ q :=
    ⟨by have := e.row_le; omega, by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩
  split_ifs
  have heq : (⟨e.row - 1 + 1, e.col - 1 + 1, Nat.succ_pos _, hcond.1, Nat.succ_pos _,
      hcond.2.1, hcond.2.2⟩ : Idx p q) = e := Idx.ext hr hc
  rw [heq]
  exact min_le_right _ _

/-- **Greedy saturation property `(20)` (Theorem 12, p. 14):** whenever `greedyFlow x` sends positive
flow along vertical arc `(i - 1, j - 1)↓`, the diagonal arc `(i - 1, j - 1)↘` into `e = (i, j)` is
saturated (`y(Arc.diag e) = x e`). -/
theorem greedyFlow_eq20 {p q : ℕ} (x : Idx p q → ℚ) (e : Idx p q)
    (hpos : 0 < greedyFlow x (Arc.vert ⟨e.row - 1, e.col - 1, by have := e.row_pos; have := e.row_le; omega,
      by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩)) :
    greedyFlow x (Arc.diag e) = x e := by
  simp only [greedyFlow, greedyVertOf, greedyDiagOf] at hpos ⊢
  have hr : e.row - 1 + 1 = e.row := by have := e.row_pos; omega
  have hc : e.col - 1 + 1 = e.col := by have := e.col_pos; omega
  have hcond : e.row - 1 + 1 ≤ p ∧ e.col - 1 + 1 ≤ e.row - 1 + 1 ∧ e.col - 1 + 1 ≤ q :=
    ⟨by have := e.row_le; omega, by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩
  split_ifs at hpos ⊢
  have heq : (⟨e.row - 1 + 1, e.col - 1 + 1, Nat.succ_pos _, hcond.1, Nat.succ_pos _,
      hcond.2.1, hcond.2.2⟩ : Idx p q) = e := Idx.ext hr hc
  rw [heq] at hpos ⊢
  rcases le_total (greedyNodeFlow x (e.row - 1) (e.col - 1)) (x e) with hle | hge
  · rw [min_eq_left hle] at hpos; linarith
  · exact min_eq_right hge

/-- **Repaired backwards residual trace (`[FaenzaK08-E4]`):** starting from `(r, c)`, walks backwards
by taking an unsaturated incoming diagonal arc whenever available; otherwise stops at `(r, r)` if on
the main diagonal (guaranteeing incoming diagonal saturation!), or steps vertically to `(r - 1, c)`.
Stops immediately upon reaching column `0`. Returns `(startRow, colFn)`. -/
def backTrace {p q : ℕ} (x : Idx p q → ℚ) (y : Arc p q → ℚ) : ℕ → ℕ → ℕ × (ℕ → ℕ)
  | 0, c => (0, fun _ => c)
  | r + 1, c =>
      if h0 : c = 0 then
        (r + 1, fun _ => 0)
      else if hmem : r + 1 ≤ p ∧ c ≤ r + 1 ∧ c ≤ q then
        let u : Idx p q :=
          ⟨r + 1, c, Nat.succ_pos r, hmem.1, Nat.pos_of_ne_zero h0, hmem.2.1, hmem.2.2⟩
        if y (Arc.diag u) < x u then
          let prev := backTrace x y r (c - 1)
          (prev.1, fun t => if t = r + 1 then c else prev.2 t)
        else if r + 1 = c then
          (r + 1, fun _ => c)
        else
          let prev := backTrace x y r c
          (prev.1, fun t => if t = r + 1 then c else prev.2 t)
      else
        (r + 1, fun _ => c)

/-- Unified specification of `backTrace x y r c` establishing path validity, stopping condition
(Type I `col = 0` or Type II `row = col ≥ 1` with saturated incoming diagonal), residual diagonal
steps (yielding Eq. `(22)`), and saturated vertical entries (yielding Eq. `(24)`). -/
private theorem backTrace_spec {p q : ℕ} (x : Idx p q → ℚ) (y : Arc p q → ℚ) :
    ∀ r c : ℕ, r ≤ p → c ≤ r → c ≤ q →
      let s := (backTrace x y r c).1
      let f := (backTrace x y r c).2
      s ≤ r ∧
      f r = c ∧
      (∀ t, s ≤ t → t ≤ r → f t ≤ t ∧ f t ≤ q) ∧
      (∀ t, s ≤ t → t < r → f (t + 1) = f t ∨ f (t + 1) = f t + 1) ∧
      (f s = 0 ∨
        (s = f s ∧ 1 ≤ f s ∧
          ∀ (h1 : 1 ≤ s) (h2 : s ≤ p) (h3 : 1 ≤ f s) (h4 : f s ≤ s) (h5 : f s ≤ q),
            ¬ y (Arc.diag ⟨s, f s, h1, h2, h3, h4, h5⟩) < x ⟨s, f s, h1, h2, h3, h4, h5⟩)) ∧
      (∀ t, s ≤ t → t < r → f (t + 1) = f t + 1 →
        ∀ (h1 : 1 ≤ t + 1) (h2 : t + 1 ≤ p) (h3 : 1 ≤ f (t + 1)) (h4 : f (t + 1) ≤ t + 1)
          (h5 : f (t + 1) ≤ q),
          y (Arc.diag ⟨t + 1, f (t + 1), h1, h2, h3, h4, h5⟩) <
            x ⟨t + 1, f (t + 1), h1, h2, h3, h4, h5⟩) ∧
      (∀ t, s ≤ t → t < r → f (t + 1) = f t → 1 ≤ f (t + 1) →
        ∀ (h1 : 1 ≤ t + 1) (h2 : t + 1 ≤ p) (h3 : 1 ≤ f (t + 1)) (h4 : f (t + 1) ≤ t + 1)
          (h5 : f (t + 1) ≤ q),
          ¬ y (Arc.diag ⟨t + 1, f (t + 1), h1, h2, h3, h4, h5⟩) <
            x ⟨t + 1, f (t + 1), h1, h2, h3, h4, h5⟩)
  | 0, c, _, hcr, hcq => by
      have hc0 : c = 0 := by omega
      subst hc0
      dsimp only [backTrace]
      refine ⟨le_rfl, rfl, fun t h1 h2 => ⟨Nat.zero_le _, Nat.zero_le _⟩,
        fun t h1 h2 => by omega, Or.inl rfl,
        fun t h1 h2 => by omega, fun t h1 h2 => by omega⟩
  | r + 1, c, hrp, hcr, hcq => by
      dsimp only [backTrace]
      by_cases h0 : c = 0
      · subst h0
        simp only [↓reduceDIte]
        refine ⟨le_rfl, trivial, fun t h1 h2 => ⟨Nat.zero_le _, Nat.zero_le _⟩,
          fun t h1 h2 => by omega, Or.inl trivial,
          fun t h1 h2 => by omega, fun t h1 h2 => by omega⟩
      · have hmem : r + 1 ≤ p ∧ c ≤ r + 1 ∧ c ≤ q := ⟨hrp, hcr, hcq⟩
        simp only [h0, hmem, and_self, ↓reduceDIte]
        let u : Idx p q := ⟨r + 1, c, Nat.succ_pos r, hrp, Nat.pos_of_ne_zero h0, hcr, hcq⟩
        by_cases hres : y (Arc.diag u) < x u
        · dsimp only [u] at hres
          simp only [hres, ↓reduceIte]
          obtain ⟨hs_le, hf_end, hbd, hstep, hstop, hdiag_inv, hvert_inv⟩ :=
            backTrace_spec x y r (c - 1) (by omega) (by omega) (by omega)
          have hne_s : (backTrace x y r (c - 1)).1 ≠ r + 1 := by omega
          refine ⟨by omega, trivial, ?_, ?_, ?_, ?_, ?_⟩
          · intro t h1 h2
            by_cases ht : t = r + 1
            · subst t; simp only [↓reduceIte]; exact ⟨hcr, hcq⟩
            · simp only [ht, ↓reduceIte]; exact hbd t h1 (by omega)
          · intro t h1 h2
            by_cases ht : t = r
            · subst t
              have hne : r ≠ r + 1 := by omega
              simp only [hne, ↓reduceIte]
              right; rw [hf_end]; omega
            · have hne1 : t + 1 ≠ r + 1 := by omega
              have hne2 : t ≠ r + 1 := by omega
              simp only [hne1, hne2, ↓reduceIte]
              exact hstep t h1 (by omega)
          · simp only [hne_s, ↓reduceIte]
            exact hstop
          · intro t h1 h2 hinc h1' h2' h3' h4' h5'
            by_cases ht : t = r
            · subst t
              simp only [↓reduceIte] at h1' h2' h3' h4' h5' ⊢
              exact hres
            · have hne1 : t + 1 ≠ r + 1 := by omega
              have hne2 : t ≠ r + 1 := by omega
              simp only [hne1, hne2, ↓reduceIte] at hinc h1' h2' h3' h4' h5' ⊢
              exact hdiag_inv t h1 (by omega) hinc h1' h2' h3' h4' h5'
          · intro t h1 h2 heq hpos h1' h2' h3' h4' h5'
            by_cases ht : t = r
            · exfalso
              subst t
              have hne : r ≠ r + 1 := by omega
              simp only [hne, ↓reduceIte] at heq
              rw [hf_end] at heq
              omega
            · have hne1 : t + 1 ≠ r + 1 := by omega
              have hne2 : t ≠ r + 1 := by omega
              simp only [hne1, hne2, ↓reduceIte] at heq hpos h1' h2' h3' h4' h5' ⊢
              exact hvert_inv t h1 (by omega) heq hpos h1' h2' h3' h4' h5'
        · dsimp only [u] at hres
          simp only [hres, ↓reduceIte]
          by_cases hdiag : r + 1 = c
          · simp only [hdiag, ↓reduceIte]
            refine ⟨le_rfl, trivial, fun t h1 h2 => ⟨by omega, hcq⟩,
              fun t h1 h2 => by omega,
              Or.inr ⟨trivial, Nat.pos_of_ne_zero h0, fun h1' h2' h3' h4' h5' => ?_⟩,
              fun t h1 h2 => by omega, fun t h1 h2 => by omega⟩
            have heq : (⟨c, c, h1', h2', h3', h4', h5'⟩ : Idx p q) =
                ⟨r + 1, c, Nat.succ_pos r, hrp, Nat.pos_of_ne_zero h0, hcr, hcq⟩ :=
              Idx.ext hdiag.symm rfl
            rw [heq]; exact hres
          · simp only [hdiag, ↓reduceIte]
            obtain ⟨hs_le, hf_end, hbd, hstep, hstop, hdiag_inv, hvert_inv⟩ :=
              backTrace_spec x y r c (by omega) (by omega) hcq
            have hne_s : (backTrace x y r c).1 ≠ r + 1 := by omega
            refine ⟨by omega, trivial, ?_, ?_, ?_, ?_, ?_⟩
            · intro t h1 h2
              by_cases ht : t = r + 1
              · subst t; simp only [↓reduceIte]; exact ⟨hcr, hcq⟩
              · simp only [ht, ↓reduceIte]; exact hbd t h1 (by omega)
            · intro t h1 h2
              by_cases ht : t = r
              · subst t
                have hne : r ≠ r + 1 := by omega
                simp only [hne, ↓reduceIte]
                left; exact hf_end.symm
              · have hne1 : t + 1 ≠ r + 1 := by omega
                have hne2 : t ≠ r + 1 := by omega
                simp only [hne1, hne2, ↓reduceIte]
                exact hstep t h1 (by omega)
            · simp only [hne_s, ↓reduceIte]
              exact hstop
            · intro t h1 h2 hinc h1' h2' h3' h4' h5'
              by_cases ht : t = r
              · exfalso
                subst t
                have hne : r ≠ r + 1 := by omega
                simp only [hne, ↓reduceIte] at hinc
                rw [hf_end] at hinc
                omega
              · have hne1 : t + 1 ≠ r + 1 := by omega
                have hne2 : t ≠ r + 1 := by omega
                simp only [hne1, hne2, ↓reduceIte] at hinc h1' h2' h3' h4' h5' ⊢
                exact hdiag_inv t h1 (by omega) hinc h1' h2' h3' h4' h5'
            · intro t h1 h2 heq hpos h1' h2' h3' h4' h5'
              by_cases ht : t = r
              · subst t
                simp only [↓reduceIte] at h1' h2' h3' h4' h5' ⊢
                exact hres
              · have hne1 : t + 1 ≠ r + 1 := by omega
                have hne2 : t ≠ r + 1 := by omega
                simp only [hne1, hne2, ↓reduceIte] at heq hpos h1' h2' h3' h4' h5' ⊢
                exact hvert_inv t h1 (by omega) heq hpos h1' h2' h3' h4' h5'

/-- **Repaired backwards residual path `residualBackPath x y e` (`[FaenzaK08-E4]`):** constructs a
directed `(k, ℓ)-(e.row, e.col)`-path in `D_{p,q}` from `backTrace x y e.row e.col`. -/
def residualBackPath {p q : ℕ} (x : Idx p q → ℚ) (y : Arc p q → ℚ) (e : Idx p q) :
    GridPath p q where
  startRow := (backTrace x y e.row e.col).1
  endRow := e.row
  start_le_end := (backTrace_spec x y e.row e.col e.row_le e.col_le_row e.col_le_q).1
  end_le_p := e.row_le
  col t _ _ := (backTrace x y e.row e.col).2 t
  col_le_row t h1 h2 :=
    ((backTrace_spec x y e.row e.col e.row_le e.col_le_row e.col_le_q).2.2.1 t h1 h2).1
  col_le_q t h1 h2 :=
    ((backTrace_spec x y e.row e.col e.row_le e.col_le_row e.col_le_q).2.2.1 t h1 h2).2
  step t h1 h2 :=
    (backTrace_spec x y e.row e.col e.row_le e.col_le_row e.col_le_q).2.2.2.1 t h1 h2

/-- `residualBackPath x y e` ends at `e.toGridNode`. -/
theorem residualBackPath_endNode {p q : ℕ} (x : Idx p q → ℚ) (y : Arc p q → ℚ) (e : Idx p q) :
    (residualBackPath x y e).endNode = e.toGridNode := by
  ext
  · rfl
  · exact (backTrace_spec x y e.row e.col e.row_le e.col_le_row e.col_le_q).2.1

/-- `residualBackPath x y e` starts either in column `0` (Type I) or on the main diagonal
`k = ℓ ≥ 1` (Type II). -/
theorem residualBackPath_start_case {p q : ℕ} (x : Idx p q → ℚ) (y : Arc p q → ℚ) (e : Idx p q) :
    (residualBackPath x y e).startNode.col = 0 ∨
    ((residualBackPath x y e).startNode.row = (residualBackPath x y e).startNode.col ∧
      1 ≤ (residualBackPath x y e).startNode.col) := by
  rcases (backTrace_spec x y e.row e.col e.row_le e.col_le_row e.col_le_q).2.2.2.2.1 with
    h0 | ⟨hd, hpos, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hd, hpos⟩

/-- **Equation `(22)` of Theorem 12:** under `y = greedyFlow x` (`x ≥ 0`), every vertical arc leaving
`T(residualBackPath x y e)` carries zero flow. -/
theorem residualBackPath_tVertSet_zero {p q : ℕ} {x : Idx p q → ℚ} (hx : ∀ u, 0 ≤ x u)
    (hpq : q ≤ p) (e : Idx p q) :
    ∑ v ∈ (residualBackPath x (greedyFlow x) e).tVertSet, greedyFlow x (Arc.vert v) = 0 := by
  have hy := greedyFlow_isUnitFlow hpq hx
  have hspec := backTrace_spec x (greedyFlow x) e.row e.col e.row_le e.col_le_row e.col_le_q
  refine Finset.sum_eq_zero fun v hv => ?_
  simp only [GridPath.tVertSet, GridPath.tSet, Finset.mem_filter,
    Finset.mem_univ, true_and, VertIdx.tailGrid] at hv
  dsimp only [residualBackPath] at hv
  rcases hv with ⟨h1, hlt, hcol, hinc⟩
  have hbd := hspec.2.2.1 (v.row + 1) (by omega) hlt
  have hres := hspec.2.2.2.2.2.1 v.row h1 hlt (by omega)
    (Nat.succ_pos _) (by have := v.row_lt; omega) (by omega) hbd.1 hbd.2
  have hv_nn : 0 ≤ greedyFlow x (Arc.vert v) := hy.1 (Arc.vert v)
  by_contra hne
  have hv_pos : 0 < greedyFlow x (Arc.vert v) := lt_of_le_of_ne hv_nn (Ne.symm hne)
  let u : Idx p q :=
    ⟨v.row + 1, (backTrace x (greedyFlow x) e.row e.col).2 (v.row + 1),
      Nat.succ_pos _, by have := v.row_lt; omega, by omega, hbd.1, hbd.2⟩
  have hv_eq : v = ⟨u.row - 1, u.col - 1, by have := u.row_pos; have := u.row_le; omega,
      by have := u.col_le_row; omega, by have := u.col_le_q; omega⟩ := by
    ext <;> dsimp only [u] <;> omega
  rw [hv_eq] at hv_pos
  have hsat := greedyFlow_eq20 x u hv_pos
  linarith

/-- **Unconditional Eq. `(24)` saturation (`[FaenzaK08-E4]`):** every diagonal arc entering
`S(residualBackPath x y e)` is saturated (`y(Arc.diag u) = x u`) for `y = greedyFlow x`. -/
theorem residualBackPath_sIdxSet_sat {p q : ℕ} (x : Idx p q → ℚ) (e : Idx p q) :
    ∀ u ∈ (residualBackPath x (greedyFlow x) e).sIdxSet, greedyFlow x (Arc.diag u) = x u := by
  have hspec := backTrace_spec x (greedyFlow x) e.row e.col e.row_le e.col_le_row e.col_le_q
  intro u hu
  simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter,
    Finset.mem_univ, true_and, Idx.toGridNode] at hu
  dsimp only [residualBackPath] at hu
  rcases hu with ⟨h1, h2, hcol, hsr | ⟨hprev, hprev_eq⟩⟩
  · have hnotlt : ¬ greedyFlow x (Arc.diag u) < x u := by
      rcases hspec.2.2.2.2.1 with h0 | ⟨_, _, hns⟩
      · exfalso; have := u.col_pos; rw [hsr] at hcol; omega
      · have heq : (⟨(backTrace x (greedyFlow x) e.row e.col).1,
            (backTrace x (greedyFlow x) e.row e.col).2 (backTrace x (greedyFlow x) e.row e.col).1,
            hsr ▸ u.row_pos, hsr ▸ u.row_le, hsr ▸ hcol ▸ u.col_pos,
            hsr ▸ hcol ▸ u.col_le_row, hsr ▸ hcol ▸ u.col_le_q⟩ : Idx p q) = u := by
          ext
          · exact hsr.symm
          · dsimp only; rw [← hsr, ← hcol]
        have hns' := hns (hsr ▸ u.row_pos) (hsr ▸ u.row_le) (hsr ▸ hcol ▸ u.col_pos)
          (hsr ▸ hcol ▸ u.col_le_row) (hsr ▸ hcol ▸ u.col_le_q)
        rwa [heq] at hns'
    exact le_antisymm (greedyFlow_le_cap x u) (not_lt.mp hnotlt)
  · have hnotlt : ¬ greedyFlow x (Arc.diag u) < x u := by
      have hr : u.row - 1 + 1 = u.row := by have := u.row_pos; omega
      have hns := hspec.2.2.2.2.2.2 (u.row - 1) hprev (by omega)
        (by rw [hr, ← hcol]; exact hprev_eq.symm)
        (by rw [hr, ← hcol]; exact u.col_pos)
        (hr ▸ u.row_pos) (hr ▸ u.row_le) (by rw [hr, ← hcol]; exact u.col_pos)
        (by rw [hr, ← hcol]; exact u.col_le_row) (by rw [hr, ← hcol]; exact u.col_le_q)
      have heq : (⟨u.row - 1 + 1, (backTrace x (greedyFlow x) e.row e.col).2 (u.row - 1 + 1),
          hr ▸ u.row_pos, hr ▸ u.row_le, by rw [hr, ← hcol]; exact u.col_pos,
          by rw [hr, ← hcol]; exact u.col_le_row,
          by rw [hr, ← hcol]; exact u.col_le_q⟩ : Idx p q) = u := by
        ext
        · exact hr
        · dsimp only; rw [hr]; exact hcol.symm
      rwa [heq] at hns
    exact le_antisymm (greedyFlow_le_cap x u) (not_lt.mp hnotlt)

/-- Drop the final arc of a non-trivial directed path `Γ` (`Γ.startRow < Γ.endRow`) to obtain its
prefix `Γ'` ending in row `Γ.endRow - 1`. -/
def initPath {p q : ℕ} (Γ : GridPath p q) (hlt : Γ.startRow < Γ.endRow) :
    GridPath p q where
  startRow := Γ.startRow
  endRow := Γ.endRow - 1
  start_le_end := by omega
  end_le_p := by have := Γ.end_le_p; omega
  col r h1 h2 := Γ.col r h1 (by omega)
  col_le_row r h1 h2 := Γ.col_le_row r h1 (by omega)
  col_le_q r h1 h2 := Γ.col_le_q r h1 (by omega)
  step r h1 h2 := Γ.step r h1 (by omega)

/-- `initPath` preserves `startNode`. -/
theorem initPath_startNode {p q : ℕ} (Γ : GridPath p q) (hlt : Γ.startRow < Γ.endRow) :
    (initPath Γ hlt).startNode = Γ.startNode := by
  ext <;> rfl

/-- When the last arc of `Γ` (ending at `e`) is diagonal, `initPath` ends at `e.diagTail` and has
identical `S`-set: `(initPath Γ hlt).sIdxSet = Γ.sIdxSet`. -/
theorem initPath_diag_sIdxSet {p q : ℕ} (Γ : GridPath p q) (hlt : Γ.startRow < Γ.endRow)
    (e : Idx p q) (hend : Γ.endNode = e.toGridNode)
    (hdiag : Γ.col (Γ.endRow - 1) (by omega) (Nat.sub_le _ _) + 1 =
      Γ.col Γ.endRow Γ.start_le_end le_rfl) :
    (initPath Γ hlt).endNode = e.diagTail ∧ (initPath Γ hlt).sIdxSet = Γ.sIdxSet := by
  have hr := congrArg GridNode.row hend
  have hc := congrArg GridNode.col hend
  simp only [GridPath.endNode, Idx.toGridNode] at hr hc
  constructor
  · ext
    · simp only [GridPath.endNode, initPath, Idx.diagTail]; omega
    · simp only [GridPath.endNode, initPath, Idx.diagTail]; omega
  · ext u
    simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Idx.toGridNode]
    dsimp only [initPath]
    constructor
    · rintro ⟨h1, h2, hcol, hcase⟩
      exact ⟨h1, by omega, hcol, hcase⟩
    · rintro ⟨h1, h2, hcol, hsr | ⟨hprev, hprev_eq⟩⟩
      · exact ⟨h1, by omega, hcol, Or.inl hsr⟩
      · by_cases huend : u.row = Γ.endRow
        · exfalso
          have h1' : Γ.col (u.row - 1) hprev (by omega) =
              Γ.col (Γ.endRow - 1) (by omega) (Nat.sub_le _ _) := by congr 1; omega
          have h2' : Γ.col u.row h1 h2 = Γ.col Γ.endRow Γ.start_le_end le_rfl := by congr 1
          omega
        · exact ⟨h1, by omega, hcol, Or.inr ⟨hprev, hprev_eq⟩⟩

/-- When the last arc of `Γ` (ending at `e`) is vertical, `initPath` ends at `(e.row - 1, e.col)`
and `Γ.sIdxSet = insert e (initPath Γ hlt).sIdxSet` with `e ∉ (initPath Γ hlt).sIdxSet`. -/
theorem initPath_vert_sIdxSet {p q : ℕ} (Γ : GridPath p q) (hlt : Γ.startRow < Γ.endRow)
    (e : Idx p q) (hend : Γ.endNode = e.toGridNode)
    (hvert : Γ.col (Γ.endRow - 1) (by omega) (Nat.sub_le _ _) =
      Γ.col Γ.endRow Γ.start_le_end le_rfl) :
    (initPath Γ hlt).endNode.row = e.row - 1 ∧
    (initPath Γ hlt).endNode.col = e.col ∧
    e ∉ (initPath Γ hlt).sIdxSet ∧
    Γ.sIdxSet = insert e (initPath Γ hlt).sIdxSet := by
  have hr := congrArg GridNode.row hend
  have hc := congrArg GridNode.col hend
  simp only [GridPath.endNode, Idx.toGridNode] at hr hc
  have hnot : e ∉ (initPath Γ hlt).sIdxSet := by
    simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Idx.toGridNode]
    dsimp only [initPath]
    rintro ⟨_, h2, _, _⟩
    have := e.row_pos; omega
  refine ⟨by simp [GridPath.endNode, initPath, hr],
    by simp [GridPath.endNode, initPath, hvert, hc], hnot, ?_⟩
  ext u
  simp only [Finset.mem_insert, GridPath.sIdxSet, GridPath.sSet,
    Finset.mem_filter, Finset.mem_univ, true_and, Idx.toGridNode]
  dsimp only [initPath]
  constructor
  · rintro ⟨h1, h2, hcol, hcase⟩
    by_cases huend : u.row = Γ.endRow
    · left
      ext
      · exact huend.trans hr
      · rw [hcol]; calc Γ.col u.row h1 h2 = Γ.col Γ.endRow Γ.start_le_end le_rfl := by congr 1
          _ = e.col := hc
    · right
      exact ⟨h1, by omega, hcol, hcase⟩
  · rintro (hue | ⟨h1, h2, hcol, hcase⟩)
    · rw [hue]
      refine ⟨by omega, le_of_eq hr.symm, ?_, Or.inr ⟨by omega, ?_⟩⟩
      · calc e.col = Γ.col Γ.endRow Γ.start_le_end le_rfl := hc.symm
          _ = Γ.col e.row (by omega) (le_of_eq hr.symm) := by congr 1
      · calc Γ.col (e.row - 1) (by omega) (by omega)
            = Γ.col (Γ.endRow - 1) (by omega) (Nat.sub_le _ _) := by congr 1; omega
          _ = Γ.col Γ.endRow Γ.start_le_end le_rfl := hvert
          _ = e.col := hc
    · exact ⟨h1, by omega, hcol, hcase⟩

/-- **Theorem 12 (Faenza–Kaibel 2009, p. 14, repaired — `[FaenzaK08-E4]`, `[FaenzaK08-E7]`):**
For every `x ∈ Q_{p,q}` (`q ≤ p`), the greedy unit `s-t`-flow `y = greedyFlow x` satisfies
`(x, y) ∈ P_{p,q}`. -/
theorem theorem12_sci_lift {p q : ℕ} (hpq : q ≤ p) {x : Idx p q → ℚ} (hx : InQ p q x) :
    InP hpq x (greedyFlow x) := by
  let y := greedyFlow x
  have hy_flow : IsUnitFlow hpq y := greedyFlow_isUnitFlow hpq hx.1
  refine ⟨hy_flow, fun e => greedyFlow_le_cap x e, fun e => ?_⟩
  rw [remark3_col_eq_bar hy_flow e]
  let Γ := residualBackPath x y e
  have hend : Γ.endNode = e.toGridNode := residualBackPath_endNode x y e
  have ht0 : ∑ v ∈ Γ.tVertSet, y (Arc.vert v) = 0 := residualBackPath_tVertSet_zero hx.1 hpq e
  have hbar_eq : flowOnSubset y (barSet p q Γ.endNode.row Γ.endNode.col) =
      flowOnSubset y (barSet p q e.row e.col) := by
    rw [hend]; rfl
  rcases residualBackPath_start_case x y e with hcol0 | ⟨hdiag, hpos⟩
  · -- Type I (`ℓ = 0`): repaired Lemma 2(2) (`[FaenzaK08-E7]`) gives `1 + y(in^↘(S)) = y(bar) ≤ 1`,
    -- hence `y(bar) = 1 ≥ x(row_i) ≥ x(bar_{i, j})`.
    have hlem2 := lemma2_part2_repaired (hpq := hpq) Γ hcol0 (by rw [hend]; exact e.col_pos) hy_flow
    rw [ht0, sub_zero, hbar_eq] at hlem2
    have hs_nn : 0 ≤ ∑ u ∈ Γ.sIdxSet, y (Arc.diag u) :=
      Finset.sum_nonneg fun u _ => hy_flow.1 (Arc.diag u)
    have hbar_le_row : ∑ u ∈ barSet p q e.row e.col, x u ≤ ∑ u ∈ rowSet p q e.row, x u :=
      Finset.sum_le_sum_of_subset_of_nonneg (barSet_subset_rowSet p q e.row e.col)
        fun u _ _ => hx.1 u
    have hrow_le := hx.2.1 e.row
    linarith
  · -- Type II (`k = ℓ ≥ 1`): Lemma 2(1) + Eq. (22) + unconditional Eq. (24) give `y(bar) = x(S)`.
    have hlem1 := lemma2_part1 (hpq := hpq) Γ hdiag hpos (by rw [hend]; exact e.col_pos) hy_flow
    rw [ht0, sub_zero, hbar_eq] at hlem1
    have hsat : ∑ u ∈ Γ.sIdxSet, y (Arc.diag u) = ∑ u ∈ Γ.sIdxSet, x u :=
      Finset.sum_congr rfl fun u hu => residualBackPath_sIdxSet_sat x e u hu
    have hybar_eq : flowOnSubset y (barSet p q e.row e.col) = ∑ u ∈ Γ.sIdxSet, x u := by
      linarith
    rw [hybar_eq]
    by_cases hlen0 : Γ.startRow = Γ.endRow
    · -- Case 0: trivial length-0 path (`k = ℓ = i = j`), so `bar_{i, i} = {e} = S(Γ)`.
      have hsr_eq : Γ.startRow = e.row := hlen0.trans (congrArg GridNode.row hend)
      have hdiag_e : e.row = e.col := by
        have h1 : Γ.startNode.row = e.row := hsr_eq
        have h2 : Γ.startNode.col = e.col := by
          have hc := congrArg GridNode.col hend
          simp only [GridPath.startNode, GridPath.endNode, Idx.toGridNode] at hc ⊢
          calc Γ.col Γ.startRow le_rfl Γ.start_le_end
              = Γ.col Γ.endRow Γ.start_le_end le_rfl := by congr 1
            _ = e.col := hc
        change Γ.startNode.row = Γ.startNode.col at hdiag
        omega
      have hbar_sub : barSet p q e.row e.col ⊆ Γ.sIdxSet := by
        intro u hu
        rcases mem_barSet.mp hu with ⟨hur, huc⟩
        have hue : u = e := Idx.ext hur (by have := u.col_le_row; omega)
        rw [hue]
        simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Idx.toGridNode]
        refine ⟨le_of_eq hsr_eq, le_of_eq (congrArg GridNode.row hend).symm, ?_, Or.inl hsr_eq.symm⟩
        have hc := congrArg GridNode.col hend
        simp only [GridPath.endNode, Idx.toGridNode] at hc
        calc e.col = Γ.col Γ.endRow Γ.start_le_end le_rfl := hc.symm
          _ = Γ.col e.row (le_of_eq hsr_eq) (le_of_eq (congrArg GridNode.row hend).symm) := by
                congr 1
      exact Finset.sum_le_sum_of_subset_of_nonneg hbar_sub fun u _ _ => hx.1 u
    · -- Non-trivial path (`Γ.startRow < Γ.endRow`): split on whether the last arc is vertical or diagonal.
      have hlt : Γ.startRow < Γ.endRow := lt_of_le_of_ne Γ.start_le_end hlen0
      have hlast_step := Γ.step (Γ.endRow - 1) (by omega) (by omega)
      have hfi : Γ.endRow - 1 + 1 = Γ.endRow := by omega
      have hcol_rew : Γ.col (Γ.endRow - 1 + 1) (by omega) (by omega) =
          Γ.col Γ.endRow Γ.start_le_end le_rfl := by congr 1
      rw [hcol_rew] at hlast_step
      let Γ' := initPath Γ hlt
      have hstart' : Γ'.startNode = Γ.startNode := initPath_startNode Γ hlt
      rcases hlast_step with hvert_last | hdiag_last
      · -- Vertical last arc into `(e.row, e.col)`: `S(Γ) = insert e S(Γ')`.
        obtain ⟨hr', hc', henot, hSsplit⟩ := initPath_vert_sIdxSet Γ hlt e hend hvert_last.symm
        rw [hSsplit, Finset.sum_insert henot, barSet_eq_insert_succ e,
          Finset.sum_insert (not_mem_barSet_succ e)]
        by_cases hnext : e.col + 1 ≤ qBound q e.row
        · -- Subcase `j < q(i)`: apply the shifted-column inequality for `eNext = (i, j + 1)`.
          let eNext : Idx p q := ⟨e.row, e.col + 1, e.row_pos, e.row_le, by omega,
            by unfold qBound at hnext; omega, by unfold qBound at hnext; omega⟩
          have hend' : Γ'.endNode = eNext.diagTail := by
            ext
            · exact hr'
            · simp only [Idx.diagTail, eNext, Nat.add_sub_cancel]; exact hc'
          have hsci : IsShiftedColumnFor eNext Γ'.sIdxSet :=
            ⟨by simp only [eNext]; have := e.col_pos; omega,
              Γ', by rw [hstart']; exact hdiag, by rw [hstart']; exact hpos, hend', rfl⟩
          have hineq := hx.2.2 eNext Γ'.sIdxSet hsci
          linarith
        · -- Subcase `j = q(i)` (`[FaenzaK08-E4]`): `bar_{i, j + 1} = ∅`, direct by `x ≥ 0`.
          have hemp : barSet p q e.row (e.col + 1) = ∅ :=
            barSet_eq_empty_of_gt (by omega)
          rw [hemp, Finset.sum_empty]
          have hnn : 0 ≤ ∑ u ∈ Γ'.sIdxSet, x u := Finset.sum_nonneg fun u _ => hx.1 u
          linarith
      · -- Diagonal last arc into `(e.row, e.col)`: `j ≥ 2`, apply SCI directly to `e` with `Γ'`.
        obtain ⟨hend', hSeq⟩ := initPath_diag_sIdxSet Γ hlt e hend hdiag_last.symm
        have he2 : 2 ≤ e.col := by
          have hm := Γ'.col_mono le_rfl Γ'.start_le_end le_rfl
          have h1 : 1 ≤ Γ'.startNode.col := by rw [hstart']; exact hpos
          have h2 : Γ'.endNode.col = e.col - 1 := congrArg GridNode.col hend'
          have := e.col_pos
          change Γ'.startNode.col ≤ Γ'.endNode.col at hm
          omega
        have hsci : IsShiftedColumnFor e Γ'.sIdxSet :=
          ⟨he2, Γ', by rw [hstart']; exact hdiag, by rw [hstart']; exact hpos, hend', rfl⟩
        rw [← hSeq]
        exact hx.2.2 e Γ'.sIdxSet hsci

end GreedyFlowAndTheorem12

/-! ## Section 3: Theorem 11 (`O^{\le}_{p,q} = Q_{p,q}` and `O^{=}_{p,q} = Q^{=}_{p,q}`) -/

section Theorem11

/-- **Theorem 11 (Faenza–Kaibel 2009, p. 13; re-proving Kaibel–Pfetsch 2008 Prop. 13 with `0`-BB):**
The packing orbitope `O^{\le}_{p,q}` is completely described by nonnegativity, row-sum inequalities,
and shifted-column inequalities: `O^{\le}_{p,q} = Q_{p,q}`. -/
theorem theorem11_packing_eq_Q {p q : ℕ} (hpq : q ≤ p) :
    PackingOrbitope p q = PolytopeQ p q := by
  refine Set.Subset.antisymm (packingOrbitope_subset_Q hpq) ?_
  intro x hx
  rw [← theorem6_projection_packing hpq]
  exact ⟨(x, greedyFlow x), theorem12_sci_lift hpq hx, rfl⟩

/-- **Theorem 11 (partitioning face):** The partitioning orbitope `O^{=}_{p,q}` is completely
described by nonnegativity, row-sum equations, and shifted-column inequalities:
`O^{=}_{p,q} = Q^{=}_{p,q}`. -/
theorem theorem11_partitioning_eq_QEq {p q : ℕ} (hpq : q ≤ p) :
    PartitioningOrbitope p q = PolytopeQEq p q := by
  rw [partitioningOrbitope_eq_face, theorem11_packing_eq_Q hpq]
  rfl

/-- `Q_{p,q}` (packed into `ℚ^{|I_{p,q}|}`) is an integer polyhedron (`IsIntegerPolyhedron`). -/
theorem polytopeQ_isIntegerPolyhedron {p q : ℕ} (hpq : q ≤ p) :
    IsIntegerPolyhedron (packIdx p q '' PolytopeQ p q) := by
  have hrat := polytopeQ_isRationalPolyhedron p q
  refine ⟨hrat, Set.Subset.antisymm
    (convexHull_min Set.inter_subset_left (isRationalPolyhedron_convex hrat)) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← theorem11_packing_eq_Q hpq] at hx
  have himg : packIdx p q x ∈ (packIdx p q).toLinearMap '' PackingOrbitope p q :=
    ⟨x, hx, rfl⟩
  change packIdx p q x ∈
    (packIdx p q).toLinearMap '' convexHull ℚ {u | IsPackingMatrix p q u} at himg
  rw [LinearMap.image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨⟨u, packingOrbitope_subset_Q hpq (subset_convexHull ℚ _ hu), rfl⟩,
    binary_mem_integerPoints fun i => ?_⟩
  exact hu.1 ((idxFinEquiv p q).symm i)

/-- `Q^{=}_{p,q}` (packed into `ℚ^{|I_{p,q}|}`) is an integer polyhedron (`IsIntegerPolyhedron`). -/
theorem polytopeQEq_isIntegerPolyhedron {p q : ℕ} (hpq : q ≤ p) :
    IsIntegerPolyhedron (packIdx p q '' PolytopeQEq p q) := by
  have hrat := polytopeQEq_isRationalPolyhedron p q
  refine ⟨hrat, Set.Subset.antisymm
    (convexHull_min Set.inter_subset_left (isRationalPolyhedron_convex hrat)) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← theorem11_partitioning_eq_QEq hpq] at hx
  have himg : packIdx p q x ∈ (packIdx p q).toLinearMap '' PartitioningOrbitope p q :=
    ⟨x, hx, rfl⟩
  change packIdx p q x ∈
    (packIdx p q).toLinearMap '' convexHull ℚ {u | IsPartitioningMatrix p q u} at himg
  rw [LinearMap.image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨⟨u, partitioningOrbitope_subset_QEq hpq (subset_convexHull ℚ _ hu), rfl⟩,
    binary_mem_integerPoints fun i => ?_⟩
  exact hu.1.1 ((idxFinEquiv p q).symm i)

end Theorem11

/-! ## Section 4: Concrete Machine-Verified Refutations & Sharpness Witnesses (`[FaenzaK08-E1..E7, P2-1]`) -/

section ConcreteRefutations

/-- **Refutation `[FaenzaK08-E1]` (Theorem 4 all-negative objective, p. 11):** On `p = 2, q = 2`
with `cx = -1` everywhere, every entry `cx e` in row `2` is strictly negative (`-1 < 0`), refuting
the literal claim that choosing dummy `β_{q(i)}` as the maximum component of `c` satisfies
`0 ≤ β_1 ≤ ... ≤ β_{q(i)}` in Lemma 5, whereas repaired `rowPrefixMax cx 2 2 = 0 ≥ 0`. -/
theorem faenzaK08_e1_neg_objective_refutation :
    let cx : Idx 2 2 → ℚ := fun _ => -1
    (∀ e : Idx 2 2, cx e < 0) ∧
    (∃ e : Idx 2 2, e.row = 2 ∧ cx e = -1) ∧
    rowPrefixMax cx 2 2 = 0 := by
  refine ⟨fun _ => by norm_num,
    ⟨⟨2, 1, by omega, le_rfl, le_rfl, by omega, by omega⟩, rfl, rfl⟩, ?_⟩
  norm_num [rowPrefixMax]

/-- **Refutation `[FaenzaK08-E2]` (Theorem 6 multi-one column path claim, p. 11):** On `p = 2, q = 1`,
the all-ones matrix `x = [[1], [1]]` is a valid packing matrix (`IsPackingMatrix 2 1 x`), yet no
`s-t`-path in `D_{2,1}` uses both diagonal arcs `(0, 0)↘` and `(1, 0)↘` (falsifying the literal
claim that the induced path uses `(i - 1, j - 1)↘` for every `x_{i, j} = 1`), whereas the repaired
active-column path `packingVertexPath x` lifts cleanly into `P_{2,1}`. -/
theorem faenzaK08_e2_multi_one_col_refutation :
    let x : Idx 2 1 → ℚ := fun _ => 1
    IsPackingMatrix 2 1 x ∧
    (¬ ∃ P : STPath 2 1, ∀ e : Idx 2 1, x e = 1 → pathFlow P (Arc.diag e) = 1) ∧
    InP (p := 2) (q := 1) (by omega) x (pathFlow (packingVertexPath x)) := by
  let x : Idx 2 1 → ℚ := fun _ => 1
  have hpack : IsPackingMatrix 2 1 x := by
    rw [isPackingMatrix_iff_prevCol]
    refine ⟨fun _ => Or.inr rfl, fun i => ?_, fun e hc2 _ => by have := e.col_le_q; omega⟩
    by_cases hi : 1 ≤ i ∧ i ≤ 2
    · let ei : Idx 2 1 := ⟨i, 1, hi.1, hi.2, le_rfl, hi.1, le_rfl⟩
      have hrow : rowSet 2 1 i = {ei} := by
        ext u; simp only [mem_rowSet, Finset.mem_singleton, Idx.ext_iff, ei]
        constructor
        · intro hr; exact ⟨hr, by have := u.col_pos; have := u.col_le_q; omega⟩
        · rintro ⟨hr, _⟩; exact hr
      rw [hrow, Finset.sum_singleton]
    · have hemp : rowSet 2 1 i = ∅ := by
        ext u; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
        intro hr; exact hi ⟨hr ▸ u.row_pos, hr ▸ u.row_le⟩
      rw [hemp, Finset.sum_empty]; norm_num
  have hno : ¬ ∃ P : STPath 2 1, ∀ e : Idx 2 1, x e = 1 → pathFlow P (Arc.diag e) = 1 := by
    rintro ⟨P, hP⟩
    let e1 : Idx 2 1 := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, le_rfl⟩
    let e2 : Idx 2 1 := ⟨2, 1, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
    have h1 := hP e1 rfl
    have h2 := hP e2 rfl
    simp only [pathFlow, e1, e2] at h1 h2
    split_ifs at h1 with hc1
    · split_ifs at h2 with hc2
      · have h11 : P.col ⟨1, by omega⟩ = 1 := hc1.2
        have h10 : P.col ⟨1, by omega⟩ = 0 := hc2.1
        omega
      · norm_num at h2
    · norm_num at h1
  exact ⟨hpack, hno, packingVertex_inP (by omega) hpack⟩

/-- **Refutation `[FaenzaK08-E3]` (Theorem 10 false `w_{1,1} = 1` partitioning face, p. 13):**
On `p = 2, q = 1`, the point `z = (1, 0), w = (1, 1)` lies in `P^{comp}_{2,1}` and satisfies
`w_{1, 1} = 1`, yet its projection `x = (1, 0)` has row-2 sum `0 ≠ 1` and therefore does NOT lie
in the partitioning orbitope `O^{=}_{2,1}`. -/
theorem faenzaK08_e3_w11_face_refutation :
    let z : Idx 2 1 → ℚ := fun e => if e.row = 1 then 1 else 0
    let w : Idx 2 1 → ℚ := fun _ => 1
    let e11 : Idx 2 1 := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, le_rfl⟩
    InPComp (p := 2) (q := 1) (by omega) (by omega) z w ∧
    w e11 = 1 ∧
    compactProjX (z, w) ∉ PartitioningOrbitope 2 1 := by
  let z : Idx 2 1 → ℚ := fun e => if e.row = 1 then 1 else 0
  let w : Idx 2 1 → ℚ := fun _ => 1
  let e11 : Idx 2 1 := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, le_rfl⟩
  let e21 : Idx 2 1 := ⟨2, 1, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
  have hcomp : InPComp (p := 2) (q := 1) (by omega) (by omega) z w := by
    refine ⟨?_, ?_, le_rfl, ?_, ?_, ?_⟩
    · intro e
      have h1 : e = e11 ∨ e = e21 := by
        have hr := e.row_pos; have hrl := e.row_le; have hc := e.col_pos; have hcl := e.col_le_q
        by_cases h : e.row = 1
        · left; exact Idx.ext h (by dsimp only [e11]; omega)
        · right; exact Idx.ext (by dsimp only [e21]; omega) (by dsimp only [e21]; omega)
      rcases h1 with rfl | rfl
      · have hnot : ¬ (1 ≤ 0 ∧ 0 ≤ 2 ∧ 1 ≤ 1 ∧ 1 ≤ 0 ∧ 1 ≤ 1) := by omega
        simp [w, e11, extIdxVal_zero _ hnot]
      · change 0 ≤ w e21 - extIdxVal w e11.row e11.col
        rw [extIdxVal_eq w e11]
        norm_num [w]
    · intro e hrl
      have hnot : ¬ (1 ≤ e.row + 1 ∧ e.row + 1 ≤ 2 ∧ 1 ≤ e.col + 1 ∧
          e.col + 1 ≤ e.row + 1 ∧ e.col + 1 ≤ 1) := by have := e.col_pos; omega
      simp [w, extIdxVal_zero _ hnot]
    · intro e
      have h1 : e = e11 ∨ e = e21 := by
        have hr := e.row_pos; have hrl := e.row_le; have hc := e.col_pos; have hcl := e.col_le_q
        by_cases h : e.row = 1
        · left; exact Idx.ext h (by dsimp only [e11]; omega)
        · right; exact Idx.ext (by dsimp only [e21]; omega) (by dsimp only [e21]; omega)
      have hnot_c : ¬ (1 ≤ e.row ∧ e.row ≤ 2 ∧ 1 ≤ e.col + 1 ∧
          e.col + 1 ≤ e.row ∧ e.col + 1 ≤ 1) := by have := e.col_pos; omega
      rcases h1 with rfl | rfl
      · have hnot0 : ¬ (1 ≤ 0 ∧ 0 ≤ 2 ∧ 1 ≤ 1 ∧ 1 ≤ 0 ∧ 1 ≤ 1) := by omega
        simp [w, z, e11, extIdxVal_zero _ hnot0, extIdxVal_zero _ hnot_c]
      · change w e21 - extIdxVal w e11.row e11.col - z e21 + extIdxVal z e21.row (e21.col + 1) ≤ 0
        rw [extIdxVal_eq w e11, extIdxVal_zero z hnot_c]
        norm_num [w, z, e21]
    · intro e
      simp only [z, w]; split_ifs <;> norm_num
    · intro i hi1 hip; norm_num [w]
  have hnot_part : compactProjX (z, w) ∉ PartitioningOrbitope 2 1 := by
    intro hmem
    rw [partitioningOrbitope_eq_face] at hmem
    have hrow2 := hmem.2 2 (by omega) le_rfl
    have hset2 : rowSet 2 1 2 = {e21} := by
      ext u; simp only [mem_rowSet, Finset.mem_singleton, Idx.ext_iff, e21]
      constructor
      · intro hr; exact ⟨hr, by have := u.col_pos; have := u.col_le_q; omega⟩
      · rintro ⟨hr, _⟩; exact hr
    rw [hset2, Finset.sum_singleton] at hrow2
    have hnot_c : ¬ (1 ≤ 2 ∧ 2 ≤ 2 ∧ 1 ≤ 2 ∧ 2 ≤ 2 ∧ 2 ≤ 1) := by omega
    simp only [compactProjX, z, e21, extIdxVal_zero _ hnot_c, sub_zero] at hrow2
    norm_num at hrow2
  exact ⟨hcomp, rfl, hnot_part⟩

/-- **Refutation `[FaenzaK08-E4]` (Theorem 12 unguarded diagonal stopping rule, pp. 14–15):**
On `p = 2, q = 2`, let `x(1, 1) = 0, x(2, 1) = 0, x(2, 2) = 1` (nonnegative with row sums `≤ 1`),
and `y = greedyFlow x` (satisfying `IsUnitFlow`, `(5)`, and `(20)`). Stopping blindly at the
diagonal start `(2, 2)` produces the length-0 path `Γ = [(2, 2)]` whose incoming diagonal arc is
NOT saturated (`y(1, 1)↘ = 0 < 1 = x(2, 2)`), directly falsifying Eq. `(24)` (`x(S) = y(in^↘(S))`),
whereas the repaired `residualBackPath x y (2, 2)` steps diagonally to the saturated diagonal node
`(1, 1)` (`y(0, 0)↘ = 0 = x(1, 1)`) and restores Eq. `(24)`. -/
theorem faenzaK08_e4_naive_stop_refutation :
    let x : Idx 2 2 → ℚ := fun e => if e.row = 2 ∧ e.col = 2 then 1 else 0
    let y : Arc 2 2 → ℚ := greedyFlow x
    let e22 : Idx 2 2 := ⟨2, 2, by omega, le_rfl, by omega, le_rfl, le_rfl⟩
    let Γnaive : GridPath 2 2 := colPath e22
    (∀ e, 0 ≤ x e) ∧
    IsUnitFlow (p := 2) (q := 2) le_rfl y ∧
    (∑ u ∈ Γnaive.sIdxSet, y (Arc.diag u)) ≠ (∑ u ∈ Γnaive.sIdxSet, x u) ∧
    (residualBackPath x y e22).startNode.row = 1 ∧
    (residualBackPath x y e22).startNode.col = 1 ∧
    (∑ u ∈ (residualBackPath x y e22).sIdxSet, y (Arc.diag u)) =
      (∑ u ∈ (residualBackPath x y e22).sIdxSet, x u) := by
  let x : Idx 2 2 → ℚ := fun e => if e.row = 2 ∧ e.col = 2 then 1 else 0
  let y : Arc 2 2 → ℚ := greedyFlow x
  let e22 : Idx 2 2 := ⟨2, 2, by omega, le_rfl, by omega, le_rfl, le_rfl⟩
  let Γnaive : GridPath 2 2 := colPath e22
  have hxnn : ∀ e : Idx 2 2, 0 ≤ x e := fun e => by simp only [x]; split_ifs <;> norm_num
  have hS : Γnaive.sIdxSet = {e22} := by
    ext u
    simp only [Γnaive, colPath, GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_singleton, true_and, Idx.toGridNode, Idx.ext_iff, e22]
    constructor
    · rintro ⟨h1, h2, hc, _⟩; exact ⟨by omega, hc⟩
    · rintro ⟨hr, hc⟩; exact ⟨by omega, by omega, hc, Or.inl hr⟩
  have hy_val : y (Arc.diag e22) = 0 := by
    simp only [y, greedyFlow, greedyDiagOf, greedyNodeFlow, greedyVertOf, e22, x]
    norm_num
  have hneq : (∑ u ∈ Γnaive.sIdxSet, y (Arc.diag u)) ≠ (∑ u ∈ Γnaive.sIdxSet, x u) := by
    rw [hS, Finset.sum_singleton, Finset.sum_singleton, hy_val]
    norm_num [x, e22]
  have hbt : (backTrace x y 2 2).1 = 1 ∧ (backTrace x y 2 2).2 1 = 1 := by
    have hnf0 : greedyNodeFlow x 0 0 = 1 := rfl
    have hy22 : y (Arc.diag ⟨2, 2, by omega, le_rfl, by omega, le_rfl, le_rfl⟩) = 0 := hy_val
    have hy11 : y (Arc.diag ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, by omega⟩) = 0 := by
      simp only [y, greedyFlow, greedyDiagOf, hnf0, x]; norm_num
    simp only [backTrace, hy22, hy11, x]
    norm_num
  have hsat : (∑ u ∈ (residualBackPath x y e22).sIdxSet, y (Arc.diag u)) =
      (∑ u ∈ (residualBackPath x y e22).sIdxSet, x u) :=
    Finset.sum_congr rfl fun u hu => residualBackPath_sIdxSet_sat x e22 u hu
  have hcol1 : (residualBackPath x y e22).startNode.col = 1 := by
    change (backTrace x y 2 2).2 (backTrace x y 2 2).1 = 1
    rw [hbt.1, hbt.2]
  exact ⟨hxnn, greedyFlow_isUnitFlow le_rfl hxnn, hneq, hbt.1, hcol1, hsat⟩

/-- **Refutation `[FaenzaK08-E6]` (Remark 1 literal `out^↓(V(Γ) \ {(i, j)}) = out^↓(T(Γ))`, p. 4):**
On `p = 2, q = 1`, for the 1-arc vertical path `Γ = [(1, 1), (2, 1)]`, `T(Γ) = ∅` so
`out^↓(T(Γ)) = ∅`, yet the vertical arc `(1, 1)↓` lies in `out^↓(V(Γ) \ {(2, 1)})`, directly
falsifying Remark 1's literal equation. -/
theorem faenzaK08_e6_remark1_refutation :
    let e21 : Idx 2 1 := ⟨2, 1, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
    let Γ : GridPath 2 1 := colPath e21
    let v11 : VertIdx 2 1 := ⟨1, 1, by omega, le_rfl, le_rfl⟩
    Γ.tVertSet = ∅ ∧
    Arc.vert v11 ∈ outVertArcs (p := 2) (q := 1) (by omega)
      ((Γ.vertSet.erase Γ.endNode).image Vertex.grid) ∧
    outVertArcs (p := 2) (q := 1) (by omega)
      ((Γ.vertSet.erase Γ.endNode).image Vertex.grid) ≠
      Γ.tVertSet.image Arc.vert := by
  let e21 : Idx 2 1 := ⟨2, 1, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
  let Γ : GridPath 2 1 := colPath e21
  let v11 : VertIdx 2 1 := ⟨1, 1, by omega, le_rfl, le_rfl⟩
  have ht : Γ.tVertSet = ∅ := by
    ext v
    simp only [Γ, colPath, GridPath.tVertSet, GridPath.tSet, Finset.mem_filter, Finset.mem_univ,
      Finset.notMem_empty, true_and, iff_false, not_exists]
    intro _ _ _; omega
  have hmem : Arc.vert v11 ∈ outVertArcs (p := 2) (q := 1) (by omega)
      ((Γ.vertSet.erase Γ.endNode).image Vertex.grid) := by
    rw [mem_outVertArcs]
    refine ⟨?_, ?_, rfl⟩
    · refine Finset.mem_image.mpr ⟨v11.tailGrid, ?_, rfl⟩
      rw [Finset.mem_erase]
      refine ⟨fun h => by have := congrArg GridNode.row h; simp [v11, VertIdx.tailGrid, Γ, colPath,
        GridPath.endNode, e21] at this, ?_⟩
      simp only [Γ, colPath, GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
        v11, VertIdx.tailGrid, e21]
      exact ⟨le_rfl, by omega, trivial⟩
    · intro h
      rcases Finset.mem_image.mp h with ⟨u, hu, huEq⟩
      injection huEq with hg
      have hr := congrArg GridNode.row hg
      rw [Finset.mem_erase] at hu
      have hne : u ≠ Γ.endNode := hu.1
      apply hne
      ext
      · simp only [VertIdx.headGrid, v11, Γ, colPath, GridPath.endNode, e21] at hr ⊢; exact hr
      · simp only [Γ, colPath, GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
          GridPath.endNode, e21] at hu ⊢
        exact hu.2.2.2
  refine ⟨ht, hmem, fun heq => ?_⟩
  rw [heq, ht, Finset.image_empty] at hmem
  exact Finset.notMem_empty _ hmem

/-- **Refutation `[FaenzaK08-E7]` (published false Lemma 2(2) equation, pp. 5 & 7):**
On `p = 2, q = 2`, let `Γ` be the `(0, 0)-(2, 1)`-path `(0, 0) → (1, 1) → (2, 1)` and let `y` be
the unit `s-t`-flow along the path `s → (0, 0) → (1, 0) → (2, 1) → t`. Then `Γ.startNode.col = 0`,
`y(out^↓(T(Γ))) = 1`, `y(bar_{2, 1}) = 1`, and `y(in^↘(S(Γ))) = 1`, so the paper's published
equation `1 - y(out^↓(T(Γ))) = y(bar_{2, 1})` evaluates to `0 = 1` (false!), whereas our repaired
`lemma2_part2_repaired` evaluates to `1 + 1 - 1 = 1`. -/
theorem faenzaK08_e7_lemma2_part2_refutation :
    ∃ (Γ : GridPath 2 2) (y : Arc 2 2 → ℚ),
      Γ.startNode.col = 0 ∧
      1 ≤ Γ.endNode.col ∧
      IsUnitFlow (p := 2) (q := 2) le_rfl y ∧
      1 - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) ≠
        flowOnSubset y (barSet 2 2 Γ.endNode.row Γ.endNode.col) ∧
      1 + (∑ e ∈ Γ.sIdxSet, y (Arc.diag e)) - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) =
        flowOnSubset y (barSet 2 2 Γ.endNode.row Γ.endNode.col) := by
  let Γ : GridPath 2 2 :=
    { startRow := 0
      endRow := 2
      start_le_end := Nat.zero_le 2
      end_le_p := le_rfl
      col := fun r _ _ => if r = 0 then 0 else 1
      col_le_row := fun r _ _ => by split_ifs <;> omega
      col_le_q := fun r _ _ => by split_ifs <;> omega
      step := fun r _ _ => by
        by_cases h : r = 0
        · right; simp [h]
        · left; simp [h] }
  let P : STPath 2 2 :=
    { col := fun r => if r.val = 2 then 1 else 0
      col_zero := rfl
      col_le_q := fun r => by split_ifs <;> omega
      step := fun r => by
        dsimp only
        by_cases h : r.val = 1
        · right; simp [h]
        · left
          have h1 : r.val ≠ 2 := by omega
          have h2 : r.val + 1 ≠ 2 := by omega
          simp [h1, h2] }
  let y := pathFlow P
  have hy : IsUnitFlow (p := 2) (q := 2) le_rfl y := pathFlow_isUnitFlow le_rfl P
  have hcol0 : Γ.startNode.col = 0 := rfl
  have hj1 : 1 ≤ Γ.endNode.col := by decide
  let v00 : VertIdx 2 2 := ⟨0, 0, by omega, le_rfl, Nat.zero_le 2⟩
  have hT : Γ.tVertSet = {v00} := by
    ext v
    simp only [Γ, GridPath.tVertSet, GridPath.tSet, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_singleton, true_and, VertIdx.tailGrid, VertIdx.ext_iff, v00]
    constructor
    · rintro ⟨_, hlt, hc, hinc⟩
      by_cases h0 : v.row = 0
      · simp only [h0, ↓reduceIte] at hc; exact ⟨h0, hc⟩
      · simp only [h0, ↓reduceIte] at hc
        have hne : v.row + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hinc
        omega
    · rintro ⟨hr, hc⟩
      refine ⟨Nat.zero_le _, by omega, by simp only [hr, ↓reduceIte]; exact hc,
        by split_ifs <;> omega⟩
  have hy_t : ∑ v ∈ Γ.tVertSet, y (Arc.vert v) = 1 := by
    rw [hT, Finset.sum_singleton]
    simp [y, pathFlow, P, v00]
  have hy_bar : flowOnSubset y (barSet 2 2 Γ.endNode.row Γ.endNode.col) = 1 := by
    have hb := pathFlow_on_bar P (i := 2) (j := 1) (by omega) le_rfl le_rfl
    change flowOnSubset y (barSet 2 2 2 1) = 1
    rw [hb]
    simp [P]
  have hneq : 1 - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) ≠
      flowOnSubset y (barSet 2 2 Γ.endNode.row Γ.endNode.col) := by
    rw [hy_t, hy_bar]; norm_num
  exact ⟨Γ, y, hcol0, hj1, hy, hneq, lemma2_part2_repaired Γ hcol0 hj1 hy⟩

/-- **Sharpness witness `[FaenzaK08-P2-1]` (Theorem 10 `q = 1` boundary, p. 13):**
For every `p ≥ 1` at `q = 1`, the compact formulation `P^{comp}_{p, 1}` achieves exact equality
`compactVarCount p 1 = 2 * p * 1` and `compactConstraintCountExcl19 p 1 = 4 * p * 1` (refuting
strict `<` at `q = 1`), while `compactConstraintCountNonNonneg p 1 < 4 * p * 1` and
`compactNonzeroCountAll p 1 < 10 * p * 1` hold strictly (with `7 < 10` at `p = q = 1`). -/
theorem faenzaK08_p2_1_q1_counts_sharpness (p : ℕ) (hp : 1 ≤ p) :
    compactVarCount p 1 = 2 * p * 1 ∧
    compactConstraintCountExcl19 p 1 = 4 * p * 1 ∧
    compactConstraintCountNonNonneg p 1 < 4 * p * 1 ∧
    compactNonzeroCountAll p 1 < 10 * p * 1 ∧
    compactNonzeroCountAll 1 1 = 7 := by
  have hidx : idxCard p 1 = p := by unfold idxCard; simp
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · unfold compactVarCount; rw [hidx]; omega
  · unfold compactConstraintCountExcl19; rw [hidx]; omega
  · unfold compactConstraintCountNonNonneg; rw [hidx]; omega
  · unfold compactNonzeroCountAll; rw [hidx]; omega

end ConcreteRefutations

end PNP.FaenzaK08SCIProjectionTheorem
