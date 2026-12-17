/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Koiran24CommutingExtensionsCore

/-!
# Polynomial-Time Algorithms and Field Descent for Commuting Extensions (Koiran 2024)

This module formalizes Sections 4.1–4.2 of:
- Pascal Koiran, *"On the Uniqueness and Computation of Commuting Extensions"*,
  *Linear Algebra Appl.* (2024), `doi:10.1016/j.laa.2024.10.004`, `arXiv:2401.01302v1`.

## Main Definitions & Results

1. **Certified Computable Exact RREF (`Section 1`):**
   - `RREFState`, `rrefLoop`, `rrefResult`, `rrefRank`, `rrefBasis`, and `rrefKernel` over any
     `[Field K] [DecidableEq K]`, tracking exact left multipliers `E * M = mat`, inverses
     `E * Einv = 1` / `Einv * E = 1`, pivot-column unit invariants, and an operation counter.
2. **Computable Intersection & Direct-Sum Linear Solvers (`Section 2`):**
   - `horizConcat`, `rrefInter`, `rrefSolveUnique`, `rrefSolveRightUnique`, and
     `rrefDirectSumSolveUnique` with full soundness and completeness guarantees.
3. **Repaired Section 4.1 (`p = 3`) & Section 4.2 (`p ≥ 3`) Algorithms (`Sections 3–4`):**
   - Repairs the published Section 4.1 Step 2 sign/order defect (`published_step2_inconsistent`),
     Step 1 dimension typo (`B_1 : Matrix (Fin n) (Fin (r - n)) K`), and Section 4.2 global
     consistency lock across triples (`Theorem 11`, `Theorem 13`).
   - Proves `Remark 12` arbitrary field descent (`[Algebra K L]`), polynomial operation-count
     bounds, and a concrete kernel-checked rational witness (`p = 3, n = 3, r = 4`).
-/

set_option autoImplicit false

namespace PNP.Koiran24CommutingExtAlgoCore

open scoped BigOperators Matrix
open PNP.Koiran24CommutingExtensionsCore

/-! ## Section 1: Elementary Row Operations and Certified Gauss–Jordan RREF -/

section ComputableRREF

variable {K : Type*} [Field K]

/-- Elementary row-swap matrix `elemSwap i₁ i₂` exchanging rows `i₁` and `i₂`. -/
def elemSwap {m : Nat} (i₁ i₂ : Fin m) : Matrix (Fin m) (Fin m) K :=
  fun r s => if Equiv.swap i₁ i₂ r = s then 1 else 0

/-- `elemSwap` is an involution (`elemSwap i₁ i₂ * elemSwap i₁ i₂ = 1`). -/
theorem elemSwap_mul_self {m : Nat} (i₁ i₂ : Fin m) :
    elemSwap (K := K) i₁ i₂ * elemSwap (K := K) i₁ i₂ = (1 : Matrix (Fin m) (Fin m) K) := by
  ext r c
  simp only [elemSwap, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap i₁ i₂ r)]
  · simp only [↓reduceIte, one_mul, Equiv.swap_apply_self]
  · intro s _ hs
    have hne : Equiv.swap i₁ i₂ r ≠ s := hs.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Row-swap action on the left of any matrix `M`. -/
theorem elemSwap_mul_apply {m n : Nat} (i₁ i₂ : Fin m) (M : Matrix (Fin m) (Fin n) K)
    (r : Fin m) (c : Fin n) :
    (elemSwap (K := K) i₁ i₂ * M) r c = M (Equiv.swap i₁ i₂ r) c := by
  simp only [elemSwap, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Equiv.swap i₁ i₂ r)]
  · simp
  · intro s _ hs
    have hne : Equiv.swap i₁ i₂ r ≠ s := hs.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Elementary row-scaling matrix `elemScale i₀ c` multiplying row `i₀` by `c`. -/
def elemScale {m : Nat} (i₀ : Fin m) (c : K) : Matrix (Fin m) (Fin m) K :=
  Matrix.diagonal (fun i => if i = i₀ then c else 1)

/-- `elemScale i₀ c * elemScale i₀ c⁻¹ = 1` when `c ≠ 0`. -/
theorem elemScale_mul_inv {m : Nat} (i₀ : Fin m) {c : K} (hc : c ≠ 0) :
    elemScale (K := K) i₀ c * elemScale (K := K) i₀ c⁻¹ = (1 : Matrix (Fin m) (Fin m) K) := by
  simp only [elemScale, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs with hi
  · exact mul_inv_cancel₀ hc
  · exact mul_one 1

/-- `elemScale i₀ c⁻¹ * elemScale i₀ c = 1` when `c ≠ 0`. -/
theorem elemScale_inv_mul {m : Nat} (i₀ : Fin m) {c : K} (hc : c ≠ 0) :
    elemScale (K := K) i₀ c⁻¹ * elemScale (K := K) i₀ c = (1 : Matrix (Fin m) (Fin m) K) := by
  simp only [elemScale, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs with hi
  · exact inv_mul_cancel₀ hc
  · exact mul_one 1

/-- Row-scaling action on the left of any matrix `M`. -/
theorem elemScale_mul_apply {m n : Nat} (i₀ : Fin m) (c : K) (M : Matrix (Fin m) (Fin n) K)
    (r : Fin m) (s : Fin n) :
    (elemScale (K := K) i₀ c * M) r s = if r = i₀ then c * M r s else M r s := by
  rw [elemScale, Matrix.diagonal_mul]
  split_ifs with h
  · rfl
  · exact one_mul _

/-- Elementary simultaneous column-clearing matrix `elemClearCol pRow v` subtracting
`v r * row pRow` from every row `r ≠ pRow`. -/
def elemClearCol {m : Nat} (pRow : Fin m) (v : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  fun r s => (if r = s then 1 else 0) + (if r ≠ pRow ∧ s = pRow then -v r else 0)

/-- `elemClearCol pRow v` has explicit inverse `elemClearCol pRow (fun r => -v r)`. -/
theorem elemClearCol_mul_neg {m : Nat} (pRow : Fin m) (v : Fin m → K) :
    elemClearCol (K := K) pRow v * elemClearCol (K := K) pRow (fun r => -v r) =
      (1 : Matrix (Fin m) (Fin m) K) := by
  ext r c
  simp only [elemClearCol, Matrix.mul_apply, Matrix.one_apply, neg_neg]
  by_cases hrp : r = pRow
  · rw [hrp]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single pRow]
    · by_cases hcp : c = pRow <;> simp [hcp]
    · intro s _ hs
      have hps : pRow ≠ s := hs.symm
      simp [hps]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hcp : c = pRow
    · subst hcp
      have hsub : ∀ s : Fin m,
          ((if r = s then (1 : K) else 0) + (if r ≠ c ∧ s = c then -v r else 0)) *
            ((if s = c then 1 else 0) + (if s ≠ c ∧ c = c then v s else 0)) =
            (if s = r then v r else 0) + (if s = c then -v r else 0) := by
        intro s
        by_cases hsr : s = r <;> by_cases hsc : s = c
        · exact False.elim (hrp (hsr.symm.trans hsc))
        · subst hsr; simp [hrp]
        · subst hsc; simp [hrp, Ne.symm hrp]
        · simp [hsr, Ne.symm hsr, hsc]
      rw [Finset.sum_congr rfl fun s _ => hsub s, Finset.sum_add_distrib]
      have h1 : (∑ s : Fin m, if s = r then v r else 0) = v r := by simp
      have h2 : (∑ s : Fin m, if s = c then -v r else 0) = -v r := by simp
      rw [h1, h2, add_neg_cancel]
      have hrc : r ≠ c := hrp
      simp [hrc]
    · have hsub : ∀ s : Fin m,
          ((if r = s then (1 : K) else 0) + (if r ≠ pRow ∧ s = pRow then -v r else 0)) *
            ((if s = c then 1 else 0) + (if s ≠ pRow ∧ c = pRow then v s else 0)) =
            if s = c then (if r = c then 1 else 0) else 0 := by
        intro s
        by_cases hsc : s = c
        · subst hsc
          have hsp : s ≠ pRow := hcp
          simp [hsp]
        · by_cases hsp : s = pRow
          · subst hsp; simp [hrp, hcp, hsc]
          · simp [hcp, hsc, hsp]
      rw [Finset.sum_congr rfl fun s _ => hsub s]
      simp

/-- Left-inverse property of `elemClearCol`. -/
theorem elemClearCol_neg_mul {m : Nat} (pRow : Fin m) (v : Fin m → K) :
    elemClearCol (K := K) pRow (fun r => -v r) * elemClearCol (K := K) pRow v =
      (1 : Matrix (Fin m) (Fin m) K) := by
  have h := elemClearCol_mul_neg (K := K) pRow (fun r => -v r)
  have hfn : (fun r => - -v r) = v := by funext r; exact neg_neg _
  rwa [hfn] at h

/-- Left-multiplication action of `elemClearCol pRow v` on any matrix `M`. -/
theorem elemClearCol_mul_apply {m n : Nat} (pRow : Fin m) (v : Fin m → K)
    (M : Matrix (Fin m) (Fin n) K) (r : Fin m) (c : Fin n) :
    (elemClearCol (K := K) pRow v * M) r c =
      if r = pRow then M pRow c else M r c - v r * M pRow c := by
  simp only [elemClearCol, Matrix.mul_apply]
  by_cases hrp : r = pRow
  · subst hrp
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      have hrs : r ≠ s := hs.symm
      simp [hrs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hrp, ↓reduceIte]
    have hsub : ∀ s : Fin m,
        ((if r = s then (1 : K) else 0) + (if r ≠ pRow ∧ s = pRow then -v r else 0)) * M s c =
          (if s = r then M r c else 0) + (if s = pRow then -(v r * M pRow c) else 0) := by
      intro s
      by_cases hsr : s = r <;> by_cases hsp : s = pRow
      · exact False.elim (hrp (hsr.symm.trans hsp))
      · subst hsr; simp [hrp]
      · subst hsp; simp [hrp, Ne.symm hrp, neg_mul]
      · simp [hsr, Ne.symm hsr, hsp]
    rw [Finset.sum_congr rfl fun s _ => hsub s, Finset.sum_add_distrib]
    have h1 : (∑ s : Fin m, if s = r then M r c else 0) = M r c := by simp
    have h2 : (∑ s : Fin m, if s = pRow then -(v r * M pRow c) else 0) = -(v r * M pRow c) := by
      simp
    rw [h1, h2, sub_eq_add_neg]

variable [DecidableEq K]

/-- Auxiliary search for the smallest row index `r ≥ startRow` (with `r < startRow + fuel`)
where `M` is nonzero in column `col`. -/
def findPivotRowAux {m n : Nat} (M : Matrix (Fin m) (Fin n) K) (col : Fin n) :
    Nat → Nat → Option (Fin m)
  | 0, _ => none
  | fuel + 1, row =>
    if hr : row < m then
      if M ⟨row, hr⟩ col ≠ 0 then some ⟨row, hr⟩
      else findPivotRowAux M col fuel (row + 1)
    else none

/-- Search for a nonzero pivot entry in column `col` at or below row `startRow`. -/
def findPivotRow {m n : Nat} (M : Matrix (Fin m) (Fin n) K) (startRow : Nat) (col : Fin n) :
    Option (Fin m) :=
  findPivotRowAux M col (m - startRow) startRow

/-- Exact specification of `findPivotRowAux`: returning `some i` guarantees `M i col ≠ 0` and
`start ≤ i.val < start + fuel`, while returning `none` guarantees `M r col = 0` on that range. -/
theorem findPivotRowAux_spec {m n : Nat} (M : Matrix (Fin m) (Fin n) K) (col : Fin n) :
    ∀ (fuel start : Nat),
      (∀ i : Fin m, findPivotRowAux M col fuel start = some i →
        start ≤ i.val ∧ i.val < start + fuel ∧ M i col ≠ 0) ∧
      (findPivotRowAux M col fuel start = none →
        ∀ r : Fin m, start ≤ r.val → r.val < start + fuel → M r col = 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro start
    refine ⟨fun i h => by simp [findPivotRowAux] at h, fun _ r hr1 hr2 => by omega⟩
  | succ f ih =>
    intro start
    dsimp only [findPivotRowAux]
    split_ifs with hlt hnz
    · refine ⟨fun i hi => ?_, fun h => by simp at h⟩
      cases hi
      exact ⟨le_refl start, by dsimp; omega, hnz⟩
    · have ih' := ih (start + 1)
      refine ⟨fun i hi => ?_, fun hnone r hr1 hr2 => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := ih'.1 i hi
        exact ⟨by omega, by omega, h3⟩
      · by_cases hEq : r.val = start
        · have hrm : r = ⟨start, hlt⟩ := Fin.ext hEq
          rw [hrm]
          exact not_not.mp hnz
        · exact ih'.2 hnone r (by omega) (by omega)
    · refine ⟨fun i h => by simp at h, fun _ r hr1 _ => by omega⟩

/-- Specification of `findPivotRow`. -/
theorem findPivotRow_spec {m n : Nat} (M : Matrix (Fin m) (Fin n) K) (startRow : Nat) (col : Fin n) :
    (∀ i : Fin m, findPivotRow M startRow col = some i →
      startRow ≤ i.val ∧ M i col ≠ 0) ∧
    (findPivotRow M startRow col = none →
      ∀ r : Fin m, startRow ≤ r.val → M r col = 0) := by
  have hs := findPivotRowAux_spec M col (m - startRow) startRow
  refine ⟨fun i hi => ⟨(hs.1 i hi).1, (hs.1 i hi).2.2⟩, fun hn r hr => ?_⟩
  exact hs.2 hn r hr (by omega)

/-- State of computable Gauss–Jordan RREF tracking the left-multiplier `E`, its inverse `Einv`,
reduced matrix `mat = E * M₀`, rank, pivot columns, and arithmetic/equality operation count. -/
structure RREFState (K : Type*) (m n : Nat) where
  -- Invertible left multiplier matrix `E`.
  E : Matrix (Fin m) (Fin m) K
  -- Explicit inverse `Einv` with `E * Einv = 1` and `Einv * E = 1`.
  Einv : Matrix (Fin m) (Fin m) K
  -- Current reduced matrix `mat = E * M₀`.
  mat : Matrix (Fin m) (Fin n) K
  -- Number of pivot rows placed so far (`rank ≤ m`).
  rank : Nat
  -- List of strictly increasing pivot columns of length `rank`.
  pivots : List (Fin n)
  -- Running count of field operations and zero tests.
  ops : Nat

/-- Single Gauss–Jordan elimination column step at column `j`. -/
def rrefStep {m n : Nat} (st : RREFState K m n) (j : Fin n) : RREFState K m n :=
  match findPivotRow st.mat st.rank j with
  | none =>
    { st with ops := st.ops + m }
  | some pIdx =>
    if hrm : st.rank < m then
      let pRow : Fin m := ⟨st.rank, hrm⟩
      let S := elemSwap (K := K) pRow pIdx
      let E₁ := S * st.E
      let Einv₁ := st.Einv * S
      let mat₁ := S * st.mat
      let pivVal := mat₁ pRow j
      let C := elemScale (K := K) pRow pivVal⁻¹
      let Cinv := elemScale (K := K) pRow pivVal
      let E₂ := C * E₁
      let Einv₂ := Einv₁ * Cinv
      let mat₂ := C * mat₁
      let colVec : Fin m → K := fun r => mat₂ r j
      let L := elemClearCol (K := K) pRow colVec
      let Linv := elemClearCol (K := K) pRow (fun r => -colVec r)
      { E := L * E₂
        Einv := Einv₂ * Linv
        mat := L * mat₂
        rank := st.rank + 1
        pivots := st.pivots ++ [j]
        ops := st.ops + (3 * m * n + 2 * m + 1) }
    else
      { st with ops := st.ops + m }

/-- Column-by-column Gauss–Jordan reduction of `M₀` over the first `k ≤ n` columns. -/
def rrefLoop {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    (k : Nat) → k ≤ n → RREFState K m n
  | 0, _ =>
    { E := 1
      Einv := 1
      mat := M₀
      rank := 0
      pivots := []
      ops := 0 }
  | k + 1, hk =>
    let st := rrefLoop M₀ k (Nat.le_of_succ_le hk)
    rrefStep st ⟨k, hk⟩

/-- Certified RREF invariant after processing the first `k` columns of `M₀`. -/
def IsRREFAt {m n : Nat} (st : RREFState K m n) (M₀ : Matrix (Fin m) (Fin n) K) (k : Nat) :
    Prop :=
  st.E * M₀ = st.mat ∧
  st.E * st.Einv = 1 ∧
  st.Einv * st.E = 1 ∧
  st.pivots.length = st.rank ∧
  st.rank ≤ m ∧
  (∀ idx : Fin st.pivots.length,
    (st.pivots[idx]).val < k ∧
    ∀ r : Fin m, st.mat r (st.pivots[idx]) = if r.val = idx.val then 1 else 0) ∧
  (∀ j : Fin n, j.val < k → ∀ r : Fin m, st.rank ≤ r.val → st.mat r j = 0) ∧
  st.ops ≤ k * (3 * m * n + 2 * m + 1)

/-- Helper: `rrefStep` preserves `IsRREFAt` from `k` to `k + 1` when called at column `⟨k, hk⟩`. -/
theorem rrefStep_preserves_isRREFAt {m n : Nat} {M₀ : Matrix (Fin m) (Fin n) K}
    {st : RREFState K m n} {k : Nat} (hk : k < n) (hInv : IsRREFAt st M₀ k) :
    IsRREFAt (rrefStep st ⟨k, hk⟩) M₀ (k + 1) := by
  rcases hInv with ⟨hEM, hEEinv, hEinvE, hLen, hRankLe, hPiv, hZero, hOps⟩
  cases hfind : findPivotRow st.mat st.rank ⟨k, hk⟩ with
  | none =>
    simp only [rrefStep, hfind]
    have hnone := (findPivotRow_spec st.mat st.rank ⟨k, hk⟩).2 hfind
    refine ⟨hEM, hEEinv, hEinvE, hLen, hRankLe, fun idx => ?_, fun j hj r hr => ?_, ?_⟩
    · refine ⟨Nat.lt_succ_of_lt (hPiv idx).1, (hPiv idx).2⟩
    · by_cases hjk : j.val < k
      · exact hZero j hjk r hr
      · have hjEq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hjEq
        exact hnone r hr
    · dsimp only
      rw [Nat.succ_mul]
      omega
  | some pIdx =>
    have hsome := (findPivotRow_spec st.mat st.rank ⟨k, hk⟩).1 pIdx hfind
    have hrm : st.rank < m := lt_of_le_of_lt hsome.1 pIdx.isLt
    simp only [rrefStep, hfind, hrm, ↓reduceDIte]
    set pRow : Fin m := ⟨st.rank, hrm⟩
    set S := elemSwap (K := K) pRow pIdx
    set E₁ := S * st.E
    set Einv₁ := st.Einv * S
    set mat₁ := S * st.mat
    have hS : S * S = (1 : Matrix (Fin m) (Fin m) K) := elemSwap_mul_self (K := K) pRow pIdx
    have hE₁M : E₁ * M₀ = mat₁ := by
      simp only [E₁, mat₁, Matrix.mul_assoc, hEM]
    have hE₁_inv1 : E₁ * Einv₁ = 1 := by
      calc
        E₁ * Einv₁ = S * (st.E * st.Einv) * S := by simp only [E₁, Einv₁, Matrix.mul_assoc]
        _ = S * S := by rw [hEEinv, Matrix.mul_one]
        _ = 1 := hS
    have hE₁_inv2 : Einv₁ * E₁ = 1 := by
      calc
        Einv₁ * E₁ = st.Einv * (S * S) * st.E := by simp only [Einv₁, E₁, Matrix.mul_assoc]
        _ = st.Einv * st.E := by rw [hS, Matrix.mul_one]
        _ = 1 := hEinvE
    have hmat₁_p : mat₁ pRow ⟨k, hk⟩ = st.mat pIdx ⟨k, hk⟩ := by
      dsimp only [mat₁, S]
      rw [elemSwap_mul_apply, Equiv.swap_apply_left]
    have hpiv_ne : mat₁ pRow ⟨k, hk⟩ ≠ 0 := by
      rw [hmat₁_p]; exact hsome.2
    set C := elemScale (K := K) pRow (mat₁ pRow ⟨k, hk⟩)⁻¹
    set Cinv := elemScale (K := K) pRow (mat₁ pRow ⟨k, hk⟩)
    set E₂ := C * E₁
    set Einv₂ := Einv₁ * Cinv
    set mat₂ := C * mat₁
    have hC1 : C * Cinv = 1 := elemScale_inv_mul pRow hpiv_ne
    have hC2 : Cinv * C = 1 := elemScale_mul_inv pRow hpiv_ne
    have hE₂M : E₂ * M₀ = mat₂ := by
      simp only [E₂, mat₂, Matrix.mul_assoc, hE₁M]
    have hE₂_inv1 : E₂ * Einv₂ = 1 := by
      calc
        E₂ * Einv₂ = C * (E₁ * Einv₁) * Cinv := by simp only [E₂, Einv₂, Matrix.mul_assoc]
        _ = C * Cinv := by rw [hE₁_inv1, Matrix.mul_one]
        _ = 1 := hC1
    have hE₂_inv2 : Einv₂ * E₂ = 1 := by
      calc
        Einv₂ * E₂ = Einv₁ * (Cinv * C) * E₁ := by simp only [Einv₂, E₂, Matrix.mul_assoc]
        _ = Einv₁ * E₁ := by rw [hC2, Matrix.mul_one]
        _ = 1 := hE₁_inv2
    have hmat₂_p : mat₂ pRow ⟨k, hk⟩ = 1 := by
      simp only [mat₂, C, elemScale_mul_apply, ↓reduceIte, inv_mul_cancel₀ hpiv_ne]
    set L := elemClearCol (K := K) pRow (fun r => mat₂ r ⟨k, hk⟩)
    set Linv := elemClearCol (K := K) pRow (fun r => -mat₂ r ⟨k, hk⟩)
    have hL1 : L * Linv = 1 := elemClearCol_mul_neg pRow _
    have hL2 : Linv * L = 1 := elemClearCol_neg_mul pRow _
    have hEM' : (L * E₂) * M₀ = L * mat₂ := by
      simp only [Matrix.mul_assoc, hE₂M]
    have hEE' : (L * E₂) * (Einv₂ * Linv) = 1 := by
      calc
        (L * E₂) * (Einv₂ * Linv) = L * (E₂ * Einv₂) * Linv := by simp only [Matrix.mul_assoc]
        _ = L * Linv := by rw [hE₂_inv1, Matrix.mul_one]
        _ = 1 := hL1
    have hE'E : (Einv₂ * Linv) * (L * E₂) = 1 := by
      calc
        (Einv₂ * Linv) * (L * E₂) = Einv₂ * (Linv * L) * E₂ := by simp only [Matrix.mul_assoc]
        _ = Einv₂ * E₂ := by rw [hL2, Matrix.mul_one]
        _ = 1 := hE₂_inv2
    have hLen' : (st.pivots ++ [((⟨k, hk⟩ : Fin n))]).length = st.rank + 1 := by
      simp [hLen]
    have hmat₁_old : ∀ idx : Fin st.pivots.length, ∀ r : Fin m,
        mat₁ r (st.pivots[idx]) = if r.val = idx.val then 1 else 0 := by
      intro idx r
      have hOld := (hPiv idx).2 (Equiv.swap pRow pIdx r)
      dsimp only [mat₁, S]
      rw [elemSwap_mul_apply, hOld]
      have hSwap_eq : (Equiv.swap pRow pIdx r).val = idx.val ↔ r.val = idx.val := by
        have hp1 : pRow.val ≠ idx.val := by
          have hi := idx.isLt; simp [pRow]; omega
        have hp2 : pIdx.val ≠ idx.val := by
          have hi := idx.isLt; have h1 := hsome.1; omega
        by_cases h1 : r = pRow
        · rw [h1, Equiv.swap_apply_left]
          exact ⟨fun h => False.elim (hp2 h), fun h => False.elim (hp1 h)⟩
        · by_cases h2 : r = pIdx
          · rw [h2, Equiv.swap_apply_right]
            exact ⟨fun h => False.elim (hp1 h), fun h => False.elim (hp2 h)⟩
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_cases ha : (Equiv.swap pRow pIdx r).val = idx.val
      · have hb : r.val = idx.val := hSwap_eq.mp ha
        simp [ha, hb]
      · have hb : r.val ≠ idx.val := fun h => ha (hSwap_eq.mpr h)
        simp [ha, hb]
    have hmat₂_old : ∀ idx : Fin st.pivots.length, ∀ r : Fin m,
        mat₂ r (st.pivots[idx]) = if r.val = idx.val then 1 else 0 := by
      intro idx r
      simp only [mat₂, C, elemScale_mul_apply, hmat₁_old idx]
      split_ifs with hrp hri
      · have hi := idx.isLt; rw [hrp] at hri; dsimp [pRow] at hri; omega
      · exact mul_zero _
      · rfl
      · rfl
    have hmat₁_zero : ∀ j : Fin n, j.val < k → ∀ r : Fin m, st.rank ≤ r.val → mat₁ r j = 0 := by
      intro j hj r hr
      dsimp only [mat₁, S]
      rw [elemSwap_mul_apply]
      apply hZero j hj
      by_cases h1 : r = pRow
      · subst h1; rw [Equiv.swap_apply_left]; exact hsome.1
      · by_cases h2 : r = pIdx
        · rw [h2, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hr
    have hmat₂_zero : ∀ j : Fin n, j.val < k → ∀ r : Fin m, st.rank ≤ r.val → mat₂ r j = 0 := by
      intro j hj r hr
      simp only [mat₂, C, elemScale_mul_apply, hmat₁_zero j hj r hr]
      split_ifs <;> simp
    refine ⟨hEM', hEE', hE'E, hLen', hrm, fun idx => ?_, fun j hj r hr => ?_, ?_⟩
    · by_cases hLast : idx.val < st.pivots.length
      · have hget : (st.pivots ++ [((⟨k, hk⟩ : Fin n))])[idx.val] = st.pivots[idx.val] :=
          List.getElem_append_left hLast
        constructor
        · change ((st.pivots ++ [((⟨k, hk⟩ : Fin n))])[idx.val]).val < k + 1
          rw [hget]
          exact Nat.lt_succ_of_lt (hPiv ⟨idx.val, hLast⟩).1
        · intro r
          change (L * mat₂) r ((st.pivots ++ [((⟨k, hk⟩ : Fin n))])[idx.val]) =
            if r.val = idx.val then 1 else 0
          rw [hget]
          dsimp only [L]
          rw [elemClearCol_mul_apply]
          have h1 := hmat₂_old ⟨idx.val, hLast⟩ r
          have h2 := hmat₂_old ⟨idx.val, hLast⟩ pRow
          change mat₂ r (st.pivots[idx.val]) = if r.val = idx.val then 1 else 0 at h1
          change mat₂ pRow (st.pivots[idx.val]) = if pRow.val = idx.val then 1 else 0 at h2
          rw [h1, h2]
          have hi : idx.val < st.rank := by rw [← hLen]; exact hLast
          have hp_ne : pRow.val ≠ idx.val := by simp [pRow]; omega
          simp only [hp_ne, ↓reduceIte, mul_zero, sub_zero]
          by_cases hrp : r = pRow
          · simp [hrp, hp_ne]
          · simp [hrp]
      · have hEqIdx : idx.val = st.pivots.length := by
          have := idx.isLt; simp at this; omega
        have hget : (st.pivots ++ [((⟨k, hk⟩ : Fin n))])[idx.val] = ⟨k, hk⟩ := by
          have hge : st.pivots.length ≤ idx.val := by omega
          rw [List.getElem_append_right hge]
          simp [hEqIdx]
        constructor
        · change ((st.pivots ++ [((⟨k, hk⟩ : Fin n))])[idx.val]).val < k + 1
          rw [hget]
          exact Nat.lt_succ_self k
        · intro r
          change (L * mat₂) r ((st.pivots ++ [((⟨k, hk⟩ : Fin n))])[idx.val]) =
            if r.val = idx.val then 1 else 0
          rw [hget]
          simp only [L, elemClearCol_mul_apply, hmat₂_p]
          have hr_iff : r = pRow ↔ r.val = idx.val := by
            rw [hEqIdx, hLen]
            exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩
          by_cases h1 : r = pRow
          · have h2 : r.val = idx.val := hr_iff.mp h1
            rw [h1] at h2 ⊢
            simp [h2]
          · have h2 : r.val ≠ idx.val := fun h => h1 (hr_iff.mpr h)
            simp [h2, h1, mul_one, sub_self]
    · dsimp only
      by_cases hjk : j.val < k
      · simp only [L, elemClearCol_mul_apply]
        have hrp : r ≠ pRow := fun h => by rw [h] at hr; simp [pRow] at hr
        simp only [hrp, ↓reduceIte]
        rw [hmat₂_zero j hjk r (Nat.le_of_succ_le hr), hmat₂_zero j hjk pRow (le_refl _),
          mul_zero, sub_zero]
      · have hjEq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hjEq
        simp only [L, elemClearCol_mul_apply, hmat₂_p]
        have hrp : r ≠ pRow := fun h => by rw [h] at hr; simp [pRow] at hr
        simp [hrp, mul_one, sub_self]
    · dsimp only
      rw [Nat.succ_mul k (3 * m * n + 2 * m + 1)]
      omega

/-- Every run `rrefLoop M₀ k hk` satisfies `IsRREFAt _ M₀ k`. -/
theorem rrefLoop_isRREFAt {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    ∀ (k : Nat) (hk : k ≤ n), IsRREFAt (rrefLoop M₀ k hk) M₀ k
  | 0, _ =>
    ⟨Matrix.one_mul M₀, Matrix.one_mul 1, Matrix.one_mul 1, rfl, Nat.zero_le m,
      fun idx => Fin.elim0 idx, fun j hj => by omega, by simp [rrefLoop]⟩
  | k + 1, hk =>
    rrefStep_preserves_isRREFAt hk (rrefLoop_isRREFAt M₀ k (Nat.le_of_succ_le hk))

/-- Complete RREF output for `M₀`. -/
def rrefResult {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) : RREFState K m n :=
  rrefLoop M₀ n (le_refl n)

/-- `rrefResult M₀` satisfies `IsRREFAt _ M₀ n`. -/
theorem rrefResult_spec {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    IsRREFAt (rrefResult M₀) M₀ n :=
  rrefLoop_isRREFAt M₀ n (le_refl n)

/-- Computable matrix rank via exact Gauss–Jordan RREF. -/
def rrefRank {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) : Nat :=
  (rrefResult M₀).rank

/-- Computable column-space basis of `M₀` extracted from its pivot columns. -/
def rrefBasis {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    Σ d : Nat, Matrix (Fin m) (Fin d) K :=
  let st := rrefResult M₀
  ⟨st.rank, fun i r =>
    if h : r.val < st.pivots.length then M₀ i (st.pivots[r.val]) else 0⟩

/-- Pivot columns extracted by `rrefBasis M₀` have full column rank `d` and span `colSpace M₀`. -/
theorem rrefBasis_spec {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    (rrefBasis M₀).2.rank = (rrefBasis M₀).1 ∧
    colSpace (rrefBasis M₀).2 = colSpace M₀ := by
  let st := rrefResult M₀
  rcases rrefResult_spec M₀ with ⟨hEM, hEEinv, hEinvE, hLen, hRankLe, hPiv, hZero, _⟩
  let B : Matrix (Fin m) (Fin st.rank) K := (rrefBasis M₀).2
  have hEB : ∀ (r : Fin m) (c : Fin st.rank),
      (st.E * B) r c = if r.val = c.val then 1 else 0 := by
    intro r c
    have hc : c.val < st.pivots.length := by rw [hLen]; exact c.isLt
    have hCol : (fun i => B i c) = fun i => M₀ i (st.pivots[c.val]) := by
      funext i; simp [rrefBasis, B, st, hc]
    calc
      (st.E * B) r c = ∑ t : Fin m, st.E r t * B t c := Matrix.mul_apply
      _ = ∑ t : Fin m, st.E r t * M₀ t (st.pivots[c.val]) := by
            refine Finset.sum_congr rfl fun t _ => by rw [congrFun hCol t]
      _ = (st.E * M₀) r (st.pivots[c.val]) := (Matrix.mul_apply).symm
      _ = st.mat r (st.pivots[c.val]) := by rw [hEM]
      _ = if r.val = c.val then 1 else 0 := (hPiv ⟨c.val, hc⟩).2 r
  have hKerB : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (st.E * B).mulVec x = 0 := by
      rw [← Matrix.mulVec_mulVec, show B.mulVec x = 0 from hx, Matrix.mulVec_zero]
    funext c
    have hc_m : c.val < m := lt_of_lt_of_le c.isLt hRankLe
    have hrow := congrFun hx' ⟨c.val, hc_m⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hsum : (∑ t : Fin st.rank, (st.E * B) ⟨c.val, hc_m⟩ t * x t) = x c := by
      rw [Finset.sum_eq_single c]
      · rw [hEB]; simp
      · intro t _ ht
        rw [hEB]
        have hne : (⟨c.val, hc_m⟩ : Fin m).val ≠ t.val :=
          fun h => ht (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsum]
    exact hrow
  have hRkB : B.rank = st.rank := by
    have hRK := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hKerB, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
    exact hRK
  have hColB : colSpace B = colSpace M₀ := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨fun j => ∑ c : Fin st.rank,
          (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0), ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      calc
        ∑ j : Fin n, M₀ i j * ∑ c : Fin st.rank,
            (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0)
          = ∑ j : Fin n, ∑ c : Fin st.rank,
              M₀ i j * (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ = ∑ c : Fin st.rank, ∑ j : Fin n,
              M₀ i j * (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0) :=
                Finset.sum_comm
        _ = ∑ c : Fin st.rank, B i c * x c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have hc : c.val < st.pivots.length := by rw [hLen]; exact c.isLt
              have hB_entry : B i c = M₀ i (st.pivots[c.val]) := by
                dsimp only [B, rrefBasis, st]
                rw [dite_eq_left_of_eq_true (eq_true hc)]
              rw [hB_entry]
              rw [Finset.sum_eq_single (st.pivots[c.val])]
              · simp [st]
              · intro j _ hj; simp [st, hj.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
    · rintro y ⟨v, rfl⟩
      let w : Fin st.rank → K := fun c =>
        (st.E * M₀).mulVec v ⟨c.val, lt_of_lt_of_le c.isLt hRankLe⟩
      refine ⟨w, ?_⟩
      have hEw : st.E.mulVec (B.mulVec w) = st.E.mulVec (M₀.mulVec v) := by
        ext r
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        by_cases hr : r.val < st.rank
        · simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single ⟨r.val, hr⟩]
          · rw [hEB]; simp [w, Matrix.mulVec, dotProduct]
          · intro c _ hc
            rw [hEB]
            have hne : r.val ≠ c.val := fun h => hc (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hr1 : (st.E * B).mulVec w r = 0 := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [hEB]
            have hne : r.val ≠ c.val := fun h => hr (h ▸ c.isLt)
            simp [hne]
          have hr2 : (st.E * M₀).mulVec v r = 0 := by
            rw [hEM]
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hZero j j.isLt r (le_of_not_gt hr), zero_mul]
          exact hr1.trans hr2.symm
      have hInv := congrArg st.Einv.mulVec hEw
      calc
        B.mulVecLin w = (1 : Matrix (Fin m) (Fin m) K).mulVec (B.mulVec w) :=
          (Matrix.one_mulVec _).symm
        _ = (st.Einv * st.E).mulVec (B.mulVec w) := by rw [hEinvE]
        _ = st.Einv.mulVec (st.E.mulVec (B.mulVec w)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = st.Einv.mulVec (st.E.mulVec (M₀.mulVec v)) := hInv
        _ = (st.Einv * st.E).mulVec (M₀.mulVec v) := Matrix.mulVec_mulVec _ _ _
        _ = M₀.mulVecLin v := by rw [hEinvE, Matrix.one_mulVec]; rfl
  exact ⟨hRkB, hColB⟩

/-- `rrefRank M₀` equals `M₀.rank` over any field with `DecidableEq`. -/
theorem rrefRank_eq_rank {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    rrefRank M₀ = M₀.rank := by
  have hb := rrefBasis_spec M₀
  calc
    rrefRank M₀ = (rrefBasis M₀).1 := rfl
    _ = (rrefBasis M₀).2.rank := hb.1.symm
    _ = Module.finrank K (colSpace (rrefBasis M₀).2) := (colSpace_finrank_eq_rank _).symm
    _ = Module.finrank K (colSpace M₀) := by rw [hb.2]
    _ = M₀.rank := colSpace_finrank_eq_rank M₀

end ComputableRREF

section KernelPrep

variable {K : Type*} [Field K]

/-- Auxiliary lemma: pivot columns of `st` are pairwise distinct because the reduced matrix has
distinct standard basis vectors in those columns. -/
theorem isRREFAt_pivots_nodup {m n : Nat} {st : RREFState K m n} {M₀ : Matrix (Fin m) (Fin n) K}
    {k : Nat} (hInv : IsRREFAt st M₀ k) : st.pivots.Nodup := by
  rcases hInv with ⟨_, _, _, hLen, hRankLe, hPiv, _, _⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  ext
  have h1 := (hPiv i).2 ⟨i.val, lt_of_lt_of_le (hLen ▸ i.isLt) hRankLe⟩
  have h2 := (hPiv j).2 ⟨i.val, lt_of_lt_of_le (hLen ▸ i.isLt) hRankLe⟩
  have hij' : st.pivots[i] = st.pivots[j] := hij
  rw [hij'] at h1
  rw [h1] at h2
  simp only [↓reduceIte] at h2
  by_contra hne
  have hzero : (if i.val = j.val then (1 : K) else 0) = 0 := by simp [hne]
  rw [hzero] at h2
  exact one_ne_zero h2

end KernelPrep

section ComputableKernelRREF

variable {K : Type*} [Field K] [DecidableEq K]

/-- Non-pivot columns in `Fin n` ordered canonically. -/
def nonPivotCols {m n : Nat} (st : RREFState K m n) : List (Fin n) :=
  (List.finRange n).filter (fun c => decide (c ∉ st.pivots))

/-- Canonical kernel basis matrix of `M₀` of width `(nonPivotCols (rrefResult M₀)).length`. -/
def rrefKernel {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    Σ k : Nat, Matrix (Fin n) (Fin k) K :=
  let st := rrefResult M₀
  let np := nonPivotCols st
  ⟨np.length, fun r idx =>
    let c := np[idx.val]
    match st.pivots.findIdx? (· == r) with
    | some pIdx => if h : pIdx < m then -(st.mat ⟨pIdx, h⟩ c) else 0
    | none => if r = c then 1 else 0⟩

/-- Certified kernel specification: columns of `(rrefKernel M₀).2` are linearly independent
and span `LinearMap.ker M₀.mulVecLin`, with `(rrefKernel M₀).1 + M₀.rank = n`. -/
theorem rrefKernel_spec {m n : Nat} (M₀ : Matrix (Fin m) (Fin n) K) :
    (rrefKernel M₀).2.rank = (rrefKernel M₀).1 ∧
    (rrefKernel M₀).1 + M₀.rank = n ∧
    (∀ v : Fin n → K, M₀.mulVec v = 0 ↔ v ∈ colSpace (rrefKernel M₀).2) := by
  let st := rrefResult M₀
  let np := nonPivotCols st
  let Kmat : Matrix (Fin n) (Fin np.length) K := (rrefKernel M₀).2
  have hSpec := rrefResult_spec M₀
  have hNodup := isRREFAt_pivots_nodup hSpec
  rcases hSpec with ⟨hEM, _, hEinvE, hLen, hRankLe, hPiv, hZero, _⟩
  have hNpNodup : np.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hNp_mem : ∀ c : Fin n, c ∈ np ↔ c ∉ st.pivots := by
    intro c
    simp [np, nonPivotCols, List.mem_filter, List.mem_finRange]
  have hFind_iff : ∀ (r : Fin n) (pIdx : Nat),
      st.pivots.findIdx? (· == r) = some pIdx ↔
        ∃ h : pIdx < st.pivots.length, st.pivots[pIdx] = r := by
    intro r pIdx
    constructor
    · intro hf
      have hlt : pIdx < st.pivots.length := List.findIdx?_eq_some_iff_findIdx_eq.mp hf |>.1
      refine ⟨hlt, ?_⟩
      have hp := List.findIdx?_eq_some_iff_getElem.mp hf
      simpa using hp.2.1
    · rintro ⟨hlt, hr⟩
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨hlt, by simpa using hr, fun j hj => ?_⟩
      intro heq
      have heq' : st.pivots[j] = st.pivots[pIdx] := by simpa [hr] using heq
      have hInj := List.nodup_iff_injective_getElem.mp hNodup
      have hfin : (⟨j, by omega⟩ : Fin st.pivots.length) = ⟨pIdx, hlt⟩ := hInj heq'
      have hv := congrArg Fin.val hfin
      dsimp at hv
      omega
  have hFind_none : ∀ (r : Fin n), st.pivots.findIdx? (· == r) = none ↔ r ∉ st.pivots := by
    intro r
    rw [List.findIdx?_eq_none_iff]
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h hm => h r hm rfl, fun h x hx heq => h (heq ▸ hx)⟩
  have hKer_cols : ∀ idx : Fin np.length, M₀.mulVec (fun r => Kmat r idx) = 0 := by
    intro idx
    let c := np[idx.val]
    have hc_not_piv : c ∉ st.pivots := (hNp_mem c).mp (List.getElem_mem idx.isLt)
    have hMat_zero : st.mat.mulVec (fun r => Kmat r idx) = 0 := by
      ext row
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hr : row.val < st.rank
      · have hrPiv : row.val < st.pivots.length := hLen ▸ hr
        let p := st.pivots[row.val]
        have hTerm : ∀ r : Fin n,
            st.mat row r * Kmat r idx =
              if r = p then -(st.mat row c) else if r = c then st.mat row c else 0 := by
          intro r
          dsimp only [Kmat, rrefKernel, st]
          change st.mat row r *
            (match st.pivots.findIdx? (· == r) with
            | some pIdx => if h : pIdx < m then -(st.mat ⟨pIdx, h⟩ c) else 0
            | none => if r = c then 1 else 0) = _
          cases hfi : st.pivots.findIdx? (· == r) with
          | none =>
            have hr_np : r ∉ st.pivots := (hFind_none r).mp hfi
            have hrp : r ≠ p := fun h => hr_np (h ▸ List.getElem_mem hrPiv)
            simp only [hrp, ↓reduceIte]
            split_ifs with hrc
            · subst hrc; exact mul_one _
            · exact mul_zero _
          | some pIdx =>
            obtain ⟨hpIdx, hget⟩ := (hFind_iff r pIdx).mp hfi
            have hpm : pIdx < m := lt_of_lt_of_le (hLen ▸ hpIdx) hRankLe
            simp only [hpm, ↓reduceDIte]
            have hmat_entry := (hPiv ⟨pIdx, hpIdx⟩).2 row
            have hget' : st.pivots[(⟨pIdx, hpIdx⟩ : Fin st.pivots.length)] = r := hget
            rw [hget'] at hmat_entry
            rw [hmat_entry]
            have hpIdx_eq : row.val = pIdx ↔ r = p := by
              constructor
              · intro h; rw [← hget]; congr 1; exact h.symm
              · intro h
                have hfin : (⟨pIdx, hpIdx⟩ : Fin st.pivots.length) = ⟨row.val, hrPiv⟩ :=
                  (List.nodup_iff_injective_getElem.mp hNodup) (by dsimp only; exact hget.trans h)
                exact (congrArg Fin.val hfin).symm
            by_cases h1 : row.val = pIdx <;> by_cases h2 : r = p
            · simp only [h1, h2, ↓reduceIte, one_mul]
              congr 2
              exact Fin.ext h1.symm
            · exact False.elim (h2 (hpIdx_eq.mp h1))
            · exact False.elim (h1 (hpIdx_eq.mpr h2))
            · have hrc : r ≠ c := fun h => hc_not_piv (h ▸ hget ▸ List.getElem_mem hpIdx)
              simp [h1, h2, hrc]
        rw [Finset.sum_congr rfl fun r _ => hTerm r]
        have hpc : p ≠ c := fun h => hc_not_piv (h ▸ List.getElem_mem hrPiv)
        have hSplit : ∀ r : Fin n,
            (if r = p then -(st.mat row c) else if r = c then st.mat row c else 0) =
              (if r = p then -(st.mat row c) else 0) + (if r = c then st.mat row c else 0) := by
          intro r
          by_cases h1 : r = p
          · subst h1; simp [hpc]
          · by_cases h2 : r = c
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [Finset.sum_congr rfl fun r _ => hSplit r, Finset.sum_add_distrib]
        simp [neg_add_cancel]
      · refine Finset.sum_eq_zero fun r _ => ?_
        rw [hZero r r.isLt row (le_of_not_gt hr), zero_mul]
    have hEinv := congrArg st.Einv.mulVec hMat_zero
    calc
      M₀.mulVec (fun r => Kmat r idx)
        = (1 : Matrix (Fin m) (Fin m) K).mulVec (M₀.mulVec (fun r => Kmat r idx)) :=
            (Matrix.one_mulVec _).symm
      _ = (st.Einv * st.E).mulVec (M₀.mulVec (fun r => Kmat r idx)) := by rw [hEinvE]
      _ = st.Einv.mulVec ((st.E * M₀).mulVec (fun r => Kmat r idx)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = st.Einv.mulVec (st.mat.mulVec (fun r => Kmat r idx)) := by rw [hEM]
      _ = 0 := by rw [hMat_zero, Matrix.mulVec_zero]
  have hKerCol_np : ∀ idx idx' : Fin np.length,
      Kmat (np[idx'.val]) idx = if idx' = idx then 1 else 0 := by
    intro idx idx'
    have hc_not_piv : np[idx'.val] ∉ st.pivots := (hNp_mem _).mp (List.getElem_mem idx'.isLt)
    have hfi : st.pivots.findIdx? (· == np[idx'.val]) = none := (hFind_none _).mpr hc_not_piv
    dsimp only [Kmat, rrefKernel, st]
    change (match st.pivots.findIdx? (· == np[idx'.val]) with
      | some pIdx => if h : pIdx < m then -(st.mat ⟨pIdx, h⟩ np[idx.val]) else 0
      | none => if np[idx'.val] = np[idx.val] then 1 else 0) = _
    rw [hfi]
    have hEq : np[idx'.val] = np[idx.val] ↔ idx' = idx := by
      constructor
      · intro h
        exact (List.nodup_iff_injective_getElem.mp hNpNodup) h
      · intro h; rw [h]
    rw [if_congr hEq rfl rfl]
  have hRkK : Kmat.rank = np.length := by
    have hKer0 : LinearMap.ker Kmat.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      funext idx
      have hrow := congrFun hw (np[idx.val])
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hsum : (∑ j : Fin np.length, Kmat (np[idx.val]) j * w j) = w idx := by
        rw [Finset.sum_eq_single idx]
        · rw [hKerCol_np]; simp
        · intro j _ hj
          rw [hKerCol_np]
          have hne : idx ≠ j := hj.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hsum]
      exact hrow
    have hRK := LinearMap.finrank_range_add_finrank_ker Kmat.mulVecLin
    rw [hKer0, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
    exact hRK
  have hCard : np.length + M₀.rank = n := by
    have hFilt : (List.finRange n).length =
        ((List.finRange n).filter (fun c => decide (c ∉ st.pivots))).length +
        ((List.finRange n).filter (fun c => decide (c ∈ st.pivots))).length := by
      have hGen : ∀ l : List (Fin n),
          l.length = (l.filter (fun c => decide (c ∉ st.pivots))).length +
            (l.filter (fun c => decide (c ∈ st.pivots))).length := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          by_cases ha : a ∈ st.pivots
          · have ha1 : decide (a ∉ st.pivots) = false := decide_eq_false (fun h => h ha)
            have ha2 : decide (a ∈ st.pivots) = true := decide_eq_true ha
            rw [List.filter_cons, ha1, List.filter_cons, ha2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have ha1 : decide (a ∉ st.pivots) = true := decide_eq_true ha
            have ha2 : decide (a ∈ st.pivots) = false := decide_eq_false ha
            rw [List.filter_cons, ha1, List.filter_cons, ha2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
      exact hGen (List.finRange n)
    have hPerm : List.Perm ((List.finRange n).filter (fun c => decide (c ∈ st.pivots)))
        st.pivots := by
      have hl₁ : ((List.finRange n).filter (fun c => decide (c ∈ st.pivots))).Nodup :=
        List.Nodup.filter _ (List.nodup_finRange n)
      refine List.perm_iff_count.mpr fun x => ?_
      by_cases hx : x ∈ st.pivots
      · have hx1 : x ∈ (List.finRange n).filter (fun c => decide (c ∈ st.pivots)) :=
          List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
        rw [List.count_eq_one_of_mem hl₁ hx1, List.count_eq_one_of_mem hNodup hx]
      · have hx1 : x ∉ (List.finRange n).filter (fun c => decide (c ∈ st.pivots)) :=
          fun h => hx (of_decide_eq_true (List.mem_filter.mp h).2)
        rw [List.count_eq_zero.mpr hx1, List.count_eq_zero.mpr hx]
    have hLen2 : ((List.finRange n).filter (fun c => decide (c ∈ st.pivots))).length = st.rank := by
      rw [hPerm.length_eq, hLen]
    rw [List.length_finRange] at hFilt
    have hnp_len : np.length = ((List.finRange n).filter (fun c => decide (c ∉ st.pivots))).length := rfl
    have hrk : rrefRank M₀ = M₀.rank := rrefRank_eq_rank M₀
    have hrk' : st.rank = M₀.rank := hrk
    omega
  refine ⟨hRkK, hCard, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · let w : Fin np.length → K := fun idx => v (np[idx.val])
    refine ⟨w, ?_⟩
    set u : Fin n → K := v - Kmat.mulVec w
    have hu_np : ∀ idx : Fin np.length, u (np[idx.val]) = 0 := by
      intro idx
      simp only [u, Pi.sub_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single idx]
      · rw [hKerCol_np]; simp [w]
      · intro j _ hj
        rw [hKerCol_np]
        have hne : idx ≠ j := hj.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu_nonpiv : ∀ r : Fin n, r ∉ st.pivots → u r = 0 := by
      intro r hr
      have hrm : r ∈ np := (hNp_mem r).mpr hr
      obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hrm
      rw [← heq]
      exact hu_np ⟨idx, hlt⟩
    have hMu : M₀.mulVec u = 0 := by
      have hKw : M₀.mulVec (Kmat.mulVec w) = 0 := by
        ext i
        have : Kmat.mulVec w = ∑ idx : Fin np.length, w idx • (fun r => Kmat r idx) := by
          ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [this, Matrix.mulVec_sum]
        simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          hKer_cols, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      simp [u, Matrix.mulVec_sub, hv, hKw]
    have hMat_u : st.mat.mulVec u = 0 := by
      rw [← hEM, ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_zero]
    have hu_zero : u = 0 := by
      funext r
      by_cases hr : r ∈ st.pivots
      · obtain ⟨pIdx, hpIdx, hget⟩ := List.mem_iff_getElem.mp hr
        have hp_lt_m : pIdx < m := lt_of_lt_of_le (hLen ▸ hpIdx) hRankLe
        have hrow := congrFun hMat_u ⟨pIdx, hp_lt_m⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        have hsum : (∑ c : Fin n, st.mat ⟨pIdx, hp_lt_m⟩ c * u c) = u r := by
          rw [Finset.sum_eq_single r]
          · have h1 := (hPiv ⟨pIdx, hpIdx⟩).2 ⟨pIdx, hp_lt_m⟩
            have hget' : st.pivots[(⟨pIdx, hpIdx⟩ : Fin st.pivots.length)] = r := hget
            rw [hget'] at h1
            simp only [↓reduceIte] at h1
            rw [h1, one_mul]
          · intro c _ hc
            by_cases hcp : c ∈ st.pivots
            · obtain ⟨qIdx, hqIdx, hqget⟩ := List.mem_iff_getElem.mp hcp
              have hq_ne_p : qIdx ≠ pIdx := fun h => hc (by subst h; exact hqget.symm.trans hget)
              have h1 := (hPiv ⟨qIdx, hqIdx⟩).2 ⟨pIdx, hp_lt_m⟩
              have hqget' : st.pivots[(⟨qIdx, hqIdx⟩ : Fin st.pivots.length)] = c := hqget
              rw [hqget'] at h1
              simp only [hq_ne_p.symm, ↓reduceIte] at h1
              rw [h1, zero_mul]
            · rw [hu_nonpiv c hcp, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hsum]
        exact hrow
      · exact hu_nonpiv r hr
    exact (sub_eq_zero.mp hu_zero).symm
  · rintro ⟨w, rfl⟩
    have hSum : (rrefKernel M₀).snd.mulVecLin w =
        ∑ idx : Fin np.length, w idx • (fun r => Kmat r idx) := by
      ext r
      dsimp only [Kmat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
    rw [hSum, Matrix.mulVec_sum]
    ext i
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hKer_cols, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

end ComputableKernelRREF

/-! ## Section 2: Computable Subspace Intersection and Linear System Solvers -/

section LinearBlockHelpers

variable {K : Type*}

/-- Splits an `(a + b) × k` matrix vertically into an `a × k` top matrix and `b × k` bottom matrix. -/
def splitVert {a b k : Nat} (Z : Matrix (Fin (a + b)) (Fin k) K) :
    Matrix (Fin a) (Fin k) K × Matrix (Fin b) (Fin k) K :=
  (fun i j => Z ⟨i.val, by omega⟩ j, fun i j => Z ⟨a + i.val, by omega⟩ j)

/-- Stacks an `a × k` top matrix and `b × k` bottom matrix into an `(a + b) × k` matrix. -/
def vertConcat {a b k : Nat} (X : Matrix (Fin a) (Fin k) K)
    (Y : Matrix (Fin b) (Fin k) K) : Matrix (Fin (a + b)) (Fin k) K :=
  fun i j => if hi : i.val < a then X ⟨i.val, hi⟩ j else Y ⟨i.val - a, by omega⟩ j

/-- Every `(a + b) × k` matrix equals `vertConcat` of its `splitVert` parts. -/
theorem vertConcat_splitVert {a b k : Nat} (Z : Matrix (Fin (a + b)) (Fin k) K) :
    vertConcat (splitVert Z).1 (splitVert Z).2 = Z := by
  ext i j
  simp only [vertConcat, splitVert]
  split_ifs with hi
  · rfl
  · congr 1; exact Fin.ext (by simp; omega)

/-- Horizontal concatenation `[U | V]` of `m × a` and `m × b` matrices into `m × (a + b)`. -/
def horizConcat {m a b : Nat} (U : Matrix (Fin m) (Fin a) K)
    (V : Matrix (Fin m) (Fin b) K) : Matrix (Fin m) (Fin (a + b)) K :=
  fun i j =>
    if hj : j.val < a then U i ⟨j.val, hj⟩ else V i ⟨j.val - a, by omega⟩

end LinearBlockHelpers

section LinearConcatProps

variable {K : Type*} [Field K]

/-- The column space of `horizConcat U V` equals `colSpace U ⊔ colSpace V`. -/
theorem colSpace_horizConcat {m a b : Nat} (U : Matrix (Fin m) (Fin a) K)
    (V : Matrix (Fin m) (Fin b) K) :
    colSpace (horizConcat U V) = colSpace U ⊔ colSpace V := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    let x₁ : Fin a → K := fun t => x (Fin.castAdd b t)
    let x₂ : Fin b → K := fun t => x (Fin.natAdd a t)
    have hsplit : (horizConcat U V).mulVecLin x = U.mulVecLin x₁ + V.mulVecLin x₂ := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, x₁, x₂]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hlt : (Fin.castAdd b t).val < a := t.isLt
        simp only [horizConcat, hlt, ↓reduceDIte]
        rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hnlt : ¬ (Fin.natAdd a t).val < a := by simp
        simp only [horizConcat, hnlt, ↓reduceDIte]
        congr 1; congr 1; exact Fin.ext (by simp)
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  · refine sup_le ?_ ?_
    · rintro y ⟨x₁, rfl⟩
      refine ⟨fun j => if hj : j.val < a then x₁ ⟨j.val, hj⟩ else 0, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_add]
      have hz : (∑ t : Fin b, horizConcat U V i (Fin.natAdd a t) *
          (if hj : (Fin.natAdd a t).val < a then x₁ ⟨(Fin.natAdd a t).val, hj⟩ else 0)) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        simp
      rw [hz, add_zero]
      symm
      refine Finset.sum_congr rfl fun t _ => ?_
      have hlt : (Fin.castAdd b t).val < a := t.isLt
      simp only [horizConcat, hlt, ↓reduceDIte]
      rfl
    · rintro y ⟨x₂, rfl⟩
      refine ⟨fun j => if hj : j.val < a then 0 else x₂ ⟨j.val - a, by omega⟩, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_add]
      have hz : (∑ t : Fin a, horizConcat U V i (Fin.castAdd b t) *
          (if hj : (Fin.castAdd b t).val < a then 0 else x₂ ⟨(Fin.castAdd b t).val - a, by omega⟩)) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        simp
      rw [hz, zero_add]
      symm
      refine Finset.sum_congr rfl fun t _ => ?_
      have hnlt : ¬ (Fin.natAdd a t).val < a := by simp
      simp only [horizConcat, hnlt, ↓reduceDIte]
      congr 1 <;> congr 1 <;> exact Fin.ext (by simp)

/-- Multiplication identity `[P | Q] * [X; Y] = P * X + Q * Y`. -/
theorem horizConcat_mul_vertConcat {m a b k : Nat}
    (P : Matrix (Fin m) (Fin a) K) (Q : Matrix (Fin m) (Fin b) K)
    (X : Matrix (Fin a) (Fin k) K) (Y : Matrix (Fin b) (Fin k) K) :
    horizConcat P Q * vertConcat X Y = P * X + Q * Y := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hlt : (Fin.castAdd b t).val < a := t.isLt
    simp only [horizConcat, vertConcat, hlt, ↓reduceDIte]
    rfl
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hnlt : ¬ (Fin.natAdd a t).val < a := by simp
    simp only [horizConcat, vertConcat, hnlt, ↓reduceDIte]
    congr 1
    · congr 1; exact Fin.ext (by simp)
    · congr 1; exact Fin.ext (by simp)

/-- `[P | Q]` has full column rank `a + b` iff `P.rank = a`, `Q.rank = b`, and
`Disjoint (colSpace P) (colSpace Q)`. -/
theorem horizConcat_full_rank_iff {m a b : Nat} (P : Matrix (Fin m) (Fin a) K)
    (Q : Matrix (Fin m) (Fin b) K) :
    (horizConcat P Q).rank = a + b ↔
      P.rank = a ∧ Q.rank = b ∧ Disjoint (colSpace P) (colSpace Q) := by
  rw [← colSpace_finrank_eq_rank, colSpace_horizConcat]
  constructor
  · intro hSup
    exact directSum_of_finrank_sup_eq (Matrix.rank_le_width P) (Matrix.rank_le_width Q) hSup
  · rintro ⟨hP, hQ, hDisj⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq (colSpace P) (colSpace Q)
    have hInf : (colSpace P ⊓ colSpace Q : Submodule K (Fin m → K)) = ⊥ := hDisj.eq_bot
    rw [hInf, finrank_bot, add_zero, colSpace_finrank_eq_rank, colSpace_finrank_eq_rank, hP, hQ] at h
    exact h

end LinearConcatProps

section LinearSolvers

variable {K : Type*} [Field K] [DecidableEq K]

/-- Computable subspace intersection basis `rrefInter U V` with `colSpace = colSpace U ⊓ colSpace V`. -/
def rrefInter {m a b : Nat} (U : Matrix (Fin m) (Fin a) K)
    (V : Matrix (Fin m) (Fin b) K) : Σ d : Nat, Matrix (Fin m) (Fin d) K :=
  let ker := rrefKernel (horizConcat U (-V))
  let Ktop : Matrix (Fin a) (Fin ker.1) K := fun i j => ker.2 (Fin.castAdd b i) j
  let W : Matrix (Fin m) (Fin ker.1) K := U * Ktop
  rrefBasis W

/-- Certified specification of `rrefInter`: full column rank and exact equality with
`colSpace U ⊓ colSpace V`. -/
theorem rrefInter_spec {m a b : Nat} (U : Matrix (Fin m) (Fin a) K)
    (V : Matrix (Fin m) (Fin b) K) :
    (rrefInter U V).2.rank = (rrefInter U V).1 ∧
    colSpace (rrefInter U V).2 = colSpace U ⊓ colSpace V := by
  let ker := rrefKernel (horizConcat U (-V))
  let Ktop : Matrix (Fin a) (Fin ker.1) K := fun i j => ker.2 (Fin.castAdd b i) j
  let W : Matrix (Fin m) (Fin ker.1) K := U * Ktop
  have hKer := rrefKernel_spec (horizConcat U (-V))
  have hBas := rrefBasis_spec W
  have hColW : colSpace W = colSpace U ⊓ colSpace V := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      let kv : Fin (a + b) → K := ker.2.mulVec w
      have hKvKer : (horizConcat U (-V)).mulVec kv = 0 := (hKer.2.2 kv).mpr ⟨w, rfl⟩
      let x₁ : Fin a → K := fun i => kv (Fin.castAdd b i)
      let x₂ : Fin b → K := fun j => kv (Fin.natAdd a j)
      have hx1 : W.mulVecLin w = U.mulVec x₁ := by
        have hKx : Ktop.mulVec w = x₁ := by
          ext i
          simp [Ktop, kv, x₁, Matrix.mulVec, dotProduct]
        dsimp only [W]
        rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hKx]
      have hSplit : (horizConcat U (-V)).mulVec kv = U.mulVec x₁ - V.mulVec x₂ := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, x₁, x₂]
        rw [Fin.sum_univ_add, sub_eq_add_neg]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hlt : (Fin.castAdd b t).val < a := t.isLt
          simp only [horizConcat, hlt, ↓reduceDIte]
          rfl
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hnlt : ¬ (Fin.natAdd a t).val < a := by simp
          simp only [horizConcat, hnlt, ↓reduceDIte, Matrix.neg_apply, neg_mul]
          exact congrArg (fun col => -(V i col * kv (Fin.natAdd a t))) (Fin.ext (by simp))
      have hx2 : U.mulVec x₁ = V.mulVec x₂ := by
        rw [hSplit] at hKvKer
        exact sub_eq_zero.mp hKvKer
      exact ⟨⟨x₁, hx1 ▸ rfl⟩, ⟨x₂, (hx1.trans hx2) ▸ rfl⟩⟩
    · rintro y ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      let kv : Fin (a + b) → K := fun t =>
        if ht : t.val < a then x₁ ⟨t.val, ht⟩ else x₂ ⟨t.val - a, by omega⟩
      have hKvKer : (horizConcat U (-V)).mulVec kv = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [Fin.sum_univ_add]
        have h1 : (∑ s : Fin a, horizConcat U (-V) i (Fin.castAdd b s) *
            kv (Fin.castAdd b s)) = U.mulVec x₁ i := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hlt : (Fin.castAdd b s).val < a := s.isLt
          simp only [horizConcat, kv, hlt, ↓reduceDIte]
          rfl
        have h2 : (∑ s : Fin b, horizConcat U (-V) i (Fin.natAdd a s) *
            kv (Fin.natAdd a s)) = -V.mulVec x₂ i := by
          rw [← neg_inj, neg_neg, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hnlt : ¬ (Fin.natAdd a s).val < a := by simp
          simp only [horizConcat, kv, hnlt, ↓reduceDIte, Matrix.neg_apply, neg_mul, neg_neg]
          congr 1
          · congr 1; exact Fin.ext (by simp)
          · congr 1; exact Fin.ext (by simp)
        rw [h1, h2]
        have hy1 : U.mulVec x₁ i = y i := congrFun hx₁ i
        have hy2 : V.mulVec x₂ i = y i := congrFun hx₂ i
        rw [hy1, hy2, add_neg_cancel]
      obtain ⟨w, hw⟩ := (hKer.2.2 kv).mp hKvKer
      refine ⟨w, ?_⟩
      have hTop : Ktop.mulVec w = x₁ := by
        ext t
        have hrow := congrFun hw (Fin.castAdd b t)
        simpa [Ktop, kv, Matrix.mulVec, dotProduct, t.isLt] using hrow
      simpa [W, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTop] using hx₁
  exact ⟨hBas.1, hBas.2.trans hColW⟩

/-- Computable unique linear solver `rrefSolveUnique M B` solving `M * X = B` when `M` has full
column rank `d`. -/
def rrefSolveUnique {m d k : Nat} (M : Matrix (Fin m) (Fin d) K)
    (B : Matrix (Fin m) (Fin k) K) : Option (Matrix (Fin d) (Fin k) K) :=
  let st := rrefResult M
  if _hrk : st.rank = d then
    if _hdm : d ≤ m then
      let rhs := st.E * B
      let X : Matrix (Fin d) (Fin k) K := fun row col =>
        match st.pivots.findIdx? (· == row) with
        | some r => if h : r < m then rhs ⟨r, h⟩ col else 0
        | none => 0
      if M * X = B then some X else none
    else none
  else none

/-- Soundness and completeness of `rrefSolveUnique`: returns `some X` iff `M.rank = d` and
`M * X = B` (in which case `X` is the unique solution). -/
theorem rrefSolveUnique_iff {m d k : Nat} (M : Matrix (Fin m) (Fin d) K)
    (B : Matrix (Fin m) (Fin k) K) (X : Matrix (Fin d) (Fin k) K) :
    rrefSolveUnique M B = some X ↔ M.rank = d ∧ M * X = B := by
  let st := rrefResult M
  have hSpec := rrefResult_spec M
  have hNodup := isRREFAt_pivots_nodup hSpec
  have hrk_eq : st.rank = M.rank := rrefRank_eq_rank M
  rcases hSpec with ⟨hEM, _, _, hLen, hRankLe, hPiv, _, _⟩
  constructor
  · intro hsome
    dsimp only [rrefSolveUnique] at hsome
    split_ifs at hsome with h1 h2 h3
    · cases hsome
      exact ⟨hrk_eq.symm.trans h1, h3⟩
  · rintro ⟨hMrk, hMX⟩
    have hrk : st.rank = d := hrk_eq.trans hMrk
    have hdm : d ≤ m := hrk ▸ hRankLe
    have hcard : st.pivots.toFinset.card = (Finset.univ : Finset (Fin d)).card := by
      rw [List.toFinset_card_of_nodup hNodup, Finset.card_univ, Fintype.card_fin, hLen, hrk]
    have huniv : st.pivots.toFinset = Finset.univ :=
      Finset.eq_univ_of_card st.pivots.toFinset (by simpa [Finset.card_univ] using hcard)
    have hmem : ∀ row : Fin d, row ∈ st.pivots := fun row => by
      have : row ∈ st.pivots.toFinset := huniv ▸ Finset.mem_univ row
      exact List.mem_toFinset.mp this
    have hX_eq : (fun row col =>
        match st.pivots.findIdx? (· == row) with
        | some r => if h : r < m then (st.E * B) ⟨r, h⟩ col else 0
        | none => 0) = X := by
      ext row col
      obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp (hmem row)
      have hfind : st.pivots.findIdx? (· == row) = some r := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨hr_lt, by simpa using hr_eq, fun j hj heq => ?_⟩
        have heq' : st.pivots[j] = st.pivots[r] := by simpa [hr_eq] using heq
        have hfin : (⟨j, by omega⟩ : Fin st.pivots.length) = ⟨r, hr_lt⟩ :=
          (List.nodup_iff_injective_getElem.mp hNodup) heq'
        have hv := congrArg Fin.val hfin
        dsimp at hv
        omega
      have hrm : r < m := lt_of_lt_of_le (hLen ▸ hr_lt) hRankLe
      simp only [hfind, hrm, ↓reduceDIte]
      have hEMX : (st.E * B) ⟨r, hrm⟩ col = (st.mat * X) ⟨r, hrm⟩ col := by
        rw [← hMX, ← Matrix.mul_assoc, hEM]
      rw [hEMX, Matrix.mul_apply]
      rw [Finset.sum_eq_single row]
      · have hp := (hPiv ⟨r, hr_lt⟩).2 ⟨r, hrm⟩
        have hr_eq' : st.pivots[(⟨r, hr_lt⟩ : Fin st.pivots.length)] = row := hr_eq
        rw [hr_eq'] at hp
        simp only [↓reduceIte] at hp
        rw [hp, one_mul]
      · intro c _ hc
        obtain ⟨rc, hrc_lt, hrc_eq⟩ := List.mem_iff_getElem.mp (hmem c)
        have hrc_ne : r ≠ rc := fun h => hc (by subst h; exact hrc_eq.symm.trans hr_eq)
        have hp := (hPiv ⟨rc, hrc_lt⟩).2 ⟨r, hrm⟩
        have hrc_eq' : st.pivots[(⟨rc, hrc_lt⟩ : Fin st.pivots.length)] = c := hrc_eq
        rw [hrc_eq'] at hp
        simp only [hrc_ne, ↓reduceIte] at hp
        rw [hp, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRankCond : (rrefResult M).rank = d := hrk
    dsimp only [rrefSolveUnique]
    rw [dite_eq_left_of_eq_true (eq_true hRankCond), dite_eq_left_of_eq_true (eq_true hdm)]
    rw [show (fun (row : Fin d) (col : Fin k) =>
        match st.pivots.findIdx? (· == row) with
        | some r => if h : r < m then (st.E * B) ⟨r, h⟩ col else 0
        | none => 0) = X from hX_eq]
    simp [hMX]

/-- Computable unique right linear solver `rrefSolveRightUnique C N` solving `X * C = N`
when `C` has full row rank `d`. -/
def rrefSolveRightUnique {d n k : Nat} (C : Matrix (Fin d) (Fin n) K)
    (N : Matrix (Fin k) (Fin n) K) : Option (Matrix (Fin k) (Fin d) K) :=
  (rrefSolveUnique Cᵀ Nᵀ).map Matrix.transpose

/-- Soundness and completeness of `rrefSolveRightUnique`: returns `some X` iff `C.rank = d`
and `X * C = N`. -/
theorem rrefSolveRightUnique_iff {d n k : Nat} (C : Matrix (Fin d) (Fin n) K)
    (N : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin k) (Fin d) K) :
    rrefSolveRightUnique C N = some X ↔ C.rank = d ∧ X * C = N := by
  dsimp only [rrefSolveRightUnique]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨XT, hXT, htr⟩
    have hSpec := (rrefSolveUnique_iff Cᵀ Nᵀ XT).mp hXT
    subst htr
    refine ⟨(Matrix.rank_transpose C).symm.trans hSpec.1, ?_⟩
    have := congrArg Matrix.transpose hSpec.2
    simpa [Matrix.transpose_mul] using this
  · rintro ⟨hCrk, hXC⟩
    refine ⟨Xᵀ, (rrefSolveUnique_iff Cᵀ Nᵀ Xᵀ).mpr ⟨?_, ?_⟩, Matrix.transpose_transpose X⟩
    · rw [Matrix.rank_transpose]; exact hCrk
    · rw [← Matrix.transpose_mul, hXC]

/-- Computable unique direct-sum solver solving `P * X + Q * Y = T` when `P, Q` have full column
rank and disjoint column spaces. -/
def rrefDirectSumSolveUnique {n a b k : Nat}
    (P : Matrix (Fin n) (Fin a) K) (Q : Matrix (Fin n) (Fin b) K)
    (T : Matrix (Fin n) (Fin k) K) :
    Option (Matrix (Fin a) (Fin k) K × Matrix (Fin b) (Fin k) K) :=
  (rrefSolveUnique (horizConcat P Q) T).map splitVert

/-- Soundness and completeness of `rrefDirectSumSolveUnique`. -/
theorem rrefDirectSumSolveUnique_iff {n a b k : Nat}
    (P : Matrix (Fin n) (Fin a) K) (Q : Matrix (Fin n) (Fin b) K)
    (T : Matrix (Fin n) (Fin k) K)
    (X : Matrix (Fin a) (Fin k) K) (Y : Matrix (Fin b) (Fin k) K) :
    rrefDirectSumSolveUnique P Q T = some (X, Y) ↔
      (P.rank = a ∧ Q.rank = b ∧ Disjoint (colSpace P) (colSpace Q)) ∧
      P * X + Q * Y = T := by
  dsimp only [rrefDirectSumSolveUnique]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨Z, hZ, hsp⟩
    have hSpec := (rrefSolveUnique_iff (horizConcat P Q) T Z).mp hZ
    have hEqZ : Z = vertConcat X Y := by
      have := vertConcat_splitVert Z
      rw [hsp] at this
      exact this.symm
    rw [hEqZ, horizConcat_mul_vertConcat] at hSpec
    exact ⟨(horizConcat_full_rank_iff P Q).mp hSpec.1, hSpec.2⟩
  · rintro ⟨hRank, hEq⟩
    refine ⟨vertConcat X Y, (rrefSolveUnique_iff (horizConcat P Q) T (vertConcat X Y)).mpr
      ⟨(horizConcat_full_rank_iff P Q).mpr hRank, ?_⟩, ?_⟩
    · rw [horizConcat_mul_vertConcat]; exact hEq
    · ext i j <;> simp [splitVert, vertConcat]

end LinearSolvers

/-! ## Section 3: Repaired Section 4.1 (`p = 3`) and Section 4.2 (`p ≥ 3`) Algorithms -/

section RepairedAlgorithms

section NoDecidableHelpers

variable {K : Type*} [Field K]

/-- Formal counterexample to published Section 4.1 Step 2 (`[Koiran24-E1]`):
whenever `n < r`, the published inclusion `Im(M₂) ⊆ V₂` together with the published proof
equation `B₀ * C₁ = M₂` (`Im(M₂) ⊆ Im(B₀) = V₁`) forces `M₂ = 0`, contradicting
`rank([A₀, A₁]) = 2 * (r - n) > r - n`. -/
theorem published_step2_inconsistent {n r : Nat} (hlt : n < r)
    {A₀ A₁ : Matrix (Fin n) (Fin n) K} {B₀ B₁ : Matrix (Fin n) (Fin (r - n)) K}
    {M₁ M₂ : Matrix (Fin n) (Fin n) K} {C₁ : Matrix (Fin (r - n)) (Fin n) K}
    (hRankComm : (commMat A₀ A₁).rank = 2 * (r - n))
    (hB₀ : B₀.rank = r - n)
    (hDisj : Disjoint (colSpace B₀) (colSpace B₁))
    (hEq : M₁ - M₂ = commMat A₀ A₁)
    (hIm₁ : colSpace M₁ ≤ colSpace B₀)
    (hIm₂ : colSpace M₂ ≤ colSpace B₁)
    (hPubProof : B₀ * C₁ = M₂) : False := by
  have hIm₂_B₀ : colSpace M₂ ≤ colSpace B₀ := by
    rw [← hPubProof]
    exact colSpace_mul_le B₀ C₁
  have hIm₂_bot : colSpace M₂ = ⊥ := by
    have hle : colSpace M₂ ≤ colSpace B₀ ⊓ colSpace B₁ := le_inf hIm₂_B₀ hIm₂
    rw [hDisj.eq_bot] at hle
    exact le_bot_iff.mp hle
  have hM₂_zero : M₂ = 0 := by
    ext i j
    have hv : M₂.mulVecLin (Pi.single j (1 : K)) ∈ colSpace M₂ := ⟨Pi.single j 1, rfl⟩
    rw [hIm₂_bot] at hv
    have hv0 : M₂.mulVecLin (Pi.single j (1 : K)) i = 0 := congrFun hv i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv0
  have hCommEq : commMat A₀ A₁ = M₁ := by
    rw [← hEq, hM₂_zero, sub_zero]
  have hLe : (commMat A₀ A₁).rank ≤ r - n := by
    calc
      (commMat A₀ A₁).rank = M₁.rank := by rw [hCommEq]
      _ = Module.finrank K (colSpace M₁) := (colSpace_finrank_eq_rank M₁).symm
      _ ≤ Module.finrank K (colSpace B₀) := Submodule.finrank_mono hIm₁
      _ = B₀.rank := colSpace_finrank_eq_rank B₀
      _ = r - n := hB₀
  omega

/-- Helper: reindexing columns by a subtype equality preserves `rank` and `colSpace`. -/
theorem castCols_rank_and_colSpace {m a b : Nat} (M : Matrix (Fin m) (Fin a) K)
    (hab : a = b) :
    let M' : Matrix (Fin m) (Fin b) K := fun i j => M i ⟨j.val, lt_of_lt_of_eq j.isLt hab.symm⟩
    M'.rank = M.rank ∧ colSpace M' = colSpace M := by
  subst hab
  exact ⟨rfl, rfl⟩

/-- Auxiliary helper: any square matrix `Q` with a left inverse `QInv * Q = 1` has full rank `d`. -/
theorem rank_eq_of_mul_inv {d : Nat} (Q QInv : Matrix (Fin d) (Fin d) K)
    (hInv : QInv * Q = 1) : Q.rank = d := by
  have hKer : LinearMap.ker Q.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    calc
      x = (1 : Matrix (Fin d) (Fin d) K).mulVec x := (Matrix.one_mulVec x).symm
      _ = (QInv * Q).mulVec x := by rw [hInv]
      _ = QInv.mulVec (Q.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [show Q.mulVec x = 0 from hx, Matrix.mulVec_zero]
  have hRK := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [hKer, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
  exact hRK

/-- Negating a matrix preserves its rank over any field. -/
theorem rank_neg {K : Type*} [Field K] {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    (-M).rank = M.rank := by
  rw [← colSpace_finrank_eq_rank, colSpace_neg, colSpace_finrank_eq_rank]

/-- Right-multiplying a matrix by a two-sided invertible square matrix preserves `colSpace`. -/
theorem colSpace_mul_gl {K : Type*} [Field K] {n d : Nat}
    (B : Matrix (Fin n) (Fin d) K) (M MInv : Matrix (Fin d) (Fin d) K)
    (h1 : M * MInv = 1) (_h2 : MInv * M = 1) :
    colSpace (B * M) = colSpace B := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    refine ⟨M.mulVec x, ?_⟩
    exact Matrix.mulVec_mulVec x B M
  · rintro y ⟨x, rfl⟩
    refine ⟨MInv.mulVec x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, h1,
      Matrix.mul_one]

end NoDecidableHelpers

section DecidableSolvers

variable {K : Type*} [Field K] [DecidableEq K]

/-- Computable verifier checking the Section 3.1 triple rank and direct-sum conditions
(`TripleHypothesis`) for three indices `k, l, m : Fin p` using exact RREF ranks. -/
def checkTripleHyp {p n r : Nat} (_hnr : n ≤ r) (A : Fin p → Matrix (Fin n) (Fin n) K)
    (k l m : Fin p) : Bool :=
  (rrefRank (commMat (A k) (A l)) == 2 * (r - n)) &&
  (rrefRank (commMat (A k) (A m)) == 2 * (r - n)) &&
  (rrefRank (commMat (A l) (A m)) == 2 * (r - n)) &&
  (rrefRank (horizConcat (commMat (A k) (A l)) (commMat (A k) (A m))) == 3 * (r - n)) &&
  (rrefRank (horizConcat (commMat (A l) (A k)) (commMat (A l) (A m))) == 3 * (r - n)) &&
  (rrefRank (horizConcat (commMat (A m) (A k)) (commMat (A m) (A l))) == 3 * (r - n))

/-- `checkTripleHyp hnr A k l m = true` iff `TripleHypothesis hnr A k l m` holds. -/
theorem checkTripleHyp_iff {p n r : Nat} (hnr : n ≤ r) (A : Fin p → Matrix (Fin n) (Fin n) K)
    (k l m : Fin p) :
    checkTripleHyp hnr A k l m = true ↔ TripleHypothesis hnr A k l m := by
  simp only [checkTripleHyp, Bool.and_eq_true, beq_iff_eq, rrefRank_eq_rank]
  rw [← colSpace_finrank_eq_rank (horizConcat (commMat (A k) (A l)) (commMat (A k) (A m))),
    ← colSpace_finrank_eq_rank (horizConcat (commMat (A l) (A k)) (commMat (A l) (A m))),
    ← colSpace_finrank_eq_rank (horizConcat (commMat (A m) (A k)) (commMat (A m) (A l))),
    colSpace_horizConcat, colSpace_horizConcat, colSpace_horizConcat]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- Stage 1 of repaired Section 4.1 (`p = 3`): given candidate `n × (r - n)` bases `B₀, B₁, B₂`,
solves Steps 2–6 and recovers the gauge-aligned top-right blocks `B₁', B₂'` and bottom-left blocks
`C₀, C₁, C₂`. -/
def algTripleStage1 {n r : Nat} (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (B₀ B₁ B₂ : Matrix (Fin n) (Fin (r - n)) K) :
    Option (Matrix (Fin n) (Fin (r - n)) K × Matrix (Fin n) (Fin (r - n)) K ×
      Matrix (Fin (r - n)) (Fin n) K × Matrix (Fin (r - n)) (Fin n) K ×
      Matrix (Fin (r - n)) (Fin n) K) :=
  match rrefDirectSumSolveUnique B₁ (-B₀) (commMat (A 0) (A 1)),
        rrefDirectSumSolveUnique B₂ (-B₀) (commMat (A 0) (A 2)),
        rrefDirectSumSolveUnique B₂ (-B₁) (commMat (A 1) (A 2)) with
  | some (U₁₀, C₁), some (_U₂₀, C₂), some (W₂₁, W₁₂) =>
    match rrefSolveRightUnique C₁ W₂₁, rrefSolveRightUnique C₂ W₁₂ with
    | some Q₂, some Q₁ =>
      match rrefSolveUnique Q₁ (1 : Matrix (Fin (r - n)) (Fin (r - n)) K),
            rrefSolveUnique Q₂ (1 : Matrix (Fin (r - n)) (Fin (r - n)) K) with
      | some Q₁Inv, some _ =>
        some (B₁ * Q₁, B₂ * Q₂, Q₁Inv * U₁₀, C₁, C₂)
      | _, _ => none
    | _, _ => none
  | _, _, _ => none

/-- Stage 2 of repaired Section 4.1 (`p = 3`): given aligned `B₀, B₁', B₂'` and `C₀, C₁, C₂`,
solves repaired Steps 7–9 for `(D₀, D₁, D₂)` and checks all three pairwise commutativities. -/
def algTripleStage2 {n r : Nat} (hnr : n ≤ r)
    (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (B₀ B₁' B₂' : Matrix (Fin n) (Fin (r - n)) K)
    (C₀ C₁ C₂ : Matrix (Fin (r - n)) (Fin n) K) :
    Option (Fin 3 → Matrix (Fin r) (Fin r) K) :=
  match rrefDirectSumSolveUnique B₂' (-B₁') (A 1 * B₂' - A 2 * B₁'),
        rrefDirectSumSolveUnique B₁' (-B₀) (A 0 * B₁' - A 1 * B₀) with
  | some (D₁, D₂), some (D₀, D₁') =>
    if D₁' = D₁ then
      let Z : Fin 3 → Matrix (Fin r) (Fin r) K := fun i =>
        match i with
        | ⟨0, _⟩ => ofBlocks hnr (A 0) B₀ C₀ D₀
        | ⟨1, _⟩ => ofBlocks hnr (A 1) B₁' C₁ D₁
        | ⟨2, _⟩ => ofBlocks hnr (A 2) B₂' C₂ D₂
      if (Z 0 * Z 1 = Z 1 * Z 0) ∧ (Z 0 * Z 2 = Z 2 * Z 0) ∧ (Z 1 * Z 2 = Z 2 * Z 1) then
        some Z
      else none
    else none
  | _, _ => none

/-- Combined Section 4.1 solver from candidate `n × (r - n)` bases `B₀, B₁, B₂`. -/
def algTripleFromBases {n r : Nat} (hnr : n ≤ r)
    (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (B₀ B₁ B₂ : Matrix (Fin n) (Fin (r - n)) K) :
    Option (Fin 3 → Matrix (Fin r) (Fin r) K) :=
  match algTripleStage1 A B₀ B₁ B₂ with
  | some (B₁', B₂', C₀, C₁, C₂) => algTripleStage2 hnr A B₀ B₁' B₂' C₀ C₁ C₂
  | none => none

/-- Soundness of `algTripleStage2`: any returned `Z` is a genuine commuting extension of `A`. -/
theorem algTripleStage2_sound {n r : Nat} (hnr : n ≤ r)
    (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (B₀ B₁' B₂' : Matrix (Fin n) (Fin (r - n)) K)
    (C₀ C₁ C₂ : Matrix (Fin (r - n)) (Fin n) K)
    (Z : Fin 3 → Matrix (Fin r) (Fin r) K)
    (hRun : algTripleStage2 hnr A B₀ B₁' B₂' C₀ C₁ C₂ = some Z) :
    IsCommutingExt hnr A Z := by
  dsimp only [algTripleStage2] at hRun
  cases hds1 : rrefDirectSumSolveUnique B₂' (-B₁') (A 1 * B₂' - A 2 * B₁') with
  | none => rw [hds1] at hRun; simp at hRun
  | some q1 =>
    rw [hds1] at hRun
    cases hds2 : rrefDirectSumSolveUnique B₁' (-B₀) (A 0 * B₁' - A 1 * B₀) with
    | none => rw [hds2] at hRun; simp at hRun
    | some q2 =>
      rw [hds2] at hRun
      dsimp only at hRun
      split_ifs at hRun with hD hComm
      cases hRun
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rcases i with ⟨i, hi⟩
        rcases j with ⟨j, hj⟩
        match i, hi, j, hj with
        | 0, _, 0, _ => rfl
        | 0, _, 1, _ => exact hComm.1
        | 0, _, 2, _ => exact hComm.2.1
        | 1, _, 0, _ => exact hComm.1.symm
        | 1, _, 1, _ => rfl
        | 1, _, 2, _ => exact hComm.2.2
        | 2, _, 0, _ => exact hComm.2.1.symm
        | 2, _, 1, _ => exact hComm.2.2.symm
        | 2, _, 2, _ => rfl
      · rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simp [topLeftBlock_ofBlocks]
        | 1, _ => simp [topLeftBlock_ofBlocks]
        | 2, _ => simp [topLeftBlock_ofBlocks]

/-- Soundness of `algTripleFromBases`: any returned `Z` is a genuine commuting extension of `A`. -/
theorem algTripleFromBases_sound {n r : Nat} (hnr : n ≤ r)
    (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (B₀ B₁ B₂ : Matrix (Fin n) (Fin (r - n)) K)
    (Z : Fin 3 → Matrix (Fin r) (Fin r) K)
    (hRun : algTripleFromBases hnr A B₀ B₁ B₂ = some Z) :
    IsCommutingExt hnr A Z := by
  dsimp only [algTripleFromBases] at hRun
  cases hs1 : algTripleStage1 A B₀ B₁ B₂ with
  | none => rw [hs1] at hRun; simp at hRun
  | some s =>
    rw [hs1] at hRun
    exact algTripleStage2_sound hnr A B₀ s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 Z hRun

/-- Repaired Section 4.1 algorithm (`Theorem 11`) for `p = 3`: repairs Step 1 dimension
(`B_k : Matrix (Fin n) (Fin (r - n)) K`), Step 2 sign/containment (`M₁ - M₂ = [A₀, A₁]`
with `Im(M₁) ⊆ V₁` and `Im(M₂) ⊆ V₀`), gauge alignment across `V₀, V₁, V₂`, and Steps 3–9. -/
def algSize3 {n r : Nat} (hnr : n ≤ r) (A : Fin 3 → Matrix (Fin n) (Fin n) K) :
    Option (Fin 3 → Matrix (Fin r) (Fin r) K) :=
  if checkTripleHyp hnr A 0 1 2 then
    let V₀ := rrefInter (commMat (A 0) (A 1)) (commMat (A 0) (A 2))
    let V₁ := rrefInter (commMat (A 1) (A 0)) (commMat (A 1) (A 2))
    let V₂ := rrefInter (commMat (A 2) (A 0)) (commMat (A 2) (A 1))
    if h₀ : V₀.1 = r - n then
      if h₁ : V₁.1 = r - n then
        if h₂ : V₂.1 = r - n then
          let B₀ : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
            V₀.2 i ⟨j.val, lt_of_lt_of_eq j.isLt h₀.symm⟩
          let B₁ : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
            V₁.2 i ⟨j.val, lt_of_lt_of_eq j.isLt h₁.symm⟩
          let B₂ : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
            V₂.2 i ⟨j.val, lt_of_lt_of_eq j.isLt h₂.symm⟩
          algTripleFromBases hnr A B₀ B₁ B₂
        else none
      else none
    else none
  else none

/-- Soundness of `algSize3`: any returned `Z` is a genuine commuting extension of `A`. -/
theorem algSize3_sound {n r : Nat} (hnr : n ≤ r) (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (Z : Fin 3 → Matrix (Fin r) (Fin r) K) (hRun : algSize3 hnr A = some Z) :
    IsCommutingExt hnr A Z := by
  dsimp only [algSize3] at hRun
  split_ifs at hRun
  exact algTripleFromBases_sound hnr A _ _ _ Z hRun

/-- Completeness of `algSize3` (`Theorem 11`): if `TripleHypothesis hnr A 0 1 2` holds and `A`
admits any commuting extension of size `r`, then `algSize3 hnr A` succeeds and returns one. -/
theorem algSize3_complete {n r : Nat} (hnr : n ≤ r) (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (hT : TripleHypothesis hnr A 0 1 2) (hHas : HasCommutingExt hnr A) :
    ∃ Z : Fin 3 → Matrix (Fin r) (Fin r) K, algSize3 hnr A = some Z := by
  obtain ⟨Z_orig, hExt_orig⟩ := hHas
  have hCheck : checkTripleHyp hnr A 0 1 2 = true := (checkTripleHyp_iff hnr A 0 1 2).mpr hT
  have hCS_inter : ∀ k : Fin 3,
      colSpace (topRightBlock hnr (Z_orig k)) =
        match k with
        | ⟨0, _⟩ => colSpace (commMat (A 0) (A 1)) ⊓ colSpace (commMat (A 0) (A 2))
        | ⟨1, _⟩ => colSpace (commMat (A 1) (A 0)) ⊓ colSpace (commMat (A 1) (A 2))
        | ⟨2, _⟩ => colSpace (commMat (A 2) (A 0)) ⊓ colSpace (commMat (A 2) (A 1)) := by
    intro k
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      exact cor5_colSpace_block_eq_inter hnr hExt_orig hT.1 hT.2.1 hT.2.2.2.1
    | 1, _ =>
      have h10 : (commMat (A 1) (A 0)).rank = 2 * (r - n) := by
        rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact hT.1
      exact cor5_colSpace_block_eq_inter hnr hExt_orig h10 hT.2.2.1 hT.2.2.2.2.1
    | 2, _ =>
      have h20 : (commMat (A 2) (A 0)).rank = 2 * (r - n) := by
        rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact hT.2.1
      have h21 : (commMat (A 2) (A 1)).rank = 2 * (r - n) := by
        rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact hT.2.2.1
      exact cor5_colSpace_block_eq_inter hnr hExt_orig h20 h21 hT.2.2.2.2.2
  have hD01 := lemma3_full_rank_decomp hnr hExt_orig hT.1
  have hD02 := lemma3_full_rank_decomp hnr hExt_orig hT.2.1
  let V₀ := rrefInter (commMat (A 0) (A 1)) (commMat (A 0) (A 2))
  let V₁ := rrefInter (commMat (A 1) (A 0)) (commMat (A 1) (A 2))
  let V₂ := rrefInter (commMat (A 2) (A 0)) (commMat (A 2) (A 1))
  have hV₀_sp := rrefInter_spec (commMat (A 0) (A 1)) (commMat (A 0) (A 2))
  have hV₁_sp := rrefInter_spec (commMat (A 1) (A 0)) (commMat (A 1) (A 2))
  have hV₂_sp := rrefInter_spec (commMat (A 2) (A 0)) (commMat (A 2) (A 1))
  have h₀ : V₀.1 = r - n := by
    have hEq := (hV₀_sp.2).trans (hCS_inter 0).symm
    rw [← hV₀_sp.1, ← colSpace_finrank_eq_rank, hEq, colSpace_finrank_eq_rank]
    exact hD01.2.1
  have h₁ : V₁.1 = r - n := by
    have hEq := (hV₁_sp.2).trans (hCS_inter 1).symm
    rw [← hV₁_sp.1, ← colSpace_finrank_eq_rank, hEq, colSpace_finrank_eq_rank]
    exact hD01.2.2.1
  have h₂ : V₂.1 = r - n := by
    have hEq := (hV₂_sp.2).trans (hCS_inter 2).symm
    rw [← hV₂_sp.1, ← colSpace_finrank_eq_rank, hEq, colSpace_finrank_eq_rank]
    exact hD02.2.2.1
  let B₀ : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
    V₀.2 i ⟨j.val, lt_of_lt_of_eq j.isLt h₀.symm⟩
  let B₁ : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
    V₁.2 i ⟨j.val, lt_of_lt_of_eq j.isLt h₁.symm⟩
  let B₂ : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
    V₂.2 i ⟨j.val, lt_of_lt_of_eq j.isLt h₂.symm⟩
  have hB₀_spec : B₀.rank = r - n ∧ colSpace B₀ = colSpace (topRightBlock hnr (Z_orig 0)) := by
    have hC := castCols_rank_and_colSpace V₀.2 h₀
    refine ⟨(hC.1).trans (hV₀_sp.1.trans h₀), (hC.2).trans (hV₀_sp.2.trans (hCS_inter 0).symm)⟩
  have hB₁_spec : B₁.rank = r - n ∧ colSpace B₁ = colSpace (topRightBlock hnr (Z_orig 1)) := by
    have hC := castCols_rank_and_colSpace V₁.2 h₁
    refine ⟨(hC.1).trans (hV₁_sp.1.trans h₁), (hC.2).trans (hV₁_sp.2.trans (hCS_inter 1).symm)⟩
  have hB₂_spec : B₂.rank = r - n ∧ colSpace B₂ = colSpace (topRightBlock hnr (Z_orig 2)) := by
    have hC := castCols_rank_and_colSpace V₂.2 h₂
    refine ⟨(hC.1).trans (hV₂_sp.1.trans h₂), (hC.2).trans (hV₂_sp.2.trans (hCS_inter 2).symm)⟩
  obtain ⟨Q₀, Q₀Inv, hQ₀1, hQ₀2, hQ₀_eq⟩ := exists_gl_gauge_of_colSpace_eq
    hD01.2.1 hB₀_spec.1 hB₀_spec.2.symm
  let Z : Fin 3 → Matrix (Fin r) (Fin r) K := fun k => rhoAction hnr Q₀ Q₀Inv (Z_orig k)
  have hExtZ : IsCommutingExt hnr A Z := rhoAction_isCommutingExt hnr hExt_orig hQ₀1
  have hZ0_top : topRightBlock hnr (Z 0) = B₀ := by
    dsimp only [Z]
    rw [rhoAction_blocks, topRightBlock_ofBlocks, ← hQ₀_eq]
  have hZ1_col : colSpace B₁ = colSpace (topRightBlock hnr (Z 1)) := by
    dsimp only [Z]
    rw [hB₁_spec.2, rhoAction_blocks, topRightBlock_ofBlocks]
    exact (colSpace_mul_gl _ Q₀ Q₀Inv hQ₀1 hQ₀2).symm
  have hZ2_col : colSpace B₂ = colSpace (topRightBlock hnr (Z 2)) := by
    dsimp only [Z]
    rw [hB₂_spec.2, rhoAction_blocks, topRightBlock_ofBlocks]
    exact (colSpace_mul_gl _ Q₀ Q₀Inv hQ₀1 hQ₀2).symm
  have hDZ01 := lemma3_full_rank_decomp hnr hExtZ hT.1
  have hDZ02 := lemma3_full_rank_decomp hnr hExtZ hT.2.1
  have hDZ12 := lemma3_full_rank_decomp hnr hExtZ hT.2.2.1
  obtain ⟨Q₁, Q₁Inv, hQ₁1, hQ₁2, hQ₁_eq⟩ := exists_gl_gauge_of_colSpace_eq
    hB₁_spec.1 hDZ01.2.2.1 hZ1_col
  obtain ⟨Q₂, Q₂Inv, hQ₂1, hQ₂2, hQ₂_eq⟩ := exists_gl_gauge_of_colSpace_eq
    hB₂_spec.1 hDZ02.2.2.1 hZ2_col
  let C₀ := botLeftBlock hnr (Z 0)
  let C₁ := botLeftBlock hnr (Z 1)
  let C₂ := botLeftBlock hnr (Z 2)
  let D₀ := botRightBlock hnr (Z 0)
  let D₁ := botRightBlock hnr (Z 1)
  let D₂ := botRightBlock hnr (Z 2)
  have hC01 := lemma3_commutator_eq_blocks hnr hExtZ 0 1
  have hC02 := lemma3_commutator_eq_blocks hnr hExtZ 0 2
  have hC12 := lemma3_commutator_eq_blocks hnr hExtZ 1 2
  have hDs10 : Disjoint (colSpace B₁) (colSpace (-B₀)) := by
    rw [colSpace_neg, hZ1_col, ← hZ0_top]
    exact hDZ01.2.2.2.2.2.2.1.symm
  have hDs20 : Disjoint (colSpace B₂) (colSpace (-B₀)) := by
    rw [colSpace_neg, hZ2_col, ← hZ0_top]
    exact hDZ02.2.2.2.2.2.2.1.symm
  have hDs21 : Disjoint (colSpace B₂) (colSpace (-B₁)) := by
    rw [colSpace_neg, hZ1_col, hZ2_col]
    exact hDZ12.2.2.2.2.2.2.1.symm
  have hSolve1 : rrefDirectSumSolveUnique B₁ (-B₀) (commMat (A 0) (A 1)) =
      some (Q₁ * C₀, C₁) := by
    rw [rrefDirectSumSolveUnique_iff]
    refine ⟨⟨hB₁_spec.1, (rank_neg B₀).trans hB₀_spec.1, hDs10⟩, ?_⟩
    rw [Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQ₁_eq, ← hZ0_top, hC01]
  have hSolve2 : rrefDirectSumSolveUnique B₂ (-B₀) (commMat (A 0) (A 2)) =
      some (Q₂ * C₀, C₂) := by
    rw [rrefDirectSumSolveUnique_iff]
    refine ⟨⟨hB₂_spec.1, (rank_neg B₀).trans hB₀_spec.1, hDs20⟩, ?_⟩
    rw [Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQ₂_eq, ← hZ0_top, hC02]
  have hSolve3 : rrefDirectSumSolveUnique B₂ (-B₁) (commMat (A 1) (A 2)) =
      some (Q₂ * C₁, Q₁ * C₂) := by
    rw [rrefDirectSumSolveUnique_iff]
    refine ⟨⟨hB₂_spec.1, (rank_neg B₁).trans hB₁_spec.1, hDs21⟩, ?_⟩
    rw [Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQ₂_eq,
      ← Matrix.mul_assoc, ← hQ₁_eq, hC12]
  have hSolveQ2 : rrefSolveRightUnique C₁ (Q₂ * C₁) = some Q₂ :=
    (rrefSolveRightUnique_iff C₁ (Q₂ * C₁) Q₂).mpr ⟨hDZ01.2.2.2.2.1, rfl⟩
  have hSolveQ1 : rrefSolveRightUnique C₂ (Q₁ * C₂) = some Q₁ :=
    (rrefSolveRightUnique_iff C₂ (Q₁ * C₂) Q₁).mpr ⟨hDZ02.2.2.2.2.1, rfl⟩
  have hSolveQ1Inv : rrefSolveUnique Q₁ (1 : Matrix (Fin (r - n)) (Fin (r - n)) K) =
      some Q₁Inv :=
    (rrefSolveUnique_iff Q₁ 1 Q₁Inv).mpr ⟨rank_eq_of_mul_inv Q₁ Q₁Inv hQ₁2, hQ₁1⟩
  have hSolveQ2Inv : rrefSolveUnique Q₂ (1 : Matrix (Fin (r - n)) (Fin (r - n)) K) =
      some Q₂Inv :=
    (rrefSolveUnique_iff Q₂ 1 Q₂Inv).mpr ⟨rank_eq_of_mul_inv Q₂ Q₂Inv hQ₂2, hQ₂1⟩
  have hStage1 : algTripleStage1 A B₀ B₁ B₂ =
      some (topRightBlock hnr (Z 1), topRightBlock hnr (Z 2), C₀, C₁, C₂) := by
    dsimp only [algTripleStage1]
    rw [hSolve1, hSolve2, hSolve3]
    dsimp only
    rw [hSolveQ2, hSolveQ1]
    dsimp only
    rw [hSolveQ1Inv, hSolveQ2Inv]
    dsimp only
    rw [← hQ₁_eq, ← hQ₂_eq, ← Matrix.mul_assoc, hQ₁2, Matrix.one_mul]
  have hTR12 := lemma6_topRight_commutator hnr hExtZ 1 2
  have hTR01 := lemma6_topRight_commutator hnr hExtZ 0 1
  have hSolveD12 : rrefDirectSumSolveUnique (topRightBlock hnr (Z 2)) (-(topRightBlock hnr (Z 1)))
      (A 1 * topRightBlock hnr (Z 2) - A 2 * topRightBlock hnr (Z 1)) = some (D₁, D₂) := by
    rw [rrefDirectSumSolveUnique_iff]
    refine ⟨⟨hDZ12.2.2.1, (rank_neg _).trans hDZ12.2.1, ?_⟩, ?_⟩
    · rw [colSpace_neg]; exact hDZ12.2.2.2.2.2.2.1.symm
    · rw [Matrix.neg_mul, ← sub_eq_add_neg]; exact hTR12
  have hSolveD01 : rrefDirectSumSolveUnique (topRightBlock hnr (Z 1)) (-B₀)
      (A 0 * topRightBlock hnr (Z 1) - A 1 * B₀) = some (D₀, D₁) := by
    rw [rrefDirectSumSolveUnique_iff]
    refine ⟨⟨hDZ01.2.2.1, (rank_neg _).trans hB₀_spec.1, ?_⟩, ?_⟩
    · rw [colSpace_neg, ← hZ0_top]; exact hDZ01.2.2.2.2.2.2.1.symm
    · rw [Matrix.neg_mul, ← sub_eq_add_neg, ← hZ0_top]; exact hTR01
  have hStage2 : algTripleStage2 hnr A B₀ (topRightBlock hnr (Z 1)) (topRightBlock hnr (Z 2))
      C₀ C₁ C₂ = some Z := by
    dsimp only [algTripleStage2]
    rw [hSolveD12, hSolveD01]
    dsimp only
    have hZ_eq : (fun i : Fin 3 => match i with
        | ⟨0, _⟩ => ofBlocks hnr (A 0) B₀ C₀ D₀
        | ⟨1, _⟩ => ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁
        | ⟨2, _⟩ => ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂) = Z := by
      funext i
      fin_cases i
      · change ofBlocks hnr (A 0) B₀ C₀ D₀ = Z 0
        apply ext_blocks hnr
        · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 0).symm
        · rw [topRightBlock_ofBlocks, hZ0_top]
        · rw [botLeftBlock_ofBlocks]
        · rw [botRightBlock_ofBlocks]
      · change ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁ = Z 1
        apply ext_blocks hnr
        · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 1).symm
        · rw [topRightBlock_ofBlocks]
        · rw [botLeftBlock_ofBlocks]
        · rw [botRightBlock_ofBlocks]
      · change ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂ = Z 2
        apply ext_blocks hnr
        · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 2).symm
        · rw [topRightBlock_ofBlocks]
        · rw [botLeftBlock_ofBlocks]
        · rw [botRightBlock_ofBlocks]
    have hCond :
        ofBlocks hnr (A 0) B₀ C₀ D₀ * ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁ =
          ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁ * ofBlocks hnr (A 0) B₀ C₀ D₀ ∧
        ofBlocks hnr (A 0) B₀ C₀ D₀ * ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂ =
          ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂ * ofBlocks hnr (A 0) B₀ C₀ D₀ ∧
        ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁ *
            ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂ =
          ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂ *
            ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁ := by
      have h0 := congrFun hZ_eq 0
      have h1 := congrFun hZ_eq 1
      have h2 := congrFun hZ_eq 2
      change (fun i : Fin 3 => match i with
          | ⟨0, _⟩ => ofBlocks hnr (A 0) B₀ C₀ D₀
          | ⟨1, _⟩ => ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁
          | ⟨2, _⟩ => ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂) 0 = Z 0 at h0
      change (fun i : Fin 3 => match i with
          | ⟨0, _⟩ => ofBlocks hnr (A 0) B₀ C₀ D₀
          | ⟨1, _⟩ => ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁
          | ⟨2, _⟩ => ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂) 1 = Z 1 at h1
      change (fun i : Fin 3 => match i with
          | ⟨0, _⟩ => ofBlocks hnr (A 0) B₀ C₀ D₀
          | ⟨1, _⟩ => ofBlocks hnr (A 1) (topRightBlock hnr (Z 1)) C₁ D₁
          | ⟨2, _⟩ => ofBlocks hnr (A 2) (topRightBlock hnr (Z 2)) C₂ D₂) 2 = Z 2 at h2
      dsimp only at h0 h1 h2
      rw [h0, h1, h2]
      exact ⟨hExtZ.1 0 1, hExtZ.1 0 2, hExtZ.1 1 2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hCond), hZ_eq]
  refine ⟨Z, ?_⟩
  dsimp only [algSize3]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hCheck),
    dite_eq_left_of_eq_true (eq_true h₀), dite_eq_left_of_eq_true (eq_true h₁),
    dite_eq_left_of_eq_true (eq_true h₂)]
  dsimp only [algTripleFromBases]
  rw [hStage1]
  dsimp only
  rw [hStage2]

/-- Sequences a finite family of `Option` computations into an `Option` family. -/
def seqFinOption {α : Type*} : ∀ (m : Nat), (Fin m → Option α) → Option (Fin m → α)
  | 0, _ => some (fun i => Fin.elim0 i)
  | m + 1, f =>
    match f ⟨m, Nat.lt_succ_self m⟩, seqFinOption m (fun i => f (Fin.castSucc i)) with
    | some x, some g => some (fun i => if h : i.val < m then g ⟨i.val, h⟩ else x)
    | _, _ => none

/-- `seqFinOption m f = some g` iff `f i = some (g i)` for every `i : Fin m`. -/
theorem seqFinOption_eq_some_iff {α : Type*} :
    ∀ (m : Nat) (f : Fin m → Option α) (g : Fin m → α),
      seqFinOption m f = some g ↔ ∀ i : Fin m, f i = some (g i)
  | 0, f, g => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      dsimp only [seqFinOption]
      congr 1; funext i; exact Fin.elim0 i
  | m + 1, f, g => by
    constructor
    · intro h i
      dsimp only [seqFinOption] at h
      cases hx : f ⟨m, Nat.lt_succ_self m⟩ with
      | none => rw [hx] at h; simp at h
      | some x =>
        rw [hx] at h
        cases hg : seqFinOption m (fun j => f (Fin.castSucc j)) with
        | none => rw [hg] at h; simp at h
        | some g' =>
          rw [hg] at h
          dsimp only at h
          cases h
          by_cases hi : i.val < m
          · have ih := (seqFinOption_eq_some_iff m (fun j => f (Fin.castSucc j)) g').mp hg
              ⟨i.val, hi⟩
            simpa [hi, Fin.castSucc] using ih
          · have him : i = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
            subst him
            simp [hx]
    · intro hall
      have ih := (seqFinOption_eq_some_iff m (fun j => f (Fin.castSucc j))
        (fun j => g (Fin.castSucc j))).mpr (fun j => hall (Fin.castSucc j))
      dsimp only [seqFinOption]
      rw [hall ⟨m, Nat.lt_succ_self m⟩, ih]
      dsimp only
      congr 1
      funext i
      by_cases hi : i.val < m
      · simp [hi, Fin.castSucc]
      · have him : i = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
        subst him
        simp

/-- Single extension step for `k : Fin p` in Section 4.2 (`[Koiran24-E4]`): recovers
`Z_k = ofBlocks A_k B_k C_k D_k` locked to `(Z₀, Z₁)` without drifting gauges across pairs. -/
def algExtendFromPair {p n r : Nat} (hnr : n ≤ r) (hp : 3 ≤ p)
    (A : Fin p → Matrix (Fin n) (Fin n) K)
    (Z₀ Z₁ : Matrix (Fin r) (Fin r) K) (k : Fin p) : Option (Matrix (Fin r) (Fin r) K) :=
  let idx0 : Fin p := ⟨0, by omega⟩
  let idx1 : Fin p := ⟨1, by omega⟩
  if checkTripleHyp hnr A idx0 idx1 k then
    let V_k := rrefInter (commMat (A k) (A idx0)) (commMat (A k) (A idx1))
    if hk : V_k.1 = r - n then
      let B_k_raw : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
        V_k.2 i ⟨j.val, lt_of_lt_of_eq j.isLt hk.symm⟩
      let B₀ := topRightBlock hnr Z₀
      let C₀ := botLeftBlock hnr Z₀
      let D₀ := botRightBlock hnr Z₀
      let B₁ := topRightBlock hnr Z₁
      match rrefDirectSumSolveUnique B_k_raw (-B₀) (commMat (A idx0) (A k)),
            rrefDirectSumSolveUnique B_k_raw (-B₁) (commMat (A idx1) (A k)) with
      | some (U_k0, C_k), some (_W_k1, C_k') =>
        if C_k' = C_k then
          match rrefSolveRightUnique C₀ U_k0 with
          | some Q_k =>
            let B_k := B_k_raw * Q_k
            match rrefSolveUnique B₀ (B_k * D₀ - (A idx0 * B_k - A k * B₀)) with
            | some D_k => some (ofBlocks hnr (A k) B_k C_k D_k)
            | none => none
          | none => none
        else none
      | _, _ => none
    else none
  else none

/-- Helper: any matrix produced by `algExtendFromPair` has `A k` as its top-left block. -/
theorem algExtendFromPair_topLeft {p n r : Nat} (hnr : n ≤ r) (hp : 3 ≤ p)
    (A : Fin p → Matrix (Fin n) (Fin n) K)
    (Z₀ Z₁ Z_k : Matrix (Fin r) (Fin r) K) (k : Fin p)
    (hRun : algExtendFromPair hnr hp A Z₀ Z₁ k = some Z_k) :
    topLeftBlock hnr Z_k = A k := by
  dsimp only [algExtendFromPair] at hRun
  split_ifs at hRun with hchk hk
  let B_k_raw : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
    (rrefInter (commMat (A k) (A ⟨0, by omega⟩)) (commMat (A k) (A ⟨1, by omega⟩))).2
      i ⟨j.val, lt_of_lt_of_eq j.isLt hk.symm⟩
  cases hds1 : rrefDirectSumSolveUnique B_k_raw (-topRightBlock hnr Z₀)
      (commMat (A ⟨0, by omega⟩) (A k)) with
  | none => rw [hds1] at hRun; simp at hRun
  | some pA =>
    cases hds2 : rrefDirectSumSolveUnique B_k_raw (-topRightBlock hnr Z₁)
        (commMat (A ⟨1, by omega⟩) (A k)) with
    | none => rw [hds1, hds2] at hRun; simp at hRun
    | some pB =>
      rw [hds1, hds2] at hRun
      dsimp only at hRun
      split_ifs at hRun
      cases hq : rrefSolveRightUnique (botLeftBlock hnr Z₀) pA.1 with
      | none => rw [hq] at hRun; simp at hRun
      | some Qk =>
        rw [hq] at hRun
        dsimp only at hRun
        cases hd : rrefSolveUnique (topRightBlock hnr Z₀)
            (B_k_raw * Qk * botRightBlock hnr Z₀ -
              (A ⟨0, by omega⟩ * (B_k_raw * Qk) - A k * topRightBlock hnr Z₀)) with
        | none => rw [hd] at hRun; simp at hRun
        | some Dk =>
          rw [hd] at hRun
          dsimp only at hRun
          have hZ := Option.some.inj hRun
          rw [← hZ]
          exact topLeftBlock_ofBlocks hnr _ _ _ _

/-- Repaired Section 4.2 algorithm (`Theorem 13`) for `p ≥ 3`: runs `algSize3` on `(A₀, A₁, A₂)`,
locks `(Z₀, Z₁)` (`[Koiran24-E4]`), extends each `k ≥ 3`, and verifies all `p * (p - 1) / 2` pairs. -/
def algGeneral {p n r : Nat} (hnr : n ≤ r) (A : Fin p → Matrix (Fin n) (Fin n) K) :
    Option (Fin p → Matrix (Fin r) (Fin r) K) :=
  if hp : 3 ≤ p then
    let A₃ : Fin 3 → Matrix (Fin n) (Fin n) K := fun i => A ⟨i.val, lt_of_lt_of_le i.isLt hp⟩
    match algSize3 hnr A₃ with
    | some Z₃ =>
      let perIdx : Fin p → Option (Matrix (Fin r) (Fin r) K) := fun k =>
        if hk : k.val < 3 then some (Z₃ ⟨k.val, hk⟩)
        else algExtendFromPair hnr hp A (Z₃ 0) (Z₃ 1) k
      match seqFinOption p perIdx with
      | some Z =>
        if ∀ i j : Fin p, Z i * Z j = Z j * Z i then some Z else none
      | none => none
    | none => none
  else none

/-- Soundness of `algGeneral`: any returned `Z` is a genuine commuting extension of `A`. -/
theorem algGeneral_sound {p n r : Nat} (hnr : n ≤ r) (A : Fin p → Matrix (Fin n) (Fin n) K)
    (Z : Fin p → Matrix (Fin r) (Fin r) K) (hRun : algGeneral hnr A = some Z) :
    IsCommutingExt hnr A Z := by
  dsimp only [algGeneral] at hRun
  split_ifs at hRun with hp
  cases hs3 : algSize3 hnr (fun i : Fin 3 => A ⟨i.val, lt_of_lt_of_le i.isLt hp⟩) with
  | none => rw [hs3] at hRun; simp at hRun
  | some Z₃ =>
    rw [hs3] at hRun
    have hExt3 := algSize3_sound hnr _ Z₃ hs3
    dsimp only at hRun
    cases hseq : seqFinOption p _ with
    | none => rw [hseq] at hRun; simp at hRun
    | some Z' =>
      rw [hseq] at hRun
      dsimp only at hRun
      split_ifs at hRun with hComm
      cases hRun
      have hPer := (seqFinOption_eq_some_iff p _ Z).mp hseq
      refine ⟨hComm, fun k => ?_⟩
      have hk := hPer k
      by_cases hlt : k.val < 3
      · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hk
        have hZ := Option.some.inj hk
        rw [← hZ]
        exact hExt3.2 ⟨k.val, hlt⟩
      · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hk
        exact algExtendFromPair_topLeft hnr hp A (Z₃ 0) (Z₃ 1) _ k hk

/-- Completeness of `algGeneral` (`Theorem 13`): if `3 ≤ p`, `HasCommutingExt hnr A`, and
`TripleHypothesis hnr A 0 1 k` holds for every `k ≥ 2`, then `algGeneral hnr A` succeeds. -/
theorem algGeneral_complete {p n r : Nat} (hp : 3 ≤ p) (hnr : n ≤ r)
    (A : Fin p → Matrix (Fin n) (Fin n) K)
    (hTriples : ∀ k : Fin p, 2 ≤ k.val → TripleHypothesis hnr A ⟨0, by omega⟩ ⟨1, by omega⟩ k)
    (hHas : HasCommutingExt hnr A) :
    ∃ Z : Fin p → Matrix (Fin r) (Fin r) K, algGeneral hnr A = some Z := by
  obtain ⟨Z_orig, hExt_orig⟩ := hHas
  let A₃ : Fin 3 → Matrix (Fin n) (Fin n) K := fun i => A ⟨i.val, lt_of_lt_of_le i.isLt hp⟩
  let Z_orig₃ : Fin 3 → Matrix (Fin r) (Fin r) K := fun i => Z_orig ⟨i.val, lt_of_lt_of_le i.isLt hp⟩
  have hExt_orig₃ : IsCommutingExt hnr A₃ Z_orig₃ :=
    ⟨fun i j => hExt_orig.1 ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ ⟨j.val, lt_of_lt_of_le j.isLt hp⟩,
      fun i => hExt_orig.2 ⟨i.val, lt_of_lt_of_le i.isLt hp⟩⟩
  have hT012 : TripleHypothesis hnr A₃ 0 1 2 :=
    hTriples ⟨2, by omega⟩ (le_refl 2)
  obtain ⟨Z₃, hAlg3⟩ := algSize3_complete hnr A₃ hT012 ⟨Z_orig₃, hExt_orig₃⟩
  have hExt₃ : IsCommutingExt hnr A₃ Z₃ := algSize3_sound hnr A₃ Z₃ hAlg3
  have hAllT : ∀ l : Fin 3, l ≠ 0 → ∃ m : Fin 3, m ≠ 0 ∧ m ≠ l ∧
      TripleHypothesis hnr A₃ 0 l m := by
    intro l hl
    fin_cases l
    · exact absurd rfl hl
    · exact ⟨2, by decide, by decide, hT012⟩
    · refine ⟨1, by decide, by decide, ?_⟩
      rcases hT012 with ⟨h01, h02, h12, s0, s1, s2⟩
      refine ⟨h02, h01, ?_, ?_, ?_, ?_⟩
      · rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact h12
      · rw [sup_comm]; simpa using s0
      · simpa using s2
      · simpa using s1
  have hUniq : ExtEquiv hnr Z_orig₃ Z₃ :=
    (theorem10_uniqueness hnr (by omega : 3 ≤ 3) (A := A₃) hAllT).2 Z_orig₃ Z₃ hExt_orig₃ hExt₃
  obtain ⟨M, MInv, hM1, hM2, hRho⟩ := hUniq
  let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => rhoAction hnr M MInv (Z_orig k)
  have hExtZ : IsCommutingExt hnr A Z := rhoAction_isCommutingExt hnr hExt_orig hM1
  have hAgree3 : ∀ i : Fin 3, Z ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ = Z₃ i :=
    fun i => (hRho i).symm
  have hPer : ∀ k : Fin p,
      (if hk : k.val < 3 then some (Z₃ ⟨k.val, hk⟩)
       else algExtendFromPair hnr hp A (Z₃ 0) (Z₃ 1) k) = some (Z k) := by
    intro k
    by_cases hlt : k.val < 3
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact congrArg some (hAgree3 ⟨k.val, hlt⟩).symm
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hk2 : 2 ≤ k.val := by omega
      have hTk := hTriples k hk2
      have hCheck : checkTripleHyp hnr A ⟨0, by omega⟩ ⟨1, by omega⟩ k = true :=
        (checkTripleHyp_iff hnr A ⟨0, by omega⟩ ⟨1, by omega⟩ k).mpr hTk
      let idx0 : Fin p := ⟨0, by omega⟩
      let idx1 : Fin p := ⟨1, by omega⟩
      have hk0 : (commMat (A k) (A idx0)).rank = 2 * (r - n) := by
        rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact hTk.2.1
      have hk1 : (commMat (A k) (A idx1)).rank = 2 * (r - n) := by
        rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact hTk.2.2.1
      have hCS_k := cor5_colSpace_block_eq_inter hnr hExtZ hk0 hk1 hTk.2.2.2.2.2
      have hD0k := lemma3_full_rank_decomp hnr hExtZ hTk.2.1
      have hD1k := lemma3_full_rank_decomp hnr hExtZ hTk.2.2.1
      let V_k := rrefInter (commMat (A k) (A idx0)) (commMat (A k) (A idx1))
      have hV_sp := rrefInter_spec (commMat (A k) (A idx0)) (commMat (A k) (A idx1))
      have hk_dim : V_k.1 = r - n := by
        have hEq := (hV_sp.2).trans hCS_k.symm
        rw [← hV_sp.1, ← colSpace_finrank_eq_rank, hEq, colSpace_finrank_eq_rank]
        exact hD0k.2.2.1
      let B_k_raw : Matrix (Fin n) (Fin (r - n)) K := fun i j =>
        V_k.2 i ⟨j.val, lt_of_lt_of_eq j.isLt hk_dim.symm⟩
      have hBk_spec : B_k_raw.rank = r - n ∧ colSpace B_k_raw = colSpace (topRightBlock hnr (Z k)) := by
        have hC := castCols_rank_and_colSpace V_k.2 hk_dim
        refine ⟨(hC.1).trans (hV_sp.1.trans hk_dim), (hC.2).trans (hV_sp.2.trans hCS_k.symm)⟩
      obtain ⟨Qk, QkInv, hQk1, hQk2, hQk_eq⟩ := exists_gl_gauge_of_colSpace_eq
        hBk_spec.1 hD0k.2.2.1 hBk_spec.2
      have hZ0_eq : Z₃ 0 = Z idx0 := (hAgree3 0).symm
      have hZ1_eq : Z₃ 1 = Z idx1 := (hAgree3 1).symm
      let B₀ := topRightBlock hnr (Z idx0)
      let C₀ := botLeftBlock hnr (Z idx0)
      let D₀ := botRightBlock hnr (Z idx0)
      let B₁ := topRightBlock hnr (Z idx1)
      let C₁ := botLeftBlock hnr (Z idx1)
      let B_k := topRightBlock hnr (Z k)
      let C_k := botLeftBlock hnr (Z k)
      let D_k := botRightBlock hnr (Z k)
      have hDisjk0 : Disjoint (colSpace B_k_raw) (colSpace (-B₀)) := by
        rw [colSpace_neg, hBk_spec.2]; exact hD0k.2.2.2.2.2.2.1.symm
      have hDisjk1 : Disjoint (colSpace B_k_raw) (colSpace (-B₁)) := by
        rw [colSpace_neg, hBk_spec.2]; exact hD1k.2.2.2.2.2.2.1.symm
      have hC0k := lemma3_commutator_eq_blocks hnr hExtZ idx0 k
      have hC1k := lemma3_commutator_eq_blocks hnr hExtZ idx1 k
      have hSk0 : rrefDirectSumSolveUnique B_k_raw (-B₀) (commMat (A idx0) (A k)) =
          some (Qk * C₀, C_k) := by
        rw [rrefDirectSumSolveUnique_iff]
        refine ⟨⟨hBk_spec.1, (rank_neg _).trans hD0k.2.1, hDisjk0⟩, ?_⟩
        rw [Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQk_eq, hC0k]
      have hSk1 : rrefDirectSumSolveUnique B_k_raw (-B₁) (commMat (A idx1) (A k)) =
          some (Qk * C₁, C_k) := by
        rw [rrefDirectSumSolveUnique_iff]
        refine ⟨⟨hBk_spec.1, (rank_neg _).trans hD1k.2.1, hDisjk1⟩, ?_⟩
        rw [Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQk_eq, hC1k]
      have hSQ : rrefSolveRightUnique C₀ (Qk * C₀) = some Qk :=
        (rrefSolveRightUnique_iff C₀ (Qk * C₀) Qk).mpr ⟨hD0k.2.2.2.1, rfl⟩
      have hTR := lemma6_topRight_commutator hnr hExtZ idx0 k
      have hSD : rrefSolveUnique B₀ (B_k * D₀ - (A idx0 * B_k - A k * B₀)) = some D_k := by
        rw [rrefSolveUnique_iff]
        refine ⟨hD0k.2.1, ?_⟩
        rw [← hTR]
        abel
      have hZk_eq : ofBlocks hnr (A k) B_k C_k D_k = Z k := by
        apply ext_blocks hnr
        · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 k).symm
        · rw [topRightBlock_ofBlocks]
        · rw [botLeftBlock_ofBlocks]
        · rw [botRightBlock_ofBlocks]
      dsimp only [algExtendFromPair]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hCheck), dite_eq_left_of_eq_true (eq_true hk_dim)]
      dsimp only [B₀, C₀, D₀, B₁] at hSk0 hSk1 hSQ hSD
      rw [← hZ0_eq] at hSk0 hSQ hSD
      rw [← hZ1_eq] at hSk1
      rw [hSk0, hSk1]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hSQ]
      dsimp only
      rw [show B_k_raw * Qk = B_k from hQk_eq.symm, hSD]
      dsimp only
      rw [hZk_eq]
  refine ⟨Z, ?_⟩
  dsimp only [algGeneral]
  rw [dite_eq_left_of_eq_true (eq_true hp), hAlg3]
  dsimp only
  have hSeq := (seqFinOption_eq_some_iff p _ Z).mpr hPer
  rw [show (seqFinOption p fun k => if hk : k.val < 3 then some (Z₃ ⟨k.val, hk⟩)
    else algExtendFromPair hnr _ A (Z₃ 0) (Z₃ 1) k) = some Z from hSeq]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hExtZ.1)]

end DecidableSolvers

end RepairedAlgorithms

/-! ## Section 4: Arbitrary Field Descent (`Remark 12`), Polynomial Bounds, and Rational Witness -/

section FieldDescentAndWitness

/-- Injectivity of matrix entry mapping preserves matrix multiplication over any ring hom. -/
theorem matrix_map_mul {K L : Type*} [Semiring K] [Semiring L] (f : K →+* L)
    {a b c : Nat} (M : Matrix (Fin a) (Fin b) K) (N : Matrix (Fin b) (Fin c) K) :
    (M * N).map f = M.map f * N.map f := by
  ext i j
  simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

/-- Matrix mapping sends `1` to `1`. -/
theorem matrix_map_one {K L : Type*} [Semiring K] [Semiring L] (f : K →+* L) (d : Nat) :
    (1 : Matrix (Fin d) (Fin d) K).map f = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs with h
  · exact map_one f
  · exact map_zero f

/-- Rank invariance under any field homomorphism `f : K →+* L` (`Remark 12` foundation):
proved purely from the certified RREF factorization `E * M = mat`. -/
theorem rank_map_field {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    (M.map f).rank = M.rank := by
  classical
  let st := rrefResult M
  rcases rrefResult_spec M with ⟨hEM, _, hEinvE, hLen, hRankLe, hPiv, hZero, _⟩
  let B : Matrix (Fin m) (Fin st.rank) K := (rrefBasis M).2
  let Bf : Matrix (Fin m) (Fin st.rank) L := B.map f
  let Ef : Matrix (Fin m) (Fin m) L := st.E.map f
  let Einvf : Matrix (Fin m) (Fin m) L := st.Einv.map f
  let Mf : Matrix (Fin m) (Fin n) L := M.map f
  have hEinvEf : Einvf * Ef = 1 := by
    rw [← matrix_map_mul, hEinvE, matrix_map_one]
  have hEB : ∀ (r : Fin m) (c : Fin st.rank),
      (Ef * Bf) r c = if r.val = c.val then 1 else 0 := by
    intro r c
    have hc : c.val < st.pivots.length := by rw [hLen]; exact c.isLt
    have hEB0 : (st.E * B) r c = if r.val = c.val then 1 else 0 := by
      have hCol : (fun i => B i c) = fun i => M i (st.pivots[c.val]) := by
        funext i
        dsimp only [B, rrefBasis, st]
        rw [dite_eq_left_of_eq_true (eq_true hc)]
      calc
        (st.E * B) r c = ∑ t : Fin m, st.E r t * B t c := Matrix.mul_apply
        _ = ∑ t : Fin m, st.E r t * M t (st.pivots[c.val]) := by
              refine Finset.sum_congr rfl fun t _ => by rw [congrFun hCol t]
        _ = (st.E * M) r (st.pivots[c.val]) := (Matrix.mul_apply).symm
        _ = st.mat r (st.pivots[c.val]) := by rw [hEM]
        _ = if r.val = c.val then 1 else 0 := (hPiv ⟨c.val, hc⟩).2 r
    rw [← matrix_map_mul, Matrix.map_apply, hEB0]
    split_ifs <;> simp [map_one, map_zero]
  have hKerBf : LinearMap.ker Bf.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (Ef * Bf).mulVec x = 0 := by
      rw [← Matrix.mulVec_mulVec, show Bf.mulVec x = 0 from hx, Matrix.mulVec_zero]
    funext c
    have hc_m : c.val < m := lt_of_lt_of_le c.isLt hRankLe
    have hrow := congrFun hx' ⟨c.val, hc_m⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hsum : (∑ t : Fin st.rank, (Ef * Bf) ⟨c.val, hc_m⟩ t * x t) = x c := by
      rw [Finset.sum_eq_single c]
      · rw [hEB]; simp
      · intro t _ ht
        rw [hEB]
        have hne : (⟨c.val, hc_m⟩ : Fin m).val ≠ t.val := fun h => ht (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsum]
    exact hrow
  have hRkBf : Bf.rank = st.rank := by
    have hRK := LinearMap.finrank_range_add_finrank_ker Bf.mulVecLin
    rw [hKerBf, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
    exact hRK
  have hColEq : colSpace Bf = colSpace Mf := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨fun j => ∑ c : Fin st.rank,
          (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0), ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      calc
        ∑ j : Fin n, Mf i j * ∑ c : Fin st.rank,
            (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0)
          = ∑ j : Fin n, ∑ c : Fin st.rank,
              Mf i j * (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ = ∑ c : Fin st.rank, ∑ j : Fin n,
              Mf i j * (if st.pivots[c.val]'(by rw [hLen]; exact c.isLt) = j then x c else 0) :=
                Finset.sum_comm
        _ = ∑ c : Fin st.rank, Bf i c * x c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have hc : c.val < st.pivots.length := by rw [hLen]; exact c.isLt
              have hB_entry : B i c = M i (st.pivots[c.val]) := by
                dsimp only [B, rrefBasis, st]
                rw [dite_eq_left_of_eq_true (eq_true hc)]
              have hBf_entry : Bf i c = Mf i (st.pivots[c.val]) := by
                simp only [Bf, Mf, Matrix.map_apply, hB_entry]
              rw [hBf_entry]
              rw [Finset.sum_eq_single (st.pivots[c.val])]
              · simp [st]
              · intro j _ hj; simp [st, hj.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
    · rintro y ⟨v, rfl⟩
      let w : Fin st.rank → L := fun c =>
        (Ef * Mf).mulVec v ⟨c.val, lt_of_lt_of_le c.isLt hRankLe⟩
      refine ⟨w, ?_⟩
      have hEw : Ef.mulVec (Bf.mulVec w) = Ef.mulVec (Mf.mulVec v) := by
        ext r
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        by_cases hr : r.val < st.rank
        · simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single ⟨r.val, hr⟩]
          · rw [hEB]; simp [w, Matrix.mulVec, dotProduct]
          · intro c _ hc
            rw [hEB]
            have hne : r.val ≠ c.val := fun h => hc (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hr1 : (Ef * Bf).mulVec w r = 0 := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [hEB]
            have hne : r.val ≠ c.val := fun h => hr (h ▸ c.isLt)
            simp [hne]
          have hr2 : (Ef * Mf).mulVec v r = 0 := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hEfMf : (Ef * Mf) r j = f (st.mat r j) := by
              rw [← matrix_map_mul, hEM, Matrix.map_apply]
            rw [hEfMf, hZero j j.isLt r (le_of_not_gt hr), map_zero, zero_mul]
          exact hr1.trans hr2.symm
      have hInv := congrArg Einvf.mulVec hEw
      calc
        Bf.mulVecLin w = (1 : Matrix (Fin m) (Fin m) L).mulVec (Bf.mulVec w) :=
          (Matrix.one_mulVec _).symm
        _ = (Einvf * Ef).mulVec (Bf.mulVec w) := by rw [hEinvEf]
        _ = Einvf.mulVec (Ef.mulVec (Bf.mulVec w)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Einvf.mulVec (Ef.mulVec (Mf.mulVec v)) := hInv
        _ = (Einvf * Ef).mulVec (Mf.mulVec v) := Matrix.mulVec_mulVec _ _ _
        _ = Mf.mulVecLin v := by rw [hEinvEf, Matrix.one_mulVec]; rfl
  calc
    Mf.rank = Module.finrank L (colSpace Mf) := (colSpace_finrank_eq_rank Mf).symm
    _ = Module.finrank L (colSpace Bf) := by rw [hColEq]
    _ = Bf.rank := colSpace_finrank_eq_rank Bf
    _ = st.rank := hRkBf
    _ = M.rank := rrefRank_eq_rank M

/-- Auxiliary linear-system descent: if `M` has full column rank `d` over `K` and `(M.map f) * X_L =
T.map f` has a solution over `L`, then `M * X_K = T` has a unique solution over `K` with `X_K.map f = X_L`. -/
theorem solve_descend_left {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {m d k : Nat} (M : Matrix (Fin m) (Fin d) K) (T : Matrix (Fin m) (Fin k) K)
    (X_L : Matrix (Fin d) (Fin k) L) (hRk : M.rank = d)
    (hSolL : (M.map f) * X_L = T.map f) :
    ∃ X_K : Matrix (Fin d) (Fin k) K, M * X_K = T ∧ X_K.map f = X_L := by
  classical
  have hColL : colSpace (T.map f) ≤ colSpace (M.map f) := by
    rw [← hSolL]
    exact colSpace_mul_le (M.map f) X_L
  have hCatRkL : (horizConcat (M.map f) (T.map f)).rank = d := by
    rw [← colSpace_finrank_eq_rank, colSpace_horizConcat, sup_of_le_left hColL,
      colSpace_finrank_eq_rank, rank_map_field f M, hRk]
  have hCatMap : (horizConcat M T).map f = horizConcat (M.map f) (T.map f) := by
    ext i j
    simp only [horizConcat, Matrix.map_apply]
    split_ifs <;> rfl
  have hCatRkK : (horizConcat M T).rank = d := by
    rw [← rank_map_field f (horizConcat M T), hCatMap, hCatRkL]
  have hColSub : colSpace T ≤ colSpace M := by
    have hEq := Submodule.eq_of_le_of_finrank_eq (le_sup_left : colSpace M ≤ colSpace M ⊔ colSpace T)
      (by rw [← colSpace_horizConcat, colSpace_finrank_eq_rank, colSpace_finrank_eq_rank, hCatRkK, hRk])
    rw [hEq]
    exact le_sup_right
  have hMatSol : ∀ c : Fin k, ∃ x : Fin d → K, M.mulVec x = fun i => T i c := by
    intro c
    have hv : (fun i => T i c) ∈ colSpace T := by
      refine ⟨Pi.single c (1 : K), ?_⟩
      ext i
      simp [Matrix.mulVec_single]
    obtain ⟨x, hx⟩ := hColSub hv
    exact ⟨x, hx⟩
  choose X_cols hX_cols using hMatSol
  let X_K : Matrix (Fin d) (Fin k) K := fun r c => X_cols c r
  have hMK : M * X_K = T := by
    ext i c
    have hc := congrFun (hX_cols c) i
    rw [Matrix.mul_apply]
    exact hc
  have hMapEq : X_K.map f = X_L := by
    have hML : (M.map f) * (X_K.map f) = (M.map f) * X_L := by
      rw [← matrix_map_mul, hMK, hSolL]
    have hRkMf : (M.map f).rank = d := (rank_map_field f M).trans hRk
    exact mul_cancel_left_of_rank_eq_width hRkMf hML
  exact ⟨X_K, hMK, hMapEq⟩

/-- Auxiliary right-linear-system descent via transpose. -/
theorem solve_descend_right {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {d n k : Nat} (C : Matrix (Fin d) (Fin n) K) (W : Matrix (Fin k) (Fin n) K)
    (Q_L : Matrix (Fin k) (Fin d) L) (hRk : C.rank = d)
    (hSolL : Q_L * (C.map f) = W.map f) :
    ∃ Q_K : Matrix (Fin k) (Fin d) K, Q_K * C = W ∧ Q_K.map f = Q_L := by
  have hRkT : Cᵀ.rank = d := by rw [Matrix.rank_transpose]; exact hRk
  have hMapT : ∀ {a b : Nat} (Z : Matrix (Fin a) (Fin b) K), (Zᵀ).map f = (Z.map f)ᵀ := by
    intro a b Z; ext i j; rfl
  have hSolT : (Cᵀ.map f) * Q_Lᵀ = (Wᵀ).map f := by
    rw [hMapT, hMapT, ← Matrix.transpose_mul, hSolL]
  obtain ⟨QK_T, h1, h2⟩ := solve_descend_left f Cᵀ Wᵀ Q_Lᵀ hRkT hSolT
  refine ⟨QK_Tᵀ, ?_, ?_⟩
  · have htr := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using htr
  · have htr := congrArg Matrix.transpose h2
    simpa [← hMapT, Matrix.transpose_transpose] using htr

/-- Auxiliary direct-sum system descent. -/
theorem solve_descend_directSum {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n a b k : Nat} (P : Matrix (Fin n) (Fin a) K) (Q : Matrix (Fin n) (Fin b) K)
    (T : Matrix (Fin n) (Fin k) K) (X_L : Matrix (Fin a) (Fin k) L) (Y_L : Matrix (Fin b) (Fin k) L)
    (hRkP : P.rank = a) (hRkQ : Q.rank = b) (hDisj : Disjoint (colSpace P) (colSpace Q))
    (hSolL : (P.map f) * X_L + (Q.map f) * Y_L = T.map f) :
    ∃ X_K : Matrix (Fin a) (Fin k) K, ∃ Y_K : Matrix (Fin b) (Fin k) K,
      P * X_K + Q * Y_K = T ∧ X_K.map f = X_L ∧ Y_K.map f = Y_L := by
  have hRkCat : (horizConcat P Q).rank = a + b :=
    (horizConcat_full_rank_iff P Q).mpr ⟨hRkP, hRkQ, hDisj⟩
  have hCatMap : (horizConcat P Q).map f = horizConcat (P.map f) (Q.map f) := by
    ext i j; simp only [horizConcat, Matrix.map_apply]; split_ifs <;> rfl
  have hSolCat : (horizConcat P Q).map f * vertConcat X_L Y_L = T.map f := by
    rw [hCatMap, horizConcat_mul_vertConcat, hSolL]
  obtain ⟨ZK, hZK1, hZK2⟩ := solve_descend_left f (horizConcat P Q) T (vertConcat X_L Y_L)
    hRkCat hSolCat
  refine ⟨(splitVert ZK).1, (splitVert ZK).2, ?_, ?_, ?_⟩
  · rw [← horizConcat_mul_vertConcat, vertConcat_splitVert, hZK1]
  · ext i j
    change f (ZK ⟨i.val, by omega⟩ j) = X_L i j
    have h := congrFun (congrFun hZK2 ⟨i.val, by omega⟩) j
    change f (ZK ⟨i.val, by omega⟩ j) = vertConcat X_L Y_L ⟨i.val, by omega⟩ j at h
    rw [h]
    simp [vertConcat, i.isLt]
  · ext i j
    change f (ZK ⟨a + i.val, _⟩ j) = Y_L i j
    have h := congrFun (congrFun hZK2 ⟨a + i.val, by omega⟩) j
    change f (ZK ⟨a + i.val, by omega⟩ j) = vertConcat X_L Y_L ⟨a + i.val, by omega⟩ j at h
    rw [h]
    simp [vertConcat]

/-- Helper: entrywise field map commutes with `ofBlocks`. -/
theorem ofBlocks_map {K L : Type*} [Ring K] [Ring L] (f : K →+* L)
    {n r : Nat} (hnr : n ≤ r)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (r - n)) K)
    (C : Matrix (Fin (r - n)) (Fin n) K) (D : Matrix (Fin (r - n)) (Fin (r - n)) K) :
    (ofBlocks hnr A B C D).map f =
      ofBlocks hnr (A.map f) (B.map f) (C.map f) (D.map f) := by
  unfold ofBlocks
  ext r0 c0
  simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (blockEquiv hnr).symm r0 with a | b <;>
    rcases (blockEquiv hnr).symm c0 with c | d <;> rfl

/-- Helper: descending a `colSpace` intersection basis over an extension `f : K →+* L`. -/
theorem colSpace_inter_descend {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n d : Nat} (X Y : Matrix (Fin n) (Fin n) K) (B_L : Matrix (Fin n) (Fin d) L)
    (hB : B_L.rank = d)
    (hEq : colSpace B_L = colSpace (X.map f) ⊓ colSpace (Y.map f)) :
    ∃ B : Matrix (Fin n) (Fin d) K,
      B.rank = d ∧ colSpace (B.map f) = colSpace B_L := by
  classical
  have hMapCat : (horizConcat X Y).map f = horizConcat (X.map f) (Y.map f) := by
    ext i j; simp only [horizConcat, Matrix.map_apply]; split_ifs <;> rfl
  have hFinK : Module.finrank K ↥(colSpace X ⊓ colSpace Y) = d := by
    have hGK := Submodule.finrank_sup_add_finrank_inf_eq (colSpace X) (colSpace Y)
    have hGL := Submodule.finrank_sup_add_finrank_inf_eq
      (colSpace (X.map f)) (colSpace (Y.map f))
    have hSup : Module.finrank K ↥(colSpace X ⊔ colSpace Y) =
        Module.finrank L ↥(colSpace (X.map f) ⊔ colSpace (Y.map f)) := by
      rw [← colSpace_horizConcat, colSpace_finrank_eq_rank,
        ← colSpace_horizConcat, colSpace_finrank_eq_rank,
        ← hMapCat, rank_map_field]
    have hFX : Module.finrank K (colSpace X) = Module.finrank L (colSpace (X.map f)) := by
      rw [colSpace_finrank_eq_rank, colSpace_finrank_eq_rank, rank_map_field]
    have hFY : Module.finrank K (colSpace Y) = Module.finrank L (colSpace (Y.map f)) := by
      rw [colSpace_finrank_eq_rank, colSpace_finrank_eq_rank, rank_map_field]
    have hInfL : Module.finrank L ↥(colSpace (X.map f) ⊓ colSpace (Y.map f)) = d := by
      rw [← hEq, colSpace_finrank_eq_rank, hB]
    omega
  let V := rrefInter X Y
  have hV := rrefInter_spec X Y
  have hVdim : V.1 = d := by
    rw [← hV.1, ← colSpace_finrank_eq_rank, hV.2, hFinK]
  let B : Matrix (Fin n) (Fin d) K := fun i j =>
    V.2 i ⟨j.val, lt_of_lt_of_eq j.isLt hVdim.symm⟩
  have hC := castCols_rank_and_colSpace V.2 hVdim
  have hBrk : B.rank = d := hC.1.trans (hV.1.trans hVdim)
  have hBcol : colSpace B = colSpace X ⊓ colSpace Y := hC.2.trans hV.2
  have hSubL : colSpace (B.map f) ≤ colSpace B_L := by
    rw [hEq]
    have hColMem : ∀ j : Fin d,
        (fun i => (B.map f) i j) ∈ colSpace (X.map f) ⊓ colSpace (Y.map f) := by
      intro j
      have hcol : (fun i => B i j) ∈ colSpace X ⊓ colSpace Y := by
        rw [← hBcol]
        refine ⟨Pi.single j 1, ?_⟩
        ext i; simp [Matrix.mulVec_single]
      obtain ⟨u, hu⟩ := hcol.1
      obtain ⟨v, hv⟩ := hcol.2
      refine ⟨⟨fun t => f (u t), ?_⟩, ⟨fun t => f (v t), ?_⟩⟩
      · ext i
        have hi := congrFun hu i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hi ⊢
        simp [Matrix.map_apply, ← map_mul, ← map_sum, hi]
      · ext i
        have hi := congrFun hv i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hi ⊢
        simp [Matrix.map_apply, ← map_mul, ← map_sum, hi]
    rintro y ⟨x, rfl⟩
    have hSum : (B.map f).mulVecLin x =
        ∑ j : Fin d, x j • fun i => (B.map f) i j := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hSum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hColMem j)
  have hEqL : colSpace (B.map f) = colSpace B_L := by
    apply Submodule.eq_of_le_of_finrank_eq hSubL
    rw [colSpace_finrank_eq_rank, colSpace_finrank_eq_rank, rank_map_field, hBrk, hB]
  exact ⟨B, hBrk, hEqL⟩

/-- Helper: disjointness of column spaces descends along any field homomorphism `f : K →+* L`. -/
theorem disjoint_colSpace_descend {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n a b : Nat} (P : Matrix (Fin n) (Fin a) K) (Q : Matrix (Fin n) (Fin b) K)
    (hDisjL : Disjoint (colSpace (P.map f)) (colSpace (Q.map f))) :
    Disjoint (colSpace P) (colSpace Q) := by
  have hMapCat : (horizConcat P Q).map f = horizConcat (P.map f) (Q.map f) := by
    ext i j; simp only [horizConcat, Matrix.map_apply]; split_ifs <;> rfl
  have hGK := Submodule.finrank_sup_add_finrank_inf_eq (colSpace P) (colSpace Q)
  have hGL := Submodule.finrank_sup_add_finrank_inf_eq
    (colSpace (P.map f)) (colSpace (Q.map f))
  have hInfL : Module.finrank L ↥(colSpace (P.map f) ⊓ colSpace (Q.map f)) = 0 := by
    rw [hDisjL.eq_bot, finrank_bot]
  have hSup : Module.finrank K ↥(colSpace P ⊔ colSpace Q) =
      Module.finrank L ↥(colSpace (P.map f) ⊔ colSpace (Q.map f)) := by
    rw [← colSpace_horizConcat, colSpace_finrank_eq_rank,
      ← colSpace_horizConcat, colSpace_finrank_eq_rank,
      ← hMapCat, rank_map_field]
  have hFP : Module.finrank K (colSpace P) = Module.finrank L (colSpace (P.map f)) := by
    rw [colSpace_finrank_eq_rank, colSpace_finrank_eq_rank, rank_map_field]
  have hFQ : Module.finrank K (colSpace Q) = Module.finrank L (colSpace (Q.map f)) := by
    rw [colSpace_finrank_eq_rank, colSpace_finrank_eq_rank, rank_map_field]
  have hInfK : Module.finrank K ↥(colSpace P ⊓ colSpace Q) = 0 := by omega
  rw [disjoint_iff]
  exact Submodule.finrank_eq_zero.mp hInfK

/-- Helper: descending `TripleHypothesis` forward along `f : K →+* L`. -/
theorem tripleHypothesis_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {p n r : Nat} (hnr : n ≤ r) (A : Fin p → Matrix (Fin n) (Fin n) K)
    {k l m : Fin p} (hT : TripleHypothesis hnr A k l m) :
    TripleHypothesis hnr (fun i => (A i).map f) k l m := by
  let AL := fun i => (A i).map f
  have hMapCat : ∀ {a b : Nat} (U : Matrix (Fin n) (Fin a) K) (U' : Matrix (Fin n) (Fin b) K),
      (horizConcat U U').map f = horizConcat (U.map f) (U'.map f) := by
    intro a b U U'; ext i j; simp only [horizConcat, Matrix.map_apply]; split_ifs <;> rfl
  have hMapComm : ∀ i j : Fin p, commMat (AL i) (AL j) = (commMat (A i) (A j)).map f := by
    intro i j; ext r0 c0; simp [AL, commMat, Matrix.mul_apply, map_sub, map_sum, map_mul]
  rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMapComm, rank_map_field]; exact h1
  · rw [hMapComm, rank_map_field]; exact h2
  · rw [hMapComm, rank_map_field]; exact h3
  · rw [← colSpace_horizConcat, colSpace_finrank_eq_rank, hMapComm, hMapComm, ← hMapCat,
      rank_map_field, ← colSpace_finrank_eq_rank, colSpace_horizConcat]; exact h4
  · rw [← colSpace_horizConcat, colSpace_finrank_eq_rank, hMapComm, hMapComm, ← hMapCat,
      rank_map_field, ← colSpace_finrank_eq_rank, colSpace_horizConcat]; exact h5
  · rw [← colSpace_horizConcat, colSpace_finrank_eq_rank, hMapComm, hMapComm, ← hMapCat,
      rank_map_field, ← colSpace_finrank_eq_rank, colSpace_horizConcat]; exact h6

/-- `Remark 12` for `p = 3` (`[Algebra K L]` arbitrary field descent): if `A` over `K` satisfies
`TripleHypothesis` and `A.map (algebraMap K L)` admits a commuting extension over `L`, then `A`
already admits a commuting extension over `K`. -/
theorem remark12_descend_size3 {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n r : Nat} (hnr : n ≤ r) (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (hT : TripleHypothesis hnr A 0 1 2)
    (hExtL : HasCommutingExt hnr (fun i => (A i).map (algebraMap K L))) :
    HasCommutingExt hnr A := by
  classical
  let f : K →+* L := algebraMap K L
  let AL : Fin 3 → Matrix (Fin n) (Fin n) L := fun i => (A i).map f
  have hTL : TripleHypothesis hnr AL 0 1 2 := tripleHypothesis_map f hnr A hT
  have hMapComm : ∀ i j : Fin 3, commMat (AL i) (AL j) = (commMat (A i) (A j)).map f := by
    intro i j; ext r0 c0; simp [AL, commMat, Matrix.mul_apply, map_sub, map_sum, map_mul]
  have hMapNeg : ∀ {a b : Nat} (M : Matrix (Fin a) (Fin b) K),
      (-M).map f = -(M.map f) := by
    intro a b M; ext i j; exact map_neg f (M i j)
  obtain ⟨Z_orig, hExt_orig⟩ := hExtL
  have hL01 := lemma3_full_rank_decomp hnr hExt_orig hTL.1
  have hL02 := lemma3_full_rank_decomp hnr hExt_orig hTL.2.1
  have hL12 := lemma3_full_rank_decomp hnr hExt_orig hTL.2.2.1
  have h10L : (commMat (AL 1) (AL 0)).rank = 2 * (r - n) := by
    rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]; exact hTL.1
  have h20L : (commMat (AL 2) (AL 0)).rank = 2 * (r - n) := by
    rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]; exact hTL.2.1
  have h21L : (commMat (AL 2) (AL 1)).rank = 2 * (r - n) := by
    rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]; exact hTL.2.2.1
  have hCS0 := cor5_colSpace_block_eq_inter hnr hExt_orig hTL.1 hTL.2.1 hTL.2.2.2.1
  have hCS1 := cor5_colSpace_block_eq_inter hnr hExt_orig h10L hTL.2.2.1 hTL.2.2.2.2.1
  have hCS2 := cor5_colSpace_block_eq_inter hnr hExt_orig h20L h21L hTL.2.2.2.2.2
  rw [hMapComm 0 1, hMapComm 0 2] at hCS0
  rw [hMapComm 1 0, hMapComm 1 2] at hCS1
  rw [hMapComm 2 0, hMapComm 2 1] at hCS2
  obtain ⟨B₀, hB₀rk, hB₀col⟩ := colSpace_inter_descend f
    (commMat (A 0) (A 1)) (commMat (A 0) (A 2)) (topRightBlock hnr (Z_orig 0)) hL01.2.1 hCS0
  obtain ⟨B₁, hB₁rk, hB₁col⟩ := colSpace_inter_descend f
    (commMat (A 1) (A 0)) (commMat (A 1) (A 2)) (topRightBlock hnr (Z_orig 1)) hL01.2.2.1 hCS1
  obtain ⟨B₂, hB₂rk, hB₂col⟩ := colSpace_inter_descend f
    (commMat (A 2) (A 0)) (commMat (A 2) (A 1)) (topRightBlock hnr (Z_orig 2)) hL02.2.2.1 hCS2
  obtain ⟨Q₀, Q₀Inv, hQ₀1, hQ₀2, hQ₀_eq⟩ := exists_gl_gauge_of_colSpace_eq
    hL01.2.1 ((rank_map_field f B₀).trans hB₀rk) hB₀col.symm
  let Z : Fin 3 → Matrix (Fin r) (Fin r) L := fun k => rhoAction hnr Q₀ Q₀Inv (Z_orig k)
  have hExtZ : IsCommutingExt hnr AL Z :=
    rhoAction_isCommutingExt hnr hExt_orig hQ₀1
  have hZ0_top : topRightBlock hnr (Z 0) = B₀.map f := by
    dsimp only [Z]
    rw [rhoAction_blocks, topRightBlock_ofBlocks, ← hQ₀_eq]
  have hZ1_col : colSpace (B₁.map f) = colSpace (topRightBlock hnr (Z 1)) := by
    dsimp only [Z]
    rw [hB₁col, rhoAction_blocks, topRightBlock_ofBlocks]
    exact (colSpace_mul_gl _ Q₀ Q₀Inv hQ₀1 hQ₀2).symm
  have hZ2_col : colSpace (B₂.map f) = colSpace (topRightBlock hnr (Z 2)) := by
    dsimp only [Z]
    rw [hB₂col, rhoAction_blocks, topRightBlock_ofBlocks]
    exact (colSpace_mul_gl _ Q₀ Q₀Inv hQ₀1 hQ₀2).symm
  have hDZ01 := lemma3_full_rank_decomp hnr hExtZ hTL.1
  have hDZ02 := lemma3_full_rank_decomp hnr hExtZ hTL.2.1
  have hDZ12 := lemma3_full_rank_decomp hnr hExtZ hTL.2.2.1
  have hB₁L_rk : (B₁.map f).rank = r - n := (rank_map_field f B₁).trans hB₁rk
  have hB₂L_rk : (B₂.map f).rank = r - n := (rank_map_field f B₂).trans hB₂rk
  obtain ⟨Q₁_L, Q₁Inv_L, hQ₁1, hQ₁2, hQ₁_eq⟩ := exists_gl_gauge_of_colSpace_eq
    hB₁L_rk hDZ01.2.2.1 hZ1_col
  obtain ⟨Q₂_L, _Q₂Inv_L, _hQ₂1, _hQ₂2, hQ₂_eq⟩ := exists_gl_gauge_of_colSpace_eq
    hB₂L_rk hDZ02.2.2.1 hZ2_col
  let C₀_L := botLeftBlock hnr (Z 0)
  let C₁_L := botLeftBlock hnr (Z 1)
  let C₂_L := botLeftBlock hnr (Z 2)
  let D₀_L := botRightBlock hnr (Z 0)
  let D₁_L := botRightBlock hnr (Z 1)
  let D₂_L := botRightBlock hnr (Z 2)
  have hDs10L : Disjoint (colSpace (B₁.map f)) (colSpace ((-B₀).map f)) := by
    rw [hMapNeg, colSpace_neg, hZ1_col, ← hZ0_top]; exact hDZ01.2.2.2.2.2.2.1.symm
  have hDs20L : Disjoint (colSpace (B₂.map f)) (colSpace ((-B₀).map f)) := by
    rw [hMapNeg, colSpace_neg, hZ2_col, ← hZ0_top]; exact hDZ02.2.2.2.2.2.2.1.symm
  have hDs21L : Disjoint (colSpace (B₂.map f)) (colSpace ((-B₁).map f)) := by
    rw [hMapNeg, colSpace_neg, hZ1_col, hZ2_col]; exact hDZ12.2.2.2.2.2.2.1.symm
  have hNegB₀ : (-B₀).rank = r - n := (rank_neg B₀).trans hB₀rk
  have hNegB₁ : (-B₁).rank = r - n := (rank_neg B₁).trans hB₁rk
  have hS01 : (B₁.map f) * (Q₁_L * C₀_L) + ((-B₀).map f) * C₁_L =
      (commMat (A 0) (A 1)).map f := by
    rw [hMapNeg, Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQ₁_eq, ← hZ0_top,
      ← hMapComm 0 1]
    exact (lemma3_commutator_eq_blocks hnr hExtZ 0 1).symm
  have hS02 : (B₂.map f) * (Q₂_L * C₀_L) + ((-B₀).map f) * C₂_L =
      (commMat (A 0) (A 2)).map f := by
    rw [hMapNeg, Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQ₂_eq, ← hZ0_top,
      ← hMapComm 0 2]
    exact (lemma3_commutator_eq_blocks hnr hExtZ 0 2).symm
  have hS12 : (B₂.map f) * (Q₂_L * C₁_L) + ((-B₁).map f) * (Q₁_L * C₂_L) =
      (commMat (A 1) (A 2)).map f := by
    rw [hMapNeg, Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← hQ₂_eq,
      ← Matrix.mul_assoc, ← hQ₁_eq, ← hMapComm 1 2]
    exact (lemma3_commutator_eq_blocks hnr hExtZ 1 2).symm
  obtain ⟨U₁₀_K, C₁_K, _hK01, hU₁₀_m, hC₁_m⟩ := solve_descend_directSum f B₁ (-B₀)
    (commMat (A 0) (A 1)) (Q₁_L * C₀_L) C₁_L hB₁rk hNegB₀
    (disjoint_colSpace_descend f B₁ (-B₀) hDs10L) hS01
  obtain ⟨_U₂₀_K, C₂_K, _hK02, _hU₂₀_m, hC₂_m⟩ := solve_descend_directSum f B₂ (-B₀)
    (commMat (A 0) (A 2)) (Q₂_L * C₀_L) C₂_L hB₂rk hNegB₀
    (disjoint_colSpace_descend f B₂ (-B₀) hDs20L) hS02
  obtain ⟨W₂₁_K, W₁₂_K, _hK12, hW₂₁_m, hW₁₂_m⟩ := solve_descend_directSum f B₂ (-B₁)
    (commMat (A 1) (A 2)) (Q₂_L * C₁_L) (Q₁_L * C₂_L) hB₂rk hNegB₁
    (disjoint_colSpace_descend f B₂ (-B₁) hDs21L) hS12
  have hC₁_rk : C₁_K.rank = r - n := by
    rw [← rank_map_field f C₁_K, hC₁_m]; exact hDZ01.2.2.2.2.1
  have hC₂_rk : C₂_K.rank = r - n := by
    rw [← rank_map_field f C₂_K, hC₂_m]; exact hDZ02.2.2.2.2.1
  obtain ⟨Q₂_K, _hQ₂K, hQ₂_m⟩ := solve_descend_right f C₁_K W₂₁_K Q₂_L hC₁_rk
    (by rw [hC₁_m, hW₂₁_m])
  obtain ⟨Q₁_K, _hQ₁K, hQ₁_m⟩ := solve_descend_right f C₂_K W₁₂_K Q₁_L hC₂_rk
    (by rw [hC₂_m, hW₁₂_m])
  have hQ₁_rk : Q₁_K.rank = r - n := by
    rw [← rank_map_field f Q₁_K, hQ₁_m]
    exact rank_eq_of_mul_inv Q₁_L Q₁Inv_L hQ₁2
  obtain ⟨Q₁Inv_K, _hQ₁InvK, hQ₁Inv_m⟩ := solve_descend_left f Q₁_K
    (1 : Matrix (Fin (r - n)) (Fin (r - n)) K) Q₁Inv_L hQ₁_rk
    (by rw [hQ₁_m, matrix_map_one, hQ₁1])
  let C₀_K := Q₁Inv_K * U₁₀_K
  let B₁'_K := B₁ * Q₁_K
  let B₂'_K := B₂ * Q₂_K
  have hC₀_m : C₀_K.map f = C₀_L := by
    rw [matrix_map_mul, hQ₁Inv_m, hU₁₀_m, ← Matrix.mul_assoc, hQ₁2, Matrix.one_mul]
  have hB₁'_m : B₁'_K.map f = topRightBlock hnr (Z 1) := by
    rw [matrix_map_mul, hQ₁_m, ← hQ₁_eq]
  have hB₂'_m : B₂'_K.map f = topRightBlock hnr (Z 2) := by
    rw [matrix_map_mul, hQ₂_m, ← hQ₂_eq]
  have hB₁'_rk : B₁'_K.rank = r - n := by
    rw [← rank_map_field f B₁'_K, hB₁'_m]; exact hDZ12.2.1
  have hB₂'_rk : B₂'_K.rank = r - n := by
    rw [← rank_map_field f B₂'_K, hB₂'_m]; exact hDZ12.2.2.1
  have hNegB₁' : (-B₁'_K).rank = r - n := (rank_neg B₁'_K).trans hB₁'_rk
  have hDs21'L : Disjoint (colSpace (B₂'_K.map f)) (colSpace ((-B₁'_K).map f)) := by
    rw [hMapNeg, colSpace_neg, hB₂'_m, hB₁'_m]; exact hDZ12.2.2.2.2.2.2.1.symm
  have hDs10'L : Disjoint (colSpace (B₁'_K.map f)) (colSpace ((-B₀).map f)) := by
    rw [hMapNeg, colSpace_neg, hB₁'_m, ← hZ0_top]; exact hDZ01.2.2.2.2.2.2.1.symm
  have hMapSubMat : ∀ {a b : Nat} (X Y : Matrix (Fin a) (Fin b) K),
      (X - Y).map f = X.map f - Y.map f := by
    intro a b X Y; ext p q; exact map_sub f (X p q) (Y p q)
  have hSD12_eq : (B₂'_K.map f) * D₁_L + ((-B₁'_K).map f) * D₂_L =
      (A 1 * B₂'_K - A 2 * B₁'_K).map f := by
    have hMapSub : (A 1 * B₂'_K - A 2 * B₁'_K).map f =
        AL 1 * topRightBlock hnr (Z 2) - AL 2 * topRightBlock hnr (Z 1) := by
      rw [hMapSubMat, matrix_map_mul f (A 1) B₂'_K, matrix_map_mul f (A 2) B₁'_K,
        hB₂'_m, hB₁'_m]
    rw [hMapSub, hMapNeg, hB₂'_m, hB₁'_m, Matrix.neg_mul, ← sub_eq_add_neg]
    exact lemma6_topRight_commutator hnr hExtZ 1 2
  have hSD01_eq : (B₁'_K.map f) * D₀_L + ((-B₀).map f) * D₁_L =
      (A 0 * B₁'_K - A 1 * B₀).map f := by
    have hMapSub : (A 0 * B₁'_K - A 1 * B₀).map f =
        AL 0 * topRightBlock hnr (Z 1) - AL 1 * topRightBlock hnr (Z 0) := by
      rw [hMapSubMat, matrix_map_mul f (A 0) B₁'_K, matrix_map_mul f (A 1) B₀,
        hB₁'_m, ← hZ0_top]
    rw [hMapSub, hMapNeg, hB₁'_m, ← hZ0_top, Matrix.neg_mul, ← sub_eq_add_neg]
    exact lemma6_topRight_commutator hnr hExtZ 0 1
  obtain ⟨D₁_K, D₂_K, _hKD12, hD₁_m, hD₂_m⟩ := solve_descend_directSum f B₂'_K (-B₁'_K)
    (A 1 * B₂'_K - A 2 * B₁'_K) D₁_L D₂_L hB₂'_rk hNegB₁'
    (disjoint_colSpace_descend f B₂'_K (-B₁'_K) hDs21'L) hSD12_eq
  obtain ⟨D₀_K, _D₁'_K, _hKD01, hD₀_m, _hD₁'_m⟩ := solve_descend_directSum f B₁'_K (-B₀)
    (A 0 * B₁'_K - A 1 * B₀) D₀_L D₁_L hB₁'_rk hNegB₀
    (disjoint_colSpace_descend f B₁'_K (-B₀) hDs10'L) hSD01_eq
  let Z_K : Fin 3 → Matrix (Fin r) (Fin r) K := fun i => match i with
    | ⟨0, _⟩ => ofBlocks hnr (A 0) B₀ C₀_K D₀_K
    | ⟨1, _⟩ => ofBlocks hnr (A 1) B₁'_K C₁_K D₁_K
    | ⟨2, _⟩ => ofBlocks hnr (A 2) B₂'_K C₂_K D₂_K
  have hZ_map : ∀ k : Fin 3, (Z_K k).map f = Z k := by
    intro k
    fin_cases k
    · change (ofBlocks hnr (A 0) B₀ C₀_K D₀_K).map f = Z 0
      rw [ofBlocks_map, ← hZ0_top, hC₀_m, hD₀_m]
      apply ext_blocks hnr
      · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 0).symm
      · rw [topRightBlock_ofBlocks]
      · rw [botLeftBlock_ofBlocks]
      · rw [botRightBlock_ofBlocks]
    · change (ofBlocks hnr (A 1) B₁'_K C₁_K D₁_K).map f = Z 1
      rw [ofBlocks_map, hB₁'_m, hC₁_m, hD₁_m]
      apply ext_blocks hnr
      · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 1).symm
      · rw [topRightBlock_ofBlocks]
      · rw [botLeftBlock_ofBlocks]
      · rw [botRightBlock_ofBlocks]
    · change (ofBlocks hnr (A 2) B₂'_K C₂_K D₂_K).map f = Z 2
      rw [ofBlocks_map, hB₂'_m, hC₂_m, hD₂_m]
      apply ext_blocks hnr
      · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 2).symm
      · rw [topRightBlock_ofBlocks]
      · rw [botLeftBlock_ofBlocks]
      · rw [botRightBlock_ofBlocks]
  refine ⟨Z_K, ?_, ?_⟩
  · intro i j
    ext r0 c0
    apply f.injective
    change ((Z_K i * Z_K j).map f) r0 c0 = ((Z_K j * Z_K i).map f) r0 c0
    rw [matrix_map_mul, matrix_map_mul, hZ_map i, hZ_map j, hExtZ.1 i j]
  · intro k
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact topLeftBlock_ofBlocks hnr _ _ _ _
    | 1, _ => exact topLeftBlock_ofBlocks hnr _ _ _ _
    | 2, _ => exact topLeftBlock_ofBlocks hnr _ _ _ _

/-- `Remark 12` for arbitrary `p ≥ 3` (`[Algebra K L]` field descent): if `A` over `K` satisfies
`TripleHypothesis hnr A 0 1 k` for all `k ≥ 2` and `A.map (algebraMap K L)` admits a commuting
extension over `L`, then `A` already admits a commuting extension over `K`. -/
theorem remark12_descend_general {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p n r : Nat} (hp : 3 ≤ p) (hnr : n ≤ r) (A : Fin p → Matrix (Fin n) (Fin n) K)
    (hTriples : ∀ k : Fin p, 2 ≤ k.val → TripleHypothesis hnr A ⟨0, by omega⟩ ⟨1, by omega⟩ k)
    (hExtL : HasCommutingExt hnr (fun i => (A i).map (algebraMap K L))) :
    HasCommutingExt hnr A := by
  classical
  let f : K →+* L := algebraMap K L
  let AL : Fin p → Matrix (Fin n) (Fin n) L := fun i => (A i).map f
  let A₃ : Fin 3 → Matrix (Fin n) (Fin n) K := fun i => A ⟨i.val, lt_of_lt_of_le i.isLt hp⟩
  let AL₃ : Fin 3 → Matrix (Fin n) (Fin n) L := fun i => AL ⟨i.val, lt_of_lt_of_le i.isLt hp⟩
  have hT012 : TripleHypothesis hnr A₃ 0 1 2 :=
    hTriples ⟨2, by omega⟩ (le_refl 2)
  have hTL012 : TripleHypothesis hnr AL₃ 0 1 2 := tripleHypothesis_map f hnr A₃ hT012
  obtain ⟨Z_orig, hExt_orig⟩ := hExtL
  let Z_orig₃ : Fin 3 → Matrix (Fin r) (Fin r) L :=
    fun i => Z_orig ⟨i.val, lt_of_lt_of_le i.isLt hp⟩
  have hExt_orig₃ : IsCommutingExt hnr AL₃ Z_orig₃ :=
    ⟨fun i j => hExt_orig.1 ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ ⟨j.val, lt_of_lt_of_le j.isLt hp⟩,
      fun i => hExt_orig.2 ⟨i.val, lt_of_lt_of_le i.isLt hp⟩⟩
  obtain ⟨Z₃, hExt₃⟩ := remark12_descend_size3 hnr A₃ hT012 ⟨Z_orig₃, hExt_orig₃⟩
  let Z₃_L : Fin 3 → Matrix (Fin r) (Fin r) L := fun i => (Z₃ i).map f
  have hExt₃_L : IsCommutingExt hnr AL₃ Z₃_L := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [← matrix_map_mul, ← matrix_map_mul, hExt₃.1 i j]
    · ext a b
      change f (topLeftBlock hnr (Z₃ i) a b) = AL₃ i a b
      rw [hExt₃.2 i]
      rfl
  have hAllT : ∀ l : Fin 3, l ≠ 0 → ∃ m : Fin 3, m ≠ 0 ∧ m ≠ l ∧
      TripleHypothesis hnr AL₃ 0 l m := by
    intro l hl
    fin_cases l
    · exact absurd rfl hl
    · exact ⟨2, by decide, by decide, hTL012⟩
    · refine ⟨1, by decide, by decide, ?_⟩
      rcases hTL012 with ⟨h01, h02, h12, s0, s1, s2⟩
      refine ⟨h02, h01, ?_, ?_, ?_, ?_⟩
      · rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact h12
      · rw [sup_comm]; simpa using s0
      · simpa using s2
      · simpa using s1
  obtain ⟨M, MInv, hM1, hM2, hRho⟩ :=
    (theorem10_uniqueness hnr (by omega : 3 ≤ 3) (A := AL₃) hAllT).2
      Z_orig₃ Z₃_L hExt_orig₃ hExt₃_L
  let Z : Fin p → Matrix (Fin r) (Fin r) L := fun k => rhoAction hnr M MInv (Z_orig k)
  have hExtZ : IsCommutingExt hnr AL Z := rhoAction_isCommutingExt hnr hExt_orig hM1
  have hAgree3 : ∀ i : Fin 3, Z ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ = (Z₃ i).map f :=
    fun i => (hRho i).symm
  have hMapComm : ∀ i j : Fin p, commMat (AL i) (AL j) = (commMat (A i) (A j)).map f := by
    intro i j; ext r0 c0; simp [AL, commMat, Matrix.mul_apply, map_sub, map_sum, map_mul]
  have hMapNeg : ∀ {a b : Nat} (N : Matrix (Fin a) (Fin b) K),
      (-N).map f = -(N.map f) := by
    intro a b N; ext i j; exact map_neg f (N i j)
  let idx0 : Fin p := ⟨0, by omega⟩
  let idx1 : Fin p := ⟨1, by omega⟩
  let B₀ := topRightBlock hnr (Z₃ 0)
  let C₀ := botLeftBlock hnr (Z₃ 0)
  let D₀ := botRightBlock hnr (Z₃ 0)
  have hZ0_top : B₀.map f = topRightBlock hnr (Z idx0) := by
    have h := congrArg (topRightBlock hnr) (hAgree3 0)
    ext i j; exact (congrFun (congrFun h i) j).symm
  have hZ0_bl : C₀.map f = botLeftBlock hnr (Z idx0) := by
    have h := congrArg (botLeftBlock hnr) (hAgree3 0)
    ext i j; exact (congrFun (congrFun h i) j).symm
  have hZ0_br : D₀.map f = botRightBlock hnr (Z idx0) := by
    have h := congrArg (botRightBlock hnr) (hAgree3 0)
    ext i j; exact (congrFun (congrFun h i) j).symm
  have hPer : ∀ k : Fin p,
      ∃ Zk : Matrix (Fin r) (Fin r) K, Zk.map f = Z k ∧ topLeftBlock hnr Zk = A k := by
    intro k
    by_cases hlt : k.val < 3
    · refine ⟨Z₃ ⟨k.val, hlt⟩, (hAgree3 ⟨k.val, hlt⟩).symm, ?_⟩
      simpa using hExt₃.2 ⟨k.val, hlt⟩
    · have hk2 : 2 ≤ k.val := by omega
      have hTk := tripleHypothesis_map f hnr A (hTriples k hk2)
      change TripleHypothesis hnr AL idx0 idx1 k at hTk
      have hk0L : (commMat (AL k) (AL idx0)).rank = 2 * (r - n) := by
        rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact hTk.2.1
      have hk1L : (commMat (AL k) (AL idx1)).rank = 2 * (r - n) := by
        rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]
        exact hTk.2.2.1
      have hD0k := lemma3_full_rank_decomp hnr hExtZ hTk.2.1
      have hCS_k := cor5_colSpace_block_eq_inter hnr hExtZ hk0L hk1L hTk.2.2.2.2.2
      rw [hMapComm k idx0, hMapComm k idx1] at hCS_k
      obtain ⟨B_k_raw, hBk_rk, hBk_col⟩ := colSpace_inter_descend f
        (commMat (A k) (A idx0)) (commMat (A k) (A idx1))
        (topRightBlock hnr (Z k)) hD0k.2.2.1 hCS_k
      have hBkL_rk : (B_k_raw.map f).rank = r - n := (rank_map_field f B_k_raw).trans hBk_rk
      obtain ⟨Q_k_L, _Q_kInv_L, _hQk1, _hQk2, hQk_eq⟩ := exists_gl_gauge_of_colSpace_eq
        hBkL_rk hD0k.2.2.1 hBk_col
      have hB₀_rk : B₀.rank = r - n := by
        rw [← rank_map_field f B₀, hZ0_top]; exact hD0k.2.1
      have hC₀_rk : C₀.rank = r - n := by
        rw [← rank_map_field f C₀, hZ0_bl]; exact hD0k.2.2.2.1
      have hNegB₀ : (-B₀).rank = r - n := (rank_neg B₀).trans hB₀_rk
      have hDs_L : Disjoint (colSpace (B_k_raw.map f)) (colSpace ((-B₀).map f)) := by
        rw [hMapNeg, colSpace_neg, hBk_col, hZ0_top]; exact hD0k.2.2.2.2.2.2.1.symm
      have hSk0_eq : (B_k_raw.map f) * (Q_k_L * botLeftBlock hnr (Z idx0)) +
          ((-B₀).map f) * botLeftBlock hnr (Z k) = (commMat (A idx0) (A k)).map f := by
        rw [hMapNeg, hZ0_top, Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_assoc,
          ← hQk_eq, ← hMapComm idx0 k]
        exact (lemma3_commutator_eq_blocks hnr hExtZ idx0 k).symm
      obtain ⟨U_k0_K, C_k_K, _hSkK, hUk0_m, hCk_m⟩ := solve_descend_directSum f B_k_raw (-B₀)
        (commMat (A idx0) (A k)) (Q_k_L * botLeftBlock hnr (Z idx0)) (botLeftBlock hnr (Z k))
        hBk_rk hNegB₀ (disjoint_colSpace_descend f B_k_raw (-B₀) hDs_L) hSk0_eq
      obtain ⟨Q_k_K, _hQkK, hQk_m⟩ := solve_descend_right f C₀ U_k0_K Q_k_L hC₀_rk
        (by rw [hZ0_bl, hUk0_m])
      let B_k_K := B_k_raw * Q_k_K
      have hBk_m : B_k_K.map f = topRightBlock hnr (Z k) := by
        rw [matrix_map_mul, hQk_m, ← hQk_eq]
      have hMapSubMat : ∀ {a b : Nat} (X Y : Matrix (Fin a) (Fin b) K),
          (X - Y).map f = X.map f - Y.map f := by
        intro a b X Y; ext p q; exact map_sub f (X p q) (Y p q)
      have hSD_eq : (B₀.map f) * botRightBlock hnr (Z k) =
          (B_k_K * D₀ - (A idx0 * B_k_K - A k * B₀)).map f := by
        have hTR := lemma6_topRight_commutator hnr hExtZ idx0 k
        have hMapRhs : (B_k_K * D₀ - (A idx0 * B_k_K - A k * B₀)).map f =
            topRightBlock hnr (Z k) * botRightBlock hnr (Z idx0) -
              (AL idx0 * topRightBlock hnr (Z k) - AL k * topRightBlock hnr (Z idx0)) := by
          rw [hMapSubMat, matrix_map_mul f B_k_K D₀, hMapSubMat,
            matrix_map_mul f (A idx0) B_k_K, matrix_map_mul f (A k) B₀,
            hBk_m, hZ0_br, hZ0_top]
        rw [hMapRhs, hZ0_top, ← hTR]
        abel
      obtain ⟨D_k_K, _hDkK, hDk_m⟩ := solve_descend_left f B₀
        (B_k_K * D₀ - (A idx0 * B_k_K - A k * B₀)) (botRightBlock hnr (Z k)) hB₀_rk hSD_eq
      refine ⟨ofBlocks hnr (A k) B_k_K C_k_K D_k_K, ?_, topLeftBlock_ofBlocks hnr _ _ _ _⟩
      rw [ofBlocks_map, hBk_m, hCk_m, hDk_m]
      apply ext_blocks hnr
      · rw [topLeftBlock_ofBlocks]; exact (hExtZ.2 k).symm
      · rw [topRightBlock_ofBlocks]
      · rw [botLeftBlock_ofBlocks]
      · rw [botRightBlock_ofBlocks]
  choose Z_K hZ_map hZ_top using hPer
  refine ⟨Z_K, fun i j => ?_, hZ_top⟩
  ext r0 c0
  apply f.injective
  change ((Z_K i * Z_K j).map f) r0 c0 = ((Z_K j * Z_K i).map f) r0 c0
  rw [matrix_map_mul, matrix_map_mul, hZ_map i, hZ_map j, hExtZ.1 i j]

/-- Elementary field operation count bound for multiplying an `a × b` and `b × c` matrix. -/
def matMulOps (a b c : Nat) : Nat := a * c * (2 * b)

/-- Elementary field operation count bound for computing `[A, B]` of `n × n` matrices. -/
def commMatOps (n : Nat) : Nat := 2 * matMulOps n n n + n * n

/-- Elementary field operation count bound for Gauss-Jordan RREF of an `m × n` matrix. -/
def rrefOps (m n : Nat) : Nat := m * (m * (n + 2 * m) + m)

/-- Elementary field operation count bound for `rrefInter` on `m × n₁` and `m × n₂`. -/
def rrefInterOps (m n₁ n₂ : Nat) : Nat :=
  rrefOps m (n₁ + n₂) + rrefOps (n₁ + n₂) m + (n₁ + n₂) * m

/-- Elementary field operation count bound for `rrefSolveUnique`. -/
def rrefSolveOps (m a k : Nat) : Nat :=
  rrefOps m a + matMulOps m m k + m * k

/-- Elementary field operation count bound for `rrefDirectSumSolveUnique`. -/
def rrefDirectSumOps (m a b k : Nat) : Nat :=
  rrefSolveOps m (a + b) k + m * k

/-- Elementary field operation count bound for `rrefSolveRightUnique` via transpose. -/
def rrefSolveRightOps (d n k : Nat) : Nat :=
  rrefSolveOps n d k

/-- Elementary field operation count bound for `checkTripleHyp`. -/
def checkTripleHypOps (n : Nat) : Nat :=
  6 * commMatOps n + 3 * rrefOps n n + 6 * rrefOps n (2 * n)

/-- Elementary field operation count bound mirroring every matrix step of `algSize3`
(`Theorem 11`). -/
def algSize3Ops (n r : Nat) : Nat :=
  checkTripleHypOps n +
  6 * commMatOps n + 3 * rrefInterOps n n n +
  3 * rrefDirectSumOps n (r - n) (r - n) n +
  2 * rrefSolveRightOps (r - n) n (r - n) +
  2 * rrefSolveOps (r - n) (r - n) (r - n) +
  2 * matMulOps n (r - n) (r - n) +
  matMulOps (r - n) (r - n) n +
  2 * rrefDirectSumOps n (r - n) (r - n) (r - n) +
  2 * matMulOps n n (r - n) +
  6 * matMulOps r r r

/-- Elementary field operation count bound mirroring one extension step `algExtendFromPair`. -/
def algExtendOps (n r : Nat) : Nat :=
  checkTripleHypOps n +
  2 * commMatOps n + rrefInterOps n n n +
  2 * rrefDirectSumOps n (r - n) (r - n) n +
  rrefSolveRightOps (r - n) n (r - n) +
  matMulOps n (r - n) (r - n) +
  2 * matMulOps n n (r - n) +
  matMulOps n (r - n) (r - n) +
  rrefSolveOps n (r - n) (r - n)

/-- Elementary field operation count bound mirroring every step of `algGeneral`
(`Theorem 13`). -/
def algGeneralOps (p n r : Nat) : Nat :=
  algSize3Ops n r + p * algExtendOps n r + p * p * (2 * matMulOps r r r)

/-- Helper: polynomial scaling bound for `matMulOps`. -/
theorem matMulOps_le_of_le {a b c A B C R : Nat}
    (ha : a ≤ A * R) (hb : b ≤ B * R) (hc : c ≤ C * R) :
    matMulOps a b c ≤ 2 * A * B * C * R ^ 3 := by
  have h1 : a * c ≤ (A * R) * (C * R) := Nat.mul_le_mul ha hc
  have h2 : 2 * b ≤ 2 * (B * R) := Nat.mul_le_mul_left 2 hb
  have h3 := Nat.mul_le_mul h1 h2
  calc
    matMulOps a b c = a * c * (2 * b) := rfl
    _ ≤ (A * R) * (C * R) * (2 * (B * R)) := h3
    _ = 2 * A * B * C * R ^ 3 := by ring

/-- Helper: polynomial scaling bound for `commMatOps`. -/
theorem commMatOps_le_of_le {n R : Nat} (hR : 1 ≤ R) (hn : n ≤ R) :
    commMatOps n ≤ 5 * R ^ 3 := by
  have hn1 : n ≤ 1 * R := by omega
  have hm := matMulOps_le_of_le hn1 hn1 hn1
  have hSq : n * n ≤ R ^ 3 := by
    have h1 : n * n ≤ R * R := Nat.mul_le_mul hn hn
    have h2 : R * R ≤ R * R * R := by
      simpa [mul_assoc] using Nat.le_mul_of_pos_right (R * R) hR
    calc
      n * n ≤ R * R := h1
      _ ≤ R * R * R := h2
      _ = R ^ 3 := by ring
  calc
    commMatOps n = 2 * matMulOps n n n + n * n := rfl
    _ ≤ 2 * (2 * 1 * 1 * 1 * R ^ 3) + R ^ 3 := by omega
    _ = 5 * R ^ 3 := by ring

/-- Helper: clean polynomial scaling bound for `rrefOps`. -/
theorem rrefOps_le_clean {m n M N R : Nat} (hR : 1 ≤ R) (hm : m ≤ M * R) (hn : n ≤ N * R) :
    rrefOps m n ≤ M * (M * (N + 2 * M) + M) * R ^ 3 := by
  have hSum : n + 2 * m ≤ (N + 2 * M) * R := by nlinarith
  have hStep : m * (n + 2 * m) + m ≤ (M * (N + 2 * M) + M) * (R * R) := by
    have hIn : m * (n + 2 * m) ≤ M * (N + 2 * M) * (R * R) := by
      calc
        m * (n + 2 * m) ≤ (M * R) * ((N + 2 * M) * R) := Nat.mul_le_mul hm hSum
        _ = M * (N + 2 * M) * (R * R) := by ring
    have hMR1 : M * R ≤ M * (R * R) := Nat.mul_le_mul_left M (Nat.le_mul_of_pos_right R hR)
    have hMR : m ≤ M * (R * R) := Nat.le_trans hm hMR1
    calc
      m * (n + 2 * m) + m ≤ M * (N + 2 * M) * (R * R) + M * (R * R) := by omega
      _ = (M * (N + 2 * M) + M) * (R * R) := by ring
  calc
    rrefOps m n = m * (m * (n + 2 * m) + m) := rfl
    _ ≤ (M * R) * ((M * (N + 2 * M) + M) * (R * R)) := Nat.mul_le_mul hm hStep
    _ = M * (M * (N + 2 * M) + M) * R ^ 3 := by ring

/-- Helper: polynomial scaling bound (`O(r^3)`) for `checkTripleHypOps`. -/
theorem checkTripleHypOps_le {n r : Nat} (hnr : n ≤ r) :
    checkTripleHypOps n ≤ 80 * (r + 1) ^ 3 := by
  have hR : 1 ≤ r + 1 := by omega
  have hn1 : n ≤ 1 * (r + 1) := by omega
  have h2nMul : 2 * n ≤ 2 * (r + 1) := by omega
  have hComm := commMatOps_le_of_le hR (show n ≤ r + 1 by omega)
  have hRr_nn := rrefOps_le_clean hR hn1 hn1
  have hRr_n2n := rrefOps_le_clean hR hn1 h2nMul
  dsimp only [checkTripleHypOps]
  omega

/-- Helper: small product bound `a * b ≤ (r + 1)^3` when `a, b ≤ r + 1`. -/
theorem prod_le_cube {a b r : Nat} (ha : a ≤ r + 1) (hb : b ≤ r + 1) :
    a * b ≤ (r + 1) ^ 3 := by
  have hR : 1 ≤ r + 1 := by omega
  have h1 : a * b ≤ (r + 1) * (r + 1) := Nat.mul_le_mul ha hb
  have h2 : (r + 1) * (r + 1) ≤ (r + 1) * (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ hR
  calc
    a * b ≤ (r + 1) * (r + 1) := h1
    _ ≤ (r + 1) * (r + 1) * (r + 1) := h2
    _ = (r + 1) ^ 3 := by ring

/-- Helper: polynomial scaling bound (`O(r^3)`) for `algExtendOps`. -/
theorem algExtendOps_le {n r : Nat} (hnr : n ≤ r) :
    algExtendOps n r ≤ 300 * (r + 1) ^ 3 := by
  have hR : 1 ≤ r + 1 := by omega
  have hn : n ≤ 1 * (r + 1) := by omega
  have h2n : n + n ≤ 2 * (r + 1) := by omega
  have hrn : r - n ≤ 1 * (r + 1) := by omega
  have h2rn : r - n + (r - n) ≤ 2 * (r + 1) := by omega
  have hCheck := checkTripleHypOps_le hnr
  have hComm := commMatOps_le_of_le hR (show n ≤ r + 1 by omega)
  have hRr_n2n := rrefOps_le_clean hR hn h2n
  have hRr_2nn := rrefOps_le_clean hR h2n hn
  have hRr_n_rn := rrefOps_le_clean hR hn hrn
  have hRr_n_2rn := rrefOps_le_clean hR hn h2rn
  have hMul_nnn := matMulOps_le_of_le hn hn hn
  have hMul_nnrn := matMulOps_le_of_le hn hn hrn
  have hMul_nrnn := matMulOps_le_of_le hn hrn hn
  have hMul_nrnrn := matMulOps_le_of_le hn hrn hrn
  have h2nn : (n + n) * n ≤ 2 * (r + 1) ^ 3 := by
    have h1 := prod_le_cube (by omega : n ≤ r + 1) (by omega : n ≤ r + 1)
    calc
      (n + n) * n = 2 * (n * n) := by ring
      _ ≤ 2 * (r + 1) ^ 3 := by omega
  have hP_nn := prod_le_cube (by omega : n ≤ r + 1) (by omega : n ≤ r + 1)
  have hP_nrn := prod_le_cube (by omega : n ≤ r + 1) (by omega : r - n ≤ r + 1)
  dsimp only [algExtendOps, rrefInterOps, rrefDirectSumOps, rrefSolveRightOps, rrefSolveOps]
  omega

/-- Polynomial operation bound (`O(r^3)`) for the repaired Section 4.1 solver `algSize3`. -/
theorem algSize3_ops_poly (n r : Nat) (hnr : n ≤ r) :
    algSize3Ops n r ≤ 500 * (r + 1) ^ 3 := by
  have hR : 1 ≤ r + 1 := by omega
  have hn : n ≤ 1 * (r + 1) := by omega
  have h2n : n + n ≤ 2 * (r + 1) := by omega
  have hrn : r - n ≤ 1 * (r + 1) := by omega
  have h2rn : r - n + (r - n) ≤ 2 * (r + 1) := by omega
  have hr : r ≤ 1 * (r + 1) := by omega
  have hCheck := checkTripleHypOps_le hnr
  have hComm := commMatOps_le_of_le hR (show n ≤ r + 1 by omega)
  have hRr_n2n := rrefOps_le_clean hR hn h2n
  have hRr_2nn := rrefOps_le_clean hR h2n hn
  have hRr_n_rn := rrefOps_le_clean hR hn hrn
  have hRr_n_2rn := rrefOps_le_clean hR hn h2rn
  have hRr_rnrn := rrefOps_le_clean hR hrn hrn
  have hMul_nnn := matMulOps_le_of_le hn hn hn
  have hMul_nnrn := matMulOps_le_of_le hn hn hrn
  have hMul_nrnrn := matMulOps_le_of_le hn hrn hrn
  have hMul_rnrnn := matMulOps_le_of_le hrn hrn hn
  have hMul_rnrnrn := matMulOps_le_of_le hrn hrn hrn
  have hMul_rrr := matMulOps_le_of_le hr hr hr
  have h2nn : (n + n) * n ≤ 2 * (r + 1) ^ 3 := by
    have h1 := prod_le_cube (by omega : n ≤ r + 1) (by omega : n ≤ r + 1)
    calc
      (n + n) * n = 2 * (n * n) := by ring
      _ ≤ 2 * (r + 1) ^ 3 := by omega
  have hP_nn := prod_le_cube (by omega : n ≤ r + 1) (by omega : n ≤ r + 1)
  have hP_nrn := prod_le_cube (by omega : n ≤ r + 1) (by omega : r - n ≤ r + 1)
  have hP_rnrn := prod_le_cube (by omega : r - n ≤ r + 1) (by omega : r - n ≤ r + 1)
  dsimp only [algSize3Ops, rrefInterOps, rrefDirectSumOps, rrefSolveRightOps, rrefSolveOps]
  omega

/-- Polynomial operation bound (`O(p^2 * r^3)`) for the repaired Section 4.2 solver
`algGeneral`. -/
theorem algGeneral_ops_poly (p n r : Nat) (hnr : n ≤ r) :
    algGeneralOps p n r ≤ 1000 * (p + 1) ^ 2 * (r + 1) ^ 3 := by
  let T := (r + 1) ^ 3
  have h3 : algSize3Ops n r ≤ 500 * T := algSize3_ops_poly n r hnr
  have hExt : algExtendOps n r ≤ 300 * T := algExtendOps_le hnr
  have hr : r ≤ 1 * (r + 1) := by omega
  have hMul_rrr := matMulOps_le_of_le hr hr hr
  have hp1 : p ≤ p + 1 := Nat.le_succ p
  have hp2 : p * p ≤ (p + 1) ^ 2 := by
    calc
      p * p ≤ (p + 1) * (p + 1) := Nat.mul_le_mul hp1 hp1
      _ = (p + 1) ^ 2 := by ring
  have hpSqPos : 1 ≤ (p + 1) ^ 2 := Nat.one_le_pow 2 (p + 1) (by omega)
  have hp1sq : p ≤ (p + 1) ^ 2 := by
    have h1 : p + 1 ≤ (p + 1) * (p + 1) := Nat.le_mul_of_pos_right (p + 1) (by omega)
    have h2 : p ≤ (p + 1) * (p + 1) := by omega
    simpa [sq] using h2
  have h3_p : algSize3Ops n r ≤ 500 * ((p + 1) ^ 2 * T) := by
    have h1 : 500 * T ≤ 500 * ((p + 1) ^ 2 * T) :=
      Nat.mul_le_mul_left 500 (Nat.le_mul_of_pos_left T hpSqPos)
    omega
  have hpR_p : p * algExtendOps n r ≤ (p + 1) ^ 2 * (300 * T) :=
    Nat.mul_le_mul hp1sq hExt
  have hpR_pp : p * p * (2 * matMulOps r r r) ≤ (p + 1) ^ 2 * (4 * T) :=
    Nat.mul_le_mul hp2 (by omega)
  have hSum : algGeneralOps p n r ≤
      500 * ((p + 1) ^ 2 * T) + (p + 1) ^ 2 * (300 * T) + (p + 1) ^ 2 * (4 * T) := by
    dsimp only [algGeneralOps]
    omega
  calc
    algGeneralOps p n r
      ≤ 500 * ((p + 1) ^ 2 * T) + (p + 1) ^ 2 * (300 * T) + (p + 1) ^ 2 * (4 * T) := hSum
    _ = 804 * (p + 1) ^ 2 * T := by ring
    _ ≤ 1000 * (p + 1) ^ 2 * (r + 1) ^ 3 := by
          have h804 : 804 * ((p + 1) ^ 2 * T) ≤ 1000 * ((p + 1) ^ 2 * T) :=
            Nat.mul_le_mul_right _ (by omega)
          calc
            804 * (p + 1) ^ 2 * T = 804 * ((p + 1) ^ 2 * T) := by ring
            _ ≤ 1000 * ((p + 1) ^ 2 * T) := h804
            _ = 1000 * (p + 1) ^ 2 * (r + 1) ^ 3 := by ring


/-- Concrete integer `3 × 3` triple (`p = 3, n = 3, r = 4`) for fast `decide` certification. -/
def witness34_A_int : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ => ![![3, 2, -2], ![-2, -2, 0], ![1, 0, -2]]
  | ⟨1, _⟩ => ![![-3, -6, -4], ![2, 4, 2], ![-2, -4, -3]]
  | ⟨2, _⟩ => ![![-1, 0, 2], ![0, -1, -2], ![-1, 0, 2]]

/-- Concrete integer `4 × 4` unimodular conjugation matrix `R` for `witness34_A`. -/
def witness34_R_int : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, 0, 1], ![1, 2, 1, 2], ![0, 1, 2, 2], ![1, 2, 2, 4]]

/-- Concrete integer exact inverse `R⁻¹` of `witness34_R_int`. -/
def witness34_RInv_int : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![4, -2, 2, -1], ![-2, 2, -1, 0], ![2, -1, 2, -1], ![-1, 0, -1, 1]]

/-- Concrete integer `4 × 4` commuting extensions `Z_k = R⁻¹ * D_k * R`. -/
def witness34_Z_int : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩ => witness34_RInv_int * Matrix.diagonal ![1, 0, 0, 1] * witness34_R_int
  | ⟨1, _⟩ => witness34_RInv_int * Matrix.diagonal ![0, 1, 0, 1] * witness34_R_int
  | ⟨2, _⟩ => witness34_RInv_int * Matrix.diagonal ![0, 0, 1, 1] * witness34_R_int

/-- Integer matrix commutator `[A, B]` for fast `decide` witness verification. -/
def commMatInt {n : Nat} (A B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  A * B - B * A

/-- Integer horizontal concatenation `[P | Q]` for fast `decide` witness verification. -/
def horizConcatInt {m a b : Nat} (P : Matrix (Fin m) (Fin a) ℤ) (Q : Matrix (Fin m) (Fin b) ℤ) :
    Matrix (Fin m) (Fin (a + b)) ℤ :=
  fun i j => if h : j.val < a then P i ⟨j.val, h⟩ else Q i ⟨j.val - a, by omega⟩

/-- Concrete rational `3 × 3` triple (`p = 3, n = 3, r = 4` over `ℚ`) witnessing
`TripleHypothesis` and `HasCommutingExt`. -/
def witness34_A (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ :=
  (witness34_A_int k).map (Int.castRingHom ℚ)

/-- Unimodular `4 × 4` conjugation matrix `R` for `witness34_A`. -/
def witness34_R : Matrix (Fin 4) (Fin 4) ℚ :=
  witness34_R_int.map (Int.castRingHom ℚ)

/-- Exact rational inverse `R⁻¹` of `witness34_R`. -/
def witness34_RInv : Matrix (Fin 4) (Fin 4) ℚ :=
  witness34_RInv_int.map (Int.castRingHom ℚ)

/-- Explicit `4 × 4` commuting extensions `Z_k = R⁻¹ * D_k * R` for `witness34_A`. -/
def witness34_Z (k : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ :=
  (witness34_Z_int k).map (Int.castRingHom ℚ)

/-- Auxiliary lemma: `ℤ → ℚ` entrywise map commutes with `mulVec`. -/
theorem matrix_map_mulVec_int {m n : Nat} (M : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    (M.map (Int.castRingHom ℚ)).mulVec (fun j => Int.castRingHom ℚ (v j)) =
    fun i => Int.castRingHom ℚ (M.mulVec v i) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

/-- Auxiliary lemma: `ℤ → ℚ` entrywise map intertwines `commMatInt` and `commMat`. -/
theorem commMat_intCast {n : Nat} (A B : Matrix (Fin n) (Fin n) ℤ) :
    commMat (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) =
    (commMatInt A B).map (Int.castRingHom ℚ) := by
  ext i j
  simp [commMat, commMatInt, Matrix.map_apply, Matrix.mul_apply]

/-- Auxiliary lemma: `ℤ → ℚ` entrywise map intertwines `horizConcatInt` and `horizConcat`. -/
theorem horizConcat_intCast {m a b : Nat}
    (P : Matrix (Fin m) (Fin a) ℤ) (Q : Matrix (Fin m) (Fin b) ℤ) :
    horizConcat (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) =
    (horizConcatInt P Q).map (Int.castRingHom ℚ) := by
  ext i j
  simp only [horizConcat, horizConcatInt, Matrix.map_apply]
  split_ifs <;> rfl

/-- Auxiliary lemma: a `3 × 3` rational matrix killing `![2, -2, 1]` has rank at most `2`. -/
theorem witness34_rank_le_two (M : Matrix (Fin 3) (Fin 3) ℚ)
    (hKill : M.mulVec ![2, -2, 1] = 0) : M.rank ≤ 2 := by
  have hvNe : (![2, -2, 1] : Fin 3 → ℚ) ≠ 0 := by
    intro h0
    have h2 : (![2, -2, 1] : Fin 3 → ℚ) 2 = 0 := congrFun h0 2
    norm_num at h2
  have hKerPos : 1 ≤ Module.finrank ℚ (LinearMap.ker M.mulVecLin) := by
    rw [Nat.succ_le_iff, Module.finrank_pos_iff, nontrivial_iff]
    refine ⟨⟨![2, -2, 1], hKill⟩, 0, fun h0 => hvNe (congrArg Subtype.val h0)⟩
  have hRK := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hRK
  have hRkDef : Module.finrank ℚ (LinearMap.range M.mulVecLin) = M.rank := by
    rw [Matrix.rank]
  omega

/-- Auxiliary lemma: if `J * (L2 * M * R2) = 8 • 1` (`2 × 2`), then `M.rank ≥ 2`. -/
theorem witness34_rank_ge_two (M : Matrix (Fin 3) (Fin 3) ℚ)
    (L2 : Matrix (Fin 2) (Fin 3) ℚ) (R2 : Matrix (Fin 3) (Fin 2) ℚ)
    (J : Matrix (Fin 2) (Fin 2) ℚ)
    (hEq : J * (L2 * M * R2) = (8 : ℚ) • 1) : 2 ≤ M.rank := by
  let K_L : Matrix (Fin 2) (Fin 3) ℚ := ((8 : ℚ)⁻¹ • J) * L2
  have hInv : K_L * (M * R2) = 1 := by
    have hEq' : ((8 : ℚ)⁻¹ • J) * (L2 * M * R2) = 1 := by
      rw [Matrix.smul_mul, hEq, smul_smul]
      norm_num
    simpa [K_L, Matrix.mul_assoc] using hEq'
  have hKer : LinearMap.ker (M * R2).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    calc
      x = (1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec x := (Matrix.one_mulVec x).symm
      _ = (K_L * (M * R2)).mulVec x := by rw [hInv]
      _ = K_L.mulVec ((M * R2).mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [show (M * R2).mulVec x = 0 from hx, Matrix.mulVec_zero]
  have hRK := LinearMap.finrank_range_add_finrank_ker (M * R2).mulVecLin
  rw [hKer, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
  have hRkDef : Module.finrank ℚ (LinearMap.range (M * R2).mulVecLin) = (M * R2).rank := by
    rw [Matrix.rank]
  have hLe := Matrix.rank_mul_le_left M R2
  omega

/-- Auxiliary lemma: if `H * R3 = 8 • 1` (`3 × 3`), then `H.rank = 3`. -/
theorem witness34_rank_cat_three (H : Matrix (Fin 3) (Fin 6) ℚ)
    (R3 : Matrix (Fin 6) (Fin 3) ℚ)
    (hEq : H * R3 = (8 : ℚ) • 1) : H.rank = 3 := by
  have hRange : LinearMap.range H.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨((8 : ℚ)⁻¹ • R3).mulVec y, ?_⟩
    calc
      H.mulVecLin (((8 : ℚ)⁻¹ • R3).mulVec y)
        = H.mulVec (((8 : ℚ)⁻¹ • R3).mulVec y) := rfl
      _ = (H * ((8 : ℚ)⁻¹ • R3)).mulVec y := Matrix.mulVec_mulVec _ _ _
      _ = ((8 : ℚ)⁻¹ • (H * R3)).mulVec y := by rw [Matrix.mul_smul]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℚ).mulVec y := by
            rw [hEq, smul_smul]; norm_num
      _ = y := Matrix.one_mulVec y
  rw [Matrix.rank, hRange, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Explicit certification of `witness34_A` (`p = 3, n = 3, r = 4` over `ℚ`):
verifies `TripleHypothesis`, `IsCommutingExt`, and success of `algSize3` (via `algSize3_complete`). -/
theorem witness34_valid :
    TripleHypothesis (by omega : 3 ≤ 4) witness34_A 0 1 2 ∧
    IsCommutingExt (by omega : 3 ≤ 4) witness34_A witness34_Z ∧
    ∃ Z, algSize3 (by omega : 3 ≤ 4) witness34_A = some Z := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hZCommInt : ∀ i j : Fin 3,
      witness34_Z_int i * witness34_Z_int j = witness34_Z_int j * witness34_Z_int i := by
    decide
  have hZTopInt : ∀ k : Fin 3,
      (witness34_Z_int k).submatrix Fin.castSucc Fin.castSucc = witness34_A_int k := by
    intro k
    fin_cases k <;> decide
  have hExt : IsCommutingExt (by omega : 3 ≤ 4) witness34_A witness34_Z := by
    refine ⟨fun i j => ?_, fun k => ?_⟩
    · dsimp only [witness34_Z]
      rw [← matrix_map_mul, ← matrix_map_mul, hZCommInt i j]
    · ext i j
      exact congrArg f (congrFun (congrFun (hZTopInt k) i) j)
  have hKillInt : ∀ i j : Fin 3,
      (commMatInt (witness34_A_int i) (witness34_A_int j)).mulVec ![2, -2, 1] = 0 := by
    decide
  have hv : (![(2 : ℚ), -2, 1]) = fun t => f ((![(2 : ℤ), -2, 1] : Fin 3 → ℤ) t) := by
    funext t
    fin_cases t <;> norm_num [f]
  have hKill : ∀ i j : Fin 3, (commMat (witness34_A i) (witness34_A j)).mulVec ![2, -2, 1] = 0 := by
    intro i j
    dsimp only [witness34_A]
    rw [commMat_intCast, hv, matrix_map_mulVec_int, hKillInt i j]
    ext a
    simp
  have h8_2 : ((8 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map f = (8 : ℚ) • 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num [f]
  have h8_3 : ((8 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)).map f = (8 : ℚ) • 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num [f]
  have hGePair : ∀ i j : Fin 3, ∀ (L2 : Matrix (Fin 2) (Fin 3) ℤ) (R2 : Matrix (Fin 3) (Fin 2) ℤ)
      (J : Matrix (Fin 2) (Fin 2) ℤ),
      J * (L2 * commMatInt (witness34_A_int i) (witness34_A_int j) * R2) = (8 : ℤ) • 1 →
      2 ≤ (commMat (witness34_A i) (witness34_A j)).rank := by
    intro i j L2 R2 J hEq
    refine witness34_rank_ge_two _ (L2.map f) (R2.map f) (J.map f) ?_
    dsimp only [witness34_A]
    rw [commMat_intCast, ← matrix_map_mul, ← matrix_map_mul, ← matrix_map_mul, hEq, h8_2]
  have hCatTriple : ∀ i j l : Fin 3, ∀ (R3 : Matrix (Fin 6) (Fin 3) ℤ),
      horizConcatInt (commMatInt (witness34_A_int i) (witness34_A_int j))
        (commMatInt (witness34_A_int i) (witness34_A_int l)) * R3 = (8 : ℤ) • 1 →
      (horizConcat (commMat (witness34_A i) (witness34_A j))
        (commMat (witness34_A i) (witness34_A l))).rank = 3 := by
    intro i j l R3 hEq
    refine witness34_rank_cat_three _ (R3.map f) ?_
    dsimp only [witness34_A]
    rw [commMat_intCast, commMat_intCast, horizConcat_intCast, ← matrix_map_mul, hEq, h8_3]
  have hRk01 : (commMat (witness34_A 0) (witness34_A 1)).rank = 2 * (4 - 3) := by
    have hLe := witness34_rank_le_two _ (hKill 0 1)
    have hGe := hGePair 0 1 ![![1, 0, 0], ![0, 1, 0]] ![![1, 0], ![0, 1], ![0, 0]]
      ![![4, 4], ![-1, 0]] (by decide)
    omega
  have hRk02 : (commMat (witness34_A 0) (witness34_A 2)).rank = 2 * (4 - 3) := by
    have hLe := witness34_rank_le_two _ (hKill 0 2)
    have hGe := hGePair 0 2 ![![0, 1, 0], ![0, 0, 1]] ![![1, 0], ![0, 1], ![0, 0]]
      ![![4, 0], ![-4, 4]] (by decide)
    omega
  have hRk12 : (commMat (witness34_A 1) (witness34_A 2)).rank = 2 * (4 - 3) := by
    have hLe := witness34_rank_le_two _ (hKill 1 2)
    have hGe := hGePair 1 2 ![![1, 0, 0], ![0, 1, 0]] ![![1, 0], ![0, 1], ![0, 0]]
      ![![4, 4], ![-3, -4]] (by decide)
    omega
  have hCat0 : (horizConcat (commMat (witness34_A 0) (witness34_A 1))
      (commMat (witness34_A 0) (witness34_A 2))).rank = 3 :=
    hCatTriple 0 1 2
      ![![4, 4, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![-5, -4, 4], ![0, 0, 0]]
      (by decide)
  have hCat1 : (horizConcat (commMat (witness34_A 1) (witness34_A 0))
      (commMat (witness34_A 1) (witness34_A 2))).rank = 3 :=
    hCatTriple 1 0 2
      ![![-9, -8, 4], ![6, 4, -4], ![0, 0, 0], ![-5, -4, 4], ![0, 0, 0], ![0, 0, 0]]
      (by decide)
  have hCat2 : (horizConcat (commMat (witness34_A 2) (witness34_A 0))
      (commMat (witness34_A 2) (witness34_A 1))).rank = 3 :=
    hCatTriple 2 0 1
      ![![-3, -4, 0], ![6, 4, -4], ![0, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
      (by decide)
  have hTri : TripleHypothesis (by omega : 3 ≤ 4) witness34_A 0 1 2 := by
    refine ⟨hRk01, hRk02, hRk12, ?_, ?_, ?_⟩
    · rw [← colSpace_horizConcat, colSpace_finrank_eq_rank, hCat0]
    · rw [← colSpace_horizConcat, colSpace_finrank_eq_rank, hCat1]
    · rw [← colSpace_horizConcat, colSpace_finrank_eq_rank, hCat2]
  exact ⟨hTri, hExt, algSize3_complete (by omega : 3 ≤ 4) witness34_A hTri ⟨witness34_Z, hExt⟩⟩

end FieldDescentAndWitness

end PNP.Koiran24CommutingExtAlgoCore
