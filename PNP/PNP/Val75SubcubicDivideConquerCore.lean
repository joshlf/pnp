/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val75CNFNonAssocClosureCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Block Transitive Closure and Subcubic Cost Bounds (Valiant 1975, Part II)

This module formalizes the core divide-and-conquer transitive-closure algorithm of
**Leslie G. Valiant**, *"General context-free recognition in less than cubic time"*,
*Journal of Computer and System Sciences* **10**(2):308–315 (1975),
`doi:10.1016/s0022-0000(75)80046-8`:

1. **Power-of-Two Block Partitioning (`blk11`, `blk12`, `blk21`, `blk22`, `joinBlocks`):**
   - Splits any `2^{k+1} × 2^{k+1}` nonterminal-subset matrix cleanly into four `2^k × 2^k`
     quadrants, proving exact block-multiplication compatibility `matMul_joinBlocks` and
     strict upper-triangularity preservation.
2. **Valiant's Two-Procedure Block Divide-and-Conquer (`valiantClose`, `valiantComplete`):**
   - `valiantClose` closes an upper-right `m × m` block `B` relative to already-closed
     strictly upper-triangular diagonal blocks `L` and `R` by subdividing into `m/2 × m/2`
     blocks `(2,3), (1,3), (2,4), (1,4)`, making `4` recursive `valiantClose` calls and `4`
     half-size nonterminal-matrix multiplications `⊗_G` (equivalently compiled to `BMM`).
   - `valiantComplete` recursively closes the two diagonal halves `A₁₁`, `A₂₂` and invokes
     `valiantClose` to complete `A₁₂` (unfolding one level into `4` `valiantComplete` calls
     and `6` `valiantClose` calls on quarter-sized blocks).
   - Proves **unconditional correctness (`valiantComplete_eq_nonAssocClosure`)**: for every
     strictly upper-triangular `2^k × 2^k` matrix `M`, `valiantComplete k G M = nonAssocClosure G M`,
     without assuming associativity of `⊗_G`.
   - Embeds arbitrary `(n + 1) × (n + 1)` CYK matrices into `2^k × 2^k` via `padPow2`
     (`k = Nat.clog 2 (n + 1)`, so `n + 1 ≤ 2^k ≤ 2(n + 1)`), proving
     `valiantParse_iff_accepts`.
3. **Subcubic Complexity Recurrence (`valiant75_bmm_cost_bound`, `valiant75_beats_cubic`):**
   - Ties the recursive `BMM`-compiled algorithm (`valiantCompleteRun`) directly to its
     accumulated BMM work `valiantCompleteCost`.
   - Proves that whenever `m × m` Boolean matrix multiplication runs in `T_{BMM}(m) ≤ C · m^ω`
     with `ω > 2` (for example Strassen's `ω = log₂ 7 < 2.81`), `valiantComplete` executes in
     `O(|G| · n^ω)` operations (`≤ C' · |G.rhsPairs| · C · (n + 1)^ω`), and in
     `O(|G| · n² log n)` operations when `ω = 2`, strictly beating cubic `O(n³)` CYK for all
     `2 ≤ ω < 3`.
-/

namespace PNP.Val75SubcubicDivideConquerCore

set_option linter.unusedSectionVars false

open PNP.Val75CNFNonAssocClosureCore

/-! ## Section 1: Power-of-Two Block Partitioning and Multiplication Compatibility -/

section BlockPartition

variable {Alpha V : Type}

/-- Lower-half index injection `Fin (2^k) → Fin (2^(k+1))`. -/
def idxLo (k : Nat) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.val, by rw [Nat.pow_succ]; omega⟩

/-- Upper-half index injection `Fin (2^k) → Fin (2^(k+1))`. -/
def idxHi (k : Nat) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i.val, by rw [Nat.pow_succ]; omega⟩

/-- Top-left `2^k × 2^k` block of a `2^(k+1) × 2^(k+1)` matrix. -/
def blk11 {k : Nat} (A : NTMat (2 ^ (k + 1)) V) : NTMat (2 ^ k) V :=
  fun i j => A (idxLo k i) (idxLo k j)

/-- Top-right `2^k × 2^k` block of a `2^(k+1) × 2^(k+1)` matrix. -/
def blk12 {k : Nat} (A : NTMat (2 ^ (k + 1)) V) : NTMat (2 ^ k) V :=
  fun i j => A (idxLo k i) (idxHi k j)

/-- Bottom-left `2^k × 2^k` block of a `2^(k+1) × 2^(k+1)` matrix. -/
def blk21 {k : Nat} (A : NTMat (2 ^ (k + 1)) V) : NTMat (2 ^ k) V :=
  fun i j => A (idxHi k i) (idxLo k j)

/-- Bottom-right `2^k × 2^k` block of a `2^(k+1) × 2^(k+1)` matrix. -/
def blk22 {k : Nat} (A : NTMat (2 ^ (k + 1)) V) : NTMat (2 ^ k) V :=
  fun i j => A (idxHi k i) (idxHi k j)

/-- Reassemble four `2^k × 2^k` blocks into a `2^(k+1) × 2^(k+1)` matrix. -/
def joinBlocks {k : Nat} (A₁₁ A₁₂ A₂₁ A₂₂ : NTMat (2 ^ k) V) :
    NTMat (2 ^ (k + 1)) V :=
  fun x y =>
    if hx : x.val < 2 ^ k then
      if hy : y.val < 2 ^ k then
        A₁₁ ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else
        A₁₂ ⟨x.val, hx⟩ ⟨y.val - 2 ^ k, by rw [Nat.pow_succ] at y; omega⟩
    else
      if hy : y.val < 2 ^ k then
        A₂₁ ⟨x.val - 2 ^ k, by rw [Nat.pow_succ] at x; omega⟩ ⟨y.val, hy⟩
      else
        A₂₂ ⟨x.val - 2 ^ k, by rw [Nat.pow_succ] at x; omega⟩
            ⟨y.val - 2 ^ k, by rw [Nat.pow_succ] at y; omega⟩

/-- Top-left block extraction cancels `joinBlocks`. -/
@[simp] theorem blk11_joinBlocks {k : Nat} (A₁₁ A₁₂ A₂₁ A₂₂ : NTMat (2 ^ k) V) :
    blk11 (joinBlocks A₁₁ A₁₂ A₂₁ A₂₂) = A₁₁ := by
  ext i j x
  simp [blk11, joinBlocks, idxLo, i.isLt, j.isLt]

/-- Top-right block extraction cancels `joinBlocks`. -/
@[simp] theorem blk12_joinBlocks {k : Nat} (A₁₁ A₁₂ A₂₁ A₂₂ : NTMat (2 ^ k) V) :
    blk12 (joinBlocks A₁₁ A₁₂ A₂₁ A₂₂) = A₁₂ := by
  ext i j x
  have hnot : ¬ 2 ^ k + j.val < 2 ^ k := by omega
  simp [blk12, joinBlocks, idxLo, idxHi, i.isLt, hnot]

/-- Bottom-left block extraction cancels `joinBlocks`. -/
@[simp] theorem blk21_joinBlocks {k : Nat} (A₁₁ A₁₂ A₂₁ A₂₂ : NTMat (2 ^ k) V) :
    blk21 (joinBlocks A₁₁ A₁₂ A₂₁ A₂₂) = A₂₁ := by
  ext i j x
  have hnot : ¬ 2 ^ k + i.val < 2 ^ k := by omega
  simp [blk21, joinBlocks, idxLo, idxHi, hnot, j.isLt]

/-- Bottom-right block extraction cancels `joinBlocks`. -/
@[simp] theorem blk22_joinBlocks {k : Nat} (A₁₁ A₁₂ A₂₁ A₂₂ : NTMat (2 ^ k) V) :
    blk22 (joinBlocks A₁₁ A₁₂ A₂₁ A₂₂) = A₂₂ := by
  ext i j x
  have hnoti : ¬ 2 ^ k + i.val < 2 ^ k := by omega
  have hnotj : ¬ 2 ^ k + j.val < 2 ^ k := by omega
  simp [blk22, joinBlocks, idxHi, hnoti, hnotj]

/-- `joinBlocks` reconstructs any matrix from its four quadrant blocks. -/
@[simp] theorem joinBlocks_blks {k : Nat} (A : NTMat (2 ^ (k + 1)) V) :
    joinBlocks (blk11 A) (blk12 A) (blk21 A) (blk22 A) = A := by
  ext x y a
  dsimp [joinBlocks, blk11, blk12, blk21, blk22, idxLo, idxHi]
  split <;> split
  · rfl
  · next hx hy =>
      have h : (⟨2 ^ k + (y.val - 2 ^ k),
          by have hp : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'; have hy' := y.isLt; omega⟩ :
          Fin (2 ^ (k + 1))) = y :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hy))
      rw [h]
  · next hx hy =>
      have h : (⟨2 ^ k + (x.val - 2 ^ k),
          by have hp : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'; have hx' := x.isLt; omega⟩ :
          Fin (2 ^ (k + 1))) = x :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hx))
      rw [h]
  · next hx hy =>
      have hx' : (⟨2 ^ k + (x.val - 2 ^ k),
          by have hp : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'; have hxl := x.isLt; omega⟩ :
          Fin (2 ^ (k + 1))) = x :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hx))
      have hy' : (⟨2 ^ k + (y.val - 2 ^ k),
          by have hp : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'; have hyl := y.isLt; omega⟩ :
          Fin (2 ^ (k + 1))) = y :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hy))
      rw [hx', hy']

/-- Strict upper-triangularity is inherited by `blk11`. -/
theorem blk11_strictUpper {k : Nat} {A : NTMat (2 ^ (k + 1)) V} (hA : A.IsStrictlyUpper) :
    (blk11 A).IsStrictlyUpper := by
  intro i j hij
  exact hA (idxLo k i) (idxLo k j) hij

/-- Strict upper-triangularity is inherited by `blk22`. -/
theorem blk22_strictUpper {k : Nat} {A : NTMat (2 ^ (k + 1)) V} (hA : A.IsStrictlyUpper) :
    (blk22 A).IsStrictlyUpper := by
  intro i j hij
  exact hA (idxHi k i) (idxHi k j) (by simp [idxHi]; omega)

/-- The bottom-left block of a strictly upper-triangular matrix is identically `∅`. -/
theorem blk21_empty_of_strictUpper {k : Nat} {A : NTMat (2 ^ (k + 1)) V}
    (hA : A.IsStrictlyUpper) : blk21 A = NTMat.empty (2 ^ k) V := by
  ext i j x
  have hle : (idxLo k j).val ≤ (idxHi k i).val := by simp [idxLo, idxHi]; omega
  rw [blk21, hA (idxHi k i) (idxLo k j) hle]
  simp [NTMat.empty]

/-- Block reassembly preserves strict upper-triangularity when diagonal blocks are strictly
upper-triangular and the bottom-left block is empty. -/
theorem joinBlocks_strictUpper {k : Nat} {A₁₁ A₁₂ A₂₂ : NTMat (2 ^ k) V}
    (h11 : A₁₁.IsStrictlyUpper) (h22 : A₂₂.IsStrictlyUpper) :
    (joinBlocks A₁₁ A₁₂ (NTMat.empty (2 ^ k) V) A₂₂).IsStrictlyUpper := by
  intro x y hxy
  dsimp [joinBlocks]
  split <;> split
  · exact h11 _ _ hxy
  · next hx hy => omega
  · rfl
  · next hx hy => exact h22 _ _ (by simp; omega)

/-- Entrywise subset relation on joined blocks reduces to componentwise inclusion. -/
theorem joinBlocks_subset_iff {k : Nat} {A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : NTMat (2 ^ k) V} :
    NTMat.Subset (joinBlocks A₁₁ A₁₂ A₂₁ A₂₂) (joinBlocks B₁₁ B₁₂ B₂₁ B₂₂) ↔
      NTMat.Subset A₁₁ B₁₁ ∧ NTMat.Subset A₁₂ B₁₂ ∧
      NTMat.Subset A₂₁ B₂₁ ∧ NTMat.Subset A₂₂ B₂₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j a ha
      have h' := h (idxLo k i) (idxLo k j) (by simpa [joinBlocks, idxLo, i.isLt, j.isLt] using ha)
      simpa [joinBlocks, idxLo, i.isLt, j.isLt] using h'
    · intro i j a ha
      have hnot : ¬ 2 ^ k + j.val < 2 ^ k := by omega
      have h' := h (idxLo k i) (idxHi k j) (by simpa [joinBlocks, idxLo, idxHi, i.isLt, hnot] using ha)
      simpa [joinBlocks, idxLo, idxHi, i.isLt, hnot] using h'
    · intro i j a ha
      have hnot : ¬ 2 ^ k + i.val < 2 ^ k := by omega
      have h' := h (idxHi k i) (idxLo k j) (by simpa [joinBlocks, idxLo, idxHi, hnot, j.isLt] using ha)
      simpa [joinBlocks, idxLo, idxHi, hnot, j.isLt] using h'
    · intro i j a ha
      have hnoti : ¬ 2 ^ k + i.val < 2 ^ k := by omega
      have hnotj : ¬ 2 ^ k + j.val < 2 ^ k := by omega
      have h' := h (idxHi k i) (idxHi k j) (by simpa [joinBlocks, idxHi, hnoti, hnotj] using ha)
      simpa [joinBlocks, idxHi, hnoti, hnotj] using h'
  · rintro ⟨h11, h12, h21, h22⟩ x y
    dsimp [joinBlocks]
    split <;> split
    · exact h11 _ _
    · exact h12 _ _
    · exact h21 _ _
    · exact h22 _ _

/-- Splitting a `2^(k+1)`-summed existential over `Fin (2^(k+1))` into low and high halves. -/
private theorem exists_fin_pow2_iff {k : Nat} (P : Fin (2 ^ (k + 1)) → Prop) :
    (∃ z : Fin (2 ^ (k + 1)), P z) ↔
      (∃ i : Fin (2 ^ k), P (idxLo k i)) ∨ (∃ i : Fin (2 ^ k), P (idxHi k i)) := by
  constructor
  · rintro ⟨z, hz⟩
    by_cases h : z.val < 2 ^ k
    · exact Or.inl ⟨⟨z.val, h⟩, by simpa [idxLo] using hz⟩
    · refine Or.inr ⟨⟨z.val - 2 ^ k, by rw [Nat.pow_succ] at z; omega⟩, ?_⟩
      have hEq : idxHi k ⟨z.val - 2 ^ k, by rw [Nat.pow_succ] at z; omega⟩ = z :=
        Fin.ext (by simp [idxHi]; omega)
      rwa [hEq]
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨idxLo k i, hi⟩
    · exact ⟨idxHi k i, hi⟩

/-- Exact block compatibility of `matMul`: multiplying two `2^(k+1) × 2^(k+1)` matrices equals
performing the standard 8 block products and 4 unions. -/
theorem matMul_joinBlocks [Fintype V] [DecidableEq V] {k : Nat} (G : CNFGrammar Alpha V)
    (A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : NTMat (2 ^ k) V) :
    matMul G (joinBlocks A₁₁ A₁₂ A₂₁ A₂₂) (joinBlocks B₁₁ B₁₂ B₂₁ B₂₂) =
      joinBlocks
        (NTMat.union (matMul G A₁₁ B₁₁) (matMul G A₁₂ B₂₁))
        (NTMat.union (matMul G A₁₁ B₁₂) (matMul G A₁₂ B₂₂))
        (NTMat.union (matMul G A₂₁ B₁₁) (matMul G A₂₂ B₂₁))
        (NTMat.union (matMul G A₂₁ B₁₂) (matMul G A₂₂ B₂₂)) := by
  rw [← joinBlocks_blks (matMul G _ _)]
  congr 1
  · ext i j X
    simp only [blk11, mem_matMul, exists_fin_pow2_iff, NTMat.union, Finset.mem_union]
    simp [joinBlocks, idxLo, idxHi]
  · ext i j X
    simp only [blk12, mem_matMul, exists_fin_pow2_iff, NTMat.union, Finset.mem_union]
    simp [joinBlocks, idxLo, idxHi]
  · ext i j X
    simp only [blk21, mem_matMul, exists_fin_pow2_iff, NTMat.union, Finset.mem_union]
    simp [joinBlocks, idxLo, idxHi]
  · ext i j X
    simp only [blk22, mem_matMul, exists_fin_pow2_iff, NTMat.union, Finset.mem_union]
    simp [joinBlocks, idxLo, idxHi]

/-- Simplified block compatibility when both matrices have empty bottom-left blocks. -/
theorem matMul_joinBlocks_upper [Fintype V] [DecidableEq V] {k : Nat} (G : CNFGrammar Alpha V)
    (A₁₁ A₁₂ A₂₂ B₁₁ B₁₂ B₂₂ : NTMat (2 ^ k) V) :
    matMul G (joinBlocks A₁₁ A₁₂ (NTMat.empty (2 ^ k) V) A₂₂)
             (joinBlocks B₁₁ B₁₂ (NTMat.empty (2 ^ k) V) B₂₂) =
      joinBlocks
        (matMul G A₁₁ B₁₁)
        (NTMat.union (matMul G A₁₁ B₁₂) (matMul G A₁₂ B₂₂))
        (NTMat.empty (2 ^ k) V)
        (matMul G A₂₂ B₂₂) := by
  rw [matMul_joinBlocks]
  congr 1
  · ext i j X; simp [NTMat.union, NTMat.empty]
  · ext i j X; simp [NTMat.union, NTMat.empty]
  · ext i j X; simp [NTMat.union, NTMat.empty]

/-- Closedness of a block upper-triangular matrix splits into closedness of the two diagonal
blocks plus left/right absorption of the upper-right block. -/
theorem isClosed_joinBlocks_upper_iff [Fintype V] [DecidableEq V] {k : Nat}
    (G : CNFGrammar Alpha V) (L X R : NTMat (2 ^ k) V) :
    Val75CNFNonAssocClosureCore.IsClosed G (joinBlocks L X (NTMat.empty (2 ^ k) V) R) ↔
      Val75CNFNonAssocClosureCore.IsClosed G L ∧ Val75CNFNonAssocClosureCore.IsClosed G R ∧
      NTMat.Subset (matMul G L X) X ∧ NTMat.Subset (matMul G X R) X := by
  dsimp [Val75CNFNonAssocClosureCore.IsClosed]
  rw [matMul_joinBlocks_upper, joinBlocks_subset_iff]
  constructor
  · rintro ⟨hL, hLR, _, hR⟩
    refine ⟨hL, hR, ?_, ?_⟩
    · intro i j A hA
      exact hLR i j (Finset.mem_union_left _ hA)
    · intro i j A hA
      exact hLR i j (Finset.mem_union_right _ hA)
  · rintro ⟨hL, hR, hLX, hXR⟩
    refine ⟨hL, ?_, fun i j A hA => absurd hA (Finset.notMem_empty _), hR⟩
    intro i j A hA
    rcases Finset.mem_union.mp hA with h | h
    · exact hLX i j h
    · exact hXR i j h

end BlockPartition

/-! ## Section 2: Valiant's Recursive `valiantClose` and `valiantComplete` -/

section ValiantAlgorithm

variable {Alpha V : Type} [Fintype V] [DecidableEq V]

/-- **Valiant (1975) `valiantClose`:** Given `2^k × 2^k` blocks `L, B, R` where `L` and `R` are
strictly upper-triangular and already closed (`L ⊗_G L ≤ L`, `R ⊗_G R ≤ R`), compute the
least block `X ≥ B` closed under left multiplication by `L` and right multiplication by `R`
via `4` recursive calls of half size and `4` half-size `matMul` calls. -/
def valiantClose (G : CNFGrammar Alpha V) :
    (k : Nat) → NTMat (2 ^ k) V → NTMat (2 ^ k) V → NTMat (2 ^ k) V → NTMat (2 ^ k) V
  | 0, _, B, _ => B
  | k + 1, L, B, R =>
      let L₁₁ := blk11 L
      let L₁₂ := blk12 L
      let L₂₂ := blk22 L
      let R₁₁ := blk11 R
      let R₁₂ := blk12 R
      let R₂₂ := blk22 R
      let X₂₁ := valiantClose G k L₂₂ (blk21 B) R₁₁
      let B'₁₁ := NTMat.union (blk11 B) (matMul G L₁₂ X₂₁)
      let X₁₁ := valiantClose G k L₁₁ B'₁₁ R₁₁
      let B'₂₂ := NTMat.union (blk22 B) (matMul G X₂₁ R₁₂)
      let X₂₂ := valiantClose G k L₂₂ B'₂₂ R₂₂
      let B'₁₂ := NTMat.union (NTMat.union (blk12 B) (matMul G L₁₂ X₂₂)) (matMul G X₁₁ R₁₂)
      let X₁₂ := valiantClose G k L₁₁ B'₁₂ R₂₂
      joinBlocks X₁₁ X₁₂ X₂₁ X₂₂

/-- **Valiant (1975) `valiantComplete`:** Recursively closes the two `2^k × 2^k` diagonal
quadrants `A₁₁` and `A₂₂`, then invokes `valiantClose` to close the upper-right block `A₁₂`. -/
def valiantComplete (G : CNFGrammar Alpha V) :
    (k : Nat) → NTMat (2 ^ k) V → NTMat (2 ^ k) V
  | 0, M => M
  | k + 1, M =>
      let C₁₁ := valiantComplete G k (blk11 M)
      let C₂₂ := valiantComplete G k (blk22 M)
      let C₁₂ := valiantClose G k C₁₁ (blk12 M) C₂₂
      joinBlocks C₁₁ C₁₂ (NTMat.empty (2 ^ k) V) C₂₂

/-- Combined soundness and completeness specification of `valiantClose`:
for strictly upper-triangular closed `L, R`, `X := valiantClose G k L B R` satisfies
`B ≤ X`, `L ⊗_G X ≤ X`, `X ⊗_G R ≤ X`, and is entrywise contained in every `Z` satisfying
those three conditions. -/
theorem valiantClose_spec (G : CNFGrammar Alpha V) :
    ∀ (k : Nat) (L B R : NTMat (2 ^ k) V),
      L.IsStrictlyUpper → R.IsStrictlyUpper → IsClosed G L → IsClosed G R →
      let X := valiantClose G k L B R
      (NTMat.Subset B X ∧ NTMat.Subset (matMul G L X) X ∧ NTMat.Subset (matMul G X R) X) ∧
      (∀ Z : NTMat (2 ^ k) V,
        NTMat.Subset B Z → NTMat.Subset (matMul G L Z) Z → NTMat.Subset (matMul G Z R) Z →
        NTMat.Subset X Z) := by
  intro k
  induction k with
  | zero =>
      intro L B R hLu hRu _ _
      have hL0 : L = NTMat.empty (2 ^ 0) V := by
        ext i j x
        have hij : j.val ≤ i.val := by fin_cases i; fin_cases j; exact le_refl 0
        rw [hLu i j hij]; simp [NTMat.empty]
      have hR0 : R = NTMat.empty (2 ^ 0) V := by
        ext i j x
        have hij : j.val ≤ i.val := by fin_cases i; fin_cases j; exact le_refl 0
        rw [hRu i j hij]; simp [NTMat.empty]
      refine ⟨⟨fun _ _ _ h => h, ?_, ?_⟩, fun _ hBZ _ _ => hBZ⟩
      · intro i j x hx
        rw [valiantClose, hL0, matMul_empty_left] at hx
        exact absurd hx (Finset.notMem_empty _)
      · intro i j x hx
        rw [valiantClose, hR0, matMul_empty_right] at hx
        exact absurd hx (Finset.notMem_empty _)
  | succ k ih =>
      intro L B R hLu hRu hLc hRc
      have hL_eq : L = joinBlocks (blk11 L) (blk12 L) (NTMat.empty (2 ^ k) V) (blk22 L) := by
        rw [← blk21_empty_of_strictUpper hLu, joinBlocks_blks]
      have hR_eq : R = joinBlocks (blk11 R) (blk12 R) (NTMat.empty (2 ^ k) V) (blk22 R) := by
        rw [← blk21_empty_of_strictUpper hRu, joinBlocks_blks]
      have hLc_blks := (isClosed_joinBlocks_upper_iff G (blk11 L) (blk12 L) (blk22 L)).mp
        (hL_eq ▸ hLc)
      have hRc_blks := (isClosed_joinBlocks_upper_iff G (blk11 R) (blk12 R) (blk22 R)).mp
        (hR_eq ▸ hRc)
      have hL11u := blk11_strictUpper hLu
      have hL22u := blk22_strictUpper hLu
      have hR11u := blk11_strictUpper hRu
      have hR22u := blk22_strictUpper hRu
      let X₂₁ := valiantClose G k (blk22 L) (blk21 B) (blk11 R)
      let B'₁₁ := NTMat.union (blk11 B) (matMul G (blk12 L) X₂₁)
      let X₁₁ := valiantClose G k (blk11 L) B'₁₁ (blk11 R)
      let B'₂₂ := NTMat.union (blk22 B) (matMul G X₂₁ (blk12 R))
      let X₂₂ := valiantClose G k (blk22 L) B'₂₂ (blk22 R)
      let B'₁₂ := NTMat.union (NTMat.union (blk12 B) (matMul G (blk12 L) X₂₂))
                    (matMul G X₁₁ (blk12 R))
      let X₁₂ := valiantClose G k (blk11 L) B'₁₂ (blk22 R)
      have h21 := (ih (blk22 L) (blk21 B) (blk11 R) hL22u hR11u hLc_blks.2.1 hRc_blks.1).1
      have h11 := (ih (blk11 L) B'₁₁ (blk11 R) hL11u hR11u hLc_blks.1 hRc_blks.1).1
      have h22 := (ih (blk22 L) B'₂₂ (blk22 R) hL22u hR22u hLc_blks.2.1 hRc_blks.2.1).1
      have h12 := (ih (blk11 L) B'₁₂ (blk22 R) hL11u hR22u hLc_blks.1 hRc_blks.2.1).1
      have hB11_le : NTMat.Subset (blk11 B) X₁₁ := fun i j x hx =>
        h11.1 i j (Finset.mem_union_left _ hx)
      have hL12X21_le : NTMat.Subset (matMul G (blk12 L) X₂₁) X₁₁ := fun i j x hx =>
        h11.1 i j (Finset.mem_union_right _ hx)
      have hB22_le : NTMat.Subset (blk22 B) X₂₂ := fun i j x hx =>
        h22.1 i j (Finset.mem_union_left _ hx)
      have hX21R12_le : NTMat.Subset (matMul G X₂₁ (blk12 R)) X₂₂ := fun i j x hx =>
        h22.1 i j (Finset.mem_union_right _ hx)
      have hB12_le : NTMat.Subset (blk12 B) X₁₂ := fun i j x hx =>
        h12.1 i j (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      have hL12X22_le : NTMat.Subset (matMul G (blk12 L) X₂₂) X₁₂ := fun i j x hx =>
        h12.1 i j (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      have hX11R12_le : NTMat.Subset (matMul G X₁₁ (blk12 R)) X₁₂ := fun i j x hx =>
        h12.1 i j (Finset.mem_union_right _ hx)
      constructor
      · refine ⟨?_, ?_, ?_⟩
        · change NTMat.Subset B (joinBlocks X₁₁ X₁₂ X₂₁ X₂₂)
          rw [← joinBlocks_blks B, joinBlocks_subset_iff]
          exact ⟨hB11_le, hB12_le, h21.1, hB22_le⟩
        · change NTMat.Subset (matMul G L (joinBlocks X₁₁ X₁₂ X₂₁ X₂₂))
            (joinBlocks X₁₁ X₁₂ X₂₁ X₂₂)
          conv_lhs => rw [hL_eq]
          rw [matMul_joinBlocks, joinBlocks_subset_iff]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact h11.2.1 i j h
            · exact hL12X21_le i j h
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact h12.2.1 i j h
            · exact hL12X22_le i j h
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · simp [NTMat.empty] at h
            · exact h21.2.1 i j h
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · simp [NTMat.empty] at h
            · exact h22.2.1 i j h
        · change NTMat.Subset (matMul G (joinBlocks X₁₁ X₁₂ X₂₁ X₂₂) R)
            (joinBlocks X₁₁ X₁₂ X₂₁ X₂₂)
          conv_lhs => rw [hR_eq]
          rw [matMul_joinBlocks, joinBlocks_subset_iff]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact h11.2.2 i j h
            · simp [NTMat.empty] at h
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hX11R12_le i j h
            · exact h12.2.2 i j h
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact h21.2.2 i j h
            · simp [NTMat.empty] at h
          · intro i j x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hX21R12_le i j h
            · exact h22.2.2 i j h
      · intro Z hBZ hLZ hZR
        have hBZ' : NTMat.Subset (joinBlocks (blk11 B) (blk12 B) (blk21 B) (blk22 B))
            (joinBlocks (blk11 Z) (blk12 Z) (blk21 Z) (blk22 Z)) := by
          simpa only [joinBlocks_blks] using hBZ
        have hBZ_blks := (joinBlocks_subset_iff (V := V)).mp hBZ'
        have hLZ' : NTMat.Subset
            (matMul G (joinBlocks (blk11 L) (blk12 L) (NTMat.empty (2 ^ k) V) (blk22 L))
                      (joinBlocks (blk11 Z) (blk12 Z) (blk21 Z) (blk22 Z)))
            (joinBlocks (blk11 Z) (blk12 Z) (blk21 Z) (blk22 Z)) := by
          simpa only [← hL_eq, joinBlocks_blks] using hLZ
        rw [matMul_joinBlocks, joinBlocks_subset_iff] at hLZ'
        have hZR' : NTMat.Subset
            (matMul G (joinBlocks (blk11 Z) (blk12 Z) (blk21 Z) (blk22 Z))
                      (joinBlocks (blk11 R) (blk12 R) (NTMat.empty (2 ^ k) V) (blk22 R)))
            (joinBlocks (blk11 Z) (blk12 Z) (blk21 Z) (blk22 Z)) := by
          simpa only [← hR_eq, joinBlocks_blks] using hZR
        rw [matMul_joinBlocks, joinBlocks_subset_iff] at hZR'
        have hX21_le : NTMat.Subset X₂₁ (blk21 Z) :=
          (ih (blk22 L) (blk21 B) (blk11 R) hL22u hR11u hLc_blks.2.1 hRc_blks.1).2
            (blk21 Z) hBZ_blks.2.2.1
            (fun i j x hx => hLZ'.2.2.1 i j (Finset.mem_union_right _ hx))
            (fun i j x hx => hZR'.2.2.1 i j (Finset.mem_union_left _ hx))
        have hB'11_le : NTMat.Subset B'₁₁ (blk11 Z) := by
          intro i j x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hBZ_blks.1 i j h
          · have hmono := matMul_mono G (fun _ _ _ hz => hz) hX21_le i j h
            exact hLZ'.1 i j (Finset.mem_union_right _ hmono)
        have hX11_le : NTMat.Subset X₁₁ (blk11 Z) :=
          (ih (blk11 L) B'₁₁ (blk11 R) hL11u hR11u hLc_blks.1 hRc_blks.1).2
            (blk11 Z) hB'11_le
            (fun i j x hx => hLZ'.1 i j (Finset.mem_union_left _ hx))
            (fun i j x hx => hZR'.1 i j (Finset.mem_union_left _ hx))
        have hB'22_le : NTMat.Subset B'₂₂ (blk22 Z) := by
          intro i j x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hBZ_blks.2.2.2 i j h
          · have hmono := matMul_mono G hX21_le (fun _ _ _ hz => hz) i j h
            exact hZR'.2.2.2 i j (Finset.mem_union_left _ hmono)
        have hX22_le : NTMat.Subset X₂₂ (blk22 Z) :=
          (ih (blk22 L) B'₂₂ (blk22 R) hL22u hR22u hLc_blks.2.1 hRc_blks.2.1).2
            (blk22 Z) hB'22_le
            (fun i j x hx => hLZ'.2.2.2 i j (Finset.mem_union_right _ hx))
            (fun i j x hx => hZR'.2.2.2 i j (Finset.mem_union_right _ hx))
        have hB'12_le : NTMat.Subset B'₁₂ (blk12 Z) := by
          intro i j x hx
          rcases Finset.mem_union.mp hx with h | h
          · rcases Finset.mem_union.mp h with hB | hL
            · exact hBZ_blks.2.1 i j hB
            · have hmono := matMul_mono G (fun _ _ _ hz => hz) hX22_le i j hL
              exact hLZ'.2.1 i j (Finset.mem_union_right _ hmono)
          · have hmono := matMul_mono G hX11_le (fun _ _ _ hz => hz) i j h
            exact hZR'.2.1 i j (Finset.mem_union_left _ hmono)
        have hX12_le : NTMat.Subset X₁₂ (blk12 Z) :=
          (ih (blk11 L) B'₁₂ (blk22 R) hL11u hR22u hLc_blks.1 hRc_blks.2.1).2
            (blk12 Z) hB'12_le
            (fun i j x hx => hLZ'.2.1 i j (Finset.mem_union_left _ hx))
            (fun i j x hx => hZR'.2.1 i j (Finset.mem_union_right _ hx))
        change NTMat.Subset (joinBlocks X₁₁ X₁₂ X₂₁ X₂₂) Z
        rw [← joinBlocks_blks Z, joinBlocks_subset_iff]
        exact ⟨hX11_le, hX12_le, hX21_le, hX22_le⟩

/-- **Unconditional Correctness of Valiant (1975) (`valiantComplete_eq_nonAssocClosure`):**
For every `k : Nat` and every strictly upper-triangular `2^k × 2^k` matrix `M`,
`valiantComplete G k M = nonAssocClosure G M`, even when `⊗_G` is non-associative. -/
theorem valiantComplete_eq_nonAssocClosure (G : CNFGrammar Alpha V) :
    ∀ (k : Nat) (M : NTMat (2 ^ k) V), M.IsStrictlyUpper →
      valiantComplete G k M = nonAssocClosure G M := by
  intro k
  induction k with
  | zero =>
      intro M hM
      ext i j A
      have hij : j.val ≤ i.val := by fin_cases i; fin_cases j; exact le_refl 0
      rw [valiantComplete, hM i j hij, nonAssocClosure_strictUpper G M i j hij]
  | succ k ih =>
      intro M hM
      have hM_eq : M = joinBlocks (blk11 M) (blk12 M) (NTMat.empty (2 ^ k) V) (blk22 M) := by
        rw [← blk21_empty_of_strictUpper hM, joinBlocks_blks]
      have h11u := blk11_strictUpper hM
      have h22u := blk22_strictUpper hM
      have ih11 := ih (blk11 M) h11u
      have ih22 := ih (blk22 M) h22u
      let C₁₁ := valiantComplete G k (blk11 M)
      let C₂₂ := valiantComplete G k (blk22 M)
      let C₁₂ := valiantClose G k C₁₁ (blk12 M) C₂₂
      have hC11u : C₁₁.IsStrictlyUpper := by
        dsimp [C₁₁]; rw [ih11]; exact nonAssocClosure_strictUpper G _
      have hC22u : C₂₂.IsStrictlyUpper := by
        dsimp [C₂₂]; rw [ih22]; exact nonAssocClosure_strictUpper G _
      have hC11c : IsClosed G C₁₁ := by
        dsimp [C₁₁]; rw [ih11]; exact nonAssocClosure_closed G h11u
      have hC22c : IsClosed G C₂₂ := by
        dsimp [C₂₂]; rw [ih22]; exact nonAssocClosure_closed G h22u
      have hClose := valiantClose_spec G k C₁₁ (blk12 M) C₂₂ hC11u hC22u hC11c hC22c
      let C := joinBlocks C₁₁ C₁₂ (NTMat.empty (2 ^ k) V) C₂₂
      have hCu : C.IsStrictlyUpper := joinBlocks_strictUpper hC11u hC22u
      have hM_le_C : NTMat.Subset M C := by
        conv_lhs => rw [hM_eq]
        rw [joinBlocks_subset_iff]
        refine ⟨?_, hClose.1.1, fun _ _ _ h => absurd h (Finset.notMem_empty _), ?_⟩
        · dsimp [C₁₁]; rw [ih11]; exact subset_nonAssocClosure G h11u
        · dsimp [C₂₂]; rw [ih22]; exact subset_nonAssocClosure G h22u
      have hCc : IsClosed G C :=
        (isClosed_joinBlocks_upper_iff G C₁₁ C₁₂ C₂₂).mpr
          ⟨hC11c, hC22c, hClose.1.2.1, hClose.1.2.2⟩
      have hPlus_le_C : NTMat.Subset (nonAssocClosure G M) C :=
        nonAssocClosure_least G M C hM_le_C hCc
      -- Conversely, `C ≤ M^+`:
      let P := nonAssocClosure G M
      have hPc : IsClosed G P := nonAssocClosure_closed G hM
      have hPu : P.IsStrictlyUpper := nonAssocClosure_strictUpper G M
      have hP_eq : P = joinBlocks (blk11 P) (blk12 P) (NTMat.empty (2 ^ k) V) (blk22 P) := by
        rw [← blk21_empty_of_strictUpper hPu, joinBlocks_blks]
      have hPc_blks := (isClosed_joinBlocks_upper_iff G (blk11 P) (blk12 P) (blk22 P)).mp
        (hP_eq ▸ hPc)
      have hM_le_P : NTMat.Subset M P := subset_nonAssocClosure G hM
      have hM_le_P' : NTMat.Subset
          (joinBlocks (blk11 M) (blk12 M) (NTMat.empty (2 ^ k) V) (blk22 M))
          (joinBlocks (blk11 P) (blk12 P) (NTMat.empty (2 ^ k) V) (blk22 P)) := by
        simpa only [← hM_eq, ← hP_eq] using hM_le_P
      have hM_le_P_blks := (joinBlocks_subset_iff (V := V)).mp hM_le_P'
      have hC11_le_P : NTMat.Subset C₁₁ (blk11 P) := by
        dsimp [C₁₁]; rw [ih11]
        exact nonAssocClosure_least G (blk11 M) (blk11 P) hM_le_P_blks.1 hPc_blks.1
      have hC22_le_P : NTMat.Subset C₂₂ (blk22 P) := by
        dsimp [C₂₂]; rw [ih22]
        exact nonAssocClosure_least G (blk22 M) (blk22 P) hM_le_P_blks.2.2.2 hPc_blks.2.1
      have hC12_le_P : NTMat.Subset C₁₂ (blk12 P) := by
        refine hClose.2 (blk12 P) hM_le_P_blks.2.1 ?_ ?_
        · intro i j x hx
          exact hPc_blks.2.2.1 i j (matMul_mono G hC11_le_P (fun _ _ _ hz => hz) i j hx)
        · intro i j x hx
          exact hPc_blks.2.2.2 i j (matMul_mono G (fun _ _ _ hz => hz) hC22_le_P i j hx)
      have hC_le_Plus : NTMat.Subset C P := by
        dsimp [C]; rw [hP_eq, joinBlocks_subset_iff]
        exact ⟨hC11_le_P, hC12_le_P, fun _ _ _ h => absurd h (Finset.notMem_empty _), hC22_le_P⟩
      ext i j A
      exact ⟨fun h => hC_le_Plus i j h, fun h => hPlus_le_C i j h⟩

/-- Two-level `4 × 4` block expansion of `valiantComplete G (k + 2)`: makes `4` recursive
`valiantComplete k` calls and `6` `valiantClose k` calls (`1` per diagonal quadrant pair + `4`
from the outer `valiantClose (k + 1)`). -/
theorem valiantComplete_four_by_four_decomposition (G : CNFGrammar Alpha V) (k : Nat)
    (M : NTMat (2 ^ (k + 2)) V) :
    let C₁₁ := valiantComplete G (k + 1) (blk11 M)
    let C₂₂ := valiantComplete G (k + 1) (blk22 M)
    valiantComplete G (k + 2) M =
      joinBlocks
        (joinBlocks (valiantComplete G k (blk11 (blk11 M)))
          (valiantClose G k (valiantComplete G k (blk11 (blk11 M))) (blk12 (blk11 M))
            (valiantComplete G k (blk22 (blk11 M))))
          (NTMat.empty (2 ^ k) V)
          (valiantComplete G k (blk22 (blk11 M))))
        (valiantClose G (k + 1) C₁₁ (blk12 M) C₂₂)
        (NTMat.empty (2 ^ (k + 1)) V)
        (joinBlocks (valiantComplete G k (blk11 (blk22 M)))
          (valiantClose G k (valiantComplete G k (blk11 (blk22 M))) (blk12 (blk22 M))
            (valiantComplete G k (blk22 (blk22 M))))
          (NTMat.empty (2 ^ k) V)
          (valiantComplete G k (blk22 (blk22 M)))) := rfl

end ValiantAlgorithm

/-! ## Section 3: Arbitrary-Length Padding and Exact Word Parsing via `valiantComplete` -/

section Padding

variable {Alpha V : Type} [Fintype V] [DecidableEq V]

/-- Smallest exponent `k` such that `n + 1 ≤ 2^k`. -/
def valiantPow2Exp (n : Nat) : Nat :=
  Nat.clog 2 (n + 1)

/-- `n + 1 ≤ 2 ^ valiantPow2Exp n`. -/
theorem le_pow_valiantPow2Exp (n : Nat) : n + 1 ≤ 2 ^ valiantPow2Exp n :=
  Nat.le_pow_clog (by decide : 1 < 2) (n + 1)

/-- Tight power-of-two upper bound `2 ^ valiantPow2Exp n ≤ 2 * (n + 1)`. -/
theorem pow_valiantPow2Exp_le (n : Nat) : 2 ^ valiantPow2Exp n ≤ 2 * (n + 1) := by
  unfold valiantPow2Exp
  rcases Nat.eq_zero_or_pos (Nat.clog 2 (n + 1)) with h0 | hpos
  · rw [h0]; omega
  · have hnot : ¬ Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 1) - 1 := by omega
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at hnot
    have hlt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 := Nat.lt_of_not_ge hnot
    have hpow : 2 ^ Nat.clog 2 (n + 1) = 2 * 2 ^ (Nat.clog 2 (n + 1) - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    omega

/-- Logarithmic bound `valiantPow2Exp n ≤ Nat.log2 (n + 1) + 1`. -/
theorem valiantPow2Exp_le_log2 (n : Nat) : valiantPow2Exp n ≤ Nat.log2 (n + 1) + 1 := by
  unfold valiantPow2Exp
  refine Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr ?_
  have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := by
    have := Nat.lt_log2_self (n := n + 1)
    omega
  exact Nat.le_of_lt hlt

/-- Zero-pad an `n × n` matrix `M` to size `N × N` (for `n ≤ N`). -/
def padMat {n N : Nat} (_h : n ≤ N) (M : NTMat n V) : NTMat N V :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else ∅
    else ∅

/-- Padding preserves strict upper-triangularity. -/
theorem padMat_strictUpper {n N : Nat} (h : n ≤ N) {M : NTMat n V}
    (hM : M.IsStrictlyUpper) : (padMat h M).IsStrictlyUpper := by
  intro i j hij
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simpa [padMat, hi, hj] using hM ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
  · simp [padMat, hi, hj]
  · simp [padMat, hi]
  · simp [padMat, hi]

/-- On the embedded `n × n` prefix, `nonAssocClosure` commutes with zero-padding. -/
theorem nonAssocClosure_padMat (G : CNFGrammar Alpha V) {n N : Nat} (h : n ≤ N)
    {M : NTMat n V} (_hM : M.IsStrictlyUpper) (i j : Fin n) :
    nonAssocClosure G (padMat h M) ⟨i.val, lt_of_lt_of_le i.isLt h⟩
      ⟨j.val, lt_of_lt_of_le j.isLt h⟩ =
    nonAssocClosure G M i j := by
  suffices hgen : ∀ d : Nat, ∀ i j : Fin n, j.val - i.val = d →
      nonAssocClosure G (padMat h M) ⟨i.val, lt_of_lt_of_le i.isLt h⟩
        ⟨j.val, lt_of_lt_of_le j.isLt h⟩ =
      nonAssocClosure G M i j from
    hgen (j.val - i.val) i j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro i j hd
      by_cases hij : i.val < j.val
      · rw [nonAssocClosure_apply_lt G (padMat h M) hij, nonAssocClosure_apply_lt G M hij]
        have hbase : padMat h M ⟨i.val, lt_of_lt_of_le i.isLt h⟩ ⟨j.val, lt_of_lt_of_le j.isLt h⟩ =
            M i j := by
          simp [padMat, i.isLt, j.isLt]
        rw [hbase]
        congr 1
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_grammarProd]
        constructor
        · rintro ⟨k, ⟨hik, hkj⟩, B, hB, C, hC, hbin⟩
          have hik' : i.val < k.val := by simpa using hik
          have hkj' : k.val < j.val := by simpa using hkj
          have hk_n : k.val < n := by have hj_n : j.val < n := j.isLt; omega
          refine ⟨⟨k.val, hk_n⟩, ⟨hik', hkj'⟩, B, ?_, C, ?_, hbin⟩
          · rw [← ih (k.val - i.val) (by omega) i ⟨k.val, hk_n⟩ rfl]
            exact hB
          · rw [← ih (j.val - k.val) (by omega) ⟨k.val, hk_n⟩ j rfl]
            exact hC
        · rintro ⟨k, ⟨hik, hkj⟩, B, hB, C, hC, hbin⟩
          refine ⟨⟨k.val, lt_of_lt_of_le k.isLt h⟩, ⟨hik, hkj⟩, B, ?_, C, ?_, hbin⟩
          · rw [ih (k.val - i.val) (by omega) i k rfl]
            exact hB
          · rw [ih (j.val - k.val) (by omega) k j rfl]
            exact hC
      · rw [nonAssocClosure_strictUpper G (padMat h M) _ _ (by simp; omega),
          nonAssocClosure_strictUpper G M _ _ (by omega)]

/-- Complete Valiant recognizer on an arbitrary-length word `w`: pads `initWordMat G w` to
size `2^(valiantPow2Exp w.length)` and runs `valiantComplete`. -/
def valiantParseTable (G : CNFGrammar Alpha V) (w : List Alpha) :
    NTMat (2 ^ valiantPow2Exp w.length) V :=
  valiantComplete G (valiantPow2Exp w.length)
    (padMat (le_pow_valiantPow2Exp w.length) (initWordMat G w))

/-- Exact equivalence between `valiantParseTable G w` and CNF acceptance `Accepts G w`. -/
theorem valiantParseTable_iff_accepts (G : CNFGrammar Alpha V) (w : List Alpha) :
    Accepts G w ↔
      0 < w.length ∧
      G.start ∈ valiantParseTable G w
        ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ _) (le_pow_valiantPow2Exp w.length)⟩
        ⟨w.length, lt_of_lt_of_le (Nat.lt_succ_self _) (le_pow_valiantPow2Exp w.length)⟩ := by
  have hpad := padMat_strictUpper (le_pow_valiantPow2Exp w.length) (initWordMat_strictUpper G w)
  have hval := valiantComplete_eq_nonAssocClosure G (valiantPow2Exp w.length) _ hpad
  have hcomm := nonAssocClosure_padMat G (le_pow_valiantPow2Exp w.length)
    (initWordMat_strictUpper G w) ⟨0, Nat.zero_lt_succ _⟩ ⟨w.length, Nat.lt_succ_self _⟩
  rw [valiantParseTable, hval, hcomm]
  exact accepts_iff_mem_nonAssocClosure G w

end Padding

/-! ## Section 4: Subcubic BMM Cost Bounds (`O(|G| · n^ω)` and `O(|G| · n² log n)`) -/

section CostBounds

/-- BMM-compiled execution of `valiantClose` tracking both the resulting matrix and exact
accumulated BMM work under a per-size BMM cost function `T_bmm : Nat → ℝ`. -/
def valiantCloseRun {Alpha V : Type} [Fintype V] [DecidableEq V]
    (G : CNFGrammar Alpha V) (T_bmm : Nat → ℝ) :
    (k : Nat) → NTMat (2 ^ k) V → NTMat (2 ^ k) V → NTMat (2 ^ k) V →
      NTMat (2 ^ k) V × ℝ
  | 0, _, B, _ => (B, 0)
  | k + 1, L, B, R =>
      let r1 := valiantCloseRun G T_bmm k (blk22 L) (blk21 B) (blk11 R)
      let prod1 := bmmCompiledMatMul G (blk12 L) r1.1
      let B'₁₁ := NTMat.union (blk11 B) prod1
      let r2 := valiantCloseRun G T_bmm k (blk11 L) B'₁₁ (blk11 R)
      let prod2 := bmmCompiledMatMul G r1.1 (blk12 R)
      let B'₂₂ := NTMat.union (blk22 B) prod2
      let r3 := valiantCloseRun G T_bmm k (blk22 L) B'₂₂ (blk22 R)
      let prod3 := bmmCompiledMatMul G (blk12 L) r3.1
      let prod4 := bmmCompiledMatMul G r2.1 (blk12 R)
      let B'₁₂ := NTMat.union (NTMat.union (blk12 B) prod3) prod4
      let r4 := valiantCloseRun G T_bmm k (blk11 L) B'₁₂ (blk22 R)
      let mulCost := (bmmQueriesPerMatMul G : ℝ) * T_bmm (2 ^ k)
      (joinBlocks r2.1 r4.1 r1.1 r3.1,
       r1.2 + r2.2 + r3.2 + r4.2 + 4 * mulCost)

/-- BMM-compiled execution of `valiantComplete` tracking both the resulting matrix and exact
accumulated BMM work. -/
def valiantCompleteRun {Alpha V : Type} [Fintype V] [DecidableEq V]
    (G : CNFGrammar Alpha V) (T_bmm : Nat → ℝ) :
    (k : Nat) → NTMat (2 ^ k) V → NTMat (2 ^ k) V × ℝ
  | 0, M => (M, 0)
  | k + 1, M =>
      let c1 := valiantCompleteRun G T_bmm k (blk11 M)
      let c2 := valiantCompleteRun G T_bmm k (blk22 M)
      let c12 := valiantCloseRun G T_bmm k c1.1 (blk12 M) c2.1
      (joinBlocks c1.1 c12.1 (NTMat.empty (2 ^ k) V) c2.1,
       c1.2 + c2.2 + c12.2)

/-- Recursive cost recurrence for `valiantClose` parameterized by matrix-product cost `Tmul`. -/
def valiantCloseCost (Tmul : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | k + 1 => 4 * valiantCloseCost Tmul k + 4 * Tmul (2 ^ k)

/-- Recursive cost recurrence for `valiantComplete` parameterized by `Tmul`. -/
def valiantCompleteCost (Tmul : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | k + 1 => 2 * valiantCompleteCost Tmul k + valiantCloseCost Tmul k

/-- `valiantCloseRun` produces the exact same matrix as `valiantClose` and accumulates exact
`valiantCloseCost` work. -/
theorem valiantCloseRun_spec {Alpha V : Type} [Fintype V] [DecidableEq V]
    (G : CNFGrammar Alpha V) (T_bmm : Nat → ℝ) :
    ∀ (k : Nat) (L B R : NTMat (2 ^ k) V),
      (valiantCloseRun G T_bmm k L B R).1 = valiantClose G k L B R ∧
      (valiantCloseRun G T_bmm k L B R).2 =
        valiantCloseCost (fun m => (bmmQueriesPerMatMul G : ℝ) * T_bmm m) k := by
  intro k
  induction k with
  | zero => intro L B R; exact ⟨rfl, rfl⟩
  | succ k ih =>
      intro L B R
      dsimp only [valiantCloseRun, valiantClose, valiantCloseCost]
      have h1 := ih (blk22 L) (blk21 B) (blk11 R)
      rw [h1.1, h1.2]
      simp only [bmmCompiledMatMul_eq_matMul]
      have h2 := ih (blk11 L) (NTMat.union (blk11 B) (matMul G (blk12 L)
        (valiantClose G k (blk22 L) (blk21 B) (blk11 R)))) (blk11 R)
      rw [h2.1, h2.2]
      have h3 := ih (blk22 L) (NTMat.union (blk22 B) (matMul G
        (valiantClose G k (blk22 L) (blk21 B) (blk11 R)) (blk12 R))) (blk22 R)
      rw [h3.1, h3.2]
      have h4 := ih (blk11 L) (NTMat.union (NTMat.union (blk12 B) (matMul G (blk12 L)
        (valiantClose G k (blk22 L) (NTMat.union (blk22 B) (matMul G
          (valiantClose G k (blk22 L) (blk21 B) (blk11 R)) (blk12 R))) (blk22 R))))
        (matMul G (valiantClose G k (blk11 L) (NTMat.union (blk11 B) (matMul G (blk12 L)
          (valiantClose G k (blk22 L) (blk21 B) (blk11 R)))) (blk11 R)) (blk12 R))) (blk22 R)
      rw [h4.1, h4.2]
      refine ⟨rfl, by ring⟩

/-- `valiantCompleteRun` produces the exact same matrix as `valiantComplete` and accumulates exact
`valiantCompleteCost` work. -/
theorem valiantCompleteRun_spec {Alpha V : Type} [Fintype V] [DecidableEq V]
    (G : CNFGrammar Alpha V) (T_bmm : Nat → ℝ) :
    ∀ (k : Nat) (M : NTMat (2 ^ k) V),
      (valiantCompleteRun G T_bmm k M).1 = valiantComplete G k M ∧
      (valiantCompleteRun G T_bmm k M).2 =
        valiantCompleteCost (fun m => (bmmQueriesPerMatMul G : ℝ) * T_bmm m) k := by
  intro k
  induction k with
  | zero => intro M; exact ⟨rfl, rfl⟩
  | succ k ih =>
      intro M
      dsimp only [valiantCompleteRun, valiantComplete, valiantCompleteCost]
      have h1 := ih (blk11 M)
      have h2 := ih (blk22 M)
      have h12 := valiantCloseRun_spec G T_bmm k (valiantComplete G k (blk11 M)) (blk12 M)
        (valiantComplete G k (blk22 M))
      rw [h1.1, h1.2, h2.1, h2.2, h12.1, h12.2]
      refine ⟨rfl, by ring⟩

/-- Exact bound on `valiantCloseCost` when `Tmul m ≤ A · m^ω` with `ω > 2`. -/
theorem valiantCloseCost_le_rpow (Tmul : Nat → ℝ) (A ω : ℝ)
    (hA : 0 ≤ A) (hω : 2 < ω)
    (hT : ∀ m : Nat, 1 ≤ m → Tmul m ≤ A * (m : ℝ) ^ ω) :
    ∀ k : Nat, valiantCloseCost Tmul k ≤
      (A / ((2 : ℝ) ^ (ω - 2) - 1)) * ((2 ^ k : Nat) : ℝ) ^ ω := by
  have hpos_pow : 1 < (2 : ℝ) ^ (ω - 2) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  have hden : 0 < (2 : ℝ) ^ (ω - 2) - 1 := sub_pos.mpr hpos_pow
  intro k
  induction k with
  | zero =>
      rw [valiantCloseCost]
      positivity
  | succ k ih =>
      rw [valiantCloseCost]
      have h2k_pos : (1 : Nat) ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hTk := hT (2 ^ k) h2k_pos
      have h4_eq : (4 : ℝ) * (2 : ℝ) ^ (ω - 2) = (2 : ℝ) ^ ω := by
        have h2sq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h2sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      have hpow_succ : ((2 ^ (k + 1) : Nat) : ℝ) ^ ω =
          (2 : ℝ) ^ ω * ((2 ^ k : Nat) : ℝ) ^ ω := by
        rw [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      calc
        4 * valiantCloseCost Tmul k + 4 * Tmul (2 ^ k)
            ≤ 4 * ((A / ((2 : ℝ) ^ (ω - 2) - 1)) * ((2 ^ k : Nat) : ℝ) ^ ω) +
              4 * (A * ((2 ^ k : Nat) : ℝ) ^ ω) := by linarith
        _ = (A / ((2 : ℝ) ^ (ω - 2) - 1)) * (4 * (2 : ℝ) ^ (ω - 2) * ((2 ^ k : Nat) : ℝ) ^ ω) := by
              have hne : (2 : ℝ) ^ (ω - 2) - 1 ≠ 0 := ne_of_gt hden
              field_simp
              ring
        _ = (A / ((2 : ℝ) ^ (ω - 2) - 1)) * ((2 ^ (k + 1) : Nat) : ℝ) ^ ω := by
              rw [h4_eq, ← hpow_succ]

/-- Exact bound on `valiantCompleteCost` when `Tmul m ≤ A · m^ω` with `ω > 2`. -/
theorem valiantCompleteCost_le_rpow (Tmul : Nat → ℝ) (A ω : ℝ)
    (hA : 0 ≤ A) (hω : 2 < ω)
    (hT : ∀ m : Nat, 1 ≤ m → Tmul m ≤ A * (m : ℝ) ^ ω) :
    ∀ k : Nat, valiantCompleteCost Tmul k ≤
      (A / (((2 : ℝ) ^ (ω - 2) - 1) * ((2 : ℝ) ^ ω - 2))) * ((2 ^ k : Nat) : ℝ) ^ ω := by
  have hpos1 : 1 < (2 : ℝ) ^ (ω - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hden1 : 0 < (2 : ℝ) ^ (ω - 2) - 1 := sub_pos.mpr hpos1
  have hpos2 : (2 : ℝ) < (2 : ℝ) ^ ω := by
    nth_rw 1 [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) from (Real.rpow_one 2).symm]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hden2 : 0 < (2 : ℝ) ^ ω - 2 := sub_pos.mpr hpos2
  have hclose := valiantCloseCost_le_rpow Tmul A ω hA hω hT
  intro k
  induction k with
  | zero =>
      rw [valiantCompleteCost]
      positivity
  | succ k ih =>
      rw [valiantCompleteCost]
      have hck := hclose k
      have hpow_succ : ((2 ^ (k + 1) : Nat) : ℝ) ^ ω =
          (2 : ℝ) ^ ω * ((2 ^ k : Nat) : ℝ) ^ ω := by
        rw [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      calc
        2 * valiantCompleteCost Tmul k + valiantCloseCost Tmul k
            ≤ 2 * ((A / (((2 : ℝ) ^ (ω - 2) - 1) * ((2 : ℝ) ^ ω - 2))) * ((2 ^ k : Nat) : ℝ) ^ ω) +
              (A / ((2 : ℝ) ^ (ω - 2) - 1)) * ((2 ^ k : Nat) : ℝ) ^ ω := by linarith
        _ = (A / (((2 : ℝ) ^ (ω - 2) - 1) * ((2 : ℝ) ^ ω - 2))) *
              ((2 : ℝ) ^ ω * ((2 ^ k : Nat) : ℝ) ^ ω) := by
              have hne1 : (2 : ℝ) ^ (ω - 2) - 1 ≠ 0 := ne_of_gt hden1
              have hne2 : (2 : ℝ) ^ ω - 2 ≠ 0 := ne_of_gt hden2
              field_simp
              ring
        _ = (A / (((2 : ℝ) ^ (ω - 2) - 1) * ((2 : ℝ) ^ ω - 2))) *
              ((2 ^ (k + 1) : Nat) : ℝ) ^ ω := by
              rw [← hpow_succ]

/-- Exact `O(n² log n)` bound on `valiantCloseCost` when `Tmul m ≤ A · m²` (`ω = 2`). -/
theorem valiantCloseCost_le_sq_log (Tmul : Nat → ℝ) (A : ℝ)
    (_hA : 0 ≤ A) (hT : ∀ m : Nat, 1 ≤ m → Tmul m ≤ A * ((m : ℝ) ^ 2)) :
    ∀ k : Nat, valiantCloseCost Tmul k ≤ A * (k : ℝ) * ((2 ^ k : Nat) : ℝ) ^ 2 := by
  intro k
  induction k with
  | zero => simp [valiantCloseCost]
  | succ k ih =>
      rw [valiantCloseCost]
      have hTk := hT (2 ^ k) (Nat.one_le_pow k 2 (by decide))
      have hpow : ((2 ^ (k + 1) : Nat) : ℝ) ^ 2 = 4 * ((2 ^ k : Nat) : ℝ) ^ 2 := by
        rw [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        ring
      calc
        4 * valiantCloseCost Tmul k + 4 * Tmul (2 ^ k)
            ≤ 4 * (A * (k : ℝ) * ((2 ^ k : Nat) : ℝ) ^ 2) +
              4 * (A * ((2 ^ k : Nat) : ℝ) ^ 2) := by linarith
        _ = A * ((k + 1 : Nat) : ℝ) * (4 * ((2 ^ k : Nat) : ℝ) ^ 2) := by
              push_cast; ring
        _ = A * ((k + 1 : Nat) : ℝ) * ((2 ^ (k + 1) : Nat) : ℝ) ^ 2 := by
              rw [← hpow]

/-- Exact `O(n² log n)` bound on `valiantCompleteCost` when `Tmul m ≤ A · m²` (`ω = 2`). -/
theorem valiantCompleteCost_le_sq_log (Tmul : Nat → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hT : ∀ m : Nat, 1 ≤ m → Tmul m ≤ A * ((m : ℝ) ^ 2)) :
    ∀ k : Nat, valiantCompleteCost Tmul k ≤ A * (k : ℝ) * ((2 ^ k : Nat) : ℝ) ^ 2 := by
  have hclose := valiantCloseCost_le_sq_log Tmul A hA hT
  intro k
  induction k with
  | zero => simp [valiantCompleteCost]
  | succ k ih =>
      rw [valiantCompleteCost]
      have hck := hclose k
      have hpow : ((2 ^ (k + 1) : Nat) : ℝ) ^ 2 = 4 * ((2 ^ k : Nat) : ℝ) ^ 2 := by
        rw [Nat.pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hnonneg : 0 ≤ A * ((2 ^ k : Nat) : ℝ) ^ 2 := by positivity
      calc
        2 * valiantCompleteCost Tmul k + valiantCloseCost Tmul k
            ≤ 2 * (A * (k : ℝ) * ((2 ^ k : Nat) : ℝ) ^ 2) +
              A * (k : ℝ) * ((2 ^ k : Nat) : ℝ) ^ 2 := by linarith
        _ = 3 * (k : ℝ) * (A * ((2 ^ k : Nat) : ℝ) ^ 2) := by ring
        _ ≤ 4 * ((k : ℝ) + 1) * (A * ((2 ^ k : Nat) : ℝ) ^ 2) := by
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              nlinarith
        _ = A * ((k + 1 : Nat) : ℝ) * ((2 ^ (k + 1) : Nat) : ℝ) ^ 2 := by
              rw [hpow]; push_cast; ring

/-- Constant overhead factor for Valiant (1975) with exponent `ω > 2` including padding. -/
noncomputable def valiant75Const (ω : ℝ) : ℝ :=
  (2 : ℝ) ^ ω / (((2 : ℝ) ^ (ω - 2) - 1) * ((2 : ℝ) ^ ω - 2))

/-- Positivity of `valiant75Const ω` for `2 < ω`. -/
theorem valiant75Const_pos {ω : ℝ} (hω : 2 < ω) : 0 < valiant75Const ω := by
  have hpos1 : 1 < (2 : ℝ) ^ (ω - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hpos2 : (2 : ℝ) < (2 : ℝ) ^ ω := by
    nth_rw 1 [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) from (Real.rpow_one 2).symm]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
  unfold valiant75Const
  positivity

/-- **Subcubic Complexity Theorem for Valiant (1975) (`valiant75_bmm_cost_bound`):**
Given any CNF grammar `G` and any `BMM` algorithm with cost `T_bmm m ≤ C · m^ω`:
1. If `ω > 2` (e.g., Strassen `ω = Real.logb 2 7 < 2.81`), then on every input word of
   length `n`, `valiantCompleteRun` makes at most
   `valiant75Const ω * |G.rhsPairs| * C * (n + 1)^ω` elementary operations (`O(|G| · n^ω)`).
2. If `ω = 2`, `valiantCompleteRun` makes at most
   `4 * |G.rhsPairs| * C * (Nat.log2 (n + 1) + 1) * (n + 1)^2` operations (`O(|G| · n² log n)`). -/
theorem valiant75_bmm_cost_bound {Alpha V : Type} [Fintype V] [DecidableEq V]
    (G : CNFGrammar Alpha V) (T_bmm : Nat → ℝ) (C ω : ℝ) (hC : 0 ≤ C)
    (hBMM : ∀ m : Nat, 1 ≤ m → T_bmm m ≤ C * (m : ℝ) ^ ω) :
    (2 < ω → ∀ n : Nat,
      (valiantCompleteRun G T_bmm (valiantPow2Exp n)
        (padMat (le_pow_valiantPow2Exp n) (NTMat.empty (n + 1) V))).2 ≤
      valiant75Const ω * (bmmQueriesPerMatMul G : ℝ) * C * ((n + 1 : Nat) : ℝ) ^ ω) ∧
    (ω = 2 → ∀ n : Nat,
      (valiantCompleteRun G T_bmm (valiantPow2Exp n)
        (padMat (le_pow_valiantPow2Exp n) (NTMat.empty (n + 1) V))).2 ≤
      4 * (bmmQueriesPerMatMul G : ℝ) * C *
        ((Nat.log2 (n + 1) + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) ^ 2) := by
  have hr_nonneg : 0 ≤ (bmmQueriesPerMatMul G : ℝ) := Nat.cast_nonneg _
  have hTmul : ∀ m : Nat, 1 ≤ m →
      (bmmQueriesPerMatMul G : ℝ) * T_bmm m ≤
        ((bmmQueriesPerMatMul G : ℝ) * C) * (m : ℝ) ^ ω := fun m hm => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBMM m hm) hr_nonneg
  constructor
  · intro hω n
    rw [(valiantCompleteRun_spec G T_bmm _ _).2]
    have hcomp := valiantCompleteCost_le_rpow
      (fun m => (bmmQueriesPerMatMul G : ℝ) * T_bmm m)
      ((bmmQueriesPerMatMul G : ℝ) * C) ω (mul_nonneg hr_nonneg hC) hω hTmul
      (valiantPow2Exp n)
    have hpow_le_nat : 2 ^ valiantPow2Exp n ≤ 2 * (n + 1) := pow_valiantPow2Exp_le n
    have hpow_le : ((2 ^ valiantPow2Exp n : Nat) : ℝ) ≤ (2 : ℝ) * ((n + 1 : Nat) : ℝ) := by
      exact_mod_cast hpow_le_nat
    have hrpow_le : ((2 ^ valiantPow2Exp n : Nat) : ℝ) ^ ω ≤
        ((2 : ℝ) * ((n + 1 : Nat) : ℝ)) ^ ω :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hpow_le (by linarith)
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hrpow_le
    have hcoeff : 0 ≤ ((bmmQueriesPerMatMul G : ℝ) * C) /
        (((2 : ℝ) ^ (ω - 2) - 1) * ((2 : ℝ) ^ ω - 2)) := by
      have hpos1 : 1 < (2 : ℝ) ^ (ω - 2) := Real.one_lt_rpow (by norm_num) (by linarith)
      have hpos2 : (2 : ℝ) < (2 : ℝ) ^ ω := by
        nth_rw 1 [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) from (Real.rpow_one 2).symm]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
      have : 0 < ((2 : ℝ) ^ (ω - 2) - 1) * ((2 : ℝ) ^ ω - 2) :=
        mul_pos (sub_pos.mpr hpos1) (sub_pos.mpr hpos2)
      exact div_nonneg (mul_nonneg hr_nonneg hC) (le_of_lt this)
    refine le_trans hcomp (le_trans (mul_le_mul_of_nonneg_left hrpow_le hcoeff) ?_)
    unfold valiant75Const
    ring_nf
    exact le_refl _
  · intro hω2 n
    subst hω2
    rw [(valiantCompleteRun_spec G T_bmm _ _).2]
    have hTmul2 : ∀ m : Nat, 1 ≤ m →
        (bmmQueriesPerMatMul G : ℝ) * T_bmm m ≤
          ((bmmQueriesPerMatMul G : ℝ) * C) * ((m : ℝ) ^ 2) := by
      intro m hm
      simpa only [Real.rpow_two] using hTmul m hm
    have hcomp := valiantCompleteCost_le_sq_log
      (fun m => (bmmQueriesPerMatMul G : ℝ) * T_bmm m)
      ((bmmQueriesPerMatMul G : ℝ) * C) (mul_nonneg hr_nonneg hC) hTmul2 (valiantPow2Exp n)
    have hpow_le : ((2 ^ valiantPow2Exp n : Nat) : ℝ) ≤ 2 * ((n + 1 : Nat) : ℝ) := by
      exact_mod_cast pow_valiantPow2Exp_le n
    have hsq_le : ((2 ^ valiantPow2Exp n : Nat) : ℝ) ^ 2 ≤
        4 * ((n + 1 : Nat) : ℝ) ^ 2 := by
      have : (2 * ((n + 1 : Nat) : ℝ)) ^ 2 = 4 * ((n + 1 : Nat) : ℝ) ^ 2 := by ring
      rw [← this]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hpow_le 2
    have hlog_le : (valiantPow2Exp n : ℝ) ≤ ((Nat.log2 (n + 1) + 1 : Nat) : ℝ) := by
      exact_mod_cast valiantPow2Exp_le_log2 n
    refine le_trans hcomp ?_
    calc
      (bmmQueriesPerMatMul G : ℝ) * C * (valiantPow2Exp n : ℝ) *
          ((2 ^ valiantPow2Exp n : Nat) : ℝ) ^ 2
          ≤ (bmmQueriesPerMatMul G : ℝ) * C * ((Nat.log2 (n + 1) + 1 : Nat) : ℝ) *
              (4 * ((n + 1 : Nat) : ℝ) ^ 2) := by
            have hc0 : 0 ≤ (bmmQueriesPerMatMul G : ℝ) * C := mul_nonneg hr_nonneg hC
            have h1 := mul_le_mul_of_nonneg_left hlog_le hc0
            have h2 := mul_le_mul h1 hsq_le (sq_nonneg _) (mul_nonneg hc0 (Nat.cast_nonneg _))
            exact h2
      _ = 4 * (bmmQueriesPerMatMul G : ℝ) * C *
            ((Nat.log2 (n + 1) + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) ^ 2 := by ring

/-- Explicit Strassen exponent bound `Real.logb 2 7 < 2.81` (`2 < Real.logb 2 7 < 3`). -/
theorem strassen_exponent_bounds :
    (2 : ℝ) < Real.logb 2 7 ∧ Real.logb 2 7 < (2.81 : ℝ) ∧ Real.logb 2 7 < (3 : ℝ) := by
  have h1 : (2 : ℝ) < Real.logb 2 7 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have h2 : Real.logb 2 7 < (2.81 : ℝ) := by
    have hlt59 : Real.logb 2 7 < (59 : ℝ) / 21 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      have hnat : (7 : Nat) ^ 21 < 2 ^ 59 := by decide
      have hpow : (7 : ℝ) ^ (21 : Nat) < ((2 : ℝ) ^ ((59 : ℝ) / 21)) ^ (21 : Nat) := by
        have hr : ((2 : ℝ) ^ ((59 : ℝ) / 21)) ^ (21 : Nat) = (2 : ℝ) ^ (59 : Nat) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hr]
        exact_mod_cast hnat
      by_contra hle
      push Not at hle
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((59 : ℝ) / 21)) hle 21
      linarith
    linarith
  exact ⟨h1, h2, lt_trans h2 (by norm_num)⟩

/-- Whenever `2 < ω < 3`, Valiant's `O(|G| · n^ω)` bound strictly beats `n^3` for sufficiently
large input lengths `n`. -/
theorem valiant75_beats_cubic (K ω : ℝ) (hK : 0 ≤ K) (hω2 : 2 < ω) (hω3 : ω < 3) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      K * ((n + 1 : Nat) : ℝ) ^ ω < ((n + 1 : Nat) : ℝ) ^ (3 : Nat) := by
  have hgap : 0 < 3 - ω := sub_pos.mpr hω3
  obtain ⟨M, hM⟩ := exists_nat_gt ((K + 1) ^ (1 / (3 - ω)))
  refine ⟨M, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by positivity
  have hKlt : K + 1 < ((n + 1 : Nat) : ℝ) ^ (3 - ω) := by
    have hlt : ((K + 1) ^ (1 / (3 - ω))) < ((n + 1 : Nat) : ℝ) := by
      have : (M : ℝ) ≤ ((n + 1 : Nat) : ℝ) := by
        exact_mod_cast (by omega : M ≤ n + 1)
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hlt hgap
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hne : 3 - ω ≠ 0 := ne_of_gt hgap
    rw [one_div_mul_cancel hne, Real.rpow_one] at hpow
    exact hpow
  have hKlt' : K < ((n + 1 : Nat) : ℝ) ^ (3 - ω) := by linarith
  have hmul := mul_lt_mul_of_pos_right hKlt' (Real.rpow_pos_of_pos hn_pos ω)
  have hsum : (3 - ω) + ω = (3 : ℝ) := by ring
  rw [← Real.rpow_add hn_pos, hsum] at hmul
  simpa [Real.rpow_natCast] using hmul

end CostBounds

end PNP.Val75SubcubicDivideConquerCore
