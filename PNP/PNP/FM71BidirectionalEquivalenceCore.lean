/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FM71BoolMatrixAndClosureCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fischer–Meyer (`1971`) Bidirectional Equivalence `BMM ≡ TC`

This module formalizes both directions of the bidirectional complexity reduction between
**Boolean Matrix Multiplication (`BMM`)** and **Directed Graph Transitive Closure (`TC`)** from
Michael J. Fischer and Albert R. Meyer, *"Boolean matrix multiplication and transitive closure"*,
*12th Annual Symposium on Switching and Automata Theory (SWAT 1971)*, pp. 129–131
(`doi:10.1109/swat.1971.4`):

1. **Direction 1 — `BMM ≤ TC` (`fm71_bmm_reduces_to_tc`):**
   - Constructs Fischer–Meyer's `3n × 3n` strictly upper-triangular block matrix
     `fm71BmmToTcMat A B = [[0, A, 0], [0, 0, B], [0, 0, 0]]`.
   - Proves nilpotency at cube (`bmmPow (fm71BmmToTcMat A B) 3 = 0`), the exact closed form
     `bmmStar (fm71BmmToTcMat A B) = [[I, A, A ⊗ B], [0, I, B], [0, 0, I]]`, and extraction
     of `A ⊗ B` from the top-right `n × n` block (`fm71_bmm_reduces_to_tc`) as well as from
     strict transitive closure `bmmPlus` (`fm71_bmm_reduces_to_strict_tc`).
   - Proves the companion reductions to **Boolean Matrix Squaring** (`[[0, A], [B, 0]]²`),
     **Symmetric Matrix Squaring** (`[[0, Aᵀ, B], [A, 0, 0], [Bᵀ, 0, 0]]²`), and **Directed
     Triangle Detection** (`hasTriangle G ↔ ∃ i j, (G ⊗ G) i j ∧ G j i`).
2. **Direction 2 — `TC ≤ BMM` (`fm71StarRec`, `fm71StarGeneral`, `fm71_tc_reduces_to_bmm`):**
   - Constructive divide-and-conquer algorithm `fm71StarRec k : BoolMat (2^k) → BoolMat (2^k)`
     implementing `fm71_block_star_identity` with exactly `2` recursive half-size `TC` calls,
     `6` half-size `BMM` calls (reusing `C ⊗ A*` and `A* ⊗ B ⊗ E`), and `2` half-size `bmmOr`
     calls.
   - Unconditional correctness `fm71StarRec_eq_bmmStar` for all `k : ℕ`, extended to arbitrary
     dimension `n : ℕ` via power-of-two padding (`fm71StarGeneral_eq_bmmStar`, padded dimension
     `2 ^ Nat.clog 2 n < 2 * n` for `n ≥ 1`).
3. **Exact Master-Theorem Cost Bounds (`fm71TcCost`, `fm71_tc_cost_bound_*`):**
   - Exact Boolean-OR work identity `fm71TcOrWork k = (2 ^ k) ^ 2` (zero logarithmic overhead).
   - Closed-form BMM work sum `fm71TcBmmWork M k = 6 * ∑ j < k, 2^(k - 1 - j) * M(2^j)`.
   - Super-linear regularity bound in `ℚ`: whenever `c > 2` and `c * M(2^j) ≤ M(2^(j+1))`,
     `fm71TcBmmWork M k ≤ (6 / (c - 2)) * M(2^k)` (`fm71_tc_cost_bound_rat`).
   - Super-quadratic bound in `ℕ`: whenever `4 * M(2^j) ≤ M(2^(j+1))`,
     `fm71TcCost M (fun m => m^2) k ≤ 3 * M(2^k) + (2^k)^2` (`fm71_tc_cost_bound_quad`).
   - Linear-regularity fallback `c = 2`: `fm71TcBmmWork M k ≤ 3 * k * M(2^k)`
     (`fm71_tc_cost_bound_c2`).
   - Rational-exponent `O(n^{p/q})` preservation in pure `ℕ` for every `p / q ≥ 2`
     (`fm71_tc_cost_poly_exp`).
-/

namespace PNP.FM71

/-! ## Section 1: Dimension Casting for Boolean Matrices -/

/-- Reindex a square Boolean matrix along a dimension equality `m = n`. -/
def castBoolMat {m n : ℕ} (h : m = n) (A : BoolMat m) : BoolMat n :=
  fun i j => A (i.cast h.symm) (j.cast h.symm)

/-- Casting along `rfl` is the identity. -/
@[simp] theorem castBoolMat_refl {n : ℕ} (A : BoolMat n) : castBoolMat rfl A = A := rfl

/-- Composing two dimension casts. -/
@[simp] theorem castBoolMat_trans {m n k : ℕ} (h1 : m = n) (h2 : n = k) (A : BoolMat m) :
    castBoolMat h2 (castBoolMat h1 A) = castBoolMat (h1.trans h2) A := by
  subst h1; subst h2; rfl

/-- Casting preserves `bmmZero`. -/
@[simp] theorem castBoolMat_zero {m n : ℕ} (h : m = n) :
    castBoolMat h (bmmZero m m) = bmmZero n n := by
  subst h; rfl

/-- Casting preserves `bmmId`. -/
@[simp] theorem castBoolMat_id {m n : ℕ} (h : m = n) :
    castBoolMat h (bmmId m) = bmmId n := by
  subst h; rfl

/-- Casting preserves `bmmOr`. -/
@[simp] theorem castBoolMat_or {m n : ℕ} (h : m = n) (A B : BoolMat m) :
    castBoolMat h (bmmOr A B) = bmmOr (castBoolMat h A) (castBoolMat h B) := by
  subst h; rfl

/-- Casting preserves `bmmMul`. -/
@[simp] theorem castBoolMat_mul {m n : ℕ} (h : m = n) (A B : BoolMat m) :
    castBoolMat h (bmmMul A B) = bmmMul (castBoolMat h A) (castBoolMat h B) := by
  subst h; rfl

/-- Casting preserves `bmmPow`. -/
@[simp] theorem castBoolMat_pow {m n : ℕ} (h : m = n) (A : BoolMat m) (t : ℕ) :
    castBoolMat h (bmmPow A t) = bmmPow (castBoolMat h A) t := by
  subst h; rfl

/-- Casting preserves `bmmStar`. -/
@[simp] theorem castBoolMat_star {m n : ℕ} (h : m = n) (A : BoolMat m) :
    castBoolMat h (bmmStar A) = bmmStar (castBoolMat h A) := by
  subst h; rfl

/-! ## Section 2: `3 × 3` Block Matrices and Direction 1 (`BMM ≤ TC`) -/

/-- Horizontal concatenation `[A | B]` of an `m × k₁` and an `m × k₂` Boolean matrix. -/
def horizCat {m k₁ k₂ : ℕ} (A : BoolRect m k₁) (B : BoolRect m k₂) : BoolRect m (k₁ + k₂) :=
  fun i j => Fin.addCases (fun j₁ => A i j₁) (fun j₂ => B i j₂) j

/-- Vertical concatenation `[A; B]` of an `m₁ × k` and an `m₂ × k` Boolean matrix. -/
def vertCat {m₁ m₂ k : ℕ} (A : BoolRect m₁ k) (B : BoolRect m₂ k) : BoolRect (m₁ + m₂) k :=
  fun i j => Fin.addCases (fun i₁ => A i₁ j) (fun i₂ => B i₂ j) i

/-- Construct a `3n × 3n` Boolean matrix (dimension `n + (n + n)`) from nine `n × n` blocks. -/
def block3x3 {n : ℕ}
    (M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ : BoolMat n) : BoolMat (n + (n + n)) :=
  block2x2 M₁₁ (horizCat M₁₂ M₁₃) (vertCat M₂₁ M₃₁) (block2x2 M₂₂ M₂₃ M₃₂ M₃₃)

/-- Extract the top-right `(1, 3)` `n × n` block of a `(n + (n + n)) × (n + (n + n))` matrix. -/
def block3x3_13 {n : ℕ} (M : BoolMat (n + (n + n))) : BoolMat n :=
  fun i j => topRight M i (Fin.natAdd n j)

/-- Extract the middle-right `(2, 3)` `n × n` block of a `(n + (n + n)) × (n + (n + n))` matrix. -/
def block3x3_23 {n : ℕ} (M : BoolMat (n + (n + n))) : BoolMat n :=
  topRight (botRight M)

/-- Extraction of the `(1, 3)` block from `block3x3`. -/
@[simp] theorem block3x3_13_mk {n : ℕ}
    (M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ : BoolMat n) :
    block3x3_13 (block3x3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃) = M₁₃ := by
  funext i j
  dsimp only [block3x3_13, block3x3]
  rw [topRight_block2x2]
  exact Fin.addCases_right j

/-- Extraction of the `(2, 3)` block from `block3x3`. -/
@[simp] theorem block3x3_23_mk {n : ℕ}
    (M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ : BoolMat n) :
    block3x3_23 (block3x3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃) = M₂₃ := by
  simp [block3x3_23, block3x3]

/-- Fischer–Meyer's `3n × 3n` strictly upper-triangular block matrix
`M(A, B) = [[0, A, 0], [0, 0, B], [0, 0, 0]]`. -/
def fm71BmmToTcMat {n : ℕ} (A B : BoolMat n) : BoolMat (n + (n + n)) :=
  block3x3
    (bmmZero n n) A (bmmZero n n)
    (bmmZero n n) (bmmZero n n) B
    (bmmZero n n) (bmmZero n n) (bmmZero n n)

/-- Product of a row block `[A | B]` with a `2 × 2` block matrix. -/
private theorem horizCat_mul_block2x2 {m k₁ k₂ : ℕ}
    (A : BoolRect m k₁) (B : BoolRect m k₂)
    (X : BoolMat k₁) (Y : BoolRect k₁ k₂) (Z : BoolRect k₂ k₁) (W : BoolMat k₂) :
    bmmMul (horizCat A B) (block2x2 X Y Z W) =
      horizCat (bmmOr (bmmMul A X) (bmmMul B Z)) (bmmOr (bmmMul A Y) (bmmMul B W)) := by
  apply boolRect_ext_iff
  intro i j
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp only [bmmMul_iff, horizCat, Fin.addCases_left, bmmOr_apply, Bool.or_eq_true]
    constructor
    · rintro ⟨t, h1, h2⟩
      revert h1 h2
      refine Fin.addCases (fun t₁ h1 h2 => ?_) (fun t₂ h1 h2 => ?_) t
      · exact Or.inl ⟨t₁, by simpa using h1, by simpa [block2x2] using h2⟩
      · exact Or.inr ⟨t₂, by simpa using h1, by simpa [block2x2] using h2⟩
    · rintro (⟨t₁, h1, h2⟩ | ⟨t₂, h1, h2⟩)
      · exact ⟨Fin.castAdd k₂ t₁, by simpa using h1, by simpa [block2x2] using h2⟩
      · exact ⟨Fin.natAdd k₁ t₂, by simpa using h1, by simpa [block2x2] using h2⟩
  · simp only [bmmMul_iff, horizCat, Fin.addCases_right, bmmOr_apply, Bool.or_eq_true]
    constructor
    · rintro ⟨t, h1, h2⟩
      revert h1 h2
      refine Fin.addCases (fun t₁ h1 h2 => ?_) (fun t₂ h1 h2 => ?_) t
      · exact Or.inl ⟨t₁, by simpa using h1, by simpa [block2x2] using h2⟩
      · exact Or.inr ⟨t₂, by simpa using h1, by simpa [block2x2] using h2⟩
    · rintro (⟨t₁, h1, h2⟩ | ⟨t₂, h1, h2⟩)
      · exact ⟨Fin.castAdd k₂ t₁, by simpa using h1, by simpa [block2x2] using h2⟩
      · exact ⟨Fin.natAdd k₁ t₂, by simpa using h1, by simpa [block2x2] using h2⟩

/-- Product of a `2 × 2` block matrix with a column block `[A; B]`. -/
private theorem block2x2_mul_vertCat {m₁ m₂ k : ℕ}
    (X : BoolMat m₁) (Y : BoolRect m₁ m₂) (Z : BoolRect m₂ m₁) (W : BoolMat m₂)
    (A : BoolRect m₁ k) (B : BoolRect m₂ k) :
    bmmMul (block2x2 X Y Z W) (vertCat A B) =
      vertCat (bmmOr (bmmMul X A) (bmmMul Y B)) (bmmOr (bmmMul Z A) (bmmMul W B)) := by
  apply boolRect_ext_iff
  intro i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp only [bmmMul_iff, vertCat, Fin.addCases_left, bmmOr_apply, Bool.or_eq_true]
    constructor
    · rintro ⟨t, h1, h2⟩
      revert h1 h2
      refine Fin.addCases (fun t₁ h1 h2 => ?_) (fun t₂ h1 h2 => ?_) t
      · exact Or.inl ⟨t₁, by simpa [block2x2] using h1, by simpa using h2⟩
      · exact Or.inr ⟨t₂, by simpa [block2x2] using h1, by simpa using h2⟩
    · rintro (⟨t₁, h1, h2⟩ | ⟨t₂, h1, h2⟩)
      · exact ⟨Fin.castAdd m₂ t₁, by simpa [block2x2] using h1, by simpa using h2⟩
      · exact ⟨Fin.natAdd m₁ t₂, by simpa [block2x2] using h1, by simpa using h2⟩
  · simp only [bmmMul_iff, vertCat, Fin.addCases_right, bmmOr_apply, Bool.or_eq_true]
    constructor
    · rintro ⟨t, h1, h2⟩
      revert h1 h2
      refine Fin.addCases (fun t₁ h1 h2 => ?_) (fun t₂ h1 h2 => ?_) t
      · exact Or.inl ⟨t₁, by simpa [block2x2] using h1, by simpa using h2⟩
      · exact Or.inr ⟨t₂, by simpa [block2x2] using h1, by simpa using h2⟩
    · rintro (⟨t₁, h1, h2⟩ | ⟨t₂, h1, h2⟩)
      · exact ⟨Fin.castAdd m₂ t₁, by simpa [block2x2] using h1, by simpa using h2⟩
      · exact ⟨Fin.natAdd m₁ t₂, by simpa [block2x2] using h1, by simpa using h2⟩

/-- Product of a column block `[A; B]` with a row block `[C | D]`. -/
private theorem vertCat_mul_horizCat {m₁ m₂ p : ℕ}
    (A : BoolRect m₁ p) (B : BoolRect m₂ p)
    (C : BoolRect p m₁) (D : BoolRect p m₂) :
    bmmMul (vertCat A B) (horizCat C D) =
      block2x2 (bmmMul A C) (bmmMul A D) (bmmMul B C) (bmmMul B D) := by
  apply boolRect_ext_iff
  intro i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [bmmMul_iff, vertCat, horizCat, block2x2]

/-- Horizontal concatenation of two zero blocks is the zero block. -/
private theorem horizCat_zero (m k₁ k₂ : ℕ) :
    horizCat (bmmZero m k₁) (bmmZero m k₂) = bmmZero m (k₁ + k₂) := by
  funext i j
  refine Fin.addCases (fun _ => by simp [horizCat]) (fun _ => by simp [horizCat]) j

/-- Vertical concatenation of two zero blocks is the zero block. -/
private theorem vertCat_zero (m₁ m₂ k : ℕ) :
    vertCat (bmmZero m₁ k) (bmmZero m₂ k) = bmmZero (m₁ + m₂) k := by
  funext i j
  refine Fin.addCases (fun _ => by simp [vertCat]) (fun _ => by simp [vertCat]) i

/-- Entrywise `bmmOr` on `horizCat`. -/
private theorem horizCat_or {m k₁ k₂ : ℕ}
    (A₁ A₂ : BoolRect m k₁) (B₁ B₂ : BoolRect m k₂) :
    bmmOr (horizCat A₁ B₁) (horizCat A₂ B₂) = horizCat (bmmOr A₁ A₂) (bmmOr B₁ B₂) := by
  funext i j
  refine Fin.addCases (fun _ => by simp [horizCat]) (fun _ => by simp [horizCat]) j

/-- Entrywise `bmmOr` on `vertCat`. -/
private theorem vertCat_or {m₁ m₂ k : ℕ}
    (A₁ A₂ : BoolRect m₁ k) (B₁ B₂ : BoolRect m₂ k) :
    bmmOr (vertCat A₁ B₁) (vertCat A₂ B₂) = vertCat (bmmOr A₁ A₂) (bmmOr B₁ B₂) := by
  funext i j
  refine Fin.addCases (fun _ => by simp [vertCat]) (fun _ => by simp [vertCat]) i

/-- Transpose of `horizCat` is `vertCat` of transposes. -/
private theorem bmmTranspose_horizCat {m k₁ k₂ : ℕ} (A : BoolRect m k₁) (B : BoolRect m k₂) :
    bmmTranspose (horizCat A B) = vertCat (bmmTranspose A) (bmmTranspose B) := by
  funext i j
  refine Fin.addCases (fun _ => by simp [horizCat, vertCat]) (fun _ => by simp [horizCat, vertCat]) i

/-- Transpose of `vertCat` is `horizCat` of transposes. -/
private theorem bmmTranspose_vertCat {m₁ m₂ k : ℕ} (A : BoolRect m₁ k) (B : BoolRect m₂ k) :
    bmmTranspose (vertCat A B) = horizCat (bmmTranspose A) (bmmTranspose B) := by
  funext i j
  refine Fin.addCases (fun _ => by simp [horizCat, vertCat]) (fun _ => by simp [horizCat, vertCat]) j

/-- Exact square of Fischer–Meyer's `3n × 3n` matrix:
`M(A, B)² = [[0, 0, A ⊗ B], [0, 0, 0], [0, 0, 0]]`. -/
theorem fm71BmmToTcMat_sq {n : ℕ} (A B : BoolMat n) :
    bmmPow (fm71BmmToTcMat A B) 2 =
      block3x3
        (bmmZero n n) (bmmZero n n) (bmmMul A B)
        (bmmZero n n) (bmmZero n n) (bmmZero n n)
        (bmmZero n n) (bmmZero n n) (bmmZero n n) := by
  simp only [bmmPow, bmmMul_id_right, fm71BmmToTcMat, block3x3, vertCat_zero]
  rw [block2x2_mul]
  simp only [bmmMul_zero_left, bmmMul_zero_right, bmmOr_zero_left, bmmOr_zero_right,
    horizCat_mul_block2x2, block2x2_mul, block2x2_zero]

/-- Exact cube of Fischer–Meyer's `3n × 3n` matrix vanishes identically: `M(A, B)³ = 0`. -/
theorem fm71BmmToTcMat_cube {n : ℕ} (A B : BoolMat n) :
    bmmPow (fm71BmmToTcMat A B) 3 = bmmZero (n + (n + n)) (n + (n + n)) := by
  have h3 : bmmPow (fm71BmmToTcMat A B) 3 =
      bmmMul (fm71BmmToTcMat A B) (bmmPow (fm71BmmToTcMat A B) 2) := rfl
  rw [h3, fm71BmmToTcMat_sq]
  simp only [fm71BmmToTcMat, block3x3, vertCat_zero]
  rw [block2x2_mul]
  simp only [bmmMul_zero_left, bmmMul_zero_right, bmmOr_zero_right, block2x2_zero]

/-- Every power `t ≥ 3` of `fm71BmmToTcMat A B` is zero. -/
theorem fm71BmmToTcMat_pow_ge3 {n : ℕ} (A B : BoolMat n) {t : ℕ} (ht : 3 ≤ t) :
    bmmPow (fm71BmmToTcMat A B) t = bmmZero (n + (n + n)) (n + (n + n)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [bmmPow_add, fm71BmmToTcMat_cube, bmmMul_zero_left]

/-- Exact reflexive-transitive closure of Fischer–Meyer's `3n × 3n` matrix:
`M(A, B)* = [[I, A, A ⊗ B], [0, I, B], [0, 0, I]]`. -/
theorem fm71BmmToTcMat_star {n : ℕ} (A B : BoolMat n) :
    bmmStar (fm71BmmToTcMat A B) =
      block3x3
        (bmmId n) A (bmmMul A B)
        (bmmZero n n) (bmmId n) B
        (bmmZero n n) (bmmZero n n) (bmmId n) := by
  have hstar_eq : bmmStar (fm71BmmToTcMat A B) =
      bmmOr (bmmOr (bmmId (n + (n + n))) (fm71BmmToTcMat A B))
        (bmmPow (fm71BmmToTcMat A B) 2) := by
    apply bmmLe_antisymm
    · intro i j h
      rw [bmmStar_iff_exists_pow] at h
      rcases h with ⟨t, ht⟩
      match t with
      | 0 => exact bmmLe_or_left _ _ i j (bmmLe_or_left _ _ i j ht)
      | 1 =>
        rw [bmmPow_one] at ht
        exact bmmLe_or_left _ _ i j (bmmLe_or_right _ _ i j ht)
      | 2 => exact bmmLe_or_right _ _ i j ht
      | t + 3 =>
        rw [fm71BmmToTcMat_pow_ge3 A B (by omega)] at ht
        simp at ht
    · refine bmmOr_le (bmmOr_le (bmmId_le_bmmStar _) (bmmSelf_le_bmmStar _))
        (bmmPow_le_bmmStar _ 2)
  rw [hstar_eq, fm71BmmToTcMat_sq]
  simp only [fm71BmmToTcMat, block3x3]
  rw [← block2x2_id n (n + n), ← block2x2_id n n, ← horizCat_zero n n n, ← vertCat_zero n n n]
  rw [block2x2_or, block2x2_or, block2x2_or, block2x2_or]
  simp only [horizCat_or, vertCat_or, bmmOr_zero_left, bmmOr_zero_right]

/-- **Direction 1 (`fm71_bmm_reduces_to_tc`):**
The top-right `n × n` block of `(fm71BmmToTcMat A B)*` equals `A ⊗ B` identically. -/
theorem fm71_bmm_reduces_to_tc {n : ℕ} (A B : BoolMat n) :
    block3x3_13 (bmmStar (fm71BmmToTcMat A B)) = bmmMul A B := by
  rw [fm71BmmToTcMat_star, block3x3_13_mk]

/-- Strict transitive closure variant: the top-right `n × n` block of `(fm71BmmToTcMat A B)⁺`
also equals `A ⊗ B` identically. -/
theorem fm71_bmm_reduces_to_strict_tc {n : ℕ} (A B : BoolMat n) :
    block3x3_13 (bmmPlus (fm71BmmToTcMat A B)) = bmmMul A B := by
  have hplus : bmmPlus (fm71BmmToTcMat A B) =
      block3x3
        (bmmZero n n) A (bmmMul A B)
        (bmmZero n n) (bmmZero n n) B
        (bmmZero n n) (bmmZero n n) (bmmZero n n) := by
    rw [bmmPlus, fm71BmmToTcMat_star]
    simp only [fm71BmmToTcMat, block3x3, vertCat_zero]
    rw [block2x2_mul]
    simp only [bmmMul_zero_left, bmmMul_zero_right, bmmOr_zero_left, bmmOr_zero_right,
      horizCat_mul_block2x2, block2x2_mul, bmmMul_id_right]
  rw [hplus, block3x3_13_mk]

/-- `2n × 2n` bipartite block matrix `[[0, A], [B, 0]]` reducing general `BMM` to squaring. -/
def fm71BmmToSquareMat {n : ℕ} (A B : BoolMat n) : BoolMat (n + n) :=
  block2x2 (bmmZero n n) A B (bmmZero n n)

/-- Exact square identity: `[[0, A], [B, 0]]² = [[A ⊗ B, 0], [0, B ⊗ A]]`. -/
theorem fm71BmmToSquareMat_sq {n : ℕ} (A B : BoolMat n) :
    bmmPow (fm71BmmToSquareMat A B) 2 =
      block2x2 (bmmMul A B) (bmmZero n n) (bmmZero n n) (bmmMul B A) := by
  simp only [bmmPow, bmmMul_id_right, fm71BmmToSquareMat]
  rw [block2x2_mul]
  simp only [bmmMul_zero_left, bmmMul_zero_right, bmmOr_zero_left, bmmOr_zero_right]

/-- General `BMM` reduces to a single `2n × 2n` Boolean matrix squaring. -/
theorem fm71_bmm_reduces_to_square {n : ℕ} (A B : BoolMat n) :
    topLeft (bmmPow (fm71BmmToSquareMat A B) 2) = bmmMul A B := by
  rw [fm71BmmToSquareMat_sq, topLeft_block2x2]

/-- Symmetric `3n × 3n` block matrix `[[0, Aᵀ, B], [A, 0, 0], [Bᵀ, 0, 0]]` reducing general
`BMM(A, B)` to symmetric Boolean matrix squaring. -/
def fm71SymMat {n : ℕ} (A B : BoolMat n) : BoolMat (n + (n + n)) :=
  block3x3
    (bmmZero n n) (bmmTranspose A) B
    A (bmmZero n n) (bmmZero n n)
    (bmmTranspose B) (bmmZero n n) (bmmZero n n)

/-- `fm71SymMat A B` is strictly symmetric (`Uᵀ = U`). -/
theorem fm71SymMat_symmetric {n : ℕ} (A B : BoolMat n) :
    bmmTranspose (fm71SymMat A B) = fm71SymMat A B := by
  simp only [fm71SymMat, block3x3]
  rw [block2x2_transpose, bmmTranspose_horizCat, bmmTranspose_vertCat, block2x2_transpose]
  simp only [bmmTranspose_zero, bmmTranspose_transpose]

/-- General `BMM(A, B)` reduces to squaring the symmetric `3n × 3n` matrix `fm71SymMat A B`:
the `(2, 3)` block of `(fm71SymMat A B)²` equals `A ⊗ B`. -/
theorem fm71_bmm_reduces_to_sym_square {n : ℕ} (A B : BoolMat n) :
    block3x3_23 (bmmPow (fm71SymMat A B) 2) = bmmMul A B := by
  have hsq : bmmPow (fm71SymMat A B) 2 =
      bmmMul (fm71SymMat A B) (fm71SymMat A B) := by
    simp [bmmPow]
  rw [hsq]
  simp only [fm71SymMat, block3x3, block3x3_23]
  rw [block2x2_mul, botRight_block2x2, vertCat_mul_horizCat]
  simp only [block2x2_zero, bmmMul_zero_left, bmmOr_zero_right, topRight_block2x2]

/-- Directed 3-cycle (triangle) predicate in the graph with adjacency matrix `G`. -/
def hasTriangle {n : ℕ} (G : BoolMat n) : Prop :=
  ∃ i j k : Fin n, G i j = true ∧ G j k = true ∧ G k i = true

/-- Directed triangle detection reduces to one Boolean matrix squaring `G ⊗ G`. -/
theorem fm71_triangle_iff_bmm {n : ℕ} (G : BoolMat n) :
    hasTriangle G ↔ ∃ i k : Fin n, bmmMul G G i k = true ∧ G k i = true := by
  constructor
  · rintro ⟨i, j, k, h1, h2, h3⟩
    exact ⟨i, k, (bmmMul_iff G G i k).mpr ⟨j, h1, h2⟩, h3⟩
  · rintro ⟨i, k, h12, h3⟩
    rcases (bmmMul_iff G G i k).mp h12 with ⟨j, h1, h2⟩
    exact ⟨i, j, k, h1, h2, h3⟩

/-- Directed triangle detection is equivalent to a `true` diagonal entry of `G³`. -/
theorem fm71_triangle_iff_cube_diag {n : ℕ} (G : BoolMat n) :
    hasTriangle G ↔ ∃ i : Fin n, bmmPow G 3 i i = true := by
  rw [fm71_triangle_iff_bmm]
  have h3 : bmmPow G 3 = bmmMul (bmmMul G G) G := by
    simp only [bmmPow, bmmMul_id_right, bmmMul_assoc]
  rw [h3]
  constructor
  · rintro ⟨i, k, h12, h3⟩
    exact ⟨i, (bmmMul_iff _ _ i i).mpr ⟨k, h12, h3⟩⟩
  · rintro ⟨i, hi⟩
    rcases (bmmMul_iff _ _ i i).mp hi with ⟨k, h12, h3⟩
    exact ⟨i, k, h12, h3⟩

/-- Directed triangle detection via one `3n × 3n` transitive-closure call. -/
theorem fm71_triangle_via_tc {n : ℕ} (G : BoolMat n) :
    hasTriangle G ↔
      ∃ i k : Fin n, block3x3_13 (bmmStar (fm71BmmToTcMat G G)) i k = true ∧ G k i = true := by
  rw [fm71_bmm_reduces_to_tc, fm71_triangle_iff_bmm]

/-- Cost model for reducing `n × n` `BMM` to `3n × 3n` `TC`: one `TC(3n)` call plus
`9n²` writes to assemble `M(A, B)` and `n²` reads to extract the `(1, 3)` block. -/
def fm71BmmFromTcCost (tcCost : ℕ → ℕ) (n : ℕ) : ℕ :=
  tcCost (3 * n) + 10 * n ^ 2

/-- Dimension identity connecting `fm71BmmToTcMat` (`n + (n + n)`) with `3 * n`. -/
theorem fm71_three_mul_dim (n : ℕ) : n + (n + n) = 3 * n := by omega

/-! ## Section 3: Direction 2 — Recursive `TC ≤ BMM` Algorithm (`fm71StarRec`) -/

/-- Fischer–Meyer's recursive divide-and-conquer transitive-closure algorithm on `2^k × 2^k`
Boolean matrices. Each recursive step makes exactly `2` half-size recursive `TC` calls,
`6` half-size `BMM` calls (reusing `C ⊗ A*` and `A* ⊗ B ⊗ E`), and `2` half-size `bmmOr`
operations. -/
def fm71StarRec : (k : ℕ) → BoolMat (2 ^ k) → BoolMat (2 ^ k)
  | 0, _ => bmmId 1
  | k + 1, M =>
    let hdim : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    let M' := castBoolMat hdim M
    let A := topLeft M'
    let B := topRight M'
    let C := botLeft M'
    let D := botRight M'
    let aStar := fm71StarRec k A
    let cAStar := bmmMul C aStar
    let cAStarB := bmmMul cAStar B
    let E := fm71StarRec k (bmmOr D cAStarB)
    let aStarB := bmmMul aStar B
    let Y := bmmMul aStarB E
    let Z := bmmMul E cAStar
    let X := bmmOr aStar (bmmMul Y cAStar)
    castBoolMat hdim.symm (block2x2 X Y Z E)

/-- For `1 × 1` Boolean matrices, `bmmStar M = bmmId 1` identically. -/
theorem bmmStar_one (M : BoolMat 1) : bmmStar M = bmmId 1 := by
  apply boolRect_ext_iff
  intro i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  constructor
  · intro _; simp
  · intro _; exact bmmId_le_bmmStar M 0 0 (by simp)

/-- **Unconditional Correctness of `fm71StarRec` (`fm71StarRec_eq_bmmStar`):**
For every `k : ℕ` and every `2^k × 2^k` Boolean matrix `M`, `fm71StarRec k M = bmmStar M`. -/
theorem fm71StarRec_eq_bmmStar :
    ∀ (k : ℕ) (M : BoolMat (2 ^ k)), fm71StarRec k M = bmmStar M
  | 0, M => (bmmStar_one M).symm
  | k + 1, M => by
    have hdim : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    simp only [fm71StarRec]
    rw [fm71StarRec_eq_bmmStar k, fm71StarRec_eq_bmmStar k]
    set M' := castBoolMat hdim M with hM'_def
    have hsplit : block2x2 (topLeft M') (topRight M') (botLeft M') (botRight M') = M' :=
      block2x2_split M'
    have hblock := fm71_block_star_identity (topLeft M') (topRight M') (botLeft M') (botRight M')
    rw [hsplit] at hblock
    have hZ : bmmMul (bmmStar (bmmOr (botRight M')
        (bmmMul (bmmMul (botLeft M') (bmmStar (topLeft M'))) (topRight M'))))
        (bmmMul (botLeft M') (bmmStar (topLeft M'))) =
        bmmMul (bmmMul (bmmStar (bmmOr (botRight M')
          (bmmMul (bmmMul (botLeft M') (bmmStar (topLeft M'))) (topRight M'))))
          (botLeft M')) (bmmStar (topLeft M')) := by
      simp only [bmmMul_assoc]
    have hX : bmmMul (bmmMul (bmmMul (bmmStar (topLeft M')) (topRight M'))
        (bmmStar (bmmOr (botRight M')
          (bmmMul (bmmMul (botLeft M') (bmmStar (topLeft M'))) (topRight M')))))
        (bmmMul (botLeft M') (bmmStar (topLeft M'))) =
        bmmMul (bmmMul (bmmMul (bmmMul (bmmStar (topLeft M')) (topRight M'))
          (bmmStar (bmmOr (botRight M')
            (bmmMul (bmmMul (botLeft M') (bmmStar (topLeft M'))) (topRight M')))))
          (botLeft M')) (bmmStar (topLeft M')) := by
      simp only [bmmMul_assoc]
    rw [hZ, hX, ← hblock, hM'_def, ← castBoolMat_star, castBoolMat_trans, castBoolMat_refl]

/-- Padding `M : BoolMat n` with zero blocks to size `N ≥ n`. -/
def padBoolMat {n N : ℕ} (h : n ≤ N) (M : BoolMat n) : BoolMat N :=
  castBoolMat (Nat.add_sub_of_le h)
    (block2x2 M (bmmZero n (N - n)) (bmmZero (N - n) n) (bmmZero (N - n) (N - n)))

/-- Extracting the top-left `n × n` submatrix from `M : BoolMat N` (`n ≤ N`). -/
def unpadBoolMat {n N : ℕ} (h : n ≤ N) (M : BoolMat N) : BoolMat n :=
  topLeft (castBoolMat (Nat.add_sub_of_le h).symm M)

/-- Transitive closure commutes with zero-block padding:
`unpadBoolMat h (bmmStar (padBoolMat h M)) = bmmStar M`. -/
theorem unpadBoolMat_bmmStar_padBoolMat {n N : ℕ} (h : n ≤ N) (M : BoolMat n) :
    unpadBoolMat h (bmmStar (padBoolMat h M)) = bmmStar M := by
  unfold unpadBoolMat padBoolMat
  rw [← castBoolMat_star, castBoolMat_trans, castBoolMat_refl]
  rw [fm71_block_star_identity]
  simp only [bmmMul_zero_left, bmmMul_zero_right, bmmOr_zero_right, topLeft_block2x2]

/-- General-dimension Fischer–Meyer transitive-closure algorithm for arbitrary `n : ℕ`:
pads `M : BoolMat n` to `2 ^ Nat.clog 2 n`, invokes `fm71StarRec`, and unpads the result. -/
def fm71StarGeneral (n : ℕ) (M : BoolMat n) : BoolMat n :=
  let k := Nat.clog 2 n
  have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) n
  unpadBoolMat hle (fm71StarRec k (padBoolMat hle M))

/-- **Unconditional Correctness of `fm71StarGeneral` (`fm71_tc_reduces_to_bmm`):**
For every `n : ℕ` and every `n × n` Boolean matrix `M`, `fm71StarGeneral n M = bmmStar M`. -/
theorem fm71_tc_reduces_to_bmm (n : ℕ) (M : BoolMat n) :
    fm71StarGeneral n M = bmmStar M := by
  dsimp only [fm71StarGeneral]
  rw [fm71StarRec_eq_bmmStar, unpadBoolMat_bmmStar_padBoolMat]

/-- Power-of-two padding overhead bound: for every `n ≥ 1`, `n ≤ 2 ^ Nat.clog 2 n < 2 * n`. -/
theorem fm71_pad_dim_bounds {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n < 2 * n := by
  constructor
  · exact Nat.le_pow_clog (by decide : 1 < 2) n
  · by_cases h1 : n = 1
    · subst h1; decide
    · have hlt : 1 < n := by omega
      have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) hlt
      have hprev : 2 ^ (Nat.clog 2 n - 1) < n :=
        Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlt
      have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega

/-! ## Section 4: Master-Theorem Cost Recurrence for `TC ≤ BMM` -/

/-- Exact total cost of `fm71StarRec k` parameterized by `M_cost m` (cost of one `m × m` `BMM`)
and `or_cost m` (cost of one `m × m` Boolean OR):
`T(0) = 1`, `T(k + 1) = 2 · T(k) + 6 · M_cost(2^k) + 2 · or_cost(2^k)`. -/
def fm71TcCost (M_cost or_cost : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * fm71TcCost M_cost or_cost k + 6 * M_cost (2 ^ k) + 2 * or_cost (2 ^ k)

/-- Isolated `BMM`-call work inside `fm71StarRec k`:
`W_BMM(0) = 0`, `W_BMM(k + 1) = 2 · W_BMM(k) + 6 · M_cost(2^k)`. -/
def fm71TcBmmWork (M_cost : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * fm71TcBmmWork M_cost k + 6 * M_cost (2 ^ k)

/-- Isolated entrywise Boolean-OR work inside `fm71StarRec k` (with `or_cost m = m²`):
`W_OR(0) = 1`, `W_OR(k + 1) = 2 · W_OR(k) + 2 · (2^k)²`. -/
def fm71TcOrWork : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * fm71TcOrWork k + 2 * (2 ^ k) ^ 2

/-- Decomposition of total cost into `BMM` work plus entrywise `OR` work. -/
theorem fm71TcCost_eq_add (M_cost : ℕ → ℕ) (k : ℕ) :
    fm71TcCost M_cost (fun m => m ^ 2) k = fm71TcBmmWork M_cost k + fm71TcOrWork k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fm71TcCost, fm71TcBmmWork, fm71TcOrWork, ih]
    ring

/-- Exact closed form for the entrywise Boolean-OR work: `fm71TcOrWork k = (2 ^ k) ^ 2`
(strictly `n²`, with zero logarithmic factor). -/
theorem fm71TcOrWork_eq (k : ℕ) : fm71TcOrWork k = (2 ^ k) ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fm71TcOrWork, ih, pow_succ]
    ring

/-- Exact closed-form sum for `fm71TcBmmWork`:
`fm71TcBmmWork M_cost k = 6 * ∑ j ∈ range k, 2^(k - 1 - j) * M_cost(2^j)`. -/
theorem fm71TcBmmWork_closed_form (M_cost : ℕ → ℕ) (k : ℕ) :
    fm71TcBmmWork M_cost k =
      6 * ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) * M_cost (2 ^ j) := by
  induction k with
  | zero => simp [fm71TcBmmWork]
  | succ k ih =>
    rw [fm71TcBmmWork, ih, Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k, 2 ^ (k + 1 - 1 - j) * M_cost (2 ^ j) =
        2 * ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) * M_cost (2 ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsplit]
    have hzero : k + 1 - 1 - k = 0 := by omega
    rw [hzero, pow_zero, one_mul]
    ring

/-- **Fischer–Meyer Master Theorem (Super-Linear Regularity `c > 2`, exact rational bound):**
If `c : ℚ` satisfies `2 < c` and `c * M(2^j) ≤ M(2^(j+1))` for all `j`, then
`fm71TcBmmWork M k ≤ (6 / (c - 2)) * M(2^k)` (linear factor with zero `log n` penalty!). -/
theorem fm71_tc_cost_bound_rat (M_cost : ℕ → ℕ) (c : ℚ) (hc : 2 < c)
    (hreg : ∀ j : ℕ, c * (M_cost (2 ^ j) : ℚ) ≤ (M_cost (2 ^ (j + 1)) : ℚ)) (k : ℕ) :
    (fm71TcBmmWork M_cost k : ℚ) ≤ (6 / (c - 2)) * (M_cost (2 ^ k) : ℚ) := by
  have hcm2 : (0 : ℚ) < c - 2 := by linarith
  suffices hmul : (c - 2) * (fm71TcBmmWork M_cost k : ℚ) ≤ 6 * (M_cost (2 ^ k) : ℚ) by
    have hdiv := (le_div_iff₀' hcm2).mpr (by
      calc (c - 2) * (fm71TcBmmWork M_cost k : ℚ) ≤ 6 * (M_cost (2 ^ k) : ℚ) := hmul)
    calc (fm71TcBmmWork M_cost k : ℚ)
        ≤ (6 * (M_cost (2 ^ k) : ℚ)) / (c - 2) := hdiv
      _ = (6 / (c - 2)) * (M_cost (2 ^ k) : ℚ) := by ring
  induction k with
  | zero =>
    simp only [fm71TcBmmWork, Nat.cast_zero, mul_zero]
    positivity
  | succ k ih =>
    simp only [fm71TcBmmWork, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hstep := hreg k
    calc (c - 2) * (2 * (fm71TcBmmWork M_cost k : ℚ) + 6 * (M_cost (2 ^ k) : ℚ))
        = 2 * ((c - 2) * (fm71TcBmmWork M_cost k : ℚ)) + 6 * (c - 2) * (M_cost (2 ^ k) : ℚ) := by
          ring
      _ ≤ 2 * (6 * (M_cost (2 ^ k) : ℚ)) + 6 * (c - 2) * (M_cost (2 ^ k) : ℚ) := by linarith
      _ = 6 * (c * (M_cost (2 ^ k) : ℚ)) := by ring
      _ ≤ 6 * (M_cost (2 ^ (k + 1)) : ℚ) := by linarith

/-- **Super-Quadratic Regularity Bound in `ℕ` (`c = 4`):**
Whenever `4 * M(2^j) ≤ M(2^(j+1))` (satisfied by every `n^α` with `α ≥ 2`),
`fm71TcCost M (fun m => m²) k ≤ 3 * M(2^k) + (2^k)²`. -/
theorem fm71_tc_cost_bound_quad (M_cost : ℕ → ℕ)
    (hreg : ∀ j : ℕ, 4 * M_cost (2 ^ j) ≤ M_cost (2 ^ (j + 1))) (k : ℕ) :
    fm71TcCost M_cost (fun m => m ^ 2) k ≤ 3 * M_cost (2 ^ k) + (2 ^ k) ^ 2 := by
  rw [fm71TcCost_eq_add, fm71TcOrWork_eq]
  have hbmm : fm71TcBmmWork M_cost k ≤ 3 * M_cost (2 ^ k) := by
    induction k with
    | zero => simp [fm71TcBmmWork]
    | succ k ih =>
      simp only [fm71TcBmmWork]
      have hstep := hreg k
      omega
  omega

/-- **Boundary Regularity Bound (`c = 2`, logarithmic overhead):**
Even at the critical slope `2 * M(2^j) ≤ M(2^(j+1))`,
`fm71TcBmmWork M k ≤ 3 * k * M(2^k)` (hence `≤ 6 * k * M(2^k)`). -/
theorem fm71_tc_cost_bound_c2 (M_cost : ℕ → ℕ)
    (hreg : ∀ j : ℕ, 2 * M_cost (2 ^ j) ≤ M_cost (2 ^ (j + 1))) (k : ℕ) :
    fm71TcBmmWork M_cost k ≤ 3 * k * M_cost (2 ^ k) := by
  induction k with
  | zero => simp [fm71TcBmmWork]
  | succ k ih =>
    simp only [fm71TcBmmWork]
    have hstep := hreg k
    calc 2 * fm71TcBmmWork M_cost k + 6 * M_cost (2 ^ k)
        ≤ 2 * (3 * k * M_cost (2 ^ k)) + 6 * M_cost (2 ^ k) := by omega
      _ = 3 * (k + 1) * (2 * M_cost (2 ^ k)) := by ring
      _ ≤ 3 * (k + 1) * M_cost (2 ^ (k + 1)) := Nat.mul_le_mul_left _ hstep

/-- Geometric sum helper: `∑ j ∈ range k, 2 ^ j + 1 = 2 ^ k`. -/
private theorem sum_range_two_pow (k : ℕ) :
    (∑ j ∈ Finset.range k, 2 ^ j) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

/-- **Pure-`ℕ` Rational-Exponent Master Bound (`fm71_tc_cost_poly_exp`):**
For EVERY rational exponent `p / q ≥ 2` (`0 < q ∧ 2 * q ≤ p`), if `M_cost` satisfies
`(M_cost m) ^ q ≤ C * m ^ p` for all `m ≥ 1`, then:
1. `(fm71TcBmmWork M_cost k) ^ q ≤ 3 ^ q * C * (2 ^ k) ^ p`, and
2. `(fm71TcCost M_cost (fun m => m²) k) ^ q ≤ 2 ^ q * (3 ^ q * C + 1) * (2 ^ k) ^ p`.
This handles arbitrary non-integer exponents such as Strassen's `ω < 2.81` (`p = 281, q = 100`)
completely elementarily in `ℕ` with zero real-analysis imports. -/
theorem fm71_tc_cost_poly_exp (M_cost : ℕ → ℕ) {p q C : ℕ}
    (hq : 0 < q) (hpq : 2 * q ≤ p)
    (hM : ∀ m : ℕ, 1 ≤ m → (M_cost m) ^ q ≤ C * m ^ p) (k : ℕ) :
    (fm71TcBmmWork M_cost k) ^ q ≤ 3 ^ q * C * (2 ^ k) ^ p ∧
      (fm71TcCost M_cost (fun m => m ^ 2) k) ^ q ≤
        2 ^ q * (3 ^ q * C + 1) * (2 ^ k) ^ p := by
  have hbmm : (fm71TcBmmWork M_cost k) ^ q ≤ 3 ^ q * C * (2 ^ k) ^ p := by
    cases k with
    | zero =>
      simp only [fm71TcBmmWork]
      rw [Nat.zero_pow hq]
      exact Nat.zero_le _
    | succ k' =>
      set k := k' + 1 with hk_def
      -- Let `S_sum = ∑ j < k, 2^(k - 1 - j) * M_cost(2^j)` so `fm71TcBmmWork M_cost k = 6 * S_sum`
      set S_sum := ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) * M_cost (2 ^ j) with hS_def
      have hwork : fm71TcBmmWork M_cost k = 6 * S_sum := fm71TcBmmWork_closed_form M_cost k
      -- Maximize `f(j) = 4^(k - j) * M_cost(2^j)` over `j ∈ range k` (nonempty since `k = k' + 1`)
      have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
        Finset.exists_max_image (Finset.range k) (fun j => 4 ^ (k - j) * M_cost (2 ^ j)) hne
      set Mmax := 4 ^ (k - j₀) * M_cost (2 ^ j₀)
      -- Step 1: `2 * S_sum ≤ Mmax` via `2^(k+1) * S_sum = ∑ j < k, 2^j * (4^(k-j) * M_cost(2^j))`
      have h2S : 2 * S_sum ≤ Mmax := by
        have hmul : 2 ^ (k + 1) * S_sum ≤ 2 ^ k * Mmax := by
          calc 2 ^ (k + 1) * S_sum
              = ∑ j ∈ Finset.range k, 2 ^ (k + 1) * (2 ^ (k - 1 - j) * M_cost (2 ^ j)) := by
                rw [hS_def, Finset.mul_sum]
            _ = ∑ j ∈ Finset.range k, 2 ^ j * (4 ^ (k - j) * M_cost (2 ^ j)) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_range] at hj
                have h4 : (4 : ℕ) ^ (k - j) = 2 ^ (2 * (k - j)) := by
                  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
                rw [h4, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
                congr 2
                omega
            _ ≤ ∑ j ∈ Finset.range k, 2 ^ j * Mmax := by
                refine Finset.sum_le_sum fun j hj =>
                  Nat.mul_le_mul_left _ (hj₀_max j hj)
            _ = (∑ j ∈ Finset.range k, 2 ^ j) * Mmax := by
                rw [Finset.sum_mul]
            _ ≤ 2 ^ k * Mmax := by
                have hs := sum_range_two_pow k
                exact Nat.mul_le_mul_right Mmax (by omega)
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hmul' : 2 ^ k * (2 * S_sum) ≤ 2 ^ k * Mmax := by
          calc 2 ^ k * (2 * S_sum) = 2 ^ (k + 1) * S_sum := by rw [pow_succ]; ring
            _ ≤ 2 ^ k * Mmax := hmul
        exact Nat.le_of_mul_le_mul_left hmul' hpos
      -- Step 2: `Mmax ^ q ≤ C * (2 ^ k) ^ p`
      have hMmax : Mmax ^ q ≤ C * (2 ^ k) ^ p := by
        rw [Finset.mem_range] at hj₀_mem
        have h1 : 1 ≤ 2 ^ j₀ := Nat.one_le_two_pow
        have hMj0 := hM (2 ^ j₀) h1
        have h4q : (4 ^ (k - j₀)) ^ q = 2 ^ (2 * q * (k - j₀)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]
          congr 1; ring
        have hexp_le : 2 * q * (k - j₀) + j₀ * p ≤ k * p := by
          have hle : 2 * q * (k - j₀) ≤ p * (k - j₀) := Nat.mul_le_mul_right (k - j₀) hpq
          calc 2 * q * (k - j₀) + j₀ * p
              ≤ p * (k - j₀) + j₀ * p := Nat.add_le_add_right hle _
            _ = (k - j₀ + j₀) * p := by ring
            _ = k * p := by rw [Nat.sub_add_cancel (Nat.le_of_lt hj₀_mem)]
        calc Mmax ^ q
            = (4 ^ (k - j₀)) ^ q * (M_cost (2 ^ j₀)) ^ q := mul_pow _ _ _
          _ ≤ (4 ^ (k - j₀)) ^ q * (C * (2 ^ j₀) ^ p) := Nat.mul_le_mul_left _ hMj0
          _ = C * (2 ^ (2 * q * (k - j₀)) * 2 ^ (j₀ * p)) := by
              rw [h4q, ← pow_mul]; ring
          _ = C * 2 ^ (2 * q * (k - j₀) + j₀ * p) := by rw [← pow_add]
          _ ≤ C * 2 ^ (k * p) :=
              Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) hexp_le)
          _ = C * (2 ^ k) ^ p := by rw [pow_mul]
      -- Step 3: combine `fm71TcBmmWork = 6 * S_sum ≤ 3 * Mmax`
      have hle3 : fm71TcBmmWork M_cost k ≤ 3 * Mmax := by omega
      calc (fm71TcBmmWork M_cost k) ^ q
          ≤ (3 * Mmax) ^ q := Nat.pow_le_pow_left hle3 q
        _ = 3 ^ q * Mmax ^ q := mul_pow 3 Mmax q
        _ ≤ 3 ^ q * (C * (2 ^ k) ^ p) := Nat.mul_le_mul_left _ hMmax
        _ = 3 ^ q * C * (2 ^ k) ^ p := by ring
  refine ⟨hbmm, ?_⟩
  rw [fm71TcCost_eq_add, fm71TcOrWork_eq]
  have hor : ((2 ^ k) ^ 2) ^ q ≤ (2 ^ k) ^ p := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.one_le_two_pow) hpq
  -- Elementary bound `(a + b)^q ≤ 2^q * (a^q + b^q)` via `a + b ≤ 2 * max a b`
  have hadd_pow : ∀ a b : ℕ, (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
    intro a b
    rcases le_total a b with hab | hba
    · calc (a + b) ^ q ≤ (2 * b) ^ q := Nat.pow_le_pow_left (by omega) q
        _ = 2 ^ q * b ^ q := mul_pow 2 b q
        _ ≤ 2 ^ q * (a ^ q + b ^ q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · calc (a + b) ^ q ≤ (2 * a) ^ q := Nat.pow_le_pow_left (by omega) q
        _ = 2 ^ q * a ^ q := mul_pow 2 a q
        _ ≤ 2 ^ q * (a ^ q + b ^ q) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc (fm71TcBmmWork M_cost k + (2 ^ k) ^ 2) ^ q
      ≤ 2 ^ q * ((fm71TcBmmWork M_cost k) ^ q + ((2 ^ k) ^ 2) ^ q) := hadd_pow _ _
    _ ≤ 2 ^ q * (3 ^ q * C * (2 ^ k) ^ p + (2 ^ k) ^ p) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hbmm hor)
    _ = 2 ^ q * (3 ^ q * C + 1) * (2 ^ k) ^ p := by ring

end PNP.FM71
