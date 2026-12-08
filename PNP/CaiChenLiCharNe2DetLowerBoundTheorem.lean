/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CaiChenLiCharNe2HessianCore
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# Cai–Chen–Li (2010) Block-Difference Rank Reduction & Characteristic `≠ 2` Quadratic Lower Bound

This module completes the formalization of Cai, Chen, and Li's (*Comput. Complex.* **19**(1):37–56,
2010, `doi:10.1007/s00037-009-0284-2`) quadratic lower bound on the determinantal complexity of the
permanent over every field of characteristic `≠ 2`, building on the Hessian chain rule, determinant
Hessian rank cap, Euler rank obstruction, and bordered-identity Gram matrix established in
`PNP.CaiChenLiCharNe2HessianCore`.

## Main Results

1. **Block-Lower-Triangular & Perturbation Rank Bounds (`Section 1`):**
   - `rank_sub_ge_rank_sub_rank`, `rank_vecMulVec_le_one`, `rank_submatrix_le`,
     `rank_eq_card_of_det_ne_zero`, and `blockLowerTriangular_rank_ge_sum`: over any field `F`, the
     rank of a block-lower-triangular matrix is at least the sum of the ranks of its diagonal blocks.
2. **Coordinate-Direct §4 Block-Difference Reduction (`Section 2`):**
   - Indexes `OffDiagIdx n` via `skipIdx : Fin n → Fin (n - 1) → Fin n` and forms the `(n - 2) × (n - 2)`
     block-difference matrix `cclBlockDiff F n v` corresponding to `P*` in Section 4 of Cai–Chen–Li
     (2010), obtained by left- and right-multiplication of `cclGramBlock F n v`.
   - Proves `cclGramBlock_colDiff_eq`: whenever `v + (n : F) = 0` and `i < j < n - 1`, the block
     column difference `G_{i, j+1} - G_{i, j}` is **independent of `i`** and equals an explicit rank-1
     outer product (`cclBlockDiff_isBlockLowerTriangular`, `cclBlockDiff_diag_rank_ge`).
   - Evaluates the `(n - 2) × (n - 2)` principal minor of each diagonal block via
     `det_constDiag_constOffDiag` to `(-v ^ 2 - 11 * v - 34) * (-16) ^ (n - 3)`, yielding the unified
     master rank theorem `ccl_hessian_rank_ge_of_det_ne_zero`: whenever `v + (n : F) = 0`,
     `(2 : F) ≠ 0`, and `(-v ^ 2 - 11 * v - 34 : F) ≠ 0`,
     `(n - 2) * (n - 3) ≤ (formalHessian (permPoly F (n + 1)) (Function.uncurry (cclMatrix F n v))).rank`.
3. **Theorem 2.3, Corrected Corollary 2.4, Prime-Case Witnesses & Universal `char ≠ 2` Bounds (`Section 3`):**
   - Instantiates `v = 1` (`(-46) * (-16)^(n - 3)`, nonzero when `char ≠ 2, 23`) and `v = 2`
     (`(-60) * (-16)^(n - 3)`, nonzero when `char ≠ 2, 3, 5`) to prove Cai–Chen–Li Theorem 2.3 (i)–(ii)
     and the exact index-corrected Corollary 2.4 (`(n - 2) * (n - 3) ≤ 2 * m` for `perm_{n+1}`,
     avoiding the off-by-one `n` vs. `n + 1` slip in the original corollary statement).
   - Provides explicit degeneracy and recovery witnesses at `p = 23` (where `M_n^1` degenerates and
     `M_n^2` recovers the bound) and `p = 3, 5` (where `M_n^2` degenerates and `M_n^1` recovers it).
   - Proves padding monotonicity `hasDetRep_permPoly_mono` (`k ≤ N → HasDetRep R (permPoly R N) m →
     HasDetRep R (permPoly R k) m`), yielding a uniform quadratic lower bound over **every** field of
     odd prime characteristic `p` (`(N - p - 2) * (N - p - 3) ≤ 2 * m` for all `N, m`, including
     `p = 23`) and over **every** field of characteristic `0` (`(n - 2) * (n - 3) ≤ 2 * m` for
     `perm_{n+1}` via `v = -n`, since `n^2 - 11 n + 34 > 0` for all `n : ℕ`), and juxtaposes the
     characteristic-`p` Euler rank cap `perm_hessian_rank_le_sq_sub_one_of_dvd`.

## Prior-Art Credit

Related Lean 4 formalizations of characteristic-0 Mignon–Ressayre bounds and Hessian permanent
machinery exist in `complexitylib` (`DeterminantalComplexity`, `BorderDeterminantal`,
`HessianPermanent`), `openai/math` (`OAI/Algebra/Determinantal/Main`), and `LeanPool`
(`PermanentFormulaLowerBound`). This module focuses on the characteristic-`≠ 2` Cai–Chen–Li (2010)
bordered-identity Gram-matrix block reduction, exact `p = 23` and `p = 3, 5` prime handling, and
index-corrected `perm_{n+1}` lower bounds.
-/

set_option autoImplicit false

namespace PNP.CaiChenLiCharNe2DetLowerBoundTheorem

open scoped BigOperators Matrix
open PNP.CaiChenLiCharNe2HessianCore

private theorem ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ## Section 1: Block-Lower-Triangular, Submatrix & Rank-1 Perturbation Bounds -/

/-- Subadditivity of matrix rank: `(M + N).rank ≤ M.rank + N.rank`. -/
theorem rank_add_le {F : Type*} [Field F] {α β : Type*} [Fintype β]
    (M N : Matrix α β F) :
    (M + N).rank ≤ M.rank + N.rank := by
  classical
  have hle : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hmul : (M + N).mulVecLin x = M.mulVecLin x + N.mulVecLin x := by
      simp
    rw [hmul]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hfin1 : Module.Finite F (LinearMap.range M.mulVecLin) :=
    Module.Finite.range M.mulVecLin
  have hfin2 : Module.Finite F (LinearMap.range N.mulVecLin) :=
    Module.Finite.range N.mulVecLin
  have h1 : Module.finrank F (LinearMap.range (M + N).mulVecLin) ≤
      Module.finrank F (LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin : Submodule F (α → F)) :=
    Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  simp only [Matrix.rank]
  omega

/-- Reverse triangle inequality for matrix rank: `M.rank - N.rank ≤ (M - N).rank`. -/
theorem rank_sub_ge_rank_sub_rank {F : Type*} [Field F] {α β : Type*} [Fintype β]
    (M N : Matrix α β F) :
    M.rank - N.rank ≤ (M - N).rank := by
  have h := rank_add_le (M - N) N
  rw [sub_add_cancel] at h
  omega

/-- Every rank-1 outer product `Matrix.vecMulVec u w` has rank at most `1`. -/
theorem rank_vecMulVec_le_one {F : Type*} [Field F] {α β : Type*} [Fintype β]
    (u : α → F) (w : β → F) :
    (Matrix.vecMulVec u w).rank ≤ 1 := by
  let g : (Fin 1 → F) →ₗ[F] (α → F) := Fintype.linearCombination F (fun _ : Fin 1 => u)
  have hle : LinearMap.range (Matrix.vecMulVec u w).mulVecLin ≤ LinearMap.range g := by
    rintro y ⟨x, rfl⟩
    refine ⟨fun _ => dotProduct w x, ?_⟩
    ext a
    simp only [g, Fintype.linearCombination_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    calc (∑ b : β, w b * x b) * u a
        = u a * ∑ b : β, w b * x b := mul_comm _ _
      _ = ∑ b : β, u a * (w b * x b) := Finset.mul_sum _ _ _
      _ = ∑ b : β, u a * w b * x b := Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank F (LinearMap.range g) ≤ Module.finrank F (Fin 1 → F) :=
    LinearMap.finrank_range_le g
  have h3 : Module.finrank F (Fin 1 → F) = 1 := by simp
  rw [h3] at h2
  exact le_trans h1 h2

/-- Taking an arbitrary submatrix cannot increase rank: `(M.submatrix f g).rank ≤ M.rank`. -/
theorem rank_submatrix_le {F : Type*} [Field F] {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (M : Matrix α β F) (f : α' → α) (g : β' → β) :
    (M.submatrix f g).rank ≤ M.rank := by
  classical
  let P : Matrix α' α F := Matrix.of fun a' a => if f a' = a then 1 else 0
  let Q : Matrix β β' F := Matrix.of fun b b' => if g b' = b then 1 else 0
  have hPMQ : M.submatrix f g = P * M * Q := by
    ext a' b'
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (g b')]
    · rw [ite_pos rfl, mul_one, Finset.sum_eq_single (f a')]
      · rw [ite_pos rfl, one_mul]
      · intro a _ ha; rw [ite_neg (Ne.symm ha), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; rw [ite_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hPMQ]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-- A nonsingular `k × k` matrix over a field has full rank `k`. -/
theorem rank_eq_card_of_det_ne_zero {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) (hdet : M.det ≠ 0) :
    M.rank = k := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hsurj : Function.Surjective M.mulVecLin := by
    intro y
    refine ⟨M⁻¹ *ᵥ y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hrange : LinearMap.range M.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- **Block-Lower-Triangular Rank Lower Bound:**
If `M : Matrix (Fin k × α) (Fin k × β) F` vanishes strictly above the block diagonal
(`r < c → M (r, u) (c, w) = 0`), then `M.rank` is at least the sum of the ranks of its diagonal
blocks `D_r (u, w) = M (r, u) (r, w)`. -/
theorem blockLowerTriangular_rank_ge_sum {F : Type*} [Field F] {k : ℕ} {α β : Type*}
    [Fintype α] [Fintype β]
    (M : Matrix (Fin k × α) (Fin k × β) F)
    (hlow : ∀ (r c : Fin k), r < c → ∀ u w, M (r, u) (c, w) = 0) :
    ∑ r : Fin k, (Matrix.of fun u w => M (r, u) (r, w)).rank ≤ M.rank := by
  classical
  let D : Fin k → Matrix α β F := fun r => Matrix.of fun u w => M (r, u) (r, w)
  -- For each diagonal block `r`, choose a basis of `range (D r).mulVecLin` of cardinality `(D r).rank`.
  let b : ∀ r : Fin k, Module.Basis (Fin (D r).rank) F (LinearMap.range (D r).mulVecLin) :=
    fun r => Module.finBasisOfFinrankEq F (LinearMap.range (D r).mulVecLin) rfl
  -- Choose preimages `x r t : β → F` with `(D r) *ᵥ (x r t) = (b r t).val`.
  let x : ∀ r : Fin k, Fin (D r).rank → (β → F) :=
    fun r t => Classical.choose (b r t).property
  have hx : ∀ r t, (D r) *ᵥ (x r t) = (b r t).val :=
    fun r t => Classical.choose_spec (b r t).property
  -- Lift each `x r t` into block column `r` and apply `M` to get vectors in `range M.mulVecLin`.
  let liftX : (Σ r : Fin k, Fin (D r).rank) → (Fin k × β → F) :=
    fun ⟨r, t⟩ ⟨c, w⟩ => if c = r then x r t w else 0
  let v : (Σ r : Fin k, Fin (D r).rank) → LinearMap.range M.mulVecLin :=
    fun p => ⟨M *ᵥ liftX p, ⟨liftX p, rfl⟩⟩
  -- Compute `(M *ᵥ liftX ⟨r, t⟩) (r0, u)`.
  have hv_apply : ∀ (r : Fin k) (t : Fin (D r).rank) (r0 : Fin k) (u : α),
      (v ⟨r, t⟩).val (r0, u) = ∑ w : β, M (r0, u) (r, w) * x r t w := by
    intro r t r0 u
    simp only [v, Matrix.mulVec, dotProduct, liftX, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun w _ => by rw [ite_pos rfl]
    · intro c _ hcr
      exact Finset.sum_eq_zero fun w _ => by rw [ite_neg hcr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  -- Prove linear independence of `v` via smallest-block elimination.
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨r_ex, t_ex⟩, hne_ex⟩ := hnot
    -- Find the smallest `r₀ : ℕ` with `< k` that has a nonzero coefficient.
    have hex : ∃ m : ℕ, ∃ hm : m < k, ∃ t : Fin (D ⟨m, hm⟩).rank, g ⟨⟨m, hm⟩, t⟩ ≠ 0 :=
      ⟨r_ex.val, r_ex.isLt, t_ex, hne_ex⟩
    let m0 : ℕ := Nat.find hex
    obtain ⟨hm0, t0, ht0_ne⟩ := Nat.find_spec hex
    let r0 : Fin k := ⟨m0, hm0⟩
    have hmin : ∀ r : Fin k, r < r0 → ∀ t, g ⟨r, t⟩ = 0 := by
      intro r hr t
      by_contra hne
      exact Nat.find_min hex hr ⟨r.isLt, t, hne⟩
    -- Project the linear relation `∑ p, g p • v p = 0` onto block row `r0`!
    have hblock0 : ∑ t : Fin (D r0).rank, g ⟨r0, t⟩ • b r0 t = 0 := by
      apply Subtype.ext
      ext u
      have hcoord := congrFun (congrArg Subtype.val hg) (r0, u)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hcoord ⊢
      rw [Fintype.sum_sigma] at hcoord
      have hother : ∀ r : Fin k, r ≠ r0 →
          (∑ t : Fin (D r).rank, g ⟨r, t⟩ * (v ⟨r, t⟩).val (r0, u)) = 0 := by
        intro r hne
        refine Finset.sum_eq_zero fun t _ => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hmin r hlt t, zero_mul]
        · rw [hv_apply, Finset.sum_eq_zero (fun w _ => by rw [hlow r0 r hgt u w, zero_mul]),
            mul_zero]
      rw [Finset.sum_eq_single r0 (fun r _ hr => hother r hr)
        (fun h => absurd (Finset.mem_univ r0) h)] at hcoord
      have hdiag : ∀ t : Fin (D r0).rank, (v ⟨r0, t⟩).val (r0, u) = (b r0 t).val u := by
        intro t
        rw [hv_apply, ← hx r0 t]
        rfl
      simpa only [hdiag] using hcoord
    have hzero := (Fintype.linearIndependent_iff.mp (b r0).linearIndependent)
      (fun t => g ⟨r0, t⟩) hblock0 t0
    exact ht0_ne hzero
  have hcard : Fintype.card (Σ r : Fin k, Fin (D r).rank) ≤
      Module.finrank F (LinearMap.range M.mulVecLin) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin] at hcard
  exact hcard

/-! ## Section 2: Coordinate-Direct §4 Block-Difference Reduction (`P*`) on `cclGram` -/

/-- The order-preserving injection `Fin (n - 1) → Fin n` skipping `i : Fin n`:
sends `u` to `u` if `u < i` and to `u + 1` if `u ≥ i`. -/
def skipIdx {n : ℕ} (i : Fin n) (u : Fin (n - 1)) : Fin n :=
  if h : u.val < i.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by omega⟩

/-- Value characterization of `skipIdx`. -/
theorem skipIdx_val {n : ℕ} (i : Fin n) (u : Fin (n - 1)) :
    (skipIdx i u).val = if u.val < i.val then u.val else u.val + 1 := by
  unfold skipIdx
  split_ifs <;> rfl

/-- `skipIdx i u` never equals `i`. -/
theorem skipIdx_ne {n : ℕ} (i : Fin n) (u : Fin (n - 1)) : skipIdx i u ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipIdx_val] at hv
  split_ifs at hv <;> omega

/-- `skipIdx i` is injective for every `i : Fin n`. -/
theorem skipIdx_injective {n : ℕ} (i : Fin n) : Function.Injective (skipIdx i) := by
  intro u v h
  have hv := congrArg Fin.val h
  rw [skipIdx_val, skipIdx_val] at hv
  ext
  split_ifs at hv <;> omega

/-- When `i < j`, `skipIdx i u = j` iff `u.val + 1 = j.val`. -/
theorem skipIdx_eq_of_lt {n : ℕ} {i j : Fin n} (hij : i.val < j.val) (u : Fin (n - 1)) :
    skipIdx i u = j ↔ u.val + 1 = j.val := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [skipIdx_val] at hv
    split_ifs at hv <;> omega
  · intro h
    ext
    rw [skipIdx_val]
    split_ifs <;> omega

/-- When `w.val = j.val` (with `j + 1 < n`), `skipIdx j w = j + 1` and `skipIdx (j + 1) w = j`. -/
theorem skipIdx_at_eq {n : ℕ} {j : Fin n} (hj1 : j.val + 1 < n) {w : Fin (n - 1)}
    (hw : w.val = j.val) :
    skipIdx j w = ⟨j.val + 1, hj1⟩ ∧ skipIdx ⟨j.val + 1, hj1⟩ w = j := by
  constructor <;> (ext; rw [skipIdx_val]; dsimp only; split_ifs <;> omega)

/-- When `w.val ≠ j.val` (with `j + 1 < n`), `skipIdx j w = skipIdx (j + 1) w` and this value is
neither `j` nor `j + 1`. -/
theorem skipIdx_at_ne {n : ℕ} {j : Fin n} (hj1 : j.val + 1 < n) {w : Fin (n - 1)}
    (hw : w.val ≠ j.val) :
    skipIdx ⟨j.val + 1, hj1⟩ w = skipIdx j w ∧
    skipIdx j w ≠ j ∧
    skipIdx j w ≠ ⟨j.val + 1, hj1⟩ := by
  refine ⟨?_, skipIdx_ne j w, ?_⟩
  · ext; rw [skipIdx_val, skipIdx_val]; dsimp only; split_ifs <;> omega
  · intro h
    have hv := congrArg Fin.val h
    rw [skipIdx_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega

/-- Simplified 5-case evaluation of `cclGram F n v` under the zero-permanent condition
`v + (n : F) = 0` (`n ≥ 3`): diagonal entries are `-2 * v`, symmetric-transpose entries are `0`,
same-row or same-column entries are `-(v + 7)`, cross-shared entries are `1`, and disjoint entries
are `2`. -/
theorem cclGram_entry_of_add_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) {v : R}
    (hv : v + (n : R) = 0) (p q : OffDiagIdx n) :
    cclGram R n v p q =
      let i := p.1.1; let j := p.1.2; let k := q.1.1; let l := q.1.2
      if k = i ∧ l = j then -2 * v
      else if k = j ∧ l = i then 0
      else if (k = i ∧ l ≠ j) ∨ (l = j ∧ k ≠ i) then -(v + 7)
      else if (k = j ∧ l ≠ i) ∨ (l = i ∧ k ≠ j) then 1
      else 2 := by
  rw [cclGram_entry R hn v p q]
  have hn2 : ((n - 2 : ℕ) : R) = (n : R) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hn3 : ((n - 3 : ℕ) : R) = (n : R) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
  have hn_eq : (n : R) = -v := eq_neg_of_add_eq_zero_right hv
  have hdiag : (v + ((n - 2 : ℕ) : R)) ^ 2 + 2 * ((n - 2 : ℕ) : R) = -2 * v := by
    rw [hn2, hn_eq]; ring
  have hsame : 2 * (v + ((n - 2 : ℕ) : R)) + ((n - 3 : ℕ) : R) = -(v + 7) := by
    rw [hn2, hn3, hn_eq]; ring
  dsimp only
  rw [hdiag, hsame]

/-- The block-indexed version of `cclGram R n v` indexed by `Fin n × Fin (n - 1)` via `skipIdx`. -/
noncomputable def cclGramBlock (R : Type*) [CommRing R] (n : ℕ) (v : R) :
    Matrix (Fin n × Fin (n - 1)) (Fin n × Fin (n - 1)) R :=
  (cclGram R n v).submatrix
    (fun p => ⟨(p.1, skipIdx p.1 p.2), (skipIdx_ne p.1 p.2).symm⟩)
    (fun q => ⟨(q.1, skipIdx q.1 q.2), (skipIdx_ne q.1 q.2).symm⟩)

/-- **Unified Cai–Chen–Li Lemmas 4.1 & 4.2 (`cclGramBlock_colDiff_eq`):**
Whenever `v + (n : R) = 0`, `3 ≤ n`, and `i < j < n - 1`, the column-difference block
`G_{i, j + 1} - G_{i, j}` is **independent of `i`** and equals the explicit rank-1 outer product
`(e_{j - 1} - e_j) ⊗ (1, …, 1, -(v + 7) - 1, 1, …, 1)`. -/
theorem cclGramBlock_colDiff_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) {v : R}
    (hv : v + (n : R) = 0) {i j : Fin n} (hij : i.val < j.val) (hj1 : j.val + 1 < n)
    (u w : Fin (n - 1)) :
    cclGramBlock R n v (i, u) (⟨j.val + 1, hj1⟩, w) - cclGramBlock R n v (i, u) (j, w) =
      (if u.val + 1 = j.val then (1 : R) else if u.val = j.val then -1 else 0) *
      (if w.val = j.val then -(v + 7) - 1 else 1) := by
  let j1 : Fin n := ⟨j.val + 1, hj1⟩
  have hij_ne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hij
  have hij1_ne : j1 ≠ i := fun h => by
    have := congrArg Fin.val h; dsimp only [j1] at this; omega
  have hjj1 : j1 ≠ j := fun h => by
    have := congrArg Fin.val h; dsimp only [j1] at this; omega
  let x : Fin n := skipIdx i u
  have hxi : x ≠ i := skipIdx_ne i u
  simp only [cclGramBlock, Matrix.submatrix_apply]
  rw [cclGram_entry_of_add_eq_zero hn hv, cclGram_entry_of_add_eq_zero hn hv]
  dsimp only
  -- Split on `w.val = j.val` vs `w.val ≠ j.val`.
  by_cases hw : w.val = j.val
  · -- Case A: `w = j`: `skipIdx j w = j1`, `skipIdx j1 w = j`.
    obtain ⟨hsw0, hsw1⟩ := skipIdx_at_eq hj1 hw
    rw [hsw0, hsw1, ite_pos hw]
    change (if j1 = i ∧ j = x then -2 * v
      else if j1 = x ∧ j = i then 0
      else if (j1 = i ∧ j ≠ x) ∨ (j = x ∧ j1 ≠ i) then -(v + 7)
      else if (j1 = x ∧ j ≠ i) ∨ (j = i ∧ j1 ≠ x) then 1
      else 2) -
      (if j = i ∧ j1 = x then -2 * v
      else if j = x ∧ j1 = i then 0
      else if (j = i ∧ j1 ≠ x) ∨ (j1 = x ∧ j ≠ i) then -(v + 7)
      else if (j = x ∧ j1 ≠ i) ∨ (j1 = i ∧ j ≠ x) then 1
      else 2) =
      (if u.val + 1 = j.val then (1 : R) else if u.val = j.val then -1 else 0) * (-(v + 7) - 1)
    by_cases hxj : x = j
    · have hu1 : u.val + 1 = j.val := (skipIdx_eq_of_lt hij u).mp hxj
      rw [ite_pos hu1, one_mul, hxj]
      simp [hij_ne, hij1_ne, hjj1]
    · have hu1 : u.val + 1 ≠ j.val := fun h => hxj ((skipIdx_eq_of_lt hij u).mpr h)
      rw [ite_neg hu1]
      by_cases hxj1 : x = j1
      · have hu2 : u.val = j.val := by
          have := (skipIdx_eq_of_lt (show i.val < j1.val by dsimp only [j1]; omega) u).mp hxj1
          dsimp only [j1] at this; omega
        rw [ite_pos hu2, hxj1]
        simp [hij_ne, hij1_ne, hjj1.symm]
      · have hu2 : u.val ≠ j.val := fun h => hxj1 <| by
          apply (skipIdx_eq_of_lt (show i.val < j1.val by dsimp only [j1]; omega) u).mpr
          dsimp only [j1]; omega
        rw [ite_neg hu2, zero_mul]
        have hx_ne_j : j ≠ x := Ne.symm hxj
        have hx_ne_j1 : j1 ≠ x := Ne.symm hxj1
        simp [hij_ne, hij1_ne, hx_ne_j, hx_ne_j1]
  · -- Case B: `w ≠ j`: `skipIdx j1 w = skipIdx j w =: y`, and `y ∉ {j, j1}`.
    obtain ⟨hy_eq, hyj, hyj1⟩ := skipIdx_at_ne hj1 hw
    let y : Fin n := skipIdx j w
    have hyj' : y ≠ j := hyj
    have hyj1' : y ≠ j1 := hyj1
    rw [hy_eq, ite_neg hw, mul_one]
    change (if j1 = i ∧ y = x then -2 * v
      else if j1 = x ∧ y = i then 0
      else if (j1 = i ∧ y ≠ x) ∨ (y = x ∧ j1 ≠ i) then -(v + 7)
      else if (j1 = x ∧ y ≠ i) ∨ (y = i ∧ j1 ≠ x) then 1
      else 2) -
      (if j = i ∧ y = x then -2 * v
      else if j = x ∧ y = i then 0
      else if (j = i ∧ y ≠ x) ∨ (y = x ∧ j ≠ i) then -(v + 7)
      else if (j = x ∧ y ≠ i) ∨ (y = i ∧ j ≠ x) then 1
      else 2) =
      if u.val + 1 = j.val then 1 else if u.val = j.val then -1 else 0
    by_cases hxj : x = j
    · have hu1 : u.val + 1 = j.val := (skipIdx_eq_of_lt hij u).mp hxj
      rw [ite_pos hu1, hxj]
      by_cases hyi : y = i
      · simp [hij_ne, hij1_ne, hjj1, hyi, hij_ne.symm]
      · simp [hij_ne, hij1_ne, hjj1, hyj', hyi]; ring
    · have hu1 : u.val + 1 ≠ j.val := fun h => hxj ((skipIdx_eq_of_lt hij u).mpr h)
      rw [ite_neg hu1]
      by_cases hxj1 : x = j1
      · have hu2 : u.val = j.val := by
          have := (skipIdx_eq_of_lt (show i.val < j1.val by dsimp only [j1]; omega) u).mp hxj1
          dsimp only [j1] at this; omega
        rw [ite_pos hu2, hxj1]
        by_cases hyi : y = i
        · simp [hij_ne, hij1_ne, hjj1.symm, hyi, hij1_ne.symm]
        · simp [hij_ne, hij1_ne, hjj1.symm, hyj1', hyi]; ring
      · have hu2 : u.val ≠ j.val := fun h => hxj1 <| by
          apply (skipIdx_eq_of_lt (show i.val < j1.val by dsimp only [j1]; omega) u).mpr
          dsimp only [j1]; omega
        rw [ite_neg hu2]
        have hx_ne_j : j ≠ x := Ne.symm hxj
        have hx_ne_j1 : j1 ≠ x := Ne.symm hxj1
        by_cases hyx : y = x
        · simp [hij_ne, hij1_ne, hx_ne_j, hx_ne_j1, hyx]
        · by_cases hyi : y = i
          · simp [hij_ne, hij1_ne, hx_ne_j, hx_ne_j1, hyi]
          · simp [hij_ne, hij1_ne, hx_ne_j, hx_ne_j1, hyx, hyi]

/-- The `(n - 2) × (n - 2)` block-difference matrix `P*` of Cai–Chen–Li Section 4, obtained from
`cclGramBlock R n v` by adjacent block column differences and adjacent block row differences. -/
noncomputable def cclBlockDiff (R : Type*) [CommRing R] (n : ℕ) (v : R) :
    Matrix (Fin (n - 2) × Fin (n - 1)) (Fin (n - 2) × Fin (n - 1)) R :=
  Matrix.of fun ⟨r, u⟩ ⟨c, w⟩ =>
    (cclGramBlock R n v (⟨r.val + 1, by omega⟩, u) (⟨c.val + 2, by omega⟩, w) -
     cclGramBlock R n v (⟨r.val + 1, by omega⟩, u) (⟨c.val + 1, by omega⟩, w)) -
    (cclGramBlock R n v (⟨r.val, by omega⟩, u) (⟨c.val + 2, by omega⟩, w) -
     cclGramBlock R n v (⟨r.val, by omega⟩, u) (⟨c.val + 1, by omega⟩, w))

/-- `cclBlockDiff F n v` has rank at most `(cclGram F n v).rank` (and hence at most the Hessian
rank of `M_n^v`), proved by factoring `cclBlockDiff = L_row * cclGramBlock * R_col`. -/
theorem cclBlockDiff_rank_le_cclGram {F : Type*} [Field F] (n : ℕ) (v : F) :
    (cclBlockDiff F n v).rank ≤ (cclGram F n v).rank := by
  classical
  let L_row : Matrix (Fin (n - 2) × Fin (n - 1)) (Fin n × Fin (n - 1)) F :=
    Matrix.of fun ⟨r, u⟩ ⟨i, u'⟩ =>
      if u' = u then (if i.val = r.val + 1 then 1 else if i.val = r.val then -1 else 0) else 0
  let R_col : Matrix (Fin n × Fin (n - 1)) (Fin (n - 2) × Fin (n - 1)) F :=
    Matrix.of fun ⟨j, w'⟩ ⟨c, w⟩ =>
      if w' = w then (if j.val = c.val + 2 then 1 else if j.val = c.val + 1 then -1 else 0) else 0
  have hfac : cclBlockDiff F n v = L_row * cclGramBlock F n v * R_col := by
    ext ⟨r, u⟩ ⟨c, w⟩
    simp only [cclBlockDiff, Matrix.mul_apply, L_row, R_col, Matrix.of_apply, Fintype.sum_prod_type]
    -- Collapse the outer sum over `(j, w')` to `w' = w`, `j ∈ {c + 2, c + 1}`.
    have hR : ∀ j : Fin n,
        (∑ w' : Fin (n - 1),
          (∑ i : Fin n, ∑ u' : Fin (n - 1),
            (if u' = u then (if i.val = r.val + 1 then (1 : F) else if i.val = r.val then -1 else 0) else 0) *
              cclGramBlock F n v (i, u') (j, w')) *
          (if w' = w then (if j.val = c.val + 2 then 1 else if j.val = c.val + 1 then -1 else 0) else 0)) =
        (cclGramBlock F n v (⟨r.val + 1, by omega⟩, u) (j, w) -
         cclGramBlock F n v (⟨r.val, by omega⟩, u) (j, w)) *
        (if j.val = c.val + 2 then 1 else if j.val = c.val + 1 then -1 else 0) := by
      intro j
      rw [Finset.sum_eq_single w]
      · rw [ite_pos rfl]
        congr 1
        have hU : ∀ i : Fin n,
            (∑ u' : Fin (n - 1),
              (if u' = u then (if i.val = r.val + 1 then (1 : F) else if i.val = r.val then -1 else 0) else 0) *
                cclGramBlock F n v (i, u') (j, w)) =
            (if i.val = r.val + 1 then (1 : F) else if i.val = r.val then -1 else 0) *
              cclGramBlock F n v (i, u) (j, w) := by
          intro i
          rw [Finset.sum_eq_single u]
          · rw [ite_pos rfl]
          · intro u' _ hu'; rw [ite_neg hu', zero_mul]
          · intro h; exact absurd (Finset.mem_univ u) h
        simp_rw [hU]
        let i1 : Fin n := ⟨r.val + 1, by omega⟩
        let i0 : Fin n := ⟨r.val, by omega⟩
        have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
        have hi0_mem : i0 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ hi0_mem]
        have hrest : ∑ i ∈ (Finset.univ.erase i1).erase i0,
            (if i.val = r.val + 1 then (1 : F) else if i.val = r.val then -1 else 0) *
              cclGramBlock F n v (i, u) (j, w) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hne0 : i.val ≠ r.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hne1 : i.val ≠ r.val + 1 := fun h =>
              (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
            simp [hne0, hne1]
        rw [hrest, add_zero]
        have hv1 : i1.val = r.val + 1 := rfl
        have hv0 : i0.val = r.val := rfl
        have hv01 : i0.val ≠ r.val + 1 := by omega
        rw [ite_pos hv1, one_mul, ite_neg hv01, ite_pos hv0, neg_one_mul, sub_eq_add_neg]
      · intro w' _ hw'; rw [ite_neg hw', mul_zero]
      · intro h; exact absurd (Finset.mem_univ w) h
    simp_rw [hR]
    let j2 : Fin n := ⟨c.val + 2, by omega⟩
    let j1 : Fin n := ⟨c.val + 1, by omega⟩
    have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp only [j1, j2] at this; omega
    have hj1_mem : j1 ∈ Finset.univ.erase j2 := Finset.mem_erase.mpr ⟨hj12, Finset.mem_univ j1⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j2),
      ← Finset.add_sum_erase _ _ hj1_mem]
    have hrest : ∑ j ∈ (Finset.univ.erase j2).erase j1,
        (cclGramBlock F n v (⟨r.val + 1, by omega⟩, u) (j, w) -
         cclGramBlock F n v (⟨r.val, by omega⟩, u) (j, w)) *
        (if j.val = c.val + 2 then (1 : F) else if j.val = c.val + 1 then -1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hne1 : j.val ≠ c.val + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hne2 : j.val ≠ c.val + 2 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        simp [hne1, hne2]
    rw [hrest, add_zero]
    have hv2 : j2.val = c.val + 2 := rfl
    have hv1 : j1.val = c.val + 1 := rfl
    have hv12 : j1.val ≠ c.val + 2 := by omega
    rw [ite_pos hv2, mul_one, ite_neg hv12, ite_pos hv1, mul_neg_one]
    change (cclGramBlock F n v (⟨r.val + 1, by omega⟩, u) (j2, w) -
        cclGramBlock F n v (⟨r.val + 1, by omega⟩, u) (j1, w)) -
       (cclGramBlock F n v (⟨r.val, by omega⟩, u) (j2, w) -
        cclGramBlock F n v (⟨r.val, by omega⟩, u) (j1, w)) = _
    ring
  rw [hfac]
  have h1 : (L_row * cclGramBlock F n v * R_col).rank ≤ (cclGramBlock F n v).rank :=
    le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have h2 : (cclGramBlock F n v).rank ≤ (cclGram F n v).rank :=
    rank_submatrix_le _ _ _
  exact le_trans h1 h2

/-- `cclBlockDiff R n v` is strictly block lower-triangular whenever `v + (n : R) = 0` and `3 ≤ n`. -/
theorem cclBlockDiff_isBlockLowerTriangular {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) {v : R}
    (hv : v + (n : R) = 0) :
    ∀ (r c : Fin (n - 2)), r < c → ∀ u w, cclBlockDiff R n v (r, u) (c, w) = 0 := by
  intro r c hrc u w
  simp only [cclBlockDiff, Matrix.of_apply]
  have hlt1 : (⟨r.val + 1, by omega⟩ : Fin n).val < (⟨c.val + 1, by omega⟩ : Fin n).val := by
    exact Nat.add_lt_add_right hrc 1
  have hlt0 : (⟨r.val, by omega⟩ : Fin n).val < (⟨c.val + 1, by omega⟩ : Fin n).val := by
    dsimp only; omega
  have hc2 : (⟨c.val + 1, by omega⟩ : Fin n).val + 1 < n := by dsimp only; omega
  have h1 := cclGramBlock_colDiff_eq hn hv hlt1 hc2 u w
  have h0 := cclGramBlock_colDiff_eq hn hv hlt0 hc2 u w
  rw [h1, h0, sub_self]

/-- **Diagonal Block Rank Bound (`cclBlockDiff_diag_rank_ge`):**
When `4 ≤ n`, `v + (n : F) = 0`, `(2 : F) ≠ 0`, and `(-v ^ 2 - 11 * v - 34 : F) ≠ 0`, every
diagonal block of `cclBlockDiff F n v` has rank at least `n - 3`. -/
theorem cclBlockDiff_diag_rank_ge {F : Type*} [Field F] {n : ℕ} (hn : 4 ≤ n) {v : F}
    (hv : v + (n : F) = 0) (h2 : (2 : F) ≠ 0) (hpoly : (-v ^ 2 - 11 * v - 34 : F) ≠ 0)
    (r : Fin (n - 2)) :
    n - 3 ≤ (Matrix.of fun u w => cclBlockDiff F n v (r, u) (r, w)).rank := by
  let i : Fin n := ⟨r.val + 1, by omega⟩
  let i1 : Fin n := ⟨r.val + 2, by omega⟩
  let i0 : Fin n := ⟨r.val, by omega⟩
  let D_r : Matrix (Fin (n - 1)) (Fin (n - 1)) F :=
    Matrix.of fun u w => cclBlockDiff F n v (r, u) (r, w)
  let M_r : Matrix (Fin (n - 1)) (Fin (n - 1)) F :=
    Matrix.of fun u w => cclGramBlock F n v (i, u) (i1, w) - cclGramBlock F n v (i, u) (i, w)
  let E_r : Matrix (Fin (n - 1)) (Fin (n - 1)) F :=
    Matrix.of fun u w => cclGramBlock F n v (i0, u) (i1, w) - cclGramBlock F n v (i0, u) (i, w)
  have hD_eq : D_r = M_r - E_r := by
    ext u w; rfl
  -- Step 1: `E_r.rank ≤ 1` directly from `cclGramBlock_colDiff_eq`!
  have hE_rank : E_r.rank ≤ 1 := by
    let rowV : Fin (n - 1) → F :=
      fun u => if u.val + 1 = i.val then 1 else if u.val = i.val then -1 else 0
    let colV : Fin (n - 1) → F :=
      fun w => if w.val = i.val then -(v + 7) - 1 else 1
    have hE_eq : E_r = Matrix.vecMulVec rowV colV := by
      ext u w
      simp only [E_r, Matrix.of_apply, Matrix.vecMulVec_apply, rowV, colV]
      have hlt : i0.val < i.val := by dsimp only [i0, i]; omega
      have hi2 : i.val + 1 < n := by dsimp only [i]; omega
      exact cclGramBlock_colDiff_eq (by omega) hv hlt hi2 u w
    rw [hE_eq]
    exact rank_vecMulVec_le_one rowV colV
  -- Step 2: The `(n - 2) × (n - 2)` principal submatrix of `M_r` skipping index `i` has
  -- constant diagonal `b - a` and constant off-diagonal `2 - b`, with nonzero determinant!
  let piv : Fin (n - 1) := ⟨r.val + 1, by omega⟩
  let emb : Fin (n - 2) → Fin (n - 1) := skipIdx piv
  let N_r : Matrix (Fin (n - 2)) (Fin (n - 2)) F := M_r.submatrix emb emb
  let a : F := -2 * v
  let b : F := -(v + 7)
  have hN_eq : N_r = Matrix.of fun s t : Fin (n - 2) => if s = t then b - a else 2 - b := by
    ext s t
    let u := emb s
    let w := emb t
    have hu_ne : u.val ≠ i.val := by
      intro h; exact skipIdx_ne piv s (Fin.ext h)
    have hw_ne : w.val ≠ i.val := by
      intro h; exact skipIdx_ne piv t (Fin.ext h)
    have hi2 : i.val + 1 < n := by dsimp only [i]; omega
    have hii1 : i1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i, i1] at this; omega
    obtain ⟨hsw_eq, hwy_i, hwy_i1⟩ := skipIdx_at_ne hi2 hw_ne
    obtain ⟨hsu_eq, hux_i, hux_i1⟩ := skipIdx_at_ne hi2 hu_ne
    have hst_iff : skipIdx i u = skipIdx i w ↔ s = t := by
      constructor
      · intro h; exact skipIdx_injective piv (skipIdx_injective i h)
      · intro h; subst h; rfl
    have hM1 : cclGramBlock F n v (i, u) (i1, w) = if s = t then b else 2 := by
      simp only [cclGramBlock, Matrix.submatrix_apply]
      rw [cclGram_entry_of_add_eq_zero (by omega) hv]
      dsimp only
      change (if i1 = i ∧ skipIdx i1 w = skipIdx i u then -2 * v
        else if i1 = skipIdx i u ∧ skipIdx i1 w = i then 0
        else if (i1 = i ∧ skipIdx i1 w ≠ skipIdx i u) ∨ (skipIdx i1 w = skipIdx i u ∧ i1 ≠ i) then -(v + 7)
        else if (i1 = skipIdx i u ∧ skipIdx i1 w ≠ i) ∨ (skipIdx i1 w = i ∧ i1 ≠ skipIdx i u) then 1
        else 2) = if s = t then b else 2
      have hsw_eq' : skipIdx i1 w = skipIdx i w := hsw_eq
      have hux_i1' : i1 ≠ skipIdx i u := Ne.symm hux_i1
      rw [hsw_eq']
      by_cases hst : s = t
      · have hxy : skipIdx i w = skipIdx i u := (hst_iff.mpr hst).symm
        simp [hii1, hxy, hst, b, hux_i1']
      · have hxy : skipIdx i w ≠ skipIdx i u := fun h => hst (hst_iff.mp h.symm)
        simp [hii1, hxy, hst, hwy_i, hux_i1']
    have hM0 : cclGramBlock F n v (i, u) (i, w) = if s = t then a else b := by
      simp only [cclGramBlock, Matrix.submatrix_apply]
      rw [cclGram_entry_of_add_eq_zero (by omega) hv]
      dsimp only
      by_cases hst : s = t
      · have hxy : skipIdx i w = skipIdx i u := (hst_iff.mpr hst).symm
        simp [hxy, hst, a]
      · have hxy : skipIdx i w ≠ skipIdx i u := fun h => hst (hst_iff.mp h.symm)
        simp [hxy, hst, b, Ne.symm hux_i]
    change cclGramBlock F n v (i, u) (i1, w) - cclGramBlock F n v (i, u) (i, w) =
      if s = t then b - a else 2 - b
    rw [hM1, hM0]
    by_cases hst : s = t <;> simp [hst]
  have hN_det : N_r.det = (-v ^ 2 - 11 * v - 34) * (-16 : F) ^ (n - 3) := by
    rw [hN_eq, det_constDiag_constOffDiag (by omega : 1 ≤ n - 2)]
    have hn3 : ((n - 2 - 1 : ℕ) : F) = -v - 3 := by
      have hsub : n - 2 - 1 = n - 3 := by omega
      rw [hsub, Nat.cast_sub (by omega : 3 ≤ n)]
      have hn_eq : (n : F) = -v := eq_neg_of_add_eq_zero_right hv
      rw [hn_eq]; norm_num
    have hexp : n - 2 - 1 = n - 3 := by omega
    rw [hn3, hexp]
    dsimp only [a, b]
    ring
  have hN_det_ne : N_r.det ≠ 0 := by
    rw [hN_det]
    refine mul_ne_zero hpoly (pow_ne_zero _ ?_)
    have h16 : (-16 : F) = -(2 ^ 4) := by ring
    rw [h16]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  have hN_rank : N_r.rank = n - 2 := rank_eq_card_of_det_ne_zero N_r hN_det_ne
  have hM_rank : n - 2 ≤ M_r.rank := by
    rw [← hN_rank]
    exact rank_submatrix_le M_r emb emb
  have hsub := rank_sub_ge_rank_sub_rank M_r E_r
  rw [← hD_eq] at hsub
  change n - 3 ≤ D_r.rank
  omega

/-- **Master Bordered-Identity Hessian Rank Theorem (`ccl_hessian_rank_ge_of_det_ne_zero`):**
For every field `F` with `(2 : F) ≠ 0`, every `n : ℕ`, and every `v : F` satisfying
`v + (n : F) = 0` and `(-v ^ 2 - 11 * v - 34 : F) ≠ 0`:
`(n - 2) * (n - 3) ≤ (formalHessian (permPoly F (n + 1)) (Function.uncurry (cclMatrix F n v))).rank`. -/
theorem ccl_hessian_rank_ge_of_det_ne_zero {F : Type*} [Field F] {n : ℕ} {v : F}
    (hv : v + (n : F) = 0) (h2 : (2 : F) ≠ 0) (hpoly : (-v ^ 2 - 11 * v - 34 : F) ≠ 0) :
    (n - 2) * (n - 3) ≤
      (formalHessian (permPoly F (n + 1)) (Function.uncurry (cclMatrix F n v))).rank := by
  by_cases hn : 4 ≤ n
  · have h1 : (n - 2) * (n - 3) ≤ (cclBlockDiff F n v).rank := by
      have hsum := blockLowerTriangular_rank_ge_sum (cclBlockDiff F n v)
        (cclBlockDiff_isBlockLowerTriangular (by omega) hv)
      have hge : ∑ _r : Fin (n - 2), (n - 3) ≤
          ∑ r : Fin (n - 2), (Matrix.of fun u w => cclBlockDiff F n v (r, u) (r, w)).rank :=
        Finset.sum_le_sum fun r _ => cclBlockDiff_diag_rank_ge hn hv h2 hpoly r
      have hconst : ∑ _r : Fin (n - 2), (n - 3) = (n - 2) * (n - 3) := by
        simp [Finset.sum_const, smul_eq_mul]
      omega
    exact le_trans h1 (le_trans (cclBlockDiff_rank_le_cclGram n v)
      (cclGram_rank_le_hessian_rank n v))
  · have h0 : (n - 2) * (n - 3) = 0 := by
      have : n - 3 = 0 := by omega
      simp [this]
    rw [h0]
    exact Nat.zero_le _

/-! ## Section 3: Theorem 2.3, Index-Corrected Corollary 2.4, Prime Witnesses & All `char ≠ 2` -/

/-- **Cai–Chen–Li Theorem 2.3 (Case i, `v = 1`):**
Over any field `F` with `(2 : F) ≠ 0` and `(23 : F) ≠ 0`, whenever `(n : F) = -1`, the bordered
matrix `M_n^1` has `perm(M_n^1) = 0` and Hessian rank at least `(n - 2) * (n - 3)`. -/
theorem ccl_thm2_3_case1 {F : Type*} [Field F] {n : ℕ}
    (h2 : (2 : F) ≠ 0) (h23 : (23 : F) ≠ 0) (hn : (n : F) = -1) :
    Matrix.permanent (cclMatrix F n 1) = 0 ∧
      (n - 2) * (n - 3) ≤
        (formalHessian (permPoly F (n + 1)) (Function.uncurry (cclMatrix F n 1))).rank := by
  have hv : (1 : F) + (n : F) = 0 := by rw [hn]; ring
  have hpoly : (-(1 : F) ^ 2 - 11 * 1 - 34 : F) ≠ 0 := by
    have h46 : (-(1 : F) ^ 2 - 11 * 1 - 34 : F) = -(2 * 23) := by ring
    rw [h46]
    exact neg_ne_zero.mpr (mul_ne_zero h2 h23)
  exact ⟨by rw [perm_cclMatrix, hv], ccl_hessian_rank_ge_of_det_ne_zero hv h2 hpoly⟩

/-- **Cai–Chen–Li Theorem 2.3 (Case ii, `v = 2`):**
Over any field `F` with `(2 : F) ≠ 0`, `(3 : F) ≠ 0`, and `(5 : F) ≠ 0`, whenever `(n : F) = -2`,
the bordered matrix `M_n^2` has `perm(M_n^2) = 0` and Hessian rank at least `(n - 2) * (n - 3)`. -/
theorem ccl_thm2_3_case2 {F : Type*} [Field F] {n : ℕ}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (hn : (n : F) = -2) :
    Matrix.permanent (cclMatrix F n 2) = 0 ∧
      (n - 2) * (n - 3) ≤
        (formalHessian (permPoly F (n + 1)) (Function.uncurry (cclMatrix F n 2))).rank := by
  have hv : (2 : F) + (n : F) = 0 := by rw [hn]; ring
  have hpoly : (-(2 : F) ^ 2 - 11 * 2 - 34 : F) ≠ 0 := by
    have h60 : (-(2 : F) ^ 2 - 11 * 2 - 34 : F) = -(2 * 2 * 3 * 5) := by ring
    rw [h60]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h5)
  exact ⟨by rw [perm_cclMatrix, hv], ccl_hessian_rank_ge_of_det_ne_zero hv h2 hpoly⟩

/-- **Index-Corrected Cai–Chen–Li Corollary 2.4 (Case i, `v = 1`):**
Because `M_n^1` is an `(n + 1) × (n + 1)` matrix, every size-`m` affine determinantal
representation of `permPoly F (n + 1)` satisfies `(n - 2) * (n - 3) ≤ 2 * m` (and thus
`(n - 2) * (n - 3) / 2 ≤ m`) whenever `(2 : F) ≠ 0`, `(23 : F) ≠ 0`, and `(n : F) = -1`. -/
theorem ccl_cor2_4_case1 {F : Type*} [Field F] {n m : ℕ}
    (h2 : (2 : F) ≠ 0) (h23 : (23 : F) ≠ 0) (hn : (n : F) = -1)
    (hrep : HasDetRep F (permPoly F (n + 1)) m) :
    (n - 2) * (n - 3) ≤ 2 * m := by
  rcases hrep with ⟨rep⟩
  obtain ⟨hperm, hrank⟩ := ccl_thm2_3_case1 h2 h23 hn
  have hzero : MvPolynomial.eval (Function.uncurry (cclMatrix F n 1)) (permPoly F (n + 1)) = 0 := by
    rw [eval_permPoly]; exact hperm
  exact le_trans hrank (two_mul_ge_hessian_rank_of_affineDetRep rep _ hzero)

/-- **Index-Corrected Cai–Chen–Li Corollary 2.4 (Case ii, `v = 2`):**
Whenever `(2 : F) ≠ 0`, `(3 : F) ≠ 0`, `(5 : F) ≠ 0`, and `(n : F) = -2`, every size-`m` affine
determinantal representation of `permPoly F (n + 1)` satisfies `(n - 2) * (n - 3) ≤ 2 * m`. -/
theorem ccl_cor2_4_case2 {F : Type*} [Field F] {n m : ℕ}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (hn : (n : F) = -2)
    (hrep : HasDetRep F (permPoly F (n + 1)) m) :
    (n - 2) * (n - 3) ≤ 2 * m := by
  rcases hrep with ⟨rep⟩
  obtain ⟨hperm, hrank⟩ := ccl_thm2_3_case2 h2 h3 h5 hn
  have hzero : MvPolynomial.eval (Function.uncurry (cclMatrix F n 2)) (permPoly F (n + 1)) = 0 := by
    rw [eval_permPoly]; exact hperm
  exact le_trans hrank (two_mul_ge_hessian_rank_of_affineDetRep rep _ hzero)

/-- **Explicit `p = 23` Degeneracy & `M_n^2` Recovery Witness:**
Over `ZMod 23`, the `M_n^1` determinant factor `-46` vanishes identically, whereas `M_n^2` has
nonzero factor `-60 = 9 ≠ 0` and certifies `(n - 2) * (n - 3) ≤ 2 * m` for `perm_{n+1}` whenever
`(n : ZMod 23) = -2`. -/
theorem ccl_p23_degeneracy_and_recovery {n m : ℕ} (hn : (n : ZMod 23) = -2)
    (hrep : HasDetRep (ZMod 23) (permPoly (ZMod 23) (n + 1)) m) :
    ((-46 : ZMod 23) = 0) ∧ ((-60 : ZMod 23) ≠ 0) ∧ (n - 2) * (n - 3) ≤ 2 * m := by
  have h2 : (2 : ZMod 23) ≠ 0 := by decide
  have h3 : (3 : ZMod 23) ≠ 0 := by decide
  have h5 : (5 : ZMod 23) ≠ 0 := by decide
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact ⟨by decide, by decide, ccl_cor2_4_case2 h2 h3 h5 hn hrep⟩

/-- **Explicit `p = 3` Degeneracy & `M_n^1` Recovery Witness:**
Over `ZMod 3`, the `M_n^2` determinant factor `-60` vanishes identically, whereas `M_n^1` has
nonzero factor `-46 = 2 ≠ 0` and certifies `(n - 2) * (n - 3) ≤ 2 * m` for `perm_{n+1}` whenever
`(n : ZMod 3) = -1`. -/
theorem ccl_p3_degeneracy_and_recovery {n m : ℕ} (hn : (n : ZMod 3) = -1)
    (hrep : HasDetRep (ZMod 3) (permPoly (ZMod 3) (n + 1)) m) :
    ((-60 : ZMod 3) = 0) ∧ ((-46 : ZMod 3) ≠ 0) ∧ (n - 2) * (n - 3) ≤ 2 * m := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h23 : (23 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨by decide, by decide, ccl_cor2_4_case1 h2 h23 hn hrep⟩

/-- **Explicit `p = 5` Degeneracy & `M_n^1` Recovery Witness:**
Over `ZMod 5`, the `M_n^2` determinant factor `-60` vanishes identically, whereas `M_n^1` has
nonzero factor `-46 = 4 ≠ 0` and certifies `(n - 2) * (n - 3) ≤ 2 * m` for `perm_{n+1}` whenever
`(n : ZMod 5) = -1`. -/
theorem ccl_p5_degeneracy_and_recovery {n m : ℕ} (hn : (n : ZMod 5) = -1)
    (hrep : HasDetRep (ZMod 5) (permPoly (ZMod 5) (n + 1)) m) :
    ((-60 : ZMod 5) = 0) ∧ ((-46 : ZMod 5) ≠ 0) ∧ (n - 2) * (n - 3) ≤ 2 * m := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h23 : (23 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by decide, by decide, ccl_cor2_4_case1 h2 h23 hn hrep⟩

/-- **Permanent Padding Monotonicity (`hasDetRep_permPoly_mono`):**
If `k ≤ N`, any size-`m` affine determinantal representation of `permPoly R N` restricts (by
substituting the identity matrix in the trailing `(N - k) × (N - k)` block and `0` in the
off-diagonal blocks) to a size-`m` affine determinantal representation of `permPoly R k`. -/
theorem hasDetRep_permPoly_mono {R : Type*} [CommRing R] {k N m : ℕ} (hkN : k ≤ N)
    (hrep : HasDetRep R (permPoly R N) m) :
    HasDetRep R (permPoly R k) m := by
  classical
  rcases hrep with ⟨rep⟩
  -- Define the specialization map `spec : Fin N × Fin N → MvPolynomial (Fin k × Fin k) R`:
  -- upper-left `k × k` block gets `X (i, j)`, lower-right `(N - k) × (N - k)` gets `δ_{i,j}`,
  -- and cross blocks get `0`.
  let emb : Fin k → Fin N := fun a => ⟨a.val, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let spec : (Fin N × Fin N) → MvPolynomial (Fin k × Fin k) R := fun ⟨i, j⟩ =>
    if hi : i.val < k then
      if hj : j.val < k then MvPolynomial.X (⟨i.val, hi⟩, ⟨j.val, hj⟩) else 0
    else if hj : j.val < k then 0
    else if i = j then 1 else 0
  -- Show `aeval spec (permPoly R N) = permPoly R k`.
  have hperm_spec : MvPolynomial.aeval spec (permPoly R N) = permPoly R k := by
    simp only [permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply, map_sum, map_prod,
      MvPolynomial.aeval_X]
    -- Lift any `τ : Equiv.Perm (Fin k)` to `liftPerm τ : Equiv.Perm (Fin N)` fixing `i ≥ k`.
    let liftPerm : Equiv.Perm (Fin k) → Equiv.Perm (Fin N) := fun τ =>
      { toFun := fun i => if hi : i.val < k then emb (τ ⟨i.val, hi⟩) else i
        invFun := fun i => if hi : i.val < k then emb (τ.symm ⟨i.val, hi⟩) else i
        left_inv := fun i => by
          by_cases hi : i.val < k
          · simp [hi, emb]
          · simp [hi]
        right_inv := fun i => by
          by_cases hi : i.val < k
          · simp [hi, emb]
          · simp [hi] }
    have hlift_inj : Function.Injective liftPerm := by
      intro τ1 τ2 h
      refine Equiv.ext fun a => ?_
      have hv := Equiv.congr_fun h (emb a)
      simp only [liftPerm, Equiv.coe_fn_mk, emb, a.isLt, ↓reduceDIte] at hv
      exact hemb_inj hv
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftPerm))]
    · rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      -- Split product over `Fin N` into `i.val < k` (`emb` image) and `i.val ≥ k` (all `1`).
      have hsplit : Finset.univ.image emb ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
      rw [← Finset.prod_subset hsplit]
      · rw [Finset.prod_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.prod_congr rfl fun a _ => ?_
        simp only [liftPerm, Equiv.coe_fn_mk, spec, emb, a.isLt, (τ a).isLt, ↓reduceDIte]
      · intro i _ hi_not
        have hge : ¬ i.val < k := fun h => hi_not (Finset.mem_image.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [liftPerm, Equiv.coe_fn_mk, spec, hge, ↓reduceDIte, ↓reduceIte]
    · intro σ _ hσ_not
      -- If `σ` is not in the image of `liftPerm`, some `i ≥ k` has `σ i ≠ i` (or `σ i < k`), making
      -- the product vanish!
      by_contra hprod_ne
      apply hσ_not
      have hfix_ge : ∀ i : Fin N, ¬ i.val < k → σ i = i := by
        intro i hge
        have hne0 : spec (σ i, i) ≠ 0 := fun h => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h)
        dsimp only [spec] at hne0
        by_cases hs : (σ i).val < k
        · simp [hs, hge] at hne0
        · simp only [hs, hge, ↓reduceDIte] at hne0
          by_contra hne
          simp [hne] at hne0
      have hlt_closed : ∀ i : Fin N, i.val < k → (σ i).val < k := by
        intro i hi
        by_contra hge
        have hfix := hfix_ge (σ i) hge
        have heq : σ i = i := σ.injective hfix
        rw [heq] at hge
        exact hge hi
      have hinv_closed : ∀ i : Fin N, i.val < k → (σ.symm i).val < k := by
        intro i hi
        by_contra hge
        have hfix := hfix_ge (σ.symm i) hge
        rw [Equiv.apply_symm_apply] at hfix
        rw [← hfix] at hge
        exact hge hi
      let τ : Equiv.Perm (Fin k) :=
        { toFun := fun a => ⟨(σ (emb a)).val, hlt_closed (emb a) a.isLt⟩
          invFun := fun a => ⟨(σ.symm (emb a)).val, hinv_closed (emb a) a.isLt⟩
          left_inv := fun a => Fin.ext (by
            change (σ.symm (σ (emb a))).val = a.val
            rw [Equiv.symm_apply_apply])
          right_inv := fun a => Fin.ext (by
            change (σ (σ.symm (emb a))).val = a.val
            rw [Equiv.apply_symm_apply]) }
      refine Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, Equiv.ext fun i => ?_⟩
      by_cases hi : i.val < k
      · simp only [liftPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte, τ, emb]
      · simp only [liftPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact (hfix_ge i hi).symm
  -- Build the specialized affine determinantal representation of `permPoly R k`.
  refine ⟨{
    constPart := Matrix.of fun r c =>
      rep.constPart r c + ∑ i : Fin N, if i.val < k then 0 else rep.linPart (r, c) (i, i)
    linPart := fun p q => rep.linPart p (emb q.1, emb q.2)
    det_eq := by
      have hdet := congrArg (MvPolynomial.aeval spec) rep.det_eq
      rw [hperm_spec] at hdet
      rw [← hdet]
      simp only [Matrix.det_apply, Matrix.of_apply, map_sum, map_zsmul, map_prod, Units.smul_def]
      refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun r _ => ?_)
      simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X]
      rw [add_assoc]
      congr 1
      -- Split `∑ s : Fin N × Fin N, C (linPart s) * spec s` into upper-left `k × k` block and trailing diagonal!
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hrow : ∀ i : Fin N,
          (∑ j : Fin N, MvPolynomial.C (rep.linPart (σ r, r) (i, j)) * spec (i, j)) =
          if hi : i.val < k then
            ∑ b : Fin k, MvPolynomial.C (rep.linPart (σ r, r) (emb ⟨i.val, hi⟩, emb b)) *
              MvPolynomial.X (⟨i.val, hi⟩, b)
          else MvPolynomial.C (rep.linPart (σ r, r) (i, i)) := by
        intro i
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          have hsub : Finset.univ.image emb ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [spec, hi, emb, b.isLt, ↓reduceDIte]
          · intro j _ hj_not
            have hge : ¬ j.val < k := fun h =>
              hj_not (Finset.mem_image.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp only [spec, hi, hge, ↓reduceDIte, mul_zero]
        · simp only [hi, ↓reduceDIte]
          rw [Finset.sum_eq_single i]
          · simp only [spec, hi, ↓reduceDIte, ↓reduceIte, mul_one]
          · intro j _ hji
            by_cases hj : j.val < k
            · simp only [spec, hi, hj, ↓reduceDIte, mul_zero]
            · simp only [spec, hi, hj, ↓reduceDIte, Ne.symm hji, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hrow]
      -- Split the outer sum over `i : Fin N` on the RHS into `i.val < k` and `i.val ≥ k`!
      conv_rhs =>
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < k),
          add_comm]
      congr 1
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < k <;> simp [hi]
      · have hfilt : Finset.univ.filter (fun i : Fin N => i.val < k) = Finset.univ.image emb := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
        rw [hfilt, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · rfl
        · exact absurd a.isLt h
  }⟩

/-- **Universal Odd-Prime Characteristic Quadratic Lower Bound (`ccl_quadratic_lower_bound_odd_prime`):**
For **every** odd prime `p`, **every** field `F` of characteristic `p`, and **every** `N m : ℕ`
(uniformly covering `p = 3`, `p = 5`, `p = 23`, and all other odd primes), every size-`m` affine
determinantal representation of `permPoly F N` satisfies `(N - p - 2) * (N - p - 3) ≤ 2 * m`. -/
theorem ccl_quadratic_lower_bound_odd_prime {F : Type*} [Field F] {p : ℕ}
    [CharP F p] (hp : Nat.Prime p) (hp2 : p ≠ 2) {N m : ℕ}
    (hrep : HasDetRep F (permPoly F N) m) :
    (N - p - 2) * (N - p - 3) ≤ 2 * m := by
  have h2F : (2 : F) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  by_cases hp23 : p = 23
  · -- Use `M_n^2` with `n = 23 * q - 2` where `q = (N + 1) / 23`.
    subst hp23
    by_cases hN : N < 23
    · have h0 : N - 23 - 2 = 0 := by omega
      rw [h0, zero_mul]; exact Nat.zero_le _
    · let q : ℕ := (N + 1) / 23
      have hq1 : 1 ≤ q := by
        dsimp only [q]; omega
      let n : ℕ := 23 * q - 2
      have hn_le : n + 1 ≤ N := by
        dsimp only [n, q]; omega
      have hn_ge : N - 23 ≤ n := by
        dsimp only [n, q]; omega
      have hn_cast : (n : F) = -2 := by
        have hadd : n + 2 = 23 * q := by dsimp only [n]; omega
        have hzero : ((n + 2 : ℕ) : F) = 0 := by
          rw [hadd, Nat.cast_mul, CharP.cast_eq_zero F 23, zero_mul]
        push_cast at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      have h3F : (3 : F) ≠ 0 := fun h => by
        have hdvd := (CharP.cast_eq_zero_iff F 23 3).mp (by simpa using h)
        omega
      have h5F : (5 : F) ≠ 0 := fun h => by
        have hdvd := (CharP.cast_eq_zero_iff F 23 5).mp (by simpa using h)
        omega
      have hsub := ccl_cor2_4_case2 h2F h3F h5F hn_cast (hasDetRep_permPoly_mono hn_le hrep)
      have hmono : (N - 23 - 2) * (N - 23 - 3) ≤ (n - 2) * (n - 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact le_trans hmono hsub
  · -- Use `M_n^1` with `n = p * q - 1` where `q = N / p`.
    by_cases hN : N < p
    · have h0 : N - p - 2 = 0 := by omega
      rw [h0, zero_mul]; exact Nat.zero_le _
    · let q : ℕ := N / p
      have hq1 : 1 ≤ q := Nat.div_pos (by omega) hp.pos
      let n : ℕ := p * q - 1
      have hpq_ge : p ≤ p * q := Nat.le_mul_of_pos_right p hq1
      have hpq_le : p * q ≤ N := Nat.mul_div_le N p
      have hn_le : n + 1 ≤ N := by
        have h2p : 2 ≤ p := hp.two_le
        dsimp only [n]; omega
      have hn_ge : N - p ≤ n := by
        have hrem : N < p * q + p := by
          dsimp only [q]
          have := Nat.lt_div_mul_add hp.pos (a := N)
          linarith
        dsimp only [n]; omega
      have hn_cast : (n : F) = -1 := by
        have hadd : n + 1 = p * q := by
          have h2p : 2 ≤ p := hp.two_le
          dsimp only [n]; omega
        have hzero : ((n + 1 : ℕ) : F) = 0 := by
          rw [hadd, Nat.cast_mul, CharP.cast_eq_zero F p, zero_mul]
        push_cast at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      have h23F : (23 : F) ≠ 0 := fun h => by
        have hdvd : p ∣ 23 := (CharP.cast_eq_zero_iff F p 23).mp (by simpa using h)
        have h23p : Nat.Prime 23 := by decide
        rcases h23p.eq_one_or_self_of_dvd p hdvd with rfl | rfl
        · exact hp.ne_one rfl
        · exact hp23 rfl
      have hsub := ccl_cor2_4_case1 h2F h23F hn_cast (hasDetRep_permPoly_mono hn_le hrep)
      have hmono : (N - p - 2) * (N - p - 3) ≤ (n - 2) * (n - 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact le_trans hmono hsub

/-- **Characteristic-0 Quadratic Lower Bound (`ccl_quadratic_lower_bound_charZero`):**
Over every field `F` of characteristic `0`, choosing `v = -(n : F)` in `cclMatrix F n v` makes
`perm(M_n^{-n}) = 0` and gives determinant factor `-(n^2 - 11 n + 34) ≠ 0` (since
`4(n^2 - 11 n + 34) = (2 n - 11)^2 + 15 > 0` for all `n : ℕ`), yielding `(n - 2) * (n - 3) ≤ 2 * m`
for every size-`m` affine determinantal representation of `permPoly F (n + 1)`. -/
theorem ccl_quadratic_lower_bound_charZero {F : Type*} [Field F] [CharZero F] {n m : ℕ}
    (hrep : HasDetRep F (permPoly F (n + 1)) m) :
    (n - 2) * (n - 3) ≤ 2 * m := by
  rcases hrep with ⟨rep⟩
  let v : F := -(n : F)
  have hv : v + (n : F) = 0 := by dsimp only [v]; ring
  have h2F : (2 : F) ≠ 0 := by norm_num
  have hpoly : (-v ^ 2 - 11 * v - 34 : F) ≠ 0 := by
    have hz : ((n : ℤ) ^ 2 - 11 * (n : ℤ) + 34 : ℤ) ≠ 0 := by
      have hsq : 0 ≤ (2 * (n : ℤ) - 11) ^ 2 := sq_nonneg _
      have hpos : 0 < 4 * ((n : ℤ) ^ 2 - 11 * (n : ℤ) + 34) := by linarith
      omega
    have hcast : (-v ^ 2 - 11 * v - 34 : F) =
        -(((n : ℤ) ^ 2 - 11 * (n : ℤ) + 34 : ℤ) : F) := by
      dsimp only [v]; push_cast; ring
    rw [hcast]
    exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hz)
  have hrank := ccl_hessian_rank_ge_of_det_ne_zero hv h2F hpoly
  have hzero : MvPolynomial.eval (Function.uncurry (cclMatrix F n v)) (permPoly F (n + 1)) = 0 := by
    rw [eval_permPoly, perm_cclMatrix, hv]
  exact le_trans hrank (two_mul_ge_hessian_rank_of_affineDetRep rep _ hzero)

/-- **Combined Euler-Obstruction vs. Cai–Chen–Li Dichotomy (`euler_cap_vs_ccl_lower_bound`):**
For any field `F` of odd prime characteristic `p` and any `N ≥ 1` with `p ∣ (N - 1)`:
1. Every nonzero matrix `A : Matrix (Fin N) (Fin N) F` satisfies the strict Euler rank ceiling
   `(formalHessian (permPoly F N) (Function.uncurry A)).rank ≤ N ^ 2 - 1 < N ^ 2` (so full-rank `N²`
   Hessian arguments are impossible over `F`);
2. Nevertheless, Cai–Chen–Li's truncated off-diagonal Gram construction certifies the quadratic
   lower bound `(N - p - 2) * (N - p - 3) ≤ 2 * m` for every size-`m` affine determinantal
   representation of `permPoly F N`. -/
theorem euler_cap_vs_ccl_lower_bound {F : Type*} [Field F] {p : ℕ}
    [CharP F p] (hp : Nat.Prime p) (hp2 : p ≠ 2) {N m : ℕ} (hN : 1 ≤ N) (hdvd : p ∣ N - 1)
    (hrep : HasDetRep F (permPoly F N) m) :
    (∀ A : Matrix (Fin N) (Fin N) F, A ≠ 0 →
      (formalHessian (permPoly F N) (Function.uncurry A)).rank ≤ N ^ 2 - 1) ∧
    (N - p - 2) * (N - p - 3) ≤ 2 * m :=
  ⟨fun A hA => perm_hessian_rank_le_sq_sub_one_of_dvd hN hdvd A hA,
   ccl_quadratic_lower_bound_odd_prime hp hp2 hrep⟩

end PNP.CaiChenLiCharNe2DetLowerBoundTheorem
