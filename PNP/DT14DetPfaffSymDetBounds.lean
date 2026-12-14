/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.ZMod.Basic
import PNP.DT14SymDetBasisCore

/-!
# Section 4 Applications (Part I): Determinants, Pfaffians, and Symmetric Determinants

This module formalizes Examples 4.1–4.3 and Tables 1–3 of Harm Derksen and Zach Teitler,
*Lower bound for ranks of invariant forms* (*Journal of Pure and Applied Algebra* **219**(12):5429–5441,
2015, `https://doi.org/10.1016/j.jpaa.2015.05.025`, `https://arxiv.org/abs/1409.0061`), along with
the shared rectangular matrix-action and bilinear orbit-span helpers reused by Examples 4.4–4.5.

## Main Contents

1. **Shared Helpers:**
   - `matLRMatrix`, `matLRMatrix_mul`, `matLRMatrix_one`, `actForm_matLRMatrix_X`, `rectSuccEmb`,
     and `mem_submodule_X_of_bilinear_orbit`.
2. **Section 1 — Example 4.1 (`det_n`):**
   - `SL_n × SL_n` invariance of `detPoly K n`, `pderiv (0, 0) (detPoly K (m + 1))` matching
     `detPoly K m`, `example4_1_det_lower_bound` (`C(2n, n) - C(2n - 2, n - 1) ≤ cr ≤ sr ≤ r`),
     `example4_1_det_degree_exact`, `example4_1_asymptotic_ratio_identity`, and
     `example4_1_table1_values`.
3. **Section 2 — Example 4.2 (`pf_n`):**
   - `example4_2_pfaffian_lower_bound` (`3 * 2^(2n - 3) ≤ cr ≤ sr ≤ r` for `2 ≤ n`),
     `example4_2_last_edge_index_witness` (0-indexed `(2n - 2, 2n - 1)`),
     `example4_2_pf1_boundary_witness` (`pf_1 = x_{0,1}` has rank `1 < 3/2`), and
     `example4_2_table2_values`.
4. **Section 3 — Example 4.3 (`sdet_n`):**
   - `example4_3_sdet_lower_bound` (`C_{n + 1} - C_n ≤ cr ≤ sr ≤ r` for `1 ≤ n`),
     `example4_3_narayana_index_witness` (`N(n + 1, t + 1)` vs unshifted `N(n + 1, t)`),
     `example4_3_apolar_quadrics_witness`, `example4_3_char2_collapse_witness` (`ZMod 2`,
     `dim Diff(sdet_2) = 4 < 5 = C_3`), `example4_3_nonsymm_plucker_failure_witness`
     (`dim Diff_1(det_2) = 4 > 3 = N(3, 2)`), and `example4_3_table3_values`.
-/

namespace PNP.DT14DetPfaffSymDetBounds

open scoped BigOperators
open MvPolynomial
open PNP.CaiChenLiCharNe2HessianCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.Shafiei12ApolarIdealCore
open PNP.Shafiei12ApolarPfaffHaf
open PNP.DT14ApolarColonExactCore
open PNP.DT14InvariantWaringCactusTheorem
open PNP.DT14PfaffSymDetCore
open PNP.DT14SymDetBasisCore

private theorem ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

private theorem coeff_add' {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_zero' {σ R : Type*} [CommSemiring R] (μ : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by
  rw [AddMonoidAlgebra.coeff_zero]
  rfl

private theorem coeff_X_mul_X' {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (u v : σ) (μ : σ →₀ ℕ) :
    (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial σ R).coeff μ =
      if Finsupp.single u 1 + Finsupp.single v 1 = μ then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]

/-! ## Shared Matrix-Action and Bilinear Orbit-Span Helpers -/

/-- Kronecker-product matrix action `(A, B) ↦ (X ↦ A * X * B)` on `Fin m × Fin n` entries,
expressed as a linear transformation matrix on `Fin m × Fin n`. -/
def matLRMatrix {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) R :=
  Matrix.of fun p q => A q.1 p.1 * B p.2 q.2

/-- Multiplication law for `matLRMatrix`: `(A₁, B₁) * (A₂, B₂) = (A₂ * A₁, B₁ * B₂)` so that
`actForm (matLRMatrix A B)` sends the matrix of variables `X` to `A * X * B`. -/
theorem matLRMatrix_mul {m n : ℕ} {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    matLRMatrix A₁ B₁ * matLRMatrix A₂ B₂ = matLRMatrix (A₂ * A₁) (B₁ * B₂) := by
  apply Matrix.ext; intro p q
  simp only [Matrix.mul_apply, matLRMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- `matLRMatrix 1 1 = 1`. -/
@[simp] theorem matLRMatrix_one {m n : ℕ} {R : Type*} [CommRing R] :
    matLRMatrix (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  apply Matrix.ext; intro p q
  rcases p with ⟨i, j⟩; rcases q with ⟨i', j'⟩
  simp only [matLRMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, Ne.symm]

/-- `actForm (matLRMatrix A B)` transforms the generic `m × n` matrix `X` into `A * X * B`. -/
theorem actForm_matLRMatrix_X {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (i : Fin m) (j : Fin n) :
    actForm (matLRMatrix A B) (MvPolynomial.X (i, j)) =
      (A.map (MvPolynomial.C : R → MvPolynomial (Fin m × Fin n) R) *
        (Matrix.of fun (r : Fin m) (s : Fin n) =>
          (MvPolynomial.X (r, s) : MvPolynomial (Fin m × Fin n) R)) *
        B.map (MvPolynomial.C : R → MvPolynomial (Fin m × Fin n) R)) i j := by
  rw [actForm_X, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, matLRMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]
  ring

/-- Reusable bilinear orbit-span lemma: if a submodule `U` of `homogeneousSubmodule σ K 1` contains
every rank-1 combination `∑_{r, s} (if r = 0 then 1 else u r) * (if s = 0 then 1 else v s) •
X (emb (r, s))` for an embedding `emb : Fin (m + 1) × Fin (n + 1) → σ`, then `U` contains every
coordinate generator `X (emb p)`. -/
theorem mem_submodule_X_of_bilinear_orbit {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    {m n : ℕ} (emb : Fin (m + 1) × Fin (n + 1) → σ)
    {U : Submodule K (MvPolynomial.homogeneousSubmodule σ K 1)}
    (hmem : ∀ (u : Fin (m + 1) → K) (v : Fin (n + 1) → K),
      (⟨∑ p : Fin (m + 1) × Fin (n + 1),
          ((if p.1 = 0 then 1 else u p.1) * (if p.2 = 0 then 1 else v p.2)) •
            MvPolynomial.X (emb p),
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.IsHomogeneous.sum _ _ _
          fun p _ => by
            rw [← MvPolynomial.C_mul']
            simpa using (MvPolynomial.isHomogeneous_C σ _).mul
              (MvPolynomial.isHomogeneous_X K (emb p)))⟩ :
        MvPolynomial.homogeneousSubmodule σ K 1) ∈ U) :
    ∀ p : Fin (m + 1) × Fin (n + 1),
      (⟨MvPolynomial.X (emb p),
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K (emb p))⟩ :
        MvPolynomial.homogeneousSubmodule σ K 1) ∈ U := by
  let mkX : Fin (m + 1) × Fin (n + 1) → MvPolynomial.homogeneousSubmodule σ K 1 :=
    fun p => ⟨MvPolynomial.X (emb p),
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K (emb p))⟩
  let L : (Fin (m + 1) → K) → (Fin (n + 1) → K) → MvPolynomial.homogeneousSubmodule σ K 1 :=
    fun u v => ⟨∑ p : Fin (m + 1) × Fin (n + 1),
      ((if p.1 = 0 then 1 else u p.1) * (if p.2 = 0 then 1 else v p.2)) • MvPolynomial.X (emb p),
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.IsHomogeneous.sum _ _ _
        fun p _ => by
          rw [← MvPolynomial.C_mul']
          simpa using (MvPolynomial.isHomogeneous_C σ _).mul
            (MvPolynomial.isHomogeneous_X K (emb p)))⟩
  have hX00 : mkX (0, 0) ∈ U := by
    have heq : mkX (0, 0) = L 0 0 := by
      apply Subtype.ext
      change MvPolynomial.X (emb (0, 0)) =
        ∑ p : Fin (m + 1) × Fin (n + 1),
          ((if p.1 = 0 then 1 else (0 : Fin (m + 1) → K) p.1) *
            (if p.2 = 0 then 1 else (0 : Fin (n + 1) → K) p.2)) • MvPolynomial.X (emb p)
      rw [Finset.sum_eq_single ((0 : Fin (m + 1)), (0 : Fin (n + 1)))]
      · simp
      · rintro ⟨a, b⟩ _ hne
        by_cases ha : a = 0
        · subst ha
          have hb : b ≠ 0 := fun h => hne (Prod.ext rfl h)
          simp [hb]
        · simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact hmem 0 0
  have hXr0 : ∀ r : Fin (m + 1), r ≠ 0 → mkX (r, 0) ∈ U := by
    intro r hr
    let u : Fin (m + 1) → K := fun a => if a = r then 1 else 0
    have hsub : mkX (r, 0) = L u 0 - mkX (0, 0) := by
      apply Subtype.ext
      change MvPolynomial.X (emb (r, 0)) = (L u 0).1 - MvPolynomial.X (emb (0, 0))
      have hsum : (L u 0).1 = MvPolynomial.X (emb (0, 0)) + MvPolynomial.X (emb (r, 0)) := by
        dsimp only [L]
        rw [← Finset.sum_subset (s₁ := {((0 : Fin (m + 1)), (0 : Fin (n + 1))), (r, 0)})
          (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; exact hr (congrArg Prod.fst h).symm)]
          simp [u, hr]
        · rintro ⟨a, b⟩ _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
          by_cases hb : b = 0
          · subst hb
            have ha0 : a ≠ 0 := fun h => hnot.1 ⟨h, rfl⟩
            have har : a ≠ r := fun h => hnot.2 ⟨h, rfl⟩
            simp [u, ha0, har]
          · simp [u, hb]
      rw [hsum]; ring
    rw [hsub]; exact Submodule.sub_mem _ (hmem u 0) hX00
  have hX0s : ∀ s : Fin (n + 1), s ≠ 0 → mkX (0, s) ∈ U := by
    intro s hs
    let v : Fin (n + 1) → K := fun b => if b = s then 1 else 0
    have hsub : mkX (0, s) = L 0 v - mkX (0, 0) := by
      apply Subtype.ext
      change MvPolynomial.X (emb (0, s)) = (L 0 v).1 - MvPolynomial.X (emb (0, 0))
      have hsum : (L 0 v).1 = MvPolynomial.X (emb (0, 0)) + MvPolynomial.X (emb (0, s)) := by
        dsimp only [L]
        rw [← Finset.sum_subset (s₁ := {((0 : Fin (m + 1)), (0 : Fin (n + 1))), (0, s)})
          (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; exact hs (congrArg Prod.snd h).symm)]
          simp [v, hs]
        · rintro ⟨a, b⟩ _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
          by_cases ha : a = 0
          · subst ha
            have hb0 : b ≠ 0 := fun h => hnot.1 ⟨rfl, h⟩
            have hbs : b ≠ s := fun h => hnot.2 ⟨rfl, h⟩
            simp [v, hb0, hbs]
          · simp [v, ha]
      rw [hsum]; ring
    rw [hsub]; exact Submodule.sub_mem _ (hmem 0 v) hX00
  rintro ⟨r, s⟩
  change mkX (r, s) ∈ U
  by_cases hr : r = 0
  · subst hr
    by_cases hs : s = 0
    · subst hs; exact hX00
    · exact hX0s s hs
  · by_cases hs : s = 0
    · subst hs; exact hXr0 r hr
    · let u : Fin (m + 1) → K := fun a => if a = r then 1 else 0
      let v : Fin (n + 1) → K := fun b => if b = s then 1 else 0
      have hsum : (L u v).1 = MvPolynomial.X (emb (0, 0)) + MvPolynomial.X (emb (r, 0)) +
          MvPolynomial.X (emb (0, s)) + MvPolynomial.X (emb (r, s)) := by
        dsimp only [L]
        let B4 : Finset (Fin (m + 1) × Fin (n + 1)) := {(0, 0), (r, 0), (0, s), (r, s)}
        rw [← Finset.sum_subset (s₁ := B4) (Finset.subset_univ _)]
        · simp only [B4]
          rw [Finset.sum_insert (by simp [hr, hs, Ne.symm]),
            Finset.sum_insert (by simp [hr, hs, Ne.symm]),
            Finset.sum_pair (by intro h; exact hr (congrArg Prod.fst h).symm)]
          simp only [u, v, hr, hs, ↓reduceIte, mul_one, one_smul]
          ring
        · rintro ⟨a, b⟩ _ hnot
          simp only [B4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
          by_cases ha0 : a = 0
          · subst ha0
            have hb0 : b ≠ 0 := fun h => hnot.1 ⟨rfl, h⟩
            have hbs : b ≠ s := fun h => hnot.2.2.1 ⟨rfl, h⟩
            simp [u, v, hb0, hbs]
          · by_cases har : a = r
            · subst har
              have hb0 : b ≠ 0 := fun h => hnot.2.1 ⟨rfl, h⟩
              have hbs : b ≠ s := fun h => hnot.2.2.2 ⟨rfl, h⟩
              simp [u, v, ha0, hb0, hbs]
            · simp [u, v, ha0, har]
      have hsub : mkX (r, s) = L u v - mkX (0, 0) - mkX (r, 0) - mkX (0, s) := by
        apply Subtype.ext
        change MvPolynomial.X (emb (r, s)) = (L u v).1 - MvPolynomial.X (emb (0, 0)) -
          MvPolynomial.X (emb (r, 0)) - MvPolynomial.X (emb (0, s))
        rw [hsum]; ring
      rw [hsub]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (hmem u v) hX00) (hXr0 r hr)) (hX0s s hs)

/-- Embedding of `m × n` indices into `(m + 1) × (n + 1)` indices by shifting both coordinates via
`Fin.succ`. -/
def rectSuccEmb (m n : ℕ) : (Fin m × Fin n) → (Fin (m + 1) × Fin (n + 1)) :=
  fun p => (p.1.succ, p.2.succ)

/-- `rectSuccEmb m n` is injective. -/
theorem rectSuccEmb_injective (m n : ℕ) : Function.Injective (rectSuccEmb m n) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [rectSuccEmb, Prod.mk.injEq, Fin.succ_inj] at h
  exact Prod.ext h.1 h.2

/-! ## Section 1: Example 4.1 — Generic `n × n` Determinants (`det_n`) -/

/-- **Determinant Multiplication Law:** `actForm (matLRMatrix A B) (detPoly R n) =
(A.det * B.det) • detPoly R n`. -/
theorem actForm_matLRMatrix_detPoly {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    actForm (matLRMatrix A B) (detPoly R n) = (A.det * B.det) • detPoly R n := by
  unfold detPoly
  rw [AlgHom.map_det]
  have hmat : (genericMatrix R n).map (actForm (matLRMatrix A B)) =
      A.map (MvPolynomial.C : R → MvPolynomial (Fin n × Fin n) R) * genericMatrix R n *
        B.map (MvPolynomial.C : R → MvPolynomial (Fin n × Fin n) R) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply]
    exact actForm_matLRMatrix_X A B i j
  have hdetC : ∀ M : Matrix (Fin n) (Fin n) R,
      (M.map (MvPolynomial.C : R → MvPolynomial (Fin n × Fin n) R)).det =
        MvPolynomial.C M.det := fun M =>
    (RingHom.map_det (MvPolynomial.C : R →+* MvPolynomial (Fin n × Fin n) R) M).symm
  change ((genericMatrix R n).map (actForm (matLRMatrix A B))).det = _
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hdetC, hdetC,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]
  ring

/-- `SL_n × SL_n` invariance of `detPoly`: when `A.det = 1` and `B.det = 1`,
`actForm (matLRMatrix A B) (detPoly R n) = detPoly R n`. -/
theorem actForm_matLRMatrix_detPoly_of_sl {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.det = 1) (hB : B.det = 1) :
    actForm (matLRMatrix A B) (detPoly R n) = detPoly R n := by
  rw [actForm_matLRMatrix_detPoly, hA, hB, one_mul, one_smul]

/-- Exact partial derivative `∂_{0,0} det_{m+1} = rename (rectSuccEmb m m) (det_m)`. -/
theorem pderiv_zero_detPoly_succ (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial.pderiv ((0 : Fin (m + 1)), (0 : Fin (m + 1))) (detPoly R (m + 1)) =
      MvPolynomial.rename (rectSuccEmb m m) (detPoly R m) := by
  unfold detPoly
  rw [pderiv_matrix_det]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [genericMatrix, Matrix.of_apply, Fin.val_zero, add_zero, pow_zero,
        one_smul, MvPolynomial.pderiv_X_self, one_mul]
      rw [AlgHom.map_det]
      change ((genericMatrix R (m + 1)).submatrix Fin.succ Fin.succ).det =
        ((genericMatrix R m).map (MvPolynomial.rename (rectSuccEmb m m))).det
      congr 1
      apply Matrix.ext; intro i j
      simp [genericMatrix, rectSuccEmb]
    · intro c _ hc
      simp only [genericMatrix, Matrix.of_apply]
      rw [MvPolynomial.pderiv_X_of_ne (fun h => hc (congrArg Prod.snd h)), zero_mul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [genericMatrix, Matrix.of_apply]
    rw [MvPolynomial.pderiv_X_of_ne (fun h => hr (congrArg Prod.fst h)), zero_mul, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Example 4.1 (`example4_1_det_lower_bound`):**
For every `n ≥ 1` and `[Field K] [CharZero K]`,
`C(2n, n) - C(2n - 2, n - 1) ≤ cr(det_n) ≤ sr(det_n) ≤ r(det_n)`. -/
theorem example4_1_det_lower_bound (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (2 * n).choose n - (2 * n - 2).choose (n - 1) ≤
        cactusRankForm hn (detPoly_isHomogeneous K n) ∧
      cactusRankForm hn (detPoly_isHomogeneous K n) ≤
        smoothableRankForm hn (detPoly_isHomogeneous K n) ∧
      smoothableRankForm hn (detPoly_isHomogeneous K n) ≤
        waringRankForm (detPoly_isHomogeneous K n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let i₀ : Fin (m + 1) × Fin (m + 1) := (0, 0)
  let φ : (Fin (m + 1) ⊕ Fin (m + 1) → K) →
      Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) K :=
    fun t => matLRMatrix (colShearMat 0 (fun r => -t (Sum.inl r)))
      (rowShearMat 0 (fun c => -t (Sum.inr c)))
  let φInv : (Fin (m + 1) ⊕ Fin (m + 1) → K) →
      Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) K :=
    fun t => matLRMatrix (colShearMat 0 (fun r => t (Sum.inl r)))
      (rowShearMat 0 (fun c => t (Sum.inr c)))
  have hInv1 : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K) ≠ 0 →
      φInv t * φ t = 1 := fun t _ => by
    dsimp only [φ, φInv]
    rw [matLRMatrix_mul]
    have h1 : colShearMat 0 (fun r => -t (Sum.inl r)) * colShearMat 0 (fun r => t (Sum.inl r)) = 1 := by
      have : (fun r => -t (Sum.inl r)) = -(fun r => t (Sum.inl r)) := rfl
      rw [this, colShearMat_mul, neg_add_cancel, colShearMat_zero]
    have h2 : rowShearMat 0 (fun c => t (Sum.inr c)) * rowShearMat 0 (fun c => -t (Sum.inr c)) = 1 :=
      rowShearMat_mul_neg 0 _
    rw [h1, h2, matLRMatrix_one]
  have hInv2 : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K) ≠ 0 →
      φ t * φInv t = 1 := fun t _ => by
    dsimp only [φ, φInv]
    rw [matLRMatrix_mul]
    have h1 : colShearMat 0 (fun r => t (Sum.inl r)) * colShearMat 0 (fun r => -t (Sum.inl r)) = 1 :=
      colShearMat_mul_neg 0 _
    have h2 : rowShearMat 0 (fun c => -t (Sum.inr c)) * rowShearMat 0 (fun c => t (Sum.inr c)) = 1 := by
      have : (fun c => -t (Sum.inr c)) = -(fun c => t (Sum.inr c)) := rfl
      rw [this, rowShearMat_mul, neg_add_cancel, rowShearMat, colShearMat_zero, Matrix.transpose_one]
    rw [h1, h2, matLRMatrix_one]
  have hInv : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K) ≠ 0 →
      actForm (φ t) (detPoly K (m + 1)) = detPoly K (m + 1) ∧
      actForm (φInv t) (detPoly K (m + 1)) = detPoly K (m + 1) := fun t _ =>
    ⟨actForm_matLRMatrix_detPoly_of_sl (colShearMat_det _ _) (rowShearMat_det _ _),
     actForm_matLRMatrix_detPoly_of_sl (colShearMat_det _ _) (rowShearMat_det _ _)⟩
  let c : (Fin (m + 1) × Fin (m + 1)) → MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K :=
    fun p => (if p.1 = 0 then 1 else MvPolynomial.X (Sum.inl p.1)) *
      (if p.2 = 0 then 1 else MvPolynomial.X (Sum.inr p.2))
  have hOrbit : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K) ≠ 0 →
      actDual (φInv t) (MvPolynomial.X i₀) =
        linForm (fun p => MvPolynomial.eval t (c p)) := fun t _ => by
    rw [actDual_X]
    unfold linForm
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    dsimp only [φInv, i₀, c, matLRMatrix, Matrix.of_apply]
    rw [map_mul, colShearMat_apply, rowShearMat_apply]
    by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;>
      simp [hp1, hp2, Ne.symm]
  have hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule (Fin (m + 1) × Fin (m + 1)) K 1 |
        ∃ t : Fin (m + 1) ⊕ Fin (m + 1) → K,
          MvPolynomial.eval t (1 : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K) ≠ 0 ∧
          L.1 = linForm (fun p => MvPolynomial.eval t (c p)) } = ⊤ := by
    refine span_eq_top_of_mem_X (mem_submodule_X_of_bilinear_orbit id fun u v => ?_)
    let t : Fin (m + 1) ⊕ Fin (m + 1) → K := Sum.elim u v
    refine Submodule.subset_span ⟨t, by simp, ?_⟩
    unfold linForm
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    dsimp only [c, t]
    by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;> simp [hp1, hp2]
  have hmain := theorem1_1_irreducible_single_form (Nat.succ_pos m)
    (detPoly_isHomogeneous K (m + 1)) i₀ one_ne_zero φ φInv hInv1 hInv2 hInv c hOrbit hSpan
  have hdimF : Module.finrank K
      (diffSpaceTotal K (Submodule.span K ({detPoly K (m + 1)} : Set _))) =
      (2 * (m + 1)).choose (m + 1) := by
    rw [finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear
      (detPoly_isHomogeneous K (m + 1)) (detPoly_isMultilinear K (m + 1)),
      finrank_quotient_apolarIdeal_detPoly]
  have hdimD : Module.finrank K
      (diffSpaceTotal K (Submodule.span K ({MvPolynomial.pderiv i₀ (detPoly K (m + 1))} : Set _))) =
      (2 * m).choose m := by
    rw [show i₀ = ((0 : Fin (m + 1)), (0 : Fin (m + 1))) from rfl, pderiv_zero_detPoly_succ,
      finrank_diffSpaceTotal_rename_form (rectSuccEmb_injective m m) (detPoly K m),
      finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear
        (detPoly_isHomogeneous K m) (detPoly_isMultilinear K m),
      finrank_quotient_apolarIdeal_detPoly]
  have hsub_eq : 2 * (m + 1) - 2 = 2 * m ∧ (m + 1) - 1 = m := by omega
  rw [hdimF, hdimD] at hmain
  rw [hsub_eq.1, hsub_eq.2]
  exact hmain

/-- **Exact Degree Witness (`Example 4.1`):** `detPoly K n` is homogeneous of exact degree `n`
(confirming the degree of `det_n` is `n` rather than an independent parameter). -/
theorem example4_1_det_degree_exact (K : Type*) [Field K] (n : ℕ) :
    (detPoly K n).IsHomogeneous n :=
  detPoly_isHomogeneous K n

/-- **Exact Asymptotic Ratio Identity (`Example 4.1`):**
`(2n - 1) * (2n) * C(2n - 2, n - 1) = n^2 * C(2n, n)` and therefore
`2 * (2n - 1) * (C(2n, n) - C(2n - 2, n - 1)) = (3n - 2) * C(2n, n)`, showing that the
Derksen–Teitler determinant lower bound is asymptotically `3/2` times the Ranestad–Schreyer
bound `C(2n, n) / 2`. -/
theorem example4_1_asymptotic_ratio_identity {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1) * (2 * n) * (2 * n - 2).choose (n - 1) = n * n * (2 * n).choose n ∧
    2 * (2 * n - 1) * ((2 * n).choose n - (2 * n - 2).choose (n - 1)) =
      (3 * n - 2) * (2 * n).choose n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (2 * m + 1) * (2 * (m + 1)) * (2 * m).choose m =
      (m + 1) * (m + 1) * (2 * (m + 1)).choose (m + 1) := by
    have hsucc : (2 * m + 2) * (2 * m + 1).choose m =
        (m + 1) * (2 * (m + 1)).choose (m + 1) := by
      have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h
      linarith
    have hstep1 : (2 * m + 1) * (2 * m).choose m = (m + 1) * (2 * m + 1).choose m := by
      have h := Nat.add_one_mul_choose_eq (2 * m) m
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
        congr 1; omega
      rw [hsym] at h
      linarith
    nlinarith
  have hle : (2 * m).choose m ≤ (2 * (m + 1)).choose (m + 1) := by
    have hcoeff_le : (m + 1) * (m + 1) ≤ (2 * m + 1) * (2 * (m + 1)) := by nlinarith
    have hmul : (m + 1) * (m + 1) * (2 * m).choose m ≤
        (m + 1) * (m + 1) * (2 * (m + 1)).choose (m + 1) := by
      rw [← h1]
      exact Nat.mul_le_mul_right _ hcoeff_le
    exact le_of_mul_le_mul_left hmul (by positivity)
  have h2 : 2 * (2 * m + 1) * ((2 * (m + 1)).choose (m + 1) - (2 * m).choose m) =
      (3 * m + 1) * (2 * (m + 1)).choose (m + 1) := by
    have hmul : (m + 1) * (2 * (2 * m + 1) * ((2 * (m + 1)).choose (m + 1) - (2 * m).choose m)) =
        (m + 1) * ((3 * m + 1) * (2 * (m + 1)).choose (m + 1)) := by
      zify [hle] at h1 ⊢
      linarith
    exact mul_left_cancel₀ (Nat.succ_ne_zero m) hmul
  have heq1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have heq2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have heq3 : 3 * (m + 1) - 2 = 3 * m + 1 := by omega
  rw [heq1, heq2, heq3, Nat.add_sub_cancel]
  exact ⟨h1, h2⟩

/-- **Table 1 Verification (`Example 4.1`, `n = 2..8`):**
Verifies the Sylvester (`C(n, ⌊n/2⌋)^2`), Ranestad–Schreyer (`C(2n, n) / 2`), Derksen–Teitler
(`C(2n, n) - C(2n - 2, n - 1)`), and Bernardi–Ranestad dehomogenization (`C(2n, n) - 2`) rows. -/
theorem example4_1_table1_values :
    (((2 : ℕ).choose 1 ^ 2 = 4 ∧ (2 * 2).choose 2 / 2 = 3 ∧
      (2 * 2).choose 2 - (2 * 2 - 2).choose 1 = 4 ∧ (2 * 2).choose 2 - 2 = 4) ∧
     ((3 : ℕ).choose 1 ^ 2 = 9 ∧ (2 * 3).choose 3 / 2 = 10 ∧
      (2 * 3).choose 3 - (2 * 3 - 2).choose 2 = 14 ∧ (2 * 3).choose 3 - 2 = 18) ∧
     ((4 : ℕ).choose 2 ^ 2 = 36 ∧ (2 * 4).choose 4 / 2 = 35 ∧
      (2 * 4).choose 4 - (2 * 4 - 2).choose 3 = 50 ∧ (2 * 4).choose 4 - 2 = 68) ∧
     ((5 : ℕ).choose 2 ^ 2 = 100 ∧ (2 * 5).choose 5 / 2 = 126 ∧
      (2 * 5).choose 5 - (2 * 5 - 2).choose 4 = 182 ∧ (2 * 5).choose 5 - 2 = 250) ∧
     ((6 : ℕ).choose 3 ^ 2 = 400 ∧ (2 * 6).choose 6 / 2 = 462 ∧
      (2 * 6).choose 6 - (2 * 6 - 2).choose 5 = 672 ∧ (2 * 6).choose 6 - 2 = 922) ∧
     ((7 : ℕ).choose 3 ^ 2 = 1225 ∧ (2 * 7).choose 7 / 2 = 1716 ∧
      (2 * 7).choose 7 - (2 * 7 - 2).choose 6 = 2508 ∧ (2 * 7).choose 7 - 2 = 3430) ∧
     ((8 : ℕ).choose 4 ^ 2 = 4900 ∧ (2 * 8).choose 8 / 2 = 6435 ∧
      (2 * 8).choose 8 - (2 * 8 - 2).choose 7 = 9438 ∧ (2 * 8).choose 8 - 2 = 12868)) := by
  decide

/-! ## Section 2: Example 4.2 — Generic `2n × 2n` Skew-Symmetric Pfaffians (`pf_n`) -/

/-- **Example 4.2 (`example4_2_pfaffian_lower_bound`):**
For every `n ≥ 2` and `[Field K] [CharZero K]`,
`3 * 2^(2n - 3) ≤ cr(pf_n) ≤ sr(pf_n) ≤ r(pf_n)`. -/
theorem example4_2_pfaffian_lower_bound (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    3 * 2 ^ (2 * n - 3) ≤ cactusRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ∧
      cactusRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ≤
        smoothableRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ∧
      smoothableRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ≤
        waringRankForm (pfaffianPoly_isHomogeneous K n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm1 : 1 ≤ m := by omega
  let a : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩
  let b : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩
  have hab : a < b := by simp only [Fin.lt_def, a, b]; omega
  let e₀ : UpperIdx (2 * (m + 1)) := pfLastEdge m
  let getU : (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K) → Fin (2 * (m + 1)) → K :=
    fun t p => t (Sum.inl p)
  let getV : (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K) → Fin (2 * (m + 1)) → K :=
    fun t q => t (Sum.inr q)
  let φ : (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K) →
      Matrix (UpperIdx (2 * (m + 1))) (UpperIdx (2 * (m + 1))) K :=
    fun t => skewCongMat (twoColShearMat a b (-getU t) (-getV t))
  let φInv : (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K) →
      Matrix (UpperIdx (2 * (m + 1))) (UpperIdx (2 * (m + 1))) K :=
    fun t => skewCongMat (twoColShearMat a b (getU t) (getV t))
  have hInv1 : ∀ t, MvPolynomial.eval t
      (1 : MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K) ≠ 0 →
      φInv t * φ t = 1 := fun t _ => by
    dsimp only [φ, φInv]
    rw [skewCongMat_mul]
    have hmul := twoColShearMat_mul_neg hab (-getU t) (-getV t)
    rw [neg_neg, neg_neg] at hmul
    rw [hmul, skewCongMat_one]
  have hInv2 : ∀ t, MvPolynomial.eval t
      (1 : MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K) ≠ 0 →
      φ t * φInv t = 1 := fun t _ => by
    dsimp only [φ, φInv]
    rw [skewCongMat_mul, twoColShearMat_mul_neg hab, skewCongMat_one]
  have hInv : ∀ t, MvPolynomial.eval t
      (1 : MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K) ≠ 0 →
      actForm (φ t) (pfaffianPoly K (m + 1)) = pfaffianPoly K (m + 1) ∧
      actForm (φInv t) (pfaffianPoly K (m + 1)) = pfaffianPoly K (m + 1) := fun t _ =>
    ⟨actForm_skewCongMat_twoColShearMat_pfaffianPoly a b _ _,
     actForm_skewCongMat_twoColShearMat_pfaffianPoly a b _ _⟩
  have hM_apply : ∀ (u v : Fin (2 * (m + 1)) → K) (p q : Fin (2 * (m + 1))),
      twoColShearMat a b u v p q =
        (if p = q then 1 else 0) +
        (if q = a ∧ p < a then u p else 0) +
        (if q = b ∧ p < a then v p else 0) := by
    intro u v p q
    unfold twoColShearMat
    rw [Matrix.mul_apply]
    have hne : a ≠ b := ne_of_lt hab
    by_cases hqb : q = b
    · subst hqb
      rw [Finset.sum_eq_single p]
      · by_cases hpa : p < a
        · simp [colShearMat_apply, hpa, ne_of_lt (lt_trans hpa hab), hne.symm]
        · simp [colShearMat_apply, hpa, hne.symm]
      · intro k _ hkp
        have h1 : colShearMat a (fun r => if r < a then u r else 0) p k =
            if k = a ∧ p ≠ a then (if p < a then u p else 0) else 0 := by
          simp [colShearMat_apply, Ne.symm hkp]
        rw [h1]
        by_cases hka : k = a
        · subst hka; simp [colShearMat_apply, hne]
        · simp [hka]
      · intro h; exact absurd (Finset.mem_univ p) h
    · by_cases hqa : q = a
      · subst hqa
        rw [Finset.sum_eq_single a]
        · by_cases hpa : p = a
          · subst hpa; simp [colShearMat_apply, hne]
          · by_cases hplt : p < a
            · simp [colShearMat_apply, hpa, hplt, hne]
            · simp [colShearMat_apply, hpa, hplt, hne]
        · intro k _ hka; simp [colShearMat_apply, hka, hne]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [Finset.sum_eq_single q]
        · simp [colShearMat_apply, hqa, hqb]
        · intro k _ hkq; simp [colShearMat_apply, hqb, hkq]
        · intro h; exact absurd (Finset.mem_univ q) h
  let ua : Fin (2 * (m + 1)) → MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K :=
    fun p => if p = a then 1 else if p < a then MvPolynomial.X (Sum.inl p) else 0
  let vb : Fin (2 * (m + 1)) → MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K :=
    fun p => if p = b then 1 else if p < a then MvPolynomial.X (Sum.inr p) else 0
  let c : UpperIdx (2 * (m + 1)) → MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K :=
    fun e => ua e.1.1 * vb e.1.2 - ua e.1.2 * vb e.1.1
  have hOrbit : ∀ t, MvPolynomial.eval t
      (1 : MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K) ≠ 0 →
      actDual (φInv t) (MvPolynomial.X e₀) =
        linForm (fun e => MvPolynomial.eval t (c e)) := fun t _ => by
    rw [actDual_X]
    unfold linForm
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    dsimp only [φInv, e₀, pfLastEdge, c, skewCongMat, Matrix.of_apply]
    change twoColShearMat a b (getU t) (getV t) e.1.1 a *
        twoColShearMat a b (getU t) (getV t) e.1.2 b -
      twoColShearMat a b (getU t) (getV t) e.1.1 b *
        twoColShearMat a b (getU t) (getV t) e.1.2 a = _
    have hEa : ∀ p : Fin (2 * (m + 1)),
        twoColShearMat a b (getU t) (getV t) p a = MvPolynomial.eval t (ua p) := by
      intro p; rw [hM_apply]; dsimp only [ua, getU]
      by_cases hpa : p = a
      · subst hpa; simp [ne_of_lt hab]
      · by_cases hplt : p < a
        · simp [hpa, hplt, ne_of_lt hab]
        · simp [hpa, hplt, ne_of_lt hab]
    have hEb : ∀ p : Fin (2 * (m + 1)),
        twoColShearMat a b (getU t) (getV t) p b = MvPolynomial.eval t (vb p) := by
      intro p; rw [hM_apply]; dsimp only [vb, getV]
      by_cases hpb : p = b
      · subst hpb; simp [ne_of_gt hab, lt_asymm hab]
      · by_cases hplt : p < a
        · simp [hpb, hplt, ne_of_gt hab]
        · simp [hpb, hplt, ne_of_gt hab]
    rw [hEa, hEa, hEb, hEb, map_sub, map_mul, map_mul]
    ring
  have hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule (UpperIdx (2 * (m + 1))) K 1 |
        ∃ t : Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K,
          MvPolynomial.eval t
            (1 : MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K) ≠ 0 ∧
          L.1 = linForm (fun e => MvPolynomial.eval t (c e)) } = ⊤ := by
    let S : Set (MvPolynomial.homogeneousSubmodule (UpperIdx (2 * (m + 1))) K 1) :=
      { L | ∃ t, MvPolynomial.eval t
          (1 : MvPolynomial (Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1))) K) ≠ 0 ∧
          L.1 = linForm (fun e => MvPolynomial.eval t (c e)) }
    have hmem : ∀ t, (⟨linForm (fun e => MvPolynomial.eval t (c e)),
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ :
        MvPolynomial.homogeneousSubmodule (UpperIdx (2 * (m + 1))) K 1) ∈
          Submodule.span K S :=
      fun t => Submodule.subset_span ⟨t, by simp, rfl⟩
    let mkX : UpperIdx (2 * (m + 1)) →
        MvPolynomial.homogeneousSubmodule (UpperIdx (2 * (m + 1))) K 1 :=
      fun e => ⟨MvPolynomial.X e,
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K e)⟩
    have heval_c : ∀ (t : Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K)
        (e : UpperIdx (2 * (m + 1))),
        MvPolynomial.eval t (c e) =
          if e = e₀ then 1
          else if e.1.2 = b then t (Sum.inl e.1.1)
          else if e.1.2 = a then -t (Sum.inr e.1.1)
          else t (Sum.inl e.1.1) * t (Sum.inr e.1.2) - t (Sum.inl e.1.2) * t (Sum.inr e.1.1) := by
      intro t ⟨⟨p, q⟩, hpq⟩
      have hq_le : q.1 ≤ 2 * m + 1 := by omega
      dsimp only [c, ua, vb]
      rw [map_sub, map_mul, map_mul]
      by_cases he : (⟨(p, q), hpq⟩ : UpperIdx (2 * (m + 1))) = e₀
      · rw [ite_pos' he]
        have hp : p = a := congrArg (fun x : UpperIdx (2 * (m + 1)) => x.1.1) he
        have hq : q = b := congrArg (fun x : UpperIdx (2 * (m + 1)) => x.1.2) he
        subst hp; subst hq
        simp [ne_of_lt hab, ne_of_gt hab, lt_asymm hab]
      · rw [ite_neg' he]
        by_cases hqb : q = b
        · rw [ite_pos' hqb]
          have hpa : p < a := by
            have hne : p ≠ a := fun h => he (Subtype.ext (Prod.ext h hqb))
            simp only [Fin.lt_def, a, b] at hqb hpq ⊢
            have hpne : p.1 ≠ 2 * m := fun h => hne (Fin.ext h)
            omega
          subst hqb
          simp [ne_of_lt hpa, hpa, ne_of_gt hab, lt_asymm hab]
        · rw [ite_neg' hqb]
          by_cases hqa : q = a
          · rw [ite_pos' hqa]
            have hpa : p < a := hqa ▸ hpq
            subst hqa
            simp [ne_of_lt hpa, hpa, ne_of_lt (lt_trans hpa hab), ne_of_lt hab]
          · rw [ite_neg' hqa]
            have hqa_lt : q < a := by
              simp only [Fin.lt_def, a, b] at hqa hqb ⊢
              have h1 : q.1 ≠ 2 * m := fun h => hqa (Fin.ext h)
              have h2 : q.1 ≠ 2 * m + 1 := fun h => hqb (Fin.ext h)
              omega
            have hpa_lt : p < a := lt_trans hpq hqa_lt
            simp [ne_of_lt hpa_lt, hpa_lt, ne_of_lt hqa_lt, hqa_lt,
              ne_of_lt (lt_trans hpa_lt hab), ne_of_lt (lt_trans hqa_lt hab)]
    have hXe₀ : mkX e₀ ∈ Submodule.span K S := by
      have heq : mkX e₀ = ⟨linForm (fun e => MvPolynomial.eval 0 (c e)),
          (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ := by
        apply Subtype.ext
        change MvPolynomial.X e₀ = linForm (fun e => MvPolynomial.eval 0 (c e))
        unfold linForm
        rw [Finset.sum_eq_single e₀]
        · dsimp only; rw [heval_c]; simp
        · intro e _ hne
          dsimp only; rw [heval_c, ite_neg' hne]
          split_ifs <;> simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      rw [heq]; exact hmem 0
    have hXpb : ∀ (p : Fin (2 * (m + 1))) (hp : p < a),
        mkX ⟨(p, b), lt_trans hp hab⟩ ∈ Submodule.span K S := by
      intro p hp
      let ep : UpperIdx (2 * (m + 1)) := ⟨(p, b), lt_trans hp hab⟩
      let t : Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K := fun x => if x = Sum.inl p then 1 else 0
      have hsum : linForm (fun e => MvPolynomial.eval t (c e)) =
          MvPolynomial.X e₀ + MvPolynomial.X ep := by
        unfold linForm
        rw [← Finset.sum_subset (s₁ := {e₀, ep}) (Finset.subset_univ _)]
        · have hne : e₀ ≠ ep := fun h => ne_of_lt hp (congrArg (fun x => x.1.1) h).symm
          rw [Finset.sum_pair hne]; dsimp only
          rw [heval_c, heval_c, ite_pos' rfl, ite_neg' hne.symm]
          simp [ep, t]
        · intro e _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          dsimp only; rw [heval_c, ite_neg' hnot.1]
          by_cases h2 : e.1.2 = b
          · have h1 : e.1.1 ≠ p := fun h => hnot.2 (Subtype.ext (Prod.ext h h2))
            simp [h2, t, h1]
          · by_cases h3 : e.1.2 = a
            · simp [h3, t, ne_of_lt hab]
            · simp [h2, h3, t]
      have hsub : mkX ep =
          ⟨linForm (fun e => MvPolynomial.eval t (c e)),
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ -
            mkX e₀ := by
        apply Subtype.ext
        change MvPolynomial.X ep = linForm (fun e => MvPolynomial.eval t (c e)) - MvPolynomial.X e₀
        rw [hsum]; ring
      rw [hsub]; exact Submodule.sub_mem _ (hmem t) hXe₀
    have hXpa : ∀ (p : Fin (2 * (m + 1))) (hp : p < a),
        mkX ⟨(p, a), hp⟩ ∈ Submodule.span K S := by
      intro p hp
      let ep : UpperIdx (2 * (m + 1)) := ⟨(p, a), hp⟩
      let t : Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K := fun x => if x = Sum.inr p then -1 else 0
      have hsum : linForm (fun e => MvPolynomial.eval t (c e)) =
          MvPolynomial.X e₀ + MvPolynomial.X ep := by
        unfold linForm
        rw [← Finset.sum_subset (s₁ := {e₀, ep}) (Finset.subset_univ _)]
        · have hne : e₀ ≠ ep := fun h => ne_of_lt hab (congrArg (fun x => x.1.2) h).symm
          rw [Finset.sum_pair hne]; dsimp only
          rw [heval_c, heval_c, ite_pos' rfl, ite_neg' hne.symm]
          simp [ep, t, ne_of_lt hab]
        · intro e _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          dsimp only; rw [heval_c, ite_neg' hnot.1]
          by_cases h2 : e.1.2 = b
          · simp [h2, t]
          · by_cases h3 : e.1.2 = a
            · have h1 : e.1.1 ≠ p := fun h => hnot.2 (Subtype.ext (Prod.ext h h3))
              simp [h3, t, h1]
            · simp [h2, h3, t]
      have hsub : mkX ep =
          ⟨linForm (fun e => MvPolynomial.eval t (c e)),
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ -
            mkX e₀ := by
        apply Subtype.ext
        change MvPolynomial.X ep = linForm (fun e => MvPolynomial.eval t (c e)) - MvPolynomial.X e₀
        rw [hsum]; ring
      rw [hsub]; exact Submodule.sub_mem _ (hmem t) hXe₀
    refine span_eq_top_of_mem_X fun ⟨⟨p, q⟩, hpq⟩ => ?_
    change mkX ⟨(p, q), hpq⟩ ∈ Submodule.span K S
    by_cases he : (⟨(p, q), hpq⟩ : UpperIdx (2 * (m + 1))) = e₀
    · rw [he]; exact hXe₀
    · by_cases hqb : q = b
      · subst hqb
        have hpa : p < a := by
          have hne : p ≠ a := fun h => he (Subtype.ext (Prod.ext h rfl))
          simp only [Fin.lt_def, a, b] at hpq ⊢
          have hpne : p.1 ≠ 2 * m := fun h => hne (Fin.ext h)
          omega
        exact hXpb p hpa
      · by_cases hqa : q = a
        · subst hqa; exact hXpa p hpq
        · have hqa_lt : q < a := by
            simp only [Fin.lt_def, a, b] at hqa hqb ⊢
            have h1 : q.1 ≠ 2 * m := fun h => hqa (Fin.ext h)
            have h2 : q.1 ≠ 2 * m + 1 := fun h => hqb (Fin.ext h)
            omega
          have hpa_lt : p < a := lt_trans hpq hqa_lt
          let epq : UpperIdx (2 * (m + 1)) := ⟨(p, q), hpq⟩
          let epb : UpperIdx (2 * (m + 1)) := ⟨(p, b), lt_trans hpa_lt hab⟩
          let eqa : UpperIdx (2 * (m + 1)) := ⟨(q, a), hqa_lt⟩
          let t : Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) → K :=
            fun x => if x = Sum.inl p ∨ x = Sum.inr q then 1 else 0
          have hsum : linForm (fun e => MvPolynomial.eval t (c e)) =
              MvPolynomial.X e₀ + MvPolynomial.X epb - MvPolynomial.X eqa +
                MvPolynomial.X epq := by
            unfold linForm
            let B4 : Finset (UpperIdx (2 * (m + 1))) := {e₀, epb, eqa, epq}
            rw [← Finset.sum_subset (s₁ := B4) (Finset.subset_univ _)]
            · have hne1 : e₀ ≠ epb := fun h => ne_of_lt hpa_lt (congrArg (fun x => x.1.1) h).symm
              have hne2 : e₀ ≠ eqa := fun h => ne_of_lt hab (congrArg (fun x => x.1.2) h).symm
              have hne3 : e₀ ≠ epq := fun h => hqb (congrArg (fun x => x.1.2) h).symm
              have hne4 : epb ≠ eqa := fun h => ne_of_lt hab (congrArg (fun x => x.1.2) h).symm
              have hne5 : epb ≠ epq := fun h => hqb (congrArg (fun x => x.1.2) h).symm
              have hne6 : eqa ≠ epq := fun h => hqa (congrArg (fun x => x.1.2) h).symm
              simp only [B4]
              rw [Finset.sum_insert (by simp [hne1, hne2, hne3]),
                Finset.sum_insert (by simp [hne4, hne5]),
                Finset.sum_pair hne6]
              rw [heval_c, heval_c, heval_c, heval_c, ite_pos' rfl, ite_neg' hne1.symm,
                ite_neg' hne2.symm, ite_neg' hne3.symm]
              simp only [epb, eqa, epq, t, hqb, hqa, ne_of_lt hab, ne_of_lt hpq,
                ne_of_gt hpq, Sum.inl.injEq, Sum.inr.injEq, ↓reduceIte, or_true,
                or_false, one_smul, neg_smul, one_mul, mul_zero, sub_zero, reduceCtorEq]
              ring
            · intro e _ hnot
              simp only [B4, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              dsimp only; rw [heval_c, ite_neg' hnot.1]
              by_cases h2 : e.1.2 = b
              · have h1 : e.1.1 ≠ p := fun h => hnot.2.1 (Subtype.ext (Prod.ext h h2))
                simp [h2, t, h1]
              · by_cases h3 : e.1.2 = a
                · have h1 : e.1.1 ≠ q := fun h => hnot.2.2.1 (Subtype.ext (Prod.ext h h3))
                  simp [h3, t, h1, ne_of_lt hab]
                · rw [ite_neg' h2, ite_neg' h3]
                  have htinl : ∀ r, t (Sum.inl r) = if r = p then 1 else 0 := fun r => by
                    dsimp only [t]; simp
                  have htinr : ∀ r, t (Sum.inr r) = if r = q then 1 else 0 := fun r => by
                    dsimp only [t]; simp
                  rw [htinl, htinl, htinr, htinr]
                  have hprod1 : (if e.1.1 = p then (1 : K) else 0) *
                      (if e.1.2 = q then 1 else 0) = 0 := by
                    by_cases h1p : e.1.1 = p
                    · have h2q : e.1.2 ≠ q := fun h =>
                        hnot.2.2.2 (Subtype.ext (Prod.ext h1p h))
                      simp [h2q]
                    · simp [h1p]
                  have hprod2 : (if e.1.2 = p then (1 : K) else 0) *
                      (if e.1.1 = q then 1 else 0) = 0 := by
                    by_cases h2p : e.1.2 = p
                    · have h1q : e.1.1 ≠ q := fun h =>
                        lt_asymm hpq (h2p ▸ h ▸ e.2)
                      simp [h1q]
                    · simp [h2p]
                  rw [hprod1, hprod2, sub_self, zero_smul]
          have hsub : mkX epq =
              ⟨linForm (fun e => MvPolynomial.eval t (c e)),
                (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩ -
                mkX e₀ - mkX epb + mkX eqa := by
            apply Subtype.ext
            change MvPolynomial.X epq =
              linForm (fun e => MvPolynomial.eval t (c e)) - MvPolynomial.X e₀ -
                MvPolynomial.X epb + MvPolynomial.X eqa
            rw [hsum]; ring
          change mkX epq ∈ Submodule.span K S
          rw [hsub]
          exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
            (hmem t) hXe₀) (hXpb p hpa_lt)) (hXpa q hqa_lt)
  have hmain := theorem1_1_irreducible_single_form (Nat.succ_pos m)
    (pfaffianPoly_isHomogeneous K (m + 1)) e₀ one_ne_zero φ φInv hInv1 hInv2 hInv c hOrbit hSpan
  have hdimF : Module.finrank K
      (diffSpaceTotal K (Submodule.span K ({pfaffianPoly K (m + 1)} : Set _))) =
      2 ^ (2 * (m + 1) - 1) := by
    rw [finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear
      (pfaffianPoly_isHomogeneous K (m + 1)) (pfaffianPoly_isMultilinear K (m + 1)),
      finrank_quotient_apolarIdeal_pfaffianPoly K (Nat.succ_pos m)]
  have hdimD : Module.finrank K
      (diffSpaceTotal K
        (Submodule.span K ({MvPolynomial.pderiv e₀ (pfaffianPoly K (m + 1))} : Set _))) =
      2 ^ (2 * m - 1) := by
    rw [show e₀ = pfLastEdge m from rfl, pderiv_lastEdge_pfaffianPoly_succ,
      finrank_diffSpaceTotal_rename_form (pfCastEmb_injective m) (pfaffianPoly K m),
      finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear
        (pfaffianPoly_isHomogeneous K m) (pfaffianPoly_isMultilinear K m),
      finrank_quotient_apolarIdeal_pfaffianPoly K hm1]
  have harith : 2 ^ (2 * (m + 1) - 1) - 2 ^ (2 * m - 1) = 3 * 2 ^ (2 * (m + 1) - 3) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have h1 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h3 : 2 * (k + 1 + 1) - 3 = 2 * k + 1 := by omega
    rw [h1, h2, h3]
    have hpow : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by ring
    omega
  rw [hdimF, hdimD, harith] at hmain
  exact hmain

/-- **Last-Pair Differentiation Index Witness (`Example 4.2`):**
The partial derivative deleting the last two rows and columns of a `2n × 2n` skew-symmetric matrix
(`n ≥ 1`) differentiates with respect to the 0-indexed pair `(2n - 2, 2n - 1)` (1-indexed
`(2n - 1, 2n)`), yielding `pf_{n - 1}`. -/
theorem example4_2_last_edge_index_witness (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (pfLastEdge (n - 1)).1.1.val = 2 * n - 2 ∧
    (pfLastEdge (n - 1)).1.2.val = 2 * n - 1 ∧
    MvPolynomial.pderiv (pfLastEdge (n - 1)) (pfaffianPoly K ((n - 1) + 1)) =
      MvPolynomial.rename (pfCastEmb (n - 1)) (pfaffianPoly K (n - 1)) := by
  refine ⟨?_, ?_, pderiv_lastEdge_pfaffianPoly_succ K (n - 1)⟩
  · dsimp only [pfLastEdge]; omega
  · dsimp only [pfLastEdge]; omega

/-- **Boundary Witness & Unguarded `n = 1` Formula Refutation (`Example 4.2`):**
For `n = 1`, `pf_1 = x_{0,1}` is a single linear variable with Waring and cactus rank `1` (whereas
the unguarded formula `3 * 2^(2n - 3)` evaluates to `3/2 > 1` in `ℚ`, because `pf_0 = 1` has
`dim Diff(pf_0) = 1`, not `2^(2*0 - 1) = 1/2`). -/
theorem example4_2_pf1_boundary_witness (K : Type*) [Field K] [CharZero K] :
    pfaffianPoly K 1 = MvPolynomial.X (pfLastEdge 0) ∧
    waringRankForm (pfaffianPoly_isHomogeneous K 1) = 1 ∧
    cactusRankForm (le_refl 1) (pfaffianPoly_isHomogeneous K 1) = 1 ∧
    (3 : ℚ) / 2 > (1 : ℚ) := by
  have hpf1 : pfaffianPoly K 1 = MvPolynomial.X (pfLastEdge 0) := by
    rw [pfaffianPoly]
    have hcan : canonicalMatchings 1 = {1} := by decide
    rw [hcan, Finset.sum_singleton, map_one]
    simp only [Units.val_one, Int.cast_one, one_smul, matchingMono]
    rw [Fin.prod_univ_one]
    congr 1
  have hle1 : waringRankForm (pfaffianPoly_isHomogeneous K 1) ≤ 1 := by
    rw [waringRankForm]
    refine waringRank_le_of_hasWaringRankLe _ ⟨fun _ e => if e = pfLastEdge 0 then 1 else 0, ?_⟩
    intro f hf
    rcases Submodule.mem_span_singleton.mp hf with ⟨c, rfl⟩
    rw [hpf1]
    have hlin : linForm (fun e : UpperIdx 2 => if e = pfLastEdge 0 then (1 : K) else 0) =
        MvPolynomial.X (pfLastEdge 0) := by
      unfold linForm
      rw [Finset.sum_eq_single (pfLastEdge 0)]
      · simp
      · intro e _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem : MvPolynomial.X (pfLastEdge 0) ∈
        Submodule.span K (Set.range fun _ : Fin 1 =>
          (linForm (fun e : UpperIdx 2 => if e = pfLastEdge 0 then (1 : K) else 0)) ^ 1) := by
      rw [pow_one, hlin]
      exact Submodule.subset_span ⟨0, rfl⟩
    exact Submodule.smul_mem _ c hmem
  have hge1 : 1 ≤ cactusRankForm (le_refl 1) (pfaffianPoly_isHomogeneous K 1) := by
    have hne : pfaffianPoly K 1 ≠ 0 := by rw [hpf1]; exact MvPolynomial.X_ne_zero _
    have hmem : pfaffianPoly K 1 ∈
        diffDegSpace K (Submodule.span K ({pfaffianPoly K 1} : Set _)) 1 := by
      refine ⟨?_, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (pfaffianPoly_isHomogeneous K 1)⟩
      exact le_iSup (fun g => (Submodule.span K ({pfaffianPoly K 1} : Set _)).map
        (diffActionLinear g)) (1 : MvPolynomial (UpperIdx 2) K)
        ⟨pfaffianPoly K 1, Submodule.subset_span rfl, diffAction_one_left _⟩
    have : Module.Finite K
        (diffDegSpace K (Submodule.span K ({pfaffianPoly K 1} : Set _)) 1) :=
      finite_diffDegSpace K _ 1
    have hdim : 1 ≤ Module.finrank K
        (diffDegSpace K (Submodule.span K ({pfaffianPoly K 1} : Set _)) 1) := by
      rw [Nat.succ_le_iff, Module.finrank_pos_iff]
      exact ⟨⟨⟨pfaffianPoly K 1, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
    exact hdim.trans (sylvester_cactusRank_lower_bound (le_refl 1)
      (span_singleton_le_homogeneousSubmodule (pfaffianPoly_isHomogeneous K 1)) 1)
  have hchain := cactusRank_le_smoothableRank_le_waringRank (le_refl 1)
    (span_singleton_le_homogeneousSubmodule (pfaffianPoly_isHomogeneous K 1))
  exact ⟨hpf1, le_antisymm hle1 (hge1.trans (hchain.1.trans hchain.2)),
    le_antisymm ((hchain.1.trans hchain.2).trans hle1) hge1, by norm_num⟩

/-- **Table 2 Verification (`Example 4.2`, `n = 2..8`):**
Verifies the Sylvester (`C(2n, 2 * ⌊n/2⌋)`), Ranestad–Schreyer–Shafiei (`2^(2n - 2)`),
Derksen–Teitler (`3 * 2^(2n - 3)`), and cactus upper-bound (`2^(2n - 1)`) rows of Table 2. -/
theorem example4_2_table2_values :
    (((4 : ℕ).choose 2 = 6 ∧ 2 ^ 2 = 4 ∧ 3 * 2 ^ (2 * 2 - 3) = 6 ∧ 2 ^ (2 * 2 - 1) = 8) ∧
     ((6 : ℕ).choose 2 = 15 ∧ 2 ^ 4 = 16 ∧ 3 * 2 ^ (2 * 3 - 3) = 24 ∧ 2 ^ (2 * 3 - 1) = 32) ∧
     ((8 : ℕ).choose 4 = 70 ∧ 2 ^ 6 = 64 ∧ 3 * 2 ^ (2 * 4 - 3) = 96 ∧ 2 ^ (2 * 4 - 1) = 128) ∧
     ((10 : ℕ).choose 4 = 210 ∧ 2 ^ 8 = 256 ∧ 3 * 2 ^ (2 * 5 - 3) = 384 ∧ 2 ^ (2 * 5 - 1) = 512) ∧
     ((12 : ℕ).choose 6 = 924 ∧ 2 ^ 10 = 1024 ∧ 3 * 2 ^ (2 * 6 - 3) = 1536 ∧
      2 ^ (2 * 6 - 1) = 2048) ∧
     ((14 : ℕ).choose 6 = 3003 ∧ 2 ^ 12 = 4096 ∧ 3 * 2 ^ (2 * 7 - 3) = 6144 ∧
      2 ^ (2 * 7 - 1) = 8192) ∧
     ((16 : ℕ).choose 8 = 12870 ∧ 2 ^ 14 = 16384 ∧
      3 * 2 ^ (2 * 8 - 3) = 24576 ∧ 2 ^ (2 * 8 - 1) = 32768)) := by
  decide

/-! ## Section 3: Example 4.3 — Generic `n × n` Symmetric Determinants (`sdet_n`) -/

/-- **Example 4.3 (`example4_3_sdet_lower_bound`):**
For every `n ≥ 1` and `[Field K] [CharZero K]`,
`catalanNat (n + 1) - catalanNat n ≤ cr(sdet_n) ≤ sr(sdet_n) ≤ r(sdet_n)`. -/
theorem example4_3_sdet_lower_bound (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    catalanNat (n + 1) - catalanNat n ≤
        cactusRankForm hn (sdetPoly_isHomogeneous K n) ∧
      cactusRankForm hn (sdetPoly_isHomogeneous K n) ≤
        smoothableRankForm hn (sdetPoly_isHomogeneous K n) ∧
      smoothableRankForm hn (sdetPoly_isHomogeneous K n) ≤
        waringRankForm (sdetPoly_isHomogeneous K n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let e₀ : UpperLeIdx (m + 1) := sdetLastDiag m
  let φ : (Fin (m + 1) → K) → Matrix (UpperLeIdx (m + 1)) (UpperLeIdx (m + 1)) K :=
    fun u => symCongMat (colShearMat (Fin.last m) (-u))
  let φInv : (Fin (m + 1) → K) → Matrix (UpperLeIdx (m + 1)) (UpperLeIdx (m + 1)) K :=
    fun u => symCongMat (colShearMat (Fin.last m) u)
  have hInv1 : ∀ u, MvPolynomial.eval u (1 : MvPolynomial (Fin (m + 1)) K) ≠ 0 →
      φInv u * φ u = 1 := fun u _ => by
    dsimp only [φ, φInv]
    rw [symCongMat_mul, colShearMat_mul, neg_add_cancel, colShearMat_zero, symCongMat_one]
  have hInv2 : ∀ u, MvPolynomial.eval u (1 : MvPolynomial (Fin (m + 1)) K) ≠ 0 →
      φ u * φInv u = 1 := fun u _ => by
    dsimp only [φ, φInv]
    rw [symCongMat_mul, colShearMat_mul_neg, symCongMat_one]
  have hInv : ∀ u, MvPolynomial.eval u (1 : MvPolynomial (Fin (m + 1)) K) ≠ 0 →
      actForm (φ u) (sdetPoly K (m + 1)) = sdetPoly K (m + 1) ∧
      actForm (φInv u) (sdetPoly K (m + 1)) = sdetPoly K (m + 1) := fun u _ => by
    dsimp only [φ, φInv]
    rw [actForm_symCongMat_sdetPoly, actForm_symCongMat_sdetPoly,
      colShearMat_det, colShearMat_det, one_mul, one_smul]
    exact ⟨rfl, rfl⟩
  let c : UpperLeIdx (m + 1) → MvPolynomial (Fin (m + 1)) K :=
    fun e => (if e.1.1 = Fin.last m then 1 else MvPolynomial.X e.1.1) *
      (if e.1.2 = Fin.last m then 1 else MvPolynomial.X e.1.2)
  have hOrbit : ∀ u, MvPolynomial.eval u (1 : MvPolynomial (Fin (m + 1)) K) ≠ 0 →
      actDual (φInv u) (MvPolynomial.X e₀) =
        linForm (fun e => MvPolynomial.eval u (c e)) := fun u _ => by
    rw [actDual_X]
    unfold linForm
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    dsimp only [φInv, e₀, sdetLastDiag, c, symCongMat, Matrix.of_apply]
    rw [ite_pos' rfl, map_mul, colShearMat_apply, colShearMat_apply]
    by_cases h1 : e.1.1 = Fin.last m <;> by_cases h2 : e.1.2 = Fin.last m <;>
      simp [h1, h2]
  have hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule (UpperLeIdx (m + 1)) K 1 |
        ∃ u : Fin (m + 1) → K,
          MvPolynomial.eval u (1 : MvPolynomial (Fin (m + 1)) K) ≠ 0 ∧
          L.1 = linForm (fun e => MvPolynomial.eval u (c e)) } = ⊤ := by
    let S : Set (MvPolynomial.homogeneousSubmodule (UpperLeIdx (m + 1)) K 1) :=
      { L | ∃ u, MvPolynomial.eval u (1 : MvPolynomial (Fin (m + 1)) K) ≠ 0 ∧
          L.1 = linForm (fun e => MvPolynomial.eval u (c e)) }
    let L : (Fin (m + 1) → K) → MvPolynomial.homogeneousSubmodule (UpperLeIdx (m + 1)) K 1 :=
      fun u => ⟨linForm (fun e => MvPolynomial.eval u (c e)),
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩
    have hmem : ∀ u, L u ∈ Submodule.span K S := fun u =>
      Submodule.subset_span ⟨u, by simp, rfl⟩
    let mkX : UpperLeIdx (m + 1) → MvPolynomial.homogeneousSubmodule (UpperLeIdx (m + 1)) K 1 :=
      fun e => ⟨MvPolynomial.X e,
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K e)⟩
    have heval : ∀ (u : Fin (m + 1) → K) (e : UpperLeIdx (m + 1)),
        MvPolynomial.eval u (c e) =
          (if e.1.1 = Fin.last m then 1 else u e.1.1) *
            (if e.1.2 = Fin.last m then 1 else u e.1.2) := by
      intro u e; dsimp only [c]
      rw [map_mul]
      by_cases h1 : e.1.1 = Fin.last m <;> by_cases h2 : e.1.2 = Fin.last m <;> simp [h1, h2]
    have hXlast : mkX e₀ ∈ Submodule.span K S := by
      have heq : mkX e₀ = L 0 := by
        apply Subtype.ext
        change MvPolynomial.X e₀ = linForm (fun e => MvPolynomial.eval 0 (c e))
        unfold linForm
        rw [Finset.sum_eq_single e₀]
        · dsimp only; rw [heval]; simp [e₀, sdetLastDiag]
        · intro e _ hne
          dsimp only; rw [heval]
          by_cases h1 : e.1.1 = Fin.last m
          · by_cases h2 : e.1.2 = Fin.last m
            · exact absurd (Subtype.ext (Prod.ext h1 h2)) hne
            · simp [h1, h2]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ e₀) h
      rw [heq]; exact hmem 0
    have hLsingle : ∀ (p : Fin (m + 1)) (hp : p ≠ Fin.last m) (s : K),
        (L (fun r => if r = p then s else 0)).1 =
          MvPolynomial.X e₀ + s • MvPolynomial.X ⟨(p, Fin.last m), Fin.le_last p⟩ +
            (s * s) • MvPolynomial.X ⟨(p, p), le_refl p⟩ := by
      intro p hp s
      let epm : UpperLeIdx (m + 1) := ⟨(p, Fin.last m), Fin.le_last p⟩
      let epp : UpperLeIdx (m + 1) := ⟨(p, p), le_refl p⟩
      let u : Fin (m + 1) → K := fun r => if r = p then s else 0
      dsimp only [L]; unfold linForm
      let B3 : Finset (UpperLeIdx (m + 1)) := {e₀, epm, epp}
      rw [← Finset.sum_subset (s₁ := B3) (Finset.subset_univ _)]
      · have hne1 : e₀ ≠ epm := fun h => hp (congrArg (fun x => x.1.1) h).symm
        have hne2 : e₀ ≠ epp := fun h => hp (congrArg (fun x => x.1.1) h).symm
        have hne3 : epm ≠ epp := fun h => hp (congrArg (fun x => x.1.2) h).symm
        simp only [B3]
        rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
        rw [heval, heval, heval]
        simp only [e₀, sdetLastDiag, epm, epp, hp, ↓reduceIte, mul_one, one_smul]
        ring
      · intro e _ hnot
        simp only [B3, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        dsimp only; rw [heval]
        by_cases h1 : e.1.1 = Fin.last m
        · have h2 : e.1.2 = Fin.last m := le_antisymm (Fin.le_last _) (h1 ▸ e.2)
          exact absurd (Subtype.ext (Prod.ext h1 h2)) hnot.1
        · by_cases h2 : e.1.2 = Fin.last m
          · have h1p : e.1.1 ≠ p := fun h => hnot.2.1 (Subtype.ext (Prod.ext h h2))
            simp [h1, h2, h1p]
          · by_cases h1p : e.1.1 = p
            · have h2p : e.1.2 ≠ p := fun h => hnot.2.2 (Subtype.ext (Prod.ext h1p h))
              simp [h2, h1p, h2p]
            · simp [h1, h2, h1p]
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hXpm : ∀ (p : Fin (m + 1)) (hp : p ≠ Fin.last m),
        mkX ⟨(p, Fin.last m), Fin.le_last p⟩ ∈ Submodule.span K S := by
      intro p hp
      let epm : UpperLeIdx (m + 1) := ⟨(p, Fin.last m), Fin.le_last p⟩
      let epp : UpperLeIdx (m + 1) := ⟨(p, p), le_refl p⟩
      let u1 : Fin (m + 1) → K := fun r => if r = p then 1 else 0
      let u2 : Fin (m + 1) → K := fun r => if r = p then -1 else 0
      have hcomb : mkX epm = (2 : K)⁻¹ • (L u1 - L u2) := by
        apply Subtype.ext
        change MvPolynomial.X epm = (2 : K)⁻¹ • ((L u1).1 - (L u2).1)
        rw [hLsingle p hp 1, hLsingle p hp (-1)]
        simp only [one_smul, neg_smul, neg_mul_neg, one_mul]
        have hsub : ((MvPolynomial.X e₀ : MvPolynomial (UpperLeIdx (m + 1)) K) +
              MvPolynomial.X epm + MvPolynomial.X epp) -
            (MvPolynomial.X e₀ + -MvPolynomial.X epm + MvPolynomial.X epp) =
            (2 : K) • MvPolynomial.X epm := by
          rw [two_smul]; ring
        change MvPolynomial.X epm = (2 : K)⁻¹ •
          ((MvPolynomial.X e₀ + MvPolynomial.X epm + MvPolynomial.X epp) -
           (MvPolynomial.X e₀ + -MvPolynomial.X epm + MvPolynomial.X epp))
        rw [hsub, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
      rw [hcomb]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem u1) (hmem u2))
    have hXpp : ∀ (p : Fin (m + 1)) (hp : p ≠ Fin.last m),
        mkX ⟨(p, p), le_refl p⟩ ∈ Submodule.span K S := by
      intro p hp
      let u1 : Fin (m + 1) → K := fun r => if r = p then 1 else 0
      have hcomb : mkX ⟨(p, p), le_refl p⟩ =
          L u1 - mkX e₀ - mkX ⟨(p, Fin.last m), Fin.le_last p⟩ := by
        apply Subtype.ext
        change MvPolynomial.X ⟨(p, p), le_refl p⟩ =
          (L u1).1 - MvPolynomial.X e₀ - MvPolynomial.X ⟨(p, Fin.last m), Fin.le_last p⟩
        rw [hLsingle p hp 1]
        simp only [one_smul, one_mul]; ring
      rw [hcomb]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (hmem u1) hXlast) (hXpm p hp)
    refine span_eq_top_of_mem_X fun ⟨⟨p, q⟩, hpq⟩ => ?_
    change mkX ⟨(p, q), hpq⟩ ∈ Submodule.span K S
    by_cases hqm : q = Fin.last m
    · subst hqm
      by_cases hpm : p = Fin.last m
      · subst hpm; exact hXlast
      · exact hXpm p hpm
    · have hpm : p ≠ Fin.last m := fun h => hqm (le_antisymm (Fin.le_last _) (h ▸ hpq))
      by_cases hpq_eq : p = q
      · subst hpq_eq; exact hXpp p hpm
      · have hpq_lt : p < q := lt_of_le_of_ne hpq hpq_eq
        let u : Fin (m + 1) → K := fun r => if r = p ∨ r = q then 1 else 0
        let epq : UpperLeIdx (m + 1) := ⟨(p, q), hpq⟩
        let epm : UpperLeIdx (m + 1) := ⟨(p, Fin.last m), Fin.le_last p⟩
        let eqm : UpperLeIdx (m + 1) := ⟨(q, Fin.last m), Fin.le_last q⟩
        let epp : UpperLeIdx (m + 1) := ⟨(p, p), le_refl p⟩
        let eqq : UpperLeIdx (m + 1) := ⟨(q, q), le_refl q⟩
        have hsum : (L u).1 = MvPolynomial.X e₀ + MvPolynomial.X epm + MvPolynomial.X eqm +
            MvPolynomial.X epp + MvPolynomial.X eqq + MvPolynomial.X epq := by
          dsimp only [L]; unfold linForm
          let B6 : Finset (UpperLeIdx (m + 1)) := {e₀, epm, eqm, epp, eqq, epq}
          rw [← Finset.sum_subset (s₁ := B6) (Finset.subset_univ _)]
          · have h12 : e₀ ≠ epm := fun h => hpm (congrArg (fun x => x.1.1) h).symm
            have h13 : e₀ ≠ eqm := fun h => hqm (congrArg (fun x => x.1.1) h).symm
            have h14 : e₀ ≠ epp := fun h => hpm (congrArg (fun x => x.1.1) h).symm
            have h15 : e₀ ≠ eqq := fun h => hqm (congrArg (fun x => x.1.1) h).symm
            have h16 : e₀ ≠ epq := fun h => hpm (congrArg (fun x => x.1.1) h).symm
            have h23 : epm ≠ eqm := fun h => hpq_eq (congrArg (fun x => x.1.1) h)
            have h24 : epm ≠ epp := fun h => hpm (congrArg (fun x => x.1.2) h).symm
            have h25 : epm ≠ eqq := fun h => hqm (congrArg (fun x => x.1.2) h).symm
            have h26 : epm ≠ epq := fun h => hqm (congrArg (fun x => x.1.2) h).symm
            have h34 : eqm ≠ epp := fun h => hpm (congrArg (fun x => x.1.2) h).symm
            have h35 : eqm ≠ eqq := fun h => hqm (congrArg (fun x => x.1.2) h).symm
            have h36 : eqm ≠ epq := fun h => hqm (congrArg (fun x => x.1.2) h).symm
            have h45 : epp ≠ eqq := fun h => hpq_eq (congrArg (fun x => x.1.1) h)
            have h46 : epp ≠ epq := fun h => hpq_eq (congrArg (fun x => x.1.2) h)
            have h56 : eqq ≠ epq := fun h => hpq_eq (congrArg (fun x => x.1.1) h).symm
            simp only [B6]
            rw [Finset.sum_insert (by simp [h12, h13, h14, h15, h16]),
              Finset.sum_insert (by simp [h23, h24, h25, h26]),
              Finset.sum_insert (by simp [h34, h35, h36]),
              Finset.sum_insert (by simp [h45, h46]),
              Finset.sum_pair h56]
            rw [heval, heval, heval, heval, heval, heval]
            simp only [e₀, sdetLastDiag, epm, eqm, epp, eqq, epq, u, hpm, hqm, ↓reduceIte,
              true_or, or_true, mul_one, one_smul]
            ring
          · intro e _ hnot
            simp only [B6, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            dsimp only; rw [heval]
            by_cases h1 : e.1.1 = Fin.last m
            · have h2 : e.1.2 = Fin.last m := le_antisymm (Fin.le_last _) (h1 ▸ e.2)
              exact absurd (Subtype.ext (Prod.ext h1 h2)) hnot.1
            · by_cases h2 : e.1.2 = Fin.last m
              · have h1p : e.1.1 ≠ p := fun h => hnot.2.1 (Subtype.ext (Prod.ext h h2))
                have h1q : e.1.1 ≠ q := fun h => hnot.2.2.1 (Subtype.ext (Prod.ext h h2))
                simp [u, h1, h2, h1p, h1q]
              · by_cases h1p : e.1.1 = p
                · have h2p : e.1.2 ≠ p := fun h => hnot.2.2.2.1 (Subtype.ext (Prod.ext h1p h))
                  have h2q : e.1.2 ≠ q := fun h => hnot.2.2.2.2.2 (Subtype.ext (Prod.ext h1p h))
                  simp [u, h2, h1p, h2p, h2q]
                · by_cases h1q : e.1.1 = q
                  · have h2p : e.1.2 ≠ p := fun h => not_le_of_gt hpq_lt (h ▸ h1q ▸ e.2)
                    have h2q : e.1.2 ≠ q := fun h => hnot.2.2.2.2.1 (Subtype.ext (Prod.ext h1q h))
                    simp [u, h2, h1q, h2p, h2q]
                  · simp [u, h1, h2, h1p, h1q]
        have hcomb : mkX epq = L u - mkX e₀ - mkX epm - mkX eqm - mkX epp - mkX eqq := by
          apply Subtype.ext
          change MvPolynomial.X epq = (L u).1 - MvPolynomial.X e₀ - MvPolynomial.X epm -
            MvPolynomial.X eqm - MvPolynomial.X epp - MvPolynomial.X eqq
          rw [hsum]; ring
        change mkX epq ∈ Submodule.span K S
        rw [hcomb]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
          (Submodule.sub_mem _ (Submodule.sub_mem _ (hmem u) hXlast) (hXpm p hpm))
          (hXpm q hqm)) (hXpp p hpm)) (hXpp q hqm)
  have hmain := theorem1_1_irreducible_single_form (Nat.succ_pos m)
    (sdetPoly_isHomogeneous K (m + 1)) e₀ one_ne_zero φ φInv hInv1 hInv2 hInv c hOrbit hSpan
  have hdimF : Module.finrank K
      (diffSpaceTotal K (Submodule.span K ({sdetPoly K (m + 1)} : Set _))) =
      catalanNat (m + 2) := finrank_diffSpaceTotal_sdetPoly K (m + 1)
  have hdimD : Module.finrank K
      (diffSpaceTotal K
        (Submodule.span K ({MvPolynomial.pderiv e₀ (sdetPoly K (m + 1))} : Set _))) =
      catalanNat (m + 1) := by
    rw [show e₀ = sdetLastDiag m from rfl, pderiv_lastDiag_sdetPoly_succ,
      finrank_diffSpaceTotal_rename_form (sdetCastEmb_injective m) (sdetPoly K m),
      finrank_diffSpaceTotal_sdetPoly K m]
  rw [hdimF, hdimD] at hmain
  exact hmain

/-- **Narayana Degree-Index Shift Witness (`Example 4.3`):**
For every `n ≥ 1`, the true graded dimension `dim Diff_t(sdet_n)` equals `N(n + 1, t + 1)` (for
`0 ≤ t ≤ n`), which equals `1` at both `t = 0` and `t = n`, whereas the unshifted formula
`N(n + 1, t)` vanishes at `t = 0`. -/
theorem example4_3_narayana_index_witness (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    narayanaNat (n + 1) 0 = 0 ∧
    Module.finrank K
      (diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) 0) = 1 ∧
    Module.finrank K
      (diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) n) = 1 ∧
    (∀ t ≤ n, Module.finrank K
      (diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) t) =
        narayanaNat (n + 1) (t + 1)) := by
  refine ⟨?_, ?_, ?_, fun t ht => finrank_diffDegSpace_sdetPoly K ht⟩
  · unfold narayanaNat
    simp only [Nat.choose_zero_right, one_mul]
    have : 1 < n + 1 := by omega
    exact Nat.div_eq_of_lt this
  · rw [finrank_diffDegSpace_sdetPoly K (Nat.zero_le n)]
    unfold narayanaNat
    simp only [Nat.zero_add, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, mul_one]
    exact Nat.div_self (Nat.succ_pos n)
  · rw [finrank_diffDegSpace_sdetPoly K (le_refl n)]
    unfold narayanaNat
    simp only [Nat.choose_self, Nat.add_sub_cancel, one_mul, Nat.choose_succ_self_right]
    exact Nat.div_self (Nat.succ_pos n)

/-- **Apolar-Ideal Quadratic Generator Witness (`Example 4.3`):**
`sdet_3` itself is homogeneous of degree `3` (not quadratic), while quadratic differential
operators such as `∂_{0,0}^2` lie in the apolar ideal `(sdet_3)^⊥`
(`diffAction (X (0,0)^2) sdet_3 = 0`). -/
theorem example4_3_apolar_quadrics_witness (K : Type*) [Field K] :
    (sdetPoly K 3).IsHomogeneous 3 ∧
    diffAction ((MvPolynomial.X (⟨(0, 0), le_refl _⟩ : UpperLeIdx 3)) ^ 2) (sdetPoly K 3) = 0 := by
  refine ⟨sdetPoly_isHomogeneous K 3, ?_⟩
  let e00 : UpperLeIdx 3 := ⟨(0, 0), le_refl _⟩
  rw [sq, diffAction_mul, diffAction_X_eq_pderiv, diffAction_X_eq_pderiv]
  have h1 : MvPolynomial.pderiv e00 (sdetPoly K 3) =
      ((symMat K 3).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det := by
    unfold sdetPoly
    rw [pderiv_matrix_det]
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp only [symMat, Matrix.of_apply, Fin.val_zero, add_zero, pow_zero,
          one_smul, symIdx_self, MvPolynomial.pderiv_X_self, one_mul, e00]
      · intro c _ hc
        simp only [symMat, Matrix.of_apply]
        have hne : symIdx (0 : Fin 3) c ≠ e00 := fun h => by
          rw [symIdx_of_le (Fin.zero_le c)] at h
          exact hc (congrArg (fun x : UpperLeIdx 3 => x.1.2) h)
        rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp only [symMat, Matrix.of_apply]
      have hne : symIdx r c ≠ e00 := by
        intro h
        by_cases hrc : r ≤ c
        · rw [symIdx_of_le hrc] at h
          exact hr (congrArg (fun x : UpperLeIdx 3 => x.1.1) h)
        · have hcr : c ≤ r := le_of_not_ge hrc
          rw [symIdx_comm, symIdx_of_le hcr] at h
          exact hr (congrArg (fun x : UpperLeIdx 3 => x.1.2) h)
      rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, pderiv_matrix_det]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
  simp only [Matrix.submatrix_apply, symMat, Matrix.of_apply]
  have hr0 : (0 : Fin 3).succAbove r ≠ 0 := Fin.succAbove_ne 0 r
  have hc0 : (0 : Fin 3).succAbove c ≠ 0 := Fin.succAbove_ne 0 c
  have hne : symIdx ((0 : Fin 3).succAbove r) ((0 : Fin 3).succAbove c) ≠ e00 := by
    intro h
    by_cases hle : (0 : Fin 3).succAbove r ≤ (0 : Fin 3).succAbove c
    · rw [symIdx_of_le hle] at h
      exact hr0 (congrArg (fun x : UpperLeIdx 3 => x.1.1) h)
    · rw [symIdx_comm, symIdx_of_le (le_of_not_ge hle)] at h
      exact hc0 (congrArg (fun x : UpperLeIdx 3 => x.1.1) h)
  rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]

/-- **Characteristic-2 Collapse Witness (`Example 4.3` over `ZMod 2`):**
Over `ZMod 2`, `∂_{0,1} (sdet_2) = 0` (since `2 = 0`), so the variable `x_{0,1}` is unreachable by
partial differentiation and `dim Diff(sdet_2) = 4 < 5 = catalanNat 3`. -/
theorem example4_3_char2_collapse_witness :
    MvPolynomial.pderiv (⟨(0, 1), by decide⟩ : UpperLeIdx 2) (sdetPoly (ZMod 2) 2) = 0 ∧
    Module.finrank (ZMod 2)
      (diffSpaceTotal (ZMod 2)
        (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _))) = 4 ∧
    4 < catalanNat 3 := by
  let e00 : UpperLeIdx 2 := ⟨(0, 0), le_refl _⟩
  let e01 : UpperLeIdx 2 := ⟨(0, 1), by decide⟩
  let e11 : UpperLeIdx 2 := ⟨(1, 1), le_refl _⟩
  have hsdet : sdetPoly (ZMod 2) 2 =
      MvPolynomial.X e00 * MvPolynomial.X e11 - MvPolynomial.X e01 * MvPolynomial.X e01 := by
    unfold sdetPoly
    rw [Matrix.det_fin_two]
    simp only [symMat, Matrix.of_apply]
    have h00 : symIdx (0 : Fin 2) 0 = e00 := by ext <;> rfl
    have h11 : symIdx (1 : Fin 2) 1 = e11 := by ext <;> rfl
    have h01 : symIdx (0 : Fin 2) 1 = e01 := by ext <;> rfl
    have h10 : symIdx (1 : Fin 2) 0 = e01 := by rw [symIdx_comm]; exact h01
    rw [h00, h11, h01, h10]
  have hne00_01 : e00 ≠ e01 := by decide
  have hne00_11 : e00 ≠ e11 := by decide
  have hne01_11 : e01 ≠ e11 := by decide
  have hp01 : MvPolynomial.pderiv e01 (sdetPoly (ZMod 2) 2) = 0 := by
    rw [hsdet, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne hne00_01, MvPolynomial.pderiv_X_of_ne hne01_11.symm,
      MvPolynomial.pderiv_X_self]
    simp only [zero_mul, mul_zero, add_zero, one_mul, mul_one, zero_sub]
    have h2 : (2 : MvPolynomial (UpperLeIdx 2) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (UpperLeIdx 2) (ZMod 2)) 2,
        show (2 : ZMod 2) = 0 by decide, map_zero]
    calc -(MvPolynomial.X e01 + MvPolynomial.X e01)
        = -(2 * MvPolynomial.X e01) := by ring
      _ = 0 := by rw [h2, zero_mul, neg_zero]
  have hp00 : MvPolynomial.pderiv e00 (sdetPoly (ZMod 2) 2) = MvPolynomial.X e11 := by
    rw [hsdet, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne00_11.symm,
      MvPolynomial.pderiv_X_of_ne hne00_01.symm]
    ring
  have hp11 : MvPolynomial.pderiv e11 (sdetPoly (ZMod 2) 2) = MvPolynomial.X e00 := by
    rw [hsdet, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne hne00_11, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne hne01_11]
    ring
  let b : Fin 4 → MvPolynomial (UpperLeIdx 2) (ZMod 2) :=
    ![1, MvPolynomial.X e00, MvPolynomial.X e11, sdetPoly (ZMod 2) 2]
  have hEq : diffSpaceTotal (ZMod 2)
      (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _)) =
      Submodule.span (ZMod 2) (Set.range b) := by
    apply le_antisymm
    · have hclosed : ∀ (e : UpperLeIdx 2) (p : MvPolynomial (UpperLeIdx 2) (ZMod 2)),
          p ∈ Submodule.span (ZMod 2) (Set.range b) →
          MvPolynomial.pderiv e p ∈ Submodule.span (ZMod 2) (Set.range b) := by
        intro e p hp
        induction hp using Submodule.span_induction with
        | mem q hq =>
            rcases hq with ⟨k, rfl⟩
            fin_cases k
            · change MvPolynomial.pderiv e 1 ∈ _; simp
            · change MvPolynomial.pderiv e (MvPolynomial.X e00) ∈ _
              by_cases he : e = e00
              · subst he; rw [MvPolynomial.pderiv_X_self]
                exact Submodule.subset_span ⟨0, rfl⟩
              · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm he)]; exact Submodule.zero_mem _
            · change MvPolynomial.pderiv e (MvPolynomial.X e11) ∈ _
              by_cases he : e = e11
              · subst he; rw [MvPolynomial.pderiv_X_self]
                exact Submodule.subset_span ⟨0, rfl⟩
              · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm he)]; exact Submodule.zero_mem _
            · change MvPolynomial.pderiv e (sdetPoly (ZMod 2) 2) ∈ _
              have hall : e = e00 ∨ e = e01 ∨ e = e11 := by
                rcases e with ⟨⟨r, c⟩, hrc⟩
                fin_cases r <;> fin_cases c
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact absurd hrc (by decide)
                · exact Or.inr (Or.inr rfl)
              rcases hall with rfl | rfl | rfl
              · rw [hp00]; exact Submodule.subset_span ⟨2, rfl⟩
              · rw [hp01]; exact Submodule.zero_mem _
              · rw [hp11]; exact Submodule.subset_span ⟨1, rfl⟩
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c ih
      have hdiff_closed : ∀ (Θ p : MvPolynomial (UpperLeIdx 2) (ZMod 2)),
          p ∈ Submodule.span (ZMod 2) (Set.range b) →
          diffAction Θ p ∈ Submodule.span (ZMod 2) (Set.range b) := by
        intro Θ
        induction Θ using MvPolynomial.induction_on with
        | C a =>
            intro p hp; rw [diffAction_C_left]; exact Submodule.smul_mem _ a hp
        | add q₁ q₂ ih1 ih2 =>
            intro p hp; rw [diffAction_add_left]; exact Submodule.add_mem _ (ih1 p hp) (ih2 p hp)
        | mul_X q e ih =>
            intro p hp
            rw [diffAction_mul, diffAction_X_eq_pderiv]
            exact ih _ (hclosed e p hp)
      rw [diffSpaceTotal]
      refine iSup_le fun Θ => ?_
      rintro _ ⟨f, hf, rfl⟩
      rcases Submodule.mem_span_singleton.mp hf with ⟨c, rfl⟩
      change diffAction Θ (c • sdetPoly (ZMod 2) 2) ∈ _
      rw [diffAction_smul_right]
      exact Submodule.smul_mem _ c (hdiff_closed Θ _ (Submodule.subset_span ⟨3, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · change (1 : MvPolynomial (UpperLeIdx 2) (ZMod 2)) ∈ diffSpaceTotal _ _
        have h1 : diffAction (MvPolynomial.X e11 * MvPolynomial.X e00) (sdetPoly (ZMod 2) 2) = 1 := by
          rw [diffAction_mul, diffAction_X_eq_pderiv, diffAction_X_eq_pderiv, hp00,
            MvPolynomial.pderiv_X_self]
        exact le_iSup (fun g => (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _)).map
          (diffActionLinear g)) (MvPolynomial.X e11 * MvPolynomial.X e00)
          ⟨sdetPoly (ZMod 2) 2, Submodule.subset_span rfl, h1⟩
      · change MvPolynomial.X e00 ∈ diffSpaceTotal _ _
        exact le_iSup (fun g => (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _)).map
          (diffActionLinear g)) (MvPolynomial.X e11)
          ⟨sdetPoly (ZMod 2) 2, Submodule.subset_span rfl, by
            change diffAction (MvPolynomial.X e11) (sdetPoly (ZMod 2) 2) = MvPolynomial.X e00
            rw [diffAction_X_eq_pderiv, hp11]⟩
      · change MvPolynomial.X e11 ∈ diffSpaceTotal _ _
        exact le_iSup (fun g => (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _)).map
          (diffActionLinear g)) (MvPolynomial.X e00)
          ⟨sdetPoly (ZMod 2) 2, Submodule.subset_span rfl, by
            change diffAction (MvPolynomial.X e00) (sdetPoly (ZMod 2) 2) = MvPolynomial.X e11
            rw [diffAction_X_eq_pderiv, hp00]⟩
      · change sdetPoly (ZMod 2) 2 ∈ diffSpaceTotal _ _
        exact le_iSup (fun g => (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _)).map
          (diffActionLinear g)) 1
          ⟨sdetPoly (ZMod 2) 2, Submodule.subset_span rfl, diffAction_one_left _⟩
  have hli : LinearIndependent (ZMod 2) b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff : ∀ μ : UpperLeIdx 2 →₀ ℕ,
        c 0 * (b 0).coeff μ + c 1 * (b 1).coeff μ + c 2 * (b 2).coeff μ +
          c 3 * (b 3).coeff μ = 0 := by
      intro μ
      have h := congrArg (fun p : MvPolynomial (UpperLeIdx 2) (ZMod 2) => p.coeff μ) hc
      rw [MvPolynomial.coeff_sum, Fin.sum_univ_four, coeff_zero'] at h
      simpa only [MvPolynomial.coeff_smul, smul_eq_mul] using h
    have hc0 : c 0 = 0 := by
      have h := hcoeff 0
      have h3 : (b 3).coeff 0 = 0 := by
        change (sdetPoly (ZMod 2) 2).coeff 0 = 0
        rw [hsdet, MvPolynomial.coeff_sub, coeff_X_mul_X', coeff_X_mul_X']
        have hne1 : Finsupp.single e00 1 + Finsupp.single e11 1 ≠ (0 : UpperLeIdx 2 →₀ ℕ) := by
          intro heq
          have hv := congrArg (fun f : UpperLeIdx 2 →₀ ℕ => f e00) heq
          simp [hne00_11] at hv
        have hne2 : Finsupp.single e01 1 + Finsupp.single e01 1 ≠ (0 : UpperLeIdx 2 →₀ ℕ) := by
          intro heq
          have hv := congrArg (fun f : UpperLeIdx 2 →₀ ℕ => f e01) heq
          simp at hv
        rw [ite_neg' hne1, ite_neg' hne2, sub_self]
      have h1 : (b 1).coeff 0 = 0 := by
        change (MvPolynomial.X e00).coeff 0 = 0
        rw [MvPolynomial.coeff_X]; simp
      have h2 : (b 2).coeff 0 = 0 := by
        change (MvPolynomial.X e11).coeff 0 = 0
        rw [MvPolynomial.coeff_X]; simp
      have h0 : (b 0).coeff 0 = 1 := by change (1 : MvPolynomial _ (ZMod 2)).coeff 0 = 1; simp
      rw [h0, h1, h2, h3] at h; simpa using h
    have hc1 : c 1 = 0 := by
      have h := hcoeff (Finsupp.single e00 1)
      have h3 : (b 3).coeff (Finsupp.single e00 1) = 0 := by
        change (sdetPoly (ZMod 2) 2).coeff (Finsupp.single e00 1) = 0
        rw [hsdet, MvPolynomial.coeff_sub, coeff_X_mul_X', coeff_X_mul_X']
        have hne1 : Finsupp.single e00 1 + Finsupp.single e11 1 ≠ Finsupp.single e00 1 := by
          intro heq
          have hv := congrArg (fun f : UpperLeIdx 2 →₀ ℕ => f e11) heq
          simp [hne00_11.symm] at hv
        have hne2 : Finsupp.single e01 1 + Finsupp.single e01 1 ≠ Finsupp.single e00 1 := by
          intro heq
          have hv := congrArg (fun f : UpperLeIdx 2 →₀ ℕ => f e01) heq
          simp [hne00_01] at hv
        rw [ite_neg' hne1, ite_neg' hne2, sub_self]
      have h2 : (b 2).coeff (Finsupp.single e00 1) = 0 := by
        change (MvPolynomial.X e11).coeff (Finsupp.single e00 1) = 0
        rw [MvPolynomial.coeff_X]
        have hne : Finsupp.single e11 1 ≠ Finsupp.single e00 1 := fun heq =>
          hne00_11 ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq).symm
        rw [ite_neg' hne]
      have h1 : (b 1).coeff (Finsupp.single e00 1) = 1 := by
        change (MvPolynomial.X e00).coeff (Finsupp.single e00 1) = 1
        rw [MvPolynomial.coeff_X, ite_pos' rfl]
      rw [hc0, zero_mul, zero_add, h1, h2, h3] at h; simpa using h
    have hc2 : c 2 = 0 := by
      have h := hcoeff (Finsupp.single e11 1)
      have h3 : (b 3).coeff (Finsupp.single e11 1) = 0 := by
        change (sdetPoly (ZMod 2) 2).coeff (Finsupp.single e11 1) = 0
        rw [hsdet, MvPolynomial.coeff_sub, coeff_X_mul_X', coeff_X_mul_X']
        have hne1 : Finsupp.single e00 1 + Finsupp.single e11 1 ≠ Finsupp.single e11 1 := by
          intro heq
          have hv := congrArg (fun f : UpperLeIdx 2 →₀ ℕ => f e00) heq
          simp [hne00_11] at hv
        have hne2 : Finsupp.single e01 1 + Finsupp.single e01 1 ≠ Finsupp.single e11 1 := by
          intro heq
          have hv := congrArg (fun f : UpperLeIdx 2 →₀ ℕ => f e01) heq
          simp [hne01_11.symm] at hv
        rw [ite_neg' hne1, ite_neg' hne2, sub_self]
      have h2 : (b 2).coeff (Finsupp.single e11 1) = 1 := by
        change (MvPolynomial.X e11).coeff (Finsupp.single e11 1) = 1
        rw [MvPolynomial.coeff_X, ite_pos' rfl]
      rw [hc0, hc1, zero_mul, zero_mul, zero_add, zero_add, h2, h3] at h; simpa using h
    have hc3 : c 3 = 0 := by
      have h := hcoeff (Finsupp.single e00 1 + Finsupp.single e11 1)
      have h3 : (b 3).coeff (Finsupp.single e00 1 + Finsupp.single e11 1) = 1 := by
        change (sdetPoly (ZMod 2) 2).coeff (Finsupp.single e00 1 + Finsupp.single e11 1) = 1
        rw [hsdet, MvPolynomial.coeff_sub, coeff_X_mul_X', coeff_X_mul_X']
        have hne : Finsupp.single e01 1 + Finsupp.single e01 1 ≠
            Finsupp.single e00 1 + Finsupp.single e11 1 := by
          intro heq
          have hv := congrArg (fun f : UpperLeIdx 2 →₀ ℕ => f e01) heq
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hne00_01.symm, Finsupp.single_eq_of_ne hne01_11] at hv
          omega
        rw [ite_pos' rfl, ite_neg' hne, sub_zero]
      rw [hc0, hc1, hc2, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add, h3] at h
      simpa using h
    intro i; fin_cases i <;> assumption
  refine ⟨hp01, ?_, by decide⟩
  rw [hEq, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Non-Symmetric Plücker Dimension Failure Witness (`Example 4.3` vs `Example 4.1`):**
For the non-symmetric `2 × 2` determinant `det_2`, all four `1 × 1` minors are linearly independent
in `Diff_1(det_2)`, so `dim Diff_1(det_2) = 4 > 3 = narayanaNat 3 2` (showing why symmetry
`X = Xᵀ` is essential for the symmetric Plücker straightening relation and Narayana bound). -/
theorem example4_3_nonsymm_plucker_failure_witness (K : Type*) [Field K] [CharZero K] :
    Module.finrank K
      (diffDegSpace K (Submodule.span K ({detPoly K 2} : Set _)) 1) = 4 ∧
    narayanaNat 3 2 < 4 := by
  have hdet2 : detPoly K 2 =
      MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) * MvPolynomial.X ((1 : Fin 2), (1 : Fin 2)) -
        MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)) * MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)) := by
    unfold detPoly; rw [Matrix.det_fin_two]; rfl
  have hXmem : ∀ p : Fin 2 × Fin 2,
      MvPolynomial.X p ∈ diffDegSpace K (Submodule.span K ({detPoly K 2} : Set _)) 1 := by
    rintro ⟨r, c⟩
    refine ⟨?_, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K _)⟩
    fin_cases r <;> fin_cases c
    · exact le_iSup (fun g => (Submodule.span K ({detPoly K 2} : Set _)).map (diffActionLinear g))
        (MvPolynomial.X ((1 : Fin 2), (1 : Fin 2)))
        ⟨detPoly K 2, Submodule.subset_span rfl, by
          change diffAction (MvPolynomial.X ((1 : Fin 2), (1 : Fin 2))) (detPoly K 2) = _
          rw [diffAction_X_eq_pderiv, hdet2, map_sub,
            MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
          simp⟩
    · exact le_iSup (fun g => (Submodule.span K ({detPoly K 2} : Set _)).map (diffActionLinear g))
        (-MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)))
        ⟨detPoly K 2, Submodule.subset_span rfl, by
          change diffAction (-MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))) (detPoly K 2) = _
          rw [show (-MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)) : MvPolynomial _ K) =
              (-1 : K) • MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)) by simp,
            diffAction_smul_left, diffAction_X_eq_pderiv, hdet2, map_sub,
            MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
          simp⟩
    · exact le_iSup (fun g => (Submodule.span K ({detPoly K 2} : Set _)).map (diffActionLinear g))
        (-MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)))
        ⟨detPoly K 2, Submodule.subset_span rfl, by
          change diffAction (-MvPolynomial.X ((0 : Fin 2), (1 : Fin 2))) (detPoly K 2) = _
          rw [show (-MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)) : MvPolynomial _ K) =
              (-1 : K) • MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)) by simp,
            diffAction_smul_left, diffAction_X_eq_pderiv, hdet2, map_sub,
            MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
          simp⟩
    · exact le_iSup (fun g => (Submodule.span K ({detPoly K 2} : Set _)).map (diffActionLinear g))
        (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)))
        ⟨detPoly K 2, Submodule.subset_span rfl, by
          change diffAction (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2))) (detPoly K 2) = _
          rw [diffAction_X_eq_pderiv, hdet2, map_sub,
            MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
          simp⟩
  have hEq : diffDegSpace K (Submodule.span K ({detPoly K 2} : Set _)) 1 =
      Submodule.span K (Set.range fun p : Fin 2 × Fin 2 => (MvPolynomial.X p : MvPolynomial _ K)) := by
    apply le_antisymm
    · intro f hf
      have hf1 : f ∈ MvPolynomial.homogeneousSubmodule (Fin 2 × Fin 2) K 1 := hf.2
      have htop : Submodule.span K
          (Set.range fun p : Fin 2 × Fin 2 =>
            (⟨MvPolynomial.X p, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
              (MvPolynomial.isHomogeneous_X K p)⟩ :
              MvPolynomial.homogeneousSubmodule (Fin 2 × Fin 2) K 1)) = ⊤ :=
        span_eq_top_of_mem_X fun p => Submodule.subset_span ⟨p, rfl⟩
      have hmem : (⟨f, hf1⟩ : MvPolynomial.homogeneousSubmodule (Fin 2 × Fin 2) K 1) ∈
          (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin 2) K 1)) := trivial
      rw [← htop] at hmem
      have hmap : f ∈ (Submodule.span K _).map (Submodule.subtype _) :=
        Submodule.mem_map_of_mem hmem
      rw [Submodule.map_span] at hmap
      have hrg : (Submodule.subtype _) '' (Set.range fun p : Fin 2 × Fin 2 =>
          (⟨MvPolynomial.X p, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
            (MvPolynomial.isHomogeneous_X K p)⟩ :
            MvPolynomial.homogeneousSubmodule (Fin 2 × Fin 2) K 1)) =
          Set.range fun p : Fin 2 × Fin 2 => (MvPolynomial.X p : MvPolynomial _ K) := by
        ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
        · rintro ⟨p, rfl⟩
          exact ⟨⟨MvPolynomial.X p, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
            (MvPolynomial.isHomogeneous_X K p)⟩, ⟨p, rfl⟩, rfl⟩
      rwa [hrg] at hmap
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hXmem p
  have hli : LinearIndependent K (fun p : Fin 2 × Fin 2 => (MvPolynomial.X p : MvPolynomial _ K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h := congrArg (fun q : MvPolynomial (Fin 2 × Fin 2) K => q.coeff (Finsupp.single p 1)) hc
    rw [MvPolynomial.coeff_sum, coeff_zero', Finset.sum_eq_single p] at h
    · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_X] using h
    · intro q _ hqp
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X,
        ite_neg' (fun heq => hqp ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)),
        smul_zero]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  refine ⟨?_, by decide⟩
  rw [hEq, finrank_span_eq_card hli]
  decide

/-- **Table 3 Verification (`Example 4.3`, `n = 2..8`):**
Verifies the Sylvester (`N(n + 1, n / 2 + 1)`), Derksen–Teitler (`C_{n + 1} - C_n`), and
cactus upper-bound (`C_{n + 1}`) rows of Table 3. -/
theorem example4_3_table3_values :
    ((narayanaNat 3 2 = 3 ∧ catalanNat 3 - catalanNat 2 = 3 ∧ catalanNat 3 = 5) ∧
     (narayanaNat 4 2 = 6 ∧ catalanNat 4 - catalanNat 3 = 9 ∧ catalanNat 4 = 14) ∧
     (narayanaNat 5 3 = 20 ∧ catalanNat 5 - catalanNat 4 = 28 ∧ catalanNat 5 = 42) ∧
     (narayanaNat 6 3 = 50 ∧ catalanNat 6 - catalanNat 5 = 90 ∧ catalanNat 6 = 132) ∧
     (narayanaNat 7 4 = 175 ∧ catalanNat 7 - catalanNat 6 = 297 ∧ catalanNat 7 = 429) ∧
     (narayanaNat 8 4 = 490 ∧ catalanNat 8 - catalanNat 7 = 1001 ∧ catalanNat 8 = 1430) ∧
     (narayanaNat 9 5 = 1764 ∧ catalanNat 9 - catalanNat 8 = 3432 ∧ catalanNat 9 = 4862)) := by
  decide

end PNP.DT14DetPfaffSymDetBounds
