/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Yabe15ClowDetUpperBoundCore

/-!
# Akihiro Yabe (2015), Permanent Hessian Inertia & Determinantal Lower Bound (Theorem 1.7)

This module formalizes Section 3 and Theorem 1.7 of Akihiro Yabe (2015),
"Bi-polynomial rank and determinantal complexity" (arXiv:1504.00151), using a
purely algebraic, spectral-theorem-free proof over every strictly ordered field
`F` (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, zero
ordered-field algebra):

1. **Algebraic Inertia Bound (`lem3_1_hessian_neg_subspace_le_det`, Lemma 3.1):**
   At any zero `x_0` of `f` admitting `HasDetRep F f m`, the formal Hessian decomposes as
   `formalHessian f x_0 = Q + Q^T` with `Q.rank <= m`. Consequently, any subspace `V` on
   which the Hessian quadratic form is strictly negative definite satisfies
   `Module.finrank F V <= m`.
2. **Exact Permanent Hessian at `sigmaMat F d` (`d >= 3`):**
   At `Sigma_d` (all ones except `(d - 1, d - 1) = 1 - d`), we have `perm(Sigma_d) = 0`
   and `formalHessian (permPoly F d) (uncurry (sigmaMat F d)) = (d - 3)! * H_0`.
3. **Repaired Block Congruence (`[YAB15-E1]`, `[YAB15-E3]`, `[YAB15-E4]`):**
   We prove the exact congruence `P * B * P = (-2) * S_d` (repairing the missing minus sign
   in Yabe's display `[YAB15-E1]`) and the exact block-diagonal Schur congruence
   `T * H_0 * T^T = diag(S_{d-1} \otimes B, -((d - 1) / (d - 2)) * C * B^{-1} * C)`
   (repairing the missing `(d - 1)` numerator factor `[YAB15-E3]` and block-cancellation
   bookkeeping `[YAB15-E4]`).
4. **Explicit `((d - 1)^2 + 1)`-Dimensional Negative-Definite Subspace & Theorem 1.7:**
   Without eigenvalues, we construct an explicit linear map from `YabeParamIdx d -> F`
   (of dimension `(d - 1)^2 + 1`) whose quadratic form under `H_0` is an explicit negative
   sum of squares. Combined with direct `d = 1` and `d = 2` boundary proofs (`[YAB15-E2]`),
   this yields `thm1_7_perm_det_lower_bound`: for every `1 <= d`,
   `HasDetRep F (permPoly F d) m -> (d - 1) ^ 2 + 1 <= m`.
-/

namespace PNP.Yabe15PermHessianInertiaTheorem

open PNP.CaiChenLiCharNe2HessianCore
open scoped BigOperators Matrix

/-! ## Section 1: Pure Algebraic Inertia Bound (Lemma 3.1) -/

/-- Dot-product adjoint identity `v . (Q^T *v v) = (Q *v v) . v`. -/
theorem dotProduct_mulVec_transpose {R : Type*} [CommSemiring R] {n : Type*} [Fintype n]
    (Q : Matrix n n R) (v : n → R) :
    dotProduct v (Qᵀ *ᵥ v) = dotProduct (Q *ᵥ v) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Congruence adjoint identity `(A^T *v v) . w = v . (A *v w)`. -/
theorem dotProduct_transpose_mulVec {R : Type*} [CommSemiring R] {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n R) (v : m → R) (w : n → R) :
    dotProduct (Aᵀ *ᵥ v) w = dotProduct v (A *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Pure linear-algebraic inertia bound: if `v . ((Q + Q^T) *v v) < 0` on all nonzero vectors of
a subspace `V`, then `V` meets `ker Q` trivially and `finrank F V <= Q.rank`. -/
theorem lem3_1_neg_def_subspace_dim_le_rank
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n F) (V : Submodule F (n → F))
    (hneg : ∀ v ∈ V, v ≠ 0 → dotProduct v ((Q + Qᵀ) *ᵥ v) < 0) :
    Module.finrank F V ≤ Q.rank := by
  let f : V →ₗ[F] (n → F) := Q.mulVecLin.domRestrict V
  have hker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hfv
    have hQv : Q *ᵥ v = 0 := by simpa [f, Matrix.mulVecLin_apply] using hfv
    have hquad : dotProduct v ((Q + Qᵀ) *ᵥ v) = 0 := by
      rw [Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_transpose, hQv, dotProduct_zero,
        zero_dotProduct, add_zero]
    by_contra hne
    have hv0 : v ≠ 0 := fun h0 => hne (Subtype.ext h0)
    exact lt_irrefl (0 : F) (hquad ▸ hneg v hv hv0)
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  have hrange_le : LinearMap.range f ≤ LinearMap.range Q.mulVecLin := by
    rintro y ⟨⟨v, _⟩, rfl⟩
    exact ⟨v, rfl⟩
  calc Module.finrank F V
      = Module.finrank F (LinearMap.range f) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank F (LinearMap.range Q.mulVecLin) := Submodule.finrank_mono hrange_le
    _ = Q.rank := rfl

private theorem matrix_rank_mul_le_left {F : Type*} [Field F] {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m F) (B : Matrix m n F) :
    (A * B).rank ≤ A.rank := by
  change Module.finrank F (LinearMap.range (A * B).mulVecLin) ≤
    Module.finrank F (LinearMap.range A.mulVecLin)
  refine Submodule.finrank_mono ?_
  rintro y ⟨x, rfl⟩
  exact ⟨B *ᵥ x, by simp [Matrix.mulVec_mulVec]⟩

private theorem matrix_rank_mul_le_right {F : Type*} [Field F] {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m F) (B : Matrix m n F) :
    (A * B).rank ≤ B.rank := by
  change Module.finrank F (LinearMap.range (A * B).mulVecLin) ≤
    Module.finrank F (LinearMap.range B.mulVecLin)
  have hcomp : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
    ext x i; simp [Matrix.mulVec_mulVec]
  rw [hcomp, LinearMap.range_comp]
  exact Submodule.finrank_map_le A.mulVecLin (LinearMap.range B.mulVecLin)

/-- At `diagZeroPrefix F m s` with `s < m`, the formal Hessian of `detPoly F m` splits as
`Q_0 + Q_0^T` with `Q_0.rank <= m` (uniformly covering every `s < m` via row `0`). -/
theorem formalHessian_detPoly_diagZeroPrefix_eq_add_transpose
    {F : Type*} [Field F] {m s : ℕ} (hs : s < m) :
    ∃ Q₀ : Matrix (Fin m × Fin m) (Fin m × Fin m) F,
      formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s)) = Q₀ + Q₀ᵀ ∧
      Q₀.rank ≤ m := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt hs
  let r₀ : Fin m := ⟨0, hm⟩
  let H : Matrix (Fin m × Fin m) (Fin m × Fin m) F :=
    formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s))
  let Q₀ : Matrix (Fin m × Fin m) (Fin m × Fin m) F :=
    Matrix.of fun p q => if p.1 = r₀ then H p q else 0
  have hH_diag : ∀ i j l : Fin m, H (i, j) (i, l) = 0 := fun i j l => by
    dsimp only [H]
    rw [formalHessian_detPoly_apply]
    exact Finset.sum_eq_zero fun σ _ => by simp
  have hH_off : ∀ i j k l : Fin m, i ≠ r₀ → k ≠ r₀ → H (i, j) (k, l) = 0 := fun i j k l hi hk => by
    dsimp only [H]
    rw [formalHessian_detPoly_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hcond
    · have hr0_mem : r₀ ∈ (Finset.univ.erase i).erase k :=
        Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ r₀⟩⟩
      have hzero_fac : diagZeroPrefix F m s r₀ (σ r₀) = 0 := by
        dsimp only [diagZeroPrefix, Matrix.of_apply, r₀]
        have hlt : ¬ (m - s ≤ 0) := by omega
        simp only [hlt, and_false, ↓reduceIte]
      rw [Finset.prod_eq_zero hr0_mem hzero_fac, smul_zero]
    · rfl
  have hH_symm : Hᵀ = H := formalHessian_transpose (detPoly F m) _
  have hsum : H = Q₀ + Q₀ᵀ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.add_apply, Matrix.transpose_apply, Q₀, Matrix.of_apply]
    by_cases hi : i = r₀
    · subst hi
      by_cases hk : k = r₀
      · subst hk; simp [hH_diag]
      · simp [hk]
    · by_cases hk : k = r₀
      · subst hk
        have hsym := congrFun (congrFun hH_symm (i, j)) (r₀, l)
        simp only [Matrix.transpose_apply] at hsym
        simp [hi, hsym]
      · simp [hi, hk, hH_off i j k l hi hk]
  have hrank : Q₀.rank ≤ m := by
    let S : Submodule F (Fin m × Fin m → F) :=
      { carrier := {w | ∀ p : Fin m × Fin m, p.1 ≠ r₀ → w p = 0}
        add_mem' := fun ha hb p hp => by simp [ha p hp, hb p hp]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ ha p hp => by simp [ha p hp] }
    have hrange_le : LinearMap.range Q₀.mulVecLin ≤ S := by
      rintro _ ⟨v, rfl⟩ ⟨i, j⟩ hi
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q₀, Matrix.of_apply, hi,
        ↓reduceIte, zero_mul, Finset.sum_const_zero]
    let eS : S ≃ₗ[F] (Fin m → F) :=
      { toFun := fun w j => w.1 (r₀, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => ⟨fun p => if p.1 = r₀ then u p.2 else 0, fun p hp => by simp [hp]⟩
        left_inv := fun w => Subtype.ext (funext fun ⟨i, j⟩ => by
          by_cases hi : i = r₀
          · subst hi; simp
          · simp [hi, w.2 (i, j) hi])
        right_inv := fun u => funext fun j => by simp }
    calc Q₀.rank
        = Module.finrank F (LinearMap.range Q₀.mulVecLin) := rfl
      _ ≤ Module.finrank F S := Submodule.finrank_mono hrange_le
      _ = Module.finrank F (Fin m → F) := eS.finrank_eq
      _ = m := Module.finrank_fin_fun F
  exact ⟨Q₀, hsum, hrank⟩

/-- For any affine determinantal representation `rep : AffineDetRep F f m` and zero `x_0` of `f`,
the formal Hessian decomposes as `formalHessian f x_0 = Q + Q^T` with `Q.rank <= m`. -/
theorem formalHessian_eq_add_transpose_of_affineDetRep
    {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ F} {m : ℕ} (rep : AffineDetRep F f m)
    (x₀ : σ → F) (hzero : MvPolynomial.eval x₀ f = 0) :
    ∃ Q : Matrix σ σ F, formalHessian f x₀ = Q + Qᵀ ∧ Q.rank ≤ m := by
  classical
  let Y : Matrix (Fin m) (Fin m) F := rep.evalAt x₀
  have hYdet : Y.det = 0 := by rw [rep.det_evalAt x₀, hzero]
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have h1 : Y.det = 1 := Matrix.det_fin_zero
    exact zero_ne_one (hYdet.symm.trans h1)
  obtain ⟨C, D, hC, hD, hCYD⟩ := exists_invertible_mul_eq_diagZeroPrefix Y
  have hs_lt : Y.rank < m := by
    have hle : Y.rank ≤ m := by
      calc Y.rank = Module.finrank F (LinearMap.range Y.mulVecLin) := rfl
        _ ≤ Module.finrank F (Fin m → F) := Submodule.finrank_le _
        _ = m := Module.finrank_fin_fun F
    by_contra hge
    have heq : Y.rank = m := by omega
    rw [heq] at hCYD
    have hdiag1 : diagZeroPrefix F m m = (1 : Matrix (Fin m) (Fin m) F) := by
      ext i j; simp [diagZeroPrefix, Matrix.one_apply]
    rw [hdiag1] at hCYD
    have hdet1 : (C * Y * D).det = 1 := by rw [hCYD, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, hYdet, mul_zero, zero_mul] at hdet1
    exact zero_ne_one hdet1
  -- Rescale row `0` of `C` by `(C.det * D.det)^-1` so `C'.det * D.det = 1` while leaving
  -- `diagZeroPrefix F m Y.rank` unchanged (its row `0` is identically zero since `Y.rank < m`).
  let r₀ : Fin m := ⟨0, hm⟩
  have hCD_ne : C.det * D.det ≠ 0 := mul_ne_zero hC.ne_zero hD.ne_zero
  let S_row : Matrix (Fin m) (Fin m) F :=
    Matrix.diagonal fun i : Fin m => if i = r₀ then (C.det * D.det)⁻¹ else 1
  let C' : Matrix (Fin m) (Fin m) F := S_row * C
  have hSdet : S_row.det = (C.det * D.det)⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single r₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  have hC'D_det : C'.det * D.det = 1 := by
    rw [Matrix.det_mul, hSdet, mul_assoc, inv_mul_cancel₀ hCD_ne]
  have hC'YD : C' * Y * D = diagZeroPrefix F m Y.rank := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc C, hCYD]
    ext i j
    simp only [S_row, Matrix.diagonal_mul, diagZeroPrefix, Matrix.of_apply]
    by_cases hi : i = r₀
    · subst hi
      have hnot : ¬ (m - Y.rank ≤ 0) := by omega
      simp [r₀, hnot]
    · simp [hi]
  let rep' : AffineDetRep F f m := rep.mulLeftRight C' D hC'D_det
  have hrep'_eval : rep'.evalAt x₀ = diagZeroPrefix F m Y.rank := by
    rw [← hC'YD]
    ext i j
    simp only [rep', AffineDetRep.mulLeftRight, AffineDetRep.evalAt, Y, Matrix.of_apply,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_add, add_mul]
    congr 1
    rw [Finset.sum_comm]
    trans ∑ a : Fin m, ∑ b : Fin m, ∑ s : σ, C' i a * (rep.linPart (a, b) s * x₀ s) * D b j
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring
    · rw [Finset.sum_comm]
  let L : Matrix (Fin m × Fin m) σ F := Matrix.of rep'.linPart
  have hHess_eq :
      formalHessian f x₀ =
        Lᵀ * formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m Y.rank)) * L := by
    have haeval : f = MvPolynomial.aeval (fun k : Fin m × Fin m =>
        MvPolynomial.C (rep'.constPart k.1 k.2) +
          ∑ s : σ, MvPolynomial.C (L k s) * MvPolynomial.X s) (detPoly F m) :=
      rep'.aeval_detPoly_eq.symm
    conv_lhs => rw [haeval]
    rw [formalHessian_aeval_affine (fun k => rep'.constPart k.1 k.2) L (detPoly F m) x₀]
    refine congrArg (fun M => Lᵀ * M * L) (congrArg (formalHessian (detPoly F m)) (funext fun ⟨i, j⟩ => ?_))
    have hpt := congrFun (congrFun hrep'_eval i) j
    simpa [L, AffineDetRep.evalAt, Function.uncurry] using hpt
  obtain ⟨Q₀, hQ₀_sum, hQ₀_rank⟩ :=
    formalHessian_detPoly_diagZeroPrefix_eq_add_transpose (F := F) hs_lt
  refine ⟨Lᵀ * Q₀ * L, ?_, ?_⟩
  · rw [hHess_eq, hQ₀_sum, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  · calc (Lᵀ * Q₀ * L).rank
        ≤ (Lᵀ * Q₀).rank := matrix_rank_mul_le_left (Lᵀ * Q₀) L
      _ ≤ Q₀.rank := matrix_rank_mul_le_right Lᵀ Q₀
      _ ≤ m := hQ₀_rank

/-- **Lemma 3.1 (`lem3_1_hessian_neg_subspace_le_det`):**
Over every strictly ordered field `F`, if `f` admits a size-`m` affine determinantal
representation and vanishes at `x_0`, then any subspace `V` on which `formalHessian f x_0`
is strictly negative definite satisfies `Module.finrank F V <= m`. -/
theorem lem3_1_hessian_neg_subspace_le_det
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ F} {m : ℕ} (hrep : HasDetRep F f m)
    (x₀ : σ → F) (hzero : MvPolynomial.eval x₀ f = 0)
    (V : Submodule F (σ → F))
    (hneg : ∀ v ∈ V, v ≠ 0 → dotProduct v (formalHessian f x₀ *ᵥ v) < 0) :
    Module.finrank F V ≤ m := by
  rcases hrep with ⟨rep⟩
  obtain ⟨Q, hQ_sum, hQ_rank⟩ := formalHessian_eq_add_transpose_of_affineDetRep rep x₀ hzero
  have hneg' : ∀ v ∈ V, v ≠ 0 → dotProduct v ((Q + Qᵀ) *ᵥ v) < 0 := fun v hv hv0 => by
    rw [← hQ_sum]; exact hneg v hv hv0
  exact le_trans (lem3_1_neg_def_subspace_dim_le_rank Q V hneg') hQ_rank

/-! ## Section 2: Zero Matrix `sigmaMat` & Exact Permanent Hessian (`d >= 3`) -/

/-- Yabe's zero matrix `Sigma_d`: all entries equal `1` except `(d - 1, d - 1) = 1 - d`. -/
def sigmaMat (F : Type*) [Ring F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j => if i.val = d - 1 ∧ j.val = d - 1 then 1 - (d : F) else 1

private theorem card_perm_fix_one {d : ℕ} (a : Fin d) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ a = a).card = Nat.factorial (d - 1) := by
  classical
  let e : {σ : Equiv.Perm (Fin d) // σ a = a} ≃ Equiv.Perm {r : Fin d // r ≠ a} :=
    { toFun := fun σ =>
        { toFun := fun r => ⟨σ.1 r.1, fun h => r.2 (σ.1.injective (h.trans σ.2.symm))⟩
          invFun := fun r => ⟨σ.1⁻¹ r.1, fun h => r.2 (by
            have h1 := congrArg σ.1 h
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, σ.2] at h1
            exact h1)⟩
          left_inv := fun r => Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun r => Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]) }
      invFun := fun τ =>
        ⟨Equiv.Perm.extendDomain τ (Equiv.refl {r : Fin d // r ≠ a}),
         Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl _) (by simp)⟩
      left_inv := fun σ => Subtype.ext (Equiv.Perm.ext fun x => by
        by_cases hx : x = a
        · subst hx
          rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp), σ.2]
        · exact Equiv.Perm.extendDomain_apply_subtype _ (Equiv.refl {r : Fin d // r ≠ a})
            (show x ≠ a from hx))
      right_inv := fun τ => Equiv.Perm.ext fun r => Subtype.ext (by
        simpa using Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl _) r.2) }
  have hcard_sub : Fintype.card {r : Fin d // r ≠ a} = d - 1 := by
    have h1 : Fintype.card {r : Fin d // r = a} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]
  have hcard_filt :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ a = a).card =
        Fintype.card {σ : Equiv.Perm (Fin d) // σ a = a} := by
    rw [Fintype.card_subtype]
  rw [hcard_filt, Fintype.card_congr e, Fintype.card_perm, hcard_sub]

/-- For every `1 <= d`, `permPoly F d` vanishes at `sigmaMat F d`. -/
theorem eval_permPoly_sigmaMat {F : Type*} [CommRing F] {d : ℕ} (hd : 1 ≤ d) :
    MvPolynomial.eval (Function.uncurry (sigmaMat F d)) (permPoly F d) = 0 := by
  classical
  rw [eval_permPoly]
  let last : Fin d := ⟨d - 1, by omega⟩
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      (∏ r : Fin d, sigmaMat F d r (σ r)) = if σ last = last then 1 - (d : F) else 1 := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ (fun r => sigmaMat F d r (σ r)) (Finset.mem_univ last)]
    have hrest : ∏ r ∈ Finset.univ.erase last, sigmaMat F d r (σ r) = 1 :=
      Finset.prod_eq_one fun r hr => by
        have hne : r.val ≠ d - 1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        simp [sigmaMat, hne]
    rw [hrest, mul_one]
    simp only [sigmaMat, Matrix.of_apply, last]
    by_cases h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩
    · simp [h]
    · have hv : (σ ⟨d - 1, by omega⟩).val ≠ d - 1 := fun hv => h (Fin.ext hv)
      simp [h, hv]
  unfold Matrix.permanent
  have hsymm : ∀ σ : Equiv.Perm (Fin d),
      (∏ r : Fin d, sigmaMat F d (σ r) r) = ∏ r : Fin d, sigmaMat F d r (σ r) := fun σ =>
    Finset.prod_congr rfl fun r _ => by simp [sigmaMat, and_comm]
  rw [Finset.sum_congr rfl fun σ _ => (hsymm σ).trans (hterm σ)]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hfix : (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ last = last).card =
      Nat.factorial (d - 1) := card_perm_fix_one last
  have hcomp :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => ¬ σ last = last).card +
        (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ last = last).card =
      Nat.factorial d := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    have hunion :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => ¬ σ last = last) ∪
          (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ last = last) = Finset.univ := by
      ext σ; by_cases h : σ last = last <;> simp [h]
    rw [hunion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac : Nat.factorial d = d * Nat.factorial (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, Nat.factorial_succ, Nat.sub_add_cancel hd]
  have hnotfix :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => ¬ σ last = last).card =
        (d - 1) * Nat.factorial (d - 1) := by
    have hmul : d * Nat.factorial (d - 1) = (d - 1) * Nat.factorial (d - 1) + Nat.factorial (d - 1) := by
      have h1 : d = (d - 1) + 1 := by omega
      calc d * Nat.factorial (d - 1) = ((d - 1) + 1) * Nat.factorial (d - 1) := congrArg (· * _) h1
        _ = (d - 1) * Nat.factorial (d - 1) + Nat.factorial (d - 1) := by rw [add_mul, one_mul]
    omega
  rw [hfix, hnotfix]
  have hcast : ((d - 1 : ℕ) : F) = (d : F) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  push_cast [hcast]
  ring

private theorem card_perm_fix_two {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ a = a ∧ σ b = b).card =
      Nat.factorial (d - 2) := by
  classical
  let P : Fin d → Prop := fun r => r ≠ a ∧ r ≠ b
  let e : {σ : Equiv.Perm (Fin d) // σ a = a ∧ σ b = b} ≃ Equiv.Perm {r : Fin d // P r} :=
    { toFun := fun σ =>
        { toFun := fun r => ⟨σ.1 r.1,
            ⟨fun h => r.2.1 (σ.1.injective (h.trans σ.2.1.symm)),
             fun h => r.2.2 (σ.1.injective (h.trans σ.2.2.symm))⟩⟩
          invFun := fun r => ⟨σ.1⁻¹ r.1,
            ⟨fun h => r.2.1 (by
              have h1 := congrArg σ.1 h
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, σ.2.1] at h1
              exact h1),
             fun h => r.2.2 (by
              have h1 := congrArg σ.1 h
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, σ.2.2] at h1
              exact h1)⟩⟩
          left_inv := fun r => Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun r => Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]) }
      invFun := fun τ =>
        ⟨Equiv.Perm.extendDomain τ (Equiv.refl {r : Fin d // P r}),
         ⟨Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl _) (fun h => h.1 rfl),
          Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl _) (fun h => h.2 rfl)⟩⟩
      left_inv := fun σ => Subtype.ext (Equiv.Perm.ext fun x => by
        by_cases hx : P x
        · exact Equiv.Perm.extendDomain_apply_subtype _ _ hx
        · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
          simp only [P, not_and_or, not_not] at hx
          rcases hx with rfl | rfl
          · exact σ.2.1.symm
          · exact σ.2.2.symm)
      right_inv := fun τ => Equiv.Perm.ext fun r => Subtype.ext (by
        simpa using Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl _) r.2) }
  have hcard_sub : Fintype.card {r : Fin d // P r} = d - 2 := by
    have hset : (Finset.univ.filter P) = (Finset.univ.erase a).erase b := by
      ext r; simp [P, and_comm]
    rw [Fintype.card_subtype, hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, hcard_sub]

private theorem card_perm_fix_three {d : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ a = a ∧ σ b = b ∧ σ c = c).card =
      Nat.factorial (d - 3) := by
  classical
  let P : Fin d → Prop := fun r => r ≠ a ∧ r ≠ b ∧ r ≠ c
  let e : {σ : Equiv.Perm (Fin d) // σ a = a ∧ σ b = b ∧ σ c = c} ≃
      Equiv.Perm {r : Fin d // P r} :=
    { toFun := fun σ =>
        { toFun := fun r => ⟨σ.1 r.1,
            ⟨fun h => r.2.1 (σ.1.injective (h.trans σ.2.1.symm)),
             fun h => r.2.2.1 (σ.1.injective (h.trans σ.2.2.1.symm)),
             fun h => r.2.2.2 (σ.1.injective (h.trans σ.2.2.2.symm))⟩⟩
          invFun := fun r => ⟨σ.1⁻¹ r.1,
            ⟨fun h => r.2.1 (by
              have h1 := congrArg σ.1 h
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, σ.2.1] at h1
              exact h1),
             fun h => r.2.2.1 (by
              have h1 := congrArg σ.1 h
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, σ.2.2.1] at h1
              exact h1),
             fun h => r.2.2.2 (by
              have h1 := congrArg σ.1 h
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, σ.2.2.2] at h1
              exact h1)⟩⟩
          left_inv := fun r => Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun r => Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]) }
      invFun := fun τ =>
        ⟨Equiv.Perm.extendDomain τ (Equiv.refl {r : Fin d // P r}),
         ⟨Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl _) (fun h => h.1 rfl),
          Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl _) (fun h => h.2.1 rfl),
          Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl _) (fun h => h.2.2 rfl)⟩⟩
      left_inv := fun σ => Subtype.ext (Equiv.Perm.ext fun x => by
        by_cases hx : P x
        · exact Equiv.Perm.extendDomain_apply_subtype _ _ hx
        · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
          simp only [P, not_and_or, not_not] at hx
          rcases hx with rfl | rfl | rfl
          · exact σ.2.1.symm
          · exact σ.2.2.1.symm
          · exact σ.2.2.2.symm)
      right_inv := fun τ => Equiv.Perm.ext fun r => Subtype.ext (by
        simpa using Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl _) r.2) }
  have hcard_sub : Fintype.card {r : Fin d // P r} = d - 3 := by
    have hset : (Finset.univ.filter P) = ((Finset.univ.erase a).erase b).erase c := by
      ext r; simp [P]; tauto
    rw [Fintype.card_subtype, hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, hcard_sub]

private theorem exists_perm_map_two {d : ℕ} {a b c e : Fin d} (hab : a ≠ b) (hce : c ≠ e) :
    ∃ τ : Equiv.Perm (Fin d), τ a = c ∧ τ b = e ∧
      (∀ z : Fin d, z ≠ a → z ≠ b → z ≠ c → z ≠ e → τ z = z) := by
  let τ₁ : Equiv.Perm (Fin d) := Equiv.swap a c
  let b' : Fin d := τ₁ b
  have hb'c : b' ≠ c := fun h =>
    hab (τ₁.injective (h.trans (Equiv.swap_apply_left a c).symm)).symm
  let τ₂ : Equiv.Perm (Fin d) := Equiv.swap b' e
  refine ⟨τ₂ * τ₁, ?_, ?_, ?_⟩
  · simp [τ₁, τ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb'c.symm hce]
  · simp [τ₂, b', Equiv.Perm.mul_apply]
  · intro z hza hzb hzc hze
    have h1 : τ₁ z = z := Equiv.swap_apply_of_ne_of_ne hza hzc
    have hzb' : z ≠ b' := fun h => hzb (τ₁.injective (h1.trans h))
    simp only [Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hzb' hze

private theorem card_perm_map_two {d : ℕ} {a b c e : Fin d} (hab : a ≠ b) (hce : c ≠ e) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ a = c ∧ σ b = e).card =
      Nat.factorial (d - 2) := by
  classical
  obtain ⟨τ, hτa, hτb, _⟩ := exists_perm_map_two hab hce
  rw [← card_perm_fix_two hab]
  refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, h1, ← hτa, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply]
    · rw [Equiv.Perm.mul_apply, h2, ← hτb, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply]
  · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
  · intro ρ hρ
    rcases (Finset.mem_filter.mp hρ).2 with ⟨h1, h2⟩
    refine ⟨τ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by
      rw [← mul_assoc, inv_mul_cancel, one_mul]⟩
    · rw [Equiv.Perm.mul_apply, h1, hτa]
    · rw [Equiv.Perm.mul_apply, h2, hτb]

private theorem card_perm_map_two_fix_last {d : ℕ} {a b c e z : Fin d}
    (hab : a ≠ b) (hce : c ≠ e) (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hze : z ≠ e) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ a = c ∧ σ b = e ∧ σ z = z).card =
      Nat.factorial (d - 3) := by
  classical
  obtain ⟨τ, hτa, hτb, hτfix⟩ := exists_perm_map_two hab hce
  have hτz : τ z = z := hτfix z hza hzb hzc hze
  rw [← card_perm_fix_three hab hza.symm hzb.symm]
  refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨h1, h2, h3⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, h1, ← hτa, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply]
    · rw [Equiv.Perm.mul_apply, h2, ← hτb, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply]
    · conv_lhs =>
        rw [Equiv.Perm.mul_apply, h3, ← hτz, ← Equiv.Perm.mul_apply, inv_mul_cancel,
          Equiv.Perm.one_apply]
  · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
  · intro ρ hρ
    rcases (Finset.mem_filter.mp hρ).2 with ⟨h1, h2, h3⟩
    refine ⟨τ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by
      rw [← mul_assoc, inv_mul_cancel, one_mul]⟩
    · rw [Equiv.Perm.mul_apply, h1, hτa]
    · rw [Equiv.Perm.mul_apply, h2, hτb]
    · rw [Equiv.Perm.mul_apply, h3, hτz]

/-- All-off-diagonal ones matrix `S_d = J_d - I_d` of size `d x d`. -/
def yabeMatS (F : Type*) [Zero F] [One F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun j l => if j = l then 0 else 1

/-- Normalized block matrix `B` of size `d x d`: `0` on the diagonal, `d - 2` on the off-diagonal
last row and column, and `-2` on all other off-diagonal entries. -/
def yabeMatB (F : Type*) [Ring F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun j l =>
    if j = l then 0 else if j.val = d - 1 ∨ l.val = d - 1 then (d : F) - 2 else -2

/-- Normalized coupling block `C = (d - 2) * S_d` of size `d x d`. -/
def yabeMatC (F : Type*) [Ring F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  ((d : F) - 2) • yabeMatS F d

/-- Normalized permanent Hessian `H_0` at `sigmaMat F d` (`H = (d - 3)! * H_0` for `d >= 3`). -/
def yabeMatH0 (F : Type*) [Ring F] (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) F :=
  Matrix.of fun p q =>
    if p.1 = q.1 then 0
    else if p.1.val = d - 1 ∨ q.1.val = d - 1 then yabeMatC F d p.2 q.2
    else yabeMatB F d p.2 q.2

/-- Exact entrywise permanent Hessian formula at `sigmaMat F d` for every `3 <= d`:
`formalHessian (permPoly F d) (uncurry (sigmaMat F d)) = (d - 3)! * yabeMatH0 F d`. -/
theorem formalHessian_permPoly_sigmaMat {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d) :
    formalHessian (permPoly F d) (Function.uncurry (sigmaMat F d)) =
      ((Nat.factorial (d - 3) : ℕ) : F) • yabeMatH0 F d := by
  classical
  let last : Fin d := ⟨d - 1, by omega⟩
  have hfac2 : Nat.factorial (d - 2) = (d - 2) * Nat.factorial (d - 3) := by
    have h1 : d - 2 = (d - 3) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [formalHessian_permPoly_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    simp [yabeMatH0]
  · by_cases hjl : j = l
    · subst hjl
      have h0 :
          ∑ σ : Equiv.Perm (Fin d),
            (if σ i = j ∧ σ k = j ∧ i ≠ k then
              ∏ r ∈ (Finset.univ.erase i).erase k, sigmaMat F d r (σ r) else 0) = 0 :=
        Finset.sum_eq_zero fun σ _ => by
          split_ifs with h
          · exact absurd (σ.injective (h.1.trans h.2.1.symm)) hik
          · rfl
      rw [h0]
      simp [yabeMatH0, hik, yabeMatC, yabeMatB, yabeMatS]
    · have hsum_filt :
          ∑ σ : Equiv.Perm (Fin d),
            (if σ i = j ∧ σ k = l ∧ i ≠ k then
              ∏ r ∈ (Finset.univ.erase i).erase k, sigmaMat F d r (σ r) else 0) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l),
            ∏ r ∈ (Finset.univ.erase i).erase k, sigmaMat F d r (σ r) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by simp [hik]
      rw [hsum_filt]
      by_cases hlast_ik : i.val = d - 1 ∨ k.val = d - 1
      · have hprod1 : ∀ σ : Equiv.Perm (Fin d),
            ∏ r ∈ (Finset.univ.erase i).erase k, sigmaMat F d r (σ r) = 1 := fun σ =>
          Finset.prod_eq_one fun r hr => by
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hrne : r.val ≠ d - 1 := fun h =>
              hlast_ik.elim (fun hi => hri (Fin.ext (h.trans hi.symm)))
                (fun hk => hrk (Fin.ext (h.trans hk.symm)))
            simp [sigmaMat, hrne]
        rw [Finset.sum_congr rfl fun σ _ => hprod1 σ, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_perm_map_two hik hjl, hfac2]
        simp only [yabeMatH0, Matrix.of_apply, hik, ↓reduceIte, hlast_ik, yabeMatC,
          Matrix.smul_apply, yabeMatS, hjl, smul_eq_mul, mul_one]
        have hcast : ((d - 2 : ℕ) : F) = (d : F) - 2 := Nat.cast_sub (by omega)
        push_cast [hcast]; ring
      · push Not at hlast_ik
        have hli : last ≠ i := fun h => hlast_ik.1 (congrArg Fin.val h.symm)
        have hlk : last ≠ k := fun h => hlast_ik.2 (congrArg Fin.val h.symm)
        have hlast_mem : last ∈ (Finset.univ.erase i).erase k :=
          Finset.mem_erase.mpr ⟨hlk, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ last⟩⟩
        have hprod_eval : ∀ σ : Equiv.Perm (Fin d),
            ∏ r ∈ (Finset.univ.erase i).erase k, sigmaMat F d r (σ r) =
              if σ last = last then 1 - (d : F) else 1 := fun σ => by
          rw [← Finset.mul_prod_erase ((Finset.univ.erase i).erase k)
            (fun r => sigmaMat F d r (σ r)) hlast_mem]
          have hrest :
              ∏ r ∈ ((Finset.univ.erase i).erase k).erase last, sigmaMat F d r (σ r) = 1 :=
            Finset.prod_eq_one fun r hr => by
              have hne : r.val ≠ d - 1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
              simp [sigmaMat, hne]
          rw [hrest, mul_one]
          simp only [sigmaMat, Matrix.of_apply, last]
          by_cases h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩
          · simp [h]
          · have hv : (σ ⟨d - 1, by omega⟩).val ≠ d - 1 := fun hv => h (Fin.ext hv)
            simp [h, hv]
        rw [Finset.sum_congr rfl fun σ _ => hprod_eval σ]
        by_cases hlast_jl : j.val = d - 1 ∨ l.val = d - 1
        · have hnever : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l),
              σ last ≠ last := fun σ hσ hfix => by
            rcases (Finset.mem_filter.mp hσ).2 with ⟨h1, h2⟩
            rcases hlast_jl with hj | hl
            · exact hli (σ.injective (hfix.trans ((Fin.ext hj : j = last).symm.trans h1.symm)))
            · exact hlk (σ.injective (hfix.trans ((Fin.ext hl : l = last).symm.trans h2.symm)))
          have hsum1 :
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l),
                (if σ last = last then 1 - (d : F) else 1) =
              ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l),
                (1 : F) :=
            Finset.sum_congr rfl fun σ hσ => by simp [hnever σ hσ]
          rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, card_perm_map_two hik hjl, hfac2]
          simp only [yabeMatH0, Matrix.of_apply, hik, ↓reduceIte, hlast_ik.1, hlast_ik.2, or_self,
            yabeMatB, hjl, hlast_jl]
          have hcast : ((d - 2 : ℕ) : F) = (d : F) - 2 := Nat.cast_sub (by omega)
          push_cast [hcast]; ring
        · push Not at hlast_jl
          have hlj : last ≠ j := fun h => hlast_jl.1 (congrArg Fin.val h.symm)
          have hll : last ≠ l := fun h => hlast_jl.2 (congrArg Fin.val h.symm)
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            mul_one]
          have hf1 :
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l).filter
                fun σ => σ last = last).card = Nat.factorial (d - 3) := by
            rw [Finset.filter_filter]
            have hfeq :
                (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => (σ i = j ∧ σ k = l) ∧ σ last = last) =
                Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l ∧ σ last = last := by
              ext σ; simp [and_assoc]
            rw [hfeq]
            exact card_perm_map_two_fix_last hik hjl hli hlk hlj hll
          have htot :
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l).filter
                fun σ => ¬ σ last = last).card +
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l).filter
                fun σ => σ last = last).card = Nat.factorial (d - 2) := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
            have hunion :
                ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l).filter
                  fun σ => ¬ σ last = last) ∪
                ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l).filter
                  fun σ => σ last = last) =
                Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l := by
              ext σ; by_cases h : σ last = last <;> simp [h]
            rw [hunion, card_perm_map_two hik hjl]
          have hf2 :
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) => σ i = j ∧ σ k = l).filter
                fun σ => ¬ σ last = last).card = (d - 3) * Nat.factorial (d - 3) := by
            have hmul : (d - 2) * Nat.factorial (d - 3) =
                (d - 3) * Nat.factorial (d - 3) + Nat.factorial (d - 3) := by
              have h1 : d - 2 = (d - 3) + 1 := by omega
              conv_lhs => rw [h1, add_mul, one_mul]
            omega
          rw [hf1, hf2]
          simp only [yabeMatH0, Matrix.of_apply, hik, ↓reduceIte, hlast_ik.1, hlast_ik.2, or_self,
            yabeMatB, hjl, hlast_jl.1, hlast_jl.2]
          have hcast : ((d - 3 : ℕ) : F) = (d : F) - 3 := Nat.cast_sub hd
          push_cast [hcast]; ring

/-! ## Section 3: Repaired Block Congruence (`[YAB15-E1]`, `[YAB15-E3]`, `[YAB15-E4]`) -/

/-- Diagonal entries of Yabe's scaling matrix `P`: `1` on `0 <= j < d - 1`, `-2 / (d - 2)` on
`j = d - 1`. -/
def yabeDiagP (F : Type*) [Field F] (d : ℕ) (j : Fin d) : F :=
  if j.val = d - 1 then -(2 : F) / ((d : F) - 2) else 1

/-- Diagonal entries of `P^-1`: `1` on `0 <= j < d - 1`, `-(d - 2) / 2` on `j = d - 1`. -/
def yabeDiagPInv (F : Type*) [Field F] (d : ℕ) (j : Fin d) : F :=
  if j.val = d - 1 then -((d : F) - 2) / 2 else 1

/-- Diagonal congruence matrix `P = diag(1, ..., 1, -2 / (d - 2))`. -/
def yabeMatP (F : Type*) [Field F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.diagonal (yabeDiagP F d)

/-- Inverse diagonal matrix `P^-1 = diag(1, ..., 1, -(d - 2) / 2)`. -/
def yabeMatPInv (F : Type*) [Field F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.diagonal (yabeDiagPInv F d)

/-- Explicit inverse `S_d^-1 = (1 / (d - 1)) J_d - I_d` of `yabeMatS F d`. -/
def yabeMatSInv (F : Type*) [Field F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun j l => (1 : F) / ((d : F) - 1) - if j = l then 1 else 0

/-- Explicit inverse `B^-1 = (-1/2) * P * S_d^-1 * P` of `yabeMatB F d` (`[YAB15-E1]`). -/
def yabeMatBInv (F : Type*) [Field F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  (-(1 : F) / 2) • (yabeMatP F d * yabeMatSInv F d * yabeMatP F d)

/-- Block lower-triangular Schur congruence matrix `T` with `I_d` on the block diagonal and
`-(1 / (d - 2)) * C * B^-1` on block row `d - 1`, block columns `0 <= k < d - 1`. -/
def yabeMatT (F : Type*) [Field F] (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) F :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
    else if p.1.val = d - 1 then (-(1 : F) / ((d : F) - 2)) * (yabeMatC F d * yabeMatBInv F d) p.2 q.2
    else 0

/-- Repaired bottom-right Schur complement block `-((d - 1) / (d - 2)) * C * B^-1 * C`
(`[YAB15-E3]`). -/
def yabeMatSchurBlock (F : Type*) [Field F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  (-((d : F) - 1) / ((d : F) - 2)) • (yabeMatC F d * yabeMatBInv F d * yabeMatC F d)

/-- Block-diagonal target matrix `diag(S_{d-1} \otimes B, yabeMatSchurBlock F d)` of
`T * H_0 * T^T` (`[YAB15-E3]`, `[YAB15-E4]`). -/
def yabeMatBlockDiag (F : Type*) [Field F] (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) F :=
  Matrix.of fun p q =>
    if p.1.val = d - 1 ∧ q.1.val = d - 1 then yabeMatSchurBlock F d p.2 q.2
    else if p.1.val ≠ d - 1 ∧ q.1.val ≠ d - 1 ∧ p.1 ≠ q.1 then yabeMatB F d p.2 q.2
    else 0

private theorem d_sub_two_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : (0 : F) < (d : F) - 2 := by
  have h : (2 : F) < (d : F) := by exact_mod_cast (by omega : 2 < d)
  linarith

private theorem d_sub_one_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : (0 : F) < (d : F) - 1 := by
  have h : (1 : F) < (d : F) := by exact_mod_cast (by omega : 1 < d)
  linarith

/-- `P * P^-1 = 1` for `d >= 3`. -/
theorem yabeMatP_mul_PInv {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : yabeMatP F d * yabeMatPInv F d = 1 := by
  have hd2 : (d : F) - 2 ≠ 0 := ne_of_gt (d_sub_two_pos hd)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [yabeMatP, yabeMatPInv, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, yabeDiagP, yabeDiagPInv]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = d - 1
    · simp only [hi, ↓reduceIte]; field_simp [hd2, h2]
    · simp [hi]
  · simp [hij]

/-- `P^-1 * P = 1` for `d >= 3`. -/
theorem yabeMatPInv_mul_P {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : yabeMatPInv F d * yabeMatP F d = 1 := by
  have hd2 : (d : F) - 2 ≠ 0 := ne_of_gt (d_sub_two_pos hd)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [yabeMatP, yabeMatPInv, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, yabeDiagP, yabeDiagPInv]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = d - 1
    · simp only [hi, ↓reduceIte]; field_simp [hd2, h2]
    · simp [hi]
  · simp [hij]

/-- `S_d * S_d^-1 = 1` for `d >= 3`. -/
theorem yabeMatS_mul_inv {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : yabeMatS F d * yabeMatSInv F d = 1 := by
  have hd1 : (d : F) - 1 ≠ 0 := ne_of_gt (d_sub_one_pos hd)
  ext j l
  simp only [Matrix.mul_apply, yabeMatS, yabeMatSInv, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ r : Fin d,
      (if j = r then (0 : F) else 1) * ((1 : F) / ((d : F) - 1) - if r = l then 1 else 0) =
        (if j = r then 0 else (1 : F) / ((d : F) - 1)) -
          (if r = l ∧ j ≠ r then 1 else 0) := fun r => by
    by_cases hjr : j = r
    · subst hjr; simp
    · by_cases hrl : r = l
      · subst hrl; simp [hjr]
      · simp [hjr, hrl]
  rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib]
  have hsum1 : ∑ r : Fin d, (if j = r then (0 : F) else (1 : F) / ((d : F) - 1)) = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∑ r ∈ Finset.univ.erase j, (if j = r then (0 : F) else (1 : F) / ((d : F) - 1)) =
        ((d - 1 : ℕ) : F) * ((1 : F) / ((d : F) - 1)) := by
      have hconst :
          ∑ r ∈ Finset.univ.erase j, (if j = r then (0 : F) else (1 : F) / ((d : F) - 1)) =
          ∑ _r ∈ Finset.univ.erase j, ((1 : F) / ((d : F) - 1)) :=
        Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1.symm]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hrest]
    simp only [↓reduceIte, zero_add]
    have hcast : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [hcast]; field_simp [hd1]
  have hsum2 : ∑ r : Fin d, (if r = l ∧ j ≠ r then (1 : F) else 0) = if j = l then 0 else 1 := by
    rw [Finset.sum_eq_single l]
    · by_cases hjl : j = l <;> simp [hjl]
    · intro r _ hrl; simp [hrl]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hsum1, hsum2]
  by_cases hjl : j = l <;> simp [hjl]

/-- `S_d^-1 * S_d = 1` for `d >= 3`. -/
theorem yabeMatSInv_mul {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : yabeMatSInv F d * yabeMatS F d = 1 := by
  have hS_sym : (yabeMatS F d)ᵀ = yabeMatS F d := by
    ext i j; simp [yabeMatS, eq_comm]
  have hSinv_sym : (yabeMatSInv F d)ᵀ = yabeMatSInv F d := by
    ext i j; simp [yabeMatSInv, eq_comm]
  have h := congrArg Matrix.transpose (yabeMatS_mul_inv (F := F) hd)
  rw [Matrix.transpose_mul, hS_sym, hSinv_sym, Matrix.transpose_one] at h
  exact h

/-- **Erratum `[YAB15-E1]` (Repaired Sign Congruence):**
For `3 <= d`, `P * B * P = (-2 : F) * S_d` (repairing the missing minus sign in Yabe's
display `P B P^T = 2 S_d`). -/
theorem yabeMatB_congruence_E1 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) :
    yabeMatP F d * yabeMatB F d * yabeMatP F d = (-2 : F) • yabeMatS F d := by
  have hd2 : (d : F) - 2 ≠ 0 := ne_of_gt (d_sub_two_pos hd)
  ext j l
  simp only [yabeMatP, Matrix.diagonal_mul, Matrix.mul_diagonal, yabeMatB, yabeMatS,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, yabeDiagP]
  by_cases hjl : j = l
  · subst hjl; simp
  · by_cases hj : j.val = d - 1
    · have hl : l.val ≠ d - 1 := fun h => hjl (Fin.ext (hj.trans h.symm))
      simp only [hjl, ↓reduceIte, hj, hl, true_or]
      field_simp [hd2]
    · by_cases hl : l.val = d - 1
      · simp only [hjl, ↓reduceIte, hj, hl, or_true]
        field_simp [hd2]
      · simp [hjl, hj, hl]

/-- **Erratum `[YAB15-E1]` Negative Witness:** Yabe's unsigned display `P * B * P = 2 * S_d`
is strictly false for every `3 <= d` over every strictly ordered field `F`. -/
theorem yabeMatB_congruence_paper_sign_ne {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (hd : 3 ≤ d) :
    yabeMatP F d * yabeMatB F d * yabeMatP F d ≠ (2 : F) • yabeMatS F d := by
  rw [yabeMatB_congruence_E1 hd]
  intro h
  have hentry := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this
  simp only [Matrix.smul_apply, yabeMatS, Matrix.of_apply, hne, ↓reduceIte, smul_eq_mul,
    mul_one] at hentry
  linarith

/-- `B * B^-1 = 1` for `d >= 3`. -/
theorem yabeMatB_mul_inv {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : yabeMatB F d * yabeMatBInv F d = 1 := by
  have hP := yabeMatP_mul_PInv (F := F) hd
  have hPi := yabeMatPInv_mul_P (F := F) hd
  have hB : yabeMatB F d = (-2 : F) • (yabeMatPInv F d * yabeMatS F d * yabeMatPInv F d) := by
    calc yabeMatB F d
        = (yabeMatPInv F d * yabeMatP F d) * yabeMatB F d * (yabeMatP F d * yabeMatPInv F d) := by
            rw [hPi, hP, Matrix.one_mul, Matrix.mul_one]
      _ = yabeMatPInv F d * (yabeMatP F d * yabeMatB F d * yabeMatP F d) * yabeMatPInv F d := by
            simp only [Matrix.mul_assoc]
      _ = yabeMatPInv F d * ((-2 : F) • yabeMatS F d) * yabeMatPInv F d := by
            rw [yabeMatB_congruence_E1 hd]
      _ = (-2 : F) • (yabeMatPInv F d * yabeMatS F d * yabeMatPInv F d) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hB, yabeMatBInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcoef : (-2 : F) * (-(1 : F) / 2) = 1 := by ring
  rw [hcoef, one_smul]
  calc (yabeMatPInv F d * yabeMatS F d * yabeMatPInv F d) *
          (yabeMatP F d * yabeMatSInv F d * yabeMatP F d)
      = yabeMatPInv F d * yabeMatS F d * (yabeMatPInv F d * yabeMatP F d) *
          yabeMatSInv F d * yabeMatP F d := by simp only [Matrix.mul_assoc]
    _ = yabeMatPInv F d * (yabeMatS F d * yabeMatSInv F d) * yabeMatP F d := by
          rw [hPi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = yabeMatPInv F d * yabeMatP F d := by rw [yabeMatS_mul_inv hd, Matrix.mul_one]
    _ = 1 := hPi

/-- `B^-1 * B = 1` for `d >= 3`. -/
theorem yabeMatBInv_mul {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : yabeMatBInv F d * yabeMatB F d = 1 := by
  have hB_sym : (yabeMatB F d)ᵀ = yabeMatB F d := by
    ext i j; simp only [Matrix.transpose_apply, yabeMatB, Matrix.of_apply, eq_comm, or_comm]
  have hP_sym : (yabeMatP F d)ᵀ = yabeMatP F d := by simp [yabeMatP]
  have hSinv_sym : (yabeMatSInv F d)ᵀ = yabeMatSInv F d := by
    ext i j; simp [yabeMatSInv, eq_comm]
  have hBinv_sym : (yabeMatBInv F d)ᵀ = yabeMatBInv F d := by
    simp only [yabeMatBInv, Matrix.transpose_smul, Matrix.transpose_mul, hP_sym, hSinv_sym,
      Matrix.mul_assoc]
  have h := congrArg Matrix.transpose (yabeMatB_mul_inv (F := F) hd)
  rw [Matrix.transpose_mul, hB_sym, hBinv_sym, Matrix.transpose_one] at h
  exact h

private theorem yabeMatBInv_transpose {F : Type*} [Field F] (d : ℕ) :
    (yabeMatBInv F d)ᵀ = yabeMatBInv F d := by
  have hP_sym : (yabeMatP F d)ᵀ = yabeMatP F d := by simp [yabeMatP]
  have hSinv_sym : (yabeMatSInv F d)ᵀ = yabeMatSInv F d := by
    ext i j; simp [yabeMatSInv, eq_comm]
  simp only [yabeMatBInv, Matrix.transpose_smul, Matrix.transpose_mul, hP_sym, hSinv_sym,
    Matrix.mul_assoc]

private theorem yabeMatC_transpose {F : Type*} [Ring F] (d : ℕ) :
    (yabeMatC F d)ᵀ = yabeMatC F d := by
  ext i j; simp [yabeMatC, yabeMatS, eq_comm]

/-- **Errata `[YAB15-E3]` & `[YAB15-E4]` (Repaired Block Congruence):**
For `3 <= d`, `T * H_0 * T^T = diag(S_{d-1} \otimes B, -((d - 1) / (d - 2)) * C * B^-1 * C)`. -/
theorem yabeMatT_mul_H0_mul_T_transpose_E3_E4
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) :
    yabeMatT F d * yabeMatH0 F d * (yabeMatT F d)ᵀ = yabeMatBlockDiag F d := by
  classical
  have hd2 : (d : F) - 2 ≠ 0 := ne_of_gt (d_sub_two_pos hd)
  let last : Fin d := ⟨d - 1, by omega⟩
  let A : Matrix (Fin d) (Fin d) F := (-(1 : F) / ((d : F) - 2)) • (yabeMatC F d * yabeMatBInv F d)
  have hAB : A * yabeMatB F d = (-(1 : F) / ((d : F) - 2)) • yabeMatC F d := by
    simp only [A, Matrix.smul_mul, Matrix.mul_assoc, yabeMatBInv_mul hd, Matrix.mul_one]
  have hT_entry : ∀ i j k l : Fin d,
      yabeMatT F d (i, j) (k, l) =
        if i = k then (if j = l then 1 else 0)
        else if i = last then A j l else 0 := fun i j k l => by
    simp only [yabeMatT, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · simp [hik]
    · by_cases hi : i = last
      · subst hi; simp [hik, last]
      · have hiv : i.val ≠ d - 1 := fun h => hi (Fin.ext h)
        simp [hik, hi, hiv]
  -- First compute `TH := T * H_0` block by block.
  have hTH : ∀ i j k l : Fin d,
      (yabeMatT F d * yabeMatH0 F d) (i, j) (k, l) =
        if i ≠ last then yabeMatH0 F d (i, j) (k, l)
        else if k = last then yabeMatSchurBlock F d j l
        else 0 := fun i j k l => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hi : i = last
    · subst hi
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hrow : ∀ r : Fin d,
          ∑ u : Fin d, yabeMatT F d (last, j) (r, u) * yabeMatH0 F d (r, u) (k, l) =
            if r = last then yabeMatH0 F d (last, j) (k, l)
            else if r = k then 0
            else if k = last then (A * yabeMatC F d) j l
            else (A * yabeMatB F d) j l := fun r => by
        by_cases hr : r = last
        · subst hr
          rw [Finset.sum_eq_single j]
          · simp [hT_entry]
          · intro u _ huj; simp [hT_entry, huj.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        · have hrv : r.val ≠ d - 1 := fun h => hr (Fin.ext h)
          by_cases hrk : r = k
          · subst hrk
            simp only [hr, ↓reduceIte]
            refine Finset.sum_eq_zero fun u _ => by simp [yabeMatH0]
          · by_cases hk : k = last
            · subst hk
              simp only [hr, ↓reduceIte, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hne : last ≠ r := Ne.symm hr
              simp [hT_entry, hne, yabeMatH0, hrk, last]
            · have hkv : k.val ≠ d - 1 := fun h => hk (Fin.ext h)
              simp only [hr, ↓reduceIte, hrk, hk, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hne : last ≠ r := Ne.symm hr
              simp [hT_entry, hne, yabeMatH0, hrk, hrv, hkv]
      rw [Finset.sum_congr rfl fun r _ => hrow r]
      by_cases hk : k = last
      · subst hk
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
        have hzero_self : yabeMatH0 F d (last, j) (last, l) = 0 := by simp [yabeMatH0]
        simp only [↓reduceIte, hzero_self, zero_add]
        have hconst :
            ∑ r ∈ Finset.univ.erase last,
              (if r = last then (0 : F) else if r = last then 0 else (A * yabeMatC F d) j l) =
            ∑ _r ∈ Finset.univ.erase last, (A * yabeMatC F d) j l :=
          Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcast : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
        simp only [A, yabeMatSchurBlock, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hcast]
        ring
      · simp only [hk, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
          ← Finset.add_sum_erase (Finset.univ.erase last) _
            (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)]
        have hterm_last :
            (if last = last then yabeMatH0 F d (last, j) (k, l)
             else if last = k then 0 else (A * yabeMatB F d) j l) = yabeMatC F d j l := by
          have hlk : last ≠ k := Ne.symm hk
          simp [yabeMatH0, hlk, last]
        have hterm_k :
            (if k = last then yabeMatH0 F d (last, j) (k, l)
             else if k = k then 0 else (A * yabeMatB F d) j l) = 0 := by
          simp [hk]
        have hconst :
            ∑ r ∈ (Finset.univ.erase last).erase k,
              (if r = last then yabeMatH0 F d (last, j) (k, l)
               else if r = k then 0 else (A * yabeMatB F d) j l) =
            ∑ _r ∈ (Finset.univ.erase last).erase k, (A * yabeMatB F d) j l :=
          Finset.sum_congr rfl fun r hr => by
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have hrl : r ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [hrk, hrl]
        have hrest :
            ∑ r ∈ (Finset.univ.erase last).erase k,
              (if r = last then yabeMatH0 F d (last, j) (k, l)
               else if r = k then 0 else (A * yabeMatB F d) j l) =
            ((d - 2 : ℕ) : F) * (A * yabeMatB F d) j l := by
          rw [hconst, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩),
            Finset.card_erase_of_mem (Finset.mem_univ last),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show d - 1 - 1 = d - 2 by omega]
        rw [hterm_last, hterm_k, hrest, zero_add, hAB, Matrix.smul_apply, smul_eq_mul]
        have hcast : ((d - 2 : ℕ) : F) = (d : F) - 2 := by
          rw [Nat.cast_sub (show 2 ≤ d by omega)]; norm_num
        rw [hcast]; field_simp [hd2]; ring
    · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hT_entry]
        · intro u _ huj; simp [hT_entry, huj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro r _ hri
        exact Finset.sum_eq_zero fun u _ => by simp [hT_entry, hi, hri.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
  -- Now multiply `(T * H_0)` on the right by `T^T`.
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hk : k = last
  · subst hk
    by_cases hi : i = last
    · subst hi
      have hterm : ∀ r : Fin d,
          ∑ u : Fin d, (yabeMatT F d * yabeMatH0 F d) (last, j) (r, u) *
            (yabeMatT F d)ᵀ (r, u) (last, l) =
          if r = last then yabeMatSchurBlock F d j l else 0 := fun r => by
        by_cases hr : r = last
        · subst hr
          rw [Finset.sum_eq_single l]
          · simp [hTH, Matrix.transpose_apply, hT_entry]
          · intro u _ hul; simp [Matrix.transpose_apply, hT_entry, hul.symm]
          · intro h; exact absurd (Finset.mem_univ l) h
        · simp only [hr, ↓reduceIte]
          exact Finset.sum_eq_zero fun u _ => by simp [hTH, hr]
      rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_ite_eq']
      simp [yabeMatBlockDiag, last]
    · have hiv : i.val ≠ d - 1 := fun h => hi (Fin.ext h)
      have hBA : yabeMatB F d * Aᵀ = (-(1 : F) / ((d : F) - 2)) • yabeMatC F d := by
        have hAt : Aᵀ = (-(1 : F) / ((d : F) - 2)) • (yabeMatBInv F d * yabeMatC F d) := by
          simp only [A, Matrix.transpose_smul, Matrix.transpose_mul, yabeMatBInv_transpose,
            yabeMatC_transpose]
        rw [hAt, Matrix.mul_smul, ← Matrix.mul_assoc, yabeMatB_mul_inv hd, Matrix.one_mul]
      have hrow : ∀ r : Fin d,
          ∑ u : Fin d, (yabeMatT F d * yabeMatH0 F d) (i, j) (r, u) *
            (yabeMatT F d)ᵀ (r, u) (last, l) =
          if r = last then yabeMatC F d j l
          else if r = i then 0
          else (yabeMatB F d * Aᵀ) j l := fun r => by
        by_cases hr : r = last
        · subst hr
          rw [Finset.sum_eq_single l]
          · rw [hTH]; simp [hi, Matrix.transpose_apply, hT_entry, yabeMatH0, last]
          · intro u _ hul; simp [Matrix.transpose_apply, hT_entry, hul.symm]
          · intro h; exact absurd (Finset.mem_univ l) h
        · by_cases hri : r = i
          · subst hri
            simp only [hr, ↓reduceIte]
            exact Finset.sum_eq_zero fun u _ => by rw [hTH]; simp [hi, yabeMatH0]
          · have hrv : r.val ≠ d - 1 := fun h => hr (Fin.ext h)
            simp only [hr, ↓reduceIte, hri]
            conv_rhs => rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hir : i ≠ r := Ne.symm hri
            have hlr : last ≠ r := Ne.symm hr
            rw [hTH]
            simp [hi, yabeMatH0, hir, hiv, hrv, Matrix.transpose_apply, hT_entry, hlr]
      rw [Finset.sum_congr rfl fun r _ => hrow r,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
        ← Finset.add_sum_erase (Finset.univ.erase last) _
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      simp only [↓reduceIte, hi, zero_add]
      have hconst :
          ∑ r ∈ (Finset.univ.erase last).erase i,
            (if r = last then yabeMatC F d j l
             else if r = i then 0 else (yabeMatB F d * Aᵀ) j l) =
          ∑ _r ∈ (Finset.univ.erase last).erase i, (yabeMatB F d * Aᵀ) j l :=
        Finset.sum_congr rfl fun r hr => by
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          have hrl : r ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hri, hrl]
      have hrest :
          ∑ r ∈ (Finset.univ.erase last).erase i,
            (if r = last then yabeMatC F d j l
             else if r = i then 0 else (yabeMatB F d * Aᵀ) j l) =
          ((d - 2 : ℕ) : F) * (yabeMatB F d * Aᵀ) j l := by
        rw [hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
          Finset.card_erase_of_mem (Finset.mem_univ last),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show d - 1 - 1 = d - 2 by omega]
      rw [hrest, hBA, Matrix.smul_apply, smul_eq_mul]
      simp only [yabeMatBlockDiag, Matrix.of_apply, hiv, false_and, ↓reduceIte, last, ne_self_iff_false,
        and_false]
      have hcast : ((d - 2 : ℕ) : F) = (d : F) - 2 := by
        rw [Nat.cast_sub (show 2 ≤ d by omega)]; norm_num
      rw [hcast]; field_simp [hd2]; ring
  · have hkv : k.val ≠ d - 1 := fun h => hk (Fin.ext h)
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp only [Matrix.transpose_apply, hT_entry, ↓reduceIte, mul_one, hTH, hk]
        by_cases hi : i = last
        · subst hi; simp [yabeMatBlockDiag, last, hkv]
        · have hiv : i.val ≠ d - 1 := fun h => hi (Fin.ext h)
          by_cases hik : i = k
          · subst hik; simp [hi, yabeMatH0, yabeMatBlockDiag, hiv]
          · simp [hi, yabeMatH0, hik, hiv, hkv, yabeMatBlockDiag]
      · intro u _ hul; simp [Matrix.transpose_apply, hT_entry, hul.symm]
      · intro h; exact absurd (Finset.mem_univ l) h
    · intro r _ hrk
      exact Finset.sum_eq_zero fun u _ => by
        simp [Matrix.transpose_apply, hT_entry, hk, hrk.symm]
    · intro h; exact absurd (Finset.mem_univ k) h

/-- **Erratum `[YAB15-E3]` Scalar Mismatch Witness:**
For every `3 <= d`, the repaired bottom-right Schur block `-((d - 1) / (d - 2)) * C * B^-1 * C`
is strictly unequal to Yabe's printed block `-(1 / (d - 2)) * C * B^-1 * C`. -/
theorem yabeMatSchur_paper_coeff_ne_E3 {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (hd : 3 ≤ d) :
    yabeMatSchurBlock F d ≠
      (-(1 : F) / ((d : F) - 2)) • (yabeMatC F d * yabeMatBInv F d * yabeMatC F d) := by
  have hd1 : (0 : F) < (d : F) - 1 := d_sub_one_pos hd
  have hd2 : (0 : F) < (d : F) - 2 := d_sub_two_pos hd
  have h2 : (0 : F) < (2 : F) := two_pos
  -- Test both matrices on a nonzero vector `y = S^-1 *v P^-1 *v z` with `z = e_0 - e_1`.
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  let z : Fin d → F := fun j => if j = i0 then 1 else if j = i1 then -1 else 0
  have hz_sum : ∑ j : Fin d, z j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) z
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, z j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have h1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [z, h0, h1]
    rw [hrest]; simp [z, h01.symm]
  let y : Fin d → F := yabeMatSInv F d *ᵥ (yabeMatPInv F d *ᵥ z)
  have hPSy : (yabeMatP F d * yabeMatS F d) *ᵥ y = z := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (yabeMatP F d),
      yabeMatS_mul_inv hd, Matrix.mul_one,
      yabeMatP_mul_PInv hd, Matrix.one_mulVec]
  have hM_eq : yabeMatC F d * yabeMatBInv F d * yabeMatC F d =
      (-((d : F) - 2) ^ 2 / 2) •
        ((yabeMatP F d * yabeMatS F d)ᵀ * yabeMatSInv F d * (yabeMatP F d * yabeMatS F d)) := by
    have hS_sym : (yabeMatS F d)ᵀ = yabeMatS F d := by ext i j; simp [yabeMatS, eq_comm]
    have hP_sym : (yabeMatP F d)ᵀ = yabeMatP F d := by simp [yabeMatP]
    rw [Matrix.transpose_mul, hS_sym, hP_sym]
    simp only [yabeMatC, yabeMatBInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  have hquad : dotProduct y ((yabeMatC F d * yabeMatBInv F d * yabeMatC F d) *ᵥ y) =
      ((d : F) - 2) ^ 2 := by
    rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct y
        (((yabeMatP F d * yabeMatS F d)ᵀ * yabeMatSInv F d * (yabeMatP F d * yabeMatS F d)) *ᵥ y) =
        dotProduct z (yabeMatSInv F d *ᵥ z) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_comm y, dotProduct_transpose_mulVec,
        ← Matrix.mulVec_mulVec, hPSy, dotProduct_comm]
    rw [h1]
    have hzS : dotProduct z (yabeMatSInv F d *ᵥ z) = -∑ j : Fin d, (z j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, yabeMatSInv, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
      have hsum_const : ∑ j : Fin d, ∑ l : Fin d, z j * ((1 : F) / ((d : F) - 1) * z l) = 0 := by
        have hfac : ∀ j : Fin d,
            ∑ l : Fin d, z j * ((1 : F) / ((d : F) - 1) * z l) =
              z j * ((1 : F) / ((d : F) - 1)) * ∑ l : Fin d, z l := fun j => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [Finset.sum_congr rfl fun j _ => hfac j, hz_sum]; simp
      have hdiag : ∑ j : Fin d, ∑ l : Fin d, z j * ((if j = l then (1 : F) else 0) * z l) =
          ∑ j : Fin d, (z j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro l _ hlj; simp [hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum_const, hdiag, zero_sub]
    have hz_sq : ∑ j : Fin d, (z j) ^ 2 = 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase (Finset.univ.erase i0) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, (z j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have h1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
          have h0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [z, h0, h1]
      rw [hrest]; simp [z, h01.symm]; norm_num
    rw [hzS, hz_sq]; ring
  intro heq
  have hq := congrArg (fun M => dotProduct y (M *ᵥ y)) heq
  simp only [yabeMatSchurBlock, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad] at hq
  have hd2_ne : (d : F) - 2 ≠ 0 := ne_of_gt hd2
  have hdiff : (-((d : F) - 1) / ((d : F) - 2) - -(1 : F) / ((d : F) - 2)) * ((d : F) - 2) ^ 2 =
      -((d : F) - 2) ^ 2 := by field_simp [hd2_ne]; ring
  have hzero : (-((d : F) - 1) / ((d : F) - 2) - -(1 : F) / ((d : F) - 2)) * ((d : F) - 2) ^ 2 = 0 := by
    linarith
  have hpos : (0 : F) < ((d : F) - 2) ^ 2 := sq_pos_of_pos hd2
  linarith

/-! ## Section 4: Explicit `((d - 1)^2 + 1)`-Dimensional Negative Subspace & Theorem 1.7 -/

/-- Parameter index type of cardinality `(d - 2) * (d - 1) + 1 + (d - 1) = (d - 1)^2 + 1`. -/
abbrev YabeParamIdx (d : ℕ) : Type := (Fin (d - 2) × Fin (d - 1)) ⊕ Unit ⊕ Fin (d - 1)

/-- Dimension identity `Fintype.card (YabeParamIdx d) = (d - 1)^2 + 1` for `2 <= d`. -/
theorem card_yabeParamIdx {d : ℕ} (hd : 2 ≤ d) :
    Fintype.card (YabeParamIdx d) = (d - 1) ^ 2 + 1 := by
  simp only [YabeParamIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  have h1 : d - 1 = (d - 2) + 1 := by omega
  calc (d - 2) * (d - 1) + (1 + (d - 1))
      = ((d - 2) + 1) * (d - 1) + 1 := by ring
    _ = (d - 1) ^ 2 + 1 := by rw [← h1, sq]

/-- Zero-row-sum, zero-column-sum `(d - 1) x d` matrix `W(p)` built linearly from the
`(d - 2) x (d - 1)` coordinates of `p : YabeParamIdx d -> F`. -/
def yabeZeroSumMat (F : Type*) [Ring F] (d : ℕ) (p : YabeParamIdx d → F)
    (i : Fin (d - 1)) (j : Fin d) : F :=
  if hi : i.val < d - 2 then
    if hj : j.val < d - 1 then p (Sum.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩))
    else -∑ j' : Fin (d - 1), p (Sum.inl (⟨i.val, hi⟩, j'))
  else
    if hj : j.val < d - 1 then -∑ i' : Fin (d - 2), p (Sum.inl (i', ⟨j.val, hj⟩))
    else ∑ i' : Fin (d - 2), ∑ j' : Fin (d - 1), p (Sum.inl (i', j'))

/-- Zero-sum vector `z(p) : Fin d -> F` built linearly from the `Fin (d - 1)` coordinates of `p`. -/
def yabeZeroSumVec (F : Type*) [Ring F] (d : ℕ) (p : YabeParamIdx d → F) (j : Fin d) : F :=
  if hj : j.val < d - 1 then p (Sum.inr (Sum.inr ⟨j.val, hj⟩))
  else -∑ j' : Fin (d - 1), p (Sum.inr (Sum.inr j'))

private theorem yabeZeroSumMat_row_sum {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d)
    (p : YabeParamIdx d → F) (i : Fin (d - 1)) :
    ∑ j : Fin d, yabeZeroSumMat F d p i j = 0 := by
  let last : Fin d := ⟨d - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  let emb : Fin (d - 1) ↪ Fin d :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb : ∀ x : Fin (d - 1), (emb x).val = x.val := fun _ => rfl
  have herase : Finset.univ.erase last = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro hne
      have hlt : j.val < d - 1 := by
        have := j.isLt; have hv : j.val ≠ d - 1 := fun h => hne (Fin.ext h); omega
      exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨j', rfl⟩ heq
      have hj' := j'.isLt
      have hval : (emb j').val = last.val := congrArg Fin.val heq
      rw [hemb] at hval; dsimp [last] at hval; omega
  rw [herase, Finset.sum_map]
  by_cases hi : i.val < d - 2
  · have hlast : yabeZeroSumMat F d p i last = -∑ j' : Fin (d - 1), p (Sum.inl (⟨i.val, hi⟩, j')) := by
      simp [yabeZeroSumMat, hi, last]
    have hrest : ∑ j' : Fin (d - 1), yabeZeroSumMat F d p i (emb j') =
        ∑ j' : Fin (d - 1), p (Sum.inl (⟨i.val, hi⟩, j')) :=
      Finset.sum_congr rfl fun j' _ => by
        simp [yabeZeroSumMat, hi, hemb]
    rw [hlast, hrest, neg_add_cancel]
  · have hlast : yabeZeroSumMat F d p i last =
        ∑ i' : Fin (d - 2), ∑ j' : Fin (d - 1), p (Sum.inl (i', j')) := by
      simp [yabeZeroSumMat, hi, last]
    have hrest : ∑ j' : Fin (d - 1), yabeZeroSumMat F d p i (emb j') =
        -∑ i' : Fin (d - 2), ∑ j' : Fin (d - 1), p (Sum.inl (i', j')) := by
      have h1 : ∑ j' : Fin (d - 1), yabeZeroSumMat F d p i (emb j') =
          ∑ j' : Fin (d - 1), -∑ i' : Fin (d - 2), p (Sum.inl (i', j')) :=
        Finset.sum_congr rfl fun j' _ => by
          simp [yabeZeroSumMat, hi, hemb]
      rw [h1, Finset.sum_neg_distrib, Finset.sum_comm]
    rw [hlast, hrest, add_neg_cancel]

private theorem yabeZeroSumMat_col_sum {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d)
    (p : YabeParamIdx d → F) (j : Fin d) :
    ∑ i : Fin (d - 1), yabeZeroSumMat F d p i j = 0 := by
  let lastR : Fin (d - 1) := ⟨d - 2, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastR)]
  let emb : Fin (d - 2) ↪ Fin (d - 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb : ∀ x : Fin (d - 2), (emb x).val = x.val := fun _ => rfl
  have herase : Finset.univ.erase lastR = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro hne
      have hlt : i.val < d - 2 := by
        have := i.isLt; have hv : i.val ≠ d - 2 := fun h => hne (Fin.ext h); omega
      exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i', rfl⟩ heq
      have hi' := i'.isLt
      have hval : (emb i').val = lastR.val := congrArg Fin.val heq
      rw [hemb] at hval; dsimp [lastR] at hval; omega
  rw [herase, Finset.sum_map]
  by_cases hj : j.val < d - 1
  · have hlast : yabeZeroSumMat F d p lastR j =
        -∑ i' : Fin (d - 2), p (Sum.inl (i', ⟨j.val, hj⟩)) := by
      simp [yabeZeroSumMat, hj, lastR]
    have hrest : ∑ i' : Fin (d - 2), yabeZeroSumMat F d p (emb i') j =
        ∑ i' : Fin (d - 2), p (Sum.inl (i', ⟨j.val, hj⟩)) :=
      Finset.sum_congr rfl fun i' _ => by
        simp [yabeZeroSumMat, hj, hemb]
    rw [hlast, hrest, neg_add_cancel]
  · have hlast : yabeZeroSumMat F d p lastR j =
        ∑ i' : Fin (d - 2), ∑ j' : Fin (d - 1), p (Sum.inl (i', j')) := by
      simp [yabeZeroSumMat, hj, lastR]
    have hrest : ∑ i' : Fin (d - 2), yabeZeroSumMat F d p (emb i') j =
        -∑ i' : Fin (d - 2), ∑ j' : Fin (d - 1), p (Sum.inl (i', j')) := by
      have h1 : ∑ i' : Fin (d - 2), yabeZeroSumMat F d p (emb i') j =
          ∑ i' : Fin (d - 2), -∑ j' : Fin (d - 1), p (Sum.inl (i', j')) :=
        Finset.sum_congr rfl fun i' _ => by
          simp [yabeZeroSumMat, hj, hemb]
      rw [h1, Finset.sum_neg_distrib]
    rw [hlast, hrest, add_neg_cancel]

private theorem yabeZeroSumVec_sum {F : Type*} [CommRing F] {d : ℕ} (hd : 3 ≤ d)
    (p : YabeParamIdx d → F) :
    ∑ j : Fin d, yabeZeroSumVec F d p j = 0 := by
  let last : Fin d := ⟨d - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  let emb : Fin (d - 1) ↪ Fin d :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb : ∀ x : Fin (d - 1), (emb x).val = x.val := fun _ => rfl
  have herase : Finset.univ.erase last = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro hne
      have hlt : j.val < d - 1 := by
        have := j.isLt; have hv : j.val ≠ d - 1 := fun h => hne (Fin.ext h); omega
      exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨j', rfl⟩ heq
      have hj' := j'.isLt
      have hval : (emb j').val = last.val := congrArg Fin.val heq
      rw [hemb] at hval; dsimp [last] at hval; omega
  rw [herase, Finset.sum_map]
  have hlast : yabeZeroSumVec F d p last = -∑ j' : Fin (d - 1), p (Sum.inr (Sum.inr j')) := by
    simp [yabeZeroSumVec, last]
  have hrest : ∑ j' : Fin (d - 1), yabeZeroSumVec F d p (emb j') =
      ∑ j' : Fin (d - 1), p (Sum.inr (Sum.inr j')) :=
    Finset.sum_congr rfl fun j' _ => by
      simp [yabeZeroSumVec, hemb]
  rw [hlast, hrest, neg_add_cancel]

/-- Pre-congruence vector `v(p) : Fin d x Fin d -> F` mapped via `T^T` to the negative-definite
subspace `V_-`. -/
def yabePreVec (F : Type*) [Field F] (d : ℕ) (p : YabeParamIdx d → F) : Fin d × Fin d → F :=
  fun q =>
    if hq : q.1.val < d - 1 then
      yabeDiagP F d q.2 * (yabeZeroSumMat F d p ⟨q.1.val, hq⟩ q.2 + p (Sum.inr (Sum.inl ())))
    else
      (yabeMatSInv F d *ᵥ (yabeMatPInv F d *ᵥ yabeZeroSumVec F d p)) q.2

private theorem yabeZeroSumMat_add {F : Type*} [CommRing F] (d : ℕ) (p₁ p₂ : YabeParamIdx d → F)
    (i : Fin (d - 1)) (j : Fin d) :
    yabeZeroSumMat F d (p₁ + p₂) i j =
      yabeZeroSumMat F d p₁ i j + yabeZeroSumMat F d p₂ i j := by
  simp only [yabeZeroSumMat, Pi.add_apply]
  split_ifs <;> simp only [Finset.sum_add_distrib] <;> ring

private theorem yabeZeroSumMat_smul {F : Type*} [CommRing F] (d : ℕ) (a : F)
    (p : YabeParamIdx d → F) (i : Fin (d - 1)) (j : Fin d) :
    yabeZeroSumMat F d (a • p) i j = a * yabeZeroSumMat F d p i j := by
  simp only [yabeZeroSumMat, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [← Finset.mul_sum, mul_neg]

private theorem yabeZeroSumVec_add {F : Type*} [CommRing F] (d : ℕ) (p₁ p₂ : YabeParamIdx d → F) :
    yabeZeroSumVec F d (p₁ + p₂) = yabeZeroSumVec F d p₁ + yabeZeroSumVec F d p₂ := by
  ext j; simp only [yabeZeroSumVec, Pi.add_apply]
  split_ifs
  · rfl
  · simp only [Finset.sum_add_distrib]; ring

private theorem yabeZeroSumVec_smul {F : Type*} [CommRing F] (d : ℕ) (a : F)
    (p : YabeParamIdx d → F) :
    yabeZeroSumVec F d (a • p) = a • yabeZeroSumVec F d p := by
  ext j; simp only [yabeZeroSumVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [← Finset.mul_sum, mul_neg]

/-- Explicit `F`-linear map `(YabeParamIdx d -> F) ->_F (Fin d x Fin d -> F)` sending `p` to
`T^T *v yabePreVec F d p`, whose image is the `((d - 1)^2 + 1)`-dimensional negative-definite
subspace `V_-`. -/
def yabeNegLinMap (F : Type*) [Field F] (d : ℕ) :
    (YabeParamIdx d → F) →ₗ[F] (Fin d × Fin d → F) where
  toFun p := (yabeMatT F d)ᵀ *ᵥ yabePreVec F d p
  map_add' p₁ p₂ := by
    have hpre : yabePreVec F d (p₁ + p₂) = yabePreVec F d p₁ + yabePreVec F d p₂ := by
      ext ⟨i, j⟩
      simp only [yabePreVec, Pi.add_apply, yabeZeroSumMat_add, yabeZeroSumVec_add,
        Matrix.mulVec_add]
      split_ifs
      · ring
      · rfl
    rw [hpre, Matrix.mulVec_add]
  map_smul' a p := by
    have hpre : yabePreVec F d (a • p) = a • yabePreVec F d p := by
      ext ⟨i, j⟩
      simp only [yabePreVec, Pi.smul_apply, smul_eq_mul, yabeZeroSumMat_smul, yabeZeroSumVec_smul,
        Matrix.mulVec_smul]
      split_ifs
      · ring
      · rfl
    rw [hpre, Matrix.mulVec_smul, RingHom.id_apply]

/-- The explicit `((d - 1)^2 + 1)`-dimensional negative-definite subspace `V_-` of the permanent
Hessian at `sigmaMat F d`. -/
def yabeNegSubspace (F : Type*) [Field F] (d : ℕ) : Submodule F (Fin d × Fin d → F) :=
  LinearMap.range (yabeNegLinMap F d)

/-- Exact closed-form negative sum-of-squares identity for `yabeMatH0 F d` on `yabeNegLinMap F d p`
for every `3 <= d`, requiring zero eigenvalues or spectral theorems. -/
theorem yabeMatH0_quadForm_negLinMap
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) (p : YabeParamIdx d → F) :
    dotProduct (yabeNegLinMap F d p) (yabeMatH0 F d *ᵥ yabeNegLinMap F d p) =
      -2 * (∑ i : Fin (d - 1), ∑ j : Fin d, (yabeZeroSumMat F d p i j) ^ 2) -
      2 * (d : F) * ((d : F) - 1) ^ 2 * ((d : F) - 2) * (p (Sum.inr (Sum.inl ()))) ^ 2 -
      (((d : F) - 1) * ((d : F) - 2) / 2) * (∑ j : Fin d, (yabeZeroSumVec F d p j) ^ 2) := by
  let v := yabePreVec F d p
  have hcong :
      dotProduct (yabeNegLinMap F d p) (yabeMatH0 F d *ᵥ yabeNegLinMap F d p) =
        dotProduct v (yabeMatBlockDiag F d *ᵥ v) := by
    change dotProduct ((yabeMatT F d)ᵀ *ᵥ v) (yabeMatH0 F d *ᵥ ((yabeMatT F d)ᵀ *ᵥ v)) = _
    rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      yabeMatT_mul_H0_mul_T_transpose_E3_E4 hd]
  rw [hcong]
  -- Split the block-diagonal quadratic form into upper-left (`i, k < d - 1`) and bottom-right
  -- (`i = k = d - 1`).
  let last : Fin d := ⟨d - 1, by omega⟩
  let emb : Fin (d - 1) ↪ Fin d :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb : ∀ x : Fin (d - 1), (emb x).val = x.val := fun _ => rfl
  have herase : Finset.univ.erase last = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro hne
      have hlt : i.val < d - 1 := by
        have := i.isLt; have hv : i.val ≠ d - 1 := fun h => hne (Fin.ext h); omega
      exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i', rfl⟩ heq
      have hi' := i'.isLt
      have hval : (emb i').val = last.val := congrArg Fin.val heq
      rw [hemb] at hval; dsimp [last] at hval; omega
  let W : Fin (d - 1) → Fin d → F := yabeZeroSumMat F d p
  let c : F := p (Sum.inr (Sum.inl ()))
  let U : Fin (d - 1) → Fin d → F := fun i j => W i j + c
  let z : Fin d → F := yabeZeroSumVec F d p
  let y : Fin d → F := yabeMatSInv F d *ᵥ (yabeMatPInv F d *ᵥ z)
  have hsplit :
      dotProduct v (yabeMatBlockDiag F d *ᵥ v) =
        (∑ i : Fin (d - 1), ∑ k : Fin (d - 1),
          if i = k then (0 : F)
          else ∑ j : Fin d, ∑ l : Fin d,
            (yabeDiagP F d j * U i j) * yabeMatB F d j l * (yabeDiagP F d l * U k l)) +
        dotProduct y (yabeMatSchurBlock F d *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), add_comm]
    congr 1
    · rw [herase, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_lt : (emb i).val < d - 1 := i.isLt
      have hi_ne : (emb i).val ≠ d - 1 := by omega
      have hinner : ∀ j : Fin d,
          v (emb i, j) * ∑ k : Fin d, ∑ l : Fin d, yabeMatBlockDiag F d (emb i, j) (k, l) * v (k, l) =
          ∑ k : Fin (d - 1),
            if i = k then 0
            else ∑ l : Fin d, (yabeDiagP F d j * U i j) * yabeMatB F d j l * (yabeDiagP F d l * U k l) := by
        intro j
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), herase, Finset.sum_map]
        have hlast0 : ∑ l : Fin d, yabeMatBlockDiag F d (emb i, j) (last, l) * v (last, l) = 0 :=
          Finset.sum_eq_zero fun l _ => by simp [yabeMatBlockDiag, hi_ne, last]
        rw [hlast0, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk_lt : (emb k).val < d - 1 := k.isLt
        have hk_ne : (emb k).val ≠ d - 1 := by omega
        by_cases hik : i = k
        · subst hik
          have h0 : ∑ l : Fin d, yabeMatBlockDiag F d (emb i, j) (emb i, l) * v (emb i, l) = 0 :=
            Finset.sum_eq_zero fun l _ => by simp [yabeMatBlockDiag, hi_ne]
          simp [h0]
        · have hemb_ne : emb i ≠ emb k := fun h => hik (emb.injective h)
          simp only [hik, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hv1 : v (emb i, j) = yabeDiagP F d j * U i j := by
            simp [v, yabePreVec, hemb, U, W, c]
          have hv2 : v (emb k, l) = yabeDiagP F d l * U k l := by
            simp [v, yabePreVec, hemb, U, W, c]
          have hcond : (emb i).val ≠ d - 1 ∧ (emb k).val ≠ d - 1 ∧ emb i ≠ emb k :=
            ⟨hi_ne, hk_ne, hemb_ne⟩
          have hblk : yabeMatBlockDiag F d (emb i, j) (emb k, l) = yabeMatB F d j l := by
            simp only [yabeMatBlockDiag, Matrix.of_apply, hi_ne, false_and, ↓reduceIte]
            exact ite_eq_left_iff.mpr fun h => absurd hcond h
          rw [hv1, hv2, hblk]
          ring
      rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · simp [hik]
      · simp [hik]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hv_last : v (last, j) = y j := by simp [v, yabePreVec, last, y, z]
      rw [hv_last]
      congr 1
      rw [Finset.sum_eq_single last]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hvl : v (last, l) = y l := by simp [v, yabePreVec, last, y, z]
        rw [hvl]; simp [yabeMatBlockDiag, last]
      · intro k _ hk
        have hkv : k.val ≠ d - 1 := fun h => hk (Fin.ext h)
        exact Finset.sum_eq_zero fun l _ => by simp [yabeMatBlockDiag, last, hkv]
      · intro h; exact absurd (Finset.mem_univ last) h
  -- Evaluate the upper-left sum using `P * B * P = (-2) * S_d` and inclusion-exclusion.
  have htop :
      (∑ i : Fin (d - 1), ∑ k : Fin (d - 1),
        if i = k then (0 : F)
        else ∑ j : Fin d, ∑ l : Fin d,
          (yabeDiagP F d j * U i j) * yabeMatB F d j l * (yabeDiagP F d l * U k l)) =
      -2 * (∑ i : Fin (d - 1), ∑ j : Fin d, (W i j) ^ 2) -
        2 * (d : F) * ((d : F) - 1) ^ 2 * ((d : F) - 2) * c ^ 2 := by
    have hPBP : ∀ j l : Fin d,
        yabeDiagP F d j * yabeMatB F d j l * yabeDiagP F d l =
          (-2 : F) * (if j = l then 0 else 1) := fun j l => by
      have h := congrFun (congrFun (yabeMatB_congruence_E1 (F := F) hd) j) l
      simpa [yabeMatP, Matrix.diagonal_mul, Matrix.mul_diagonal, yabeMatS, smul_eq_mul] using h
    have hstep1 :
        (∑ i : Fin (d - 1), ∑ k : Fin (d - 1),
          if i = k then (0 : F)
          else ∑ j : Fin d, ∑ l : Fin d,
            (yabeDiagP F d j * U i j) * yabeMatB F d j l * (yabeDiagP F d l * U k l)) =
        (-2 : F) * ∑ i : Fin (d - 1), ∑ k : Fin (d - 1), ∑ j : Fin d, ∑ l : Fin d,
          (1 - (if i = k then (1 : F) else 0) - (if j = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0)) * (U i j * U k l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · simp [hik]
      · simp only [hik, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        have hre : (yabeDiagP F d j * U i j) * yabeMatB F d j l * (yabeDiagP F d l * U k l) =
            (yabeDiagP F d j * yabeMatB F d j l * yabeDiagP F d l) * (U i j * U k l) := by ring
        rw [hre, hPBP j l]
        by_cases hjl : j = l <;> simp [hjl]
    rw [hstep1]
    have hcast_d1 : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have hrowU : ∀ i : Fin (d - 1), ∑ j : Fin d, U i j = (d : F) * c := fun i => by
      simp only [U, W, Finset.sum_add_distrib, yabeZeroSumMat_row_sum hd p i, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcolU : ∀ j : Fin d, ∑ i : Fin (d - 1), U i j = ((d : F) - 1) * c := fun j => by
      simp only [U, W, Finset.sum_add_distrib, yabeZeroSumMat_col_sum hd p j, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_d1]
    have htotU : ∑ i : Fin (d - 1), ∑ j : Fin d, U i j = ((d : F) - 1) * (d : F) * c := by
      simp only [hrowU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hcast_d1]
      ring
    have hU_sq : ∑ i : Fin (d - 1), ∑ j : Fin d, (U i j) ^ 2 =
        (∑ i : Fin (d - 1), ∑ j : Fin d, (W i j) ^ 2) + ((d : F) - 1) * (d : F) * c ^ 2 := by
      have hexp : ∀ i : Fin (d - 1), ∑ j : Fin d, (U i j) ^ 2 =
          (∑ j : Fin d, (W i j) ^ 2) + 2 * c * (∑ j : Fin d, W i j) + (d : F) * c ^ 2 := fun i => by
        have h1 : ∀ j : Fin d, (U i j) ^ 2 = (W i j) ^ 2 + 2 * c * W i j + c ^ 2 := fun j => by
          dsimp only [U]; ring
        simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [hexp, W, yabeZeroSumMat_row_sum hd p, mul_zero, add_zero, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_d1]
      ring
    -- Split the 4-term inclusion-exclusion sum cleanly.
    have hIE :
        (∑ i : Fin (d - 1), ∑ k : Fin (d - 1), ∑ j : Fin d, ∑ l : Fin d,
          (1 - (if i = k then (1 : F) else 0) - (if j = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0)) * (U i j * U k l)) =
        (∑ i : Fin (d - 1), ∑ j : Fin d, U i j) ^ 2 -
        (∑ i : Fin (d - 1), (∑ j : Fin d, U i j) ^ 2) -
        (∑ j : Fin d, (∑ i : Fin (d - 1), U i j) ^ 2) +
        (∑ i : Fin (d - 1), ∑ j : Fin d, (U i j) ^ 2) := by
      have h1 : ∀ i k : Fin (d - 1), ∀ j l : Fin d,
          (1 - (if i = k then (1 : F) else 0) - (if j = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0)) * (U i j * U k l) =
          U i j * U k l - (if i = k then U i j * U k l else 0) -
            (if j = l then U i j * U k l else 0) +
            (if i = k then (if j = l then U i j * U k l else 0) else 0) := fun i k j l => by
        by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hT1 : ∑ i : Fin (d - 1), ∑ k : Fin (d - 1), ∑ j : Fin d, ∑ l : Fin d, U i j * U k l =
          (∑ i : Fin (d - 1), ∑ j : Fin d, U i j) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      have hT2 : ∑ i : Fin (d - 1), ∑ k : Fin (d - 1), ∑ j : Fin d, ∑ l : Fin d,
          (if i = k then U i j * U k l else 0) =
          ∑ i : Fin (d - 1), (∑ j : Fin d, U i j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        · intro k _ hki; simp [hki.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hT3 : ∑ i : Fin (d - 1), ∑ k : Fin (d - 1), ∑ j : Fin d, ∑ l : Fin d,
          (if j = l then U i j * U k l else 0) =
          ∑ j : Fin d, (∑ i : Fin (d - 1), U i j) ^ 2 := by
        have hstep : ∀ i k : Fin (d - 1),
            ∑ j : Fin d, ∑ l : Fin d, (if j = l then U i j * U k l else 0) =
              ∑ j : Fin d, U i j * U k j := fun i k =>
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [hlj.symm]
            · intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [hstep]
        calc ∑ i : Fin (d - 1), ∑ k : Fin (d - 1), ∑ j : Fin d, U i j * U k j
            = ∑ i : Fin (d - 1), ∑ j : Fin d, ∑ k : Fin (d - 1), U i j * U k j :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ j : Fin d, ∑ i : Fin (d - 1), ∑ k : Fin (d - 1), U i j * U k j := Finset.sum_comm
          _ = ∑ j : Fin d, (∑ i : Fin (d - 1), U i j) ^ 2 :=
                Finset.sum_congr rfl fun j _ => by
                  rw [sq, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hT4 : ∑ i : Fin (d - 1), ∑ k : Fin (d - 1), ∑ j : Fin d, ∑ l : Fin d,
          (if i = k then (if j = l then U i j * U k l else 0) else 0) =
          ∑ i : Fin (d - 1), ∑ j : Fin d, (U i j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [sq]
          · intro l _ hlj; simp [hlj.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro k _ hki; simp [hki.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hT1, hT2, hT3, hT4]
    rw [hIE, htotU, hU_sq]
    have hrow_sq : ∑ i : Fin (d - 1), (∑ j : Fin d, U i j) ^ 2 =
        ((d : F) - 1) * ((d : F) * c) ^ 2 := by
      simp [hrowU, hcast_d1]
    have hcol_sq : ∑ j : Fin d, (∑ i : Fin (d - 1), U i j) ^ 2 =
        (d : F) * (((d : F) - 1) * c) ^ 2 := by
      simp [hcolU]
    rw [hrow_sq, hcol_sq]
    ring
  -- Evaluate the bottom-right Schur quadratic form on `y = S^-1 *v P^-1 *v z`.
  have hbot :
      dotProduct y (yabeMatSchurBlock F d *ᵥ y) =
        -(((d : F) - 1) * ((d : F) - 2) / 2) * (∑ j : Fin d, (z j) ^ 2) := by
    have hd2_ne : (d : F) - 2 ≠ 0 := ne_of_gt (d_sub_two_pos hd)
    have hS_sym : (yabeMatS F d)ᵀ = yabeMatS F d := by ext i j; simp [yabeMatS, eq_comm]
    have hP_sym : (yabeMatP F d)ᵀ = yabeMatP F d := by simp [yabeMatP]
    have hM : yabeMatSchurBlock F d =
        (((d : F) - 1) * ((d : F) - 2) / 2) •
          ((yabeMatP F d * yabeMatS F d)ᵀ * yabeMatSInv F d * (yabeMatP F d * yabeMatS F d)) := by
      rw [Matrix.transpose_mul, hS_sym, hP_sym]
      simp only [yabeMatSchurBlock, yabeMatC, yabeMatBInv, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.mul_assoc]
      congr 1; field_simp [hd2_ne]
    have hPSy : (yabeMatP F d * yabeMatS F d) *ᵥ y = z := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (yabeMatP F d),
        yabeMatS_mul_inv hd, Matrix.mul_one,
        yabeMatP_mul_PInv hd, Matrix.one_mulVec]
    rw [hM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, dotProduct_comm y, dotProduct_transpose_mulVec,
      ← Matrix.mulVec_mulVec, hPSy, dotProduct_comm]
    have hzS : dotProduct z (yabeMatSInv F d *ᵥ z) = -∑ j : Fin d, (z j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, yabeMatSInv, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
      have hsum_const : ∑ j : Fin d, ∑ l : Fin d, z j * ((1 : F) / ((d : F) - 1) * z l) = 0 := by
        have hfac : ∀ j : Fin d,
            ∑ l : Fin d, z j * ((1 : F) / ((d : F) - 1) * z l) =
              z j * ((1 : F) / ((d : F) - 1)) * ∑ l : Fin d, z l := fun j => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [Finset.sum_congr rfl fun j _ => hfac j, yabeZeroSumVec_sum hd p]; simp
      have hdiag : ∑ j : Fin d, ∑ l : Fin d, z j * ((if j = l then (1 : F) else 0) * z l) =
          ∑ j : Fin d, (z j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro l _ hlj; simp [hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum_const, hdiag, zero_sub]
    rw [hzS]; ring
  rw [hsplit, htop, hbot]
  ring

private theorem yabeMatH0_quadForm_neg_of_ne_zero
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) {p : YabeParamIdx d → F} (hp : p ≠ 0) :
    dotProduct (yabeNegLinMap F d p) (yabeMatH0 F d *ᵥ yabeNegLinMap F d p) < 0 := by
  rw [yabeMatH0_quadForm_negLinMap hd p]
  have hd0 : (0 : F) < (d : F) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (0 : F) < (d : F) - 1 := d_sub_one_pos hd
  have hd2 : (0 : F) < (d : F) - 2 := d_sub_two_pos hd
  have hc1 : (0 : F) < 2 * (d : F) * ((d : F) - 1) ^ 2 * ((d : F) - 2) := by positivity
  have hc2 : (0 : F) < ((d : F) - 1) * ((d : F) - 2) / 2 := by positivity
  have hS1_nn : 0 ≤ ∑ i : Fin (d - 1), ∑ j : Fin d, (yabeZeroSumMat F d p i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2_nn : 0 ≤ (p (Sum.inr (Sum.inl ()))) ^ 2 := sq_nonneg _
  have hS3_nn : 0 ≤ ∑ j : Fin d, (yabeZeroSumVec F d p j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hex : ∃ idx : YabeParamIdx d, p idx ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  rcases hex with ⟨idx, hidx⟩
  rcases idx with ⟨r, c'⟩ | ⟨⟨⟩ | j'⟩
  · have hpos : (0 : F) < ∑ i : Fin (d - 1), ∑ j : Fin d, (yabeZeroSumMat F d p i j) ^ 2 := by
      let r' : Fin (d - 1) := ⟨r.val, by omega⟩
      let c'' : Fin d := ⟨c'.val, by omega⟩
      have hterm_pos : (0 : F) < (yabeZeroSumMat F d p r' c'') ^ 2 := by
        have heq : yabeZeroSumMat F d p r' c'' = p (Sum.inl (r, c')) := by
          simp [yabeZeroSumMat, r', c'', r.isLt, c'.isLt]
        rw [heq]; exact sq_pos_of_ne_zero hidx
      have hle1 : (yabeZeroSumMat F d p r' c'') ^ 2 ≤
          ∑ j : Fin d, (yabeZeroSumMat F d p r' j) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c'')
      have hle2 : ∑ j : Fin d, (yabeZeroSumMat F d p r' j) ^ 2 ≤
          ∑ i : Fin (d - 1), ∑ j : Fin d, (yabeZeroSumMat F d p i j) ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ r')
      linarith
    have h2 : 0 ≤ 2 * (d : F) * ((d : F) - 1) ^ 2 * ((d : F) - 2) *
        (p (Sum.inr (Sum.inl ()))) ^ 2 := mul_nonneg (le_of_lt hc1) hS2_nn
    have h3 : 0 ≤ (((d : F) - 1) * ((d : F) - 2) / 2) *
        ∑ j : Fin d, (yabeZeroSumVec F d p j) ^ 2 := mul_nonneg (le_of_lt hc2) hS3_nn
    linarith
  · have hpos : (0 : F) < (p (Sum.inr (Sum.inl ()))) ^ 2 := sq_pos_of_ne_zero hidx
    have h2 : (0 : F) < 2 * (d : F) * ((d : F) - 1) ^ 2 * ((d : F) - 2) *
        (p (Sum.inr (Sum.inl ()))) ^ 2 := mul_pos hc1 hpos
    have h3 : 0 ≤ (((d : F) - 1) * ((d : F) - 2) / 2) *
        ∑ j : Fin d, (yabeZeroSumVec F d p j) ^ 2 := mul_nonneg (le_of_lt hc2) hS3_nn
    linarith
  · have hpos : (0 : F) < ∑ j : Fin d, (yabeZeroSumVec F d p j) ^ 2 := by
      let j'' : Fin d := ⟨j'.val, by omega⟩
      have hterm_pos : (0 : F) < (yabeZeroSumVec F d p j'') ^ 2 := by
        have heq : yabeZeroSumVec F d p j'' = p (Sum.inr (Sum.inr j')) := by
          simp [yabeZeroSumVec, j'', j'.isLt]
        rw [heq]; exact sq_pos_of_ne_zero hidx
      have hle : (yabeZeroSumVec F d p j'') ^ 2 ≤ ∑ j : Fin d, (yabeZeroSumVec F d p j) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j'')
      linarith
    have h2 : 0 ≤ 2 * (d : F) * ((d : F) - 1) ^ 2 * ((d : F) - 2) *
        (p (Sum.inr (Sum.inl ()))) ^ 2 := mul_nonneg (le_of_lt hc1) hS2_nn
    have h3 : (0 : F) < (((d : F) - 1) * ((d : F) - 2) / 2) *
        ∑ j : Fin d, (yabeZeroSumVec F d p j) ^ 2 := mul_pos hc2 hpos
    linarith

/-- Injectivity of `yabeNegLinMap F d` follows directly from strict negativity of its quadratic
form on every nonzero parameter vector. -/
theorem yabeNegLinMap_injective
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) : Function.Injective (yabeNegLinMap F d) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  by_contra hp0
  have hneg := yabeMatH0_quadForm_neg_of_ne_zero (F := F) hd hp0
  rw [LinearMap.mem_ker.mp hp, zero_dotProduct] at hneg
  exact lt_irrefl (0 : F) hneg

/-- Exact dimension `Module.finrank F (yabeNegSubspace F d) = (d - 1)^2 + 1` for `3 <= d`. -/
theorem yabeNegSubspace_finrank
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) :
    Module.finrank F (yabeNegSubspace F d) = (d - 1) ^ 2 + 1 := by
  rw [yabeNegSubspace, LinearMap.finrank_range_of_inj (yabeNegLinMap_injective hd),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one, card_yabeParamIdx (by omega)]

/-- Strict negative definiteness of the permanent Hessian at `sigmaMat F d` on
`yabeNegSubspace F d` for every `3 <= d`. -/
theorem yabeNegSubspace_neg_def
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) :
    ∀ v ∈ yabeNegSubspace F d, v ≠ 0 →
      dotProduct v (formalHessian (permPoly F d) (Function.uncurry (sigmaMat F d)) *ᵥ v) < 0 := by
  rintro v ⟨p, rfl⟩ hv0
  have hp0 : p ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  rw [formalHessian_permPoly_sigmaMat hd, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hfac_pos : (0 : F) < ((Nat.factorial (d - 3) : ℕ) : F) := by
    exact_mod_cast Nat.factorial_pos (d - 3)
  exact mul_neg_of_pos_of_neg hfac_pos (yabeMatH0_quadForm_neg_of_ne_zero hd hp0)

/-- Theorem 1.7 for `3 <= d`: every determinantal representation of `permPoly F d` over a
strictly ordered field `F` has size at least `(d - 1)^2 + 1`. -/
theorem perm_det_lower_bound_of_three_le
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d m : ℕ} (hd : 3 ≤ d) (hrep : HasDetRep F (permPoly F d) m) :
    (d - 1) ^ 2 + 1 ≤ m := by
  rw [← yabeNegSubspace_finrank (F := F) hd]
  exact lem3_1_hessian_neg_subspace_le_det hrep (Function.uncurry (sigmaMat F d))
    (eval_permPoly_sigmaMat (by omega)) (yabeNegSubspace F d) (yabeNegSubspace_neg_def hd)

/-- **Erratum `[YAB15-E2]` Boundary `d = 1`:**
`HasDetRep F (permPoly F 1) m -> 1 <= m` (since a `0 x 0` determinant equals `1`, whereas
`permPoly F 1` vanishes at `0`). -/
theorem perm1_det_lower_bound_E2 {F : Type*} [Field F] {m : ℕ}
    (hrep : HasDetRep F (permPoly F 1) m) : (1 - 1) ^ 2 + 1 ≤ m := by
  rcases hrep with ⟨rep⟩
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have h0 : MvPolynomial.eval (Function.uncurry (sigmaMat F 1)) (permPoly F 1) = 0 :=
    eval_permPoly_sigmaMat (by omega)
  have h1 : (rep.evalAt (Function.uncurry (sigmaMat F 1))).det = 1 := Matrix.det_fin_zero
  rw [rep.det_evalAt, h0] at h1
  exact zero_ne_one h1

/-- **Erratum `[YAB15-E2]` Boundary `d = 2`:**
`HasDetRep F (permPoly F 2) m -> 2 <= m`, proved directly via Lemma 3.1 at `sigmaMat F 2`
using the explicit 2-dimensional negative subspace `span {e_{0,0} - e_{1,1}, e_{0,1} - e_{1,0}}`. -/
theorem perm2_det_lower_bound_E2
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m : ℕ} (hrep : HasDetRep F (permPoly F 2) m) : (2 - 1) ^ 2 + 1 ≤ m := by
  classical
  have hH2 : ∀ i j k l : Fin 2,
      formalHessian (permPoly F 2) (Function.uncurry (sigmaMat F 2)) (i, j) (k, l) =
        if i ≠ k ∧ j ≠ l then 1 else 0 := fun i j k l => by
    rw [formalHessian_permPoly_apply]
    by_cases hcond : i ≠ k ∧ j ≠ l
    · rcases hcond with ⟨hik, hjl⟩
      have huniq : ∃! σ : Equiv.Perm (Fin 2), σ i = j ∧ σ k = l := by
        obtain ⟨τ, hτi, hτk, _⟩ := exists_perm_map_two hik hjl
        refine ⟨τ, ⟨hτi, hτk⟩, fun σ ⟨h1, h2⟩ => Equiv.Perm.ext fun x => ?_⟩
        fin_cases i <;> fin_cases k <;> fin_cases x <;>
          first | exact absurd rfl hik | exact h1.trans hτi.symm | exact h2.trans hτk.symm
      rcases huniq with ⟨σ₀, ⟨h1, h2⟩, hσ⟩
      rw [Finset.sum_eq_single σ₀]
      · have hemp : (Finset.univ.erase i).erase k = ∅ := by
          ext r; fin_cases i <;> fin_cases k <;> fin_cases r <;> simp_all
        simp [h1, h2, hik, hjl, hemp]
      · intro σ _ hne
        split_ifs with h
        · exact absurd (hσ σ ⟨h.1, h.2.1⟩) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ σ₀) h
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with h
      · exact absurd ⟨h.2.2, fun hjl => h.2.2 (σ.injective (h.1.trans (hjl ▸ h.2.1).symm))⟩ hcond
      · rfl
  let φ : (Fin 2 → F) →ₗ[F] (Fin 2 × Fin 2 → F) :=
    { toFun := fun a p =>
        if p = (0, 0) then a 0
        else if p = (1, 1) then -a 0
        else if p = (0, 1) then a 1
        else -a 1
      map_add' := fun a b => funext fun p => by
        rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun c a => funext fun p => by
        rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp }
  have hquad : ∀ a : Fin 2 → F,
      dotProduct (φ a) (formalHessian (permPoly F 2) (Function.uncurry (sigmaMat F 2)) *ᵥ φ a) =
        -2 * ((a 0) ^ 2 + (a 1) ^ 2) := fun a => by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, hH2]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
    ring
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    have hq := hquad a
    rw [LinearMap.mem_ker.mp ha, zero_dotProduct] at hq
    have h0 : (a 0) ^ 2 + (a 1) ^ 2 = 0 := by linarith
    have ha0 : a 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (a 1)]) (sq_nonneg (a 0)))
    have ha1 : a 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (a 0)]) (sq_nonneg (a 1)))
    ext i; fin_cases i <;> assumption
  have hdim : Module.finrank F (LinearMap.range φ) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hneg : ∀ v ∈ LinearMap.range φ, v ≠ 0 →
      dotProduct v (formalHessian (permPoly F 2) (Function.uncurry (sigmaMat F 2)) *ᵥ v) < 0 := by
    rintro v ⟨a, rfl⟩ hv0
    rw [hquad]
    have ha0 : a ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    have hpos : (0 : F) < (a 0) ^ 2 + (a 1) ^ 2 := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := fun h1 => ha0 (funext fun i => by fin_cases i <;> assumption)
        linarith [sq_pos_of_ne_zero h1, sq_nonneg (a 0)]
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (a 1)]
    linarith
  have hle := lem3_1_hessian_neg_subspace_le_det hrep (Function.uncurry (sigmaMat F 2))
    (eval_permPoly_sigmaMat (by omega)) (LinearMap.range φ) hneg
  rw [hdim] at hle
  simpa using hle

/-- **Main Theorem 1.7 (`thm1_7_perm_det_lower_bound`):**
Over every strictly ordered field `F` (including `Rat` and `Real`), for every `1 <= d`, any affine
determinantal representation `HasDetRep F (permPoly F d) m` satisfies `(d - 1)^2 + 1 <= m`. -/
theorem thm1_7_perm_det_lower_bound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d m : ℕ} (hd : 1 ≤ d) (hrep : HasDetRep F (permPoly F d) m) :
    (d - 1) ^ 2 + 1 ≤ m := by
  by_cases hd1 : d = 1
  · subst hd1; exact perm1_det_lower_bound_E2 hrep
  · by_cases hd2 : d = 2
    · subst hd2; exact perm2_det_lower_bound_E2 hrep
    · exact perm_det_lower_bound_of_three_le (by omega) hrep

end PNP.Yabe15PermHessianInertiaTheorem
