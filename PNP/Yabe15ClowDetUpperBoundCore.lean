/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Yabe15BiPolyRankCore
import PNP.CaiChenLiCharNe2HessianCore

/-!
# Akihiro Yabe (2015), Bi-Polynomial Rank & Determinantal Upper Bound (Theorem 1.5)

This module formalizes Section 5 and Theorem 1.5 of Akihiro Yabe (2015),
"Bi-polynomial rank and determinantal complexity" (arXiv:1504.00151):

1. `lem5_1_shift_det_diagZeroPrefix`: for any `rep : AffineDetRep K p m` and any zero `x_0` of `p`,
   we have `1 <= m` and `shiftPoly x_0 p = det(A(X) + diagZeroPrefix K m r)` for some
   homogeneous linear polynomial matrix `A` and rank `r <= m - 1`.
2. Self-contained Mahajan-Vinay clow-sequence expansion (`IsClow`, `IsClowSeq`, `IsDisjointCycles`):
   `lem5_4_homog_det_n_sub_one_disjoint` matches the degree-`d` homogeneous part of
   `det(A + diagZeroPrefix K n (n - 1))` against disjoint cycle covers containing vertex `0`, and
   `lem5_5_mv_involution_cancel` cancels all non-disjoint clow sequences via an explicit length-parity
   flipping, edge-preserving involution (`Finset.sum_involution`, valid in every characteristic).
3. `prop5_2_bRank_n_sub_one` (with Yabe's `[YAB15-E5]` missing `D^(k-1)` factor repaired):
   for `1 <= k`, `bRank K k (pHom K A (2 * k) (n - 1)) <= n + 2 * (k - 1) * D ^ (k - 1)`.
4. `lem5_3_bRank_det_diagZeroPrefix`: row-wise reduction from `r = n - 1` down to `r = n - 2k + 1`
   and `k`-column Laplace expansion at `r = n - 2k` (`choose (2*k) k <= 2 ^ (2 * k - 1)`).
5. `thm1_5_brank_shift_le_det`: main Theorem 1.5 over every field `K`:
   `bRank K k (homogeneousComponent (2 * k) (shiftPoly x_0 p)) <= 2^(2*k-2) * (m + 2*(k-1)*D^(k-1))`.
-/

namespace PNP.Yabe15ClowDetUpperBoundCore

open PNP.Yabe15BiPolyRankCore
open PNP.CaiChenLiCharNe2HessianCore
open scoped BigOperators

/-! ## Section 1: Shifted Polynomials, Linear Polynomial Matrices & `pHom` -/

/-- Translate a polynomial `p` by `x_0 : sigma -> R`, sending `X_s` to `X_s + C (x_0 s)`. -/
noncomputable def shiftPoly {R : Type*} [CommRing R] {sigma : Type*}
    (x₀ : sigma → R) (p : MvPolynomial sigma R) : MvPolynomial sigma R :=
  MvPolynomial.aeval (fun s => MvPolynomial.X s + MvPolynomial.C (x₀ s)) p

/-- Evaluating `shiftPoly x_0 p` at `y` equals evaluating `p` at `fun s => y s + x_0 s`. -/
theorem shiftPoly_eval {R : Type*} [CommRing R] {sigma : Type*}
    (x₀ y : sigma → R) (p : MvPolynomial sigma R) :
    MvPolynomial.eval y (shiftPoly x₀ p) = MvPolynomial.eval (fun s => y s + x₀ s) p := by
  unfold shiftPoly
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

/-- Evaluating `shiftPoly x_0 p` at `0` recovers `MvPolynomial.eval x_0 p`. -/
theorem eval_zero_shiftPoly {R : Type*} [CommRing R] {sigma : Type*}
    (x₀ : sigma → R) (p : MvPolynomial sigma R) :
    MvPolynomial.eval 0 (shiftPoly x₀ p) = MvPolynomial.eval x₀ p := by
  rw [shiftPoly_eval]; simp

/-- Predicate asserting that every entry of `A` is homogeneous of total degree `1`. -/
def IsLinPolyMat (R : Type*) [CommRing R] {sigma : Type*} (n : ℕ)
    (A : Fin n → Fin n → MvPolynomial sigma R) : Prop :=
  ∀ i j : Fin n, (A i j).IsHomogeneous 1

/-- Determinant of `Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r`. -/
noncomputable def pDet (K : Type*) [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) (r : ℕ) : MvPolynomial sigma K :=
  Matrix.det (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r)

/-- Degree-`d` homogeneous component of `pDet K A r`. -/
noncomputable def pHom (K : Type*) [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) (d r : ℕ) : MvPolynomial sigma K :=
  MvPolynomial.homogeneousComponent d (pDet K A r)

/-- Principal minor obtained by deleting row and column `idx` from a square polynomial array `A`. -/
def minorLinMat {R : Type*} [CommRing R] {sigma : Type*} {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → MvPolynomial sigma R) (idx : Fin (m + 1)) :
    Fin m → Fin m → MvPolynomial sigma R :=
  fun u v => A (idx.succAbove u) (idx.succAbove v)

private theorem isLinPolyMat_minor {R : Type*} [CommRing R] {sigma : Type*} {m : ℕ}
    {A : Fin (m + 1) → Fin (m + 1) → MvPolynomial sigma R}
    (hA : IsLinPolyMat R (m + 1) A) (idx : Fin (m + 1)) :
    IsLinPolyMat R m (minorLinMat A idx) :=
  fun u v => hA (idx.succAbove u) (idx.succAbove v)

/-- Shifting variables produces an `AffineDetRep` of `shiftPoly x_0 p` whose constant matrix is
`rep.evalAt x_0`. -/
theorem shiftPoly_has_affineDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {p : MvPolynomial sigma R} {m : ℕ} (rep : AffineDetRep R p m) (x₀ : sigma → R) :
    ∃ rep' : AffineDetRep R (shiftPoly x₀ p) m, rep'.constPart = rep.evalAt x₀ := by
  refine ⟨{
    constPart := rep.evalAt x₀
    linPart := rep.linPart
    det_eq := by
      let g := MvPolynomial.aeval (R := R) (fun s => MvPolynomial.X s + MvPolynomial.C (x₀ s))
      have hdet :
          Matrix.det (Matrix.of fun i j =>
            MvPolynomial.C ((rep.evalAt x₀) i j) +
              ∑ s : sigma, MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s) =
          g (Matrix.det (Matrix.of fun i j =>
            MvPolynomial.C (rep.constPart i j) +
              ∑ s : sigma, MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s)) := by
        simp only [Matrix.det_apply, Units.smul_def, map_sum, map_zsmul, map_prod]
        refine Finset.sum_congr rfl fun π _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Matrix.of_apply, AffineDetRep.evalAt, g, map_add, map_sum, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, mul_add,
          Finset.sum_add_distrib, ← add_assoc, add_right_comm]
      rw [hdet, rep.det_eq]
      rfl
  }, rfl⟩

/-- `diagZeroPrefix` maps cleanly under `MvPolynomial.C`. -/
theorem diagZeroPrefix_map_C {K : Type*} [CommRing K] {sigma : Type*} (n r : ℕ) :
    (diagZeroPrefix K n r).map (MvPolynomial.C : K →+* MvPolynomial sigma K) =
      diagZeroPrefix (MvPolynomial sigma K) n r := by
  ext i j
  simp only [Matrix.map_apply, diagZeroPrefix, Matrix.of_apply]
  split_ifs <;> simp

/-- **Lemma 5.1 (`lem5_1_shift_det_diagZeroPrefix`):**
For any `rep : AffineDetRep K p m` over a field `K` and any zero `x_0` of `p`, we have `1 <= m`
and there exist `r <= m - 1` and a homogeneous linear polynomial matrix `A` such that
`shiftPoly x_0 p = pDet K A r`. -/
theorem lem5_1_shift_det_diagZeroPrefix {K : Type*} [Field K] {sigma : Type*} [Fintype sigma]
    {p : MvPolynomial sigma K} {m : ℕ} (rep : AffineDetRep K p m)
    (x₀ : sigma → K) (hzero : MvPolynomial.eval x₀ p = 0) :
    1 ≤ m ∧ ∃ (r : ℕ) (A : Fin m → Fin m → MvPolynomial sigma K),
      r ≤ m - 1 ∧ IsLinPolyMat K m A ∧ shiftPoly x₀ p = pDet K A r := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have hdet1 : (rep.evalAt x₀).det = 1 := Matrix.det_fin_zero
    rw [rep.det_evalAt, hzero] at hdet1
    exact zero_ne_one hdet1
  obtain ⟨rep1, hconst1⟩ := shiftPoly_has_affineDetRep rep x₀
  let Y : Matrix (Fin m) (Fin m) K := rep.evalAt x₀
  have hY_det : Y.det = 0 := by
    change (rep.evalAt x₀).det = 0
    rw [rep.det_evalAt, hzero]
  have hY_rank_lt : Y.rank < m := by
    have hle : Y.rank ≤ m := by simpa [Fintype.card_fin] using Matrix.rank_le_card_height Y
    refine Nat.lt_of_le_of_ne hle ?_
    intro hr_eq
    have hker : LinearMap.ker Y.mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hk0 : Module.finrank K (LinearMap.ker Y.mulVecLin) = 0 := by
        change Y.rank + _ = m at hrn; omega
      exact Submodule.finrank_eq_zero.mp hk0
    have hsurj : Function.Surjective Y.mulVecLin :=
      LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
    choose nCol hnCol using fun j : Fin m => hsurj (Pi.single j (1 : K))
    let N : Matrix (Fin m) (Fin m) K := Matrix.transpose (Matrix.of nCol)
    have hYN : Y * N = 1 := by
      ext i j
      have hcol := congrFun (hnCol j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        using hcol
    have hdet1 : Y.det * N.det = 1 := by rw [← Matrix.det_mul, hYN, Matrix.det_one]
    rw [hY_det, zero_mul] at hdet1
    exact zero_ne_one hdet1
  obtain ⟨S, T, hS, hT, hSYT⟩ := exists_invertible_mul_eq_diagZeroPrefix Y
  let i0 : Fin m := ⟨0, hm_pos⟩
  let u : K := (S.det * T.det)⁻¹
  let E : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i => if i = i0 then u else 1
  let S' : Matrix (Fin m) (Fin m) K := E * S
  have hdetE : E.det = u := by
    simp only [E, Matrix.det_diagonal]
    rw [Finset.prod_eq_single i0] <;> simp_all
  have hST' : S'.det * T.det = 1 := by
    have hS_ne : S.det ≠ 0 := hS.ne_zero
    have hT_ne : T.det ≠ 0 := hT.ne_zero
    dsimp [S']; rw [Matrix.det_mul, hdetE]; dsimp [u]; field_simp
  have hE_diag : E * diagZeroPrefix K m Y.rank = diagZeroPrefix K m Y.rank := by
    ext i j
    simp only [E, Matrix.diagonal_mul, diagZeroPrefix, Matrix.of_apply]
    split_ifs with hi _
    · exfalso; have hi0 : i.val = 0 := congrArg Fin.val hi; omega
    · ring
    · ring
    · ring
  have hS'YT : S' * Y * T = diagZeroPrefix K m Y.rank := by
    dsimp [S']
    rw [Matrix.mul_assoc (E * S) Y T, Matrix.mul_assoc E S (Y * T), ← Matrix.mul_assoc S Y T,
      hSYT, hE_diag]
  let rep2 : AffineDetRep K (shiftPoly x₀ p) m := rep1.mulLeftRight S' T hST'
  have hconst2 : rep2.constPart = diagZeroPrefix K m Y.rank := by
    dsimp [rep2, AffineDetRep.mulLeftRight]; rw [hconst1]; exact hS'YT
  let A : Fin m → Fin m → MvPolynomial sigma K :=
    fun i j => ∑ s : sigma, MvPolynomial.C (rep2.linPart (i, j) s) * MvPolynomial.X s
  have hA : IsLinPolyMat K m A := fun i j => by
    refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K 1) fun s _ => ?_
    rw [MvPolynomial.C_mul_X_eq_monomial]
    exact MvPolynomial.isHomogeneous_monomial (d := Finsupp.single s 1) _ (by simp)
  have hdet_eq : shiftPoly x₀ p = pDet K A Y.rank := by
    have heq := rep2.det_eq.symm
    rw [heq]
    unfold pDet
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, A, hconst2, diagZeroPrefix]
    rw [add_comm, apply_ite MvPolynomial.C, map_one, map_zero]
  exact ⟨hm_pos, Y.rank, A, Nat.le_pred_of_lt hY_rank_lt, hA, hdet_eq⟩

/-! ### Helper Lemmas on Homogeneous Components -/

private theorem neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have hpow : ∀ n : ℕ, (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 2) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow, one_mul]
  rw [hpow a, hpow b, h]

private theorem homogeneousComponent_mul_of_isHomogeneous {R : Type*} [CommRing R] {sigma : Type*}
    {d : ℕ} {f g : MvPolynomial sigma R} (hf : f.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent d (f * g) =
      MvPolynomial.C (MvPolynomial.constantCoeff g) * f := by
  classical
  have hg_sum : g = ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) := MvPolynomial.as_sum g
  conv_lhs => rw [hg_sum, Finset.mul_sum, map_sum]
  have hterm : ∀ m ∈ g.support,
      MvPolynomial.homogeneousComponent d (f * MvPolynomial.monomial m (g.coeff m)) =
        if m = 0 then MvPolynomial.C (g.coeff 0) * f else 0 := by
    intro m _
    have hhom : (f * MvPolynomial.monomial m (g.coeff m)).IsHomogeneous (d + m.degree) :=
      hf.mul (MvPolynomial.isHomogeneous_monomial (d := m) (g.coeff m) rfl)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    by_cases hm : m = 0
    · subst hm
      simp [MvPolynomial.monomial_zero', mul_comm]
    · have hmpos : 0 < m.degree := by
        by_contra h0
        have hdeg0 : m.degree = 0 := by omega
        apply hm
        ext s
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_cases hs : s ∈ m.support
        · have hle : m s ≤ ∑ x ∈ m.support, m x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
          change m.sum (fun _ k => k) = 0 at hdeg0
          rw [Finsupp.sum] at hdeg0
          omega
        · exact Finsupp.notMem_support_iff.mp hs
      have hdeg_ne0 : m.degree ≠ 0 := Nat.pos_iff_ne_zero.mp hmpos
      have hne : d ≠ d + m.degree := by omega
      simp [hm, hdeg_ne0]
  rw [Finset.sum_congr rfl hterm]
  by_cases h0 : (0 : sigma →₀ ℕ) ∈ g.support
  · rw [Finset.sum_eq_single 0]
    · simp [MvPolynomial.constantCoeff_eq]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd h0 h
  · have hcz : MvPolynomial.constantCoeff g = 0 := by
      rw [MvPolynomial.constantCoeff_eq]
      by_contra hc
      exact h0 (MvPolynomial.mem_support_iff.mpr hc)
    rw [← MvPolynomial.constantCoeff_eq g, hcz, map_zero, zero_mul]
    refine Finset.sum_eq_zero fun m hm => by
      have hm0 : m ≠ 0 := fun h => h0 (h ▸ hm)
      simp [hm0]

private theorem homogeneousComponent_lt_mul_eq_zero {R : Type*} [CommRing R] {sigma : Type*}
    {d m : ℕ} (hm : d < m) {f g : MvPolynomial sigma R} (hf : f.IsHomogeneous m) :
    MvPolynomial.homogeneousComponent d (f * g) = 0 := by
  have hg_sum : g = ∑ c ∈ g.support, MvPolynomial.monomial c (g.coeff c) := MvPolynomial.as_sum g
  conv_lhs => rw [hg_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hhom : (f * MvPolynomial.monomial c (g.coeff c)).IsHomogeneous (m + c.degree) :=
    hf.mul (MvPolynomial.isHomogeneous_monomial (d := c) (g.coeff c) rfl)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  have hne : d ≠ m + c.degree := by omega
  simp [hne]

private theorem isHomogeneous_finset_prod_of_one {R : Type*} [CommRing R] {sigma : Type*}
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial sigma R)
    (hf : ∀ i ∈ s, (f i).IsHomogeneous 1) :
    (∏ i ∈ s, f i).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MvPolynomial.isHomogeneous_one sigma R)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem isHomogeneous_list_prod_of_one {R : Type*} [CommRing R] {sigma : Type*}
    (l : List (MvPolynomial sigma R)) (hl : ∀ p ∈ l, p.IsHomogeneous 1) :
    l.prod.IsHomogeneous l.length := by
  induction l with
  | nil => simpa using (MvPolynomial.isHomogeneous_one sigma R)
  | cons a t ih =>
    rw [List.prod_cons, List.length_cons, add_comm]
    exact (hl a List.mem_cons_self).mul (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)))

/-- Whenever `n < d` or `r + d < n`, the degree-`d` component `pHom K A d r` is identically zero. -/
theorem pHom_eq_zero_of_out_of_range {K : Type*} [CommRing K] {sigma : Type*} {n d r : ℕ}
    {A : Fin n → Fin n → MvPolynomial sigma K} (hA : IsLinPolyMat K n A)
    (h : n < d ∨ r + d < n) :
    pHom K A d r = 0 := by
  classical
  unfold pHom pDet
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : K →+* MvPolynomial sigma K),
    MvPolynomial.homogeneousComponent_C_mul]
  suffices h0 : MvPolynomial.homogeneousComponent d
      (∏ i : Fin n, ((Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r).transpose) (π i) i) = 0 by
    rw [h0, mul_zero]
  simp only [Matrix.transpose_apply]
  rcases h with hnd | hrd
  · apply MvPolynomial.homogeneousComponent_eq_zero
    calc (∏ i : Fin n, (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r) i (π i)).totalDegree
        ≤ ∑ i : Fin n,
            ((Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r) i (π i)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i : Fin n, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (Matrix.of A i (π i)).totalDegree ≤ 1 := by
            change (A i (π i)).totalDegree ≤ 1
            by_cases hz : A i (π i) = 0
            · simp [hz]
            · rw [MvPolynomial.IsHomogeneous.totalDegree (hA i (π i)) hz]
          have h2 : (diagZeroPrefix (MvPolynomial sigma K) n r i (π i)).totalDegree ≤ 0 := by
            dsimp [diagZeroPrefix]; split_ifs
            · exact le_of_eq MvPolynomial.totalDegree_one
            · simp
          exact le_trans (MvPolynomial.totalDegree_add _ _) (by omega)
      _ = n := by simp
      _ < d := hnd
  · let lowRows : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < n - r
    have hsplit :
        ∏ i : Fin n, (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r) i (π i) =
        (∏ i ∈ lowRows, A i (π i)) *
        (∏ i ∈ Finset.univ \ lowRows,
          (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r) i (π i)) := by
      have hps := Finset.prod_sdiff (Finset.subset_univ lowRows)
        (f := fun i => (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n r) i (π i))
      rw [← hps, mul_comm]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
      have hlt : ¬ (n - r ≤ i.val) := Nat.not_le_of_lt (Finset.mem_filter.mp hi).2
      have hd : diagZeroPrefix (MvPolynomial sigma K) n r i (π i) = 0 := by
        dsimp only [diagZeroPrefix, Matrix.of_apply]; split_ifs with h
        · exact absurd h.2 hlt
        · rfl
      simp only [Matrix.add_apply, Matrix.of_apply, hd, add_zero]
    rw [hsplit]
    have hlow_hom : (∏ i ∈ lowRows, A i (π i)).IsHomogeneous lowRows.card :=
      isHomogeneous_finset_prod_of_one lowRows (fun i => A i (π i)) (fun i _ => hA i (π i))
    have hcard : d < lowRows.card := by
      let f_emb : Fin (n - r) ↪ Fin n :=
        ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub : Finset.univ.map f_emb ⊆ lowRows := by
        intro x hx; rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_fin] at hc; omega
    exact homogeneousComponent_lt_mul_eq_zero hcard hlow_hom

/-- Inductive step identity for `pDet`: removing the `1` at `(i, i)` adds a `1`-smaller minor. -/
theorem pDet_step_row {K : Type*} [CommRing K] {sigma : Type*} {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → MvPolynomial sigma K) (i : ℕ) (hi : i < m + 1) :
    pDet K A (m + 1 - i) =
      pDet K A (m + 1 - (i + 1)) + pDet K (minorLinMat A ⟨i, hi⟩) (m - i) := by
  classical
  let idx : Fin (m + 1) := ⟨i, hi⟩
  let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial sigma K) :=
    Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) (m + 1) (m + 1 - (i + 1))
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial sigma K) :=
    Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) (m + 1) (m + 1 - i)
  have hM₁ : M₁ = M₀.updateRow idx (M₀ idx + Pi.single idx 1) := by
    ext r c
    by_cases hr : r = idx
    · subst hr
      simp only [M₁, M₀, Matrix.updateRow_self, Pi.add_apply, Matrix.add_apply, Matrix.of_apply,
        diagZeroPrefix, Pi.single_apply, idx]
      by_cases hc : idx = c
      · subst hc
        have h1 : m + 1 - (m + 1 - i) ≤ i := by omega
        have h2 : ¬ (m + 1 - (m + 1 - (i + 1)) ≤ i) := by omega
        simp only [idx, h1, h2, and_true, and_false, ↓reduceIte, add_zero]
      · simp [idx, hc, Ne.symm hc]
    · simp only [M₁, M₀, Matrix.updateRow_ne hr, Matrix.add_apply, Matrix.of_apply, diagZeroPrefix]
      by_cases hrc : r = c
      · subst hrc
        have hrval : r.val ≠ i := fun h => hr (Fin.ext h)
        have hiff : (m + 1 - (m + 1 - i) ≤ r.val) ↔ (m + 1 - (m + 1 - (i + 1)) ≤ r.val) := by omega
        simp [hiff]
      · simp [hrc]
  have hdet_add : M₁.det = M₀.det + (M₀.updateRow idx (Pi.single idx 1)).det := by
    rw [hM₁, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  have hdet_minor :
      (M₀.updateRow idx (Pi.single idx 1)).det = pDet K (minorLinMat A idx) (m - i) := by
    rw [Matrix.det_succ_row (M₀.updateRow idx (Pi.single idx 1)) idx, Finset.sum_eq_single idx]
    · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      have hpow : (-1 : MvPolynomial sigma K) ^ (idx.val + idx.val) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hpow, one_mul]
      unfold pDet
      congr 1
      ext u v
      have hne : idx.succAbove u ≠ idx := Fin.succAbove_ne idx u
      simp only [Matrix.submatrix_apply, Matrix.updateRow_ne hne, M₀, Matrix.add_apply,
        Matrix.of_apply, minorLinMat, diagZeroPrefix]
      congr 1
      by_cases huv : u = v
      · subst huv
        have hval_iff :
            (m + 1 - (m + 1 - (i + 1)) ≤ (idx.succAbove u).val) ↔ (m - (m - i) ≤ u.val) := by
          by_cases hu : u.val < i
          · rw [Fin.succAbove_of_castSucc_lt idx u (Fin.lt_def.mpr hu)]; simp; omega
          · have hle_idx : idx ≤ u.castSucc := Fin.le_def.mpr (by simpa [idx] using Nat.le_of_not_lt hu)
            rw [Fin.succAbove_of_le_castSucc idx u hle_idx]
            simp only [Fin.val_succ]
            omega
        simp only [hval_iff]
      · have hne_uv : idx.succAbove u ≠ idx.succAbove v := fun h => huv (Fin.succAbove_right_injective h)
        simp [huv, hne_uv]
    · intro j _ hj; simp [Matrix.updateRow_self, hj]
    · intro h; exact absurd (Finset.mem_univ idx) h
  change M₁.det = M₀.det + pDet K (minorLinMat A idx) (m - i)
  rw [hdet_add, hdet_minor]

/-- At `r = n - 2k`, `pHom K A (2 * k) (n - 2 * k)` equals the leading `2k x 2k` determinant of `A`. -/
theorem pHom_eq_det_leading_two_mul {K : Type*} [CommRing K] {sigma : Type*} {n k : ℕ}
    (hk : 2 * k ≤ n) {A : Fin n → Fin n → MvPolynomial sigma K} (hA : IsLinPolyMat K n A) :
    pHom K A (2 * k) (n - 2 * k) =
      Matrix.det (Matrix.of fun i j : Fin (2 * k) =>
        A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
  classical
  unfold pHom pDet
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  let topRows : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < 2 * k
  let embTop : Fin (2 * k) ↪ Fin n :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have htop_eq : topRows = Finset.univ.map embTop := by
    ext x
    simp only [topRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embTop]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
  have hcard_top : topRows.card = 2 * k := by rw [htop_eq, Finset.card_map, Finset.card_fin]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      MvPolynomial.homogeneousComponent (2 * k)
        (π.sign • ∏ i : Fin n,
          ((Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 2 * k)).transpose) (π i) i) =
      if ∀ i : Fin n, 2 * k ≤ i.val → π i = i then
        π.sign • ∏ i ∈ topRows, A i (π i)
      else 0 := by
    intro π
    simp only [Matrix.transpose_apply]
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : K →+* MvPolynomial sigma K),
      MvPolynomial.homogeneousComponent_C_mul]
    have hsplit :
        ∏ i : Fin n, (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 2 * k)) i (π i) =
        (∏ i ∈ topRows, A i (π i)) *
        (∏ i ∈ Finset.univ \ topRows,
          (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 2 * k)) i (π i)) := by
      have hps := Finset.prod_sdiff (Finset.subset_univ topRows)
        (f := fun i => (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 2 * k)) i (π i))
      rw [← hps, mul_comm]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
      have hlt : i.val < 2 * k := (Finset.mem_filter.mp hi).2
      have hlt' : ¬ (n - (n - 2 * k) ≤ i.val) := by omega
      have hd : diagZeroPrefix (MvPolynomial sigma K) n (n - 2 * k) i (π i) = 0 := by
        dsimp only [diagZeroPrefix, Matrix.of_apply]; split_ifs with h
        · exact absurd h.2 hlt'
        · rfl
      simp only [Matrix.add_apply, Matrix.of_apply, hd, add_zero]
    rw [hsplit]
    have htop_hom : (∏ i ∈ topRows, A i (π i)).IsHomogeneous (2 * k) := by
      rw [← hcard_top]
      exact isHomogeneous_finset_prod_of_one topRows (fun i => A i (π i)) (fun i _ => hA i (π i))
    rw [homogeneousComponent_mul_of_isHomogeneous htop_hom]
    have hconst :
        MvPolynomial.constantCoeff
          (∏ i ∈ Finset.univ \ topRows,
            (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 2 * k)) i (π i)) =
        if ∀ i : Fin n, 2 * k ≤ i.val → π i = i then (1 : K) else 0 := by
      rw [map_prod]
      have hc_term : ∀ i ∈ Finset.univ \ topRows,
          MvPolynomial.constantCoeff
            ((Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 2 * k)) i (π i)) =
          if π i = i then (1 : K) else 0 := fun i hi => by
        have hge : 2 * k ≤ i.val := by simpa [topRows] using (Finset.mem_sdiff.mp hi).2
        have hle : n - (n - 2 * k) ≤ i.val := by omega
        have hA0 : MvPolynomial.constantCoeff (A i (π i)) = 0 := by
          rw [MvPolynomial.constantCoeff_eq]
          exact MvPolynomial.IsHomogeneous.coeff_eq_zero (hA i (π i)) (by simp)
        simp only [Matrix.add_apply, Matrix.of_apply, map_add, hA0, zero_add, diagZeroPrefix, hle,
          and_true, eq_comm]
        split_ifs <;> simp
      rw [Finset.prod_congr rfl hc_term]
      split_ifs with hfix
      · exact Finset.prod_eq_one fun i hi => by
          have hge : 2 * k ≤ i.val := by simpa [topRows] using (Finset.mem_sdiff.mp hi).2
          simp [hfix i hge]
      · push Not at hfix; rcases hfix with ⟨i0, hi0, hne⟩
        exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i0, by simp [topRows, hi0]⟩)
          (by simp [hne])
    rw [hconst]
    split_ifs with hfix
    · simp [Units.smul_def, zsmul_eq_mul]
    · simp
  rw [Finset.sum_congr rfl (fun π _ => hterm π),
    ← Finset.sum_filter (fun π : Equiv.Perm (Fin n) => ∀ i : Fin n, 2 * k ≤ i.val → π i = i),
    ← Matrix.det_transpose, Matrix.det_apply]
  let equivTop : Fin (2 * k) ≃ {i : Fin n // i.val < 2 * k} :=
    { toFun := fun i => ⟨⟨i.val, by omega⟩, i.isLt⟩
      invFun := fun i => ⟨i.1.val, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  refine Finset.sum_bij (fun τ _ => τ.extendDomain equivTop) ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi =>
      Equiv.Perm.extendDomain_apply_not_subtype τ equivTop (not_lt_of_ge hi)⟩
  · intro τ₁ _ τ₂ _ hτ
    ext i
    have h1 := congrFun (congrArg DFunLike.coe hτ) (equivTop i).1
    rw [Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image] at h1
    exact Fin.ext_iff.mp (equivTop.injective (Subtype.ext (Fin.ext (congrArg Fin.val h1))))
  · intro π hπ
    have hfix : ∀ i : Fin n, 2 * k ≤ i.val → π i = i := (Finset.mem_filter.mp hπ).2
    have hlt : ∀ i : Fin n, i.val < 2 * k → (π i).val < 2 * k := fun i hi => by
      by_contra hge
      have heq := hfix (π i) (not_lt.mp hge)
      have := π.injective heq.symm
      omega
    let τ : Equiv.Perm (Fin (2 * k)) :=
      { toFun := fun i => ⟨(π ⟨i.val, by omega⟩).val, hlt ⟨i.val, by omega⟩ i.isLt⟩
        invFun := fun i => ⟨(π⁻¹ ⟨i.val, by omega⟩).val, by
          by_contra hge
          have heq := hfix (π⁻¹ ⟨i.val, by omega⟩) (not_lt.mp hge)
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at heq
          have hv := congrArg Fin.val heq; simp only at hv; omega⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i.val < 2 * k
    · have hi_eq : (equivTop ⟨i.val, hi⟩).1 = i := rfl
      conv_lhs => rw [← hi_eq]
      rw [Equiv.Perm.extendDomain_apply_image]; rfl
    · rw [Equiv.Perm.extendDomain_apply_not_subtype τ equivTop hi]
      exact congrArg Fin.val (hfix i (not_lt.mp hi)).symm
  · intro τ _
    rw [Equiv.Perm.sign_extendDomain, htop_eq, Finset.prod_map]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    change A (equivTop i).1 (equivTop (τ i)).1 =
      A (equivTop i).1 ((τ.extendDomain equivTop) (equivTop i).1)
    rw [Equiv.Perm.extendDomain_apply_image]

/-! ## Section 2: Clow Sequences, Path/Cycle Edges & `clowSeqZeroFinset` -/

/-- Exact-length lists drawn from a finite set `s`. -/
def exactLenLists {α : Type*} [DecidableEq α] (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => s.biUnion fun a => (exactLenLists s k).image fun l => a :: l

/-- Membership characterization for `exactLenLists`. -/
theorem mem_exactLenLists {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ} {l : List α} :
    l ∈ exactLenLists s k ↔ (∀ x ∈ l, x ∈ s) ∧ l.length = k := by
  induction k generalizing l with
  | zero =>
    simp only [exactLenLists, Finset.mem_singleton]
    exact ⟨fun h => h ▸ ⟨fun _ hx => by simp at hx, rfl⟩,
      fun ⟨_, hl⟩ => List.length_eq_zero_iff.mp hl⟩
  | succ k ih =>
    simp only [exactLenLists, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      rcases ih.mp ht with ⟨ht_mem, ht_len⟩
      exact ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha) (ht_mem x), by simp [ht_len]⟩
    · rintro ⟨hl_mem, hl_len⟩
      cases l with
      | nil => simp at hl_len
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq] at hl_len
        exact ⟨a, hl_mem a List.mem_cons_self, t,
          ih.mpr ⟨fun x hx => hl_mem x (List.mem_cons_of_mem a hx), hl_len⟩, rfl⟩

/-- Directed adjacent pairs along an open path `[v_0, v_1, ..., v_m]`. -/
def pathEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pathEdges (b :: rest)

private theorem pathEdges_append_middle {α : Type*} (pre : List α) (x : α) (post : List α) :
    pathEdges (pre ++ x :: post) = pathEdges (pre ++ [x]) ++ pathEdges (x :: post) := by
  induction pre with
  | nil => simp [pathEdges]
  | cons a pre ih =>
    cases pre with
    | nil => simp [pathEdges]
    | cons b pre' =>
      simp only [List.cons_append] at ih ⊢
      rw [pathEdges, pathEdges, ih, List.cons_append]

private theorem length_pathEdges {α : Type*} (l : List α) :
    (pathEdges l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' => simp only [pathEdges, List.length_cons] at ih ⊢; omega

/-- Polynomial product along the open path edges `pathEdges l`. -/
noncomputable def pathPoly (K : Type*) [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) (l : List (Fin n)) : MvPolynomial sigma K :=
  ((pathEdges l).map fun e => A e.1 e.2).prod

private theorem pathPoly_isHomogeneous {K : Type*} [CommRing K] {sigma : Type*} {n : ℕ}
    {A : Fin n → Fin n → MvPolynomial sigma K} (hA : IsLinPolyMat K n A) (l : List (Fin n)) :
    (pathPoly K A l).IsHomogeneous (l.length - 1) := by
  unfold pathPoly
  have hlen : ((pathEdges l).map fun e => A e.1 e.2).length = l.length - 1 := by
    rw [List.length_map, length_pathEdges]
  rw [← hlen]
  refine isHomogeneous_list_prod_of_one _ fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
  exact hA e.1 e.2

/-- Directed cycle edges of a clow `[v_0, v_1, ..., v_{l-1}]`. -/
def clowEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: rest => pathEdges (a :: rest ++ [a])

/-- Length of `clowEdges c` equals `c.length`. -/
theorem length_clowEdges {α : Type*} (c : List α) : (clowEdges c).length = c.length := by
  cases c with
  | nil => rfl
  | cons a rest => simp [clowEdges, length_pathEdges]

/-- Edge preservation under splitting a repeating vertex out of a clow. -/
theorem clowEdges_splice_perm {α : Type*} (pre : List α) (x : α) (mid post : List α) :
    (clowEdges (pre ++ (x :: mid) ++ (x :: post))).Perm
      (clowEdges (pre ++ x :: post) ++ clowEdges (x :: mid)) := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, clowEdges]
    have h1 : x :: (mid ++ x :: post ++ [x]) = (x :: mid) ++ x :: (post ++ [x]) := by
      simp [List.append_assoc]
    rw [h1, pathEdges_append_middle (x :: mid) x (post ++ [x])]
    have hloop : pathEdges ((x :: mid) ++ [x]) = pathEdges (x :: mid ++ [x]) := by simp
    rw [hloop]
    exact List.perm_append_comm
  | cons a pre' =>
    simp only [List.cons_append, List.append_assoc, clowEdges]
    have h1 : a :: (pre' ++ x :: (mid ++ x :: (post ++ [a]))) =
        (a :: pre') ++ x :: (mid ++ x :: (post ++ [a])) := rfl
    have h2 : a :: (pre' ++ x :: (post ++ [a])) =
        (a :: pre') ++ x :: (post ++ [a]) := rfl
    conv_lhs => rw [h1, pathEdges_append_middle (a :: pre') x (mid ++ x :: (post ++ [a]))]
    conv_rhs => rw [h2, pathEdges_append_middle (a :: pre') x (post ++ [a])]
    have hmid : x :: (mid ++ x :: (post ++ [a])) = (x :: mid) ++ x :: (post ++ [a]) := rfl
    rw [hmid, pathEdges_append_middle (x :: mid) x (post ++ [a])]
    have hcyc : pathEdges ((x :: mid) ++ [x]) = pathEdges (x :: (mid ++ [x])) := rfl
    rw [hcyc]
    have hp1 : (pathEdges (x :: (mid ++ [x])) ++ pathEdges (x :: (post ++ [a]))).Perm
        (pathEdges (x :: (post ++ [a])) ++ pathEdges (x :: (mid ++ [x]))) :=
      List.perm_append_comm
    have ha_lhs : pathEdges ((a :: pre') ++ [x]) = pathEdges (a :: (pre' ++ [x])) := rfl
    rw [ha_lhs, List.append_assoc (pathEdges (a :: (pre' ++ [x])))]
    exact List.Perm.append_left (pathEdges (a :: (pre' ++ [x]))) hp1

/-- Edge invariance under cyclic rotation `A ++ B` to `B ++ A`. -/
theorem clowEdges_append_comm_perm {α : Type*} (A B : List α) :
    (clowEdges (A ++ B)).Perm (clowEdges (B ++ A)) := by
  cases A with
  | nil => simp
  | cons a A' =>
    cases B with
    | nil => simp
    | cons b B' =>
      simp only [List.cons_append, clowEdges]
      have h1 : a :: (A' ++ b :: B' ++ [a]) = (a :: A') ++ b :: (B' ++ [a]) := by
        simp [List.append_assoc]
      have h2 : b :: (B' ++ a :: A' ++ [b]) = (b :: B') ++ a :: (A' ++ [b]) := by
        simp [List.append_assoc]
      rw [h1, h2, pathEdges_append_middle (a :: A') b (B' ++ [a]),
        pathEdges_append_middle (b :: B') a (A' ++ [b])]
      have ha : pathEdges ((a :: A') ++ [b]) = pathEdges (a :: A' ++ [b]) := by simp
      have hb : pathEdges ((b :: B') ++ [a]) = pathEdges (b :: B' ++ [a]) := by simp
      rw [ha, hb]
      exact List.perm_append_comm

/-- Valid clow predicate: nonempty list whose first vertex is strictly smaller than every tail
element. -/
def IsClow {n : ℕ} : List (Fin n) → Prop
  | [] => False
  | v₀ :: tl => ∀ v ∈ tl, v₀ < v

instance {n : ℕ} : DecidablePred (IsClow (n := n))
  | [] => isFalse (by simp [IsClow])
  | v₀ :: tl => decidable_of_iff (∀ v ∈ tl, v₀ < v) (by rfl)

/-- Strict head order between nonempty vertex lists. -/
def headLt {n : ℕ} : List (Fin n) → List (Fin n) → Prop
  | v₁ :: _, v₂ :: _ => v₁ < v₂
  | _, _ => False

instance {n : ℕ} : DecidableRel (headLt (n := n))
  | [], _ => isFalse (by simp [headLt])
  | _ :: _, [] => isFalse (by simp [headLt])
  | v₁ :: _, v₂ :: _ => decidable_of_iff (v₁ < v₂) (by rfl)

/-- A valid clow sequence has valid clows with strictly increasing heads. -/
def IsClowSeq {n : ℕ} (C : List (List (Fin n))) : Prop :=
  (∀ c ∈ C, IsClow c) ∧ C.Pairwise headLt

instance {n : ℕ} : DecidablePred (IsClowSeq (n := n)) :=
  fun C => by unfold IsClowSeq; exact inferInstance

/-- Disjoint simple cycle cover predicate: every clow is duplicate-free and pairwise disjoint. -/
def IsDisjointCycles {n : ℕ} (C : List (List (Fin n))) : Prop :=
  (∀ c ∈ C, c.Nodup) ∧ C.Pairwise List.Disjoint

instance {n : ℕ} : DecidablePred (IsDisjointCycles (n := n)) :=
  fun C => decidable_of_iff
    ((∀ c ∈ C, c.Nodup) ∧ C.Pairwise (fun c₁ c₂ => ∀ x ∈ c₁, x ∉ c₂)) (by rfl)

private theorem isDisjointCycles_cons {n : ℕ} {c : List (Fin n)} {C : List (List (Fin n))} :
    IsDisjointCycles (c :: C) ↔ c.Nodup ∧ (∀ c' ∈ C, List.Disjoint c c') ∧ IsDisjointCycles C := by
  simp only [IsDisjointCycles, List.forall_mem_cons, List.pairwise_cons]; tauto

private theorem isDisjointCycles_nodup_flatten {n : ℕ} {C : List (List (Fin n))}
    (h : IsDisjointCycles C) : C.flatten.Nodup :=
  List.nodup_flatten.mpr ⟨h.1, h.2⟩

/-- Polynomial weight of a single clow `c`. -/
noncomputable def clowPoly (K : Type*) [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) (c : List (Fin n)) : MvPolynomial sigma K :=
  ((clowEdges c).map fun e => A e.1 e.2).prod

/-- Polynomial weight of a clow sequence `C`. -/
noncomputable def clowSeqPoly (K : Type*) [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) (C : List (List (Fin n))) : MvPolynomial sigma K :=
  (C.map (clowPoly K A)).prod

private theorem clowPoly_isHomogeneous {K : Type*} [CommRing K] {sigma : Type*} {n : ℕ}
    {A : Fin n → Fin n → MvPolynomial sigma K} (hA : IsLinPolyMat K n A) (c : List (Fin n)) :
    (clowPoly K A c).IsHomogeneous c.length := by
  unfold clowPoly
  have hlen : ((clowEdges c).map fun e => A e.1 e.2).length = c.length := by
    rw [List.length_map, length_clowEdges]
  rw [← hlen]
  refine isHomogeneous_list_prod_of_one _ fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
  exact hA e.1 e.2

private theorem clowSeqPoly_isHomogeneous {K : Type*} [CommRing K] {sigma : Type*} {n : ℕ}
    {A : Fin n → Fin n → MvPolynomial sigma K} (hA : IsLinPolyMat K n A)
    (C : List (List (Fin n))) :
    (clowSeqPoly K A C).IsHomogeneous (C.map List.length).sum := by
  induction C with
  | nil => simpa [clowSeqPoly] using (MvPolynomial.isHomogeneous_one sigma K)
  | cons c C ih =>
    simp only [clowSeqPoly, List.map_cons, List.prod_cons, List.sum_cons]
    exact (clowPoly_isHomogeneous hA c).mul ih

private theorem clowSeqPoly_eq_flatten_prod {K : Type*} [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) (C : List (List (Fin n))) :
    clowSeqPoly K A C = (((C.map clowEdges).flatten).map fun e => A e.1 e.2).prod := by
  induction C with
  | nil => simp [clowSeqPoly]
  | cons c C ih =>
    simp only [clowSeqPoly, List.map_cons, List.prod_cons, List.flatten_cons, List.map_append,
      List.prod_append] at ih ⊢
    rw [← ih, clowPoly]

private theorem clowSeqPoly_perm_edges {K : Type*} [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) {C₁ C₂ : List (List (Fin n))}
    (hperm : (C₁.map clowEdges).flatten.Perm (C₂.map clowEdges).flatten) :
    clowSeqPoly K A C₁ = clowSeqPoly K A C₂ := by
  rw [clowSeqPoly_eq_flatten_prod, clowSeqPoly_eq_flatten_prod]
  exact (hperm.map fun e => A e.1 e.2).prod_eq

/-- Finite set of all nonempty vertex lists in `Fin n` of length at most `d`. -/
def clowUpToFinset (n d : ℕ) : Finset (List (Fin n)) :=
  (Finset.Icc 1 d).biUnion fun l => exactLenLists Finset.univ l

private theorem mem_clowUpToFinset {n d : ℕ} {c : List (Fin n)} :
    c ∈ clowUpToFinset n d ↔ 1 ≤ c.length ∧ c.length ≤ d := by
  simp only [clowUpToFinset, Finset.mem_biUnion, Finset.mem_Icc, mem_exactLenLists]
  exact ⟨fun ⟨_, ⟨hl1, hld⟩, _, hlen⟩ => hlen ▸ ⟨hl1, hld⟩,
    fun ⟨hc1, hcd⟩ => ⟨c.length, ⟨hc1, hcd⟩, fun _ _ => Finset.mem_univ _, rfl⟩⟩

/-- Finite set of all clow sequences `C` of total edge length `d`. -/
def clowSeqFinset (n d : ℕ) : Finset (List (List (Fin n))) :=
  ((Finset.range (d + 1)).biUnion fun q => exactLenLists (clowUpToFinset n d) q).filter
    fun C => IsClowSeq C ∧ (C.map List.length).sum = d

/-- Membership characterization for `clowSeqFinset n d`. -/
theorem mem_clowSeqFinset {n d : ℕ} {C : List (List (Fin n))} :
    C ∈ clowSeqFinset n d ↔ IsClowSeq C ∧ (C.map List.length).sum = d := by
  simp only [clowSeqFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_exactLenLists]
  refine ⟨fun h => h.2, fun ⟨hC, hsum⟩ => ⟨⟨C.length, ?_, fun c hc => ?_, rfl⟩, hC, hsum⟩⟩
  · have hlen_le : C.length ≤ (C.map List.length).sum := by
      have h1 : ∀ c ∈ C, 1 ≤ c.length := fun c hc => by
        have hcl := hC.1 c hc
        cases c with | nil => simp [IsClow] at hcl | cons _ _ => simp
      have haux : ∀ L : List (List (Fin n)), (∀ c ∈ L, 1 ≤ c.length) → L.length ≤ (L.map List.length).sum :=
        fun L hL => by
          induction L with
          | nil => simp
          | cons a t ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have ha1 := hL a List.mem_cons_self
            have iht := ih (fun c hc => hL c (List.mem_cons_of_mem a hc))
            omega
      exact haux C h1
    omega
  · rw [mem_clowUpToFinset]
    refine ⟨?_, ?_⟩
    · have hcl := hC.1 c hc; cases c with | nil => simp [IsClow] at hcl | cons _ _ => simp
    · calc c.length ≤ (C.map List.length).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) c.length (List.mem_map_of_mem hc)
        _ = d := hsum

/-- Finite set `C_{n, d, 0}` of clow sequences of total length `d` containing vertex `0`. -/
def clowSeqZeroFinset (n d : ℕ) : Finset (List (List (Fin n))) :=
  (clowSeqFinset n d).filter fun C => ∃ c ∈ C, ∃ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ c

/-- Finite set of clow sequences of total length `d` whose vertices are all strictly positive. -/
def clowSeqPosFinset (n d : ℕ) : Finset (List (List (Fin n))) :=
  (clowSeqFinset n d).filter fun C => ∀ c ∈ C, ∀ v ∈ c, 0 < v.val

/-- Decomposition of any member of `clowSeqZeroFinset n d` by its first clow starting at `0`. -/
theorem clowSeqZero_eq_head_zero_cons {n d : ℕ} {hn : 0 < n}
    {C : List (List (Fin n))} (hmem : C ∈ clowSeqZeroFinset n d) :
    ∃ (tl₀ : List (Fin n)) (C' : List (List (Fin n))),
      C = (⟨0, hn⟩ :: tl₀) :: C' ∧
      (∀ v ∈ tl₀, 0 < v.val) ∧
      C' ∈ clowSeqPosFinset n (d - (tl₀.length + 1)) ∧
      tl₀.length + 1 ≤ d := by
  simp only [clowSeqZeroFinset, Finset.mem_filter, mem_clowSeqFinset] at hmem
  rcases hmem with ⟨⟨hC, hsum⟩, c₀, hc₀, _, h0mem⟩
  cases C with
  | nil => simp at hc₀
  | cons a C' =>
    have ha_clow := hC.1 a List.mem_cons_self
    cases a with
    | nil => simp [IsClow] at ha_clow
    | cons v₀ tl₀ =>
      have hv0 : v₀ = ⟨0, hn⟩ := by
        rcases List.mem_cons.mp hc₀ with rfl | hc₀'
        · rcases List.mem_cons.mp h0mem with rfl | htl
          · rfl
          · exact absurd (Fin.lt_def.mp (ha_clow ⟨0, hn⟩ htl)) (Nat.not_lt_zero _)
        · have hpair := (List.pairwise_cons.mp hC.2).1 c₀ hc₀'
          have hc₀_clow := hC.1 c₀ (List.mem_cons_of_mem _ hc₀')
          cases c₀ with
          | nil => simp [IsClow] at hc₀_clow
          | cons u₀ utl =>
            have hlt1 : v₀ < u₀ := hpair
            have hle : u₀ ≤ ⟨0, hn⟩ := by
              rcases List.mem_cons.mp h0mem with rfl | hutl
              · exact le_rfl
              · exact le_of_lt (hc₀_clow ⟨0, hn⟩ hutl)
            exact absurd (Fin.lt_def.mp (lt_of_lt_of_le hlt1 hle)) (Nat.not_lt_zero _)
      subst hv0
      refine ⟨tl₀, C', rfl, fun v hv => ha_clow v hv, ?_, ?_⟩
      · simp only [clowSeqPosFinset, Finset.mem_filter, mem_clowSeqFinset]
        have hC' : IsClowSeq C' :=
          ⟨fun c hc => hC.1 c (List.mem_cons_of_mem _ hc), (List.pairwise_cons.mp hC.2).2⟩
        have hsum' : (C'.map List.length).sum = d - (tl₀.length + 1) := by
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum; omega
        refine ⟨⟨hC', hsum'⟩, fun c hc v hv => ?_⟩
        have hpair := (List.pairwise_cons.mp hC.2).1 c hc
        have hc_clow := hC.1 c (List.mem_cons_of_mem _ hc)
        cases c with
        | nil => simp [IsClow] at hc_clow
        | cons u utl =>
          have h0u : (⟨0, hn⟩ : Fin n) < u := hpair
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact h0u
          · exact lt_trans h0u (hc_clow v hv')
      · simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum; omega

/-! ## Section 3: Disjoint Cycle Cover Bijection & Sign Identity (Lemma 5.4) -/

/-- Single-cycle permutation `[a, b, ...]` sending each vertex to the next cyclically and fixing all
other elements of `Fin n`. -/
def cycPerm {n : ℕ} : List (Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | [_] => 1
  | a :: b :: rest => Equiv.swap a b * cycPerm (b :: rest)

private theorem cycPerm_apply_notMem {n : ℕ} (c : List (Fin n)) {x : Fin n} (hx : x ∉ c) :
    cycPerm c x = x := by
  induction c with
  | nil => simp [cycPerm]
  | cons a rest ih =>
    cases rest with
    | nil => simp [cycPerm]
    | cons b rest' =>
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have hx_rest : x ∉ b :: rest' := fun h => hx (List.mem_cons_of_mem a h)
      have hxb : x ≠ b := fun h => hx_rest (h ▸ List.mem_cons_self)
      simp only [cycPerm, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih hx_rest, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem cycPerm_mem_mem {n : ℕ} {c : List (Fin n)} {x : Fin n} (hx : x ∈ c) :
    cycPerm c x ∈ c := by
  induction c with
  | nil => simp at hx
  | cons a rest ih =>
    cases rest with
    | nil => rw [List.mem_singleton.mp hx]; simp [cycPerm]
    | cons b rest' =>
      simp only [cycPerm, Equiv.Perm.coe_mul, Function.comp_apply]
      have hinner : cycPerm (b :: rest') x ∈ a :: b :: rest' := by
        by_cases hxb : x ∈ b :: rest'
        · exact List.mem_cons_of_mem a (ih hxb)
        · rw [cycPerm_apply_notMem (b :: rest') hxb]; exact hx
      by_cases h1 : cycPerm (b :: rest') x = a
      · rw [h1, Equiv.swap_apply_left]; exact List.mem_cons_of_mem a List.mem_cons_self
      · by_cases h2 : cycPerm (b :: rest') x = b
        · rw [h2, Equiv.swap_apply_right]; exact List.mem_cons_self
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hinner

private theorem cycPerm_sign {n : ℕ} {c : List (Fin n)} (hnodup : c.Nodup) :
    (Equiv.Perm.sign (cycPerm c) : ℤ) = (-1 : ℤ) ^ (c.length - 1) := by
  induction c with
  | nil => simp [cycPerm]
  | cons a rest ih =>
    cases rest with
    | nil => simp [cycPerm]
    | cons b rest' =>
      have hnodup' : (b :: rest').Nodup := (List.nodup_cons.mp hnodup).2
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self)
      simp only [cycPerm, map_mul, Units.val_mul, ih hnodup', Equiv.Perm.sign_swap hab,
        Units.val_neg, Units.val_one, List.length_cons, Nat.add_sub_cancel, pow_succ]
      ring

private theorem pathEdges_map_swap_last {n : ℕ} (a b h : Fin n) (tl : List (Fin n))
    (ha : a ∉ h :: tl) (hb : b ∉ tl) :
    pathEdges (h :: tl ++ [a]) =
      (pathEdges (h :: tl ++ [b])).map (fun e => (e.1, Equiv.swap a b e.2)) := by
  induction tl generalizing h with
  | nil => simp [pathEdges, Equiv.swap_apply_right]
  | cons c tl' ih =>
    have hac : a ≠ c := fun h' => ha (List.mem_cons_of_mem h (h' ▸ List.mem_cons_self))
    have hbc : b ≠ c := fun h' => hb (h' ▸ List.mem_cons_self)
    have ha' : a ∉ c :: tl' := fun h' => ha (List.mem_cons_of_mem h h')
    have hb' : b ∉ tl' := fun h' => hb (List.mem_cons_of_mem c h')
    simp only [List.cons_append, pathEdges, List.map_cons,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    congr 1; exact ih c ha' hb'

private theorem clowEdges_eq_map_cycPerm {n : ℕ} {c : List (Fin n)} (hnodup : c.Nodup) :
    clowEdges c = c.map (fun u => (u, cycPerm c u)) := by
  induction c with
  | nil => simp [clowEdges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [clowEdges, pathEdges, cycPerm]
    | cons b rest' =>
      have ha_not : a ∉ b :: rest' := (List.nodup_cons.mp hnodup).1
      have hnodup' : (b :: rest').Nodup := (List.nodup_cons.mp hnodup).2
      have hb_not : b ∉ rest' := (List.nodup_cons.mp hnodup').1
      have ha_cyc : cycPerm (b :: rest') a = a := cycPerm_apply_notMem _ ha_not
      simp only [clowEdges, List.cons_append, pathEdges, List.map_cons, cycPerm,
        Equiv.Perm.coe_mul, Function.comp_apply, ha_cyc, Equiv.swap_apply_left]
      congr 1
      have ih' := ih hnodup'
      simp only [clowEdges] at ih'
      have hsub := pathEdges_map_swap_last a b b rest' ha_not hb_not
      have hb1 : b :: (rest' ++ [a]) = b :: rest' ++ [a] := rfl
      rw [hb1, hsub, ih', List.map_map]
      rfl

/-- Product of single-cycle permutations for a clow sequence `C`. -/
def disjointCycPerm {n : ℕ} : List (List (Fin n)) → Equiv.Perm (Fin n)
  | [] => 1
  | c :: rest => cycPerm c * disjointCycPerm rest

private theorem disjointCycPerm_apply_notMem {n : ℕ} {C : List (List (Fin n))} {x : Fin n}
    (hx : x ∉ C.flatten) : disjointCycPerm C x = x := by
  induction C with
  | nil => simp [disjointCycPerm]
  | cons c rest ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at hx
    simp only [disjointCycPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [ih hx.2, cycPerm_apply_notMem c hx.1]

private theorem disjointCycPerm_apply_mem {n : ℕ} {C : List (List (Fin n))}
    (hdisj : IsDisjointCycles C) {c : List (Fin n)} (hc : c ∈ C) {x : Fin n} (hx : x ∈ c) :
    disjointCycPerm C x = cycPerm c x := by
  induction C with
  | nil => simp at hc
  | cons c₀ rest ih =>
    rcases isDisjointCycles_cons.mp hdisj with ⟨hc₀_nd, hdisj_c₀, hdisj_rest⟩
    simp only [disjointCycPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    rcases List.mem_cons.mp hc with rfl | hc_rest
    · have hx_rest : x ∉ rest.flatten := fun hxf => by
        rcases List.mem_flatten.mp hxf with ⟨c', hc', hxc'⟩
        exact hdisj_c₀ c' hc' hx hxc'
      rw [disjointCycPerm_apply_notMem hx_rest]
    · have hy_mem : disjointCycPerm rest x ∈ rest.flatten := by
        rw [ih hdisj_rest hc_rest]
        exact List.mem_flatten.mpr ⟨c, hc_rest, cycPerm_mem_mem hx⟩
      have hy_not_c₀ : disjointCycPerm rest x ∉ c₀ := fun hyc₀ => by
        rcases List.mem_flatten.mp hy_mem with ⟨c', hc', hyc'⟩
        exact hdisj_c₀ c' hc' hyc₀ hyc'
      rw [cycPerm_apply_notMem c₀ hy_not_c₀, ih hdisj_rest hc_rest]

private theorem disjointCycPerm_sign {n : ℕ} {C : List (List (Fin n))}
    (hC : IsClowSeq C) (hdisj : IsDisjointCycles C) :
    (Equiv.Perm.sign (disjointCycPerm C) : ℤ) =
      (-1 : ℤ) ^ ((C.map List.length).sum + C.length) := by
  induction C with
  | nil => simp [disjointCycPerm]
  | cons c rest ih =>
    rcases isDisjointCycles_cons.mp hdisj with ⟨hc_nd, _, hdisj_rest⟩
    have hrest : IsClowSeq rest :=
      ⟨fun c' hc' => hC.1 c' (List.mem_cons_of_mem c hc'), (List.pairwise_cons.mp hC.2).2⟩
    have hcl := hC.1 c List.mem_cons_self
    have hpos : 1 ≤ c.length := by
      cases c with | nil => simp [IsClow] at hcl | cons _ _ => simp
    simp only [disjointCycPerm, map_mul, Units.val_mul, cycPerm_sign hc_nd, ih hrest hdisj_rest,
      List.map_cons, List.sum_cons, List.length_cons, ← pow_add]
    exact neg_one_pow_eq_of_mod_two (by omega)

private theorem prod_flatten_disjointCycPerm {K : Type*} [CommRing K] {sigma : Type*} {n : ℕ}
    (A : Fin n → Fin n → MvPolynomial sigma K) {C : List (List (Fin n))}
    (hdisj : IsDisjointCycles C) :
    ∏ i ∈ C.flatten.toFinset, A i (disjointCycPerm C i) = clowSeqPoly K A C := by
  have hnd_flat : C.flatten.Nodup := isDisjointCycles_nodup_flatten hdisj
  rw [List.prod_toFinset _ hnd_flat, clowSeqPoly_eq_flatten_prod]
  clear hnd_flat
  induction C with
  | nil => simp
  | cons c rest ih =>
    rcases isDisjointCycles_cons.mp hdisj with ⟨hc_nd, hdisj_c, hdisj_rest⟩
    simp only [List.flatten_cons, List.map_append, List.prod_append]
    have h1 : (c.map fun i => A i (disjointCycPerm (c :: rest) i)).prod =
        ((clowEdges c).map fun e => A e.1 e.2).prod := by
      rw [clowEdges_eq_map_cycPerm hc_nd, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
      rw [disjointCycPerm_apply_mem (isDisjointCycles_cons.mpr ⟨hc_nd, hdisj_c, hdisj_rest⟩)
        List.mem_cons_self hx]; rfl
    have h2 : (rest.flatten.map fun i => A i (disjointCycPerm (c :: rest) i)).prod =
        ((rest.map clowEdges).flatten.map fun e => A e.1 e.2).prod := by
      rw [← ih hdisj_rest]
      refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
      rcases List.mem_flatten.mp hx with ⟨c', hc', hxc'⟩
      rw [disjointCycPerm_apply_mem (isDisjointCycles_cons.mpr ⟨hc_nd, hdisj_c, hdisj_rest⟩)
        (List.mem_cons_of_mem c hc') hxc', disjointCycPerm_apply_mem hdisj_rest hc' hxc']
    rw [h1, h2]
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append]

/-- Subset of non-zero fixed points of a permutation `pi : Equiv.Perm (Fin n)`. -/
def fixZero {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val ≠ 0 ∧ π i = i

/-- Orbit period of `v` under a finite-order permutation `pi`. -/
noncomputable def cycPeriod {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  Nat.find (⟨orderOf π, orderOf_pos π, by simp [pow_orderOf_eq_one]⟩ :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) v = v)

private theorem cycPeriod_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    0 < cycPeriod π v :=
  (Nat.find_spec (⟨orderOf π, orderOf_pos π, by simp [pow_orderOf_eq_one]⟩ :
    ∃ k, 0 < k ∧ (π ^ k) v = v)).1

private theorem pow_cycPeriod_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    (π ^ cycPeriod π v) v = v :=
  (Nat.find_spec (⟨orderOf π, orderOf_pos π, by simp [pow_orderOf_eq_one]⟩ :
    ∃ k, 0 < k ∧ (π ^ k) v = v)).2

private theorem lt_cycPeriod_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {v : Fin n}
    {t : ℕ} (ht0 : 0 < t) (htp : t < cycPeriod π v) : (π ^ t) v ≠ v := fun heq =>
  Nat.find_min (⟨orderOf π, orderOf_pos π, by simp [pow_orderOf_eq_one]⟩ :
    ∃ k, 0 < k ∧ (π ^ k) v = v) htp ⟨ht0, heq⟩

/-- Cycle list `[v, pi v, ..., pi^(p-1) v]` starting at `v`. -/
noncomputable def orbitCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) : List (Fin n) :=
  (List.range (cycPeriod π v)).map fun t => (π ^ t) v

private theorem orbitCycle_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    (orbitCycle π v).Nodup := by
  rw [orbitCycle, List.nodup_map_iff_inj_on List.nodup_range]
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [List.mem_range] at ht₁ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hlt
  · exfalso
    have hpow : (π ^ (t₂ - t₁)) v = v := (π ^ t₁).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq.symm)
    exact lt_cycPeriod_ne (Nat.sub_pos_of_lt hlt) (by omega) hpow
  · rfl
  · exfalso
    have hpow : (π ^ (t₁ - t₂)) v = v := (π ^ t₂).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq)
    exact lt_cycPeriod_ne (Nat.sub_pos_of_lt hlt) (by omega) hpow

private theorem mem_orbitCycle_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (v x : Fin n) :
    x ∈ orbitCycle π v ↔ ∃ t : ℕ, (π ^ t) v = x := by
  simp only [orbitCycle, List.mem_map, List.mem_range]
  refine ⟨fun ⟨t, _, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ?_⟩
  subst h
  let p := cycPeriod π v
  have hp : 0 < p := cycPeriod_pos π v
  refine ⟨t % p, Nat.mod_lt t hp, ?_⟩
  have hmod : ∀ m : ℕ, (π ^ (m * p + t % p)) v = (π ^ (t % p)) v := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (m + 1) * p + t % p = (m * p + t % p) + p := by ring
      rw [h1, pow_add, Equiv.Perm.mul_apply, pow_cycPeriod_eq π v, ih]
  have hdiv := hmod (t / p)
  have hdm : t / p * p + t % p = t := by rw [mul_comm]; exact Nat.div_add_mod t p
  rw [hdm] at hdiv; exact hdiv.symm

private theorem orbitCycle_same_of_mem {n : ℕ} {π : Equiv.Perm (Fin n)} {v₁ v₂ x : Fin n}
    (h1 : x ∈ orbitCycle π v₁) (h2 : x ∈ orbitCycle π v₂) :
    ∀ y, y ∈ orbitCycle π v₁ ↔ y ∈ orbitCycle π v₂ := by
  intro y
  rw [mem_orbitCycle_iff] at h1 h2
  rcases h1 with ⟨t₁, rfl⟩
  rcases h2 with ⟨t₂, ht₂⟩
  let p := orderOf π
  have hp : 0 < p := orderOf_pos π
  have hstep : ∀ (a b : Fin n) (ta tb : ℕ), (π ^ tb) b = (π ^ ta) a →
      ∃ k : ℕ, (π ^ k) b = a := fun a b ta tb hab => by
    refine ⟨tb + p * ta - ta, ?_⟩
    apply (π ^ ta).injective
    have hta : ta ≤ p * ta := Nat.le_mul_of_pos_left ta hp
    have hk : ta + (tb + p * ta - ta) = tb + p * ta := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_add, hk, add_comm tb (p * ta), pow_add,
      Equiv.Perm.mul_apply, hab, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
      Equiv.Perm.mul_apply]
    have hpow : π ^ (p * ta) = 1 := by rw [pow_mul, pow_orderOf_eq_one, one_pow]
    simp [hpow]
  obtain ⟨k12, hk12⟩ := hstep v₁ v₂ t₁ t₂ ht₂
  obtain ⟨k21, hk21⟩ := hstep v₂ v₁ t₂ t₁ ht₂.symm
  rw [mem_orbitCycle_iff, mem_orbitCycle_iff]
  exact ⟨fun ⟨t, ht⟩ => ⟨t + k12, by rw [← ht, ← hk12, pow_add, Equiv.Perm.mul_apply]⟩,
    fun ⟨t, ht⟩ => ⟨t + k21, by rw [← ht, ← hk21, pow_add, Equiv.Perm.mul_apply]⟩⟩

private theorem cycPerm_orbitCycle_apply_mem {n : ℕ} (π : Equiv.Perm (Fin n)) (v x : Fin n)
    (hx : x ∈ orbitCycle π v) : cycPerm (orbitCycle π v) x = π x := by
  have hnd := orbitCycle_nodup π v
  have hedge := clowEdges_eq_map_cycPerm hnd
  have hedge_pi : clowEdges (orbitCycle π v) = (orbitCycle π v).map fun u => (u, π u) := by
    have hp : 0 < cycPeriod π v := cycPeriod_pos π v
    have hpath : ∀ (s len : ℕ), 1 ≤ len →
        pathEdges (((List.range' s len).map fun t => (π ^ t) v) ++ [(π ^ (s + len)) v]) =
        ((List.range' s len).map fun t => (π ^ t) v).map fun u => (u, π u) := fun s len h1 => by
      induction len generalizing s with
      | zero => omega
      | succ m ihm =>
        cases m with
        | zero =>
          simp only [List.range'_succ, List.range'_zero, List.map_cons,
            List.map_nil, List.singleton_append, pathEdges, pow_succ', Equiv.Perm.mul_apply]
        | succ m' =>
          have ihm' := ihm (s + 1) (by omega)
          have hc1 : List.range' s (m' + 1 + 1) = s :: List.range' (s + 1) (m' + 1) := by
            rw [List.range'_succ]
          have hc2 : (List.range' (s + 1) (m' + 1)).map (fun t => (π ^ t) v) =
              ((π ^ (s + 1)) v) :: (List.range' (s + 2) m').map (fun t => (π ^ t) v) := by
            rw [List.range'_succ, List.map_cons]
          rw [hc1, List.map_cons, List.cons_append, List.map_cons, hc2, List.cons_append, pathEdges]
          congr 1
          · rw [pow_succ', Equiv.Perm.mul_apply]
          · have hs : s + 1 + (m' + 1) = s + (m' + 1 + 1) := by omega
            rw [← hs, ← hc2]; exact ihm'
    cases hpeq : cycPeriod π v with
    | zero => omega
    | succ p' =>
      cases p' with
      | zero =>
        have h1 := pow_cycPeriod_eq π v
        rw [hpeq, pow_one] at h1
        simp [orbitCycle, hpeq, clowEdges, pathEdges, h1]
      | succ p'' =>
        have hp1 : (π ^ (0 + (p'' + 2))) v = v := by simpa [hpeq] using pow_cycPeriod_eq π v
        have hlhs := hpath 0 (p'' + 2) (by omega)
        have hr : List.range (p'' + 2) = List.range' 0 (p'' + 2) := List.range_eq_range'
        rw [← hr] at hlhs
        rw [hp1] at hlhs
        -- Connect `orbitCycle pi v` (`range`) via `List.range'_succ`.
        have hr0 : List.range (p'' + 2) = 0 :: List.range' 1 (p'' + 1) := by
          rw [List.range_eq_range', List.range'_succ]
        have hr_head : (List.range (p'' + 2)).map (fun t => (π ^ t) v) =
            v :: (List.range' 1 (p'' + 1)).map (fun t => (π ^ t) v) := by
          rw [hr0, List.map_cons]; simp
        rw [orbitCycle, hpeq, hr_head, clowEdges, ← hr_head]
        exact hlhs
  rw [hedge_pi] at hedge
  have hpair : (x, π x) ∈ (orbitCycle π v).map fun u => (u, cycPerm (orbitCycle π v) u) := by
    rw [← hedge]; exact List.mem_map_of_mem hx
  rcases List.mem_map.mp hpair with ⟨u, _, hu⟩
  have hx_eq : u = x := (Prod.mk.inj hu).1
  have hy_eq : cycPerm (orbitCycle π v) u = π x := (Prod.mk.inj hu).2
  subst hx_eq; exact hy_eq

private theorem orbitCycle_eq_of_isClow_disjoint {n : ℕ} {C : List (List (Fin n))}
    (hC : IsClowSeq C) (hdisj : IsDisjointCycles C) {c : List (Fin n)} (hc : c ∈ C) :
    ∃ a tl, c = a :: tl ∧ orbitCycle (disjointCycPerm C) a = c := by
  have hcl := hC.1 c hc
  cases c with
  | nil => simp [IsClow] at hcl
  | cons a tl =>
    refine ⟨a, tl, rfl, ?_⟩
    let π := disjointCycPerm C
    have hnd : (a :: tl).Nodup := hdisj.1 (a :: tl) hc
    have hedge : clowEdges (a :: tl) = (a :: tl).map fun u => (u, π u) := by
      rw [clowEdges_eq_map_cycPerm hnd]
      exact List.map_congr_left fun u hu => by rw [disjointCycPerm_apply_mem hdisj hc hu]
    have hpow_step : ∀ (t : ℕ) (ht : t < (a :: tl).length), (π ^ t) a = (a :: tl)[t] := fun t => by
      induction t with
      | zero => intro _; simp
      | succ t' ih =>
        intro ht
        have ht' : t' < (a :: tl).length := Nat.lt_of_succ_lt ht
        rw [pow_succ', Equiv.Perm.mul_apply, ih ht']
        have hmem_pair : ((a :: tl)[t'], (a :: tl)[t' + 1]) ∈ clowEdges (a :: tl) := by
          have hpair_at : ∀ (l : List (Fin n)) (a0 : Fin n) (i : ℕ) (hi : i + 1 < l.length),
              (l[i], l[i + 1]) ∈ pathEdges (l ++ [a0]) := fun l a0 i => by
            induction l generalizing i with
            | nil => intro hi; simp at hi
            | cons x xs ihl =>
              intro hi; cases i with
              | zero =>
                cases xs with
                | nil => simp only [List.length_cons, List.length_nil] at hi; omega
                | cons y ys => simp [pathEdges]
              | succ j =>
                cases xs with
                | nil => simp only [List.length_cons, List.length_nil] at hi; omega
                | cons y ys =>
                  simp only [List.cons_append, pathEdges, List.getElem_cons_succ, List.mem_cons]
                  right; exact ihl j (by simp only [List.length_cons] at hi ⊢; omega)
          simpa [clowEdges] using hpair_at (a :: tl) a t' ht
        rw [hedge, List.mem_map] at hmem_pair
        rcases hmem_pair with ⟨u, _, hu⟩
        rw [← (Prod.mk.inj hu).1, (Prod.mk.inj hu).2]
    have hpow_wrap : (π ^ (a :: tl).length) a = a := by
      have ht_last : tl.length < (a :: tl).length := by simp
      have hmem_last : ((a :: tl)[tl.length], a) ∈ clowEdges (a :: tl) := by
        have hgen : ∀ (x : Fin n) (xs : List (Fin n)) (dst : Fin n),
            ((x :: xs)[xs.length]'(by simp), dst) ∈ pathEdges (x :: xs ++ [dst]) := by
          intro x xs dst
          induction xs generalizing x with
          | nil => simp [pathEdges]
          | cons y ys ihy =>
            simp only [List.length_cons, List.getElem_cons_succ, List.cons_append, pathEdges,
              List.mem_cons]
            exact Or.inr (ihy y)
        simpa [clowEdges] using hgen a tl a
      rw [hedge, List.mem_map] at hmem_last
      rcases hmem_last with ⟨u, _, hu⟩
      have hlen_eq : (a :: tl).length = tl.length + 1 := rfl
      rw [hlen_eq, pow_succ', Equiv.Perm.mul_apply, hpow_step tl.length ht_last,
        ← (Prod.mk.inj hu).1, (Prod.mk.inj hu).2]
    have hper : cycPeriod π a = (a :: tl).length := by
      have hex : ∃ k, 0 < k ∧ (π ^ k) a = a :=
        ⟨orderOf π, orderOf_pos π, by simp [pow_orderOf_eq_one]⟩
      refine Nat.le_antisymm (Nat.find_min' hex ⟨by simp, hpow_wrap⟩) ?_
      by_contra hlt
      have hpow := pow_cycPeriod_eq π a
      have hlt' : cycPeriod π a < (a :: tl).length := by omega
      rw [hpow_step (cycPeriod π a) hlt'] at hpow
      have hzero_eq := List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨cycPeriod π a, hlt'⟩) (a₂ := ⟨0, by simp⟩) (by simpa using hpow)
      have hv := congrArg Fin.val hzero_eq; simp only at hv
      have hpos := cycPeriod_pos π a; omega
    rw [orbitCycle, hper]
    refine List.ext_getElem (by simp) fun i _ hi2 => by
      simp only [List.getElem_map, List.getElem_range]; exact hpow_step i hi2

private theorem list_eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (h1 : l₁.Pairwise (· < ·))
    (h2 : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hperm.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd hperm.symm (by simp)
    | cons b t₂ =>
      have ha_mem : a ∈ b :: t₂ := hperm.mem_iff.mp List.mem_cons_self
      have hb_mem : b ∈ a :: t₁ := hperm.mem_iff.mpr List.mem_cons_self
      have hab : a = b := le_antisymm
        ((List.mem_cons.mp ha_mem).elim (fun h => h ▸ le_rfl) fun hat2 => by
          have hlt := (List.pairwise_cons.mp h2).1 a hat2
          exact (List.mem_cons.mp hb_mem).elim (fun h => absurd (h ▸ hlt) (lt_irrefl _))
            fun hbt1 => absurd (lt_trans ((List.pairwise_cons.mp h1).1 b hbt1) hlt) (lt_irrefl a))
        ((List.mem_cons.mp hb_mem).elim (fun h => h ▸ le_rfl) fun hbt1 => by
          have hlt := (List.pairwise_cons.mp h1).1 b hbt1
          exact (List.mem_cons.mp ha_mem).elim (fun h => absurd (h ▸ hlt) (lt_irrefl _))
            fun hat2 => absurd (lt_trans ((List.pairwise_cons.mp h2).1 a hat2) hlt) (lt_irrefl b))
      subst hab
      exact congrArg (a :: ·)
        (ih ((List.perm_cons a).mp hperm) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2)

private theorem sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hs : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  generalize hL : s.sort (· ≤ ·) = L at hs hnd
  clear hL
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hs ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hs.1 b hb) (fun h => hnd.1 (h ▸ hb)), ih hs.2 hnd.2⟩

/-- Forward map from a pair `(pi, S)` to its canonical disjoint clow sequence. -/
noncomputable def pairToClowSeq (n : ℕ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    List (List (Fin n)) :=
  let Aset := Finset.univ \ S
  let heads := (Aset.filter fun h => ∀ u ∈ orbitCycle π h, h ≤ u).sort (· ≤ ·)
  heads.map (orbitCycle π)

/-- **Lemma 5.4 (`lem5_4_homog_det_n_sub_one_disjoint`):**
For `1 <= n`, the degree-`d` homogeneous part of `det(A + diagZeroPrefix K n (n - 1))` equals the
signed sum over all disjoint clow covers of total length `d` containing vertex `0`. -/
theorem lem5_4_homog_det_n_sub_one_disjoint {K : Type*} [CommRing K] {sigma : Type*}
    {n d : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → MvPolynomial sigma K}
    (hA : IsLinPolyMat K n A) :
    pHom K A d (n - 1) =
      ∑ C ∈ (clowSeqZeroFinset n d).filter IsDisjointCycles,
        ((-1 : ℤ) ^ (d + C.length) : K) • clowSeqPoly K A C := by
  classical
  let validPairs : Finset (Equiv.Perm (Fin n) × Finset (Fin n)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.2 ⊆ fixZero p.1 ∧ p.2.card + d = n
  have hp_det_expand :
      pHom K A d (n - 1) =
      ∑ p ∈ validPairs, (p.1.sign : K) • ∏ i ∈ Finset.univ \ p.2, A i (p.1 i) := by
    unfold pHom pDet
    rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
    have hperm_term : ∀ π : Equiv.Perm (Fin n),
        MvPolynomial.homogeneousComponent d
          (π.sign • ∏ i : Fin n,
            ((Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 1)).transpose) (π i) i) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ fixZero π ∧ S.card + d = n),
          (π.sign : K) • ∏ i ∈ Finset.univ \ S, A i (π i) := by
      intro π
      simp only [Matrix.transpose_apply]
      rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : K →+* MvPolynomial sigma K),
        MvPolynomial.homogeneousComponent_C_mul]
      have hprod_entry :
          ∏ i : Fin n, (Matrix.of A + diagZeroPrefix (MvPolynomial sigma K) n (n - 1)) i (π i) =
          ∏ i ∈ (Finset.univ : Finset (Fin n)),
            (A i (π i) + if i ∈ fixZero π then (1 : MvPolynomial sigma K) else 0) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have h1n : n - (n - 1) = 1 := by omega
        have hcond : (i = π i ∧ n - (n - 1) ≤ i.val) ↔ i ∈ fixZero π := by
          simp only [fixZero, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, by omega⟩⟩
        simp only [Matrix.add_apply, Matrix.of_apply, diagZeroPrefix]
        congr 1
        by_cases hf : i ∈ fixZero π
        · have hLHS : i = π i ∧ n - (n - 1) ≤ i.val := hcond.mpr hf
          rw [ite_eq_left_iff.mpr (fun hn => absurd hLHS hn), ite_eq_left_iff.mpr (fun hn => absurd hf hn)]
        · have hLHS : ¬ (i = π i ∧ n - (n - 1) ≤ i.val) := fun h => hf (hcond.mp h)
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp hLHS), ite_eq_right_iff.mpr (fun hp => absurd hp hf)]
      rw [hprod_entry, Finset.prod_add, map_sum, Finset.mul_sum]
      have hS_term : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          MvPolynomial.C ((π.sign : ℤ) : K) * MvPolynomial.homogeneousComponent d
            ((∏ i ∈ S, A i (π i)) *
              (∏ i ∈ Finset.univ \ S,
                if i ∈ fixZero π then (1 : MvPolynomial sigma K) else 0)) =
          if (Finset.univ \ S) ⊆ fixZero π ∧ (Finset.univ \ S).card + d = n then
            (π.sign : K) • ∏ i ∈ S, A i (π i) else 0 := by
        intro S _
        by_cases hsub : Finset.univ \ S ⊆ fixZero π
        · have hones :
              (∏ i ∈ Finset.univ \ S,
                if i ∈ fixZero π then (1 : MvPolynomial sigma K) else 0) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [hsub hi]
          rw [hones, mul_one]
          have hhom : (∏ i ∈ S, A i (π i)).IsHomogeneous S.card :=
            isHomogeneous_finset_prod_of_one S (fun i => A i (π i)) (fun i _ => hA i (π i))
          rw [MvPolynomial.homogeneousComponent_of_mem hhom]
          have hcard_eq : d = S.card ↔ (Finset.univ \ S).card + d = n := by
            have hc2 : (Finset.univ \ S).card = n - S.card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hle : S.card ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ S
            omega
          by_cases hdc : d = S.card
          · have hr : (Finset.univ \ S) ⊆ fixZero π ∧ (Finset.univ \ S).card + S.card = n :=
              ⟨hsub, hdc ▸ hcard_eq.mp hdc⟩
            simp only [hdc, hr, and_self, ↓reduceIte, Algebra.smul_def, MvPolynomial.algebraMap_eq]
          · have hr : ¬ ((Finset.univ \ S) ⊆ fixZero π ∧ (Finset.univ \ S).card + d = n) :=
              fun h => hdc (hcard_eq.mpr h.2)
            simp only [hdc, hr, ↓reduceIte, mul_zero]
        · obtain ⟨i0, hi0, hni0⟩ := Finset.not_subset.mp hsub
          have hz : (∏ i ∈ Finset.univ \ S,
              if i ∈ fixZero π then (1 : MvPolynomial sigma K) else 0) = 0 :=
            Finset.prod_eq_zero hi0 (by simp [hni0])
          have hr : ¬ ((Finset.univ \ S) ⊆ fixZero π ∧ (Finset.univ \ S).card + d = n) :=
            fun h => hsub h.1
          simp only [hz, mul_zero, map_zero, hr, ↓reduceIte]
      rw [Finset.sum_congr rfl hS_term,
        ← Finset.sum_filter (fun S => (Finset.univ \ S) ⊆ fixZero π ∧ (Finset.univ \ S).card + d = n)]
      refine Finset.sum_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_filter] at hS ⊢; exact ⟨Finset.mem_univ _, hS.2⟩
      · intro S₁ _ S₂ _ h
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₁),
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₂)] using
          congrArg (fun T => Finset.univ \ T) h
      · intro T hT
        rw [Finset.mem_filter] at hT
        exact ⟨Finset.univ \ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          by simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)] using hT.2⟩,
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩
      · intro S _; rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
    have hsigma :
        (∑ π : Equiv.Perm (Fin n),
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ fixZero π ∧ S.card + d = n),
            (π.sign : K) • ∏ i ∈ Finset.univ \ S, A i (π i)) =
        ∑ p ∈ Finset.univ.sigma (fun π : Equiv.Perm (Fin n) =>
          Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ fixZero π ∧ S.card + d = n)),
          (p.1.sign : K) • ∏ i ∈ Finset.univ \ p.2, A i (p.1 i) :=
      Finset.sum_sigma' _ _ fun (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
        (π.sign : K) • ∏ i ∈ Finset.univ \ S, A i (π i)
    rw [Finset.sum_congr rfl (fun π _ => hperm_term π), hsigma]
    symm
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨π, S⟩ hp
      simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    · rintro ⟨π₁, S₁⟩ _ ⟨π₂, S₂⟩ _ h
      cases h; rfl
    · rintro ⟨π, S⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(π, S), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp⟩, rfl⟩
    · rintro ⟨π, S⟩ _; rfl
  rw [hp_det_expand]
  let toPair : List (List (Fin n)) → Equiv.Perm (Fin n) × Finset (Fin n) :=
    fun C => (disjointCycPerm C, Finset.univ \ C.flatten.toFinset)
  symm
  refine Finset.sum_bij (fun C _ => toPair C) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter, clowSeqZeroFinset, mem_clowSeqFinset] at hC
    rcases hC with ⟨⟨⟨hC, hsum⟩, c0, hc0, _, h0mem⟩, hdisj⟩
    have hnd : C.flatten.Nodup := isDisjointCycles_nodup_flatten hdisj
    have hcard_flat : C.flatten.toFinset.card = d := by
      rw [List.toFinset_card_of_nodup hnd, List.length_flatten, hsum]
    simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, toPair]
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [Finset.mem_sdiff, List.mem_toFinset] at hi
      simp only [fixZero, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hi0 => hi.2 ((Fin.ext hi0 : i = ⟨0, hn⟩) ▸
        List.mem_flatten.mpr ⟨c0, hc0, h0mem⟩), disjointCycPerm_apply_notMem hi.2⟩
    · have hc2 : (Finset.univ \ C.flatten.toFinset).card = n - C.flatten.toFinset.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : C.flatten.toFinset.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ C.flatten.toFinset
      omega
  · intro C₁ hC₁ C₂ hC₂ heq
    simp only [Finset.mem_filter, clowSeqZeroFinset, mem_clowSeqFinset] at hC₁ hC₂
    have hrec : ∀ C, IsClowSeq C → IsDisjointCycles C →
        pairToClowSeq n (disjointCycPerm C) (Finset.univ \ C.flatten.toFinset) = C := by
      intro C hC hdisj
      have hAeq : Finset.univ \ (Finset.univ \ C.flatten.toFinset) = C.flatten.toFinset :=
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
      simp only [pairToClowSeq, hAeq]
      have hfilt : (C.flatten.toFinset.filter fun h =>
          ∀ u ∈ orbitCycle (disjointCycPerm C) h, h ≤ u) = (C.filterMap List.head?).toFinset := by
        ext h
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_flatten, List.mem_filterMap]
        constructor
        · rintro ⟨⟨c, hc, hhc⟩, hmin⟩
          obtain ⟨a, tl, rfl, horb⟩ := orbitCycle_eq_of_isClow_disjoint hC hdisj hc
          have ha_mem : a ∈ orbitCycle (disjointCycPerm C) h :=
            (orbitCycle_same_of_mem (by rw [horb]; exact hhc)
              ((mem_orbitCycle_iff _ _ _).mpr ⟨0, by simp⟩) a).mp (by rw [horb]; exact List.mem_cons_self)
          have hh_eq : h = a := le_antisymm (hmin a ha_mem)
            ((List.mem_cons.mp hhc).elim (· ▸ le_rfl) fun htl => le_of_lt (hC.1 (a :: tl) hc h htl))
          subst hh_eq; exact ⟨h :: tl, hc, rfl⟩
        · rintro ⟨c, hc, hhead⟩
          obtain ⟨a, tl, rfl, horb⟩ := orbitCycle_eq_of_isClow_disjoint hC hdisj hc
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨⟨a :: tl, hc, List.mem_cons_self⟩, fun u hu => ?_⟩
          rw [horb] at hu
          exact (List.mem_cons.mp hu).elim (· ▸ le_rfl) fun htl => le_of_lt (hC.1 (a :: tl) hc u htl)
      rw [hfilt]
      have hsort : ((C.filterMap List.head?).toFinset).sort (· ≤ ·) = C.filterMap List.head? := by
        have hstrict_fn : ∀ L : List (List (Fin n)), IsClowSeq L →
            (L.filterMap List.head?).Pairwise (· < ·) := fun L hL => by
          induction L with
          | nil => simp
          | cons c rest ih =>
            have hc := hL.1 c List.mem_cons_self
            cases c with
            | nil => simp [IsClow] at hc
            | cons a tl =>
              have hfm : ((a :: tl) :: rest).filterMap List.head? = a :: rest.filterMap List.head? := rfl
              rw [hfm, List.pairwise_cons]
              refine ⟨fun b hb => ?_, ih ⟨fun c' hc' => hL.1 c' (List.mem_cons_of_mem _ hc'),
                (List.pairwise_cons.mp hL.2).2⟩⟩
              rw [List.mem_filterMap] at hb; rcases hb with ⟨c', hc', hhd⟩
              have hc'cl := hL.1 c' (List.mem_cons_of_mem _ hc')
              cases c' with
              | nil => simp [IsClow] at hc'cl
              | cons a' tl' =>
                simp only [List.head?_cons, Option.some.injEq] at hhd
                rw [← hhd]; exact (List.pairwise_cons.mp hL.2).1 (a' :: tl') hc'
        have hstrict := hstrict_fn C hC
        have hperm : (((C.filterMap List.head?).toFinset).sort (· ≤ ·)).Perm
            (C.filterMap List.head?) := by
          rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hstrict.nodup]
          intro x; simp [Finset.mem_sort]
        exact list_eq_of_perm_of_pairwise_lt hperm (sort_pairwise_lt _) hstrict
      rw [hsort]
      clear hfilt hsort
      have hsub : ∀ L : List (List (Fin n)), (∀ c ∈ L, c ∈ C) →
          (L.filterMap List.head?).map (orbitCycle (disjointCycPerm C)) = L := fun L hLC => by
        induction L with
        | nil => simp
        | cons c rest ih =>
          obtain ⟨a, tl, rfl, horb⟩ :=
            orbitCycle_eq_of_isClow_disjoint hC hdisj (hLC c List.mem_cons_self)
          have hfm : ((a :: tl) :: rest).filterMap List.head? = a :: rest.filterMap List.head? := rfl
          rw [hfm, List.map_cons]
          exact congrArg₂ List.cons horb (ih fun c' hc' => hLC c' (List.mem_cons_of_mem _ hc'))
      exact hsub C fun _ h => h
    have h1 := hrec C₁ hC₁.1.1.1 hC₁.2
    have h2 := hrec C₂ hC₂.1.1.1 hC₂.2
    rw [← h1, ← h2]
    change pairToClowSeq n (toPair C₁).1 (toPair C₁).2 = pairToClowSeq n (toPair C₂).1 (toPair C₂).2
    rw [heq]
  · intro p hp
    rcases p with ⟨π, S⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hS_fix, hSd⟩
    let Aset := Finset.univ \ S
    let headsFin := Aset.filter fun h => ∀ u ∈ orbitCycle π h, h ≤ u
    let C := pairToClowSeq n π S
    have hA_inv : ∀ x ∈ Aset, π x ∈ Aset := fun x hx => by
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨Finset.mem_univ _, fun hpx => hx.2 ?_⟩
      exact (π.injective ((Finset.mem_filter.mp (hS_fix hpx)).2.2.symm)).symm ▸ hpx
    have hpow_inv : ∀ t x, x ∈ Aset → (π ^ t) x ∈ Aset := fun t x hx => by
      induction t with
      | zero => simpa using hx
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hA_inv _ ih
    have horbit_sub_A : ∀ h ∈ Aset, ∀ u ∈ orbitCycle π h, u ∈ Aset := fun h hh u hu => by
      rw [mem_orbitCycle_iff] at hu; rcases hu with ⟨t, rfl⟩; exact hpow_inv t h hh
    have horbit_has_min : ∀ x ∈ Aset, ∃ h ∈ headsFin, x ∈ orbitCycle π h := fun x hx => by
      let Sorb := (orbitCycle π x).toFinset
      have hne : Sorb.Nonempty := ⟨x, List.mem_toFinset.mpr ((mem_orbitCycle_iff _ _ _).mpr ⟨0, by simp⟩)⟩
      let m := Sorb.min' hne
      have hm_orb : m ∈ orbitCycle π x := List.mem_toFinset.mp (Finset.min'_mem Sorb hne)
      have hm_A : m ∈ Aset := horbit_sub_A x hx m hm_orb
      have hx_orb : x ∈ orbitCycle π m :=
        (orbitCycle_same_of_mem hm_orb ((mem_orbitCycle_iff _ _ _).mpr ⟨0, by simp⟩) x).mp
          ((mem_orbitCycle_iff _ _ _).mpr ⟨0, by simp⟩)
      exact ⟨m, Finset.mem_filter.mpr ⟨hm_A, fun u hu => Finset.min'_le Sorb u (List.mem_toFinset.mpr
        ((orbitCycle_same_of_mem hm_orb ((mem_orbitCycle_iff _ _ _).mpr ⟨0, by simp⟩) u).mpr hu))⟩,
        hx_orb⟩
    have hc_isClow : ∀ h ∈ headsFin, IsClow (orbitCycle π h) := fun h hh => by
      have hmin := (Finset.mem_filter.mp hh).2
      have hnd := orbitCycle_nodup π h
      have hp : 0 < cycPeriod π h := cycPeriod_pos π h
      cases hpeq : cycPeriod π h with
      | zero => omega
      | succ p' =>
        have hr : List.range (p' + 1) = 0 :: List.range' 1 p' := by
          rw [List.range_eq_range', List.range'_succ]
        rw [orbitCycle, hpeq, hr, List.map_cons, pow_zero, Equiv.Perm.coe_one, id_eq] at hnd ⊢
        intro v hv
        have hv_mem : v ∈ orbitCycle π h := by
          rw [orbitCycle, hpeq, hr, List.map_cons]; exact List.mem_cons_of_mem h hv
        exact lt_of_le_of_ne (hmin v hv_mem) (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hv))
    have hsort_lt : (headsFin.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt headsFin
    have hC_seq : IsClowSeq C := by
      refine ⟨fun c hc => ?_, List.pairwise_map.mpr (hsort_lt.imp fun {a b} hab => ?_)⟩
      · rcases List.mem_map.mp hc with ⟨h, hh, rfl⟩
        exact hc_isClow h ((Finset.mem_sort (· ≤ ·)).mp hh)
      · have hfa : ∃ tl, orbitCycle π a = a :: tl := by
          have hp := cycPeriod_pos π a
          cases hpa : cycPeriod π a with
          | zero => omega
          | succ pa =>
          exact ⟨(List.range' 1 pa).map fun t => (π ^ t) a,
            by simp [orbitCycle, hpa, List.range_eq_range', List.range'_succ]⟩
        have hfb : ∃ tl, orbitCycle π b = b :: tl := by
          have hp := cycPeriod_pos π b
          cases hpb : cycPeriod π b with
          | zero => omega
          | succ pb =>
            exact ⟨(List.range' 1 pb).map fun t => (π ^ t) b,
              by simp [orbitCycle, hpb, List.range_eq_range', List.range'_succ]⟩
        rcases hfa with ⟨tla, haeq⟩; rcases hfb with ⟨tlb, hbeq⟩
        rw [haeq, hbeq]; exact hab
    have hC_disj : IsDisjointCycles C := by
      refine ⟨fun c hc => by rcases List.mem_map.mp hc with ⟨h, _, rfl⟩; exact orbitCycle_nodup π h, ?_⟩
      refine List.pairwise_map.mpr ?_
      have hpw_gen : ∀ L : List (Fin n), (∀ h ∈ L, h ∈ headsFin) → L.Pairwise (· < ·) →
          L.Pairwise (fun a b => List.Disjoint (orbitCycle π a) (orbitCycle π b)) := fun L hLm hLp => by
        induction L with
        | nil => exact List.Pairwise.nil
        | cons a rest ihL =>
          rw [List.pairwise_cons] at hLp ⊢
          refine ⟨fun b hb x hxa hxb => ?_,
            ihL (fun h hh => hLm h (List.mem_cons_of_mem a hh)) hLp.2⟩
          have hab : a < b := hLp.1 b hb
          have hb_min := (Finset.mem_filter.mp (hLm b (List.mem_cons_of_mem a hb))).2
          have hba : a ∈ orbitCycle π b :=
            (orbitCycle_same_of_mem hxa hxb a).mp ((mem_orbitCycle_iff π a a).mpr ⟨0, by simp⟩)
          exact absurd hab (not_lt_of_ge (hb_min a hba))
      exact hpw_gen _ (fun h hh => (Finset.mem_sort (· ≤ ·)).mp hh) hsort_lt
    have hflat_A : C.flatten.toFinset = Aset := by
      ext x
      simp only [List.mem_toFinset, List.mem_flatten, C, pairToClowSeq, List.mem_map, Finset.mem_sort]
      exact ⟨fun ⟨c, ⟨h, hh, hc⟩, hxc⟩ => horbit_sub_A h (Finset.mem_filter.mp hh).1 x (hc ▸ hxc),
        fun hx => let ⟨h, hh, hxh⟩ := horbit_has_min x hx; ⟨orbitCycle π h, ⟨h, hh, rfl⟩, hxh⟩⟩
    have hC_sum : (C.map List.length).sum = d := by
      have hnd := isDisjointCycles_nodup_flatten hC_disj
      have hc2 : Aset.card = n - S.card := by
        dsimp [Aset]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      calc (C.map List.length).sum = C.flatten.length := by rw [List.length_flatten]
        _ = C.flatten.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ = Aset.card := by rw [hflat_A]
        _ = d := by omega
    have h0_in : ∃ c ∈ C, ∃ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ c := by
      have h0A : (⟨0, hn⟩ : Fin n) ∈ Aset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h0S =>
        (Finset.mem_filter.mp (hS_fix h0S)).2.1 rfl⟩
      rw [← hflat_A, List.mem_toFinset, List.mem_flatten] at h0A
      rcases h0A with ⟨c, hc, h0c⟩; exact ⟨c, hc, hn, h0c⟩
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_clowSeqFinset.mpr ⟨hC_seq, hC_sum⟩, h0_in⟩,
      hC_disj⟩, ?_⟩
    dsimp only [toPair]
    refine Prod.ext (Equiv.Perm.ext fun x => ?_) ?_
    · by_cases hxS : x ∈ S
      · have hx_not : x ∉ C.flatten := by rw [← List.mem_toFinset, hflat_A, Finset.mem_sdiff]; exact fun h => h.2 hxS
        rw [disjointCycPerm_apply_notMem hx_not]
        exact (Finset.mem_filter.mp (hS_fix hxS)).2.2.symm
      · have hxA : x ∈ Aset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
        rw [← hflat_A, List.mem_toFinset, List.mem_flatten] at hxA
        rcases hxA with ⟨c, hc, hxc⟩
        rw [disjointCycPerm_apply_mem hC_disj hc hxc]
        rcases List.mem_map.mp hc with ⟨h, _, rfl⟩
        exact cycPerm_orbitCycle_apply_mem π h x hxc
    · simp [hflat_A, Aset, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
  · intro C hC
    simp only [Finset.mem_filter, clowSeqZeroFinset, mem_clowSeqFinset] at hC
    rcases hC with ⟨⟨⟨hC, hsum⟩, _⟩, hdisj⟩
    simp only [toPair, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
    rw [disjointCycPerm_sign hC hdisj, hsum, prod_flatten_disjointCycPerm A hdisj]
    simp [Int.cast_pow]

/-! ## Section 4: Mahajan-Vinay Clow-Sequence Involution (Lemma 5.5) -/

/-- Split a list at the first occurrence of `x`, returning prefix and suffix around `x`. -/
def splitAtElem {α : Type*} [DecidableEq α] (x : α) : List α → Option (List α × List α)
  | [] => none
  | a :: rest =>
    if a = x then some ([], rest)
    else match splitAtElem x rest with
      | none => none
      | some (pre, post) => some (a :: pre, post)

private theorem splitAtElem_none_iff {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    splitAtElem x l = none ↔ x ∉ l := by
  induction l with
  | nil => simp [splitAtElem]
  | cons a rest ih =>
    simp only [splitAtElem, List.mem_cons]
    split_ifs with ha
    · subst ha; simp
    · cases h : splitAtElem x rest with
      | none => simp [Ne.symm ha, ih.mp h]
      | some p =>
        have hmem : x ∈ rest := by_contra fun hnot => by rw [ih.mpr hnot] at h; contradiction
        simp [hmem]

private theorem splitAtElem_some {α : Type*} [DecidableEq α] {x : α} {l pre post : List α}
    (h : splitAtElem x l = some (pre, post)) : l = pre ++ x :: post ∧ x ∉ pre := by
  induction l generalizing pre post with
  | nil => simp [splitAtElem] at h
  | cons a rest ih =>
    simp only [splitAtElem] at h
    split_ifs at h with ha
    · subst ha; cases h; exact ⟨rfl, by simp⟩
    · cases hs : splitAtElem x rest with
      | none => rw [hs] at h; simp at h
      | some p =>
        rw [hs] at h; cases h
        rcases ih hs with ⟨rfl, hp⟩
        exact ⟨rfl, fun hm => (List.mem_cons.mp hm).elim (fun h => ha h.symm) hp⟩

private theorem splitAtElem_eq_some {α : Type*} [DecidableEq α] {x : α} {l pre post : List α}
    (hl : l = pre ++ x :: post) (hpre : x ∉ pre) : splitAtElem x l = some (pre, post) := by
  subst hl
  induction pre with
  | nil => simp [splitAtElem]
  | cons a pre' ih =>
    have hax : a ≠ x := fun h => hpre (h ▸ List.mem_cons_self)
    simp only [List.cons_append, splitAtElem, hax, ↓reduceIte, ih fun h => hpre (List.mem_cons_of_mem a h)]

/-- Cyclically rotate a list so that the first occurrence of `x` becomes the head. -/
def rotateToElem {α : Type*} [DecidableEq α] (x : α) (l : List α) : List α :=
  match splitAtElem x l with
  | some (pre, post) => x :: post ++ pre
  | none => l

private theorem rotateToElem_perm {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (rotateToElem x l).Perm l := by
  unfold rotateToElem
  cases h : splitAtElem x l with
  | none => exact List.Perm.refl _
  | some p => rcases splitAtElem_some h with ⟨rfl, _⟩; exact List.perm_append_comm

private theorem clowEdges_rotateToElem_perm {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (clowEdges (rotateToElem x l)).Perm (clowEdges l) := by
  unfold rotateToElem
  cases h : splitAtElem x l with
  | none => exact List.Perm.refl _
  | some p =>
    rcases splitAtElem_some h with ⟨rfl, _⟩
    simpa [List.cons_append] using clowEdges_append_comm_perm (x :: p.2) p.1

private theorem rotateToElem_rotateToElem {α : Type*} [DecidableEq α] {x y : α} {l : List α}
    (hx : x ∈ l) (hy : y ∈ l) (hnd : l.Nodup) :
    rotateToElem x (rotateToElem y l) = rotateToElem x l := by
  unfold rotateToElem
  have hsy : ∃ pre post, splitAtElem y l = some (pre, post) := by
    cases h : splitAtElem y l with
    | none => exact absurd ((splitAtElem_none_iff y l).mp h) (not_not.mpr hy)
    | some p => exact ⟨p.1, p.2, rfl⟩
  rcases hsy with ⟨pre, post, hy_eq⟩
  rw [hy_eq]; dsimp only
  rcases splitAtElem_some hy_eq with ⟨hl_eq, hy_pre⟩
  rw [hl_eq] at hx hnd
  by_cases hxy : x = y
  · subst hxy
    have hs1 : splitAtElem x (x :: (post ++ pre)) = some ([], post ++ pre) :=
      splitAtElem_eq_some rfl (by simp)
    have hs2 : splitAtElem x l = some (pre, post) := splitAtElem_eq_some hl_eq hy_pre
    rw [show x :: post ++ pre = x :: (post ++ pre) from List.cons_append, hs1, hs2]
    simp
  · have hmem : x ∈ pre ∨ x ∈ post := by
      simp only [List.mem_append, List.mem_cons, hxy, false_or] at hx; exact hx
    rcases hmem with hx_pre | hx_post
    · have hsx : ∃ p₁ p₂, splitAtElem x pre = some (p₁, p₂) := by
        cases h : splitAtElem x pre with
        | none => exact absurd ((splitAtElem_none_iff x pre).mp h) (not_not.mpr hx_pre)
        | some p => exact ⟨p.1, p.2, rfl⟩
      rcases hsx with ⟨p₁, p₂, hp_eq⟩
      rcases splitAtElem_some hp_eq with ⟨hpre_eq, hx_p₁⟩
      have hx_ypost : x ∉ y :: post := fun hmem' => by
        rw [hpre_eq] at hnd
        exact (List.nodup_append.mp hnd).2.2 x (by simp) x hmem' rfl
      rw [splitAtElem_eq_some (l := y :: post ++ pre) (pre := y :: post ++ p₁) (post := p₂)
          (by rw [hpre_eq]; simp [List.append_assoc])
          (fun hm => (List.mem_append.mp hm).elim hx_ypost hx_p₁),
        splitAtElem_eq_some (l := l) (pre := p₁) (post := p₂ ++ y :: post)
          (by rw [hl_eq, hpre_eq]; simp [List.append_assoc]) hx_p₁]
      simp [List.append_assoc]
    · have hsx : ∃ q₁ q₂, splitAtElem x post = some (q₁, q₂) := by
        cases h : splitAtElem x post with
        | none => exact absurd ((splitAtElem_none_iff x post).mp h) (not_not.mpr hx_post)
        | some p => exact ⟨p.1, p.2, rfl⟩
      rcases hsx with ⟨q₁, q₂, hq_eq⟩
      rcases splitAtElem_some hq_eq with ⟨hpost_eq, hx_q₁⟩
      have hx_pre : x ∉ pre := fun hm => by
        rw [hpost_eq] at hnd
        exact (List.nodup_append.mp hnd).2.2 x hm x (by simp) rfl
      rw [splitAtElem_eq_some (l := y :: post ++ pre) (pre := y :: q₁) (post := q₂ ++ pre)
          (by rw [hpost_eq]; simp [List.append_assoc])
          (fun hm => (List.mem_cons.mp hm).elim hxy hx_q₁),
        splitAtElem_eq_some (l := l) (pre := pre ++ [y] ++ q₁) (post := q₂)
          (by rw [hl_eq, hpost_eq]; simp [List.append_assoc])
          (fun hm => by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with (h | rfl) | h <;> contradiction)]
      simp [List.append_assoc]

/-- Rotate a nonempty list of `Fin n` to begin at its minimum vertex. -/
def rotateToMin {n : ℕ} : List (Fin n) → List (Fin n)
  | [] => []
  | a :: tl => rotateToElem ((a :: tl).foldl min a) (a :: tl)

private theorem foldl_min_spec {n : ℕ} (acc : Fin n) (xs : List (Fin n)) :
    (xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs) ∧
      xs.foldl min acc ≤ acc ∧ ∀ v ∈ xs, xs.foldl min acc ≤ v := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.forall_mem_cons]
    rcases ih (min acc x) with ⟨hmem, hacc, hxs⟩
    refine ⟨?_, le_trans hacc (min_le_left _ _), ⟨le_trans hacc (min_le_right _ _), hxs⟩⟩
    rcases hmem with h1 | h2
    · by_cases hax : acc ≤ x
      · left; simpa [min_eq_left hax] using h1
      · right; rw [show xs.foldl min (min acc x) = x by simpa [min_eq_right (le_of_not_ge hax)] using h1]
        exact List.mem_cons_self
    · right; exact List.mem_cons_of_mem x h2

private theorem foldl_min_mem {n : ℕ} (a : Fin n) (tl : List (Fin n)) :
    (a :: tl).foldl min a ∈ a :: tl := by
  have h := (foldl_min_spec (min a a) tl).1
  simpa [List.foldl_cons, min_self] using h

private theorem foldl_min_le {n : ℕ} (acc : Fin n) (xs : List (Fin n)) :
    xs.foldl min acc ≤ acc ∧ ∀ v ∈ xs, xs.foldl min acc ≤ v :=
  (foldl_min_spec acc xs).2

private theorem rotateToMin_isClow {n : ℕ} {l : List (Fin n)} (hne : l ≠ []) (hnd : l.Nodup) :
    IsClow (rotateToMin l) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a tl =>
    have hm_mem : (a :: tl).foldl min a ∈ a :: tl := foldl_min_mem a tl
    have hm_le : ∀ v ∈ a :: tl, (a :: tl).foldl min a ≤ v := fun v hv => by
      have h1 := foldl_min_le (min a a) tl
      rw [min_self] at h1
      change List.foldl min (min a a) tl ≤ v
      rw [min_self]
      exact (List.mem_cons.mp hv).elim (· ▸ h1.1) (h1.2 v)
    have hperm : (rotateToMin (a :: tl)).Perm (a :: tl) :=
      rotateToElem_perm ((a :: tl).foldl min a) (a :: tl)
    have hnd_rot : (rotateToMin (a :: tl)).Nodup := hperm.nodup_iff.mpr hnd
    have hs : ∃ pre post, splitAtElem ((a :: tl).foldl min a) (a :: tl) = some (pre, post) := by
      cases h : splitAtElem ((a :: tl).foldl min a) (a :: tl) with
      | none => exact absurd ((splitAtElem_none_iff _ _).mp h) (not_not.mpr hm_mem)
      | some p => exact ⟨p.1, p.2, rfl⟩
    rcases hs with ⟨pre, post, hsp⟩
    change IsClow (rotateToMin (a :: tl))
    unfold rotateToMin rotateToElem at hnd_rot ⊢
    dsimp only at hnd_rot ⊢
    rw [hsp] at hnd_rot ⊢
    dsimp only at hnd_rot ⊢
    intro v hv
    have hv_orig : v ∈ a :: tl := hperm.mem_iff.mp (by
      unfold rotateToMin rotateToElem; dsimp only; rw [hsp]; exact List.mem_cons_of_mem _ hv)
    exact lt_of_le_of_ne (hm_le v hv_orig) (fun heq => (List.nodup_cons.mp hnd_rot).1 (heq ▸ hv))

private theorem rotateToElem_rotateToMin {n : ℕ} {v : Fin n} {l : List (Fin n)}
    (hne : l ≠ []) (hv : v ∈ l) (hnd : l.Nodup) :
    rotateToElem v (rotateToMin l) = rotateToElem v l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a tl => exact rotateToElem_rotateToElem hv (foldl_min_mem a tl) hnd

private theorem rotateToMin_rotateToElem {n : ℕ} {v : Fin n} {c : List (Fin n)}
    (hc : IsClow c) (hnd : c.Nodup) (hv : v ∈ c) :
    rotateToMin (rotateToElem v c) = c := by
  cases c with
  | nil => simp [IsClow] at hc
  | cons a tl =>
    have hperm : (rotateToElem v (a :: tl)).Perm (a :: tl) := rotateToElem_perm v (a :: tl)
    have ha_rot : a ∈ rotateToElem v (a :: tl) := hperm.mem_iff.mpr List.mem_cons_self
    cases hrot : rotateToElem v (a :: tl) with
    | nil => have := hperm.length_eq; rw [hrot] at this; simp at this
    | cons r rs =>
      have hm_rot : (r :: rs).foldl min r = a := by
        have hfl : (r :: rs).foldl min r = rs.foldl min r := by simp [List.foldl_cons, min_self]
        have hle := foldl_min_le r rs
        have hmem_orig : rs.foldl min r ∈ a :: tl := hperm.mem_iff.mp (hrot ▸ (hfl ▸ foldl_min_mem r rs))
        have hle_a : rs.foldl min r ≤ a :=
          (List.mem_cons.mp (hrot ▸ ha_rot)).elim (fun h => le_trans hle.1 (le_of_eq h.symm)) (hle.2 a)
        rw [hfl]
        exact (List.mem_cons.mp hmem_orig).elim id fun hm2 => absurd hle_a (not_le_of_gt (hc _ hm2))
      change rotateToElem ((r :: rs).foldl min r) (r :: rs) = a :: tl
      rw [hm_rot, ← hrot, rotateToElem_rotateToElem List.mem_cons_self hv hnd]
      simp [rotateToElem, splitAtElem]

/-- Insert a clow `c` into a head-sorted clow list `tail` at its `headLt` position. -/
def insertByHead {n : ℕ} (c : List (Fin n)) : List (List (Fin n)) → List (List (Fin n))
  | [] => [c]
  | c' :: rest => if headLt c c' then c :: c' :: rest else c' :: insertByHead c rest

/-- Extract the first clow `c_j` in `tail` containing vertex `v`, returning `(c_j, tail \ {c_j})`. -/
def extractContaining {n : ℕ} (v : Fin n) :
    List (List (Fin n)) → Option (List (Fin n) × List (List (Fin n)))
  | [] => none
  | c :: rest =>
    if v ∈ c then some (c, rest)
    else match extractContaining v rest with
      | some (cj, rest') => some (cj, c :: rest')
      | none => none

private theorem insertByHead_perm {n : ℕ} (c : List (Fin n)) (tail : List (List (Fin n))) :
    (insertByHead c tail).Perm (c :: tail) := by
  induction tail with
  | nil => exact List.Perm.refl _
  | cons c' rest ih =>
    unfold insertByHead; split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.trans (List.Perm.cons c' ih) (List.Perm.swap c c' rest)

private theorem insertByHead_length {n : ℕ} (c : List (Fin n)) (tail : List (List (Fin n))) :
    (insertByHead c tail).length = tail.length + 1 :=
  (insertByHead_perm c tail).length_eq

private theorem extractContaining_none_iff {n : ℕ} (v : Fin n) (tail : List (List (Fin n))) :
    extractContaining v tail = none ↔ ∀ c ∈ tail, v ∉ c := by
  induction tail with
  | nil => simp [extractContaining]
  | cons c rest ih =>
    simp only [extractContaining, List.forall_mem_cons]
    split_ifs with hv
    · simp [hv]
    · cases h : extractContaining v rest with
      | none => simpa [hv] using ih.mp h
      | some p =>
        have hnot : ¬ (∀ c' ∈ rest, v ∉ c') := fun hnot => by rw [ih.mpr hnot] at h; contradiction
        simp [hnot]

private theorem extractContaining_some_perm {n : ℕ} {v : Fin n} {tail : List (List (Fin n))}
    {cj : List (Fin n)} {tail' : List (List (Fin n))}
    (h : extractContaining v tail = some (cj, tail')) :
    v ∈ cj ∧ (cj :: tail').Perm tail := by
  induction tail generalizing tail' with
  | nil => simp [extractContaining] at h
  | cons c rest ih =>
    simp only [extractContaining] at h
    split_ifs at h with hv
    · cases h; exact ⟨hv, List.Perm.refl _⟩
    · cases hs : extractContaining v rest with
      | none => rw [hs] at h; simp at h
      | some p =>
        rw [hs] at h; cases h
        rcases ih hs with ⟨hvcj, hperm⟩
        exact ⟨hvcj, List.Perm.trans (List.Perm.swap c p.1 p.2) (List.Perm.cons c hperm)⟩

private theorem extractContaining_pairwise {n : ℕ} {v : Fin n} {tail : List (List (Fin n))}
    {cj : List (Fin n)} {tail' : List (List (Fin n))} {R : List (Fin n) → List (Fin n) → Prop}
    (htail : tail.Pairwise R) (h : extractContaining v tail = some (cj, tail')) :
    tail'.Pairwise R := by
  induction tail generalizing tail' with
  | nil => simp [extractContaining] at h
  | cons c rest ih =>
    simp only [extractContaining] at h
    split_ifs at h with hv
    · cases h; exact (List.pairwise_cons.mp htail).2
    · cases hs : extractContaining v rest with
      | none => rw [hs] at h; simp at h
      | some p =>
        rw [hs] at h; cases h
        rcases extractContaining_some_perm hs with ⟨_, hperm⟩
        exact List.pairwise_cons.mpr ⟨fun x hx => (List.pairwise_cons.mp htail).1 x
          (hperm.mem_iff.mp (List.mem_cons_of_mem _ hx)), ih (List.pairwise_cons.mp htail).2 hs⟩

private theorem extractContaining_insertByHead {n : ℕ} {v : Fin n} {c : List (Fin n)}
    {tail : List (List (Fin n))} (hvc : v ∈ c) (hvtail : ∀ c' ∈ tail, v ∉ c') :
    extractContaining v (insertByHead c tail) = some (c, tail) := by
  induction tail with
  | nil => simp [insertByHead, extractContaining, hvc]
  | cons c' rest ih =>
    have hvc' : v ∉ c' := hvtail c' List.mem_cons_self
    unfold insertByHead; split_ifs
    · simp [extractContaining, hvc]
    · simp [extractContaining, hvc', ih fun c'' hc'' => hvtail c'' (List.mem_cons_of_mem c' hc'')]

private theorem insertByHead_extractContaining {n : ℕ} {v : Fin n} {tail : List (List (Fin n))}
    {cj : List (Fin n)} {tail' : List (List (Fin n))}
    (htail : tail.Pairwise headLt) (h_ex : extractContaining v tail = some (cj, tail')) :
    insertByHead cj tail' = tail := by
  induction tail generalizing tail' with
  | nil => simp [extractContaining] at h_ex
  | cons c rest ih =>
    simp only [extractContaining] at h_ex
    split_ifs at h_ex with hv
    · cases h_ex
      cases rest with
      | nil => simp [insertByHead]
      | cons c2 r2 => simp [insertByHead, (List.pairwise_cons.mp htail).1 c2 List.mem_cons_self]
    · cases hs : extractContaining v rest with
      | none => rw [hs] at h_ex; simp at h_ex
      | some p =>
        rw [hs] at h_ex; cases h_ex
        rcases extractContaining_some_perm hs with ⟨_, hperm⟩
        have hlt_ccj : headLt c p.1 := (List.pairwise_cons.mp htail).1 p.1 (hperm.mem_iff.mp List.mem_cons_self)
        have hnot_cjc : ¬ headLt p.1 c := by
          cases c with
          | nil => simp [headLt]
          | cons a _ => cases hp1 : p.1 with
            | nil => simp [hp1, headLt] at hlt_ccj
            | cons b _ => simp only [hp1, headLt] at hlt_ccj ⊢; omega
        simp only [insertByHead, hnot_cjc, ↓reduceIte, ih (List.pairwise_cons.mp htail).2 hs]

private theorem insertByHead_isClowSeq {n : ℕ} {c : List (Fin n)} {tail : List (List (Fin n))}
    (hc : IsClow c) (htail : IsClowSeq tail)
    (hhead_ne : ∀ c' ∈ tail, headLt c c' ∨ headLt c' c) :
    IsClowSeq (insertByHead c tail) := by
  refine ⟨fun x hx => (List.mem_cons.mp ((insertByHead_perm c tail).mem_iff.mp hx)).elim
    (· ▸ hc) (htail.1 x), ?_⟩
  induction tail with
  | nil => simp [insertByHead]
  | cons c' rest ih =>
    unfold insertByHead; split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hlt) fun hx' => ?_,
        htail.2⟩
      have hc'_lt := (List.pairwise_cons.mp htail.2).1 x hx'
      cases c with | nil => simp [headLt] at hlt | cons _ _ => cases c' with
        | nil => simp [headLt] at hlt | cons _ _ => cases x with
          | nil => simp [headLt] at hc'_lt | cons _ _ => exact lt_trans hlt hc'_lt
    · refine List.pairwise_cons.mpr ⟨fun x hx =>
        (List.mem_cons.mp ((insertByHead_perm c rest).mem_iff.mp hx)).elim
          (fun he => he ▸ (hhead_ne c' List.mem_cons_self).elim (absurd · hlt) id)
          ((List.pairwise_cons.mp htail.2).1 x), ?_⟩
      exact ih ⟨fun x hx => htail.1 x (List.mem_cons_of_mem c' hx), (List.pairwise_cons.mp htail.2).2⟩
        (fun x hx => hhead_ne x (List.mem_cons_of_mem c' hx))

/-- Locate the last clow in `C` failing `IsDisjointCycles`, returning `(prefix, bad, cleanTail)`. -/
noncomputable def findLastBad {n : ℕ} :
    List (List (Fin n)) → Option (List (List (Fin n)) × List (Fin n) × List (List (Fin n)))
  | [] => none
  | c :: tail =>
    match findLastBad tail with
    | some (pre, bad, post) => some (c :: pre, bad, post)
    | none =>
      open Classical in
      if c.Nodup ∧ ∀ c' ∈ tail, List.Disjoint c c' then none
      else some ([], c, tail)

private theorem findLastBad_none_iff {n : ℕ} (C : List (List (Fin n))) :
    findLastBad C = none ↔ IsDisjointCycles C := by
  classical
  induction C with
  | nil => simp [findLastBad, IsDisjointCycles]
  | cons c tail ih =>
    simp only [findLastBad, isDisjointCycles_cons]
    cases h : findLastBad tail with
    | some p => have hn : ¬ IsDisjointCycles tail := fun hd => by rw [ih.mpr hd] at h; contradiction
                simp [hn]
    | none =>
      have hd := ih.mp h
      by_cases hgood : c.Nodup ∧ ∀ c' ∈ tail, List.Disjoint c c' <;> simp [hgood, hd]

private theorem findLastBad_some_spec {n : ℕ} {C pre tail : List (List (Fin n))} {bad : List (Fin n)}
    (h : findLastBad C = some (pre, bad, tail)) :
    C = pre ++ bad :: tail ∧ IsDisjointCycles tail ∧
      ¬ (bad.Nodup ∧ ∀ c' ∈ tail, List.Disjoint bad c') := by
  classical
  induction C generalizing pre bad tail with
  | nil => simp [findLastBad] at h
  | cons c rest ih =>
    simp only [findLastBad] at h
    cases hr : findLastBad rest with
    | some p =>
      rcases p with ⟨p1, p2, p3⟩
      rw [hr] at h; cases h
      rcases ih hr with ⟨rfl, hd, hbad⟩; exact ⟨rfl, hd, hbad⟩
    | none =>
      rw [hr] at h
      split_ifs at h with hgood
      cases h
      exact ⟨rfl, (findLastBad_none_iff rest).mp hr, hgood⟩

private theorem findLastBad_append_bad_clean {n : ℕ} (pre : List (List (Fin n)))
    (bad : List (Fin n)) (tail : List (List (Fin n)))
    (htail : IsDisjointCycles tail)
    (hbad : ¬ (bad.Nodup ∧ ∀ c' ∈ tail, List.Disjoint bad c')) :
    findLastBad (pre ++ bad :: tail) = some (pre, bad, tail) := by
  classical
  induction pre with
  | nil => simp [findLastBad, (findLastBad_none_iff tail).mpr htail, hbad]
  | cons c pre' ih => simp [findLastBad, ih]

/-- Walk along `rest` of the bad clow `c = seen ++ rest` until the first collision, applying the
Mahajan-Vinay split (Case A) or splice (Case B). -/
def walkBad {n : ℕ} (tail : List (List (Fin n))) (seen rest : List (Fin n)) :
    List (List (Fin n)) :=
  match rest with
  | [] => seen :: tail
  | v :: tl =>
    match splitAtElem v seen with
    | some (s_pre, s_post) =>
      (s_pre ++ v :: tl) :: insertByHead (rotateToMin (v :: s_post)) tail
    | none =>
      match extractContaining v tail with
      | some (cj, tail') =>
        (seen ++ rotateToElem v cj ++ v :: tl) :: tail'
      | none =>
        walkBad tail (seen ++ [v]) tl

/-- Full Mahajan-Vinay involution on clow sequences. -/
noncomputable def mvInv {n : ℕ} (C : List (List (Fin n))) : List (List (Fin n)) :=
  match findLastBad C with
  | none => C
  | some (pre, c, tail) =>
    match c with
    | [] => C
    | v₀ :: tl => pre ++ walkBad tail [v₀] tl

private def GoodPrefix {n : ℕ} (tail : List (List (Fin n))) (seen : List (Fin n)) : Prop :=
  seen ≠ [] ∧ seen.Nodup ∧ ∀ c' ∈ tail, List.Disjoint seen c'

private theorem goodPrefix_append_one {n : ℕ} {tail : List (List (Fin n))} {seen : List (Fin n)}
    {v : Fin n} (hg : GoodPrefix tail seen) (hv_seen : v ∉ seen)
    (hv_tail : ∀ c' ∈ tail, v ∉ c') :
    GoodPrefix tail (seen ++ [v]) := by
  refine ⟨by simp, List.nodup_append.mpr ⟨hg.2.1, List.nodup_singleton v, ?_⟩, fun c' hc' x hxs hxc => ?_⟩
  · intro x hx1 y hy2 hxy; rw [List.mem_singleton] at hy2; rw [hxy, hy2] at hx1; exact hv_seen hx1
  · rcases List.mem_append.mp hxs with h1 | h2
    · exact hg.2.2 c' hc' h1 hxc
    · rw [List.mem_singleton] at h2; exact hv_tail c' hc' (h2 ▸ hxc)

private theorem walkBad_clean_advance {n : ℕ} (tail' : List (List (Fin n)))
    (s1 r1 post : List (Fin n)) (hs1_ne : s1 ≠ [])
    (hnd_full : (s1 ++ r1).Nodup)
    (hdisj_full : ∀ x ∈ tail', List.Disjoint (s1 ++ r1) x) :
    walkBad tail' s1 (r1 ++ post) = walkBad tail' (s1 ++ r1) post := by
  induction r1 generalizing s1 with
  | nil => simp
  | cons u ur ih =>
    simp only [List.cons_append, walkBad]
    have hu_s1 : u ∉ s1 := fun hum =>
      (List.nodup_append.mp hnd_full).2.2 u hum u List.mem_cons_self rfl
    rw [(splitAtElem_none_iff u s1).mpr hu_s1]
    have hu_tail' : ∀ x ∈ tail', u ∉ x := fun x hx hux =>
      hdisj_full x hx (List.mem_append_right _ List.mem_cons_self) hux
    rw [(extractContaining_none_iff u tail').mpr hu_tail']
    have heq1 : (s1 ++ [u]) ++ ur = s1 ++ u :: ur := by simp [List.append_assoc]
    have h1 := ih (s1 ++ [u]) (by simp) (by simpa [heq1] using hnd_full)
      (fun x hx => by simpa [heq1] using hdisj_full x hx)
    simpa [List.append_assoc] using h1

private theorem walkBad_preserves_and_invol {n : ℕ} (tail : List (List (Fin n)))
    (htail_cl : ∀ c' ∈ tail, IsClow c') (htail_pw : tail.Pairwise headLt)
    (htail_dj : IsDisjointCycles tail)
    (seen rest : List (Fin n)) (hg : GoodPrefix tail seen)
    (hclow : IsClow (seen ++ rest))
    (hhead_lt : ∀ c' ∈ tail, headLt (seen ++ rest) c')
    (hbad : ¬ ((seen ++ rest).Nodup ∧ ∀ c' ∈ tail, List.Disjoint (seen ++ rest) c')) :
    let res := walkBad tail seen rest
    ∃ c' tail', res = c' :: tail' ∧ IsClow c' ∧
      (∀ x ∈ tail', IsClow x) ∧ tail'.Pairwise headLt ∧ IsDisjointCycles tail' ∧
      (∀ x ∈ tail', headLt c' x) ∧ (c'.head? = seen.head?) ∧
      (¬ (c'.Nodup ∧ ∀ x ∈ tail', List.Disjoint c' x)) ∧
      ((res.map clowEdges).flatten.Perm (clowEdges (seen ++ rest) ++ (tail.map clowEdges).flatten)) ∧
      (res.length = tail.length + 2 ∨ tail.length + 1 = res.length + 1) ∧
      (∀ v0 tl0, c' = v0 :: tl0 → walkBad tail' [v0] tl0 = (seen ++ rest) :: tail) := by
  induction rest generalizing seen with
  | nil => exfalso; simp only [List.append_nil] at hbad; exact hbad ⟨hg.2.1, hg.2.2⟩
  | cons v tl ih =>
    simp only [walkBad]
    cases hs : splitAtElem v seen with
    | some sp =>
      rcases sp with ⟨s_pre, s_post⟩
      rcases splitAtElem_some hs with ⟨hseen_eq, hv_spre⟩
      have hspre_ne : s_pre ≠ [] := fun hnil => by
        rw [hnil, List.nil_append] at hseen_eq; rw [hseen_eq] at hclow
        exact lt_irrefl v (hclow v (List.mem_append_right _ List.mem_cons_self))
      let loop := v :: s_post
      let c_new := rotateToMin loop
      let c' := s_pre ++ v :: tl
      let tail' := insertByHead c_new tail
      have hloop_nd : loop.Nodup := by
        rw [hseen_eq] at hg; exact (List.nodup_append.mp hg.2.1).2.1
      have hloop_disj_tail : ∀ x ∈ tail, List.Disjoint loop x := fun x hx u hul hux =>
        hg.2.2 x hx (hseen_eq ▸ List.mem_append_right _ hul) hux
      have hc_new_perm : c_new.Perm loop := rotateToElem_perm _ loop
      have hc_new_cl : IsClow c_new := rotateToMin_isClow (by simp [loop]) hloop_nd
      have hc_new_nd : c_new.Nodup := hc_new_perm.nodup_iff.mpr hloop_nd
      have hc_new_disj_tail : ∀ x ∈ tail, List.Disjoint c_new x := fun x hx u hu1 hu2 =>
        hloop_disj_tail x hx (hc_new_perm.mem_iff.mp hu1) hu2
      cases hsp1 : s_pre with
      | nil => exact absurd hsp1 hspre_ne
      | cons a pre_tl =>
        have ha_head : seen ++ v :: tl = a :: (pre_tl ++ v :: s_post ++ v :: tl) := by
          rw [hseen_eq, hsp1]; simp [List.append_assoc]
        have ha_c' : c' = a :: (pre_tl ++ v :: tl) := by dsimp [c']; rw [hsp1]; simp
        have hc'_cl : IsClow c' := by
          rw [ha_c']
          intro u hu
          rw [ha_head] at hclow
          exact hclow u (by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto)
        have hc'_lt_cnew : headLt c' c_new := by
          have hv0_lt_loop : ∀ u ∈ loop, a < u := fun u hu => by
            rw [ha_head] at hclow
            exact hclow u (by
              simp only [List.mem_append, List.mem_cons] at hu ⊢
              exact (List.mem_cons.mp hu).elim (fun h => Or.inl (Or.inr (Or.inl h)))
                fun h => Or.inl (Or.inr (Or.inr h)))
          cases hcneq : c_new with
          | nil => have hlen := hc_new_perm.length_eq; rw [hcneq] at hlen; simp [loop] at hlen
          | cons nh _ => rw [ha_c']; exact hv0_lt_loop nh (hc_new_perm.mem_iff.mp (hcneq ▸ List.mem_cons_self))
        have hcnew_head_ne : ∀ x ∈ tail, headLt c_new x ∨ headLt x c_new := fun x hx => by
          have hdisj := hc_new_disj_tail x hx
          cases hcneq : c_new with
          | nil => have hlen := hc_new_perm.length_eq; rw [hcneq] at hlen; simp [loop] at hlen
          | cons m _ =>
            have hxcl := htail_cl x hx
            cases x with | nil => simp [IsClow] at hxcl | cons b _ =>
              exact lt_or_gt_of_ne fun heq => hdisj (hcneq ▸ List.mem_cons_self) (heq ▸ List.mem_cons_self)
        have htail'_cl_seq := insertByHead_isClowSeq hc_new_cl ⟨htail_cl, htail_pw⟩ hcnew_head_ne
        have htail'_dj : IsDisjointCycles tail' :=
          ⟨fun x hx => (List.mem_cons.mp ((insertByHead_perm c_new tail).mem_iff.mp hx)).elim
            (· ▸ hc_new_nd) (htail_dj.1 x),
           ((insertByHead_perm c_new tail).pairwise_iff (fun {x y} hxy => hxy.symm)).mpr
             (List.pairwise_cons.mpr ⟨hc_new_disj_tail, htail_dj.2⟩)⟩
        have hnot_dj' : ¬ (c'.Nodup ∧ ∀ x ∈ tail', List.Disjoint c' x) := fun hgood =>
          hgood.2 c_new ((insertByHead_perm c_new tail).mem_iff.mpr List.mem_cons_self)
            (List.mem_append_right _ List.mem_cons_self) (hc_new_perm.mem_iff.mpr List.mem_cons_self)
        have hedge_perm : ((c' :: tail').map clowEdges).flatten.Perm
            (clowEdges (seen ++ v :: tl) ++ (tail.map clowEdges).flatten) := by
          simp only [List.map_cons, List.flatten_cons]
          have h1 : (clowEdges (seen ++ v :: tl)).Perm (clowEdges c' ++ clowEdges loop) := by
            rw [hseen_eq]
            simpa [List.append_assoc, c', loop] using clowEdges_splice_perm s_pre v s_post tl
          have h2 : (clowEdges c_new).Perm (clowEdges loop) := clowEdges_rotateToElem_perm _ loop
          have h3 : (tail'.map clowEdges).flatten.Perm ((c_new :: tail).map clowEdges).flatten :=
            List.Perm.flatten ((insertByHead_perm c_new tail).map clowEdges)
          have ha1 := List.Perm.append_left (clowEdges c')
            (h3.trans (List.Perm.append_right (tail.map clowEdges).flatten h2))
          have ha2 : (clowEdges c' ++ (clowEdges loop ++ (tail.map clowEdges).flatten)).Perm
              ((clowEdges c' ++ clowEdges loop) ++ (tail.map clowEdges).flatten) := by
            rw [List.append_assoc]
          exact ha1.trans (ha2.trans (List.Perm.append_right _ h1.symm))
        have hres_eq : (match some (a :: pre_tl, s_post) with
            | some (s_pre, s_post) => (s_pre ++ v :: tl) :: insertByHead (rotateToMin (v :: s_post)) tail
            | none => match extractContaining v tail with
              | some (cj, tail') => (seen ++ rotateToElem v cj ++ v :: tl) :: tail'
              | none => walkBad tail (seen ++ [v]) tl) = c' :: tail' := by
          dsimp only [c', tail', c_new, loop]; rw [hsp1]
        rw [hres_eq]
        refine ⟨c', tail', rfl, hc'_cl, htail'_cl_seq.1, htail'_cl_seq.2, htail'_dj, ?_, ?_, hnot_dj',
          hedge_perm, Or.inl (show (c' :: tail').length = tail.length + 2 by simp [tail', insertByHead_length]), ?_⟩
        · intro x hx
          rcases List.mem_cons.mp ((insertByHead_perm c_new tail).mem_iff.mp hx) with rfl | hxt
          · exact hc'_lt_cnew
          · have hxlt := hhead_lt x hxt; rw [ha_head] at hxlt; rw [ha_c']
            cases x with | nil => exact absurd hxlt (by simp [headLt]) | cons x0 xtl => exact hxlt
        · rw [ha_c', hseen_eq, hsp1]; simp
        · intro v0 tl0 hc'eq
          have hv0 : v0 = a := by rw [ha_c'] at hc'eq; exact (List.cons.inj hc'eq).1.symm
          have htl0 : tl0 = pre_tl ++ v :: tl := by rw [ha_c'] at hc'eq; exact (List.cons.inj hc'eq).2.symm
          rw [hv0, htl0]
          have heq_s : [a] ++ pre_tl = s_pre := by rw [hsp1]; rfl
          have hnd_sp1 : ([a] ++ pre_tl).Nodup := by
            rw [heq_s]; rw [hseen_eq] at hg; exact (List.nodup_append.mp hg.2.1).1
          have hdisj_sp1 : ∀ x ∈ tail', List.Disjoint ([a] ++ pre_tl) x := fun x hx u hu1 hu2 => by
            have hu_sp1 : u ∈ s_pre := heq_s ▸ hu1
            rcases List.mem_cons.mp ((insertByHead_perm c_new tail).mem_iff.mp hx) with rfl | hxt
            · rw [hseen_eq] at hg
              exact (List.nodup_append.mp hg.2.1).2.2 u hu_sp1 u (hc_new_perm.mem_iff.mp hu2) rfl
            · exact hg.2.2 x hxt (hseen_eq ▸ List.mem_append_left _ hu_sp1) hu2
          have hstep := walkBad_clean_advance tail' [a] pre_tl (v :: tl) (by simp) hnd_sp1 hdisj_sp1
          rw [heq_s] at hstep; rw [hstep]; simp only [walkBad]
          rw [(splitAtElem_none_iff v s_pre).mpr hv_spre]
          have hv_tail : ∀ x ∈ tail, v ∉ x := fun x hx hvx =>
            hg.2.2 x hx (hseen_eq ▸ List.mem_append_right _ List.mem_cons_self) hvx
          rw [extractContaining_insertByHead (hc_new_perm.mem_iff.mpr List.mem_cons_self) hv_tail]
          dsimp only [c_new, loop]
          rw [rotateToElem_rotateToMin (by simp) List.mem_cons_self hloop_nd]
          rw [show rotateToElem v (v :: s_post) = v :: s_post by simp [rotateToElem, splitAtElem], ← hseen_eq]
    | none =>
      have hv_seen : v ∉ seen := (splitAtElem_none_iff v seen).mp hs
      cases hex : extractContaining v tail with
      | some cp =>
        rcases cp with ⟨cj, tail'⟩
        rcases extractContaining_some_perm hex with ⟨hv_cj, hperm_tail⟩
        have hcj_mem : cj ∈ tail := hperm_tail.mem_iff.mp List.mem_cons_self
        have hcj_cl : IsClow cj := htail_cl cj hcj_mem
        have hcj_nd : cj.Nodup := htail_dj.1 cj hcj_mem
        have htail'_cl : ∀ x ∈ tail', IsClow x := fun x hx =>
          htail_cl x (hperm_tail.mem_iff.mp (List.mem_cons_of_mem cj hx))
        have htail'_pw : tail'.Pairwise headLt := extractContaining_pairwise htail_pw hex
        have htail'_dj : IsDisjointCycles tail' :=
          ⟨fun x hx => htail_dj.1 x (hperm_tail.mem_iff.mp (List.mem_cons_of_mem cj hx)),
           (List.pairwise_cons.mp ((hperm_tail.symm.pairwise_iff (fun {a b} hab => hab.symm)).mp htail_dj.2)).2⟩
        have hcj_disj_tail' : ∀ x ∈ tail', List.Disjoint cj x :=
          (List.pairwise_cons.mp ((hperm_tail.symm.pairwise_iff (fun {a b} hab => hab.symm)).mp htail_dj.2)).1
        let cj_rot := rotateToElem v cj
        have hcj_rot_perm : cj_rot.Perm cj := rotateToElem_perm v cj
        have hcj_rot_cons : ∃ r_tail, cj_rot = v :: r_tail := by
          have hsp : ∃ p₁ p₂, splitAtElem v cj = some (p₁, p₂) := by
            cases h : splitAtElem v cj with
            | none => exact absurd ((splitAtElem_none_iff v cj).mp h) (not_not.mpr hv_cj)
            | some p => exact ⟨p.1, p.2, rfl⟩
          rcases hsp with ⟨p₁, p₂, hsp⟩
          exact ⟨p₂ ++ p₁, by simp [cj_rot, rotateToElem, hsp]⟩
        rcases hcj_rot_cons with ⟨r_tail, hcj_rot_eq⟩
        let c'' := seen ++ cj_rot ++ v :: tl
        cases hsn : seen with
        | nil => exact absurd hsn hg.1
        | cons a seen_tl =>
          have ha_orig : seen ++ v :: tl = a :: (seen_tl ++ v :: tl) := by rw [hsn]; rfl
          have ha_c'' : c'' = a :: (seen_tl ++ cj_rot ++ v :: tl) := by
            dsimp [c'']; rw [hsn]; simp [List.append_assoc]
          have hc''_cl : IsClow c'' := by
            rw [ha_c'']; intro u hu
            simp only [List.mem_append, List.mem_cons] at hu
            rcases hu with (h1 | h2) | huv | h3
            · rw [ha_orig] at hclow; exact hclow u (List.mem_append_left _ h1)
            · have hucj : u ∈ cj := hcj_rot_perm.mem_iff.mp h2
              have hlt_acj : headLt (seen ++ v :: tl) cj := hhead_lt cj hcj_mem
              rw [ha_orig] at hlt_acj
              cases hcj_c : cj with
              | nil => simp [hcj_c, IsClow] at hcj_cl
              | cons b btl =>
                rw [hcj_c] at hlt_acj hucj hcj_cl
                exact (List.mem_cons.mp hucj).elim (· ▸ hlt_acj) fun hub => lt_trans hlt_acj (hcj_cl u hub)
            · rw [ha_orig] at hclow; rw [huv]; exact hclow v (List.mem_append_right _ List.mem_cons_self)
            · rw [ha_orig] at hclow; exact hclow u (List.mem_append_right _ (List.mem_cons_of_mem v h3))
          have hc''_lt : ∀ x ∈ tail', headLt c'' x := fun x hx => by
            have hxlt := hhead_lt x (hperm_tail.mem_iff.mp (List.mem_cons_of_mem cj hx))
            rw [ha_orig] at hxlt; rw [ha_c'']
            cases x with | nil => exact absurd hxlt (by simp [headLt]) | cons x0 xtl => exact hxlt
          have hnot_dj'' : ¬ (c''.Nodup ∧ ∀ x ∈ tail', List.Disjoint c'' x) := fun hgood => by
            have hnd_c'' := hgood.1
            dsimp [c''] at hnd_c''
            rw [hcj_rot_eq] at hnd_c''
            exact (List.nodup_append.mp hnd_c'').2.2 v
              (List.mem_append_right _ List.mem_cons_self) v List.mem_cons_self rfl
          have hedge_perm : ((c'' :: tail').map clowEdges).flatten.Perm
              (clowEdges (seen ++ v :: tl) ++ (tail.map clowEdges).flatten) := by
            simp only [List.map_cons, List.flatten_cons]
            have h1 : (clowEdges c'').Perm (clowEdges (seen ++ v :: tl) ++ clowEdges cj_rot) := by
              change (clowEdges (seen ++ cj_rot ++ v :: tl)).Perm _
              rw [hcj_rot_eq]; exact clowEdges_splice_perm seen v r_tail tl
            have h2 : (clowEdges cj_rot).Perm (clowEdges cj) := clowEdges_rotateToElem_perm v cj
            have h3 : (tail.map clowEdges).flatten.Perm (clowEdges cj ++ (tail'.map clowEdges).flatten) :=
              List.Perm.flatten (hperm_tail.symm.map clowEdges)
            have ha1 := List.Perm.append_right (tail'.map clowEdges).flatten
              (h1.trans (List.Perm.append_left _ h2))
            rw [List.append_assoc] at ha1
            exact ha1.trans (List.Perm.append_left _ h3.symm)
          have hlen_eq : tail.length + 1 = (c'' :: tail').length + 1 := by
            have := hperm_tail.length_eq; simp at this ⊢; omega
          have hres_eq : (match none (α := List (Fin n) × List (Fin n)) with
              | some (s_pre, s_post) => (s_pre ++ v :: tl) :: insertByHead (rotateToMin (v :: s_post)) tail
              | none => match some (cj, tail') with
                | some (cj, tail') => (a :: seen_tl ++ rotateToElem v cj ++ v :: tl) :: tail'
                | none => walkBad tail (a :: seen_tl ++ [v]) tl) = c'' :: tail' := by
            dsimp [c'', cj_rot]; rw [hsn]; simp [List.append_assoc]
          rw [hres_eq]
          refine ⟨c'', tail', rfl, hc''_cl, htail'_cl, htail'_pw, htail'_dj, hc''_lt, ?_, hnot_dj'',
            by simpa [← hsn] using hedge_perm, Or.inr hlen_eq, ?_⟩
          · dsimp only [c'']; simp [hsn]
          · intro v0 tl0 hc''eq
            have hv0 : v0 = a := by rw [ha_c''] at hc''eq; exact (List.cons.inj hc''eq).1.symm
            have htl0 : tl0 = seen_tl ++ cj_rot ++ v :: tl := by
              rw [ha_c''] at hc''eq; exact (List.cons.inj hc''eq).2.symm
            rw [hv0, htl0]
            have heq_pre : [a] ++ (seen_tl ++ cj_rot) = seen ++ cj_rot := by
              rw [hsn]; rfl
            have hpre_nd : ([a] ++ (seen_tl ++ cj_rot)).Nodup := by
              rw [heq_pre]
              refine List.nodup_append.mpr ⟨hg.2.1, hcj_rot_perm.nodup_iff.mpr hcj_nd, fun x hx1 y hx2 heq => ?_⟩
              exact hg.2.2 cj hcj_mem hx1 (hcj_rot_perm.mem_iff.mp (heq ▸ hx2))
            have hpre_disj : ∀ x ∈ tail', List.Disjoint ([a] ++ (seen_tl ++ cj_rot)) x := fun x hx u hu1 hu2 => by
              rw [heq_pre] at hu1
              rcases List.mem_append.mp hu1 with hus | huc
              · exact hg.2.2 x (hperm_tail.mem_iff.mp (List.mem_cons_of_mem cj hx)) hus hu2
              · exact hcj_disj_tail' x hx (hcj_rot_perm.mem_iff.mp huc) hu2
            have hstep := walkBad_clean_advance tail' [a] (seen_tl ++ cj_rot) (v :: tl) (by simp)
              hpre_nd hpre_disj
            rw [heq_pre] at hstep
            rw [hstep]
            simp only [walkBad]
            rw [show splitAtElem v (seen ++ cj_rot) = some (seen, r_tail) by
              rw [hcj_rot_eq]; exact splitAtElem_eq_some rfl hv_seen]
            dsimp only
            rw [show rotateToMin (v :: r_tail) = cj by
              rw [← hcj_rot_eq]; exact rotateToMin_rotateToElem hcj_cl hcj_nd hv_cj]
            rw [insertByHead_extractContaining htail_pw hex]
            rw [hsn]
      | none =>
        have hv_tail : ∀ c' ∈ tail, v ∉ c' := (extractContaining_none_iff v tail).mp hex
        have res_ih := ih (seen ++ [v]) (goodPrefix_append_one hg hv_seen hv_tail)
          (by simpa [List.append_assoc] using hclow)
          (fun c' hc' => by simpa [List.append_assoc] using hhead_lt c' hc')
          (by simpa [List.append_assoc] using hbad)
        have hhead_app : (seen ++ [v]).head? = seen.head? := by
          cases hsn : seen with | nil => exact absurd hsn hg.1 | cons _ _ => simp
        rcases res_ih with ⟨c', tail', hres, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        exact ⟨c', tail', hres, h1, h2, h3, h4, h5, h6.trans hhead_app, h7,
          by simpa [List.append_assoc] using h8, h9, fun v0 tl0 heq => by
            simpa [List.append_assoc] using h10 v0 tl0 heq⟩

/-- **Lemma 5.5 (`lem5_5_mv_involution_cancel`):**
The signed sum over all non-disjoint clow sequences in `C_{n, d, 0}` cancels identically in
every characteristic via the Mahajan-Vinay involution `mvInv`. -/
theorem lem5_5_mv_involution_cancel {K : Type*} [CommRing K] {sigma : Type*}
    {n d : ℕ} (hn : 1 ≤ n) (A : Fin n → Fin n → MvPolynomial sigma K) :
    ∑ C ∈ (clowSeqZeroFinset n d).filter (fun C => ¬ IsDisjointCycles C),
      ((-1 : ℤ) ^ (d + C.length) : K) • clowSeqPoly K A C = 0 := by
  classical
  let badFin := (clowSeqZeroFinset n d).filter (fun C => ¬ IsDisjointCycles C)
  have hspec : ∀ C ∈ badFin,
      mvInv C ∈ badFin ∧ (mvInv C).length ≠ C.length ∧
      ((mvInv C).length + C.length) % 2 = 1 ∧
      clowSeqPoly K A (mvInv C) = clowSeqPoly K A C ∧
      mvInv (mvInv C) = C := by
    intro C hC
    rw [Finset.mem_filter] at hC
    rcases hC with ⟨hC_zero, hC_notdj⟩
    have hflb : ∃ pre bad tail, findLastBad C = some (pre, bad, tail) := by
      cases h : findLastBad C with
      | none => exact absurd ((findLastBad_none_iff C).mp h) hC_notdj
      | some p => exact ⟨p.1, p.2.1, p.2.2, rfl⟩
    rcases hflb with ⟨pre, bad, tail, hflb_eq⟩
    rcases findLastBad_some_spec hflb_eq with ⟨hC_eq, htail_dj, hbad_not⟩
    have hC_zero_copy := hC_zero
    simp only [clowSeqZeroFinset, Finset.mem_filter, mem_clowSeqFinset] at hC_zero
    rcases hC_zero with ⟨⟨hC_seq, hC_sum⟩, c0, hc0, _, h0c0⟩
    have hbad_mem : bad ∈ C := hC_eq ▸ List.mem_append_right _ List.mem_cons_self
    have hbad_clow : IsClow bad := hC_seq.1 bad hbad_mem
    cases hbad_cons : bad with
    | nil => rw [hbad_cons] at hbad_clow; simp [IsClow] at hbad_clow
    | cons v₀ tl =>
      have hpw_suffix : (bad :: tail).Pairwise headLt := by
        have hpw := hC_seq.2; rw [hC_eq] at hpw; exact (List.pairwise_append.mp hpw).2.1
      have htail_pw : tail.Pairwise headLt := (List.pairwise_cons.mp hpw_suffix).2
      have htail_cl : ∀ x ∈ tail, IsClow x := fun x hx =>
        hC_seq.1 x (hC_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem bad hx))
      have hhead_lt : ∀ x ∈ tail, headLt ([v₀] ++ tl) x := fun x hx => by
        rw [List.singleton_append, ← hbad_cons]; exact (List.pairwise_cons.mp hpw_suffix).1 x hx
      have hg0 : GoodPrefix tail [v₀] := by
        refine ⟨by simp, List.nodup_singleton v₀, fun x hx => ?_⟩
        have hxcl := htail_cl x hx
        cases x with
        | nil => simp [IsClow] at hxcl
        | cons u utl =>
          have hlt : v₀ < u := hhead_lt (u :: utl) hx
          intro y hy1 hy2; rw [List.mem_singleton] at hy1; subst hy1
          rcases List.mem_cons.mp hy2 with rfl | hyutl
          · exact lt_irrefl _ hlt
          · exact lt_irrefl _ (lt_trans hlt (hxcl y hyutl))
      obtain ⟨c', tail', hwb_eq, hc'_cl, htail'_cl, htail'_pw, htail'_dj, hc'_lt,
        hc'_head, hnot_dj', hedge_perm, hlen_cases, hwb_invol⟩ :=
        walkBad_preserves_and_invol tail htail_cl htail_pw htail_dj [v₀] tl hg0
          (by simpa [hbad_cons] using hbad_clow) hhead_lt (by simpa [hbad_cons] using hbad_not)
      have hinv_eq : mvInv C = pre ++ c' :: tail' := by simp only [mvInv, hflb_eq, hbad_cons, hwb_eq]
      have hedge_full : ((mvInv C).map clowEdges).flatten.Perm (C.map clowEdges).flatten := by
        rw [hinv_eq, hC_eq, List.map_append, List.flatten_append, List.map_append, List.flatten_append]
        exact List.Perm.append_left _ (hwb_eq ▸ (by simpa [hbad_cons] using hedge_perm))
      have hsum_eq : ((mvInv C).map List.length).sum = d := by
        have hl := hedge_full.length_eq
        have hlen_fn : ∀ L : List (List (Fin n)),
            (L.map clowEdges).flatten.length = (L.map List.length).sum := fun L => by
          rw [List.length_flatten, List.map_map]; congr 1; exact List.map_congr_left fun x _ => length_clowEdges x
        rw [hlen_fn, hlen_fn, hC_sum] at hl; exact hl
      have hpw_pre_suffix : (pre ++ bad :: tail).Pairwise headLt := hC_eq ▸ hC_seq.2
      have hpre_cross : ∀ p ∈ pre, headLt p c' := fun p hp => by
        have hlt_pb := (List.pairwise_append.mp hpw_pre_suffix).2.2 p hp bad List.mem_cons_self
        cases hc'eq : c' with
        | nil => simp [hc'eq, IsClow] at hc'_cl
        | cons a1 tl1 =>
          rw [hc'eq] at hc'_head; simp only [List.head?_cons, Option.some.injEq] at hc'_head
          subst hc'_head
          cases p with
          | nil => simp [headLt] at hlt_pb
          | cons _ _ => exact (by simpa [hbad_cons, headLt] using hlt_pb : _ < _)
      have hinv_seq : IsClowSeq (mvInv C) := by
        rw [hinv_eq]
        refine ⟨fun c hc => (List.mem_append.mp hc).elim
          (fun h1 => hC_seq.1 c (hC_eq ▸ List.mem_append_left _ h1))
          (fun h2 => (List.mem_cons.mp h2).elim (· ▸ hc'_cl) (htail'_cl c)),
          List.pairwise_append.mpr ⟨(List.pairwise_append.mp hpw_pre_suffix).1,
            List.pairwise_cons.mpr ⟨hc'_lt, htail'_pw⟩, fun p hp x hx => ?_⟩⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hpre_cross p hp
        · have h1 := hpre_cross p hp; have h2 := hc'_lt x hxt
          cases p with | nil => simp [headLt] at h1 | cons _ _ => cases c' with
            | nil => simp [headLt] at h1 | cons _ _ => cases x with
              | nil => simp [headLt] at h2 | cons _ _ => exact lt_trans h1 h2
      have h0_in_inv : ∃ c ∈ mvInv C, ∃ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ c := by
        obtain ⟨tl0, _, hC_hd, _⟩ := clowSeqZero_eq_head_zero_cons (hn := hn) hC_zero_copy
        cases pre with
        | nil =>
          rw [List.nil_append] at hC_eq
          have hv0_eq : v₀ = ⟨0, hn⟩ :=
            (List.cons.inj (hbad_cons.symm.trans (List.cons.inj (hC_eq.symm.trans hC_hd)).1)).1
          subst hv0_eq
          cases hc'eq : c' with
          | nil => simp [hc'eq, IsClow] at hc'_cl
          | cons a1 tl1 =>
            rw [hc'eq] at hc'_head; simp only [List.head?_cons, Option.some.injEq] at hc'_head
            subst hc'_head
            exact ⟨c', hinv_eq ▸ List.mem_append_right _ List.mem_cons_self, hn,
              hc'eq ▸ List.mem_cons_self⟩
        | cons p0 pre_tl =>
          have hp0_eq : p0 = ⟨0, hn⟩ :: tl0 := by
            rw [List.cons_append] at hC_eq; exact (List.cons.inj (hC_eq.symm.trans hC_hd)).1
          exact ⟨p0, hinv_eq ▸ List.mem_append_left _ List.mem_cons_self, hn,
            hp0_eq ▸ List.mem_cons_self⟩
      have hinv_notdj : ¬ IsDisjointCycles (mvInv C) := fun hdj => by
        rw [hinv_eq] at hdj
        exact hnot_dj' ⟨hdj.1 c' (List.mem_append_right _ List.mem_cons_self),
          (List.pairwise_cons.mp (List.pairwise_append.mp hdj.2).2.1).1⟩
      have hinv_mem : mvInv C ∈ badFin :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_clowSeqFinset.mpr ⟨hinv_seq, hsum_eq⟩, h0_in_inv⟩, hinv_notdj⟩
      have hlen_par : ((mvInv C).length + C.length) % 2 = 1 := by
        rw [hinv_eq, hC_eq, List.length_append, List.length_append, List.length_cons, List.length_cons]
        have hlen_wb : (c' :: tail').length = tail'.length + 1 := rfl
        rw [hwb_eq] at hlen_cases
        rcases hlen_cases with h | h <;> omega
      have hinv_inv : mvInv (mvInv C) = C := by
        have hflb' : findLastBad (mvInv C) = some (pre, c', tail') := by
          rw [hinv_eq]; exact findLastBad_append_bad_clean pre c' tail' htail'_dj hnot_dj'
        cases hc'eq : c' with
        | nil => simp [hc'eq, IsClow] at hc'_cl
        | cons a1 tl1 =>
          change (match findLastBad (mvInv C) with
            | none => mvInv C
            | some (p1, p2, p3) =>
              match p2 with | [] => mvInv C | v0 :: tl0 => p1 ++ walkBad p3 [v0] tl0) = C
          rw [hflb', hc'eq]; dsimp only
          rw [hwb_invol a1 tl1 hc'eq, List.singleton_append, ← hbad_cons, ← hC_eq]
      exact ⟨hinv_mem, by omega, hlen_par, clowSeqPoly_perm_edges A hedge_full, hinv_inv⟩
  refine Finset.sum_involution (fun C _ => mvInv C) ?_ ?_ ?_ ?_
  · intro C hC
    rcases hspec C hC with ⟨_, _, hpar, hpoly, _⟩
    rw [hpoly, ← add_smul]
    have hodd : ((-1 : ℤ) ^ (d + (mvInv C).length) + (-1 : ℤ) ^ (d + C.length)) = 0 := by
      have hp2 : (d + (mvInv C).length) % 2 = ((d + C.length) + 1) % 2 := by omega
      rw [neg_one_pow_eq_of_mod_two hp2, pow_succ]; ring
    have hodd' : (-1 : ℤ) ^ (d + C.length) + (-1 : ℤ) ^ (d + (mvInv C).length) = 0 := by
      rw [add_comm]; exact hodd
    have hoddK : ((-1 : ℤ) ^ (d + C.length) : K) + ((-1 : ℤ) ^ (d + (mvInv C).length) : K) = 0 := by
      simpa using congrArg (Int.cast : ℤ → K) hodd'
    rw [hoddK, zero_smul]
  · intro C hC _; exact fun heq => (hspec C hC).2.1 (congrArg List.length heq)
  · intro C hC; exact (hspec C hC).1
  · intro C hC; exact (hspec C hC).2.2.2.2

/-- Exact clow-sequence identity combining Lemma 5.4 and Lemma 5.5 (`C_{n, d, 0}`). -/
theorem homog_det_n_sub_one_eq_clow_sum {K : Type*} [CommRing K] {sigma : Type*}
    {n d : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → MvPolynomial sigma K}
    (hA : IsLinPolyMat K n A) :
    pHom K A d (n - 1) =
      ∑ C ∈ clowSeqZeroFinset n d,
        ((-1 : ℤ) ^ (d + C.length) : K) • clowSeqPoly K A C := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (clowSeqZeroFinset n d) IsDisjointCycles,
    ← lem5_4_homog_det_n_sub_one_disjoint hn hA, lem5_5_mv_involution_cancel hn A, add_zero]

/-! ## Section 5: Proposition 5.2, Lemma 5.3 & Main Theorem 1.5 -/

private theorem bRank_sum_finset_le {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {ι : Type*} (s : Finset ι) {k : ℕ} (f : ι → MvPolynomial sigma R) (b : ι → ℕ)
    (hh : ∀ i ∈ s, (f i).IsHomogeneous (2 * k))
    (hb : ∀ i ∈ s, bRank R k (f i) ≤ b i) :
    bRank R k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bRank_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := exists_hasBRankDecomp_of_isHomogeneous (hh a (Finset.mem_insert_self a s))
    have h2 := exists_hasBRankDecomp_of_isHomogeneous
      (Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma R (2 * k)) fun i hi =>
        hh i (Finset.mem_insert_of_mem hi))
    exact le_trans (bRank_add_le h1 h2)
      (Nat.add_le_add (hb a (Finset.mem_insert_self a s))
        (ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
          fun i hi => hb i (Finset.mem_insert_of_mem hi)))

private theorem bRank_sum_le_card_of_homog {R : Type*} [CommRing R] {sigma : Type*}
    {ι : Type*} (s : Finset ι) {k : ℕ} (l r : ι → MvPolynomial sigma R)
    (hl : ∀ i ∈ s, (l i).IsHomogeneous k) (hr : ∀ i ∈ s, (r i).IsHomogeneous k) :
    bRank R k (∑ i ∈ s, l i * r i) ≤ s.card := by
  classical
  let e : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  refine bRank_le_of_hasBRankDecomp ⟨fun j => l (e.symm j).1, fun j => r (e.symm j).1,
    fun j => hl _ (e.symm j).2, fun j => hr _ (e.symm j).2, ?_⟩
  rw [← Finset.sum_coe_sort s]
  exact (e.symm.sum_comp fun x : ↥s => l x.1 * r x.1).symm

/-- **Proposition 5.2 (`prop5_2_bRank_n_sub_one`, repaired `[YAB15-E5]`):**
For `1 <= k`, the bi-polynomial rank of `pHom K A (2 * k) (n - 1)` is at most
`n + 2 * (k - 1) * D ^ (k - 1)` (proved via the sharper bound `n + (k - 1) * D ^ (k - 1)`). -/
theorem prop5_2_bRank_n_sub_one {K : Type*} [Field K] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {n k : ℕ} (hk : 1 ≤ k)
    {A : Fin n → Fin n → MvPolynomial sigma K} (hA : IsLinPolyMat K n A) :
    bRank K k (pHom K A (2 * k) (n - 1)) ≤ n + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; rw [pHom_eq_zero_of_out_of_range hA (Or.inl (by omega)), bRank_zero]; exact Nat.zero_le _
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hn1 : 1 ≤ n := hn
  let zeroFin : Fin n := ⟨0, hn⟩
  let posFin : Finset (Fin n) := Finset.univ.filter fun u : Fin n => 0 < u.val
  have hpos_card : posFin.card = n - 1 := by
    have heq : posFin = Finset.univ.erase zeroFin := by
      ext u; simp only [posFin, zeroFin, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
      omega
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ zeroFin), Finset.card_univ, Fintype.card_fin]
  rw [homog_det_n_sub_one_eq_clow_sum hn1 hA]
  let firstLen : List (List (Fin n)) → ℕ | c₀ :: _ => c₀.length | [] => 0
  let S_lt := (clowSeqZeroFinset n (2 * k)).filter fun C => firstLen C < k
  let S_eq := (clowSeqZeroFinset n (2 * k)).filter fun C => firstLen C = k
  let S_gt := (clowSeqZeroFinset n (2 * k)).filter fun C => k < firstLen C
  have hpart1 :
      ∑ C ∈ clowSeqZeroFinset n (2 * k), ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C =
      (∑ C ∈ S_lt, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C) +
      (∑ C ∈ S_eq, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C) +
      (∑ C ∈ S_gt, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C) := by
    rw [← Finset.sum_filter_add_sum_filter_not (clowSeqZeroFinset n (2 * k)) (fun C => firstLen C < k)]
    have hsplit2 : (clowSeqZeroFinset n (2 * k)).filter (fun C => ¬ firstLen C < k) = S_eq ∪ S_gt := by
      ext C; by_cases h1 : C ∈ clowSeqZeroFinset n (2 * k) <;> simp [h1, S_eq, S_gt]; omega
    have hdisj2 : Disjoint S_eq S_gt := Finset.disjoint_left.mpr fun C h1 h2 => by
      simp only [Finset.mem_filter, S_eq, S_gt] at h1 h2; omega
    rw [hsplit2, Finset.sum_union hdisj2, add_assoc]
  rw [hpart1]
  let clowZeroExact (t : ℕ) : Finset (List (Fin n)) :=
    (exactLenLists posFin (t - 1)).image fun tl => zeroFin :: tl
  have h_bij_t : ∀ t, 1 ≤ t → t ≤ 2 * k →
      ∑ C ∈ (clowSeqZeroFinset n (2 * k)).filter (fun C => firstLen C = t),
        ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C =
      (∑ c₀ ∈ clowZeroExact t, clowPoly K A c₀) *
      (∑ C' ∈ clowSeqPosFinset n (2 * k - t),
        ((-1 : ℤ) ^ (2 * k + (C'.length + 1)) : K) • clowSeqPoly K A C') := by
    intro t ht1 ht2
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_smul_comm]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_ ?_
    · rintro ⟨c₀, C'⟩ hp
      simp only [Finset.mem_product, clowZeroExact, Finset.mem_image, mem_exactLenLists,
        clowSeqPosFinset, Finset.mem_filter, mem_clowSeqFinset] at hp
      rcases hp with ⟨⟨tl, ⟨htl_mem, htl_len⟩, rfl⟩, ⟨⟨hC', hC'_sum⟩, hC'_pos⟩⟩
      have hlen_c0 : (zeroFin :: tl).length = t := by simp [htl_len]; omega
      have hseq : IsClowSeq ((zeroFin :: tl) :: C') :=
        ⟨fun c hc => (List.mem_cons.mp hc).elim
          (fun he => he ▸ fun v hv => Fin.lt_def.mpr ((Finset.mem_filter.mp (htl_mem v hv)).2))
          (hC'.1 c),
         List.pairwise_cons.mpr ⟨fun c' hc' => by
           have hc'cl := hC'.1 c' hc'
           cases c' with | nil => simp [IsClow] at hc'cl | cons u _ => exact hC'_pos _ hc' u List.mem_cons_self,
          hC'.2⟩⟩
      have hsum : (((zeroFin :: tl) :: C').map List.length).sum = 2 * k := by
        simp [hlen_c0, hC'_sum]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_clowSeqFinset.mpr ⟨hseq, hsum⟩,
        ⟨zeroFin :: tl, List.mem_cons_self, hn, List.mem_cons_self⟩⟩, hlen_c0⟩
    · rintro ⟨c1, C1⟩ _ ⟨c2, C2⟩ _ heq; simp only [List.cons.injEq] at heq; exact Prod.ext heq.1 heq.2
    · intro C hC
      simp only [Finset.mem_filter] at hC
      obtain ⟨tl, C', rfl, htl_pos, hC'_mem, _⟩ := clowSeqZero_eq_head_zero_cons (hn := hn) hC.1
      have hlen_tl : tl.length + 1 = t := hC.2
      exact ⟨⟨zeroFin :: tl, C'⟩, Finset.mem_product.mpr ⟨Finset.mem_image.mpr
        ⟨tl, mem_exactLenLists.mpr ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, htl_pos v hv⟩,
          by omega⟩, rfl⟩, by simpa [hlen_tl] using hC'_mem⟩, rfl⟩
    · rintro ⟨c₀, C'⟩ _
      simp only [clowSeqPoly, List.map_cons, List.prod_cons, List.length_cons]
  have hL_hom : ∀ t, 1 ≤ t →
      (∑ c₀ ∈ clowZeroExact t, clowPoly K A c₀).IsHomogeneous t := fun t ht =>
    Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K t) fun c₀ hc₀ => by
      simp only [clowZeroExact, Finset.mem_image, mem_exactLenLists] at hc₀
      rcases hc₀ with ⟨tl, ⟨_, htl⟩, rfl⟩
      rw [← Nat.sub_add_cancel ht, ← htl]; exact clowPoly_isHomogeneous hA (zeroFin :: tl)
  have hR_hom : ∀ t, (∑ C' ∈ clowSeqPosFinset n (2 * k - t),
      ((-1 : ℤ) ^ (2 * k + (C'.length + 1)) : K) • clowSeqPoly K A C').IsHomogeneous (2 * k - t) :=
    fun t => Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K (2 * k - t)) fun C' hC' =>
      Submodule.smul_mem _ _ (by
        rw [← (mem_clowSeqFinset.mp (Finset.mem_filter.mp hC').1).2]
        exact clowSeqPoly_isHomogeneous hA C')
  have hS_lt_eq :
      ∑ C ∈ S_lt, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C =
      ∑ t ∈ Finset.Icc 1 (k - 1),
        ∑ C ∈ (clowSeqZeroFinset n (2 * k)).filter (fun C => firstLen C = t),
          ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext C
      simp only [S_lt, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun ⟨hC, hlt⟩ => let ⟨tl, C', heq, _⟩ := clowSeqZero_eq_head_zero_cons (hn := hn) hC
          ⟨tl.length + 1, ⟨by simp, by simp [heq, firstLen] at hlt; omega⟩, hC, by simp [heq, firstLen]⟩,
        fun ⟨t, ⟨_, ht2⟩, hC, heq⟩ => ⟨hC, by omega⟩⟩
    · exact fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 => by
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have h_bRank_lt :
      bRank K k (∑ C ∈ S_lt, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C) ≤
        (k - 1) * (Fintype.card sigma) ^ (k - 1) := by
    rw [hS_lt_eq]
    calc bRank K k _ ≤ ∑ t ∈ Finset.Icc 1 (k - 1), (Fintype.card sigma) ^ (k - 1) := by
          refine bRank_sum_finset_le _ _ _ (fun t ht => ?_) (fun t ht => ?_)
          · rw [Finset.mem_Icc] at ht
            rw [h_bij_t t ht.1 (by omega)]
            simpa [Nat.add_sub_cancel' (show t ≤ 2 * k by omega)] using
              (hL_hom t ht.1).mul (hR_hom t)
          · rw [Finset.mem_Icc] at ht
            rw [h_bij_t t ht.1 (by omega)]
            have hbp := le_trans (bRank_mul_le_of_homog (by omega : t ≤ k) (hL_hom t ht.1) (hR_hom t))
              (card_monomIdx_le_pow sigma (k - t))
            by_cases hD : Fintype.card sigma = 0
            · rw [hD, Nat.zero_pow (by omega)] at hbp
              rw [hD, Nat.zero_pow (by omega)]
              exact hbp
            · exact le_trans hbp (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hD) (by omega))
      _ = (k - 1) * (Fintype.card sigma) ^ (k - 1) := by simp
  have h_bRank_eq :
      bRank K k (∑ C ∈ S_eq, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C) ≤ 1 := by
    change bRank K k (∑ C ∈ (clowSeqZeroFinset n (2 * k)).filter (fun C => firstLen C = k), _) ≤ 1
    rw [h_bij_t k hk (by omega)]
    exact bRank_le_of_hasBRankDecomp ⟨fun _ => ∑ c₀ ∈ clowZeroExact k, clowPoly K A c₀,
      fun _ => ∑ C' ∈ clowSeqPosFinset n (2 * k - k),
        ((-1 : ℤ) ^ (2 * k + (C'.length + 1)) : K) • clowSeqPoly K A C',
      fun _ => hL_hom k hk, fun _ => by simpa [show 2 * k - k = k by omega] using hR_hom k, by simp⟩
  -- Midpoint factorization for `S_gt` grouped per midpoint vertex `v in posFin`.
  let midVert : List (List (Fin n)) → Option (Fin n)
    | c₀ :: _ => c₀[k]?
    | [] => none
  let L_mid (v : Fin n) : MvPolynomial sigma K :=
    ∑ pre ∈ exactLenLists posFin (k - 1), pathPoly K A (zeroFin :: pre ++ [v])
  let R_mid (v : Fin n) : MvPolynomial sigma K :=
    ∑ m ∈ Finset.range k, ∑ suf ∈ exactLenLists posFin m, ∑ C' ∈ clowSeqPosFinset n (k - 1 - m),
      ((-1 : ℤ) ^ (2 * k + (C'.length + 1)) : K) •
        (pathPoly K A (v :: suf ++ [zeroFin]) * clowSeqPoly K A C')
  have hS_gt_eq :
      ∑ C ∈ S_gt, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C =
      ∑ v ∈ posFin, L_mid v * R_mid v := by
    have hbi :
        ∑ C ∈ S_gt, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C =
        ∑ v ∈ posFin, ∑ C ∈ S_gt.filter (fun C => midVert C = some v),
          ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext C
        simp only [Finset.mem_biUnion, Finset.mem_filter, S_gt]
        constructor
        · intro ⟨hC, hgt⟩
          obtain ⟨tl, C', heq, htl_pos, _⟩ := clowSeqZero_eq_head_zero_cons (hn := hn) hC
          have hk_le : k ≤ tl.length := by simp [heq, firstLen] at hgt; omega
          have hv_mem : tl[k - 1]'(by omega) ∈ posFin :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htl_pos _ (List.getElem_mem _)⟩
          have hmid : midVert C = some (tl[k - 1]'(by omega)) := by
            rw [heq]; dsimp only [midVert]
            conv_lhs => rw [← Nat.sub_add_cancel hk, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by omega : k - 1 < tl.length)]
          exact ⟨_, hv_mem, ⟨hC, hgt⟩, hmid⟩
        · rintro ⟨v, _, hCgt, _⟩; exact hCgt
      · exact fun v1 _ v2 _ hne => Finset.disjoint_left.mpr fun C h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (Option.some.inj (h1.2.symm.trans h2.2))
    rw [hbi]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_pos : zeroFin < v := (Finset.mem_filter.mp hv).2
    simp_rw [L_mid, R_mid, Finset.sum_mul, Finset.mul_sum, mul_smul_comm]
    have hprod_expand :
        ∑ pre ∈ exactLenLists posFin (k - 1),
          ∑ m ∈ Finset.range k, ∑ suf ∈ exactLenLists posFin m, ∑ C' ∈ clowSeqPosFinset n (k - 1 - m),
            ((-1 : ℤ) ^ (2 * k + (C'.length + 1)) : K) •
              (pathPoly K A (zeroFin :: pre ++ [v]) *
                (pathPoly K A (v :: suf ++ [zeroFin]) * clowSeqPoly K A C')) =
        ∑ p ∈ (exactLenLists posFin (k - 1)) ×ˢ
            ((Finset.range k).sigma fun m => (exactLenLists posFin m) ×ˢ (clowSeqPosFinset n (k - 1 - m))),
          ((-1 : ℤ) ^ (2 * k + (p.2.2.2.length + 1)) : K) •
            (pathPoly K A (zeroFin :: p.1 ++ [v]) *
              (pathPoly K A (v :: p.2.2.1 ++ [zeroFin]) * clowSeqPoly K A p.2.2.2)) := by
      symm
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun pre _ => ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_product]
    symm
    rw [hprod_expand]
    refine Finset.sum_bij (fun p _ => (zeroFin :: p.1 ++ v :: p.2.2.1) :: p.2.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨pre, ⟨m, suf, C'⟩⟩ hp
      simp only [Finset.mem_product, Finset.mem_sigma, Finset.mem_range, mem_exactLenLists,
        clowSeqPosFinset, Finset.mem_filter, mem_clowSeqFinset] at hp
      rcases hp with ⟨⟨hpre_mem, hpre_len⟩, ⟨hm, ⟨⟨hsuf_mem, hsuf_len⟩, ⟨⟨hC'_seq, hC'_sum⟩, hC'_pos⟩⟩⟩⟩
      have hpos_elt : ∀ u ∈ pre ++ v :: suf, zeroFin < u := fun u hu => by
        rcases List.mem_append.mp hu with h1 | h2
        · exact (Finset.mem_filter.mp (hpre_mem u h1)).2
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hv_pos
          · exact (Finset.mem_filter.mp (hsuf_mem u h3)).2
      have hseq : IsClowSeq ((zeroFin :: pre ++ v :: suf) :: C') :=
        ⟨fun c hc => (List.mem_cons.mp hc).elim
          (fun he => he ▸ fun u hu => hpos_elt u hu) (hC'_seq.1 c),
         List.pairwise_cons.mpr ⟨fun c' hc' => by
           have hc'cl := hC'_seq.1 c' hc'
           cases c' with | nil => simp [IsClow] at hc'cl | cons u _ => exact hC'_pos _ hc' u List.mem_cons_self,
          hC'_seq.2⟩⟩
      have hsum : (((zeroFin :: pre ++ v :: suf) :: C').map List.length).sum = 2 * k := by
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append,
          hpre_len, hsuf_len, hC'_sum]
        omega
      have hmid : midVert ((zeroFin :: pre ++ v :: suf) :: C') = some v := by
        simp only [midVert]
        have hidx : (zeroFin :: pre ++ v :: suf)[k]? = (pre ++ v :: suf)[k - 1]? := by
          cases k with | zero => omega | succ k' => simp
        rw [hidx, List.getElem?_append_right (by omega), hpre_len]
        simp
      have hgt : k < firstLen ((zeroFin :: pre ++ v :: suf) :: C') := by
        simp only [firstLen, List.length_cons, List.length_append, hpre_len]
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_clowSeqFinset.mpr ⟨hseq, hsum⟩, ⟨_, List.mem_cons_self, hn, List.mem_cons_self⟩⟩, hgt⟩, hmid⟩
    · rintro ⟨pre₁, ⟨m₁, suf₁, C₁'⟩⟩ hp₁ ⟨pre₂, ⟨m₂, suf₂, C₂'⟩⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_sigma, Finset.mem_range, mem_exactLenLists] at hp₁ hp₂
      simp only [List.cons.injEq] at heq
      rcases heq with ⟨hc, rfl⟩
      have hap : pre₁ ++ v :: suf₁ = pre₂ ++ v :: suf₂ := (List.cons.inj hc).2
      have hpre_eq : pre₁ = pre₂ ∧ v :: suf₁ = v :: suf₂ :=
        List.append_inj hap (by rw [hp₁.1.2, hp₂.1.2])
      have hsuf_eq : suf₁ = suf₂ := (List.cons.inj hpre_eq.2).2
      have hm_eq : m₁ = m₂ := by rw [← hp₁.2.2.1.2, hsuf_eq, hp₂.2.2.1.2]
      subst hm_eq
      exact Prod.ext hpre_eq.1 (congrArg (Sigma.mk _) (Prod.ext hsuf_eq rfl))
    · intro C hC
      simp only [Finset.mem_filter, S_gt] at hC
      rcases hC with ⟨⟨hC_mem, hC_gt⟩, hC_mid⟩
      obtain ⟨tl, C', rfl, htl_pos, hC'_mem, hsum⟩ := clowSeqZero_eq_head_zero_cons (hn := hn) hC_mem
      have hk_le : k ≤ tl.length := by simp only [firstLen, List.length_cons] at hC_gt; omega
      have hv_eq : tl[k - 1] = v := by
        simp only [midVert] at hC_mid
        conv at hC_mid => lhs; rw [← Nat.sub_add_cancel hk, List.getElem?_cons_succ,
          List.getElem?_eq_getElem (by omega : k - 1 < tl.length)]
        exact Option.some.inj hC_mid
      have htl_split : tl = tl.take (k - 1) ++ v :: tl.drop k := by
        have hdrop : tl.drop (k - 1) = tl[k - 1] :: tl.drop (k - 1 + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hka : k - 1 + 1 = k := Nat.sub_add_cancel hk
        have htd := List.take_append_drop (k - 1) tl
        rw [hdrop, hka, hv_eq] at htd
        exact htd.symm
      let pre := tl.take (k - 1)
      let suf := tl.drop k
      have hpre_len : pre.length = k - 1 := by simp [pre]; omega
      have hsuf_len : suf.length = tl.length - k := by simp [suf]
      have hC'_sum : (C'.map List.length).sum = 2 * k - (tl.length + 1) := by
        have := (mem_clowSeqFinset.mp (Finset.mem_filter.mp hC'_mem).1).2
        omega
      have hm_lt : suf.length < k := by
        have := (mem_clowSeqFinset.mp (Finset.mem_filter.mp hC'_mem).1).2
        omega
      have hC'_mem' : C' ∈ clowSeqPosFinset n (k - 1 - suf.length) := by
        have heq_idx : 2 * k - (tl.length + 1) = k - 1 - suf.length := by omega
        simpa [heq_idx] using hC'_mem
      refine ⟨⟨pre, ⟨suf.length, suf, C'⟩⟩, ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨mem_exactLenLists.mpr ⟨fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htl_pos u (List.take_subset _ _ hu)⟩, hpre_len⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm_lt,
            Finset.mem_product.mpr ⟨mem_exactLenLists.mpr ⟨fun u hu =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htl_pos u (List.drop_subset _ _ hu)⟩, rfl⟩, hC'_mem'⟩⟩⟩
      · exact congrArg₂ List.cons
          (congrArg₂ List.cons rfl (by simpa [pre, suf] using htl_split.symm)) rfl
    · rintro ⟨pre, ⟨m, suf, C'⟩⟩ _
      have hsplit_poly :
          clowPoly K A (zeroFin :: pre ++ v :: suf) =
          pathPoly K A (zeroFin :: pre ++ [v]) * pathPoly K A (v :: suf ++ [zeroFin]) := by
        unfold clowPoly pathPoly
        have he : clowEdges (zeroFin :: pre ++ v :: suf) =
            pathEdges (zeroFin :: pre ++ [v]) ++ pathEdges (v :: suf ++ [zeroFin]) := by
          simp only [clowEdges]
          have h1 := pathEdges_append_middle (zeroFin :: pre) v (suf ++ [zeroFin])
          simpa [List.cons_append, List.append_assoc] using h1
        rw [he, List.map_append, List.prod_append]
      simp only [clowSeqPoly, List.map_cons, List.prod_cons, List.length_cons, hsplit_poly, mul_assoc]
  have h_bRank_gt :
      bRank K k (∑ C ∈ S_gt, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C) ≤ n - 1 := by
    rw [hS_gt_eq]
    refine le_trans (bRank_sum_le_card_of_homog posFin L_mid R_mid ?_ ?_) (le_of_eq hpos_card)
    · intro v _
      exact Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K k) fun pre hpre => by
        have hlen := (mem_exactLenLists.mp hpre).2
        simpa [hlen, Nat.sub_add_cancel hk] using pathPoly_isHomogeneous hA (zeroFin :: pre ++ [v])
    · intro v _
      refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K k) fun m hm =>
        Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K k) fun suf hsuf =>
        Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K k) fun C' hC' =>
          Submodule.smul_mem _ _ ?_
      have hsuf_len := (mem_exactLenLists.mp hsuf).2
      have hC'_sum := (mem_clowSeqFinset.mp (Finset.mem_filter.mp hC').1).2
      have h12 := (pathPoly_isHomogeneous hA (v :: suf ++ [zeroFin])).mul (clowSeqPoly_isHomogeneous hA C')
      have hdeg : (v :: suf ++ [zeroFin]).length - 1 + (C'.map List.length).sum = k := by
        simp only [List.length_cons, List.length_append, List.length_nil, hsuf_len, hC'_sum]
        have hm_lt := Finset.mem_range.mp hm; omega
      rw [← hdeg]
      exact h12
  have hpart_hom : ∀ S : Finset (List (List (Fin n))), S ⊆ clowSeqZeroFinset n (2 * k) →
      (∑ C ∈ S, ((-1 : ℤ) ^ (2 * k + C.length) : K) • clowSeqPoly K A C).IsHomogeneous (2 * k) :=
    fun S hS => Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K (2 * k)) fun C hC =>
      Submodule.smul_mem _ _ (by
        rw [← (mem_clowSeqFinset.mp (Finset.mem_filter.mp (hS hC)).1).2]
        exact clowSeqPoly_isHomogeneous hA C)
  have hh_lt := hpart_hom S_lt (Finset.filter_subset _ _)
  have hh_eq := hpart_hom S_eq (Finset.filter_subset _ _)
  have hh_gt := hpart_hom S_gt (Finset.filter_subset _ _)
  calc bRank K k _ ≤ bRank K k ((∑ C ∈ S_lt, _) + (∑ C ∈ S_eq, _)) + bRank K k (∑ C ∈ S_gt, _) :=
        bRank_add_le
          (exists_hasBRankDecomp_of_isHomogeneous
            (Submodule.add_mem (MvPolynomial.homogeneousSubmodule sigma K (2 * k)) hh_lt hh_eq))
          (exists_hasBRankDecomp_of_isHomogeneous hh_gt)
    _ ≤ (bRank K k (∑ C ∈ S_lt, _) + bRank K k (∑ C ∈ S_eq, _)) + bRank K k (∑ C ∈ S_gt, _) :=
        Nat.add_le_add_right
          (bRank_add_le (exists_hasBRankDecomp_of_isHomogeneous hh_lt)
            (exists_hasBRankDecomp_of_isHomogeneous hh_eq)) _
    _ ≤ ((k - 1) * (Fintype.card sigma) ^ (k - 1) + 1) + (n - 1) :=
        Nat.add_le_add (Nat.add_le_add h_bRank_lt h_bRank_eq) h_bRank_gt
    _ ≤ n + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1) := by
        let X := (k - 1) * (Fintype.card sigma) ^ (k - 1)
        have hX2 : 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1) = 2 * X := by ring
        change X + 1 + (n - 1) ≤ n + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)
        rw [hX2]; omega

private noncomputable def splitSubset {k : ℕ} (I : {I : Finset (Fin (k + k)) // I.card = k}) :
    (Fin k ⊕ Fin k) ≃ Fin (k + k) :=
  let eI : Fin k ≃o I.1 := I.1.orderIsoOfFin I.2
  let eIc : Fin k ≃o ((Finset.univ \ I.1 : Finset (Fin (k + k)))) :=
    (Finset.univ \ I.1).orderIsoOfFin (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]; omega)
  { toFun := Sum.elim (fun j => (eI j).1) (fun j => (eIc j).1)
    invFun := fun x =>
      if hx : x ∈ I.1 then Sum.inl (eI.symm ⟨x, hx⟩)
      else Sum.inr (eIc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
    left_inv := by rintro (j | j) <;> simp [(eI _).2, (Finset.mem_sdiff.mp (eIc _).2).2]
    right_inv := fun x => by by_cases hx : x ∈ I.1 <;> simp [hx] }

private noncomputable def permSubset {k : ℕ} (I : {I : Finset (Fin (k + k)) // I.card = k}) :
    Equiv.Perm (Fin (k + k)) :=
  finSumFinEquiv.symm.trans (splitSubset I)

private def combinePerm {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + k)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ₁ σ₂)

private theorem combinePerm_castAdd {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k)) (j : Fin k) :
    combinePerm σ₁ σ₂ (Fin.castAdd k j) = Fin.castAdd k (σ₁ j) := by
  simp only [combinePerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.Perm.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

private theorem combinePerm_natAdd {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k)) (j : Fin k) :
    combinePerm σ₁ σ₂ (Fin.natAdd k j) = Fin.natAdd k (σ₂ j) := by
  simp only [combinePerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.Perm.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

private theorem permSubset_castAdd {k : ℕ} (I : {I : Finset (Fin (k + k)) // I.card = k}) (j : Fin k) :
    permSubset I (Fin.castAdd k j) = (I.1.orderIsoOfFin I.2 j).1 := by
  simp only [permSubset, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, splitSubset,
    Equiv.coe_fn_mk, Sum.elim_inl]

private theorem permSubset_natAdd {k : ℕ} (I : {I : Finset (Fin (k + k)) // I.card = k}) (j : Fin k) :
    permSubset I (Fin.natAdd k j) =
      ((Finset.univ \ I.1 : Finset (Fin (k + k))).orderIsoOfFin (by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]; omega) j).1 := by
  simp only [permSubset, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, splitSubset,
    Equiv.coe_fn_mk, Sum.elim_inr]

/-- Generalized `k`-column Laplace expansion giving `bRank K k (det B) <= choose (2 * k) k` for any
`(2 * k) x (2 * k)` linear polynomial matrix `B`. -/
private theorem det_two_mul_bRank_le {K : Type*} [CommRing K] {sigma : Type*} {k : ℕ}
    {B : Fin (2 * k) → Fin (2 * k) → MvPolynomial sigma K}
    (hB : ∀ i j, (B i j).IsHomogeneous 1) :
    bRank K k (Matrix.det (Matrix.of B)) ≤ Nat.choose (2 * k) k := by
  classical
  let e2 : Fin (k + k) ≃ Fin (2 * k) := finCongr (two_mul k).symm
  let M : Matrix (Fin (k + k)) (Fin (k + k)) (MvPolynomial sigma K) :=
    Matrix.of fun i j => B (e2 i) (e2 j)
  have hM_eq : Matrix.det (Matrix.of B) = M.det := by
    rw [← Matrix.det_reindex_self e2.symm (Matrix.of B)]; congr 1
  have hM_hom : ∀ i j, (M i j).IsHomogeneous 1 := fun i j => hB (e2 i) (e2 j)
  let SK := {I : Finset (Fin (k + k)) // I.card = k}
  have hcard_SK : Fintype.card SK = Nat.choose (2 * k) k := by
    let eSK : SK ≃ Finset.powersetCard k (Finset.univ : Finset (Fin (k + k))) :=
      { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
        invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr eSK, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, two_mul]
  let leftMat (I : SK) : Matrix (Fin k) (Fin k) (MvPolynomial sigma K) :=
    Matrix.of fun r j => M (permSubset I (Fin.castAdd k r)) (Fin.castAdd k j)
  let rightMat (I : SK) : Matrix (Fin k) (Fin k) (MvPolynomial sigma K) :=
    Matrix.of fun r j => M (permSubset I (Fin.natAdd k r)) (Fin.natAdd k j)
  have hdet_M : M.det =
      ∑ I : SK, (MvPolynomial.C (((permSubset I).sign : ℤ) : K) * (leftMat I).det) * (rightMat I).det := by
    rw [Matrix.det_apply]
    let termFn : Equiv.Perm (Fin (k + k)) → MvPolynomial sigma K :=
      fun π => π.sign • ∏ j : Fin (k + k), M (π j) j
    have hbij :
        ∑ π : Equiv.Perm (Fin (k + k)), termFn π =
        ∑ p : SK × Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          termFn (permSubset p.1 * combinePerm p.2.1 p.2.2) := by
      symm
      refine Fintype.sum_bijective
        (fun p : SK × Equiv.Perm (Fin k) × Equiv.Perm (Fin k) => permSubset p.1 * combinePerm p.2.1 p.2.2)
        ⟨?_, ?_⟩ (fun p => termFn (permSubset p.1 * combinePerm p.2.1 p.2.2)) termFn (fun _ => rfl)
      · rintro ⟨I₁, σ₁, σ₂⟩ ⟨I₂, τ₁, τ₂⟩ heq
        dsimp only at heq
        have hI_eq : I₁ = I₂ := Subtype.ext (Finset.ext fun x => by
          have hmem : ∀ (I : SK) (s₁ s₂ : Equiv.Perm (Fin k)),
              x ∈ I.1 ↔ ∃ j : Fin k, (permSubset I * combinePerm s₁ s₂) (Fin.castAdd k j) = x :=
            fun I s₁ s₂ => ⟨fun hx => ⟨s₁⁻¹ ((I.1.orderIsoOfFin I.2).symm ⟨x, hx⟩), by
                rw [Equiv.Perm.mul_apply, combinePerm_castAdd, permSubset_castAdd,
                  ← Equiv.Perm.mul_apply s₁, mul_inv_cancel, Equiv.Perm.one_apply, OrderIso.apply_symm_apply]⟩,
              fun ⟨j, hj⟩ => hj ▸ by
                rw [Equiv.Perm.mul_apply, combinePerm_castAdd, permSubset_castAdd]
                exact (I.1.orderIsoOfFin I.2 (s₁ j)).2⟩
          rw [hmem I₁ σ₁ σ₂, heq, ← hmem I₂ τ₁ τ₂])
        subst hI_eq
        have hc2 := finSumFinEquiv.permCongr.injective (mul_left_cancel heq)
        have h1 : σ₁ = τ₁ := Equiv.ext fun j => Sum.inl.inj (congrFun (congrArg DFunLike.coe hc2) (Sum.inl j))
        have h2 : σ₂ = τ₂ := Equiv.ext fun j => Sum.inr.inj (congrFun (congrArg DFunLike.coe hc2) (Sum.inr j))
        subst h1 h2; rfl
      · intro π
        let Iset : Finset (Fin (k + k)) := Finset.univ.image fun j : Fin k => π (Fin.castAdd k j)
        have hI_card : Iset.card = k := by
          rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            simpa using congrArg Fin.val (π.injective h))), Finset.card_fin]
        let I : SK := ⟨Iset, hI_card⟩
        let eI := I.1.orderIsoOfFin I.2
        have hcI : (Finset.univ \ I.1 : Finset (Fin (k + k))).card = k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]; omega
        let eIc := (Finset.univ \ I.1).orderIsoOfFin hcI
        let ψ := (permSubset I)⁻¹ * π
        let ψL : Fin k → Fin k := fun j => eI.symm ⟨π (Fin.castAdd k j),
          Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        let σ₁ : Equiv.Perm (Fin k) := Equiv.ofBijective ψL (Finite.injective_iff_bijective.mp fun a b h => by
          have := congrArg (fun r => (eI r).1) h
          dsimp only [ψL] at this
          rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at this
          exact Fin.ext (by simpa using congrArg Fin.val (π.injective this)))
        let ψR : Fin k → Fin k := fun j =>
          eIc.symm ⟨π (Fin.natAdd k j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
            rw [Finset.mem_image] at hm; rcases hm with ⟨j', _, hj'⟩
            have hv := congrArg Fin.val (π.injective hj'); simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega⟩⟩
        let σ₂ : Equiv.Perm (Fin k) := Equiv.ofBijective ψR (Finite.injective_iff_bijective.mp fun a b h => by
          have := congrArg (fun r => (eIc r).1) h
          dsimp only [ψR] at this
          rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at this
          exact Fin.ext (by simpa using congrArg Fin.val (π.injective this)))
        refine ⟨(I, σ₁, σ₂), ?_⟩
        apply mul_left_cancel (a := (permSubset I)⁻¹)
        rw [← mul_assoc, inv_mul_cancel, one_mul]
        change combinePerm σ₁ σ₂ = ψ
        refine Equiv.Perm.ext fun x => ?_
        apply (permSubset I).injective
        rcases finSumFinEquiv.surjective x with ⟨j | j, rfl⟩
        · rw [finSumFinEquiv_apply_left, combinePerm_castAdd, permSubset_castAdd]
          change (eI (ψL j)).1 = permSubset I (((permSubset I)⁻¹ * π) (Fin.castAdd k j))
          rw [← Equiv.Perm.mul_apply (permSubset I), ← mul_assoc, mul_inv_cancel, one_mul]
          simp [ψL, eI]
        · rw [finSumFinEquiv_apply_right, combinePerm_natAdd, permSubset_natAdd]
          change (eIc (ψR j)).1 = permSubset I (((permSubset I)⁻¹ * π) (Fin.natAdd k j))
          rw [← Equiv.Perm.mul_apply (permSubset I), ← mul_assoc, mul_inv_cancel, one_mul]
          simp [ψR, eIc]
    change ∑ π : Equiv.Perm (Fin (k + k)), termFn π = _
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Fintype.sum_prod_type]
    have hsplit_term : ∀ (σ₁ σ₂ : Equiv.Perm (Fin k)),
        termFn (permSubset I * combinePerm σ₁ σ₂) =
        (((permSubset I).sign * σ₁.sign) •
          ∏ j : Fin k, M (permSubset I (Fin.castAdd k (σ₁ j))) (Fin.castAdd k j)) *
        (σ₂.sign • ∏ j : Fin k, M (permSubset I (Fin.natAdd k (σ₂ j))) (Fin.natAdd k j)) := fun σ₁ σ₂ => by
      have hsign : (permSubset I * combinePerm σ₁ σ₂).sign = (permSubset I).sign * σ₁.sign * σ₂.sign := by
        rw [map_mul, combinePerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, mul_assoc]
      dsimp only [termFn]
      rw [hsign]
      have hprod : ∏ j : Fin (k + k), M ((permSubset I * combinePerm σ₁ σ₂) j) j =
          (∏ j : Fin k, M (permSubset I (Fin.castAdd k (σ₁ j))) (Fin.castAdd k j)) *
          (∏ j : Fin k, M (permSubset I (Fin.natAdd k (σ₂ j))) (Fin.natAdd k j)) := by
        rw [← Fintype.prod_equiv finSumFinEquiv
          (fun x => M ((permSubset I * combinePerm σ₁ σ₂) (finSumFinEquiv x)) (finSumFinEquiv x))
          (fun y => M ((permSubset I * combinePerm σ₁ σ₂) y) y) (fun _ => rfl),
          Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [finSumFinEquiv_apply_left, Equiv.Perm.mul_apply, combinePerm_castAdd]
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [finSumFinEquiv_apply_right, Equiv.Perm.mul_apply, combinePerm_natAdd]
      rw [hprod]
      simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]; ring
    have hl : ∑ σ₁ : Equiv.Perm (Fin k),
        ((permSubset I).sign * σ₁.sign) •
          ∏ j : Fin k, M (permSubset I (Fin.castAdd k (σ₁ j))) (Fin.castAdd k j) =
        MvPolynomial.C (((permSubset I).sign : ℤ) : K) * (leftMat I).det := by
      rw [Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      simp only [leftMat, Matrix.of_apply, Units.smul_def, zsmul_eq_mul,
        Units.val_mul, Int.cast_mul, map_intCast]
      ring
    have hr : ∑ σ₂ : Equiv.Perm (Fin k),
        σ₂.sign • ∏ j : Fin k, M (permSubset I (Fin.natAdd k (σ₂ j))) (Fin.natAdd k j) = (rightMat I).det := by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      simp only [rightMat, Matrix.of_apply]
    calc ∑ σ₁ : Equiv.Perm (Fin k), ∑ σ₂ : Equiv.Perm (Fin k), termFn (permSubset I * combinePerm σ₁ σ₂)
        = ∑ σ₁ : Equiv.Perm (Fin k),
            (((permSubset I).sign * σ₁.sign) •
              ∏ j : Fin k, M (permSubset I (Fin.castAdd k (σ₁ j))) (Fin.castAdd k j)) *
            ∑ σ₂ : Equiv.Perm (Fin k),
              σ₂.sign • ∏ j : Fin k, M (permSubset I (Fin.natAdd k (σ₂ j))) (Fin.natAdd k j) := by
            refine Finset.sum_congr rfl fun σ₁ _ => ?_
            rw [Finset.sum_congr rfl fun σ₂ _ => hsplit_term σ₁ σ₂, ← Finset.mul_sum]
      _ = (∑ σ₁ : Equiv.Perm (Fin k), ((permSubset I).sign * σ₁.sign) •
              ∏ j : Fin k, M (permSubset I (Fin.castAdd k (σ₁ j))) (Fin.castAdd k j)) *
            (∑ σ₂ : Equiv.Perm (Fin k), σ₂.sign •
              ∏ j : Fin k, M (permSubset I (Fin.natAdd k (σ₂ j))) (Fin.natAdd k j)) := (Finset.sum_mul _ _ _).symm
      _ = (MvPolynomial.C (((permSubset I).sign : ℤ) : K) * (leftMat I).det) * (rightMat I).det := by rw [hl, hr]
  rw [hM_eq, hdet_M, ← hcard_SK]
  have hcmul : ∀ (c : K) (p : MvPolynomial sigma K),
      p.IsHomogeneous k → (MvPolynomial.C c * p).IsHomogeneous k := fun c p hp => by
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C sigma c).mul hp
  have hprod_hom : ∀ (f : Fin k → MvPolynomial sigma K),
      (∀ j, (f j).IsHomogeneous 1) → (∏ j : Fin k, f j).IsHomogeneous k := fun f hf => by
    simpa only [Finset.card_fin] using isHomogeneous_finset_prod_of_one Finset.univ f (fun j _ => hf j)
  refine bRank_sum_le_card_of_homog Finset.univ
    (fun I => MvPolynomial.C (((permSubset I).sign : ℤ) : K) * (leftMat I).det)
    (fun I => (rightMat I).det) ?_ ?_
  · intro I _
    refine hcmul _ _ ?_
    rw [Matrix.det_apply]
    refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K k) fun σ _ => by
      simp only [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : K →+* MvPolynomial sigma K)]
      exact hcmul _ _ (hprod_hom _ fun j => hM_hom _ _)
  · intro I _
    rw [Matrix.det_apply]
    refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule sigma K k) fun σ _ => by
      simp only [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : K →+* MvPolynomial sigma K)]
      exact hcmul _ _ (hprod_hom _ fun j => hM_hom _ _)

private theorem choose_two_mul_le_pow {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (2 * k) k ≤ 2 ^ (2 * k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    have h1 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, Nat.add_sub_cancel]
    calc Nat.choose (2 * k' + 1) k' + Nat.choose (2 * k' + 1) (k' + 1)
        = ∑ j ∈ ({k', k' + 1} : Finset ℕ), Nat.choose (2 * k' + 1) j := (Finset.sum_pair (by omega)).symm
      _ ≤ ∑ j ∈ Finset.range (2 * k' + 2), Nat.choose (2 * k' + 1) j :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact Finset.mem_range.mpr (by omega)
            · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_range.mpr (by omega))
            (fun _ _ _ => Nat.zero_le _)
      _ = 2 ^ (2 * k' + 1) := Nat.sum_range_choose (2 * k' + 1)

/-- **Lemma 5.3 (`lem5_3_bRank_det_diagZeroPrefix_top`):**
Inductive bound `2^(n - r - 1) * (n + 2*(k-1)*D^(k-1))` for `n - 2k < r <= n - 1`. -/
theorem lem5_3_bRank_det_diagZeroPrefix_top {K : Type*} [Field K] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (i n : ℕ) (A : Fin n → Fin n → MvPolynomial sigma K),
      1 ≤ i → i ≤ 2 * k - 1 → i ≤ n → IsLinPolyMat K n A →
      bRank K k (pHom K A (2 * k) (n - i)) ≤
        2 ^ (i - 1) * (n + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) := by
  intro i
  induction i with
  | zero => intro _ _ hi1; omega
  | succ i ih =>
    intro n A _ hik hin hA
    by_cases hi0 : i = 0
    · subst hi0; simpa using prop5_2_bRank_n_sub_one hk hA
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      cases n with
      | zero => omega
      | succ m =>
        have hi_lt : i < m + 1 := by omega
        have hstep := pDet_step_row A i hi_lt
        have hhom : pHom K A (2 * k) (m + 1 - (i + 1)) =
            pHom K A (2 * k) (m + 1 - i) - pHom K (minorLinMat A ⟨i, hi_lt⟩) (2 * k) (m - i) := by
          unfold pHom
          have hadd := congrArg (MvPolynomial.homogeneousComponent (2 * k)) hstep
          rw [map_add] at hadd; exact eq_sub_of_add_eq hadd.symm
        rw [hhom, sub_eq_add_neg]
        have hb1 := ih (m + 1) A hi1 (by omega) (by omega) hA
        have hb2 := ih m (minorLinMat A ⟨i, hi_lt⟩) hi1 (by omega) (by omega) (isLinPolyMat_minor hA ⟨i, hi_lt⟩)
        calc bRank K k (pHom K A (2 * k) (m + 1 - i) + -pHom K (minorLinMat A ⟨i, hi_lt⟩) (2 * k) (m - i))
            ≤ bRank K k (pHom K A (2 * k) (m + 1 - i)) +
              bRank K k (pHom K (minorLinMat A ⟨i, hi_lt⟩) (2 * k) (m - i)) := by
              rw [← bRank_neg (R := K) (k := k) (p := pHom K (minorLinMat A ⟨i, hi_lt⟩) (2 * k) (m - i))]
              have isHom_hc : ∀ (r : ℕ) (q : MvPolynomial sigma K),
                  (MvPolynomial.homogeneousComponent r q).IsHomogeneous r := fun r q d hd => by
                rw [MvPolynomial.coeff_homogeneousComponent] at hd
                by_cases hdeg : d.degree = r
                · rw [Finsupp.degree_eq_weight_one] at hdeg; exact hdeg
                · simp [hdeg] at hd
              have hhom1 : (pHom K A (2 * k) (m + 1 - i)).IsHomogeneous (2 * k) :=
                isHom_hc _ _
              have hhom2 : (-pHom K (minorLinMat A ⟨i, hi_lt⟩) (2 * k) (m - i)).IsHomogeneous (2 * k) :=
                Submodule.neg_mem (MvPolynomial.homogeneousSubmodule sigma K (2 * k))
                  (isHom_hc _ _)
              exact bRank_add_le (exists_hasBRankDecomp_of_isHomogeneous hhom1)
                (exists_hasBRankDecomp_of_isHomogeneous hhom2)
          _ ≤ 2 ^ (i - 1) * ((m + 1) + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) +
              2 ^ (i - 1) * (m + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) := Nat.add_le_add hb1 hb2
          _ ≤ 2 ^ i * ((m + 1) + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) := by
              have hle : m + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1) ≤
                  (m + 1) + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1) := by omega
              have h2 := Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ (i - 1)) hle)
                (2 ^ (i - 1) * ((m + 1) + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)))
              have hpow : 2 ^ (i - 1) + 2 ^ (i - 1) = 2 ^ i := by
                have h1 : i = (i - 1) + 1 := by omega
                conv_rhs => rw [h1, pow_succ]
                omega
              calc _ ≤ _ := h2
                _ = (2 ^ (i - 1) + 2 ^ (i - 1)) * ((m + 1) + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) := by ring
                _ = 2 ^ i * ((m + 1) + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) := by rw [hpow]

/-- Central case `r = n - 2 * k` of Lemma 5.3 via `k`-column Laplace expansion. -/
theorem lem5_3_bRank_det_diagZeroPrefix_mid {K : Type*} [Field K] {sigma : Type*} {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) {A : Fin n → Fin n → MvPolynomial sigma K}
    (hA : IsLinPolyMat K n A) :
    bRank K k (pHom K A (2 * k) (n - 2 * k)) ≤ Nat.choose (2 * k) k ∧
      bRank K k (pHom K A (2 * k) (n - 2 * k)) ≤ 2 ^ (2 * k - 1) := by
  rw [pHom_eq_det_leading_two_mul hn hA]
  have hc := det_two_mul_bRank_le (B := fun i j : Fin (2 * k) => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (fun _ _ => hA _ _)
  exact ⟨hc, le_trans hc (choose_two_mul_le_pow hk)⟩

/-- **Theorem 1.5 (`thm1_5_brank_shift_le_det`):**
Over every field `K`, for any polynomial `p`, zero `x_0` of `p`, determinantal representation
`HasDetRep K p m`, and integer `1 <= k`:
`bRank K k (homogeneousComponent (2 * k) (shiftPoly x_0 p)) <= 2^(2*k-2) * (m + 2*(k-1)*D^(k-1))`. -/
theorem thm1_5_brank_shift_le_det {K : Type*} [Field K] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {p : MvPolynomial sigma K} {m k : ℕ}
    (hk : 1 ≤ k) (x₀ : sigma → K) (hzero : MvPolynomial.eval x₀ p = 0)
    (hrep : HasDetRep K p m) :
    bRank K k (MvPolynomial.homogeneousComponent (2 * k) (shiftPoly x₀ p)) ≤
      2 ^ (2 * k - 2) * (m + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) := by
  rcases hrep with ⟨rep⟩
  obtain ⟨_, r, A, hr_le, hA, hdet⟩ := lem5_1_shift_det_diagZeroPrefix rep x₀ hzero
  rw [hdet]
  change bRank K k (pHom K A (2 * k) r) ≤ _
  by_cases hzero_case : m < 2 * k ∨ r + 2 * k < m
  · rw [pHom_eq_zero_of_out_of_range hA hzero_case, bRank_zero]; exact Nat.zero_le _
  · push Not at hzero_case
    rcases hzero_case with ⟨hm2k, hm_le⟩
    by_cases hmid : r + 2 * k = m
    · have hr_eq : r = m - 2 * k := by omega
      rw [hr_eq]
      have hmid_b := (lem5_3_bRank_det_diagZeroPrefix_mid hk hm2k hA).2
      have hpow_split : 2 ^ (2 * k - 1) = 2 ^ (2 * k - 2) * 2 := by
        have h1 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
        rw [h1, pow_succ]
      calc bRank K k (pHom K A (2 * k) (m - 2 * k))
          ≤ 2 ^ (2 * k - 1) := hmid_b
        _ = 2 ^ (2 * k - 2) * 2 := hpow_split
        _ ≤ 2 ^ (2 * k - 2) * (m + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) :=
            Nat.mul_le_mul_left _ (by omega)
    · have hgt : m < r + 2 * k := lt_of_le_of_ne hm_le (Ne.symm hmid)
      let i := m - r
      have htop := lem5_3_bRank_det_diagZeroPrefix_top hk i m A (by omega) (by omega) (by omega) hA
      rw [show m - i = r by omega] at htop
      exact le_trans htop (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Paper-statement specialization of Theorem 1.5 including `k <= Fintype.card sigma`. -/
theorem thm1_5_brank_shift_le_det_with_dim_le {K : Type*} [Field K] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {p : MvPolynomial sigma K} {m k : ℕ}
    (hk : 1 ≤ k) (_hkD : k ≤ Fintype.card sigma) (x₀ : sigma → K)
    (hzero : MvPolynomial.eval x₀ p = 0) (hrep : HasDetRep K p m) :
    bRank K k (MvPolynomial.homogeneousComponent (2 * k) (shiftPoly x₀ p)) ≤
      2 ^ (2 * k - 2) * (m + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1)) :=
  thm1_5_brank_shift_le_det hk x₀ hzero hrep

end PNP.Yabe15ClowDetUpperBoundCore
