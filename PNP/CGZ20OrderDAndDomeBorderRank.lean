/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGZ20BorderNonAddConstructions
import Mathlib.Data.Finset.Powerset

/-!
# Higher-Order Border Rank Non-Additivity & Asymptotic Graph Tensor Exponents

This module formalizes Construction 3 (arbitrary order `d + 1`), Construction 4 (order 4 with a
3-mode unit tensor summand), and Section 4 (asymptotic border-rank and exponent upper bounds for
extended matrix multiplication, multi-extended matrix multiplication, and dome tensors) of:

- **Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek, & Jeroen Zuiddam**,
  *"Border rank non-additivity for higher order tensors"*,
  *SIAM Journal on Matrix Analysis and Applications* 42(2):503–527 (2021),
  `doi:10.1137/20M1357366` / `doi:10.48550/arXiv.2007.05458`.

## Main Results

1. **Construction 3 — Repaired Theorem 3.3 (Section 1, Paper §3):**
   - `repairedThm33Bound d n := n^d + 2*n^(d-1) + n^2*((n+1)^(d-2) - n^(d-2)) + 1`: repairs the
     printed Claim 4 off-by-one (`C(d - 2, k)` strict subsets of `{2, ..., d - 1}` instead of
     `C(d - 3, k)`).
   - `constr3_directSum_hasCurveBorderRankKLe`: proves `HasCurveBorderRankKLe (T₁ ⊕ T₂(n^d))
     (repairedThm33Bound d n)` over arbitrary `[CommRing K]` for every `2 ≤ d` and `1 ≤ n` via the
     explicit polynomial curve `Q(X) - P(X) - P'(X) - P''(X)`.
   - `constr3_directSum_mono_degen`: proves the `N ≤ n^d` reduction by direct coordinate projection
     on modes `0, 1` without Zariski semicontinuity.
   - `cgz20_thm33_repaired`, `cgz20_thm33_strict_subadditivity`, `cgz20_thm33_factor_two_limit`:
     exact border-rank formulas, universal strict subadditivity for all `3 ≤ d` and `2 * d - 1 ≤ n`,
     and the factor-of-2 asymptotic limit `r_rep(d, n) / (2 * n^d) → 1 / 2` as `n → ∞`.
   - Explicit errata witnesses: `cgz20_e3_claim4_off_by_one_d4_n2` (`20 ≠ 12`, `53 ≠ 45`) and
     `cgz20_p2_1_d4_n4_fails_n5_succeeds` (`529 > 512` at `(4, 4)` vs. `1151 < 1250` at `(4, 5)`).
2. **Construction 4 — Lemma 3.4 & Repaired Theorem 3.5 (Section 2, Paper §3):**
   - `CombIndepFamily`, `combIndep_card_le` (`4 * M ≤ n₁ * n₂ * n₃`), `octantCombIndepFamily`,
     and `cgz20_lemma34_even_exact` (`M = n₁ * n₂ * n₃ / 4` for even `n₁, n₂, n₃`).
   - `unit3In4Tensor`, `constr4T1`, `constr4T2`, `cgz20_thm35_repaired`: for every `1 ≤ M` with a
     `CombIndepFamily n₁ n₂ n₃ M`, over every field `K`, `curveBorderRankK (T₁ ⊕ T₂) =
     (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1`, with explicit `M = 0` boundary witness
     `cgz20_e4_M0_boundary_fails`.
3. **Section 4 — Asymptotic Bounds for `EMaMu`, `multiEMaMu`, & `Dome` (Section 3, Paper §4):**
   - `emamuTensor`, `emamuTensor_trivial_asymp_le`, `emamuTensor_le_graphTensor`, repaired
     `cgz20_thm41_emamu` (`2 ≤ a`, `(2 * (a : K)) ≠ 0`), and exact integer strict-below-trivial
     witness `cgz20_thm41_strict_witness_a10`.
   - `multiEmamuTensor`, `multiEmamuTensor_trivial_asymp_le`, repaired `cgz20_thm42_multiEmamu`
     (using `repairedThm33Bound d n`), `p = 1/2` (`cgz20_thm42_p_half`) and `p = d / (d + 1)`
     (`cgz20_thm42_p_balanced`) specializations, and exact integer strict-below-trivial witness
     `cgz20_thm42_strict_witness_d4_n6`.
   - `domeTensor`, `domeTensor_trivial_asymp_le`, repaired `cgz20_thm43_dome` (`⊕` corrected to
     `⊠`), and exact integer strict-below-trivial witness `cgz20_thm43_strict_witness_n6`.
-/

namespace PNP.CGZ20OrderDAndDomeBorderRank

open scoped BigOperators
open Filter Topology
open PNP.CGZ20OrderKTensorCore
open PNP.CGZ20BorderNonAddConstructions

/-! ## Section 0: Shared Fintype Curve Helper & Tensor Kronecker Factorizations -/

/-- Reindexing helper: a `Fintype`-indexed polynomial curve of cardinality `r` certifies
`HasCurveBorderRankKLe T r` over any `[CommRing K]`. -/
theorem hasCurveBorderRankKLe_of_fintype {K : Type*} [CommRing K] {k r : Nat}
    {dims : Fin k → Nat} (T : OrderKTensor K dims) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = r) (e : Nat)
    (u : ι → (∀ m : Fin k, Fin (dims m) → Polynomial K))
    (rem : OrderKTensor (Polynomial K) dims)
    (h : ∀ idx : MultiIdx dims,
      (∑ t : ι, ∏ m : Fin k, u t m (idx m)) =
        Polynomial.X ^ e * Polynomial.C (T idx) + Polynomial.X ^ (e + 1) * rem idx) :
    HasCurveBorderRankKLe T r := by
  let eqv : Fin r ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e, fun i => u (eqv i), rem, fun idx => ?_⟩
  rw [Equiv.sum_comp eqv (fun t => ∏ m : Fin k, u t m (idx m))]
  exact h idx

/-- Direct coordinate projection for `matrixMode01Tensor`: `N₁ ≤ N₂` implies
`matrixMode01Tensor K k N₁ ⊴ matrixMode01Tensor K k N₂` without Zariski semicontinuity. -/
theorem matrixMode01Tensor_mono_degen {K : Type*} [CommRing K] {k N₁ N₂ : Nat}
    (hk : 2 ≤ k) (hN : N₁ ≤ N₂) :
    CurveDegeneratesTo (matrixMode01Tensor K k N₁ hk) (matrixMode01Tensor K k N₂ hk) := by
  let f : ∀ m : Fin k, Fin (matrixMode01Dims k N₁ m) → Fin (matrixMode01Dims k N₂ m) :=
    fun m x =>
      if hm : m.val < 2 then
        Fin.cast (by simp [matrixMode01Dims, hm])
          (Fin.castLE hN (Fin.cast (by simp [matrixMode01Dims, hm]) x))
      else
        Fin.cast (by simp [matrixMode01Dims, hm]) x
  refine curveDegeneratesTo_of_coordMap f fun idx => ?_
  have h0 : (⟨0, by omega⟩ : Fin k).val < 2 := by simp
  have h1 : (⟨1, by omega⟩ : Fin k).val < 2 := by simp
  simp only [matrixMode01Tensor, f, dite_eq_left h0, dite_eq_left h1, Fin.val_cast, Fin.val_castLE]

/-- Kronecker product factorization for `spiderTensor`:
`spiderTensor K (fun i => l₁ i * l₂ i) ⊴ spiderTensor K l₁ ⊠ spiderTensor K l₂`. -/
theorem spiderTensor_kron_degen {K : Type*} [CommRing K] {d : Nat} (l₁ l₂ : Fin d → Nat) :
    CurveDegeneratesTo (spiderTensor K (fun i => l₁ i * l₂ i))
      (kronTensor (spiderTensor K l₁) (spiderTensor K l₂)) := by
  have hprod : (∏ i : Fin d, l₁ i * l₂ i) = (∏ i : Fin d, l₁ i) * (∏ i : Fin d, l₂ i) :=
    Finset.prod_mul_distrib
  let f : ∀ m : Fin (d + 1),
      Fin (spiderDims (fun i => l₁ i * l₂ i) m) →
        Fin (kronDims (spiderDims l₁) (spiderDims l₂) m) :=
    Fin.lastCases
      (fun x =>
        let legs := (spiderCenterEquiv (fun i => l₁ i * l₂ i)).symm
          (Fin.cast Fin.lastCases_last x)
        let p1 := spiderCenterEquiv l₁ (fun i => fstIdx (legs i))
        let p2 := spiderCenterEquiv l₂ (fun i => sndIdx (legs i))
        Fin.cast (by simp [kronDims, spiderDims]) (pairIdx p1 p2))
      (fun i x => Fin.cast (by simp [kronDims, spiderDims]) x)
  refine curveDegeneratesTo_of_coordMap f fun idx => ?_
  simp only [spiderTensor, kronTensor]
  set xLast := Fin.cast Fin.lastCases_last (idx (Fin.last d))
  set legsLast := (spiderCenterEquiv (fun i => l₁ i * l₂ i)).symm xLast
  have hL : ∀ i : Fin d,
      Fin.cast (Fin.lastCases_castSucc i) (fstIdx (f i.castSucc (idx i.castSucc))) =
        fstIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)) := fun i => by
    ext
    have hfi : (f i.castSucc (idx i.castSucc)).val = (idx i.castSucc).val := by
      simp only [f, Fin.lastCases_castSucc, Fin.val_cast]
    simp only [Fin.val_cast, fstIdx, hfi, spiderDims, Fin.lastCases_castSucc]
    rfl
  have hR : ∀ i : Fin d,
      Fin.cast (Fin.lastCases_castSucc i) (sndIdx (f i.castSucc (idx i.castSucc))) =
        sndIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)) := fun i => by
    ext
    have hfi : (f i.castSucc (idx i.castSucc)).val = (idx i.castSucc).val := by
      simp only [f, Fin.lastCases_castSucc, Fin.val_cast]
    simp only [Fin.val_cast, sndIdx, hfi, spiderDims, Fin.lastCases_castSucc]
    rfl
  have hfl : Fin.cast Fin.lastCases_last (fstIdx (f (Fin.last d) (idx (Fin.last d)))) =
      spiderCenterEquiv l₁ (fun i => fstIdx (legsLast i)) := by
    ext
    have hc : ∀ {a b a' b' : Nat} (ha : a = a') (hb : b = b') (u : Fin a) (v : Fin b),
        (fstIdx (Fin.cast (by rw [ha, hb]) (pairIdx u v) : Fin (a' * b'))).val = u.val := by
      intro a b a' b' ha hb u v; subst ha hb; simp [fstIdx_pairIdx]
    have hs1 : (∏ i, l₁ i) = spiderDims l₁ (Fin.last d) :=
      (@Fin.lastCases_last d (fun _ => Nat) (∏ i, l₁ i) l₁).symm
    have hs2 : (∏ i, l₂ i) = spiderDims l₂ (Fin.last d) :=
      (@Fin.lastCases_last d (fun _ => Nat) (∏ i, l₂ i) l₂).symm
    simp only [f, Fin.lastCases_last]
    exact hc hs1 hs2 _ _
  have hfr : Fin.cast Fin.lastCases_last (sndIdx (f (Fin.last d) (idx (Fin.last d)))) =
      spiderCenterEquiv l₂ (fun i => sndIdx (legsLast i)) := by
    ext
    have hc : ∀ {a b a' b' : Nat} (ha : a = a') (hb : b = b') (u : Fin a) (v : Fin b),
        (sndIdx (Fin.cast (by rw [ha, hb]) (pairIdx u v) : Fin (a' * b'))).val = v.val := by
      intro a b a' b' ha hb u v; subst ha hb; simp [sndIdx_pairIdx]
    have hs1 : (∏ i, l₁ i) = spiderDims l₁ (Fin.last d) :=
      (@Fin.lastCases_last d (fun _ => Nat) (∏ i, l₁ i) l₁).symm
    have hs2 : (∏ i, l₂ i) = spiderDims l₂ (Fin.last d) :=
      (@Fin.lastCases_last d (fun _ => Nat) (∏ i, l₂ i) l₂).symm
    simp only [f, Fin.lastCases_last]
    exact hc hs1 hs2 _ _
  rw [hfl, hfr]
  have hfunL : (fun i : Fin d =>
        Fin.cast (Fin.lastCases_castSucc i) (fstIdx (f i.castSucc (idx i.castSucc)))) =
      (fun i => fstIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc))) := funext hL
  have hfunR : (fun i : Fin d =>
        Fin.cast (Fin.lastCases_castSucc i) (sndIdx (f i.castSucc (idx i.castSucc)))) =
      (fun i => sndIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc))) := funext hR
  rw [hfunL, hfunR]
  have hiff :
      (spiderCenterEquiv (fun i => l₁ i * l₂ i)
          (fun i => Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)) = xLast) ↔
      ((spiderCenterEquiv l₁ (fun i => fstIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc))) =
          spiderCenterEquiv l₁ (fun i => fstIdx (legsLast i))) ∧
       (spiderCenterEquiv l₂ (fun i => sndIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc))) =
          spiderCenterEquiv l₂ (fun i => sndIdx (legsLast i)))) := by
    rw [← (spiderCenterEquiv (fun i => l₁ i * l₂ i)).eq_symm_apply,
      (spiderCenterEquiv l₁).injective.eq_iff, (spiderCenterEquiv l₂).injective.eq_iff]
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · exact congrArg fstIdx (congrFun h i)
      · exact congrArg sndIdx (congrFun h i)
    · rintro ⟨h1, h2⟩
      funext i
      have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      dsimp only [legsLast] at e1 e2
      rw [← pairIdx_fstIdx_sndIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)),
        ← pairIdx_fstIdx_sndIdx ((spiderCenterEquiv (fun i => l₁ i * l₂ i)).symm xLast i), e1, e2]
  by_cases h : spiderCenterEquiv (fun i => l₁ i * l₂ i)
      (fun i => Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)) = xLast
  · rcases hiff.mp h with ⟨h1, h2⟩
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : spiderCenterEquiv l₁
        (fun i => fstIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc))) =
        spiderCenterEquiv l₁ (fun i => fstIdx (legsLast i))
    · have h2 : ¬ (spiderCenterEquiv l₂
          (fun i => sndIdx (Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc))) =
          spiderCenterEquiv l₂ (fun i => sndIdx (legsLast i))) := fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Kronecker power factorization for `spiderTensor`:
`spiderTensor K (fun i => (l i) ^ m) ⊴ kronPow (spiderTensor K l) m`. -/
theorem spiderTensor_kronPow_degen {K : Type*} [CommRing K] {d : Nat} (l : Fin d → Nat) :
    ∀ m : Nat, CurveDegeneratesTo (spiderTensor K (fun i => l i ^ m))
      (kronPow (spiderTensor K l) m)
  | 0 => curveDegeneratesTo_of_coordMap (fun _ _ => ⟨0, by simp⟩) fun idx => by
      simp only [spiderTensor, kronPow]
      have hsub : Subsingleton (Fin (∏ i : Fin d, l i ^ 0)) := by
        have h1 : (∏ i : Fin d, l i ^ 0) = 1 := by simp
        rw [h1]; infer_instance
      rw [ite_eq_left (Subsingleton.elim _ _)]
  | m + 1 =>
      curveDegeneratesTo_trans (spiderTensor_kron_degen (fun i => l i ^ m) l)
        (curveDegeneratesTo_kron (spiderTensor_kronPow_degen l m) (curveDegeneratesTo_refl _))

/-- Kronecker product factorization for `matrixMode01Tensor`:
`matrixMode01Tensor K k (N₁ * N₂) ⊴ matrixMode01Tensor K k N₁ ⊠ matrixMode01Tensor K k N₂`. -/
theorem matrixMode01Tensor_kron_degen {K : Type*} [CommRing K] {k : Nat} (hk : 2 ≤ k)
    (N₁ N₂ : Nat) :
    CurveDegeneratesTo (matrixMode01Tensor K k (N₁ * N₂) hk)
      (kronTensor (matrixMode01Tensor K k N₁ hk) (matrixMode01Tensor K k N₂ hk)) := by
  have hdim : ∀ m : Fin k, matrixMode01Dims k (N₁ * N₂) m =
      kronDims (matrixMode01Dims k N₁) (matrixMode01Dims k N₂) m := fun m => by
    by_cases hm : m.val < 2 <;> simp [matrixMode01Dims, kronDims, hm]
  refine curveDegeneratesTo_of_coordMap (fun m x => Fin.cast (hdim m) x) fun idx => ?_
  simp only [matrixMode01Tensor, kronTensor]
  have h0 : (⟨0, by omega⟩ : Fin k).val < 2 := by simp
  have h1 : (⟨1, by omega⟩ : Fin k).val < 2 := by simp
  have hdim0 : matrixMode01Dims k N₁ ⟨0, by omega⟩ = N₁ := by simp [matrixMode01Dims]
  have hdim0' : matrixMode01Dims k N₂ ⟨0, by omega⟩ = N₂ := by simp [matrixMode01Dims]
  have hdim1 : matrixMode01Dims k N₁ ⟨1, by omega⟩ = N₁ := by simp [matrixMode01Dims]
  have hdim1' : matrixMode01Dims k N₂ ⟨1, by omega⟩ = N₂ := by simp [matrixMode01Dims]
  have h0_eq : (idx ⟨0, by omega⟩).val = (idx ⟨1, by omega⟩).val ↔
      ((fstIdx (Fin.cast (hdim ⟨0, by omega⟩) (idx ⟨0, by omega⟩))).val =
        (fstIdx (Fin.cast (hdim ⟨1, by omega⟩) (idx ⟨1, by omega⟩))).val ∧
       (sndIdx (Fin.cast (hdim ⟨0, by omega⟩) (idx ⟨0, by omega⟩))).val =
        (sndIdx (Fin.cast (hdim ⟨1, by omega⟩) (idx ⟨1, by omega⟩))).val) := by
    simp only [fstIdx, sndIdx, Fin.val_cast, hdim0', hdim1']
    constructor
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
    · rintro ⟨hd, hm⟩
      have hdiv0 := (Nat.div_add_mod (idx ⟨0, by omega⟩).val N₂).symm
      have hdiv1 := (Nat.div_add_mod (idx ⟨1, by omega⟩).val N₂).symm
      rw [hdiv0, hdiv1, hd, hm]
  by_cases h : (idx ⟨0, by omega⟩).val = (idx ⟨1, by omega⟩).val
  · rcases h0_eq.mp h with ⟨hf, hs⟩
    rw [ite_eq_left h, ite_eq_left hf, ite_eq_left hs, mul_one]
  · rw [ite_eq_right h]
    by_cases hf : (fstIdx (Fin.cast (hdim ⟨0, by omega⟩) (idx ⟨0, by omega⟩))).val =
        (fstIdx (Fin.cast (hdim ⟨1, by omega⟩) (idx ⟨1, by omega⟩))).val
    · have hs : ¬ ((sndIdx (Fin.cast (hdim ⟨0, by omega⟩) (idx ⟨0, by omega⟩))).val =
          (sndIdx (Fin.cast (hdim ⟨1, by omega⟩) (idx ⟨1, by omega⟩))).val) :=
        fun hs => h (h0_eq.mpr ⟨hf, hs⟩)
      rw [ite_eq_left hf, ite_eq_right hs, mul_zero]
    · rw [ite_eq_right hf, zero_mul]

/-- Kronecker power factorization for `matrixMode01Tensor`:
`matrixMode01Tensor K k (N ^ m) ⊴ kronPow (matrixMode01Tensor K k N) m`. -/
theorem matrixMode01Tensor_kronPow_degen {K : Type*} [CommRing K] {k : Nat} (hk : 2 ≤ k) (N : Nat) :
    ∀ m : Nat, CurveDegeneratesTo (matrixMode01Tensor K k (N ^ m) hk)
      (kronPow (matrixMode01Tensor K k N hk) m)
  | 0 => curveDegeneratesTo_of_coordMap (fun _ _ => ⟨0, by simp⟩) fun idx => by
      simp only [matrixMode01Tensor, kronPow]
      have h0 : (idx ⟨0, by omega⟩).val < 1 := by
        have := (idx ⟨0, by omega⟩).isLt; simpa [matrixMode01Dims] using this
      have h1 : (idx ⟨1, by omega⟩).val < 1 := by
        have := (idx ⟨1, by omega⟩).isLt; simpa [matrixMode01Dims] using this
      rw [ite_eq_left (by omega)]
  | m + 1 =>
      curveDegeneratesTo_trans (matrixMode01Tensor_kron_degen hk (N ^ m) N)
        (curveDegeneratesTo_kron (matrixMode01Tensor_kronPow_degen hk N m)
          (curveDegeneratesTo_refl _))

/-! ## Section 1: Construction 3 — Repaired Theorem 3.3 (Order `d + 1`) -/

/-- Repaired Theorem 3.3 border-rank upper bound for order `d + 1` (`2 ≤ d`):
`n^d + 2 * n^(d - 1) + n^2 * ((n + 1)^(d - 2) - n^(d - 2)) + 1`.
Fixes the off-by-one `C(d - 3, k)` error in the printed Claim 4 (`C(d - 2, k)` strict subsets of
the `d - 2` middle modes `{2, ..., d - 1}`). -/
def repairedThm33Bound (d n : Nat) : Nat :=
  n ^ d + 2 * n ^ (d - 1) + n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) + 1

/-- First tensor `T₁` of Construction 3: `d`-legged order-`(d + 1)` spider with uniform leg weight
`n`. -/
noncomputable def constr3T1 (K : Type*) [Zero K] [One K] (d n : Nat) :
    OrderKTensor K (spiderDims (fun _ : Fin d => n)) :=
  spiderTensor K (fun _ : Fin d => n)

/-- Second tensor `T₂` of Construction 3: rank-`N` matrix on modes `0, 1` in order-`(d + 1)`
space. -/
def constr3T2 (K : Type*) [Zero K] [One K] (d N : Nat) (hd : 1 ≤ d) :
    OrderKTensor K (matrixMode01Dims (d + 1) N) :=
  matrixMode01Tensor K (d + 1) N (by omega)

/-- Exact border rank of `constr3T1` is `n ^ d`. -/
theorem constr3T1_curveBorderRankK_eq {K : Type*} [Field K] (d n : Nat) :
    curveBorderRankK (constr3T1 K d n) = n ^ d := by
  rw [constr3T1, spiderTensor_curveBorderRankK_eq]
  simp

/-- Exact border rank of `constr3T2` is `N`. -/
theorem constr3T2_curveBorderRankK_eq {K : Type*} [Field K] {d : Nat} (hd : 1 ≤ d) (N : Nat) :
    curveBorderRankK (constr3T2 K d N hd) = N :=
  matrixMode01Tensor_curveBorderRankK_eq (by omega) N

/-- Direct coordinate projection reduction for Construction 3: for `N ≤ n ^ d`,
`T₁ ⊕ T₂(N) ⊴ T₁ ⊕ T₂(n^d)` without Zariski semicontinuity. -/
theorem constr3_directSum_mono_degen {K : Type*} [CommRing K] {d n N : Nat} (hd : 1 ≤ d)
    (hN : N ≤ n ^ d) :
    CurveDegeneratesTo (directSum (constr3T1 K d n) (constr3T2 K d N hd))
      (directSum (constr3T1 K d n) (constr3T2 K d (n ^ d) hd)) :=
  curveDegeneratesTo_directSum (curveDegeneratesTo_refl _)
    (matrixMode01Tensor_mono_degen (by omega) hN)

private abbrev Constr3Dims (d n : Nat) : Fin (d + 1) → Nat :=
  directSumDims (spiderDims (fun _ : Fin d => n)) (matrixMode01Dims (d + 1) (n ^ d))

private lemma spiderDims_const_castSucc {d n : Nat} (m : Fin (d + 1)) (hm : m.val < d) :
    spiderDims (fun _ : Fin d => n) m = n := by
  have h : m = (⟨m.val, hm⟩ : Fin d).castSucc := Fin.ext rfl
  rw [h, spiderDims, Fin.lastCases_castSucc]

private lemma constr3Dims_eq_01 {d n : Nat} (m : Fin (d + 1)) (hm : m.val < 2) (hd : 2 ≤ d) :
    Constr3Dims d n m = n + n ^ d := by
  have hlt : m.val < d := by omega
  have hm_eq : m = (⟨m.val, hlt⟩ : Fin d).castSucc := Fin.ext rfl
  simp only [Constr3Dims, directSumDims, matrixMode01Dims, hm, ↓reduceIte]
  conv_lhs => rw [hm_eq]; dsimp only [spiderDims]; rw [Fin.lastCases_castSucc]

private lemma constr3Dims_eq_mid {d n : Nat} (m : Fin (d + 1)) (h2 : 2 ≤ m.val) (hd : m.val < d) :
    Constr3Dims d n m = n + 1 := by
  have hnot2 : ¬ m.val < 2 := by omega
  have hm_eq : m = (⟨m.val, hd⟩ : Fin d).castSucc := Fin.ext rfl
  simp only [Constr3Dims, directSumDims, matrixMode01Dims, hnot2, ↓reduceIte]
  conv_lhs => rw [hm_eq]; dsimp only [spiderDims]; rw [Fin.lastCases_castSucc]

private lemma constr3Dims_eq_last (d n : Nat) (hd : 2 ≤ d) :
    Constr3Dims d n (Fin.last d) = n ^ d + 1 := by
  have hnot2 : ¬ d < 2 := by omega
  simp [Constr3Dims, directSumDims, spiderDims, matrixMode01Dims, hnot2]

private noncomputable def constr3Enc (d n : Nat) : (Fin d → Fin n) ≃ Fin (n ^ d) :=
  (spiderCenterEquiv (fun _ : Fin d => n)).trans (finCongr (by simp))

private noncomputable def constr3Q (K : Type*) [CommRing K] (d n : Nat) (I : Fin d → Fin n)
    (m : Fin (d + 1)) (x : Fin (Constr3Dims d n m)) : Polynomial K :=
  if _h0 : m.val < 2 then
    if hm : m.val < d then
      (if x.val = (I ⟨m.val, hm⟩).val then 1 else 0) +
        (if x.val = n + (constr3Enc d n I).val then Polynomial.X ^ (d - 1) else 0)
    else 0
  else if hm : m.val < d then
    (if x.val = (I ⟨m.val, hm⟩).val then Polynomial.X else 0) +
      (if x.val = n then 1 else 0)
  else
    (if x.val = (constr3Enc d n I).val then Polynomial.X ^ d else 0) +
      (if x.val = n ^ d then 1 else 0)

private noncomputable def constr3P (K : Type*) [CommRing K] (d n : Nat)
    (m : Fin (d + 1)) (x : Fin (Constr3Dims d n m)) : Polynomial K :=
  if m.val < 2 then
    if x.val < n then 1 else 0
  else if m.val < d then
    if x.val < n then Polynomial.X else (n : Polynomial K)
  else
    if x.val = n ^ d then -1 else 0

private noncomputable def constr3P1 (K : Type*) [CommRing K] (d n : Nat) (hd : 2 ≤ d)
    (a₀ : Fin n) (g : Fin (d - 2) → Fin n)
    (m : Fin (d + 1)) (x : Fin (Constr3Dims d n m)) : Polynomial K :=
  if h0 : m.val = 0 then
    if x.val = a₀.val then 1 else 0
  else if hm1 : m.val = 1 then
    if hx : n ≤ x.val then
      let I := (constr3Enc d n).symm ⟨x.val - n, by
        have := lt_of_lt_of_eq x.isLt (constr3Dims_eq_01 m (by omega) hd); omega⟩
      if I ⟨0, by omega⟩ = a₀ ∧ ∀ j : Fin (d - 2), I ⟨j.val + 2, by omega⟩ = g j then
        Polynomial.X ^ (d - 1)
      else 0
    else 0
  else if hm : m.val < d then
    (if x.val = (g ⟨m.val - 2, by omega⟩).val then Polynomial.X else 0) +
      (if x.val = n then 1 else 0)
  else
    if x.val = n ^ d then -1 else 0

private noncomputable def constr3P2 (K : Type*) [CommRing K] (d n : Nat) (hd : 2 ≤ d)
    (a₁ : Fin n) (g : Fin (d - 2) → Fin n)
    (m : Fin (d + 1)) (x : Fin (Constr3Dims d n m)) : Polynomial K :=
  if hm0 : m.val = 0 then
    if hx : n ≤ x.val then
      let I := (constr3Enc d n).symm ⟨x.val - n, by
        have := lt_of_lt_of_eq x.isLt (constr3Dims_eq_01 m (by omega) hd); omega⟩
      if I ⟨1, by omega⟩ = a₁ ∧ ∀ j : Fin (d - 2), I ⟨j.val + 2, by omega⟩ = g j then
        Polynomial.X ^ (d - 1)
      else 0
    else 0
  else if hm1 : m.val = 1 then
    if x.val = a₁.val then 1 else 0
  else if hm : m.val < d then
    (if x.val = (g ⟨m.val - 2, by omega⟩).val then Polynomial.X else 0) +
      (if x.val = n then 1 else 0)
  else
    if x.val = n ^ d then -1 else 0

private noncomputable def constr3Ppp (K : Type*) [CommRing K] (d n : Nat) (hd : 2 ≤ d)
    (J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ})
    (a₀ a₁ : Fin n) (f : J.1 → Fin n)
    (m : Fin (d + 1)) (x : Fin (Constr3Dims d n m)) : Polynomial K :=
  if h0 : m.val = 0 then
    if x.val = a₀.val then 1 else 0
  else if h1 : m.val = 1 then
    if x.val = a₁.val then 1 else 0
  else if hm : m.val < d then
    if hmem : (⟨m.val - 2, by omega⟩ : Fin (d - 2)) ∈ J.1 then
      if x.val = (f ⟨⟨m.val - 2, by omega⟩, hmem⟩).val then Polynomial.X else 0
    else
      if x.val = n then 1 else 0
  else
    if hx : x.val < n ^ d then
      let I := (constr3Enc d n).symm ⟨x.val, hx⟩
      if I ⟨0, by omega⟩ = a₀ ∧ I ⟨1, by omega⟩ = a₁ ∧
          ∀ j : J.1, I ⟨j.1.val + 2, by omega⟩ = f j then
        -(Polynomial.X ^ d)
      else 0
    else 0

private lemma prod_fin_succ_split {R : Type*} [CommMonoid R] {d : Nat} (hd : 2 ≤ d)
    (f : Fin (d + 1) → R) :
    (∏ m : Fin (d + 1), f m) =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
        (∏ j : Fin (d - 2), f ⟨j.val + 2, by omega⟩) * f (Fin.last d) := by
  let eqv : (Fin 2 ⊕ Fin (d - 2)) ⊕ Unit ≃ Fin (d + 1) :=
    { toFun := fun s => match s with
        | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
        | Sum.inl (Sum.inr j) => ⟨j.val + 2, by omega⟩
        | Sum.inr () => Fin.last d
      invFun := fun m =>
        if h0 : m.val < 2 then Sum.inl (Sum.inl ⟨m.val, h0⟩)
        else if h1 : m.val < d then Sum.inl (Sum.inr ⟨m.val - 2, by omega⟩)
        else Sum.inr ()
      left_inv := fun s => by
        rcases s with (i | j) | ⟨⟩
        · simp [i.isLt]
        · have h1 : ¬ j.val + 2 < 2 := by omega
          have h2 : j.val + 2 < d := by omega
          simp [h1, h2]
        · have h1 : ¬ d < 2 := by omega
          simp [h1]
      right_inv := fun m => by
        by_cases h0 : m.val < 2
        · simp [h0]
        · by_cases h1 : m.val < d
          · simp [h0, h1]; ext; dsimp; omega
          · simp [h0, h1]; ext; have := m.isLt; simp; omega }
  rw [← Equiv.prod_comp eqv f, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fin.prod_univ_two, Fintype.prod_unique (ι := Unit)]
  simp [eqv]

private def constr3LegSplit (d n : Nat) (hd : 2 ≤ d) :
    (Fin d → Fin n) ≃ (Fin n × Fin n) × (Fin (d - 2) → Fin n) :=
  { toFun := fun I => ((I ⟨0, by omega⟩, I ⟨1, by omega⟩), fun j => I ⟨j.val + 2, by omega⟩)
    invFun := fun p m =>
      if h0 : m.val = 0 then p.1.1
      else if h1 : m.val = 1 then p.1.2
      else p.2 ⟨m.val - 2, by omega⟩
    left_inv := fun I => by
      funext m
      by_cases h0 : m.val = 0
      · simp only [dite_eq_left h0]; congr 1; exact Fin.ext h0.symm
      · by_cases h1 : m.val = 1
        · simp only [dite_eq_right h0, dite_eq_left h1]; congr 1; exact Fin.ext h1.symm
        · simp only [dite_eq_right h0, dite_eq_right h1]; congr 1; exact Fin.ext (by dsimp; omega)
    right_inv := fun p => by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => ?_)
      · simp
      · simp
      · have h0 : j.val + 2 ≠ 0 := by omega
        have h1 : j.val + 2 ≠ 1 := by omega
        simp only [dite_eq_right h0, dite_eq_right h1, Nat.add_sub_cancel] }

private lemma constr3_card_Ppp (d n : Nat) :
    Fintype.card (Σ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ},
      Fin n × Fin n × (J.1 → Fin n)) =
    n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) := by
  classical
  rw [Fintype.card_sigma]
  have hterm : ∀ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ},
      Fintype.card (Fin n × Fin n × (J.1 → Fin n)) = n ^ 2 * n ^ J.1.card := fun J => by
    simp [sq, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum_all : (∑ S : Finset (Fin (d - 2)), n ^ S.card) = (n + 1) ^ (d - 2) := by
    have hpow := (add_pow n 1 (d - 2)).symm
    have hps : (∑ S ∈ (Finset.univ : Finset (Fin (d - 2))).powerset, n ^ S.card) =
        ∑ S : Finset (Fin (d - 2)), n ^ S.card := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp
    rw [← hps]
    have h1 : (∑ S ∈ (Finset.univ : Finset (Fin (d - 2))).powerset, n ^ S.card) =
        ∏ _i : Fin (d - 2), (n + 1) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : (∑ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ}, n ^ J.1.card) +
      n ^ (d - 2) = ∑ S : Finset (Fin (d - 2)), n ^ S.card := by
    have huniv : (Finset.univ : Finset (Fin (d - 2))).card = d - 2 := by simp
    have herase := Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin (d - 2))))
      (fun S => n ^ S.card) (Finset.mem_univ (Finset.univ : Finset (Fin (d - 2))))
    rw [huniv] at herase
    exact (congrArg (· + n ^ (d - 2))
      (Finset.sum_subtype (Finset.univ.erase Finset.univ)
        (fun S => by simp) (fun S => n ^ S.card)).symm).trans herase
  omega

private lemma constr3_mid_sum_eq {K : Type*} [CommRing K] {d n : Nat} (hd : 2 ≤ d)
    (j : Fin (d - 2)) (x : Fin (Constr3Dims d n ⟨j.val + 2, by omega⟩)) :
    (∑ a : Fin n, ((if x.val = a.val then (Polynomial.X : Polynomial K) else 0) +
        (if x.val = n then 1 else 0))) =
      if x.val < n then Polynomial.X else (n : Polynomial K) := by
  have hlt : x.val < n + 1 :=
    lt_of_lt_of_eq x.isLt (constr3Dims_eq_mid ⟨j.val + 2, by omega⟩ (by simp) (by simp; omega))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hx : x.val < n
  · have hne : x.val ≠ n := by omega
    rw [ite_eq_left hx, ite_eq_right hne, mul_zero, add_zero]
    have h1 : (∑ a : Fin n, if x.val = a.val then (Polynomial.X : Polynomial K) else 0) =
        ∑ a : Fin n, if a = ⟨x.val, hx⟩ then Polynomial.X else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hiff : x.val = a.val ↔ a = ⟨x.val, hx⟩ :=
        ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
      simp [hiff]
    rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · have heq : x.val = n := by omega
    rw [ite_eq_right hx, ite_eq_left heq, mul_one]
    have h0 : (∑ a : Fin n, if x.val = a.val then (Polynomial.X : Polynomial K) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => ite_eq_right (by have := a.isLt; omega)
    rw [h0, zero_add]

private lemma constr3_Ppp_sum_VVV {K : Type*} [CommRing K] {d n : Nat} (hd : 2 ≤ d)
    (idx : MultiIdx (Constr3Dims d n))
    (h0 : (idx ⟨0, by omega⟩).val < n) (h1 : (idx ⟨1, by omega⟩).val < n)
    (hlast : (idx (Fin.last d)).val < n ^ d) :
    let J_idx : Finset (Fin (d - 2)) :=
      Finset.univ.filter fun j => (idx ⟨j.val + 2, by omega⟩).val < n
    let I_last := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
    (∑ t : (Σ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ},
        Fin n × Fin n × (J.1 → Fin n)),
      ∏ m : Fin (d + 1), constr3Ppp K d n hd t.1 t.2.1 t.2.2.1 t.2.2.2 m (idx m)) =
    if J_idx = Finset.univ then 0
    else -(if I_last ⟨0, by omega⟩ = ⟨(idx ⟨0, by omega⟩).val, h0⟩ ∧
        I_last ⟨1, by omega⟩ = ⟨(idx ⟨1, by omega⟩).val, h1⟩ ∧
        ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
          I_last ⟨j.val + 2, by omega⟩ =
            ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩
      then Polynomial.X ^ (d + J_idx.card) else 0) := by
  classical
  intro J_idx I_last
  let a₀ : Fin n := ⟨(idx ⟨0, by omega⟩).val, h0⟩
  let a₁ : Fin n := ⟨(idx ⟨1, by omega⟩).val, h1⟩
  have hmid_val : ∀ j : Fin (d - 2), (idx ⟨j.val + 2, by omega⟩).val < n + 1 := fun j =>
    lt_of_lt_of_eq (idx ⟨j.val + 2, by omega⟩).isLt
      (constr3Dims_eq_mid ⟨j.val + 2, by omega⟩ (by simp) (by simp; omega))
  have hprod_eval : ∀ (J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ})
      (b₀ b₁ : Fin n) (f : J.1 → Fin n),
      (∏ m : Fin (d + 1), constr3Ppp K d n hd J b₀ b₁ f m (idx m)) =
        (if b₀ = a₀ then (1 : Polynomial K) else 0) *
        (if b₁ = a₁ then 1 else 0) *
        (∏ j : Fin (d - 2),
          if hmem : j ∈ J.1 then
            if (idx ⟨j.val + 2, by omega⟩).val = (f ⟨j, hmem⟩).val then Polynomial.X else 0
          else if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) *
        (if I_last ⟨0, by omega⟩ = b₀ ∧ I_last ⟨1, by omega⟩ = b₁ ∧
            ∀ j : J.1, I_last ⟨j.1.val + 2, by omega⟩ = f j then -(Polynomial.X ^ d) else 0) := by
    intro J b₀ b₁ f
    rw [prod_fin_succ_split hd]
    have e0 : constr3Ppp K d n hd J b₀ b₁ f ⟨0, by omega⟩ (idx ⟨0, by omega⟩) =
        if b₀ = a₀ then 1 else 0 := by
      rw [constr3Ppp, dite_eq_left rfl]
      exact if_congr ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩ rfl rfl
    have e1 : constr3Ppp K d n hd J b₀ b₁ f ⟨1, by omega⟩ (idx ⟨1, by omega⟩) =
        if b₁ = a₁ then 1 else 0 := by
      rw [constr3Ppp, dite_eq_right Nat.one_ne_zero, dite_eq_left rfl]
      exact if_congr ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩ rfl rfl
    have emid : ∀ j : Fin (d - 2),
        constr3Ppp K d n hd J b₀ b₁ f ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩) =
          if hmem : j ∈ J.1 then
            if (idx ⟨j.val + 2, by omega⟩).val = (f ⟨j, hmem⟩).val then Polynomial.X else 0
          else if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0 := fun j => by
      have hne0 : j.val + 2 ≠ 0 := by omega
      have hne1 : j.val + 2 ≠ 1 := by omega
      have hlt : j.val + 2 < d := by omega
      have hsub : (⟨j.val + 2 - 2, by omega⟩ : Fin (d - 2)) = j := Fin.ext (by dsimp; omega)
      simp only [constr3Ppp, hne0, hne1, ↓reduceDIte, dite_eq_left hlt, hsub]
    have elast : constr3Ppp K d n hd J b₀ b₁ f (Fin.last d) (idx (Fin.last d)) =
        if I_last ⟨0, by omega⟩ = b₀ ∧ I_last ⟨1, by omega⟩ = b₁ ∧
            ∀ j : J.1, I_last ⟨j.1.val + 2, by omega⟩ = f j then -(Polynomial.X ^ d) else 0 := by
      have hne0 : (Fin.last d).val ≠ 0 := by simp; omega
      have hne1 : (Fin.last d).val ≠ 1 := by simp; omega
      have hnot : ¬ (Fin.last d).val < d := by simp
      simp only [constr3Ppp, hne0, hne1, ↓reduceDIte, dite_eq_right hnot, dite_eq_left hlast, I_last]
    rw [e0, e1, elast]
    congr 2
    exact Finset.prod_congr rfl fun j _ => emid j
  have hvanish_J : ∀ (J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ}),
      J.1 ≠ J_idx →
      ∀ (b₀ b₁ : Fin n) (f : J.1 → Fin n),
        (∏ m : Fin (d + 1), constr3Ppp K d n hd J b₀ b₁ f m (idx m)) = 0 := by
    intro J hne b₀ b₁ f
    rw [hprod_eval]
    have hex : ∃ j : Fin (d - 2), (j ∈ J.1 ∧ j ∉ J_idx) ∨ (j ∉ J.1 ∧ j ∈ J_idx) := by
      by_contra hall; push Not at hall
      exact hne (Finset.ext fun j => ⟨fun h => (hall j).1 h, fun h => by_contra fun hn => (hall j).2 hn h⟩)
    rcases hex with ⟨j₀, ⟨hin, hout⟩ | ⟨hout, hin⟩⟩
    · have hzero : (∏ j : Fin (d - 2),
          if hmem : j ∈ J.1 then
            if (idx ⟨j.val + 2, by omega⟩).val = (f ⟨j, hmem⟩).val then (Polynomial.X : Polynomial K)
            else 0
          else if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [dite_eq_left hin]
        have hge : ¬ (idx ⟨j₀.val + 2, by omega⟩).val < n := by
          simpa [J_idx] using hout
        exact ite_eq_right (by have := (f ⟨j₀, hin⟩).isLt; omega)
      rw [hzero, mul_zero, zero_mul]
    · have hzero : (∏ j : Fin (d - 2),
          if hmem : j ∈ J.1 then
            if (idx ⟨j.val + 2, by omega⟩).val = (f ⟨j, hmem⟩).val then (Polynomial.X : Polynomial K)
            else 0
          else if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [dite_eq_right hout]
        have hlt : (idx ⟨j₀.val + 2, by omega⟩).val < n := (Finset.mem_filter.mp hin).2
        exact ite_eq_right (by omega)
      rw [hzero, mul_zero, zero_mul]
  rw [Fintype.sum_sigma]
  by_cases hJ_univ : J_idx = Finset.univ
  · rw [ite_eq_left hJ_univ]
    refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun p _ => ?_
    exact hvanish_J J (by rw [hJ_univ]; exact J.2) p.1 p.2.1 p.2.2
  · rw [ite_eq_right hJ_univ]
    let J₀ : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ} := ⟨J_idx, hJ_univ⟩
    rw [Finset.sum_eq_single J₀]
    · let f₀ : J₀.1 → Fin n := fun j =>
        ⟨(idx ⟨j.1.val + 2, by omega⟩).val, (Finset.mem_filter.mp j.2).2⟩
      rw [Finset.sum_eq_single (a₀, a₁, f₀)]
      · rw [hprod_eval, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
        have hmid_pow : (∏ j : Fin (d - 2),
            if hmem : j ∈ J₀.1 then
              if (idx ⟨j.val + 2, by omega⟩).val = (f₀ ⟨j, hmem⟩).val
              then (Polynomial.X : Polynomial K) else 0
            else if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) =
            Polynomial.X ^ J_idx.card := by
          have hterm : ∀ j : Fin (d - 2),
              (if hmem : j ∈ J₀.1 then
                if (idx ⟨j.val + 2, by omega⟩).val = (f₀ ⟨j, hmem⟩).val
                then (Polynomial.X : Polynomial K) else 0
              else if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) =
              if j ∈ J_idx then Polynomial.X else 1 := fun j => by
            by_cases hmem : j ∈ J_idx
            · rw [dite_eq_left hmem, ite_eq_left hmem, ite_eq_left rfl]
            · rw [dite_eq_right hmem, ite_eq_right hmem]
              have hge : ¬ (idx ⟨j.val + 2, by omega⟩).val < n := by simpa [J_idx] using hmem
              have := hmid_val j
              exact ite_eq_left (by omega)
          simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 1; congr 1; ext j; simp
        rw [hmid_pow]
        have hcond_iff :
            (I_last ⟨0, by omega⟩ = a₀ ∧ I_last ⟨1, by omega⟩ = a₁ ∧
              ∀ j : J₀.1, I_last ⟨j.1.val + 2, by omega⟩ = f₀ j) ↔
            (I_last ⟨0, by omega⟩ = a₀ ∧ I_last ⟨1, by omega⟩ = a₁ ∧
              ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
                I_last ⟨j.val + 2, by omega⟩ =
                  ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩) := by
          constructor
          · rintro ⟨c0, c1, cf⟩; exact ⟨c0, c1, fun j hj => cf ⟨j, hj⟩⟩
          · rintro ⟨c0, c1, cf⟩; exact ⟨c0, c1, fun j => cf j.1 j.2⟩
        by_cases hc : I_last ⟨0, by omega⟩ = a₀ ∧ I_last ⟨1, by omega⟩ = a₁ ∧
            ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
              I_last ⟨j.val + 2, by omega⟩ =
                ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩
        · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]
          rw [mul_neg, ← pow_add, add_comm]
        · rw [ite_eq_right (mt hcond_iff.mp hc), ite_eq_right hc, mul_zero, neg_zero]
      · intro p _ hpne
        rw [hprod_eval]
        by_cases hb0 : p.1 = a₀
        · by_cases hb1 : p.2.1 = a₁
          · have hfne : p.2.2 ≠ f₀ := fun hf =>
              hpne (Prod.ext hb0 (Prod.ext hb1 hf))
            have hex : ∃ j : J₀.1, p.2.2 j ≠ f₀ j := by
              by_contra hall; push Not at hall
              exact hfne (funext hall)
            rcases hex with ⟨j₀, hjne⟩
            have hzero : (∏ j : Fin (d - 2),
                if hmem : j ∈ J₀.1 then
                  if (idx ⟨j.val + 2, by omega⟩).val = (p.2.2 ⟨j, hmem⟩).val
                  then (Polynomial.X : Polynomial K) else 0
                else if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ j₀.1) ?_
              rw [dite_eq_left j₀.2]
              exact ite_eq_right (fun heq => hjne (Fin.ext heq.symm))
            rw [hzero, mul_zero, zero_mul]
          · rw [ite_eq_right hb1, mul_zero, zero_mul, zero_mul]
        · rw [ite_eq_right hb0, zero_mul, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro J _ hJne
      refine Finset.sum_eq_zero fun p _ => hvanish_J J (fun h => hJne (Subtype.ext h)) p.1 p.2.1 p.2.2
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Repaired Construction 3 Border-Rank Upper Bound Over Arbitrary `[CommRing K]`:**
For every `2 ≤ d` and `1 ≤ n` over any `[CommRing K]`,
`HasCurveBorderRankKLe (T₁ ⊕ T₂(n^d)) (repairedThm33Bound d n)`. -/
theorem constr3_directSum_hasCurveBorderRankKLe {K : Type*} [CommRing K] {d n : Nat}
    (hd : 2 ≤ d) (_hn : 1 ≤ n) :
    HasCurveBorderRankKLe
      (directSum (constr3T1 K d n) (constr3T2 K d (n ^ d) (by omega)))
      (repairedThm33Bound d n) := by
  classical
  let ι :=
    (Fin d → Fin n) ⊕ Unit ⊕ (Fin n × (Fin (d - 2) → Fin n)) ⊕
      (Fin n × (Fin (d - 2) → Fin n)) ⊕
      (Σ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ}, Fin n × Fin n × (J.1 → Fin n))
  have hcard : Fintype.card ι = repairedThm33Bound d n := by
    have hpow_d1 : n * n ^ (d - 2) = n ^ (d - 1) := by
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      rw [hd1, pow_succ']
    simp only [ι, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit,
      Fintype.card_prod, constr3_card_Ppp, hpow_d1, repairedThm33Bound]
    omega
  let u : ι → (∀ m : Fin (d + 1), Fin (Constr3Dims d n m) → Polynomial K) := fun t =>
    match t with
    | Sum.inl I => constr3Q K d n I
    | Sum.inr (Sum.inl ()) => constr3P K d n
    | Sum.inr (Sum.inr (Sum.inl p)) => constr3P1 K d n hd p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => constr3P2 K d n hd p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => constr3Ppp K d n hd p.1 p.2.1 p.2.2.1 p.2.2.2
  -- Define explicit polynomial remainder `rem idx` for the 4 higher-degree blocks.
  let m0 : Fin (d + 1) := ⟨0, by omega⟩
  let m1 : Fin (d + 1) := ⟨1, by omega⟩
  let rem : OrderKTensor (Polynomial K) (Constr3Dims d n) := fun idx =>
    if h0 : (idx m0).val < n then
      if h1 : (idx m1).val < n then 0
      else if hlast : (idx (Fin.last d)).val < n ^ d then
        let I := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
        (if (idx m0).val = (I ⟨0, by omega⟩).val then 1 else 0) *
          (if (idx m1).val = n + (constr3Enc d n I).val then 1 else 0) *
          (∏ j : Fin (d - 2), constr3Q K d n I ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩))
      else 0
    else if h1 : (idx m1).val < n then
      if hlast : (idx (Fin.last d)).val < n ^ d then
        let I := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
        (if (idx m0).val = n + (constr3Enc d n I).val then 1 else 0) *
          (if (idx m1).val = (I ⟨1, by omega⟩).val then 1 else 0) *
          (∏ j : Fin (d - 2), constr3Q K d n I ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩))
      else 0
    else if hlast : (idx (Fin.last d)).val < n ^ d then
      let I := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
      Polynomial.X ^ (d - 1) *
        (if (idx m0).val = n + (constr3Enc d n I).val then 1 else 0) *
        (if (idx m1).val = n + (constr3Enc d n I).val then 1 else 0) *
        (∏ j : Fin (d - 2), constr3Q K d n I ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩))
    else
      let J_idx := Finset.univ.filter fun j : Fin (d - 2) => (idx ⟨j.val + 2, by omega⟩).val < n
      if hJ : J_idx.Nonempty then
        let I0 := (constr3Enc d n).symm ⟨(idx m0).val - n, by
          have := lt_of_lt_of_eq (idx m0).isLt (constr3Dims_eq_01 m0 (by simp [m0]) hd); omega⟩
        if (idx m1).val = n + (constr3Enc d n I0).val ∧
            ∀ j : Fin (d - 2), j ∈ J_idx → (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
        then Polynomial.X ^ (J_idx.card - 1) else 0
      else 0
  refine hasCurveBorderRankKLe_of_fintype _ hcard (2 * d - 2) u rem fun idx => ?_
  simp only [ι, u, Fintype.sum_sum_type, Fintype.sum_unique]
  -- Useful dimension bounds for idx
  have hlast_lt : (idx (Fin.last d)).val < n ^ d + 1 :=
    lt_of_lt_of_eq (idx (Fin.last d)).isLt (constr3Dims_eq_last d n hd)
  have h0_lt : (idx m0).val < n + n ^ d :=
    lt_of_lt_of_eq (idx m0).isLt (constr3Dims_eq_01 m0 (by simp [m0]) hd)
  have h1_lt : (idx m1).val < n + n ^ d :=
    lt_of_lt_of_eq (idx m1).isLt (constr3Dims_eq_01 m1 (by simp [m1]) hd)
  have hmid_lt : ∀ j : Fin (d - 2), (idx ⟨j.val + 2, by omega⟩).val < n + 1 := fun j =>
    lt_of_lt_of_eq (idx ⟨j.val + 2, by omega⟩).isLt
      (constr3Dims_eq_mid ⟨j.val + 2, by omega⟩ (by simp) (by simp; omega))
  -- Zero helpers for P, P1, P2, Ppp outside their active blocks
  have hP_zero_of_last : (idx (Fin.last d)).val < n ^ d →
      (∏ m : Fin (d + 1), constr3P K d n m (idx m)) = 0 := fun hlt => by
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) ?_
    have hnot2 : ¬ (Fin.last d).val < 2 := by simp; omega
    have hnotd : ¬ (Fin.last d).val < d := by simp
    simp only [constr3P, hnot2, hnotd, ↓reduceIte, ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d)]
  have hP_zero_of_m0 : ¬ (idx m0).val < n →
      (∏ m : Fin (d + 1), constr3P K d n m (idx m)) = 0 := fun hge => by
    refine Finset.prod_eq_zero (Finset.mem_univ m0) ?_
    simp only [constr3P, m0, show (0 : Nat) < 2 by decide, ↓reduceIte, ite_eq_right hge]
  have hP_zero_of_m1 : ¬ (idx m1).val < n →
      (∏ m : Fin (d + 1), constr3P K d n m (idx m)) = 0 := fun hge => by
    refine Finset.prod_eq_zero (Finset.mem_univ m1) ?_
    simp only [constr3P, m1, show (1 : Nat) < 2 by decide, ↓reduceIte, ite_eq_right hge]
  have hP1_zero_of_last : (idx (Fin.last d)).val < n ^ d →
      (∑ p : Fin n × (Fin (d - 2) → Fin n), ∏ m : Fin (d + 1), constr3P1 K d n hd p.1 p.2 m (idx m)) = 0 :=
    fun hlt => Finset.sum_eq_zero fun p _ => Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) (by
      have hne0 : (Fin.last d).val ≠ 0 := by simp; omega
      have hne1 : (Fin.last d).val ≠ 1 := by simp; omega
      have hnotd : ¬ (Fin.last d).val < d := by simp
      simp only [constr3P1, hne0, hne1, ↓reduceDIte, dite_eq_right hnotd,
        ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d)])
  have hP1_zero_of_m0 : ¬ (idx m0).val < n →
      (∑ p : Fin n × (Fin (d - 2) → Fin n), ∏ m : Fin (d + 1), constr3P1 K d n hd p.1 p.2 m (idx m)) = 0 :=
    fun hge => Finset.sum_eq_zero fun p _ => Finset.prod_eq_zero (Finset.mem_univ m0) (by
      have hne : (idx m0).val ≠ p.1.val := by have := p.1.isLt; omega
      rw [constr3P1, dite_eq_left rfl, ite_eq_right hne])
  have hP1_zero_of_m1 : (idx m1).val < n →
      (∑ p : Fin n × (Fin (d - 2) → Fin n), ∏ m : Fin (d + 1), constr3P1 K d n hd p.1 p.2 m (idx m)) = 0 :=
    fun hlt => Finset.sum_eq_zero fun p _ => Finset.prod_eq_zero (Finset.mem_univ m1) (by
      have hnot : ¬ n ≤ (idx m1).val := by omega
      simp only [constr3P1, m1, Nat.one_ne_zero, ↓reduceDIte, dite_eq_right hnot])
  have hP2_zero_of_last : (idx (Fin.last d)).val < n ^ d →
      (∑ p : Fin n × (Fin (d - 2) → Fin n), ∏ m : Fin (d + 1), constr3P2 K d n hd p.1 p.2 m (idx m)) = 0 :=
    fun hlt => Finset.sum_eq_zero fun p _ => Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) (by
      have hne0 : (Fin.last d).val ≠ 0 := by simp; omega
      have hne1 : (Fin.last d).val ≠ 1 := by simp; omega
      have hnotd : ¬ (Fin.last d).val < d := by simp
      simp only [constr3P2, hne0, hne1, ↓reduceDIte, dite_eq_right hnotd,
        ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d)])
  have hP2_zero_of_m0 : (idx m0).val < n →
      (∑ p : Fin n × (Fin (d - 2) → Fin n), ∏ m : Fin (d + 1), constr3P2 K d n hd p.1 p.2 m (idx m)) = 0 :=
    fun hlt => Finset.sum_eq_zero fun p _ => Finset.prod_eq_zero (Finset.mem_univ m0) (by
      have hnot : ¬ n ≤ (idx m0).val := by omega
      simp only [constr3P2, m0, ↓reduceDIte, dite_eq_right hnot])
  have hP2_zero_of_m1 : ¬ (idx m1).val < n →
      (∑ p : Fin n × (Fin (d - 2) → Fin n), ∏ m : Fin (d + 1), constr3P2 K d n hd p.1 p.2 m (idx m)) = 0 :=
    fun hge => Finset.sum_eq_zero fun p _ => Finset.prod_eq_zero (Finset.mem_univ m1) (by
      have hne : (idx m1).val ≠ p.1.val := by have := p.1.isLt; omega
      rw [constr3P2, dite_eq_right Nat.one_ne_zero, dite_eq_left rfl, ite_eq_right hne])
  have hPpp_zero_of_last : ¬ (idx (Fin.last d)).val < n ^ d →
      (∑ t : (Σ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ}, Fin n × Fin n × (J.1 → Fin n)),
        ∏ m : Fin (d + 1), constr3Ppp K d n hd t.1 t.2.1 t.2.2.1 t.2.2.2 m (idx m)) = 0 :=
    fun hge => Finset.sum_eq_zero fun t _ => Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) (by
      have hne0 : (Fin.last d).val ≠ 0 := by simp; omega
      have hne1 : (Fin.last d).val ≠ 1 := by simp; omega
      have hnotd : ¬ (Fin.last d).val < d := by simp
      simp only [constr3Ppp, hne0, hne1, ↓reduceDIte, dite_eq_right hnotd, dite_eq_right hge])
  have hPpp_zero_of_m0 : ¬ (idx m0).val < n →
      (∑ t : (Σ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ}, Fin n × Fin n × (J.1 → Fin n)),
        ∏ m : Fin (d + 1), constr3Ppp K d n hd t.1 t.2.1 t.2.2.1 t.2.2.2 m (idx m)) = 0 :=
    fun hge => Finset.sum_eq_zero fun t _ => Finset.prod_eq_zero (Finset.mem_univ m0) (by
      have hne : (idx m0).val ≠ t.2.1.val := by have := t.2.1.isLt; omega
      rw [constr3Ppp, dite_eq_left rfl, ite_eq_right hne])
  have hPpp_zero_of_m1 : ¬ (idx m1).val < n →
      (∑ t : (Σ J : {S : Finset (Fin (d - 2)) // S ≠ Finset.univ}, Fin n × Fin n × (J.1 → Fin n)),
        ∏ m : Fin (d + 1), constr3Ppp K d n hd t.1 t.2.1 t.2.2.1 t.2.2.2 m (idx m)) = 0 :=
    fun hge => Finset.sum_eq_zero fun t _ => Finset.prod_eq_zero (Finset.mem_univ m1) (by
      have hne : (idx m1).val ≠ t.2.2.1.val := by have := t.2.2.1.isLt; omega
      rw [constr3Ppp, dite_eq_right Nat.one_ne_zero, dite_eq_left rfl, ite_eq_right hne])
  -- Helper: evaluate Q(I, idx) factored by mode
  have hQ_factor : ∀ I : Fin d → Fin n,
      (∏ m : Fin (d + 1), constr3Q K d n I m (idx m)) =
        ((if (idx m0).val = (I ⟨0, by omega⟩).val then 1 else 0) +
          (if (idx m0).val = n + (constr3Enc d n I).val then Polynomial.X ^ (d - 1) else 0)) *
        ((if (idx m1).val = (I ⟨1, by omega⟩).val then 1 else 0) +
          (if (idx m1).val = n + (constr3Enc d n I).val then Polynomial.X ^ (d - 1) else 0)) *
        (∏ j : Fin (d - 2),
          ((if (idx ⟨j.val + 2, by omega⟩).val = (I ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
            (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0))) *
        ((if (idx (Fin.last d)).val = (constr3Enc d n I).val then Polynomial.X ^ d else 0) +
          (if (idx (Fin.last d)).val = n ^ d then 1 else 0)) := fun I => by
    rw [prod_fin_succ_split hd]
    have e0 : constr3Q K d n I m0 (idx m0) =
        (if (idx m0).val = (I ⟨0, by omega⟩).val then 1 else 0) +
          (if (idx m0).val = n + (constr3Enc d n I).val then Polynomial.X ^ (d - 1) else 0) := by
      simp only [constr3Q, m0, dite_eq_left (by decide : (0 : Nat) < 2),
        dite_eq_left (by omega : (0 : Nat) < d)]
    have e1 : constr3Q K d n I m1 (idx m1) =
        (if (idx m1).val = (I ⟨1, by omega⟩).val then 1 else 0) +
          (if (idx m1).val = n + (constr3Enc d n I).val then Polynomial.X ^ (d - 1) else 0) := by
      simp only [constr3Q, m1, dite_eq_left (by decide : (1 : Nat) < 2),
        dite_eq_left (by omega : (1 : Nat) < d)]
    have em : ∀ j : Fin (d - 2),
        constr3Q K d n I ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩) =
          (if (idx ⟨j.val + 2, by omega⟩).val = (I ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
            (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) := fun j => by
      simp only [constr3Q, dite_eq_right (by omega : ¬ j.val + 2 < 2),
        dite_eq_left (by omega : j.val + 2 < d)]
    have el : constr3Q K d n I (Fin.last d) (idx (Fin.last d)) =
        (if (idx (Fin.last d)).val = (constr3Enc d n I).val then Polynomial.X ^ d else 0) +
          (if (idx (Fin.last d)).val = n ^ d then 1 else 0) := by
      simp only [constr3Q, dite_eq_right (by simp; omega : ¬ (Fin.last d).val < 2),
        dite_eq_right (by simp : ¬ (Fin.last d).val < d)]
    rw [e0, e1, el]; congr 2; exact Finset.prod_congr rfl fun j _ => em j
  -- Eight cases on (isV 0, isV 1, isV d)
  by_cases h0 : (idx m0).val < n <;>
    by_cases h1 : (idx m1).val < n <;>
    by_cases hlast : (idx (Fin.last d)).val < n ^ d
  · -- Case 1: (V, V, V) -> Q + P'' = X^(2d-2) * T₁(idx)
    rw [hP_zero_of_last hlast, hP1_zero_of_last hlast, hP2_zero_of_last hlast]
    simp only [zero_add, rem, dite_eq_left h0, dite_eq_left h1, mul_zero, add_zero]
    rw [constr3_Ppp_sum_VVV hd idx h0 h1 hlast]
    set J_idx : Finset (Fin (d - 2)) :=
      Finset.univ.filter fun j => (idx ⟨j.val + 2, by omega⟩).val < n
    set I_last := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
    have hQ_eval : (∑ I : Fin d → Fin n, ∏ m : Fin (d + 1), constr3Q K d n I m (idx m)) =
        if I_last ⟨0, by omega⟩ = ⟨(idx m0).val, h0⟩ ∧
           I_last ⟨1, by omega⟩ = ⟨(idx m1).val, h1⟩ ∧
           ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
             I_last ⟨j.val + 2, by omega⟩ =
               ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩
        then Polynomial.X ^ (d + J_idx.card) else 0 := by
      rw [Finset.sum_eq_single I_last]
      · rw [hQ_factor]
        have heq_l : (idx (Fin.last d)).val = (constr3Enc d n I_last).val := by simp [I_last]
        have hne_l : (idx (Fin.last d)).val ≠ n ^ d := by omega
        have hne0 : (idx m0).val ≠ n + (constr3Enc d n I_last).val := by omega
        have hne1 : (idx m1).val ≠ n + (constr3Enc d n I_last).val := by omega
        rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_left heq_l, ite_eq_right hne_l,
          add_zero, add_zero, add_zero]
        have hmid_eq : (∏ j : Fin (d - 2),
            ((if (idx ⟨j.val + 2, by omega⟩).val = (I_last ⟨j.val + 2, by omega⟩).val
              then (Polynomial.X : Polynomial K) else 0) +
              (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0))) =
            if ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
                I_last ⟨j.val + 2, by omega⟩ =
                  ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩
            then Polynomial.X ^ J_idx.card else 0 := by
          by_cases hm : ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
              I_last ⟨j.val + 2, by omega⟩ =
                ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩
          · rw [ite_eq_left hm]
            have hf : ∀ j : Fin (d - 2),
                ((if (idx ⟨j.val + 2, by omega⟩).val = (I_last ⟨j.val + 2, by omega⟩).val
                  then (Polynomial.X : Polynomial K) else 0) +
                  (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0)) =
                if j ∈ J_idx then Polynomial.X else 1 := fun j => by
              by_cases hj : j ∈ J_idx
              · have hlt : (idx ⟨j.val + 2, by omega⟩).val < n := (Finset.mem_filter.mp hj).2
                have heq : (idx ⟨j.val + 2, by omega⟩).val = (I_last ⟨j.val + 2, by omega⟩).val :=
                  (congrArg Fin.val (hm j hj)).symm
                rw [ite_eq_left hj, ite_eq_left heq, ite_eq_right (by omega), add_zero]
              · have hge : ¬ (idx ⟨j.val + 2, by omega⟩).val < n := by simpa [J_idx] using hj
                have heq : (idx ⟨j.val + 2, by omega⟩).val = n := by have := hmid_lt j; omega
                rw [ite_eq_right hj, ite_eq_left heq,
                  ite_eq_right (by have := (I_last ⟨j.val + 2, by omega⟩).isLt; omega), zero_add]
            simp_rw [hf, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            congr 1; congr 1; ext j; simp
          · rw [ite_eq_right hm]
            push Not at hm
            rcases hm with ⟨j₀, hj₀, hne⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            have hlt : (idx ⟨j₀.val + 2, by omega⟩).val < n := (Finset.mem_filter.mp hj₀).2
            have hne' : (idx ⟨j₀.val + 2, by omega⟩).val ≠ (I_last ⟨j₀.val + 2, by omega⟩).val :=
              fun h => hne (Fin.ext h.symm)
            have hne_n : (idx ⟨j₀.val + 2, by omega⟩).val ≠ n := by omega
            rw [ite_eq_right hne', ite_eq_right hne_n, add_zero]
        rw [hmid_eq]
        have e0 : (idx m0).val = (I_last ⟨0, by omega⟩).val ↔
            I_last ⟨0, by omega⟩ = ⟨(idx m0).val, h0⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have e1 : (idx m1).val = (I_last ⟨1, by omega⟩).val ↔
            I_last ⟨1, by omega⟩ = ⟨(idx m1).val, h1⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        by_cases hc : I_last ⟨0, by omega⟩ = ⟨(idx m0).val, h0⟩ ∧
            I_last ⟨1, by omega⟩ = ⟨(idx m1).val, h1⟩ ∧
            ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
              I_last ⟨j.val + 2, by omega⟩ =
                ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩
        · rcases hc with ⟨c0, c1, cm⟩
          rw [ite_eq_left (e0.mpr c0), ite_eq_left (e1.mpr c1), ite_eq_left cm,
            ite_eq_left ⟨c0, c1, cm⟩, one_mul, one_mul, ← pow_add, add_comm]
        · rw [ite_eq_right hc]
          by_cases c0 : I_last ⟨0, by omega⟩ = ⟨(idx m0).val, h0⟩
          · rw [ite_eq_left (e0.mpr c0), one_mul]
            by_cases c1 : I_last ⟨1, by omega⟩ = ⟨(idx m1).val, h1⟩
            · have cm : ¬ ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
                  I_last ⟨j.val + 2, by omega⟩ =
                    ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩ :=
                fun cm => hc ⟨c0, c1, cm⟩
              rw [ite_eq_left (e1.mpr c1), ite_eq_right cm, mul_zero, zero_mul]
            · rw [ite_eq_right (mt e1.mp c1), zero_mul, zero_mul]
          · rw [ite_eq_right (mt e0.mp c0), zero_mul, zero_mul, zero_mul]
      · intro I _ hIne
        rw [hQ_factor]
        have hne_l : (idx (Fin.last d)).val ≠ (constr3Enc d n I).val := by
          intro heq
          apply hIne
          have h1' : constr3Enc d n I = ⟨(idx (Fin.last d)).val, hlast⟩ := Fin.ext heq.symm
          simpa [I_last] using (constr3Enc d n).eq_symm_apply.mpr h1'
        rw [ite_eq_right hne_l, ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d),
          add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ_eval]
    by_cases hJu : J_idx = Finset.univ
    · rw [ite_eq_left hJu, add_zero]
      have hcardJ : J_idx.card = d - 2 := by rw [hJu, Finset.card_univ, Fintype.card_fin]
      have hexp : d + J_idx.card = 2 * d - 2 := by omega
      rw [hexp]
      have hall : ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
        intro m
        refine Fin.lastCases ?_ ?_ m
        · simp [spiderDims]; exact hlast
        · intro i
          simp only [spiderDims, Fin.lastCases_castSucc]
          by_cases hi0 : i.val = 0
          · have : i.castSucc = m0 := Fin.ext hi0; rw [this]; exact h0
          · by_cases hi1 : i.val = 1
            · have : i.castSucc = m1 := Fin.ext hi1; rw [this]; exact h1
            · have hj : (⟨i.val - 2, by omega⟩ : Fin (d - 2)) ∈ J_idx := by rw [hJu]; exact Finset.mem_univ _
              have hlt := (Finset.mem_filter.mp hj).2
              have heq : (⟨(⟨i.val - 2, by omega⟩ : Fin (d - 2)).val + 2, by omega⟩ : Fin (d + 1)) =
                  i.castSucc := Fin.ext (by dsimp; omega)
              rwa [heq] at hlt
      rw [directSum, dite_eq_left hall]
      simp only [constr3T1, spiderTensor]
      have hiff :
          (I_last ⟨0, by omega⟩ = ⟨(idx m0).val, h0⟩ ∧
           I_last ⟨1, by omega⟩ = ⟨(idx m1).val, h1⟩ ∧
           ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
             I_last ⟨j.val + 2, by omega⟩ =
               ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩) ↔
          spiderCenterEquiv (fun _ : Fin d => n)
            (fun i : Fin d => Fin.cast (Fin.lastCases_castSucc i) ⟨(idx i.castSucc).val, hall i.castSucc⟩) =
          Fin.cast Fin.lastCases_last ⟨(idx (Fin.last d)).val, hall (Fin.last d)⟩ := by
        rw [← (spiderCenterEquiv (fun _ : Fin d => n)).eq_symm_apply]
        have hI_eq : (spiderCenterEquiv (fun _ : Fin d => n)).symm
            (Fin.cast Fin.lastCases_last ⟨(idx (Fin.last d)).val, hall (Fin.last d)⟩) = I_last := by
          dsimp only [I_last, constr3Enc, Equiv.symm_trans_apply]
          congr 1
        rw [hI_eq]
        constructor
        · rintro ⟨c0, c1, cm⟩
          funext i; ext
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi_eq, c0]; rfl
          · by_cases hi1 : i.val = 1
            · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
              rw [hi_eq, c1]; rfl
            · have hj : (⟨i.val - 2, by omega⟩ : Fin (d - 2)) ∈ J_idx := by rw [hJu]; exact Finset.mem_univ _
              have hcm := cm ⟨i.val - 2, by omega⟩ hj
              have hi_eq : (⟨(⟨i.val - 2, by omega⟩ : Fin (d - 2)).val + 2, by omega⟩ : Fin d) = i :=
                Fin.ext (by dsimp; omega)
              rw [hi_eq] at hcm
              have hval : (I_last i).val = (idx ⟨i.val - 2 + 2, by omega⟩).val := congrArg Fin.val hcm
              have hi_cast : (⟨i.val - 2 + 2, by omega⟩ : Fin (d + 1)) = i.castSucc :=
                Fin.ext (by dsimp; omega)
              rw [hi_cast] at hval
              exact hval.symm
        · intro heq
          refine ⟨?_, ?_, fun j _ => ?_⟩
          · exact Fin.ext (congrArg (fun f => (f ⟨0, by omega⟩).val) heq).symm
          · exact Fin.ext (congrArg (fun f => (f ⟨1, by omega⟩).val) heq).symm
          · exact Fin.ext (congrArg (fun f => (f ⟨j.val + 2, by omega⟩).val) heq).symm
      by_cases hc : I_last ⟨0, by omega⟩ = ⟨(idx m0).val, h0⟩ ∧
          I_last ⟨1, by omega⟩ = ⟨(idx m1).val, h1⟩ ∧
          ∀ j : Fin (d - 2), ∀ hj : j ∈ J_idx,
            I_last ⟨j.val + 2, by omega⟩ =
              ⟨(idx ⟨j.val + 2, by omega⟩).val, (Finset.mem_filter.mp hj).2⟩
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), map_one, mul_one]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc), map_zero, mul_zero]
    · rw [ite_eq_right hJu, add_neg_cancel]
      have hex : ∃ j : Fin (d - 2), ¬ (idx ⟨j.val + 2, by omega⟩).val < n := by
        by_contra hall; push Not at hall
        exact hJu (Finset.ext fun j => by simp [J_idx, hall j])
      rcases hex with ⟨j₀, hj₀⟩
      have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
        intro hall
        have := hall ⟨j₀.val + 2, by omega⟩
        have heq : (⟨j₀.val + 2, by omega⟩ : Fin (d + 1)) = (⟨j₀.val + 2, by omega⟩ : Fin d).castSucc := rfl
        rw [heq] at this; simp only [spiderDims, Fin.lastCases_castSucc] at this
        exact hj₀ this
      have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
        intro hall; have := hall m0; rw [spiderDims_const_castSucc m0 (by simp [m0]; omega)] at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero]
  · -- Case 2: (V, V, W) -> Q + P = 0 identically
    rw [hP1_zero_of_m1 h1, hP2_zero_of_m0 h0, hPpp_zero_of_last hlast]
    simp only [add_zero, rem, dite_eq_left h0, dite_eq_left h1, mul_zero]
    have hlast_eq : (idx (Fin.last d)).val = n ^ d := by omega
    have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
      intro hall; have := hall (Fin.last d); simp [spiderDims] at this; omega
    have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
      intro hall; have := hall m0; rw [spiderDims_const_castSucc m0 (by simp [m0]; omega)] at this; omega
    rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero]
    have hQ_eq : (∑ I : Fin d → Fin n, ∏ m : Fin (d + 1), constr3Q K d n I m (idx m)) =
        ∏ j : Fin (d - 2), (if (idx ⟨j.val + 2, by omega⟩).val < n then Polynomial.X
          else (n : Polynomial K)) := by
      rw [← Equiv.sum_comp (constr3LegSplit d n hd).symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      let a₀ : Fin n := ⟨(idx m0).val, h0⟩
      let a₁ : Fin n := ⟨(idx m1).val, h1⟩
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single a₁]
        · have hterm : ∀ g : Fin (d - 2) → Fin n,
              (∏ m : Fin (d + 1), constr3Q K d n ((constr3LegSplit d n hd).symm ((a₀, a₁), g)) m (idx m)) =
              ∏ j : Fin (d - 2),
                ((if (idx ⟨j.val + 2, by omega⟩).val = (g j).val then Polynomial.X else 0) +
                  (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0)) := fun g => by
            set I := (constr3LegSplit d n hd).symm ((a₀, a₁), g)
            rw [hQ_factor]
            have h0v : (I ⟨0, by omega⟩).val = (idx m0).val := by simp [I, constr3LegSplit, a₀]
            have h1v : (I ⟨1, by omega⟩).val = (idx m1).val := by simp [I, constr3LegSplit, a₁]
            have hgv : ∀ j : Fin (d - 2), I ⟨j.val + 2, by omega⟩ = g j := fun j => by
              have hne0 : j.val + 2 ≠ 0 := by omega
              have hne1 : j.val + 2 ≠ 1 := by omega
              simp [I, constr3LegSplit, hne1]
            have hne0 : (idx m0).val ≠ n + (constr3Enc d n I).val := by omega
            have hne1 : (idx m1).val ≠ n + (constr3Enc d n I).val := by omega
            have hnel : (idx (Fin.last d)).val ≠ (constr3Enc d n I).val := by
              have := (constr3Enc d n I).isLt; omega
            rw [ite_eq_left h0v.symm, ite_eq_right hne0, ite_eq_left h1v.symm, ite_eq_right hne1,
              ite_eq_right hnel, ite_eq_left hlast_eq, add_zero, zero_add, one_mul,
              one_mul, mul_one]
            exact Finset.prod_congr rfl fun j _ => by rw [hgv j]
          simp_rw [hterm]
          have hps := (Fintype.prod_sum (fun (j : Fin (d - 2)) (a : Fin n) =>
            (if (idx ⟨j.val + 2, by omega⟩).val = a.val then (Polynomial.X : Polynomial K) else 0) +
              (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0))).symm
          rw [hps]
          exact Finset.prod_congr rfl fun j _ => constr3_mid_sum_eq hd j (idx ⟨j.val + 2, by omega⟩)
        · intro b₁ _ hne
          refine Finset.sum_eq_zero fun g _ => ?_
          set I := (constr3LegSplit d n hd).symm ((a₀, b₁), g)
          rw [hQ_factor]
          have h1v : (I ⟨1, by omega⟩).val = b₁.val := by simp [I, constr3LegSplit]
          have hne_b : (idx m1).val ≠ b₁.val := fun h => hne (Fin.ext h.symm)
          have hne_enc : (idx m1).val ≠ n + (constr3Enc d n I).val := by omega
          rw [h1v, ite_eq_right hne_b, ite_eq_right hne_enc, add_zero, mul_zero, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₀ _ hne
        refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun g _ => ?_
        set I := (constr3LegSplit d n hd).symm ((b₀, b₁), g)
        rw [hQ_factor]
        have h0v : (I ⟨0, by omega⟩).val = b₀.val := by simp [I, constr3LegSplit]
        have hne_b : (idx m0).val ≠ b₀.val := fun h => hne (Fin.ext h.symm)
        have hne_enc : (idx m0).val ≠ n + (constr3Enc d n I).val := by omega
        rw [h0v, ite_eq_right hne_b, ite_eq_right hne_enc, add_zero, zero_mul, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_eq : (∏ m : Fin (d + 1), constr3P K d n m (idx m)) =
        -(∏ j : Fin (d - 2), (if (idx ⟨j.val + 2, by omega⟩).val < n then Polynomial.X
          else (n : Polynomial K))) := by
      rw [prod_fin_succ_split hd]
      have e0 : constr3P K d n m0 (idx m0) = 1 := by
        simp only [constr3P, m0, show (0 : Nat) < 2 by decide, ↓reduceIte, ite_eq_left h0]
      have e1 : constr3P K d n m1 (idx m1) = 1 := by
        simp only [constr3P, m1, show (1 : Nat) < 2 by decide, ↓reduceIte, ite_eq_left h1]
      have em : ∀ j : Fin (d - 2),
          constr3P K d n ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩) =
            if (idx ⟨j.val + 2, by omega⟩).val < n then Polynomial.X else (n : Polynomial K) := fun j => by
        simp only [constr3P, show ¬ j.val + 2 < 2 by omega, show j.val + 2 < d by omega, ↓reduceIte]
      have el : constr3P K d n (Fin.last d) (idx (Fin.last d)) = -1 := by
        have hnot2 : ¬ (Fin.last d).val < 2 := by simp; omega
        have hnotd : ¬ (Fin.last d).val < d := by simp
        simp only [constr3P, hnot2, hnotd, ↓reduceIte, ite_eq_left hlast_eq]
      rw [e0, e1, el, one_mul, one_mul, mul_neg_one]
      congr 1; exact Finset.prod_congr rfl fun j _ => em j
    rw [hQ_eq, hP_eq, add_neg_cancel]
  · -- Case 3: (V, W, V) -> only Q contributes, divisible by X^(2d-1)
    rw [hP_zero_of_last hlast, hP1_zero_of_last hlast, hP2_zero_of_last hlast, hPpp_zero_of_m1 h1]
    simp only [add_zero, rem, dite_eq_left h0, dite_eq_right h1, dite_eq_left hlast]
    have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
      intro hall; have := hall m1; rw [spiderDims_const_castSucc m1 (by simp [m1]; omega)] at this; omega
    have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
      intro hall; have := hall m0; rw [spiderDims_const_castSucc m0 (by simp [m0]; omega)] at this; omega
    rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero, zero_add]
    set I_last := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
    rw [Finset.sum_eq_single I_last]
    · rw [prod_fin_succ_split hd]
      have e0 : constr3Q K d n I_last m0 (idx m0) =
          if (idx m0).val = (I_last ⟨0, by omega⟩).val then 1 else 0 := by
        have hne : (idx m0).val ≠ n + (constr3Enc d n I_last).val := by omega
        rw [constr3Q, dite_eq_left (by simp [m0]), dite_eq_left (by simp [m0]; omega),
          ite_eq_right hne, add_zero]
      have e1 : constr3Q K d n I_last m1 (idx m1) =
          if (idx m1).val = n + (constr3Enc d n I_last).val then Polynomial.X ^ (d - 1) else 0 := by
        have hne : (idx m1).val ≠ (I_last ⟨1, by omega⟩).val := by
          have := (I_last ⟨1, by omega⟩).isLt; omega
        rw [constr3Q, dite_eq_left (by simp [m1]), dite_eq_left (by simp [m1]; omega),
          ite_eq_right hne, zero_add]
      have el : constr3Q K d n I_last (Fin.last d) (idx (Fin.last d)) = Polynomial.X ^ d := by
        have heq : (idx (Fin.last d)).val = (constr3Enc d n I_last).val := by simp [I_last]
        simp only [constr3Q, dite_eq_right (by simp; omega : ¬ (Fin.last d).val < 2),
          dite_eq_right (by simp : ¬ (Fin.last d).val < d), ite_eq_left heq,
          ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d), add_zero]
      rw [e0, e1, el]
      have hexp : 2 * d - 2 + 1 = (d - 1) + d := by omega
      rw [hexp, pow_add]
      by_cases c1 : (idx m1).val = n + (constr3Enc d n I_last).val
      · rw [ite_eq_left c1, ite_eq_left c1]; ring
      · rw [ite_eq_right c1, ite_eq_right c1]; ring
    · intro I _ hIne
      rw [hQ_factor]
      have hne_l : (idx (Fin.last d)).val ≠ (constr3Enc d n I).val := by
        intro heq; apply hIne
        have h1' : constr3Enc d n I = ⟨(idx (Fin.last d)).val, hlast⟩ := Fin.ext heq.symm
        simpa [I_last] using (constr3Enc d n).eq_symm_apply.mpr h1'
      rw [ite_eq_right hne_l, ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d),
        add_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Case 4: (V, W, W) -> Q + P'_1 = 0 identically
    rw [hP_zero_of_m1 h1, hP2_zero_of_m1 h1, hPpp_zero_of_last hlast]
    simp only [zero_add, add_zero, rem, dite_eq_left h0, dite_eq_right h1, dite_eq_right hlast,
      mul_zero]
    have hlast_eq : (idx (Fin.last d)).val = n ^ d := by omega
    have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
      intro hall; have := hall (Fin.last d); simp [spiderDims] at this; omega
    have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
      intro hall; have := hall m0; rw [spiderDims_const_castSucc m0 (by simp [m0]; omega)] at this; omega
    rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero]
    have h1_ge : n ≤ (idx m1).val := by omega
    set I₁ := (constr3Enc d n).symm ⟨(idx m1).val - n, by omega⟩
    have hQ_eq : (∑ I : Fin d → Fin n, ∏ m : Fin (d + 1), constr3Q K d n I m (idx m)) =
        (if (idx m0).val = (I₁ ⟨0, by omega⟩).val then 1 else 0) * Polynomial.X ^ (d - 1) *
        (∏ j : Fin (d - 2),
          ((if (idx ⟨j.val + 2, by omega⟩).val = (I₁ ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
            (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0))) := by
      rw [Finset.sum_eq_single I₁]
      · rw [hQ_factor]
        have heq1 : (idx m1).val = n + (constr3Enc d n I₁).val := by simp [I₁]; omega
        have hne0_enc : (idx m0).val ≠ n + (constr3Enc d n I₁).val := by omega
        have hne1_v : (idx m1).val ≠ (I₁ ⟨1, by omega⟩).val := by
          have := (I₁ ⟨1, by omega⟩).isLt; omega
        have hnel : (idx (Fin.last d)).val ≠ (constr3Enc d n I₁).val := by
          have := (constr3Enc d n I₁).isLt; omega
        rw [ite_eq_right hne0_enc, ite_eq_right hne1_v, ite_eq_left heq1, ite_eq_right hnel,
          ite_eq_left hlast_eq, add_zero, zero_add, zero_add, mul_one]
      · intro I _ hIne
        rw [hQ_factor]
        have hne1 : (idx m1).val ≠ n + (constr3Enc d n I).val := by
          intro heq; apply hIne
          have h1' : constr3Enc d n I = ⟨(idx m1).val - n, by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [I₁] using (constr3Enc d n).eq_symm_apply.mpr h1'
        have hne1_v : (idx m1).val ≠ (I ⟨1, by omega⟩).val := by
          have := (I ⟨1, by omega⟩).isLt; omega
        rw [ite_eq_right hne1_v, ite_eq_right hne1, add_zero, mul_zero, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP1_eq : (∑ p : Fin n × (Fin (d - 2) → Fin n),
          ∏ m : Fin (d + 1), constr3P1 K d n hd p.1 p.2 m (idx m)) =
        -((if (idx m0).val = (I₁ ⟨0, by omega⟩).val then 1 else 0) * Polynomial.X ^ (d - 1) *
        (∏ j : Fin (d - 2),
          ((if (idx ⟨j.val + 2, by omega⟩).val = (I₁ ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
            (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0)))) := by
      let p₁ : Fin n × (Fin (d - 2) → Fin n) := (I₁ ⟨0, by omega⟩, fun j => I₁ ⟨j.val + 2, by omega⟩)
      rw [Finset.sum_eq_single p₁]
      · rw [prod_fin_succ_split hd]
        have e0 : constr3P1 K d n hd p₁.1 p₁.2 m0 (idx m0) =
            if (idx m0).val = (I₁ ⟨0, by omega⟩).val then 1 else 0 := by
          simp only [constr3P1, m0, ↓reduceDIte, p₁]
        have e1 : constr3P1 K d n hd p₁.1 p₁.2 m1 (idx m1) = Polynomial.X ^ (d - 1) := by
          simp only [constr3P1, m1, Nat.one_ne_zero, ↓reduceDIte, dite_eq_left h1_ge]
          exact ite_eq_left ⟨rfl, fun _ => rfl⟩
        have em : ∀ j : Fin (d - 2),
            constr3P1 K d n hd p₁.1 p₁.2 ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩) =
              (if (idx ⟨j.val + 2, by omega⟩).val = (I₁ ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
                (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) := fun j => by
          have hne0 : j.val + 2 ≠ 0 := by omega
          have hne1 : j.val + 2 ≠ 1 := by omega
          have hlt : j.val + 2 < d := by omega
          simp only [constr3P1, hne0, hne1, ↓reduceDIte, dite_eq_left hlt, p₁, Nat.add_sub_cancel]
        have el : constr3P1 K d n hd p₁.1 p₁.2 (Fin.last d) (idx (Fin.last d)) = -1 := by
          have hne0 : (Fin.last d).val ≠ 0 := by simp; omega
          have hne1 : (Fin.last d).val ≠ 1 := by simp; omega
          have hnotd : ¬ (Fin.last d).val < d := by simp
          simp only [constr3P1, hne0, hne1, ↓reduceDIte, dite_eq_right hnotd,
            ite_eq_left hlast_eq]
        rw [e0, e1, el, mul_neg_one]
        congr 2; exact Finset.prod_congr rfl fun j _ => em j
      · intro p _ hpne
        refine Finset.prod_eq_zero (Finset.mem_univ m1) ?_
        simp only [constr3P1, m1, Nat.one_ne_zero, ↓reduceDIte, dite_eq_left h1_ge]
        refine ite_eq_right fun hc => hpne (Prod.ext hc.1.symm (funext fun j => (hc.2 j).symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ_eq, hP1_eq, add_neg_cancel]
  · -- Case 5: (W, V, V) -> only Q contributes, divisible by X^(2d-1)
    rw [hP_zero_of_last hlast, hP1_zero_of_last hlast, hP2_zero_of_last hlast, hPpp_zero_of_m0 h0]
    simp only [add_zero, rem, dite_eq_right h0, dite_eq_left h1, dite_eq_left hlast]
    have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
      intro hall; have := hall m0; rw [spiderDims_const_castSucc m0 (by simp [m0]; omega)] at this; omega
    have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
      intro hall; have := hall m1; rw [spiderDims_const_castSucc m1 (by simp [m1]; omega)] at this; omega
    rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero, zero_add]
    set I_last := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
    rw [Finset.sum_eq_single I_last]
    · rw [prod_fin_succ_split hd]
      have e0 : constr3Q K d n I_last m0 (idx m0) =
          if (idx m0).val = n + (constr3Enc d n I_last).val then Polynomial.X ^ (d - 1) else 0 := by
        have hne : (idx m0).val ≠ (I_last ⟨0, by omega⟩).val := by
          have := (I_last ⟨0, by omega⟩).isLt; omega
        rw [constr3Q, dite_eq_left (by simp [m0]), dite_eq_left (by simp [m0]; omega),
          ite_eq_right hne, zero_add]
      have e1 : constr3Q K d n I_last m1 (idx m1) =
          if (idx m1).val = (I_last ⟨1, by omega⟩).val then 1 else 0 := by
        have hne : (idx m1).val ≠ n + (constr3Enc d n I_last).val := by omega
        rw [constr3Q, dite_eq_left (by simp [m1]), dite_eq_left (by simp [m1]; omega),
          ite_eq_right hne, add_zero]
      have el : constr3Q K d n I_last (Fin.last d) (idx (Fin.last d)) = Polynomial.X ^ d := by
        have heq : (idx (Fin.last d)).val = (constr3Enc d n I_last).val := by simp [I_last]
        simp only [constr3Q, dite_eq_right (by simp; omega : ¬ (Fin.last d).val < 2),
          dite_eq_right (by simp : ¬ (Fin.last d).val < d), ite_eq_left heq,
          ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d), add_zero]
      rw [e0, e1, el]
      have hexp : 2 * d - 2 + 1 = (d - 1) + d := by omega
      rw [hexp, pow_add]
      by_cases c0 : (idx m0).val = n + (constr3Enc d n I_last).val
      · rw [ite_eq_left c0, ite_eq_left c0]; ring
      · rw [ite_eq_right c0, ite_eq_right c0]; ring
    · intro I _ hIne
      rw [hQ_factor]
      have hne_l : (idx (Fin.last d)).val ≠ (constr3Enc d n I).val := by
        intro heq; apply hIne
        have h1' : constr3Enc d n I = ⟨(idx (Fin.last d)).val, hlast⟩ := Fin.ext heq.symm
        simpa [I_last] using (constr3Enc d n).eq_symm_apply.mpr h1'
      rw [ite_eq_right hne_l, ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d),
        add_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Case 6: (W, V, W) -> Q + P'_2 = 0 identically
    rw [hP_zero_of_m0 h0, hP1_zero_of_m0 h0, hPpp_zero_of_last hlast]
    simp only [zero_add, add_zero, rem, dite_eq_right h0, dite_eq_left h1, dite_eq_right hlast,
      mul_zero]
    have hlast_eq : (idx (Fin.last d)).val = n ^ d := by omega
    have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
      intro hall; have := hall (Fin.last d); simp [spiderDims] at this; omega
    have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
      intro hall; have := hall m1; rw [spiderDims_const_castSucc m1 (by simp [m1]; omega)] at this; omega
    rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero]
    have h0_ge : n ≤ (idx m0).val := by omega
    set I₀ := (constr3Enc d n).symm ⟨(idx m0).val - n, by omega⟩
    have hQ_eq : (∑ I : Fin d → Fin n, ∏ m : Fin (d + 1), constr3Q K d n I m (idx m)) =
        Polynomial.X ^ (d - 1) * (if (idx m1).val = (I₀ ⟨1, by omega⟩).val then 1 else 0) *
        (∏ j : Fin (d - 2),
          ((if (idx ⟨j.val + 2, by omega⟩).val = (I₀ ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
            (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0))) := by
      rw [Finset.sum_eq_single I₀]
      · rw [hQ_factor]
        have heq0 : (idx m0).val = n + (constr3Enc d n I₀).val := by simp [I₀]; omega
        have hne0_v : (idx m0).val ≠ (I₀ ⟨0, by omega⟩).val := by
          have := (I₀ ⟨0, by omega⟩).isLt; omega
        have hne1_enc : (idx m1).val ≠ n + (constr3Enc d n I₀).val := by omega
        have hnel : (idx (Fin.last d)).val ≠ (constr3Enc d n I₀).val := by
          have := (constr3Enc d n I₀).isLt; omega
        rw [ite_eq_right hne0_v, ite_eq_left heq0, ite_eq_right hne1_enc,
          ite_eq_right hnel, ite_eq_left hlast_eq, zero_add, add_zero, zero_add, mul_one]
      · intro I _ hIne
        rw [hQ_factor]
        have hne0 : (idx m0).val ≠ n + (constr3Enc d n I).val := by
          intro heq; apply hIne
          have h1' : constr3Enc d n I = ⟨(idx m0).val - n, by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [I₀] using (constr3Enc d n).eq_symm_apply.mpr h1'
        have hne0_v : (idx m0).val ≠ (I ⟨0, by omega⟩).val := by
          have := (I ⟨0, by omega⟩).isLt; omega
        rw [ite_eq_right hne0_v, ite_eq_right hne0, add_zero, zero_mul, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP2_eq : (∑ p : Fin n × (Fin (d - 2) → Fin n),
          ∏ m : Fin (d + 1), constr3P2 K d n hd p.1 p.2 m (idx m)) =
        -(Polynomial.X ^ (d - 1) * (if (idx m1).val = (I₀ ⟨1, by omega⟩).val then 1 else 0) *
        (∏ j : Fin (d - 2),
          ((if (idx ⟨j.val + 2, by omega⟩).val = (I₀ ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
            (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0)))) := by
      let p₀ : Fin n × (Fin (d - 2) → Fin n) := (I₀ ⟨1, by omega⟩, fun j => I₀ ⟨j.val + 2, by omega⟩)
      rw [Finset.sum_eq_single p₀]
      · rw [prod_fin_succ_split hd]
        have e0 : constr3P2 K d n hd p₀.1 p₀.2 m0 (idx m0) = Polynomial.X ^ (d - 1) := by
          simp only [constr3P2, m0, ↓reduceDIte, dite_eq_left h0_ge]
          exact ite_eq_left ⟨rfl, fun _ => rfl⟩
        have e1 : constr3P2 K d n hd p₀.1 p₀.2 m1 (idx m1) =
            if (idx m1).val = (I₀ ⟨1, by omega⟩).val then 1 else 0 := by
          simp only [constr3P2, m1, Nat.one_ne_zero, ↓reduceDIte, p₀]
        have em : ∀ j : Fin (d - 2),
            constr3P2 K d n hd p₀.1 p₀.2 ⟨j.val + 2, by omega⟩ (idx ⟨j.val + 2, by omega⟩) =
              (if (idx ⟨j.val + 2, by omega⟩).val = (I₀ ⟨j.val + 2, by omega⟩).val then Polynomial.X else 0) +
                (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0) := fun j => by
          have hne0 : j.val + 2 ≠ 0 := by omega
          have hne1 : j.val + 2 ≠ 1 := by omega
          have hlt : j.val + 2 < d := by omega
          simp only [constr3P2, hne0, hne1, ↓reduceDIte, dite_eq_left hlt, p₀, Nat.add_sub_cancel]
        have el : constr3P2 K d n hd p₀.1 p₀.2 (Fin.last d) (idx (Fin.last d)) = -1 := by
          have hne0 : (Fin.last d).val ≠ 0 := by simp; omega
          have hne1 : (Fin.last d).val ≠ 1 := by simp; omega
          have hnotd : ¬ (Fin.last d).val < d := by simp
          simp only [constr3P2, hne0, hne1, ↓reduceDIte, dite_eq_right hnotd,
            ite_eq_left hlast_eq]
        rw [e0, e1, el, mul_neg_one]
        congr 2; exact Finset.prod_congr rfl fun j _ => em j
      · intro p _ hpne
        refine Finset.prod_eq_zero (Finset.mem_univ m0) ?_
        simp only [constr3P2, m0, ↓reduceDIte, dite_eq_left h0_ge]
        refine ite_eq_right fun hc => hpne (Prod.ext hc.1.symm (funext fun j => (hc.2 j).symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ_eq, hP2_eq, add_neg_cancel]
  · -- Case 7: (W, W, V) -> only Q contributes, divisible by X^(3d-2) = X^(2d-1) * X^(d-1)
    rw [hP_zero_of_last hlast, hP1_zero_of_last hlast, hP2_zero_of_last hlast, hPpp_zero_of_m0 h0]
    simp only [add_zero, rem, dite_eq_right h0, dite_eq_right h1, dite_eq_left hlast]
    have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
      intro hall; have := hall m0; rw [spiderDims_const_castSucc m0 (by simp [m0]; omega)] at this; omega
    have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
      intro hall; have := hall (Fin.last d); simp [spiderDims] at this; omega
    rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero, zero_add]
    set I_last := (constr3Enc d n).symm ⟨(idx (Fin.last d)).val, hlast⟩
    rw [Finset.sum_eq_single I_last]
    · rw [prod_fin_succ_split hd]
      have e0 : constr3Q K d n I_last m0 (idx m0) =
          if (idx m0).val = n + (constr3Enc d n I_last).val then Polynomial.X ^ (d - 1) else 0 := by
        have hne : (idx m0).val ≠ (I_last ⟨0, by omega⟩).val := by
          have := (I_last ⟨0, by omega⟩).isLt; omega
        rw [constr3Q, dite_eq_left (by simp [m0]), dite_eq_left (by simp [m0]; omega),
          ite_eq_right hne, zero_add]
      have e1 : constr3Q K d n I_last m1 (idx m1) =
          if (idx m1).val = n + (constr3Enc d n I_last).val then Polynomial.X ^ (d - 1) else 0 := by
        have hne : (idx m1).val ≠ (I_last ⟨1, by omega⟩).val := by
          have := (I_last ⟨1, by omega⟩).isLt; omega
        rw [constr3Q, dite_eq_left (by simp [m1]), dite_eq_left (by simp [m1]; omega),
          ite_eq_right hne, zero_add]
      have el : constr3Q K d n I_last (Fin.last d) (idx (Fin.last d)) = Polynomial.X ^ d := by
        have heq : (idx (Fin.last d)).val = (constr3Enc d n I_last).val := by simp [I_last]
        simp only [constr3Q, dite_eq_right (by simp; omega : ¬ (Fin.last d).val < 2),
          dite_eq_right (by simp : ¬ (Fin.last d).val < d), ite_eq_left heq,
          ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d), add_zero]
      rw [e0, e1, el]
      have hexp : 2 * d - 2 + 1 + (d - 1) = (d - 1) + (d - 1) + d := by omega
      by_cases c0 : (idx m0).val = n + (constr3Enc d n I_last).val <;>
        by_cases c1 : (idx m1).val = n + (constr3Enc d n I_last).val
      · rw [ite_eq_left c0, ite_eq_left c0, ite_eq_left c1, ite_eq_left c1]
        calc Polynomial.X ^ (d - 1) * Polynomial.X ^ (d - 1) *
              (∏ j : Fin (d - 2), constr3Q K d n I_last ⟨j.val + 2, by omega⟩
                (idx ⟨j.val + 2, by omega⟩)) * Polynomial.X ^ d
            = Polynomial.X ^ ((d - 1) + (d - 1) + d) *
                (∏ j : Fin (d - 2), constr3Q K d n I_last ⟨j.val + 2, by omega⟩
                  (idx ⟨j.val + 2, by omega⟩)) := by rw [pow_add, pow_add]; ring
          _ = Polynomial.X ^ (2 * d - 2 + 1) *
                (Polynomial.X ^ (d - 1) * 1 * 1 *
                  (∏ j : Fin (d - 2), constr3Q K d n I_last ⟨j.val + 2, by omega⟩
                    (idx ⟨j.val + 2, by omega⟩))) := by rw [← hexp, pow_add]; ring
      · rw [ite_eq_left c0, ite_eq_left c0, ite_eq_right c1, ite_eq_right c1]; ring
      · rw [ite_eq_right c0, ite_eq_right c0]; ring
      · rw [ite_eq_right c0, ite_eq_right c0]; ring
    · intro I _ hIne
      rw [hQ_factor]
      have hne_l : (idx (Fin.last d)).val ≠ (constr3Enc d n I).val := by
        intro heq; apply hIne
        have h1' : constr3Enc d n I = ⟨(idx (Fin.last d)).val, hlast⟩ := Fin.ext heq.symm
        simpa [I_last] using (constr3Enc d n).eq_symm_apply.mpr h1'
      rw [ite_eq_right hne_l, ite_eq_right (by omega : (idx (Fin.last d)).val ≠ n ^ d),
        add_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Case 8: (W, W, W) -> recovers X^(2d-2) * T₂(idx) + X^(2d-1) * rem
    rw [hP_zero_of_m0 h0, hP1_zero_of_m0 h0, hP2_zero_of_m1 h1, hPpp_zero_of_last hlast]
    simp only [add_zero, rem, dite_eq_right h0, dite_eq_right h1, dite_eq_right hlast]
    have hlast_eq : (idx (Fin.last d)).val = n ^ d := by omega
    set J_idx : Finset (Fin (d - 2)) :=
      Finset.univ.filter fun j => (idx ⟨j.val + 2, by omega⟩).val < n
    set I0 := (constr3Enc d n).symm ⟨(idx m0).val - n, by omega⟩
    have hQ_eq : (∑ I : Fin d → Fin n, ∏ m : Fin (d + 1), constr3Q K d n I m (idx m)) =
        if (idx m1).val = n + (constr3Enc d n I0).val ∧
            ∀ j : Fin (d - 2), j ∈ J_idx →
              (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
        then Polynomial.X ^ (2 * d - 2 + J_idx.card) else 0 := by
      rw [Finset.sum_eq_single I0]
      · rw [hQ_factor]
        have heq0 : (idx m0).val = n + (constr3Enc d n I0).val := by simp [I0]; omega
        have hne0_v : (idx m0).val ≠ (I0 ⟨0, by omega⟩).val := by
          have := (I0 ⟨0, by omega⟩).isLt; omega
        have hne1_v : (idx m1).val ≠ (I0 ⟨1, by omega⟩).val := by
          have := (I0 ⟨1, by omega⟩).isLt; omega
        have hnel : (idx (Fin.last d)).val ≠ (constr3Enc d n I0).val := by
          have := (constr3Enc d n I0).isLt; omega
        rw [ite_eq_right hne0_v, ite_eq_left heq0, ite_eq_right hne1_v,
          ite_eq_right hnel, ite_eq_left hlast_eq, zero_add, zero_add, zero_add, mul_one]
        have hmid_eq : (∏ j : Fin (d - 2),
            ((if (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
              then (Polynomial.X : Polynomial K) else 0) +
              (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0))) =
            if ∀ j : Fin (d - 2), j ∈ J_idx →
                (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
            then Polynomial.X ^ J_idx.card else 0 := by
          by_cases hm : ∀ j : Fin (d - 2), j ∈ J_idx →
              (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
          · rw [ite_eq_left hm]
            have hf : ∀ j : Fin (d - 2),
                ((if (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
                  then (Polynomial.X : Polynomial K) else 0) +
                  (if (idx ⟨j.val + 2, by omega⟩).val = n then 1 else 0)) =
                if j ∈ J_idx then Polynomial.X else 1 := fun j => by
              by_cases hj : j ∈ J_idx
              · have hlt : (idx ⟨j.val + 2, by omega⟩).val < n := (Finset.mem_filter.mp hj).2
                rw [ite_eq_left hj, ite_eq_left (hm j hj), ite_eq_right (by omega), add_zero]
              · have hge : ¬ (idx ⟨j.val + 2, by omega⟩).val < n := by simpa [J_idx] using hj
                have heq : (idx ⟨j.val + 2, by omega⟩).val = n := by have := hmid_lt j; omega
                rw [ite_eq_right hj, ite_eq_left heq,
                  ite_eq_right (by have := (I0 ⟨j.val + 2, by omega⟩).isLt; omega), zero_add]
            simp_rw [hf, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            congr 1; congr 1; ext j; simp
          · rw [ite_eq_right hm]
            push Not at hm; rcases hm with ⟨j₀, hj₀, hne⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            have hlt : (idx ⟨j₀.val + 2, by omega⟩).val < n := (Finset.mem_filter.mp hj₀).2
            have hne_n : (idx ⟨j₀.val + 2, by omega⟩).val ≠ n := ne_of_lt hlt
            rw [ite_eq_right hne, ite_eq_right hne_n, add_zero]
        rw [hmid_eq]
        have hexp : (d - 1) + (d - 1) = 2 * d - 2 := by omega
        by_cases hc : (idx m1).val = n + (constr3Enc d n I0).val ∧
            ∀ j : Fin (d - 2), j ∈ J_idx →
              (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
        · rcases hc with ⟨c1, cm⟩
          rw [ite_eq_left c1, ite_eq_left cm, ite_eq_left ⟨c1, cm⟩, ← pow_add, hexp, ← pow_add]
        · rw [ite_eq_right hc]
          by_cases c1 : (idx m1).val = n + (constr3Enc d n I0).val
          · have cm : ¬ ∀ j : Fin (d - 2), j ∈ J_idx →
                (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val :=
              fun cm => hc ⟨c1, cm⟩
            rw [ite_eq_left c1, ite_eq_right cm, mul_zero]
          · rw [ite_eq_right c1, mul_zero, zero_mul]
      · intro I _ hIne
        rw [hQ_factor]
        have hne0 : (idx m0).val ≠ n + (constr3Enc d n I).val := by
          intro heq; apply hIne
          have h1' : constr3Enc d n I = ⟨(idx m0).val - n, by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [I0] using (constr3Enc d n).eq_symm_apply.mpr h1'
        have hne0_v : (idx m0).val ≠ (I ⟨0, by omega⟩).val := by
          have := (I ⟨0, by omega⟩).isLt; omega
        rw [ite_eq_right hne0_v, ite_eq_right hne0, add_zero, zero_mul, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ_eq]
    have nh1 : ¬ ∀ m : Fin (d + 1), (idx m).val < spiderDims (fun _ : Fin d => n) m := by
      intro hall; have := hall (Fin.last d); simp [spiderDims] at this; omega
    by_cases hJ : J_idx.Nonempty
    · -- At least one middle mode is in V -> directSum = 0, and Q = X^(2d-1) * rem
      rcases hJ with ⟨j₀, hj₀⟩
      have hj₀_lt : (idx ⟨j₀.val + 2, by omega⟩).val < n := (Finset.mem_filter.mp hj₀).2
      have nh2 : ¬ ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
        intro hall
        have := hall ⟨j₀.val + 2, by omega⟩
        rw [spiderDims_const_castSucc ⟨j₀.val + 2, by omega⟩ (by simp; omega)] at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero, mul_zero, zero_add,
        dite_eq_left ⟨j₀, hj₀⟩]
      have hcard_pos : 1 ≤ J_idx.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
      have hexp : 2 * d - 2 + J_idx.card = (2 * d - 2 + 1) + (J_idx.card - 1) := by omega
      by_cases hc : (idx m1).val = n + (constr3Enc d n I0).val ∧
          ∀ j : Fin (d - 2), j ∈ J_idx →
            (idx ⟨j.val + 2, by omega⟩).val = (I0 ⟨j.val + 2, by omega⟩).val
      · rw [ite_eq_left hc, ite_eq_left hc, hexp, pow_add]
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    · -- All middle modes are in W -> J_idx = ∅, recovers X^(2d-2) * T₂(idx)
      have hJ_empty : J_idx = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      have hge_all : ∀ m : Fin (d + 1), spiderDims (fun _ : Fin d => n) m ≤ (idx m).val := by
        intro m
        refine Fin.lastCases ?_ ?_ m
        · simp [spiderDims]; omega
        · intro i
          simp only [spiderDims, Fin.lastCases_castSucc]
          by_cases hi0 : i.val = 0
          · have : i.castSucc = m0 := Fin.ext hi0; rw [this]; omega
          · by_cases hi1 : i.val = 1
            · have : i.castSucc = m1 := Fin.ext hi1; rw [this]; omega
            · have hnot : (⟨i.val - 2, by omega⟩ : Fin (d - 2)) ∉ J_idx := by rw [hJ_empty]; simp
              have hge : ¬ (idx ⟨(⟨i.val - 2, by omega⟩ : Fin (d - 2)).val + 2, by omega⟩).val < n := by
                simpa [J_idx] using hnot
              have heq : (⟨(⟨i.val - 2, by omega⟩ : Fin (d - 2)).val + 2, by omega⟩ : Fin (d + 1)) =
                  i.castSucc := Fin.ext (by dsimp; omega)
              rw [heq] at hge; omega
      rw [directSum, dite_eq_right nh1, dite_eq_left hge_all, dite_eq_right hJ, mul_zero, add_zero]
      simp only [constr3T2, matrixMode01Tensor, hJ_empty, Finset.card_empty, add_zero,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      have hiff : ((idx m1).val = n + (constr3Enc d n I0).val) ↔
          (idx m0).val - spiderDims (fun _ : Fin d => n) m0 =
          (idx m1).val - spiderDims (fun _ : Fin d => n) m1 := by
        have hs0 : spiderDims (fun _ : Fin d => n) m0 = n :=
          spiderDims_const_castSucc m0 (by simp [m0]; omega)
        have hs1 : spiderDims (fun _ : Fin d => n) m1 = n :=
          spiderDims_const_castSucc m1 (by simp [m1]; omega)
        have hI0 : (constr3Enc d n I0).val = (idx m0).val - n := by simp [I0]
        rw [hs0, hs1, hI0]; omega
      by_cases c1 : (idx m1).val = n + (constr3Enc d n I0).val
      · rw [ite_eq_left c1, ite_eq_left (hiff.mp c1), map_one, mul_one]
      · rw [ite_eq_right c1, ite_eq_right (mt hiff.mpr c1), map_zero, mul_zero]

/-- Pure-`ℕ` binomial upper bound: for `m + 1 ≤ n`, `(n + 1) ^ m * (n - m) ≤ n ^ (m + 1)`. -/
theorem succ_pow_mul_sub_le_pow {m n : Nat} (h : m + 1 ≤ n) :
    (n + 1) ^ m * (n - m) ≤ n ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : m + 1 ≤ n := by omega
    have hstep : (n + 1) * (n - (m + 1)) ≤ n * (n - m) := by
      have h1 : n - m = (n - (m + 1)) + 1 := by omega
      rw [h1]
      have h2 : n - (m + 1) ≤ n := by omega
      nlinarith
    calc (n + 1) ^ (m + 1) * (n - (m + 1))
        = (n + 1) ^ m * ((n + 1) * (n - (m + 1))) := by rw [pow_succ]; ring
      _ ≤ (n + 1) ^ m * (n * (n - m)) := Nat.mul_le_mul_left _ hstep
      _ = n * ((n + 1) ^ m * (n - m)) := by ring
      _ ≤ n * n ^ (m + 1) := Nat.mul_le_mul_left n (ih hm)
      _ = n ^ (m + 2) := by rw [← pow_succ']

/-- Pure-`ℕ` difference bound for Claim 4: for `2 ≤ d` and `d - 1 ≤ n`,
`((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2)) ≤ (d - 2) * n ^ (d - 2)`. -/
theorem claim4_diff_mul_le {d n : Nat} (hd : 2 ≤ d) (hn : d - 1 ≤ n) :
    ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2)) ≤ (d - 2) * n ^ (d - 2) := by
  have h1 := succ_pow_mul_sub_le_pow (m := d - 2) (n := n) (by omega)
  have hle : n ^ (d - 2) ≤ (n + 1) ^ (d - 2) := Nat.pow_le_pow_left (by omega) _
  have hmul_sub : ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2)) +
      n ^ (d - 2) * (n - (d - 2)) = (n + 1) ^ (d - 2) * (n - (d - 2)) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have hrhs : n ^ (d - 2) * (n - (d - 2)) + (d - 2) * n ^ (d - 2) = n ^ (d - 2 + 1) := by
    rw [pow_succ, mul_comm (d - 2), ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

/-- **Repaired Theorem 3.3 (Construction 3 — Order-`(d + 1)` Border Rank Upper Bound):**
For every `2 ≤ d`, `1 ≤ n`, `N ≤ n ^ d`, over every field `K`:
- `curveBorderRankK T₁ = n ^ d`,
- `curveBorderRankK T₂ = N`,
- `curveBorderRankK (T₁ ⊕ T₂) ≤ repairedThm33Bound d n`. -/
theorem cgz20_thm33_repaired {K : Type*} [Field K] {d n N : Nat}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hN : N ≤ n ^ d) :
    curveBorderRankK (constr3T1 K d n) = n ^ d ∧
    curveBorderRankK (constr3T2 K d N (by omega)) = N ∧
    curveBorderRankK (directSum (constr3T1 K d n) (constr3T2 K d N (by omega))) ≤
      repairedThm33Bound d n := by
  refine ⟨constr3T1_curveBorderRankK_eq d n, constr3T2_curveBorderRankK_eq (by omega) N, ?_⟩
  exact (curveBorderRankK_le_of_degeneratesTo (constr3_directSum_mono_degen (by omega) hN)).trans
    (curveBorderRankK_le_of_hasCurveBorderRankKLe (constr3_directSum_hasCurveBorderRankKLe hd hn))

/-- **Universal Strict Subadditivity for Repaired Theorem 3.3:**
For every `3 ≤ d` and every `2 * d - 1 ≤ n`, `repairedThm33Bound d n < 2 * n ^ d`, hence
`curveBorderRankK (T₁ ⊕ T₂(n^d)) < curveBorderRankK T₁ + curveBorderRankK T₂(n^d)` over every
field `K`. -/
theorem cgz20_thm33_strict_subadditivity {K : Type*} [Field K] {d n : Nat}
    (hd : 3 ≤ d) (hn : 2 * d - 1 ≤ n) :
    repairedThm33Bound d n < 2 * n ^ d ∧
    curveBorderRankK (directSum (constr3T1 K d n) (constr3T2 K d (n ^ d) (by omega))) <
      curveBorderRankK (constr3T1 K d n) + curveBorderRankK (constr3T2 K d (n ^ d) (by omega)) := by
  have hstrict : repairedThm33Bound d n < 2 * n ^ d := by
    have hdiff := claim4_diff_mul_le (by omega : 2 ≤ d) (by omega : d - 1 ≤ n)
    have hmul : n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2)) ≤ (d - 2) * n ^ d := by
      have hd_eq : 2 + (d - 2) = d := by omega
      calc n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2))
          = n ^ 2 * (((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2))) := by ring
        _ ≤ n ^ 2 * ((d - 2) * n ^ (d - 2)) := Nat.mul_le_mul_left _ hdiff
        _ = (d - 2) * (n ^ 2 * n ^ (d - 2)) := by ring
        _ = (d - 2) * n ^ d := by rw [← pow_add, hd_eq]
    have hpos : 0 < n - (d - 2) := by omega
    have hn_pow : n ^ d = n * n ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hlt_one : n - (d - 2) < n ^ (d - 1) := by
      calc n - (d - 2) < n := by omega
        _ = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hcoeff : 2 * (n - (d - 2)) + (d - 2) * n + 1 ≤ n * (n - (d - 2)) := by
      have hsub_ge : 1 ≤ n - (2 * d - 2) := by omega
      have hquad : n * (n - (d - 2)) = (2 * (n - (d - 2)) + (d - 2) * n) +
          (n * (n - (2 * d - 2)) + (2 * d - 4)) := by
        zify [show d - 2 ≤ n by omega, show 2 * d - 2 ≤ n by omega,
          show 2 ≤ d by omega, show 2 ≤ 2 * d by omega, show 4 ≤ 2 * d by omega]
        ring
      have hpos_q : 1 ≤ n * (n - (2 * d - 2)) + (2 * d - 4) := by
        have : 1 ≤ n * (n - (2 * d - 2)) := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    have hprod_lt : (2 * n ^ (d - 1) + n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) + 1) *
        (n - (d - 2)) < n ^ d * (n - (d - 2)) := by
      calc (2 * n ^ (d - 1) + n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) + 1) * (n - (d - 2))
          = 2 * (n - (d - 2)) * n ^ (d - 1) +
              n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2)) + (n - (d - 2)) := by ring
        _ ≤ 2 * (n - (d - 2)) * n ^ (d - 1) + (d - 2) * n ^ d + (n - (d - 2)) := by omega
        _ < 2 * (n - (d - 2)) * n ^ (d - 1) + (d - 2) * (n * n ^ (d - 1)) + n ^ (d - 1) := by
              rw [hn_pow]; omega
        _ = (2 * (n - (d - 2)) + (d - 2) * n + 1) * n ^ (d - 1) := by ring
        _ ≤ (n * (n - (d - 2))) * n ^ (d - 1) := Nat.mul_le_mul_right _ hcoeff
        _ = n ^ d * (n - (d - 2)) := by rw [hn_pow]; ring
    have hlt_sub : 2 * n ^ (d - 1) + n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) + 1 < n ^ d :=
      Nat.lt_of_mul_lt_mul_right hprod_lt
    unfold repairedThm33Bound; omega
  have hmain := cgz20_thm33_repaired (K := K) (d := d) (n := n) (N := n ^ d)
    (by omega) (by omega) le_rfl
  refine ⟨hstrict, ?_⟩
  rw [hmain.1, hmain.2.1]
  exact lt_of_le_of_lt hmain.2.2 (by omega)

/-- **Asymptotic Factor-of-2 Saving (Paper §3, Construction 3):**
For every fixed `2 ≤ d`, `repairedThm33Bound d n / (2 * n ^ d) → 1 / 2` as `n → ∞`. -/
theorem cgz20_thm33_factor_two_limit {d : Nat} (hd : 2 ≤ d) :
    Tendsto (fun n : Nat => (repairedThm33Bound d n : ℝ) / (2 * (n : ℝ) ^ d))
      atTop (nhds (1 / 2 : ℝ)) := by
  have hupper : Tendsto (fun n : Nat => (1 / 2 : ℝ) + ((d + 1 : Nat) : ℝ) / (n : ℝ))
      atTop (nhds ((1 / 2 : ℝ) + 0)) := by
    have h0 : Tendsto (fun n : Nat => ((d + 1 : Nat) : ℝ) * ((1 : ℝ) / (n : ℝ)))
        atTop (nhds (((d + 1 : Nat) : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
    simp only [mul_zero, mul_one_div] at h0
    exact tendsto_const_nhds.add h0
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < n)) d
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    have hge : n ^ d ≤ repairedThm33Bound d n := by unfold repairedThm33Bound; omega
    have hgeR : ((n : ℝ) ^ d) ≤ (repairedThm33Bound d n : ℝ) := by exact_mod_cast hge
    linarith
  · refine eventually_atTop.mpr ⟨2 * d, fun n hn => ?_⟩
    have hdiff := claim4_diff_mul_le hd (by omega : d - 1 ≤ n)
    have hmul : n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2)) ≤ (d - 2) * n ^ d := by
      have hd_eq : 2 + (d - 2) = d := by omega
      calc n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2))
          = n ^ 2 * (((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2))) := by ring
        _ ≤ n ^ 2 * ((d - 2) * n ^ (d - 2)) := Nat.mul_le_mul_left _ hdiff
        _ = (d - 2) * (n ^ 2 * n ^ (d - 2)) := by ring
        _ = (d - 2) * n ^ d := by rw [← pow_add, hd_eq]
    have hnd_ge : n ≤ 2 * (n - (d - 2)) := by omega
    have hn_pow : n ^ d = n * n ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hnat_bound : repairedThm33Bound d n * n ≤ (n + 2 * (d + 1)) * n ^ d := by
      have h1 : n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * n ≤ 2 * (d - 2) * n ^ d := by
        calc n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * n
            ≤ n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (2 * (n - (d - 2))) :=
              Nat.mul_le_mul_left _ hnd_ge
          _ = 2 * (n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * (n - (d - 2))) := by ring
          _ ≤ 2 * ((d - 2) * n ^ d) := Nat.mul_le_mul_left 2 hmul
          _ = 2 * (d - 2) * n ^ d := by ring
      have h2 : n ≤ n ^ d := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 * n ^ (d - 1) * n = 2 * n ^ d := by rw [hn_pow]; ring
      have h4 : (2 + 2 * (d - 2) + 1) ≤ 2 * (d + 1) := by omega
      unfold repairedThm33Bound
      calc (n ^ d + 2 * n ^ (d - 1) + n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) + 1) * n
          = n * n ^ d + 2 * n ^ (d - 1) * n +
              n ^ 2 * ((n + 1) ^ (d - 2) - n ^ (d - 2)) * n + n := by ring
        _ ≤ n * n ^ d + 2 * n ^ d + 2 * (d - 2) * n ^ d + n ^ d := by rw [h3]; omega
        _ = (n + (2 + 2 * (d - 2) + 1)) * n ^ d := by ring
        _ ≤ (n + 2 * (d + 1)) * n ^ d := Nat.mul_le_mul_right _ (by omega)
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hndR : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hnR d
    have hboundR : (repairedThm33Bound d n : ℝ) * (n : ℝ) ≤
        ((n : ℝ) + 2 * ((d + 1 : Nat) : ℝ)) * (n : ℝ) ^ d := by
      exact_mod_cast hnat_bound
    have hdiv : (repairedThm33Bound d n : ℝ) / (2 * (n : ℝ) ^ d) ≤
        ((n : ℝ) + 2 * ((d + 1 : Nat) : ℝ)) / (2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsimp : ((n : ℝ) + 2 * ((d + 1 : Nat) : ℝ)) / (2 * (n : ℝ)) =
        (1 / 2 : ℝ) + ((d + 1 : Nat) : ℝ) / (n : ℝ) := by
      field_simp [ne_of_gt hnR]
    rwa [hsimp] at hdiv

/-- **Erratum Witness (`Theorem 3.3`, Claim 4 Off-by-One):**
At `d = 4, n = 2`, the true count of rank-1 terms in `P''` is `2^2 * ((2+1)^2 - 2^2) = 20`
(summing `C(2, k) * 2^(k+2)` for `k = 0, 1`), NOT `2^2 * (2+1)^1 = 12` (from the printed
`C(d - 3, k)`), and `repairedThm33Bound 4 2 = 53 ≠ 45`. -/
theorem cgz20_e3_claim4_off_by_one_d4_n2 :
    2 ^ 2 * ((2 + 1) ^ (4 - 2) - 2 ^ (4 - 2)) = 20 ∧
    2 ^ 2 * (2 + 1) ^ (4 - 3) = 12 ∧
    repairedThm33Bound 4 2 = 53 ∧
    2 ^ 4 + 2 * 2 ^ 3 + 2 ^ 2 * (2 + 1) ^ 1 + 1 = 45 := by
  decide

/-- **Parameter-Threshold Witness (`Theorem 3.3`, `d = 4`):**
Under the repaired bound, `d = 4, n = 4` gives `repairedThm33Bound 4 4 = 529 > 512 = 2 * 4^4`
(no strict subadditivity), while strict subadditivity begins at `n = 5` with
`repairedThm33Bound 4 5 = 1151 < 1250 = 2 * 5^4`. -/
theorem cgz20_p2_1_d4_n4_fails_n5_succeeds :
    repairedThm33Bound 4 4 = 529 ∧
    2 * 4 ^ 4 = 512 ∧
    repairedThm33Bound 4 5 = 1151 ∧
    2 * 5 ^ 4 = 1250 := by
  decide

/-! ## Section 2: Construction 4 — Lemma 3.4 & Repaired Theorem 3.5 (Order 4) -/

/-- A combinatorially independent family of size `M` inside `Fin n₁ × Fin n₂ × Fin n₃`: four
pairwise-disjoint `M`-element families `eJ, eK1, eK2, eK3` such that `eK_p` agrees with `eJ` on
coordinate `p` (`p = 1, 2, 3`). -/
structure CombIndepFamily (n₁ n₂ n₃ M : Nat) where
  -- Embedding of `Fin M` onto the subset `J ⊆ Fin n₁ × Fin n₂ × Fin n₃`.
  eJ : Fin M → Fin n₁ × Fin n₂ × Fin n₃
  -- Embedding of `Fin M` onto `K₁` (fixing coordinate 1 relative to `eJ`).
  eK1 : Fin M → Fin n₁ × Fin n₂ × Fin n₃
  -- Embedding of `Fin M` onto `K₂` (fixing coordinate 2 relative to `eJ`).
  eK2 : Fin M → Fin n₁ × Fin n₂ × Fin n₃
  -- Embedding of `Fin M` onto `K₃` (fixing coordinate 3 relative to `eJ`).
  eK3 : Fin M → Fin n₁ × Fin n₂ × Fin n₃
  -- Joint injectivity of all four embeddings (each map is injective and their images are disjoint).
  all_inj : Function.Injective (fun p : Fin 4 × Fin M =>
    match p.1 with
    | ⟨0, _⟩ => eJ p.2
    | ⟨1, _⟩ => eK1 p.2
    | ⟨2, _⟩ => eK2 p.2
    | ⟨3, _⟩ => eK3 p.2)
  -- Coordinate-1 preservation: `(eK1 l).1 = (eJ l).1`.
  fix1 : ∀ l : Fin M, (eK1 l).1 = (eJ l).1
  -- Coordinate-2 preservation: `(eK2 l).2.1 = (eJ l).2.1`.
  fix2 : ∀ l : Fin M, (eK2 l).2.1 = (eJ l).2.1
  -- Coordinate-3 preservation: `(eK3 l).2.2 = (eJ l).2.2`.
  fix3 : ∀ l : Fin M, (eK3 l).2.2 = (eJ l).2.2

/-- Any combinatorially independent family of size `M` satisfies `4 * M ≤ n₁ * n₂ * n₃`. -/
theorem combIndep_card_le {n₁ n₂ n₃ M : Nat} (fam : CombIndepFamily n₁ n₂ n₃ M) :
    4 * M ≤ n₁ * n₂ * n₃ := by
  have h := Fintype.card_le_of_injective _ fam.all_inj
  simpa [mul_assoc] using h

private def halfShift (m : Nat) (b : Bool) (x : Fin m) : Fin (2 * m) :=
  if b then ⟨m + x.val, by omega⟩ else ⟨x.val, by omega⟩

private lemma halfShift_inj {m : Nat} {b₁ b₂ : Bool} {x₁ x₂ : Fin m}
    (h : halfShift m b₁ x₁ = halfShift m b₂ x₂) : b₁ = b₂ ∧ x₁ = x₂ := by
  cases b₁ <;> cases b₂
  · simp only [halfShift, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨rfl, Fin.ext (by have hv := congrArg Fin.val h; exact hv)⟩
  · simp only [halfShift, Bool.false_eq_true, ↓reduceIte] at h
    have hv := congrArg Fin.val h; dsimp at hv; have := x₁.isLt; omega
  · simp only [halfShift, Bool.false_eq_true, ↓reduceIte] at h
    have hv := congrArg Fin.val h; dsimp at hv; have := x₂.isLt; omega
  · simp only [halfShift, ↓reduceIte] at h
    have hv := congrArg Fin.val h; dsimp at hv; exact ⟨rfl, Fin.ext (by omega)⟩

private def octantBits (i : Fin 4) (b : Bool) : Bool × Bool × Bool :=
  match i with
  | ⟨0, _⟩ => (b, b, b)
  | ⟨1, _⟩ => (b, !b, !b)
  | ⟨2, _⟩ => (!b, b, !b)
  | ⟨3, _⟩ => (!b, !b, b)

private lemma octantBits_inj : ∀ (i j : Fin 4) (a b : Bool),
    octantBits i a = octantBits j b → i = j ∧ a = b := by
  decide

/-- **Lemma 3.4 Construction (`octantCombIndepFamily`):**
For `n₁ = 2 * m₁, n₂ = 2 * m₂, n₃ = 2 * m₃`, partitions the 8 octants of `Fin n₁ × Fin n₂ × Fin n₃`
into `J = J' ⊔ J''` and `K_p = K'_p ⊔ K''_p` (`p = 1, 2, 3`), achieving exact size
`M = 2 * m₁ * m₂ * m₃ = n₁ * n₂ * n₃ / 4`. -/
noncomputable def octantCombIndepFamily (m₁ m₂ m₃ : Nat) :
    CombIndepFamily (2 * m₁) (2 * m₂) (2 * m₃) (2 * m₁ * m₂ * m₃) :=
  let boolEqv : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun i => i.val = 1
      left_inv := by decide
      right_inv := by decide }
  let eqv : Bool × Fin m₁ × Fin m₂ × Fin m₃ ≃ Fin (2 * m₁ * m₂ * m₃) :=
    (Equiv.prodCongr boolEqv
      (Equiv.prodCongr (Equiv.refl (Fin m₁)) finProdFinEquiv)).trans
      ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans
        (finProdFinEquiv.trans (finCongr (by ring))))
  let mk (bits : Bool × Bool × Bool) (x : Fin m₁ × Fin m₂ × Fin m₃) :
      Fin (2 * m₁) × Fin (2 * m₂) × Fin (2 * m₃) :=
    (halfShift m₁ bits.1 x.1, halfShift m₂ bits.2.1 x.2.1, halfShift m₃ bits.2.2 x.2.2)
  { eJ := fun l => let u := eqv.symm l; mk (octantBits 0 u.1) u.2
    eK1 := fun l => let u := eqv.symm l; mk (octantBits 1 u.1) u.2
    eK2 := fun l => let u := eqv.symm l; mk (octantBits 2 u.1) u.2
    eK3 := fun l => let u := eqv.symm l; mk (octantBits 3 u.1) u.2
    all_inj := fun p q hpq => by
      rcases p with ⟨pi, pl⟩
      rcases q with ⟨qi, ql⟩
      have hmk : mk (octantBits pi (eqv.symm pl).1) (eqv.symm pl).2 =
          mk (octantBits qi (eqv.symm ql).1) (eqv.symm ql).2 := by
        fin_cases pi <;> fin_cases qi <;> exact hpq
      have e1 := halfShift_inj (congrArg Prod.fst hmk)
      have e2 := halfShift_inj (congrArg (fun t => t.2.1) hmk)
      have e3 := halfShift_inj (congrArg (fun t => t.2.2) hmk)
      have hbits : octantBits pi (eqv.symm pl).1 = octantBits qi (eqv.symm ql).1 :=
        Prod.ext e1.1 (Prod.ext e2.1 e3.1)
      rcases octantBits_inj pi qi _ _ hbits with ⟨hi, hb⟩
      have hx : (eqv.symm pl).2 = (eqv.symm ql).2 := Prod.ext e1.2 (Prod.ext e2.2 e3.2)
      exact Prod.ext hi (eqv.symm.injective (Prod.ext hb hx))
    fix1 := fun _ => rfl
    fix2 := fun _ => rfl
    fix3 := fun _ => rfl }

/-- **Lemma 3.4 (Exact Optimal Size for Even Dimensions):**
For even `n₁ = 2 * m₁, n₂ = 2 * m₂, n₃ = 2 * m₃`, there exists a combinatorially independent family
of size `M = n₁ * n₂ * n₃ / 4`, and every combinatorially independent family satisfies `M' ≤ M`. -/
theorem cgz20_lemma34_even_exact (m₁ m₂ m₃ : Nat) :
    let n₁ := 2 * m₁
    let n₂ := 2 * m₂
    let n₃ := 2 * m₃
    Nonempty (CombIndepFamily n₁ n₂ n₃ (n₁ * n₂ * n₃ / 4)) ∧
    ∀ M', Nonempty (CombIndepFamily n₁ n₂ n₃ M') → M' ≤ n₁ * n₂ * n₃ / 4 := by
  intro n₁ n₂ n₃
  have hdiv : n₁ * n₂ * n₃ / 4 = 2 * m₁ * m₂ * m₃ := by
    have : n₁ * n₂ * n₃ = 4 * (2 * m₁ * m₂ * m₃) := by dsimp [n₁, n₂, n₃]; ring
    rw [this]; omega
  refine ⟨⟨hdiv.symm ▸ octantCombIndepFamily m₁ m₂ m₃⟩, fun M' ⟨fam⟩ => ?_⟩
  have h := combIndep_card_le fam
  omega

/-- Order-4 tensor `u₃(M) ⊗ w⁴` with dimensions `![M, M, M, 1]` (`T₂` of Construction 4). -/
def unit3In4Tensor (K : Type*) [Zero K] [One K] (M : Nat) : OrderKTensor K ![M, M, M, 1] :=
  fun idx => if (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val then 1 else 0

/-- Exact border rank of `unit3In4Tensor K M` is `M`. -/
theorem unit3In4Tensor_curveBorderRankK_eq {K : Type*} [Field K] (M : Nat) :
    curveBorderRankK (unit3In4Tensor K M) = M := by
  classical
  apply le_antisymm
  · refine curveBorderRankK_le_of_hasCurveBorderRankKLe (hasTensorRankLe_implies_curveBorderRankK ?_)
    refine ⟨fun t m x => match m with
      | ⟨0, _⟩ => if x.val = t.val then 1 else 0
      | ⟨1, _⟩ => if x.val = t.val then 1 else 0
      | ⟨2, _⟩ => if x.val = t.val then 1 else 0
      | ⟨3, _⟩ => 1, fun idx => ?_⟩
    simp only [unit3In4Tensor, Fin.prod_univ_four, mul_one]
    let x0 : Fin M := idx 0
    have hterm : ∀ t : Fin M,
        (if (idx 0).val = t.val then (1 : K) else 0) *
          (if (idx 1).val = t.val then 1 else 0) *
          (if (idx 2).val = t.val then 1 else 0) =
        if t = x0 ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val then 1 else 0 := by
      intro t
      by_cases h0 : t.val = (idx 0).val
      · have ht : t = x0 := Fin.ext h0
        rw [ite_eq_left h0.symm, one_mul]
        by_cases h1 : (idx 0).val = (idx 1).val <;> by_cases h2 : (idx 1).val = (idx 2).val
        · rw [ite_eq_left (h1.symm.trans h0.symm), ite_eq_left ((h1.trans h2).symm.trans h0.symm),
            ite_eq_left ⟨ht, h1, h2⟩, one_mul]
        · have hne2 : (idx 2).val ≠ t.val := by omega
          have hrhs : ¬ (t = x0 ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) :=
            fun h => h2 h.2.2
          rw [ite_eq_left (h1.symm.trans h0.symm), ite_eq_right hne2, ite_eq_right hrhs, mul_zero]
        · have hne1 : (idx 1).val ≠ t.val := by omega
          have hrhs : ¬ (t = x0 ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) :=
            fun h => h1 h.2.1
          rw [ite_eq_right hne1, ite_eq_right hrhs, zero_mul]
        · have hne1 : (idx 1).val ≠ t.val := by omega
          have hrhs : ¬ (t = x0 ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) :=
            fun h => h1 h.2.1
          rw [ite_eq_right hne1, ite_eq_right hrhs, zero_mul]
      · have hne : t ≠ x0 := fun h => h0 (congrArg Fin.val h)
        have hrhs : ¬ (t = x0 ∧ (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) :=
          fun h => hne h.1
        rw [ite_eq_right (Ne.symm h0), ite_eq_right hrhs, zero_mul, zero_mul]
    simp_rw [hterm]
    by_cases h : (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val
    · rw [ite_eq_left h, Finset.sum_eq_single x0]
      · rw [ite_eq_left ⟨rfl, h⟩]
      · intro t _ hne; rw [ite_eq_right (fun hc => hne hc.1)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun t _ => ite_eq_right fun hc => h hc.2
  · let colMap : Fin M → OtherIdx (dims := ![M, M, M, 1]) 0 := fun j p =>
      match p with
      | ⟨⟨0, _⟩, hp⟩ => absurd rfl hp
      | ⟨⟨1, _⟩, _⟩ => j
      | ⟨⟨2, _⟩, _⟩ => j
      | ⟨⟨3, _⟩, _⟩ => ⟨0, Nat.zero_lt_one⟩
    refine le_curveBorderRankK_of_diag_witness 0 (unit3In4Tensor K M) id colMap fun i j => ?_
    simp only [flattenMode, unit3In4Tensor, id_eq]
    have h0 : (insertIdx (dims := ![M, M, M, 1]) 0 i (colMap j) 0).val = i.val := by simp [insertIdx]
    have h1 : (insertIdx (dims := ![M, M, M, 1]) 0 i (colMap j) 1).val = j.val := by simp [insertIdx, colMap]
    have h2 : (insertIdx (dims := ![M, M, M, 1]) 0 i (colMap j) 2).val = j.val := by simp [insertIdx, colMap]
    simp only [h0, h1, h2]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]

/-- Kronecker product factorization for `unit3In4Tensor`:
`unit3In4Tensor K (M₁ * M₂) ⊴ unit3In4Tensor K M₁ ⊠ unit3In4Tensor K M₂`. -/
theorem unit3In4Tensor_kron_degen {K : Type*} [CommRing K] (M₁ M₂ : Nat) :
    CurveDegeneratesTo (unit3In4Tensor K (M₁ * M₂))
      (kronTensor (unit3In4Tensor K M₁) (unit3In4Tensor K M₂)) := by
  have hdim : ∀ m : Fin 4, (![M₁ * M₂, M₁ * M₂, M₁ * M₂, 1] : Fin 4 → Nat) m =
      kronDims ![M₁, M₁, M₁, 1] ![M₂, M₂, M₂, 1] m := fun m => by
    fin_cases m <;> simp [kronDims]
  refine curveDegeneratesTo_of_coordMap (fun m x => Fin.cast (hdim m) x) fun idx => ?_
  simp only [unit3In4Tensor, kronTensor]
  have hiff : ((idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) ↔
      (((fstIdx (Fin.cast (hdim 0) (idx 0))).val = (fstIdx (Fin.cast (hdim 1) (idx 1))).val ∧
        (fstIdx (Fin.cast (hdim 1) (idx 1))).val = (fstIdx (Fin.cast (hdim 2) (idx 2))).val) ∧
       ((sndIdx (Fin.cast (hdim 0) (idx 0))).val = (sndIdx (Fin.cast (hdim 1) (idx 1))).val ∧
        (sndIdx (Fin.cast (hdim 1) (idx 1))).val = (sndIdx (Fin.cast (hdim 2) (idx 2))).val)) := by
    simp only [fstIdx, sndIdx, Fin.val_cast]
    change ((idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val) ↔
      (((idx 0).val / M₂ = (idx 1).val / M₂ ∧ (idx 1).val / M₂ = (idx 2).val / M₂) ∧
       ((idx 0).val % M₂ = (idx 1).val % M₂ ∧ (idx 1).val % M₂ = (idx 2).val % M₂))
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨hd1, hd2⟩, ⟨hm1, hm2⟩⟩
      have d0 := (Nat.div_add_mod (idx 0).val M₂).symm
      have d1 := (Nat.div_add_mod (idx 1).val M₂).symm
      have d2 := (Nat.div_add_mod (idx 2).val M₂).symm
      exact ⟨by rw [d0, d1, hd1, hm1], by rw [d1, d2, hd2, hm2]⟩
  by_cases h : (idx 0).val = (idx 1).val ∧ (idx 1).val = (idx 2).val
  · rcases hiff.mp h with ⟨hf, hs⟩
    rw [ite_eq_left h, ite_eq_left hf, ite_eq_left hs, mul_one]
  · rw [ite_eq_right h]
    by_cases hf : (fstIdx (Fin.cast (hdim 0) (idx 0))).val = (fstIdx (Fin.cast (hdim 1) (idx 1))).val ∧
        (fstIdx (Fin.cast (hdim 1) (idx 1))).val = (fstIdx (Fin.cast (hdim 2) (idx 2))).val
    · have hs : ¬ ((sndIdx (Fin.cast (hdim 0) (idx 0))).val = (sndIdx (Fin.cast (hdim 1) (idx 1))).val ∧
          (sndIdx (Fin.cast (hdim 1) (idx 1))).val = (sndIdx (Fin.cast (hdim 2) (idx 2))).val) :=
        fun hs => h (hiff.mpr ⟨hf, hs⟩)
      rw [ite_eq_left hf, ite_eq_right hs, mul_zero]
    · rw [ite_eq_right hf, zero_mul]

/-- Kronecker power factorization for `unit3In4Tensor`:
`unit3In4Tensor K (M ^ m) ⊴ kronPow (unit3In4Tensor K M) m`. -/
theorem unit3In4Tensor_kronPow_degen {K : Type*} [CommRing K] (M : Nat) :
    ∀ m : Nat, CurveDegeneratesTo (unit3In4Tensor K (M ^ m)) (kronPow (unit3In4Tensor K M) m)
  | 0 => curveDegeneratesTo_of_coordMap (fun _ _ => ⟨0, by simp⟩) fun idx => by
      simp only [unit3In4Tensor, kronPow]
      have h0 : (idx 0).val < 1 := by have := (idx 0).isLt; simpa using this
      have h1 : (idx 1).val < 1 := by have := (idx 1).isLt; simpa using this
      have h2 : (idx 2).val < 1 := by have := (idx 2).isLt; simpa using this
      rw [ite_eq_left (by omega)]
  | m + 1 =>
      curveDegeneratesTo_trans (unit3In4Tensor_kron_degen (M ^ m) M)
        (curveDegeneratesTo_kron (unit3In4Tensor_kronPow_degen M m) (curveDegeneratesTo_refl _))

/-- First tensor `T₁` of Construction 4: 3-legged order-4 spider with leg weights
`n₁ + 1, n₂ + 1, n₃ + 1`. -/
noncomputable def constr4T1 (K : Type*) [Zero K] [One K] (n₁ n₂ n₃ : Nat) :
    OrderKTensor K (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) :=
  spiderTensor K ![n₁ + 1, n₂ + 1, n₃ + 1]

/-- Second tensor `T₂` of Construction 4: `unit3In4Tensor K M`. -/
def constr4T2 (K : Type*) [Zero K] [One K] (M : Nat) :
    OrderKTensor K ![M, M, M, 1] :=
  unit3In4Tensor K M

@[simp] private lemma spiderDims3_0 (a b c : Nat) : spiderDims ![a, b, c] 0 = a := rfl
@[simp] private lemma spiderDims3_1 (a b c : Nat) : spiderDims ![a, b, c] 1 = b := rfl
@[simp] private lemma spiderDims3_2 (a b c : Nat) : spiderDims ![a, b, c] 2 = c := rfl
@[simp] private lemma spiderDims3_last (a b c : Nat) :
    spiderDims ![a, b, c] (Fin.last 3) = a * b * c := by
  change Fin.lastCases (∏ i : Fin 3, (![a, b, c] : Fin 3 → Nat) i) ![a, b, c] (Fin.last 3) = a * b * c
  rw [Fin.lastCases_last, Fin.prod_univ_three]; rfl

private noncomputable def Constr4W0 (K : Type*) [CommRing K] {n₁ n₂ n₃ M : Nat}
    (fam : CombIndepFamily n₁ n₂ n₃ M)
    (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) (l : Fin M) : Polynomial K :=
  (if (a, b, c) = fam.eJ l then Polynomial.X else 0) +
  (if (a, b, c) = fam.eK2 l then -Polynomial.X else 0) +
  (if (a, b, c) = fam.eK3 l then Polynomial.X else 0)

private noncomputable def Constr4W1 (K : Type*) [CommRing K] {n₁ n₂ n₃ M : Nat}
    (fam : CombIndepFamily n₁ n₂ n₃ M)
    (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) (l : Fin M) : Polynomial K :=
  (if (a, b, c) = fam.eJ l then Polynomial.X else 0) +
  (if (a, b, c) = fam.eK1 l then Polynomial.X else 0) +
  (if (a, b, c) = fam.eK3 l then -Polynomial.X else 0)

private noncomputable def Constr4W2 (K : Type*) [CommRing K] {n₁ n₂ n₃ M : Nat}
    (fam : CombIndepFamily n₁ n₂ n₃ M)
    (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) (l : Fin M) : Polynomial K :=
  (if (a, b, c) = fam.eJ l then Polynomial.X else 0) +
  (if (a, b, c) = fam.eK1 l then -Polynomial.X else 0) +
  (if (a, b, c) = fam.eK2 l then Polynomial.X else 0)

private lemma constr4W0_eval_zero {K : Type*} [CommRing K] {n₁ n₂ n₃ M : Nat}
    (fam : CombIndepFamily n₁ n₂ n₃ M) (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) (l : Fin M) :
    (Constr4W0 K fam a b c l).eval 0 = 0 := by
  simp only [Constr4W0, Polynomial.eval_add]; split_ifs <;> simp

private lemma constr4W1_eval_zero {K : Type*} [CommRing K] {n₁ n₂ n₃ M : Nat}
    (fam : CombIndepFamily n₁ n₂ n₃ M) (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) (l : Fin M) :
    (Constr4W1 K fam a b c l).eval 0 = 0 := by
  simp only [Constr4W1, Polynomial.eval_add]; split_ifs <;> simp

private lemma constr4W2_eval_zero {K : Type*} [CommRing K] {n₁ n₂ n₃ M : Nat}
    (fam : CombIndepFamily n₁ n₂ n₃ M) (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) (l : Fin M) :
    (Constr4W2 K fam a b c l).eval 0 = 0 := by
  simp only [Constr4W2, Polynomial.eval_add]; split_ifs <;> simp

private lemma fam_ne_01 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eJ l₁ ≠ fam.eK1 l₂ := fun h => by
  have := fam.all_inj (a₁ := (0, l₁)) (a₂ := (1, l₂)) h; simp at this

private lemma fam_ne_02 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eJ l₁ ≠ fam.eK2 l₂ := fun h => by
  have := fam.all_inj (a₁ := (0, l₁)) (a₂ := (2, l₂)) h; simp at this

private lemma fam_ne_03 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eJ l₁ ≠ fam.eK3 l₂ := fun h => by
  have := fam.all_inj (a₁ := (0, l₁)) (a₂ := (3, l₂)) h; simp at this

private lemma fam_ne_12 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK1 l₁ ≠ fam.eK2 l₂ := fun h => by
  have := fam.all_inj (a₁ := (1, l₁)) (a₂ := (2, l₂)) h; simp at this

private lemma fam_ne_13 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK1 l₁ ≠ fam.eK3 l₂ := fun h => by
  have := fam.all_inj (a₁ := (1, l₁)) (a₂ := (3, l₂)) h; simp at this

private lemma fam_ne_23 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK2 l₁ ≠ fam.eK3 l₂ := fun h => by
  have := fam.all_inj (a₁ := (2, l₁)) (a₂ := (3, l₂)) h; simp at this

private lemma fam_ne_10 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK1 l₁ ≠ fam.eJ l₂ := (fam_ne_01 l₂ l₁).symm
private lemma fam_ne_20 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK2 l₁ ≠ fam.eJ l₂ := (fam_ne_02 l₂ l₁).symm
private lemma fam_ne_30 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK3 l₁ ≠ fam.eJ l₂ := (fam_ne_03 l₂ l₁).symm
private lemma fam_ne_21 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK2 l₁ ≠ fam.eK1 l₂ := (fam_ne_12 l₂ l₁).symm
private lemma fam_ne_31 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK3 l₁ ≠ fam.eK1 l₂ := (fam_ne_13 l₂ l₁).symm
private lemma fam_ne_32 {n₁ n₂ n₃ M : Nat} {fam : CombIndepFamily n₁ n₂ n₃ M} (l₁ l₂ : Fin M) :
    fam.eK3 l₁ ≠ fam.eK2 l₂ := (fam_ne_23 l₂ l₁).symm

private lemma fam_inj_J {n₁ n₂ n₃ M : Nat} (fam : CombIndepFamily n₁ n₂ n₃ M) :
    Function.Injective fam.eJ := fun l₁ l₂ h =>
  congrArg Prod.snd (fam.all_inj (a₁ := (0, l₁)) (a₂ := (0, l₂)) h)

private lemma fam_inj_K1 {n₁ n₂ n₃ M : Nat} (fam : CombIndepFamily n₁ n₂ n₃ M) :
    Function.Injective fam.eK1 := fun l₁ l₂ h =>
  congrArg Prod.snd (fam.all_inj (a₁ := (1, l₁)) (a₂ := (1, l₂)) h)

private lemma fam_inj_K2 {n₁ n₂ n₃ M : Nat} (fam : CombIndepFamily n₁ n₂ n₃ M) :
    Function.Injective fam.eK2 := fun l₁ l₂ h =>
  congrArg Prod.snd (fam.all_inj (a₁ := (2, l₁)) (a₂ := (2, l₂)) h)

private lemma fam_inj_K3 {n₁ n₂ n₃ M : Nat} (fam : CombIndepFamily n₁ n₂ n₃ M) :
    Function.Injective fam.eK3 := fun l₁ l₂ h =>
  congrArg Prod.snd (fam.all_inj (a₁ := (3, l₁)) (a₂ := (3, l₂)) h)

/-- **Construction 4 Polynomial-Curve Upper Bound Over Arbitrary `[CommRing K]`:**
Given any `CombIndepFamily n₁ n₂ n₃ M`, `HasCurveBorderRankKLe (T₁ ⊕ T₂)
((n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1)` holds over every `[CommRing K]`. -/
theorem constr4_directSum_hasCurveBorderRankKLe {K : Type*} [CommRing K] {n₁ n₂ n₃ M : Nat}
    (fam : CombIndepFamily n₁ n₂ n₃ M) :
    HasCurveBorderRankKLe (directSum (constr4T1 K n₁ n₂ n₃) (constr4T2 K M))
      ((n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1) := by
  classical
  set P := (n₁ + 1) * (n₂ + 1) * (n₃ + 1)
  have hprod : (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) = P := by
    simp [Fin.prod_univ_three, P]
  have hlast : directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] (Fin.last 3) =
      P + 1 := by
    simp [directSumDims, P]
  let legTriple : Fin P → Fin (n₁ + 1) × Fin (n₂ + 1) × Fin (n₃ + 1) := fun t =>
    let u := (spiderCenterEquiv ![n₁ + 1, n₂ + 1, n₃ + 1]).symm (Fin.cast hprod.symm t)
    (u 0, u 1, u 2)
  let Z0 : Fin (n₁ + 1) → Fin (n₂ + 1) → Fin (n₃ + 1) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] 0) → Polynomial K :=
    fun i₁ i₂ i₃ x =>
      if hx : x.val < n₁ + 1 then
        if x.val = i₁.val then 1 else 0
      else
        let l : Fin M := ⟨x.val - (n₁ + 1), by
          have := x.isLt; simp [directSumDims] at this; omega⟩
        if h2 : 1 ≤ i₂.val then
          if h3 : 1 ≤ i₃.val then
            if h1 : 1 ≤ i₁.val then
              Constr4W0 K fam ⟨i₁.val - 1, by omega⟩ ⟨i₂.val - 1, by omega⟩
                ⟨i₃.val - 1, by omega⟩ l
            else
              -(∑ a : Fin n₁, Constr4W0 K fam a ⟨i₂.val - 1, by omega⟩ ⟨i₃.val - 1, by omega⟩ l)
          else 0
        else 0
  let Z1 : Fin (n₁ + 1) → Fin (n₂ + 1) → Fin (n₃ + 1) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] 1) → Polynomial K :=
    fun i₁ i₂ i₃ y =>
      if hy : y.val < n₂ + 1 then
        if y.val = i₂.val then 1 else 0
      else
        let l : Fin M := ⟨y.val - (n₂ + 1), by
          have := y.isLt; simp [directSumDims] at this; omega⟩
        if h1 : 1 ≤ i₁.val then
          if h3 : 1 ≤ i₃.val then
            if h2 : 1 ≤ i₂.val then
              Constr4W1 K fam ⟨i₁.val - 1, by omega⟩ ⟨i₂.val - 1, by omega⟩
                ⟨i₃.val - 1, by omega⟩ l
            else
              -(∑ b : Fin n₂, Constr4W1 K fam ⟨i₁.val - 1, by omega⟩ b ⟨i₃.val - 1, by omega⟩ l)
          else 0
        else 0
  let Z2 : Fin (n₁ + 1) → Fin (n₂ + 1) → Fin (n₃ + 1) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] 2) → Polynomial K :=
    fun i₁ i₂ i₃ z =>
      if hz : z.val < n₃ + 1 then
        if z.val = i₃.val then 1 else 0
      else
        let l : Fin M := ⟨z.val - (n₃ + 1), by
          have := z.isLt; simp [directSumDims] at this; omega⟩
        if h1 : 1 ≤ i₁.val then
          if h2 : 1 ≤ i₂.val then
            if h3 : 1 ≤ i₃.val then
              Constr4W2 K fam ⟨i₁.val - 1, by omega⟩ ⟨i₂.val - 1, by omega⟩
                ⟨i₃.val - 1, by omega⟩ l
            else
              -(∑ c : Fin n₃, Constr4W2 K fam ⟨i₁.val - 1, by omega⟩ ⟨i₂.val - 1, by omega⟩ c l)
          else 0
        else 0
  let Z : Fin P → (m : Fin 3) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] m.castSucc) →
      Polynomial K := fun t m =>
    let tr := legTriple t
    match m with
    | ⟨0, _⟩ => Z0 tr.1 tr.2.1 tr.2.2
    | ⟨1, _⟩ => Z1 tr.1 tr.2.1 tr.2.2
    | ⟨2, _⟩ => Z2 tr.1 tr.2.1 tr.2.2
  let Zneg : (m : Fin 3) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] m.castSucc) →
      Polynomial K := fun m x =>
    match m with
    | ⟨0, _⟩ => if x.val < n₁ + 1 then 1 else 0
    | ⟨1, _⟩ => if x.val < n₂ + 1 then 1 else 0
    | ⟨2, _⟩ => if x.val < n₃ + 1 then 1 else 0
  refine hasCurveBorderRankKLe_of_spider_plus_slice_curve (e := 3) hlast
    (directSum (constr4T1 K n₁ n₂ n₃) (constr4T2 K M)) Z Zneg ?_ ⟨0, ?_⟩
  · -- Eval at X = 0 recovers T₁ slices
    intro t idx
    rw [Fin.prod_univ_three, Polynomial.eval_mul, Polynomial.eval_mul]
    set tr := legTriple t
    have h0ev : (Z0 tr.1 tr.2.1 tr.2.2 (idx 0)).eval 0 =
        if (idx 0).val < n₁ + 1 ∧ (idx 0).val = tr.1.val then 1 else 0 := by
      by_cases hx : (idx 0).val < n₁ + 1
      · simp only [Z0, dite_eq_left hx, hx, true_and]; split_ifs <;> simp
      · simp only [Z0, dite_eq_right hx, hx, false_and, ↓reduceIte]
        split_ifs <;> simp [Polynomial.eval_finsetSum, constr4W0_eval_zero]
    have h1ev : (Z1 tr.1 tr.2.1 tr.2.2 (idx 1)).eval 0 =
        if (idx 1).val < n₂ + 1 ∧ (idx 1).val = tr.2.1.val then 1 else 0 := by
      by_cases hy : (idx 1).val < n₂ + 1
      · simp only [Z1, dite_eq_left hy, hy, true_and]; split_ifs <;> simp
      · simp only [Z1, dite_eq_right hy, hy, false_and, ↓reduceIte]
        split_ifs <;> simp [Polynomial.eval_finsetSum, constr4W1_eval_zero]
    have h2ev : (Z2 tr.1 tr.2.1 tr.2.2 (idx 2)).eval 0 =
        if (idx 2).val < n₃ + 1 ∧ (idx 2).val = tr.2.2.val then 1 else 0 := by
      by_cases hz : (idx 2).val < n₃ + 1
      · simp only [Z2, dite_eq_left hz, hz, true_and]; split_ifs <;> simp
      · simp only [Z2, dite_eq_right hz, hz, false_and, ↓reduceIte]
        split_ifs <;> simp [Polynomial.eval_finsetSum, constr4W2_eval_zero]
    change (Z0 tr.1 tr.2.1 tr.2.2 (idx 0)).eval 0 *
        (Z1 tr.1 tr.2.1 tr.2.2 (idx 1)).eval 0 *
        (Z2 tr.1 tr.2.1 tr.2.2 (idx 2)).eval 0 = _
    rw [h0ev, h1ev, h2ev]
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1]) :=
      Fin.lastCases (⟨t.val, by omega⟩ :
        Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] (Fin.last 3))) idx
    by_cases hlt : (idx 0).val < n₁ + 1 ∧ (idx 1).val < n₂ + 1 ∧ (idx 2).val < n₃ + 1
    · have hall : ∀ m : Fin 4, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m := by
        intro m; fin_cases m
        · exact hlt.1
        · exact hlt.2.1
        · exact hlt.2.2
        · change t.val < ∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i
          rw [hprod]; exact t.isLt
      rw [directSum, dite_eq_left hall]
      simp only [constr4T1, spiderTensor]
      have hctr : Fin.cast Fin.lastCases_last
          (⟨(fidx (Fin.last 3)).val, hall (Fin.last 3)⟩ :
            Fin (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] (Fin.last 3))) =
          Fin.cast hprod.symm t := by
        ext; simp only [Fin.val_cast, fidx, Fin.lastCases_last]; rfl
      rw [hctr]
      have hiff :
          ((idx 0).val = tr.1.val ∧ (idx 1).val = tr.2.1.val ∧ (idx 2).val = tr.2.2.val) ↔
          spiderCenterEquiv ![n₁ + 1, n₂ + 1, n₃ + 1]
            (fun m : Fin 3 => Fin.cast (Fin.lastCases_castSucc m)
              ⟨(fidx m.castSucc).val, hall m.castSucc⟩) = Fin.cast hprod.symm t := by
        rw [← (spiderCenterEquiv ![n₁ + 1, n₂ + 1, n₃ + 1]).eq_symm_apply]
        constructor
        · rintro ⟨e0, e1, e2⟩
          funext m; fin_cases m
          · ext; exact e0
          · ext; exact e1
          · ext; exact e2
        · intro heq
          exact ⟨congrArg (fun f => (f 0).val) heq,
            congrArg (fun f => (f 1).val) heq, congrArg (fun f => (f 2).val) heq⟩
      by_cases e0 : (idx 0).val = tr.1.val <;>
        by_cases e1 : (idx 1).val = tr.2.1.val <;>
        by_cases e2 : (idx 2).val = tr.2.2.val
      · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_left ⟨hlt.2.1, e1⟩, ite_eq_left ⟨hlt.2.2, e2⟩,
          mul_one, mul_one, ite_eq_left (hiff.mp ⟨e0, e1, e2⟩)]
      · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_left ⟨hlt.2.1, e1⟩,
          ite_eq_right (fun h => e2 h.2), mul_zero, ite_eq_right (fun h => e2 (hiff.mpr h).2.2)]
      · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_right (fun h => e1 h.2), mul_zero, zero_mul,
          ite_eq_right (fun h => e1 (hiff.mpr h).2.1)]
      · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_right (fun h => e1 h.2), mul_zero, zero_mul,
          ite_eq_right (fun h => e1 (hiff.mpr h).2.1)]
      · rw [ite_eq_right (fun h => e0 h.2), zero_mul, zero_mul,
          ite_eq_right (fun h => e0 (hiff.mpr h).1)]
      · rw [ite_eq_right (fun h => e0 h.2), zero_mul, zero_mul,
          ite_eq_right (fun h => e0 (hiff.mpr h).1)]
      · rw [ite_eq_right (fun h => e0 h.2), zero_mul, zero_mul,
          ite_eq_right (fun h => e0 (hiff.mpr h).1)]
      · rw [ite_eq_right (fun h => e0 h.2), zero_mul, zero_mul,
          ite_eq_right (fun h => e0 (hiff.mpr h).1)]
    · have nh1 : ¬ ∀ m : Fin 4, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m := by
        intro hall; exact hlt ⟨hall 0, hall 1, hall 2⟩
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have h3 := hall (Fin.last 3)
        change (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) ≤ t.val at h3
        rw [hprod] at h3; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2]
      by_cases e0 : (idx 0).val < n₁ + 1
      · by_cases e1 : (idx 1).val < n₂ + 1
        · have e2 : ¬ (idx 2).val < n₃ + 1 := fun h => hlt ⟨e0, e1, h⟩
          simp [e0, e1, e2]
        · simp [e0, e1]
      · simp [e0]
  · -- Sum over all triples minus Zneg equals X³ * u₃(M)
    intro idx
    simp only [Pi.zero_apply, mul_zero, add_zero]
    let tripleEquiv : Fin (n₁ + 1) × Fin (n₂ + 1) × Fin (n₃ + 1) ≃ Fin P :=
      (Equiv.ofBijective
        (fun p : Fin (n₁ + 1) × Fin (n₂ + 1) × Fin (n₃ + 1) =>
          (fun m : Fin 3 => match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2 :
            MultiIdx ![n₁ + 1, n₂ + 1, n₃ + 1]))
        ⟨fun a b hab =>
          Prod.ext (Fin.ext (congrArg (fun f => (f 0).val) hab))
            (Prod.ext (Fin.ext (congrArg (fun f => (f 1).val) hab))
              (Fin.ext (congrArg (fun f => (f 2).val) hab))),
         fun u => ⟨(u 0, u 1, u 2), funext fun m => by fin_cases m <;> rfl⟩⟩).trans
        ((spiderCenterEquiv ![n₁ + 1, n₂ + 1, n₃ + 1]).trans (finCongr hprod))
    have hsum_reindex : (∑ t : Fin P, ∏ m : Fin 3, Z t m (idx m)) =
        ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2) := by
      rw [← Equiv.sum_comp tripleEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => ?_
      rw [Fin.prod_univ_three]
      have hlp : legTriple (tripleEquiv (i₁, i₂, i₃)) = (i₁, i₂, i₃) := by
        have hcast : Fin.cast hprod.symm (tripleEquiv (i₁, i₂, i₃)) =
            spiderCenterEquiv ![n₁ + 1, n₂ + 1, n₃ + 1]
              (fun m : Fin 3 => match m with | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => i₃) := by
          ext; rfl
        simp only [legTriple, hcast, Equiv.symm_apply_apply]
      change Z0 (legTriple (tripleEquiv (i₁, i₂, i₃))).1
          (legTriple (tripleEquiv (i₁, i₂, i₃))).2.1
          (legTriple (tripleEquiv (i₁, i₂, i₃))).2.2 (idx 0) *
        Z1 (legTriple (tripleEquiv (i₁, i₂, i₃))).1
          (legTriple (tripleEquiv (i₁, i₂, i₃))).2.1
          (legTriple (tripleEquiv (i₁, i₂, i₃))).2.2 (idx 1) *
        Z2 (legTriple (tripleEquiv (i₁, i₂, i₃))).1
          (legTriple (tripleEquiv (i₁, i₂, i₃))).2.1
          (legTriple (tripleEquiv (i₁, i₂, i₃))).2.2 (idx 2) = _
      rw [hlp]
    rw [hsum_reindex, Fin.prod_univ_three]
    change (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) -
        (if (idx 0).val < n₁ + 1 then (1 : Polynomial K) else 0) *
          (if (idx 1).val < n₂ + 1 then 1 else 0) *
          (if (idx 2).val < n₃ + 1 then 1 else 0) = _
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1]) :=
      Fin.lastCases (⟨P, by omega⟩ :
        Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) ![M, M, M, 1] (Fin.last 3))) idx
    have nh1 : ¬ ∀ m : Fin 4, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m := by
      intro hall; have h3 := hall (Fin.last 3)
      change P < ∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i at h3
      rw [hprod] at h3; omega
    -- Eight blocks (V/W)^3
    by_cases hx : (idx 0).val < n₁ + 1 <;>
      by_cases hy : (idx 1).val < n₂ + 1 <;>
      by_cases hz : (idx 2).val < n₃ + 1
    · -- Block 1: (V₁, V₂, V₃)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2]
      have hterm : ∀ i₁ i₂ i₃, Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2) =
          (if i₁ = ⟨(idx 0).val, hx⟩ then (1 : Polynomial K) else 0) *
            (if i₂ = ⟨(idx 1).val, hy⟩ then 1 else 0) *
            (if i₃ = ⟨(idx 2).val, hz⟩ then 1 else 0) := by
        intro i₁ i₂ i₃
        simp only [Z0, Z1, Z2, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
        have e0 : (idx 0).val = i₁.val ↔ i₁ = ⟨(idx 0).val, hx⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have e1 : (idx 1).val = i₂.val ↔ i₂ = ⟨(idx 1).val, hy⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have e2 : (idx 2).val = i₃.val ↔ i₃ = ⟨(idx 2).val, hz⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        simp [e0, e1, e2]
      simp only [hterm, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz]
      simp
    · -- Block 2: (V₁, V₂, W₃) -> exact cancellation via Z2(i₁, i₂, 0) = -∑ Z2(i₁, i₂, c+1)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_left hy,
        ite_eq_right hz]
      simp only [mul_zero, sub_zero, map_zero]
      let i₁₀ : Fin (n₁ + 1) := ⟨(idx 0).val, hx⟩
      let i₂₀ : Fin (n₂ + 1) := ⟨(idx 1).val, hy⟩
      have hcol : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₃ : Fin (n₃ + 1), Z2 i₁₀ i₂₀ i₃ (idx 2) := by
        rw [Finset.sum_eq_single i₁₀]
        · rw [Finset.sum_eq_single i₂₀]
          · refine Finset.sum_congr rfl fun i₃ _ => by
              simp only [Z0, Z1, dite_eq_left hx, dite_eq_left hy, i₁₀, i₂₀, ↓reduceIte, one_mul]
          · intro i₂ _ hne; refine Finset.sum_eq_zero fun i₃ _ => ?_
            have hne' : (idx 1).val ≠ i₂.val := fun h => hne (Fin.ext h.symm)
            simp only [Z1, dite_eq_left hy, ite_eq_right hne', mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i₁ _ hne; refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => ?_
          have hne' : (idx 0).val ≠ i₁.val := fun h => hne (Fin.ext h.symm)
          simp only [Z0, dite_eq_left hx, ite_eq_right hne', zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, Fin.sum_univ_succ]
      by_cases h12 : 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val
      · simp only [Z2, dite_eq_right hz, dite_eq_left h12.1, dite_eq_left h12.2,
          Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide, ↓reduceDIte, Fin.val_succ,
          show ∀ c : Fin n₃, 1 ≤ c.val + 1 from fun _ => by omega, Nat.add_sub_cancel,
          neg_add_cancel]
      · simp only [Z2, dite_eq_right hz]
        by_cases h1 : 1 ≤ i₁₀.val
        · have h2 : ¬ 1 ≤ i₂₀.val := fun h => h12 ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
    · -- Block 3: (V₁, W₂, V₃) -> exact cancellation via Z1(i₁, 0, i₃) = -∑ Z1(i₁, b+1, i₃)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_right hy]
      simp only [mul_zero, zero_mul, sub_zero, map_zero]
      let i₁₀ : Fin (n₁ + 1) := ⟨(idx 0).val, hx⟩
      let i₃₀ : Fin (n₃ + 1) := ⟨(idx 2).val, hz⟩
      have hcol : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₂ : Fin (n₂ + 1), Z1 i₁₀ i₂ i₃₀ (idx 1) := by
        rw [Finset.sum_eq_single i₁₀]
        · refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_eq_single i₃₀]
          · simp only [Z0, Z2, dite_eq_left hx, dite_eq_left hz, i₁₀, i₃₀, ↓reduceIte,
              one_mul, mul_one]
          · intro i₃ _ hne
            have hne' : (idx 2).val ≠ i₃.val := fun h => hne (Fin.ext h.symm)
            simp only [Z2, dite_eq_left hz, ite_eq_right hne', mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i₁ _ hne; refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => ?_
          have hne' : (idx 0).val ≠ i₁.val := fun h => hne (Fin.ext h.symm)
          simp only [Z0, dite_eq_left hx, ite_eq_right hne', zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, Fin.sum_univ_succ]
      by_cases h13 : 1 ≤ i₁₀.val ∧ 1 ≤ i₃₀.val
      · simp only [Z1, dite_eq_right hy, dite_eq_left h13.1, dite_eq_left h13.2,
          Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide, ↓reduceDIte, Fin.val_succ,
          show ∀ b : Fin n₂, 1 ≤ b.val + 1 from fun _ => by omega, Nat.add_sub_cancel,
          neg_add_cancel]
      · simp only [Z1, dite_eq_right hy]
        by_cases h1 : 1 ≤ i₁₀.val
        · have h3 : ¬ 1 ≤ i₃₀.val := fun h => h13 ⟨h1, h⟩
          simp [h1, h3]
        · simp [h1]
    · -- Block 4: (V₁, W₂, W₃) -> X² cancels between J and K₁ via fam.fix1
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_right hy]
      simp only [mul_zero, zero_mul, sub_zero, map_zero]
      let i₁₀ : Fin (n₁ + 1) := ⟨(idx 0).val, hx⟩
      have hcol : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), Z1 i₁₀ i₂ i₃ (idx 1) * Z2 i₁₀ i₂ i₃ (idx 2) := by
        rw [Finset.sum_eq_single i₁₀]
        · refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => by
            simp only [Z0, dite_eq_left hx, i₁₀, ↓reduceIte, one_mul]
        · intro i₁ _ hne; refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => ?_
          have hne' : (idx 0).val ≠ i₁.val := fun h => hne (Fin.ext h.symm)
          simp only [Z0, dite_eq_left hx, ite_eq_right hne', zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol]
      by_cases h1 : 1 ≤ i₁₀.val
      · let a₀ : Fin n₁ := ⟨i₁₀.val - 1, by omega⟩
        let l₁ : Fin M := ⟨(idx 1).val - (n₂ + 1), by
          have := (idx 1).isLt; simp [directSumDims] at this; omega⟩
        let l₂ : Fin M := ⟨(idx 2).val - (n₃ + 1), by
          have := (idx 2).isLt; simp [directSumDims] at this; omega⟩
        rw [Fin.sum_univ_succ]
        have hzero2 : (∑ i₃ : Fin (n₃ + 1), Z1 i₁₀ 0 i₃ (idx 1) * Z2 i₁₀ 0 i₃ (idx 2)) = 0 :=
          Finset.sum_eq_zero fun i₃ _ => by
            simp only [Z2, dite_eq_right hz, dite_eq_left h1, Fin.val_zero,
              show ¬ 1 ≤ (0 : Nat) by decide, ↓reduceDIte, mul_zero]
        rw [hzero2, zero_add]
        have hinner : ∀ b : Fin n₂,
            (∑ i₃ : Fin (n₃ + 1), Z1 i₁₀ b.succ i₃ (idx 1) * Z2 i₁₀ b.succ i₃ (idx 2)) =
            ∑ c : Fin n₃, Constr4W1 K fam a₀ b c l₁ * Constr4W2 K fam a₀ b c l₂ := fun b => by
          rw [Fin.sum_univ_succ]
          have hz3 : Z1 i₁₀ b.succ 0 (idx 1) * Z2 i₁₀ b.succ 0 (idx 2) = 0 := by
            simp only [Z1, dite_eq_right hy, dite_eq_left h1, Fin.val_zero,
              show ¬ 1 ≤ (0 : Nat) by decide, ↓reduceDIte, zero_mul]
          rw [hz3, zero_add]
          refine Finset.sum_congr rfl fun c _ => by
            simp only [Z1, Z2, dite_eq_right hy, dite_eq_right hz, dite_eq_left h1, Fin.val_succ,
              show 1 ≤ b.val + 1 by omega, show 1 ≤ c.val + 1 by omega, ↓reduceDIte,
              Nat.add_sub_cancel, a₀, l₁, l₂]
        simp_rw [hinner]
        have hprod : ∀ (b : Fin n₂) (c : Fin n₃),
            Constr4W1 K fam a₀ b c l₁ * Constr4W2 K fam a₀ b c l₂ =
            (if (a₀, b, c) = fam.eJ l₁ ∧ l₁ = l₂ then Polynomial.X ^ 2 else 0) +
            (if (a₀, b, c) = fam.eK1 l₁ ∧ l₁ = l₂ then -(Polynomial.X ^ 2) else 0) := by
          intro b c
          unfold Constr4W1 Constr4W2
          by_cases hJ : (a₀, b, c) = fam.eJ l₁
          · rw [hJ]; by_cases hl : l₁ = l₂ <;>
              simp [fam_ne_01, fam_ne_02, fam_ne_03, (fam_inj_J fam).eq_iff, hl, sq]
          · by_cases hK1 : (a₀, b, c) = fam.eK1 l₁
            · rw [hK1]; by_cases hl : l₁ = l₂
              · simp [fam_ne_10, fam_ne_12, fam_ne_13, hl]; ring
              · simp [fam_ne_10, fam_ne_12, fam_ne_13, (fam_inj_K1 fam).eq_iff, hl]
            · by_cases hK3 : (a₀, b, c) = fam.eK3 l₁
              · rw [hK3]; simp [fam_ne_30, fam_ne_31, fam_ne_32]
              · simp [hJ, hK1, hK3]
        simp_rw [hprod, Finset.sum_add_distrib]
        by_cases hl : l₁ = l₂
        · have sJ : (∑ b : Fin n₂, ∑ c : Fin n₃,
              if (a₀, b, c) = fam.eJ l₁ ∧ l₁ = l₂ then (Polynomial.X : Polynomial K) ^ 2 else 0) =
              if a₀ = (fam.eJ l₁).1 then Polynomial.X ^ 2 else 0 := by
            have heq : ∀ b c, ((a₀, b, c) = fam.eJ l₁ ∧ l₁ = l₂) ↔
                (a₀ = (fam.eJ l₁).1 ∧ b = (fam.eJ l₁).2.1 ∧ c = (fam.eJ l₁).2.2) := fun b c => by
              simp [hl, Prod.ext_iff]
            simp_rw [heq]; by_cases ha : a₀ = (fam.eJ l₁).1 <;> simp [ha, ite_and]
          have sK1 : (∑ b : Fin n₂, ∑ c : Fin n₃,
              if (a₀, b, c) = fam.eK1 l₁ ∧ l₁ = l₂ then -((Polynomial.X : Polynomial K) ^ 2) else 0) =
              if a₀ = (fam.eK1 l₁).1 then -(Polynomial.X ^ 2) else 0 := by
            have heq : ∀ b c, ((a₀, b, c) = fam.eK1 l₁ ∧ l₁ = l₂) ↔
                (a₀ = (fam.eK1 l₁).1 ∧ b = (fam.eK1 l₁).2.1 ∧ c = (fam.eK1 l₁).2.2) := fun b c => by
              simp [hl, Prod.ext_iff]
            simp_rw [heq]; by_cases ha : a₀ = (fam.eK1 l₁).1 <;> simp [ha, ite_and]
          rw [sJ, sK1, fam.fix1 l₁]
          by_cases ha : a₀ = (fam.eJ l₁).1 <;> simp [ha]
        · simp [hl]
      · refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => ?_
        simp only [Z1, dite_eq_right hy, dite_eq_right h1, zero_mul]
    · -- Block 5: (W₁, V₂, V₃) -> exact cancellation via Z0(0, i₂, i₃) = -∑ Z0(a+1, i₂, i₃)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 1; change n₂ + 1 ≤ (idx 1).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      let i₂₀ : Fin (n₂ + 1) := ⟨(idx 1).val, hy⟩
      let i₃₀ : Fin (n₃ + 1) := ⟨(idx 2).val, hz⟩
      have hcol : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₁ : Fin (n₁ + 1), Z0 i₁ i₂₀ i₃₀ (idx 0) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₂₀]
        · rw [Finset.sum_eq_single i₃₀]
          · simp only [Z1, Z2, dite_eq_left hy, dite_eq_left hz, i₂₀, i₃₀, ↓reduceIte, mul_one]
          · intro i₃ _ hne
            have hne' : (idx 2).val ≠ i₃.val := fun h => hne (Fin.ext h.symm)
            simp only [Z2, dite_eq_left hz, ite_eq_right hne', mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i₂ _ hne; refine Finset.sum_eq_zero fun i₃ _ => ?_
          have hne' : (idx 1).val ≠ i₂.val := fun h => hne (Fin.ext h.symm)
          simp only [Z1, dite_eq_left hy, ite_eq_right hne', mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, Fin.sum_univ_succ]
      by_cases h23 : 1 ≤ i₂₀.val ∧ 1 ≤ i₃₀.val
      · simp only [Z0, dite_eq_right hx, dite_eq_left h23.1, dite_eq_left h23.2,
          Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide, ↓reduceDIte, Fin.val_succ,
          show ∀ a : Fin n₁, 1 ≤ a.val + 1 from fun _ => by omega, Nat.add_sub_cancel,
          neg_add_cancel]
      · simp only [Z0, dite_eq_right hx]
        by_cases h2 : 1 ≤ i₂₀.val
        · have h3 : ¬ 1 ≤ i₃₀.val := fun h => h23 ⟨h2, h⟩
          simp [h2, h3]
        · simp [h2]
    · -- Block 6: (W₁, V₂, W₃) -> X² cancels between J and K₂ via fam.fix2
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 1; change n₂ + 1 ≤ (idx 1).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      let i₂₀ : Fin (n₂ + 1) := ⟨(idx 1).val, hy⟩
      have hcol : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₁ : Fin (n₁ + 1), ∑ i₃ : Fin (n₃ + 1), Z0 i₁ i₂₀ i₃ (idx 0) * Z2 i₁ i₂₀ i₃ (idx 2) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₂₀]
        · refine Finset.sum_congr rfl fun i₃ _ => by
            simp only [Z1, dite_eq_left hy, i₂₀, ↓reduceIte, mul_one]
        · intro i₂ _ hne; refine Finset.sum_eq_zero fun i₃ _ => ?_
          have hne' : (idx 1).val ≠ i₂.val := fun h => hne (Fin.ext h.symm)
          simp only [Z1, dite_eq_left hy, ite_eq_right hne', mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol]
      by_cases h2 : 1 ≤ i₂₀.val
      · let b₀ : Fin n₂ := ⟨i₂₀.val - 1, by omega⟩
        let l₀ : Fin M := ⟨(idx 0).val - (n₁ + 1), by
          have := (idx 0).isLt; simp [directSumDims] at this; omega⟩
        let l₂ : Fin M := ⟨(idx 2).val - (n₃ + 1), by
          have := (idx 2).isLt; simp [directSumDims] at this; omega⟩
        rw [Fin.sum_univ_succ]
        have hzero1 : (∑ i₃ : Fin (n₃ + 1), Z0 0 i₂₀ i₃ (idx 0) * Z2 0 i₂₀ i₃ (idx 2)) = 0 :=
          Finset.sum_eq_zero fun i₃ _ => by
            simp only [Z2, dite_eq_right hz, Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide,
              ↓reduceDIte, mul_zero]
        rw [hzero1, zero_add]
        have hinner : ∀ a : Fin n₁,
            (∑ i₃ : Fin (n₃ + 1), Z0 a.succ i₂₀ i₃ (idx 0) * Z2 a.succ i₂₀ i₃ (idx 2)) =
            ∑ c : Fin n₃, Constr4W0 K fam a b₀ c l₀ * Constr4W2 K fam a b₀ c l₂ := fun a => by
          rw [Fin.sum_univ_succ]
          have hz3 : Z0 a.succ i₂₀ 0 (idx 0) * Z2 a.succ i₂₀ 0 (idx 2) = 0 := by
            simp only [Z0, dite_eq_right hx, dite_eq_left h2, Fin.val_zero,
              show ¬ 1 ≤ (0 : Nat) by decide, ↓reduceDIte, zero_mul]
          rw [hz3, zero_add]
          refine Finset.sum_congr rfl fun c _ => by
            simp only [Z0, Z2, dite_eq_right hx, dite_eq_right hz, dite_eq_left h2, Fin.val_succ,
              show 1 ≤ a.val + 1 by omega, show 1 ≤ c.val + 1 by omega, ↓reduceDIte,
              Nat.add_sub_cancel, b₀, l₀, l₂]
        simp_rw [hinner]
        have hprod : ∀ (a : Fin n₁) (c : Fin n₃),
            Constr4W0 K fam a b₀ c l₀ * Constr4W2 K fam a b₀ c l₂ =
            (if (a, b₀, c) = fam.eJ l₀ ∧ l₀ = l₂ then Polynomial.X ^ 2 else 0) +
            (if (a, b₀, c) = fam.eK2 l₀ ∧ l₀ = l₂ then -(Polynomial.X ^ 2) else 0) := by
          intro a c
          unfold Constr4W0 Constr4W2
          by_cases hJ : (a, b₀, c) = fam.eJ l₀
          · rw [hJ]; by_cases hl : l₀ = l₂ <;>
              simp [fam_ne_01, fam_ne_02, fam_ne_03, (fam_inj_J fam).eq_iff, hl, sq]
          · by_cases hK2 : (a, b₀, c) = fam.eK2 l₀
            · rw [hK2]; by_cases hl : l₀ = l₂
              · simp [fam_ne_20, fam_ne_21, fam_ne_23, hl]; ring
              · simp [fam_ne_20, fam_ne_21, fam_ne_23, (fam_inj_K2 fam).eq_iff, hl]
            · by_cases hK3 : (a, b₀, c) = fam.eK3 l₀
              · rw [hK3]; simp [fam_ne_30, fam_ne_31, fam_ne_32]
              · simp [hJ, hK2, hK3]
        simp_rw [hprod, Finset.sum_add_distrib]
        by_cases hl : l₀ = l₂
        · have sJ : (∑ a : Fin n₁, ∑ c : Fin n₃,
              if (a, b₀, c) = fam.eJ l₀ ∧ l₀ = l₂ then (Polynomial.X : Polynomial K) ^ 2 else 0) =
              if b₀ = (fam.eJ l₀).2.1 then Polynomial.X ^ 2 else 0 := by
            have heq : ∀ a c, ((a, b₀, c) = fam.eJ l₀ ∧ l₀ = l₂) ↔
                (b₀ = (fam.eJ l₀).2.1 ∧ a = (fam.eJ l₀).1 ∧ c = (fam.eJ l₀).2.2) := fun a c => by
              simp [hl, Prod.ext_iff]; tauto
            simp_rw [heq]; by_cases hb : b₀ = (fam.eJ l₀).2.1 <;> simp [hb, ite_and]
          have sK2 : (∑ a : Fin n₁, ∑ c : Fin n₃,
              if (a, b₀, c) = fam.eK2 l₀ ∧ l₀ = l₂ then -((Polynomial.X : Polynomial K) ^ 2) else 0) =
              if b₀ = (fam.eK2 l₀).2.1 then -(Polynomial.X ^ 2) else 0 := by
            have heq : ∀ a c, ((a, b₀, c) = fam.eK2 l₀ ∧ l₀ = l₂) ↔
                (b₀ = (fam.eK2 l₀).2.1 ∧ a = (fam.eK2 l₀).1 ∧ c = (fam.eK2 l₀).2.2) := fun a c => by
              simp [hl, Prod.ext_iff]; tauto
            simp_rw [heq]; by_cases hb : b₀ = (fam.eK2 l₀).2.1 <;> simp [hb, ite_and]
          rw [sJ, sK2, fam.fix2 l₀]
          by_cases hb : b₀ = (fam.eJ l₀).2.1 <;> simp [hb]
        · simp [hl]
      · refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₃ _ => ?_
        simp only [Z0, dite_eq_right hx, dite_eq_right h2, zero_mul]
    · -- Block 7: (W₁, W₂, V₃) -> X² cancels between J and K₃ via fam.fix3
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 2; change n₃ + 1 ≤ (idx 2).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      let i₃₀ : Fin (n₃ + 1) := ⟨(idx 2).val, hz⟩
      have hcol : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), Z0 i₁ i₂ i₃₀ (idx 0) * Z1 i₁ i₂ i₃₀ (idx 1) := by
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_eq_single i₃₀]
        · simp only [Z2, dite_eq_left hz, i₃₀, ↓reduceIte, mul_one]
        · intro i₃ _ hne
          have hne' : (idx 2).val ≠ i₃.val := fun h => hne (Fin.ext h.symm)
          simp only [Z2, dite_eq_left hz, ite_eq_right hne', mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol]
      by_cases h3 : 1 ≤ i₃₀.val
      · let c₀ : Fin n₃ := ⟨i₃₀.val - 1, by omega⟩
        let l₀ : Fin M := ⟨(idx 0).val - (n₁ + 1), by
          have := (idx 0).isLt; simp [directSumDims] at this; omega⟩
        let l₁ : Fin M := ⟨(idx 1).val - (n₂ + 1), by
          have := (idx 1).isLt; simp [directSumDims] at this; omega⟩
        rw [Fin.sum_univ_succ]
        have hzero1 : (∑ i₂ : Fin (n₂ + 1), Z0 0 i₂ i₃₀ (idx 0) * Z1 0 i₂ i₃₀ (idx 1)) = 0 :=
          Finset.sum_eq_zero fun i₂ _ => by
            simp only [Z1, dite_eq_right hy, Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide,
              ↓reduceDIte, mul_zero]
        rw [hzero1, zero_add]
        have hinner : ∀ a : Fin n₁,
            (∑ i₂ : Fin (n₂ + 1), Z0 a.succ i₂ i₃₀ (idx 0) * Z1 a.succ i₂ i₃₀ (idx 1)) =
            ∑ b : Fin n₂, Constr4W0 K fam a b c₀ l₀ * Constr4W1 K fam a b c₀ l₁ := fun a => by
          rw [Fin.sum_univ_succ]
          have hz2 : Z0 a.succ 0 i₃₀ (idx 0) * Z1 a.succ 0 i₃₀ (idx 1) = 0 := by
            simp only [Z0, dite_eq_right hx, Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide,
              ↓reduceDIte, zero_mul]
          rw [hz2, zero_add]
          refine Finset.sum_congr rfl fun b _ => by
            simp only [Z0, Z1, dite_eq_right hx, dite_eq_right hy, dite_eq_left h3, Fin.val_succ,
              show 1 ≤ a.val + 1 by omega, show 1 ≤ b.val + 1 by omega, ↓reduceDIte,
              Nat.add_sub_cancel, c₀, l₀, l₁]
        simp_rw [hinner]
        have hprod : ∀ (a : Fin n₁) (b : Fin n₂),
            Constr4W0 K fam a b c₀ l₀ * Constr4W1 K fam a b c₀ l₁ =
            (if (a, b, c₀) = fam.eJ l₀ ∧ l₀ = l₁ then Polynomial.X ^ 2 else 0) +
            (if (a, b, c₀) = fam.eK3 l₀ ∧ l₀ = l₁ then -(Polynomial.X ^ 2) else 0) := by
          intro a b
          unfold Constr4W0 Constr4W1
          by_cases hJ : (a, b, c₀) = fam.eJ l₀
          · rw [hJ]; by_cases hl : l₀ = l₁ <;>
              simp [fam_ne_01, fam_ne_02, fam_ne_03, (fam_inj_J fam).eq_iff, hl, sq]
          · by_cases hK3 : (a, b, c₀) = fam.eK3 l₀
            · rw [hK3]; by_cases hl : l₀ = l₁
              · simp [fam_ne_30, fam_ne_31, fam_ne_32, hl]; ring
              · simp [fam_ne_30, fam_ne_31, fam_ne_32, (fam_inj_K3 fam).eq_iff, hl]
            · by_cases hK2 : (a, b, c₀) = fam.eK2 l₀
              · rw [hK2]; simp [fam_ne_20, fam_ne_21, fam_ne_23]
              · simp [hJ, hK2, hK3]
        simp_rw [hprod, Finset.sum_add_distrib]
        by_cases hl : l₀ = l₁
        · have sJ : (∑ a : Fin n₁, ∑ b : Fin n₂,
              if (a, b, c₀) = fam.eJ l₀ ∧ l₀ = l₁ then (Polynomial.X : Polynomial K) ^ 2 else 0) =
              if c₀ = (fam.eJ l₀).2.2 then Polynomial.X ^ 2 else 0 := by
            have heq : ∀ a b, ((a, b, c₀) = fam.eJ l₀ ∧ l₀ = l₁) ↔
                (c₀ = (fam.eJ l₀).2.2 ∧ a = (fam.eJ l₀).1 ∧ b = (fam.eJ l₀).2.1) := fun a b => by
              simp [hl, Prod.ext_iff]; tauto
            simp_rw [heq]; by_cases hc : c₀ = (fam.eJ l₀).2.2 <;> simp [hc, ite_and]
          have sK3 : (∑ a : Fin n₁, ∑ b : Fin n₂,
              if (a, b, c₀) = fam.eK3 l₀ ∧ l₀ = l₁ then -((Polynomial.X : Polynomial K) ^ 2) else 0) =
              if c₀ = (fam.eK3 l₀).2.2 then -(Polynomial.X ^ 2) else 0 := by
            have heq : ∀ a b, ((a, b, c₀) = fam.eK3 l₀ ∧ l₀ = l₁) ↔
                (c₀ = (fam.eK3 l₀).2.2 ∧ a = (fam.eK3 l₀).1 ∧ b = (fam.eK3 l₀).2.1) := fun a b => by
              simp [hl, Prod.ext_iff]; tauto
            simp_rw [heq]; by_cases hc : c₀ = (fam.eK3 l₀).2.2 <;> simp [hc, ite_and]
          rw [sJ, sK3, fam.fix3 l₀]
          by_cases hc : c₀ = (fam.eJ l₀).2.2 <;> simp [hc]
        · simp [hl]
      · refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => ?_
        simp only [Z0, dite_eq_right hx]
        by_cases h2 : 1 ≤ i₂.val
        · simp [h2, h3]
        · simp [h2]
    · -- Block 8: (W₁, W₂, W₃) -> recovers X³ * u₃(M)
      have hge_all : ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro m; fin_cases m
        · change n₁ + 1 ≤ (idx 0).val; omega
        · change n₂ + 1 ≤ (idx 1).val; omega
        · change n₃ + 1 ≤ (idx 2).val; omega
        · change (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) ≤ P; rw [hprod]
      rw [directSum, dite_eq_right nh1, dite_eq_left hge_all, ite_eq_right hx]
      simp only [zero_mul, sub_zero, constr4T2, unit3In4Tensor, spiderDims3_0, spiderDims3_1,
        spiderDims3_2]
      let l₀ : Fin M := ⟨(idx 0).val - (n₁ + 1), by
        have := (idx 0).isLt; simp [directSumDims] at this; omega⟩
      let l₁ : Fin M := ⟨(idx 1).val - (n₂ + 1), by
        have := (idx 1).isLt; simp [directSumDims] at this; omega⟩
      let l₂ : Fin M := ⟨(idx 2).val - (n₃ + 1), by
        have := (idx 2).isLt; simp [directSumDims] at this; omega⟩
      rw [Fin.sum_univ_succ]
      have hz1 : (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          Z0 0 i₂ i₃ (idx 0) * Z1 0 i₂ i₃ (idx 1) * Z2 0 i₂ i₃ (idx 2)) = 0 :=
        Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => by
          simp only [Z1, dite_eq_right hy, Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide,
            ↓reduceDIte, mul_zero, zero_mul]
      rw [hz1, zero_add]
      have hinner1 : ∀ a : Fin n₁,
          (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 a.succ i₂ i₃ (idx 0) * Z1 a.succ i₂ i₃ (idx 1) * Z2 a.succ i₂ i₃ (idx 2)) =
          ∑ b : Fin n₂, ∑ c : Fin n₃,
            Constr4W0 K fam a b c l₀ * Constr4W1 K fam a b c l₁ * Constr4W2 K fam a b c l₂ := by
        intro a
        rw [Fin.sum_univ_succ]
        have hz2 : (∑ i₃ : Fin (n₃ + 1),
            Z0 a.succ 0 i₃ (idx 0) * Z1 a.succ 0 i₃ (idx 1) * Z2 a.succ 0 i₃ (idx 2)) = 0 :=
          Finset.sum_eq_zero fun i₃ _ => by
            simp only [Z0, dite_eq_right hx, Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide,
              ↓reduceDIte, zero_mul]
        rw [hz2, zero_add]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fin.sum_univ_succ]
        have hz3 : Z0 a.succ b.succ 0 (idx 0) * Z1 a.succ b.succ 0 (idx 1) *
            Z2 a.succ b.succ 0 (idx 2) = 0 := by
          simp only [Z0, dite_eq_right hx, Fin.val_succ, show 1 ≤ b.val + 1 by omega,
            Fin.val_zero, show ¬ 1 ≤ (0 : Nat) by decide, ↓reduceDIte, zero_mul]
        rw [hz3, zero_add]
        refine Finset.sum_congr rfl fun c _ => by
          simp only [Z0, Z1, Z2, dite_eq_right hx, dite_eq_right hy, dite_eq_right hz,
            Fin.val_succ, show 1 ≤ a.val + 1 by omega, show 1 ≤ b.val + 1 by omega,
            show 1 ≤ c.val + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel, l₀, l₁, l₂]
      simp_rw [hinner1]
      have hprod : ∀ a b c,
          Constr4W0 K fam a b c l₀ * Constr4W1 K fam a b c l₁ * Constr4W2 K fam a b c l₂ =
          if (a, b, c) = fam.eJ l₀ ∧ l₀ = l₁ ∧ l₁ = l₂ then Polynomial.X ^ 3 else 0 := by
        intro a b c
        unfold Constr4W0 Constr4W1 Constr4W2
        by_cases hJ : (a, b, c) = fam.eJ l₀
        · rw [hJ]
          by_cases hl : l₀ = l₁ ∧ l₁ = l₂
          · rcases hl with ⟨hl1, hl2⟩
            rw [← hl2, ← hl1]
            simp [fam_ne_01, fam_ne_02, fam_ne_03]; ring
          · by_cases e1 : l₀ = l₁
            · have e2 : l₁ ≠ l₂ := fun e2 => hl ⟨e1, e2⟩
              simp [fam_ne_01, fam_ne_02, fam_ne_03, (fam_inj_J fam).eq_iff, e1, e2]
            · simp [fam_ne_01, fam_ne_02, fam_ne_03, (fam_inj_J fam).eq_iff, e1]
        · by_cases hK2 : (a, b, c) = fam.eK2 l₀
          · rw [hK2]; simp [fam_ne_20, fam_ne_21, fam_ne_23]
          · by_cases hK3 : (a, b, c) = fam.eK3 l₀
            · rw [hK3]; simp [fam_ne_30, fam_ne_31, fam_ne_32]
            · simp [hJ, hK2, hK3]
      simp_rw [hprod]
      have hl_iff : (l₀ = l₁ ∧ l₁ = l₂) ↔
          ((fidx 0).val - (n₁ + 1) = (fidx 1).val - (n₂ + 1) ∧
            (fidx 1).val - (n₂ + 1) = (fidx 2).val - (n₃ + 1)) := by
        have f0 : fidx 0 = idx 0 := rfl
        have f1 : fidx 1 = idx 1 := rfl
        have f2 : fidx 2 = idx 2 := rfl
        simp [l₀, l₁, l₂, Fin.ext_iff, f0, f1, f2]
      by_cases hl : l₀ = l₁ ∧ l₁ = l₂
      · have hsum : (∑ a : Fin n₁, ∑ b : Fin n₂, ∑ c : Fin n₃,
            if (a, b, c) = fam.eJ l₀ ∧ l₀ = l₁ ∧ l₁ = l₂ then (Polynomial.X : Polynomial K) ^ 3
            else 0) = Polynomial.X ^ 3 := by
          have heq : ∀ a b c, ((a, b, c) = fam.eJ l₀ ∧ l₀ = l₁ ∧ l₁ = l₂) ↔
              (a = (fam.eJ l₀).1 ∧ b = (fam.eJ l₀).2.1 ∧ c = (fam.eJ l₀).2.2) := fun a b c => by
            simp [hl, Prod.ext_iff]
          simp_rw [heq]; simp [ite_and]
        rw [hsum]; simp only [hl_iff.mp hl, and_self, ↓reduceIte, map_one, mul_one]
      · have hsum : (∑ a : Fin n₁, ∑ b : Fin n₂, ∑ c : Fin n₃,
            if (a, b, c) = fam.eJ l₀ ∧ l₀ = l₁ ∧ l₁ = l₂ then (Polynomial.X : Polynomial K) ^ 3
            else 0) = 0 := by simp [hl]
        rw [hsum]; simp only [mt hl_iff.mpr hl, ↓reduceIte, map_zero, mul_zero]

/-- **Repaired Theorem 3.5 (Construction 4 — Exact Order-4 Border Rank & Strict Subadditivity):**
For every `n₁, n₂, n₃` and `1 ≤ M` admitting a `CombIndepFamily n₁ n₂ n₃ M`, over every field `K`:
- `curveBorderRankK T₁ = (n₁ + 1) * (n₂ + 1) * (n₃ + 1)`,
- `curveBorderRankK T₂ = M`,
- `curveBorderRankK (T₁ ⊕ T₂) = (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1`,
giving strict subadditivity whenever `2 ≤ M` (e.g., all even `n₁, n₂, n₃ ≥ 2`). -/
theorem cgz20_thm35_repaired {K : Type*} [Field K] {n₁ n₂ n₃ M : Nat}
    (hM : 1 ≤ M) (fam : CombIndepFamily n₁ n₂ n₃ M) :
    curveBorderRankK (constr4T1 K n₁ n₂ n₃) = (n₁ + 1) * (n₂ + 1) * (n₃ + 1) ∧
    curveBorderRankK (constr4T2 K M) = M ∧
    curveBorderRankK (directSum (constr4T1 K n₁ n₂ n₃) (constr4T2 K M)) =
      (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1 ∧
    (2 ≤ M → curveBorderRankK (directSum (constr4T1 K n₁ n₂ n₃) (constr4T2 K M)) <
      curveBorderRankK (constr4T1 K n₁ n₂ n₃) + curveBorderRankK (constr4T2 K M)) := by
  have h1 : curveBorderRankK (constr4T1 K n₁ n₂ n₃) = (n₁ + 1) * (n₂ + 1) * (n₃ + 1) := by
    rw [constr4T1, spiderTensor_curveBorderRankK_eq, Fin.prod_univ_three]; rfl
  have h2 : curveBorderRankK (constr4T2 K M) = M := unit3In4Tensor_curveBorderRankK_eq M
  have hds : curveBorderRankK (directSum (constr4T1 K n₁ n₂ n₃) (constr4T2 K M)) =
      (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1 := by
    apply le_antisymm
    · exact curveBorderRankK_le_of_hasCurveBorderRankKLe
        (constr4_directSum_hasCurveBorderRankKLe fam)
    · have hprod : (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) =
          (n₁ + 1) * (n₂ + 1) * (n₃ + 1) := by simp [Fin.prod_univ_three]
      rw [← hprod]
      have hMpos : 0 < M := by omega
      refine spider_directSum_lastDimOne_le_curveBorderRankK (by decide : 1 ≤ 3)
        (constr4T2 K M) rfl
        (fun m => ⟨0, by fin_cases m <;> simp [hMpos]⟩) ?_
      simp [constr4T2, unit3In4Tensor]
  refine ⟨h1, h2, hds, fun hM2 => ?_⟩
  rw [h1, h2, hds]; omega

/-- **Boundary Witness (`Theorem 3.5`, `M = 0` Guard):**
At `n₁ = n₂ = n₃ = 1`, `4 * M ≤ 1` forces `M = 0`, where `T₂` is identically zero on `![0, 0, 0, 1]`
and `curveBorderRankK (T₁ ⊕ T₂) = (1 + 1) * (1 + 1) * (1 + 1) = 8 ≠ 9`, certifying why Theorem 3.5
requires `1 ≤ M`. -/
theorem cgz20_e4_M0_boundary_fails (K : Type*) [Field K] :
    (∀ M, Nonempty (CombIndepFamily 1 1 1 M) → M = 0) ∧
    curveBorderRankK (directSum (constr4T1 K 1 1 1) (constr4T2 K 0)) = 8 := by
  refine ⟨fun M ⟨fam⟩ => by have := combIndep_card_le fam; omega, ?_⟩
  apply le_antisymm
  · have hdeg : CurveDegeneratesTo (directSum (constr4T1 K 1 1 1) (constr4T2 K 0))
        (constr4T1 K 1 1 1) := by
      have h0 : (constr4T2 K 0) = 0 := funext fun idx => Fin.elim0 (idx 0)
      refine ⟨0, fun m => Matrix.of fun i j =>
        if i.val = j.val then 1 else 0, 0, fun idx => ?_⟩
      simp only [pow_zero, one_mul, Pi.zero_apply, mul_zero, add_zero]
      have hlt0 : (idx 0).val < 2 := by have := (idx 0).isLt; simpa [directSumDims] using this
      have hlt1 : (idx 1).val < 2 := by have := (idx 1).isLt; simpa [directSumDims] using this
      have hlt2 : (idx 2).val < 2 := by have := (idx 2).isLt; simpa [directSumDims] using this
      by_cases hlt3 : (idx 3).val < 8
      · have hall : ∀ m : Fin 4, (idx m).val < spiderDims ![2, 2, 2] m := by
          intro m; fin_cases m
          · exact hlt0
          · exact hlt1
          · exact hlt2
          · exact hlt3
        rw [directSum, dite_eq_left hall]
        let j₀ : MultiIdx (spiderDims ![2, 2, 2]) := fun m => ⟨(idx m).val, hall m⟩
        rw [Finset.sum_eq_single j₀]
        · have hp : (∏ m : Fin 4, (if (idx m).val = (j₀ m).val then (1 : Polynomial K) else 0)) = 1 :=
            Finset.prod_eq_one fun m _ => by simp [j₀]
          change (∏ m : Fin 4, (if (idx m).val = (j₀ m).val then (1 : Polynomial K) else 0)) *
            Polynomial.C (constr4T1 K 1 1 1 j₀) = Polynomial.C (constr4T1 K 1 1 1 j₀)
          rw [hp, one_mul]
        · intro j _ hne
          have hex : ∃ m : Fin 4, (idx m).val ≠ (j m).val := by
            by_contra hall'; push Not at hall'
            exact hne (funext fun m => Fin.ext (hall' m).symm)
          rcases hex with ⟨m, hm⟩
          have hz : (∏ m' : Fin 4, (if (idx m').val = (j m').val then (1 : Polynomial K) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have nh1 : ¬ ∀ m : Fin 4, (idx m).val < spiderDims ![2, 2, 2] m := fun h => hlt3 (h 3)
        have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, 2] m ≤ (idx m).val := fun h => by
          have := h 0; change 2 ≤ (idx 0).val at this; omega
        rw [directSum, dite_eq_right nh1, dite_eq_right nh2, map_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hz : (∏ m : Fin 4, (if (idx m).val = (j m).val then (1 : Polynomial K) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) (by
            have hj := (j 3).isLt
            change (j 3).val < spiderDims ![2, 2, 2] (Fin.last 3) at hj
            rw [spiderDims3_last] at hj
            have hne : (idx 3).val ≠ (j 3).val := by omega
            simp [hne])
        simp [hz]
    have hle := curveBorderRankK_le_of_degeneratesTo hdeg
    have h1 : curveBorderRankK (constr4T1 K 1 1 1) = 8 := by
      rw [constr4T1, spiderTensor_curveBorderRankK_eq, Fin.prod_univ_three]; decide
    omega
  · have hle := curveBorderRankK_le_of_degeneratesTo
      (degeneratesTo_directSum_left (constr4T1 K 1 1 1) (constr4T2 K 0))
    have h1 : curveBorderRankK (constr4T1 K 1 1 1) = 8 := by
      rw [constr4T1, spiderTensor_curveBorderRankK_eq, Fin.prod_univ_three]; decide
    omega

/-! ## Section 3: Asymptotic Exponent Bounds for `EMaMu`, `multiEMaMu`, & `Dome` (Paper §4) -/

/-- **Extended Matrix Multiplication Tensor `EMaMu(n₁, n₂, n₃; n₄)` (Paper §4.1):**
Order-4 tensor realized as the Kronecker product `spiderTensor ![n₁, n₂, n₄] ⊠ matrixMode01(n₃)`. -/
noncomputable def emamuTensor (K : Type*) [CommRing K] (n₁ n₂ n₃ n₄ : Nat) :
    OrderKTensor K (kronDims (spiderDims ![n₁, n₂, n₄]) (matrixMode01Dims 4 n₃)) :=
  kronTensor (spiderTensor K ![n₁, n₂, n₄]) (matrixMode01Tensor K 4 n₃ (by decide))

/-- Trivial upper bound on `emamuTensor` (`Eq. (1)`): `asympBorderRank ≤ n₁ * n₂ * n₃ * n₄`. -/
theorem emamuTensor_trivial_asymp_le {K : Type*} [Field K] (n₁ n₂ n₃ n₄ : Nat) :
    asympBorderRank (emamuTensor K n₁ n₂ n₃ n₄) ≤ ((n₁ * n₂ * n₃ * n₄ : Nat) : ℝ) := by
  have h1 : curveBorderRankK (emamuTensor K n₁ n₂ n₃ n₄) ≤ n₁ * n₂ * n₃ * n₄ := by
    calc curveBorderRankK (emamuTensor K n₁ n₂ n₃ n₄)
        ≤ curveBorderRankK (spiderTensor K ![n₁, n₂, n₄]) *
            curveBorderRankK (matrixMode01Tensor K 4 n₃ (by decide)) := curveBorderRankK_kron_le _ _
      _ = (n₁ * n₂ * n₄) * n₃ := by
            rw [spiderTensor_curveBorderRankK_eq, Fin.prod_univ_three,
              matrixMode01Tensor_curveBorderRankK_eq (by decide)]
            rfl
      _ = n₁ * n₂ * n₃ * n₄ := by ring
  exact (asympBorderRank_le_curveBorderRankK _).trans (by exact_mod_cast h1)

/-- Graph-tensor realization of `EMaMu(n₁, n₂, n₃; n₄)` (Paper §4.1): `emamuTensor` degenerates
to the 4-edge graph tensor `[({0, 3}, n₁), ({1, 3}, n₂), ({0, 1}, n₃), ({2, 3}, n₄)]`. -/
theorem emamuTensor_le_graphTensor {K : Type*} [CommRing K] (n₁ n₂ n₃ n₄ : Nat) :
    CurveDegeneratesTo (emamuTensor K n₁ n₂ n₃ n₄)
      (graphTensor K
        [({0, 3}, n₁), ({1, 3}, n₂), ({0, 1}, n₃), ({2, 3}, n₄)]) := by
  have hspider : CurveDegeneratesTo (spiderTensor K ![n₁, n₂, n₄])
      (graphTensor K [({0, 3}, n₁), ({1, 3}, n₂), ({2, 3}, n₄)]) := by
    let edges : List (Finset (Fin 4) × Nat) := [({0, 3}, n₁), ({1, 3}, n₂), ({2, 3}, n₄)]
    have h0 : spiderDims ![n₁, n₂, n₄] 0 = graphDims edges 0 := by
      simp [edges, graphDims, edgeUnitDims, kronDims]
    have h1 : spiderDims ![n₁, n₂, n₄] 1 = graphDims edges 1 := by
      simp [edges, graphDims, edgeUnitDims, kronDims]
    have h2 : spiderDims ![n₁, n₂, n₄] 2 = graphDims edges 2 := by
      simp [edges, graphDims, edgeUnitDims, kronDims]
    have h3 : graphDims edges 3 = n₁ * (n₂ * (n₄ * 1)) := by
      simp [edges, graphDims, edgeUnitDims, kronDims]
    let f3 : Fin (spiderDims ![n₁, n₂, n₄] 3) → Fin (graphDims edges 3) := fun x =>
      let u := (spiderCenterEquiv ![n₁, n₂, n₄]).symm (Fin.cast Fin.lastCases_last x)
      Fin.cast h3.symm (pairIdx (u 0) (pairIdx (u 1) (pairIdx (u 2) (0 : Fin 1))))
    let fmap : ∀ m : Fin 4, Fin (spiderDims ![n₁, n₂, n₄] m) → Fin (graphDims edges m) := fun m =>
      match m with
      | ⟨0, _⟩ => Fin.cast h0
      | ⟨1, _⟩ => Fin.cast h1
      | ⟨2, _⟩ => Fin.cast h2
      | ⟨3, _⟩ => f3
    refine curveDegeneratesTo_of_coordMap fmap fun idx => ?_
    simp only [spiderTensor, graphTensor, kronTensor, edgeUnitTensor]
    set uLast := (spiderCenterEquiv ![n₁, n₂, n₄]).symm (Fin.cast Fin.lastCases_last (idx (Fin.last 3)))
    have hcast_eq : ∀ {a b a' b' : Nat} (ha : a = a') (hb : b = b') (h : a * b = a' * b')
        (p : Fin a) (q : Fin b),
        (fstIdx (Fin.cast h (pairIdx p q) : Fin (a' * b'))).val = p.val ∧
        (sndIdx (Fin.cast h (pairIdx p q) : Fin (a' * b'))).val = q.val := by
      intro a b a' b' ha hb h p q; subst ha hb; simp [fstIdx_pairIdx, sndIdx_pairIdx]
    have hf3_0 : (fstIdx (f3 (idx 3))).val = (uLast 0).val :=
      (hcast_eq (by simp [edgeUnitDims]) (by simp [graphDims, edgeUnitDims, kronDims])
        h3.symm (uLast 0) (pairIdx (uLast 1) (pairIdx (uLast 2) (0 : Fin 1)))).1
    have hval1 : (sndIdx (f3 (idx 3))).val = (pairIdx (uLast 1) (pairIdx (uLast 2) (0 : Fin 1))).val :=
      (hcast_eq (by simp [edgeUnitDims]) (by simp [graphDims, edgeUnitDims, kronDims])
        h3.symm (uLast 0) (pairIdx (uLast 1) (pairIdx (uLast 2) (0 : Fin 1)))).2
    have hdim1 : graphDims [((({2, 3} : Finset (Fin 4))), n₄)] 3 = n₄ * 1 := by
      simp [graphDims, edgeUnitDims, kronDims]
    have hf3_1 : (fstIdx (sndIdx (f3 (idx 3)))).val = (uLast 1).val := by
      change (sndIdx (f3 (idx 3))).val / graphDims [((({2, 3} : Finset (Fin 4))), n₄)] 3 = (uLast 1).val
      rw [hval1, hdim1]
      exact congrArg Fin.val (fstIdx_pairIdx (uLast 1) (pairIdx (uLast 2) (0 : Fin 1)))
    have hf3_2 : (fstIdx (sndIdx (sndIdx (f3 (idx 3))))).val = (uLast 2).val := by
      have hval2 : (sndIdx (sndIdx (f3 (idx 3)))).val = (pairIdx (uLast 2) (0 : Fin 1)).val := by
        change (sndIdx (f3 (idx 3))).val % graphDims [((({2, 3} : Finset (Fin 4))), n₄)] 3 = _
        rw [hval1, hdim1]
        exact congrArg Fin.val (sndIdx_pairIdx (uLast 1) (pairIdx (uLast 2) (0 : Fin 1)))
      change (sndIdx (sndIdx (f3 (idx 3)))).val / 1 = (uLast 2).val
      rw [hval2]
      exact congrArg Fin.val (fstIdx_pairIdx (uLast 2) (0 : Fin 1))
    have h0_fst : (fstIdx (fmap 0 (idx 0))).val = (idx 0).val := by
      simp [fmap, fstIdx, edges, graphDims, edgeUnitDims, kronDims]; rfl
    have h1_fst : (fstIdx (sndIdx (fmap 1 (idx 1)))).val = (idx 1).val := by
      simp [fmap, fstIdx, sndIdx, edges, graphDims, edgeUnitDims, kronDims]
      exact Nat.mod_eq_of_lt (idx 1).isLt
    have h2_fst : (fstIdx (sndIdx (sndIdx (fmap 2 (idx 2))))).val = (idx 2).val := by
      simp [fmap, fstIdx, sndIdx, edges, graphDims, edgeUnitDims, kronDims]
      exact Nat.mod_eq_of_lt (idx 2).isLt
    have heq0 : (∃ j : Fin n₁, ∀ m ∈ ({0, 3} : Finset (Fin 4)),
        (fstIdx (fmap m (idx m))).val = j.val) ↔ (idx 0).val = (uLast 0).val := by
      constructor
      · rintro ⟨j, hj⟩
        have a := hj 0 (by decide); have b := hj 3 (by decide)
        rw [h0_fst] at a; rw [show fmap 3 (idx 3) = f3 (idx 3) from rfl, hf3_0] at b
        exact a.trans b.symm
      · intro h
        refine ⟨uLast 0, fun m hm => ?_⟩
        fin_cases m <;> simp_all [fmap]
    have heq1 : (∃ j : Fin n₂, ∀ m ∈ ({1, 3} : Finset (Fin 4)),
        (fstIdx (sndIdx (fmap m (idx m)))).val = j.val) ↔ (idx 1).val = (uLast 1).val := by
      constructor
      · rintro ⟨j, hj⟩
        have a := hj 1 (by decide); have b := hj 3 (by decide)
        rw [h1_fst] at a; rw [show fmap 3 (idx 3) = f3 (idx 3) from rfl, hf3_1] at b
        exact a.trans b.symm
      · intro h
        refine ⟨uLast 1, fun m hm => ?_⟩
        fin_cases m <;> simp_all [fmap]
    have heq2 : (∃ j : Fin n₄, ∀ m ∈ ({2, 3} : Finset (Fin 4)),
        (fstIdx (sndIdx (sndIdx (fmap m (idx m))))).val = j.val) ↔ (idx 2).val = (uLast 2).val := by
      constructor
      · rintro ⟨j, hj⟩
        have a := hj 2 (by decide); have b := hj 3 (by decide)
        rw [h2_fst] at a; rw [show fmap 3 (idx 3) = f3 (idx 3) from rfl, hf3_2] at b
        exact a.trans b.symm
      · intro h
        refine ⟨uLast 2, fun m hm => ?_⟩
        fin_cases m <;> simp_all [fmap]
    have hsp : (spiderCenterEquiv ![n₁, n₂, n₄]
        (fun i : Fin 3 => Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)) =
        Fin.cast Fin.lastCases_last (idx (Fin.last 3))) ↔
        ((idx 0).val = (uLast 0).val ∧ (idx 1).val = (uLast 1).val ∧ (idx 2).val = (uLast 2).val) := by
      rw [← (spiderCenterEquiv ![n₁, n₂, n₄]).eq_symm_apply]
      constructor
      · intro h
        exact ⟨congrArg (fun f => (f 0).val) h, congrArg (fun f => (f 1).val) h,
          congrArg (fun f => (f 2).val) h⟩
      · rintro ⟨e0, e1, e2⟩
        funext i; fin_cases i
        · ext; exact e0
        · ext; exact e1
        · ext; exact e2
    have he0 : (if ∃ j : Fin n₁, ∀ m ∈ ({0, 3} : Finset (Fin 4)),
        (fstIdx (fmap m (idx m))).val = j.val then (1 : K) else 0) =
        if (idx 0).val = (uLast 0).val then 1 else 0 := by simp only [heq0]
    have he1 : (if ∃ j : Fin n₂, ∀ m ∈ ({1, 3} : Finset (Fin 4)),
        (fstIdx (sndIdx (fmap m (idx m)))).val = j.val then (1 : K) else 0) =
        if (idx 1).val = (uLast 1).val then 1 else 0 := by simp only [heq1]
    have he2 : (if ∃ j : Fin n₄, ∀ m ∈ ({2, 3} : Finset (Fin 4)),
        (fstIdx (sndIdx (sndIdx (fmap m (idx m))))).val = j.val then (1 : K) else 0) =
        if (idx 2).val = (uLast 2).val then 1 else 0 := by simp only [heq2]
    have hlhs : (if spiderCenterEquiv ![n₁, n₂, n₄]
        (fun i : Fin 3 => Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)) =
        Fin.cast Fin.lastCases_last (idx (Fin.last 3)) then (1 : K) else 0) =
        if (idx 0).val = (uLast 0).val ∧ (idx 1).val = (uLast 1).val ∧ (idx 2).val = (uLast 2).val
        then 1 else 0 := by simp only [hsp]
    change (if spiderCenterEquiv ![n₁, n₂, n₄]
        (fun i : Fin 3 => Fin.cast (Fin.lastCases_castSucc i) (idx i.castSucc)) =
        Fin.cast Fin.lastCases_last (idx (Fin.last 3)) then (1 : K) else 0) =
      (if ∃ j : Fin n₁, ∀ m ∈ ({0, 3} : Finset (Fin 4)),
        (fstIdx (fmap m (idx m))).val = j.val then (1 : K) else 0) *
      ((if ∃ j : Fin n₂, ∀ m ∈ ({1, 3} : Finset (Fin 4)),
        (fstIdx (sndIdx (fmap m (idx m)))).val = j.val then (1 : K) else 0) *
      ((if ∃ j : Fin n₄, ∀ m ∈ ({2, 3} : Finset (Fin 4)),
        (fstIdx (sndIdx (sndIdx (fmap m (idx m))))).val = j.val then (1 : K) else 0) * 1))
    rw [hlhs, he0, he1, he2]
    by_cases e0 : (idx 0).val = (uLast 0).val <;>
      by_cases e1 : (idx 1).val = (uLast 1).val <;>
      by_cases e2 : (idx 2).val = (uLast 2).val <;>
      simp [e0, e1, e2]
  have hmat : CurveDegeneratesTo (matrixMode01Tensor K 4 n₃ (by decide))
      (edgeUnitTensor K ({0, 1} : Finset (Fin 4)) n₃) := by
    have hdim : ∀ m : Fin 4, matrixMode01Dims 4 n₃ m = edgeUnitDims ({0, 1} : Finset (Fin 4)) n₃ m := by
      intro m; fin_cases m <;> simp [matrixMode01Dims, edgeUnitDims]
    refine curveDegeneratesTo_of_coordMap (fun m x => Fin.cast (hdim m) x) fun idx => ?_
    simp only [matrixMode01Tensor, edgeUnitTensor, Fin.val_cast]
    have hiff : ((idx ⟨0, by decide⟩).val = (idx ⟨1, by decide⟩).val) ↔
        ∃ j : Fin n₃, ∀ m ∈ ({0, 1} : Finset (Fin 4)), (idx m).val = j.val := by
      constructor
      · intro h
        refine ⟨⟨(idx 0).val, by simpa [matrixMode01Dims] using (idx 0).isLt⟩, fun m hm => ?_⟩
        fin_cases m <;> simp_all
      · rintro ⟨j, hj⟩; exact (hj 0 (by decide)).trans (hj 1 (by decide)).symm
    by_cases h : (idx ⟨0, by decide⟩).val = (idx ⟨1, by decide⟩).val
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  -- Rearrange [({0,3},n₁), ({1,3},n₂), ({2,3},n₄)] ⊠ ({0,1},n₃) into [({0,3},n₁), ({1,3},n₂), ({0,1},n₃), ({2,3},n₄)]
  have hreord : CurveDegeneratesTo
      (kronTensor (graphTensor K [({0, 3}, n₁), ({1, 3}, n₂), ({2, 3}, n₄)])
        (edgeUnitTensor K ({0, 1} : Finset (Fin 4)) n₃))
      (graphTensor K [({0, 3}, n₁), ({1, 3}, n₂), ({0, 1}, n₃), ({2, 3}, n₄)]) := by
    dsimp only [graphTensor]
    refine curveDegeneratesTo_trans (kron_assoc_degen _ _ _) ?_
    refine curveDegeneratesTo_kron (curveDegeneratesTo_refl _) ?_
    refine curveDegeneratesTo_trans (kron_assoc_degen _ _ _) ?_
    refine curveDegeneratesTo_kron (curveDegeneratesTo_refl _) ?_
    exact kron_comm_degen _ _
  exact curveDegeneratesTo_trans (curveDegeneratesTo_kron hspider hmat) hreord

/-- **Repaired Theorem 4.1 (`EMaMu` Asymptotic Border-Rank & Exponent Bound):**
For every `2 ≤ a`, `0 < K' < N`, over every field `K` with `(2 * (a : K)) ≠ 0`, setting
`T := emamuTensor K (2 ^ K') (2 ^ K') (a ^ (N - K')) ((a + 2) ^ K')` and `r := 4 * (a + 2) + 1`:
1. `asympBorderRank T ≤ (r / 2 ^ binaryEntropy (K' / N)) ^ N`, and
2. `0 < asympBorderRank T → tensorExponent T ≤ N * (Real.logb 2 r - binaryEntropy (K' / N))`.
(Repairs the printed `a ≥ 0` typo to `2 ≤ a` and the `T₂(a + 2)` typo in the proof to `T₂(a)`.) -/
theorem cgz20_thm41_emamu {K : Type*} [Field K] {a N K' : Nat}
    (ha : 2 ≤ a) (h2a : (2 * (a : K)) ≠ 0) (hK' : 0 < K') (hK'N : K' < N) :
    let T := emamuTensor K (2 ^ K') (2 ^ K') (a ^ (N - K')) ((a + 2) ^ K')
    let r := 4 * (a + 2) + 1
    asympBorderRank T ≤
      ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N ∧
    (0 < asympBorderRank T →
      tensorExponent T ≤ (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ)))) := by
  intro T r
  have hsp : CurveDegeneratesTo (spiderTensor K ![2 ^ K', 2 ^ K', (a + 2) ^ K'])
      (kronPow (constr2T1 K a) K') := by
    have hfun : (![2 ^ K', 2 ^ K', (a + 2) ^ K'] : Fin 3 → Nat) =
        fun i => (![2, 2, a + 2] : Fin 3 → Nat) i ^ K' := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact spiderTensor_kronPow_degen ![2, 2, a + 2] K'
  have hdeg : CurveDegeneratesTo T
      (kronTensor (kronPow (constr2T1 K a) K') (kronPow (constr2T2 K a) (N - K'))) :=
    curveDegeneratesTo_kron hsp (matrixMode01Tensor_kronPow_degen (by decide) a (N - K'))
  have h1 : asympBorderRank T ≤
      ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N :=
    (asympBorderRank_le_of_degeneratesTo hdeg).trans
      (cgz20_prop26_exact_asymp (by decide : 2 ≤ 4) (constr2T1 K a) (constr2T2 K a)
        hK' hK'N (constr2_directSum_hasCurveBorderRankKLe ha h2a))
  refine ⟨h1, fun hpos => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by dsimp [r]; omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ)) := by positivity
  calc tensorExponent T
      ≤ Real.logb 2 (((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h1
    _ = (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ))) := by
        rw [Real.logb_pow, Real.logb_div (ne_of_gt hr_pos) (ne_of_gt h2pos),
          Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Exact Strict-Below-Trivial Witness for Theorem 4.1 (`EMaMu`):**
At `a = 10, N = 10, K' = 8` over any field `K` with `(20 : K) ≠ 0`, `49^10 < C(10, 8) * 2^16 *
10^2 * 12^8`, certifying that Theorem 4.1 strictly beats the trivial upper bound
`n₁ * n₂ * n₃ * n₄`. -/
theorem cgz20_thm41_strict_witness_a10 {K : Type*} [Field K] (h20 : (2 * (10 : K)) ≠ 0) :
    asympBorderRank (emamuTensor K (2 ^ 8) (2 ^ 8) (10 ^ 2) (12 ^ 8)) <
      (((2 ^ 8) * (2 ^ 8) * (10 ^ 2) * (12 ^ 8) : Nat) : ℝ) := by
  have hsp : CurveDegeneratesTo (spiderTensor K ![2 ^ 8, 2 ^ 8, (10 + 2) ^ 8])
      (kronPow (constr2T1 K 10) 8) := by
    have hfun : (![2 ^ 8, 2 ^ 8, (10 + 2) ^ 8] : Fin 3 → Nat) =
        fun i => (![2, 2, 10 + 2] : Fin 3 → Nat) i ^ 8 := by funext i; fin_cases i <;> rfl
    rw [hfun]; exact spiderTensor_kronPow_degen ![2, 2, 10 + 2] 8
  have hdeg : CurveDegeneratesTo (emamuTensor K (2 ^ 8) (2 ^ 8) (10 ^ 2) (12 ^ 8))
      (kronTensor (kronPow (constr2T1 K 10) 8) (kronPow (constr2T2 K 10) (10 - 8))) :=
    curveDegeneratesTo_kron hsp (matrixMode01Tensor_kronPow_degen (by decide) 10 2)
  have hle := (asympBorderRank_le_of_degeneratesTo hdeg).trans
    (cgz20_prop26_choose_asymp (by decide : 2 ≤ 4) (constr2T1 K 10) (constr2T2 K 10)
      (by decide : 8 ≤ 10) (constr2_directSum_hasCurveBorderRankKLe (by decide) h20))
  have hch : Nat.choose 10 8 = 45 := by decide
  have hint : (4 * (10 + 2) + 1) ^ 10 < 45 * ((2 ^ 8) * (2 ^ 8) * (10 ^ 2) * (12 ^ 8)) := by decide
  have hlt : (((4 * (10 + 2) + 1) ^ 10 : Nat) : ℝ) / (45 : ℝ) <
      (((2 ^ 8) * (2 ^ 8) * (10 ^ 2) * (12 ^ 8) : Nat) : ℝ) := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 45)]
    have hR : (((4 * (10 + 2) + 1) ^ 10 : Nat) : ℝ) <
        ((45 * ((2 ^ 8) * (2 ^ 8) * (10 ^ 2) * (12 ^ 8)) : Nat) : ℝ) := by exact_mod_cast hint
    push_cast at hR ⊢; linarith
  rw [hch] at hle
  exact lt_of_le_of_lt (by simpa using hle) hlt

/-- **Multi-Extended Matrix Multiplication Tensor `multiEMaMu(d; n, N)` (Paper §4.2):**
Order-`(d + 1)` tensor realized as `constr3T1 K d n ⊠ constr3T2 K d N`. -/
noncomputable def multiEmamuTensor (K : Type*) [CommRing K] (d n N : Nat) (hd : 1 ≤ d) :
    OrderKTensor K (kronDims (spiderDims (fun _ : Fin d => n)) (matrixMode01Dims (d + 1) N)) :=
  kronTensor (constr3T1 K d n) (constr3T2 K d N hd)

/-- Trivial upper bound on `multiEmamuTensor` (`Eq. (1)`): `asympBorderRank ≤ n ^ d * N`. -/
theorem multiEmamuTensor_trivial_asymp_le {K : Type*} [Field K] {d : Nat} (hd : 1 ≤ d) (n N : Nat) :
    asympBorderRank (multiEmamuTensor K d n N hd) ≤ ((n ^ d * N : Nat) : ℝ) := by
  have h1 : curveBorderRankK (multiEmamuTensor K d n N hd) ≤ n ^ d * N := by
    calc curveBorderRankK (multiEmamuTensor K d n N hd)
        ≤ curveBorderRankK (constr3T1 K d n) * curveBorderRankK (constr3T2 K d N hd) :=
          curveBorderRankK_kron_le _ _
      _ = n ^ d * N := by rw [constr3T1_curveBorderRankK_eq, constr3T2_curveBorderRankK_eq]
  exact (asympBorderRank_le_curveBorderRankK _).trans (by exact_mod_cast h1)

/-- **Repaired Theorem 4.2 (`multiEMaMu` Asymptotic Border-Rank & Exponent Bound):**
For every `2 ≤ d`, `1 ≤ n`, `0 < K' < N`, over every field `K`, setting
`T := multiEmamuTensor K d (n ^ K') ((n ^ d) ^ (N - K'))` and `r := repairedThm33Bound d n`:
1. `asympBorderRank T ≤ (r / 2 ^ binaryEntropy (K' / N)) ^ N`, and
2. `0 < asympBorderRank T → tensorExponent T ≤ N * (Real.logb 2 r - binaryEntropy (K' / N))`.
(Uses the repaired Claim 4 bound `repairedThm33Bound d n` instead of the printed `C(d-3, k)` term.) -/
theorem cgz20_thm42_multiEmamu {K : Type*} [Field K] {d n N K' : Nat}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hK' : 0 < K') (hK'N : K' < N) :
    let T := multiEmamuTensor K d (n ^ K') ((n ^ d) ^ (N - K')) (by omega)
    let r := repairedThm33Bound d n
    asympBorderRank T ≤
      ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N ∧
    (0 < asympBorderRank T →
      tensorExponent T ≤ (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ)))) := by
  intro T r
  have hdeg : CurveDegeneratesTo T
      (kronTensor (kronPow (constr3T1 K d n) K')
        (kronPow (constr3T2 K d (n ^ d) (by omega)) (N - K'))) :=
    curveDegeneratesTo_kron (spiderTensor_kronPow_degen (fun _ : Fin d => n) K')
      (matrixMode01Tensor_kronPow_degen (by omega) (n ^ d) (N - K'))
  have h1 : asympBorderRank T ≤
      ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N :=
    (asympBorderRank_le_of_degeneratesTo hdeg).trans
      (cgz20_prop26_exact_asymp (by omega : 2 ≤ d + 1) (constr3T1 K d n)
        (constr3T2 K d (n ^ d) (by omega)) hK' hK'N
        (constr3_directSum_hasCurveBorderRankKLe hd hn))
  refine ⟨h1, fun hpos => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by dsimp [r, repairedThm33Bound]; omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ)) := by positivity
  calc tensorExponent T
      ≤ Real.logb 2 (((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h1
    _ = (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ))) := by
        rw [Real.logb_pow, Real.logb_div (ne_of_gt hr_pos) (ne_of_gt h2pos),
          Real.logb_rpow (by norm_num) (by norm_num)]

private lemma asympBorderRank_multiEmamu_congr {K : Type*} [Field K] {d n₁ n₂ m₁ m₂ : Nat}
    (hd : 1 ≤ d) (hn : n₁ = n₂) (hm : m₁ = m₂) :
    asympBorderRank (multiEmamuTensor K d n₁ m₁ hd) =
      asympBorderRank (multiEmamuTensor K d n₂ m₂ hd) := by
  subst hn hm; rfl

/-- **Paper §4.2 `p = 1 / 2` Specialization:**
At `N = 2, K' = 1` (`p = 1/2`, `binaryEntropy (1/2) = 1`),
`asympBorderRank (multiEmamuTensor K d n (n ^ d)) ≤ (repairedThm33Bound d n / 2) ^ 2`. -/
theorem cgz20_thm42_p_half {K : Type*} [Field K] {d n : Nat} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    asympBorderRank (multiEmamuTensor K d n (n ^ d) (by omega)) ≤
      ((repairedThm33Bound d n : ℝ) / 2) ^ 2 := by
  have h := (cgz20_thm42_multiEmamu (K := K) hd hn (N := 2) (K' := 1) (by decide) (by decide)).1
  have hent : binaryEntropy ((1 : ℝ) / (2 : ℝ)) = 1 := by
    unfold binaryEntropy
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, Real.logb_div (by norm_num) (by norm_num), Real.logb_one,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  rw [asympBorderRank_multiEmamu_congr (by omega) (pow_one n) (pow_one (n ^ d))] at h
  rw [show (1 : ℝ) / (2 : ℝ) = 2⁻¹ by norm_num] at hent
  simpa [hent, Real.rpow_one] using h

/-- **Paper §4.2 `p = d / (d + 1)` Specialization (Balanced `multiEMaMu(d; n^d, n^d)`):**
At `N = d + 1, K' = d`, `multiEmamuTensor K d (n ^ d) (n ^ d)` satisfies the exact Theorem 4.2
bound at `p = d / (d + 1)`. -/
theorem cgz20_thm42_p_balanced {K : Type*} [Field K] {d n : Nat} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    asympBorderRank (multiEmamuTensor K d (n ^ d) (n ^ d) (by omega)) ≤
      ((repairedThm33Bound d n : ℝ) /
        (2 : ℝ) ^ binaryEntropy ((d : ℝ) / ((d + 1 : Nat) : ℝ))) ^ (d + 1) := by
  have h := (cgz20_thm42_multiEmamu (K := K) hd hn (N := d + 1) (K' := d)
    (by omega) (Nat.lt_succ_self d)).1
  have hsub : (n ^ d) ^ (d + 1 - d) = n ^ d := by rw [show d + 1 - d = 1 by omega, pow_one]
  rw [asympBorderRank_multiEmamu_congr (by omega) rfl hsub] at h
  exact h

/-- **Exact Strict-Below-Trivial Witness for Repaired Theorem 4.2 (`multiEMaMu`):**
At `d = 4, n = 6, N = 8, K' = 4` (`repairedThm33Bound 4 6 = 2197`, `C(8, 4) = 70`),
`2197^8 < 70 * 6^32`, certifying over every field `K` that repaired Theorem 4.2 strictly beats the
trivial bound `(6^4)^4 * (6^4)^4 = 6^32`. -/
theorem cgz20_thm42_strict_witness_d4_n6 (K : Type*) [Field K] :
    repairedThm33Bound 4 6 = 2197 ∧
    asympBorderRank (multiEmamuTensor K 4 (6 ^ 4) ((6 ^ 4) ^ 4) (by decide)) <
      ((((6 ^ 4) ^ 4) * ((6 ^ 4) ^ 4) : Nat) : ℝ) := by
  refine ⟨by decide, ?_⟩
  have hdeg : CurveDegeneratesTo (multiEmamuTensor K 4 (6 ^ 4) ((6 ^ 4) ^ 4) (by decide))
      (kronTensor (kronPow (constr3T1 K 4 6) 4)
        (kronPow (constr3T2 K 4 (6 ^ 4) (by decide)) (8 - 4))) :=
    curveDegeneratesTo_kron (spiderTensor_kronPow_degen (fun _ : Fin 4 => 6) 4)
      (matrixMode01Tensor_kronPow_degen (by decide) (6 ^ 4) 4)
  have hle := (asympBorderRank_le_of_degeneratesTo hdeg).trans
    (cgz20_prop26_choose_asymp (by decide : 2 ≤ 5) (constr3T1 K 4 6)
      (constr3T2 K 4 (6 ^ 4) (by decide)) (by decide : 4 ≤ 8)
      (constr3_directSum_hasCurveBorderRankKLe (by decide) (by decide)))
  have hch : Nat.choose 8 4 = 70 := by decide
  have hr : repairedThm33Bound 4 6 = 2197 := by decide
  have hint : 2197 ^ 8 < 70 * (((6 ^ 4) ^ 4) * ((6 ^ 4) ^ 4)) := by decide
  have hlt : ((2197 ^ 8 : Nat) : ℝ) / (70 : ℝ) <
      ((((6 ^ 4) ^ 4) * ((6 ^ 4) ^ 4) : Nat) : ℝ) := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 70)]
    have hR : ((2197 ^ 8 : Nat) : ℝ) <
        ((70 * (((6 ^ 4) ^ 4) * ((6 ^ 4) ^ 4)) : Nat) : ℝ) := by exact_mod_cast hint
    push_cast at hR ⊢; linarith
  rw [hch, hr] at hle
  exact lt_of_le_of_lt (by simpa using hle) hlt

/-- **Dome Tensor `Dome(n₁, n₂, n₃; M)` (Paper §4.3):**
Order-4 tensor realized as the Kronecker product `spiderTensor ![n₁, n₂, n₃] ⊠ unit3In4Tensor M`. -/
noncomputable def domeTensor (K : Type*) [CommRing K] (n₁ n₂ n₃ M : Nat) :
    OrderKTensor K (kronDims (spiderDims ![n₁, n₂, n₃]) ![M, M, M, 1]) :=
  kronTensor (spiderTensor K ![n₁, n₂, n₃]) (unit3In4Tensor K M)

/-- Trivial upper bound on `domeTensor` (`Eq. (1)`): `asympBorderRank ≤ n₁ * n₂ * n₃ * M`. -/
theorem domeTensor_trivial_asymp_le {K : Type*} [Field K] (n₁ n₂ n₃ M : Nat) :
    asympBorderRank (domeTensor K n₁ n₂ n₃ M) ≤ ((n₁ * n₂ * n₃ * M : Nat) : ℝ) := by
  have h1 : curveBorderRankK (domeTensor K n₁ n₂ n₃ M) ≤ n₁ * n₂ * n₃ * M := by
    calc curveBorderRankK (domeTensor K n₁ n₂ n₃ M)
        ≤ curveBorderRankK (spiderTensor K ![n₁, n₂, n₃]) *
            curveBorderRankK (unit3In4Tensor K M) := curveBorderRankK_kron_le _ _
      _ = (n₁ * n₂ * n₃) * M := by
            rw [spiderTensor_curveBorderRankK_eq, Fin.prod_univ_three,
              unit3In4Tensor_curveBorderRankK_eq]
            rfl
  exact (asympBorderRank_le_curveBorderRankK _).trans (by exact_mod_cast h1)

/-- **Repaired Theorem 4.3 (`Dome` Asymptotic Border-Rank & Exponent Bound):**
For every even `2 ≤ n` (`n = 2 * m`, `1 ≤ m`), `M = n ^ 3 / 4 = 2 * m ^ 3`, and `0 < K' < N`, over
every field `K`, setting `T := domeTensor K ((n+1)^K') ((n+1)^K') ((n+1)^K') (M^(N-K'))` and
`r := (n + 1) ^ 3 + 1`:
1. `asympBorderRank T ≤ (r / 2 ^ binaryEntropy (K' / N)) ^ N`, and
2. `0 < asympBorderRank T → tensorExponent T ≤ N * (Real.logb 2 r - binaryEntropy (K' / N))`.
(Corrects the printed `⊕` typo in the proof of Theorem 4.3 to the Kronecker product `⊠`.) -/
theorem cgz20_thm43_dome {K : Type*} [Field K] {m N K' : Nat}
    (hm : 1 ≤ m) (hK' : 0 < K') (hK'N : K' < N) :
    let n := 2 * m
    let M := n ^ 3 / 4
    let T := domeTensor K ((n + 1) ^ K') ((n + 1) ^ K') ((n + 1) ^ K') (M ^ (N - K'))
    let r : Nat := (n + 1) ^ 3 + 1
    asympBorderRank T ≤
      ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N ∧
    (0 < asympBorderRank T →
      tensorExponent T ≤ (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ)))) := by
  intro n M T r
  have hM_eq : M = 2 * m * m * m := by
    have : n ^ 3 = 4 * (2 * m * m * m) := by dsimp [n]; ring
    dsimp [M]; rw [this]; omega
  have hfam : CombIndepFamily n n n M := hM_eq.symm ▸ octantCombIndepFamily m m m
  have hsp : CurveDegeneratesTo (spiderTensor K ![(n + 1) ^ K', (n + 1) ^ K', (n + 1) ^ K'])
      (kronPow (constr4T1 K n n n) K') := by
    have hfun : (![(n + 1) ^ K', (n + 1) ^ K', (n + 1) ^ K'] : Fin 3 → Nat) =
        fun i => (![n + 1, n + 1, n + 1] : Fin 3 → Nat) i ^ K' := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact spiderTensor_kronPow_degen ![n + 1, n + 1, n + 1] K'
  have hdeg : CurveDegeneratesTo T
      (kronTensor (kronPow (constr4T1 K n n n) K') (kronPow (constr4T2 K M) (N - K'))) :=
    curveDegeneratesTo_kron hsp (unit3In4Tensor_kronPow_degen M (N - K'))
  have hr_eq : (n + 1) * (n + 1) * (n + 1) + 1 = r := by dsimp [r]; ring
  have hds := constr4_directSum_hasCurveBorderRankKLe (K := K) hfam
  rw [hr_eq] at hds
  have h1 : asympBorderRank T ≤
      ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N :=
    (asympBorderRank_le_of_degeneratesTo hdeg).trans
      (cgz20_prop26_exact_asymp (by decide : 2 ≤ 4) (constr4T1 K n n n) (constr4T2 K M)
        hK' hK'N hds)
  refine ⟨h1, fun hpos => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by dsimp [r]; positivity)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ)) := by positivity
  calc tensorExponent T
      ≤ Real.logb 2 (((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h1
    _ = (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ))) := by
        rw [Real.logb_pow, Real.logb_div (ne_of_gt hr_pos) (ne_of_gt h2pos),
          Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Exact Strict-Below-Trivial Witness for Theorem 4.3 (`Dome`):**
At `n = 6` (`m = 3`, `M = 6^3 / 4 = 54`), `N = 8, K' = 7` (`r = 7^3 + 1 = 344`, `C(8, 7) = 8`),
`344^8 < 8 * (7^7)^3 * 54`, certifying over every field `K` that Theorem 4.3 strictly beats the
trivial upper bound `(7^7)^3 * 54`. -/
theorem cgz20_thm43_strict_witness_n6 (K : Type*) [Field K] :
    asympBorderRank (domeTensor K (7 ^ 7) (7 ^ 7) (7 ^ 7) 54) <
      (((7 ^ 7) * (7 ^ 7) * (7 ^ 7) * 54 : Nat) : ℝ) := by
  have hfam : CombIndepFamily 6 6 6 54 := octantCombIndepFamily 3 3 3
  have hsp : CurveDegeneratesTo (spiderTensor K ![7 ^ 7, 7 ^ 7, 7 ^ 7])
      (kronPow (constr4T1 K 6 6 6) 7) := by
    have hfun : (![7 ^ 7, 7 ^ 7, 7 ^ 7] : Fin 3 → Nat) =
        fun i => (![7, 7, 7] : Fin 3 → Nat) i ^ 7 := by funext i; fin_cases i <;> rfl
    rw [hfun]; exact spiderTensor_kronPow_degen ![7, 7, 7] 7
  have hdeg : CurveDegeneratesTo (domeTensor K (7 ^ 7) (7 ^ 7) (7 ^ 7) 54)
      (kronTensor (kronPow (constr4T1 K 6 6 6) 7) (kronPow (constr4T2 K 54) (8 - 7))) :=
    curveDegeneratesTo_kron hsp (unit3In4Tensor_kronPow_degen 54 1)
  have hle := (asympBorderRank_le_of_degeneratesTo hdeg).trans
    (cgz20_prop26_choose_asymp (by decide : 2 ≤ 4) (constr4T1 K 6 6 6) (constr4T2 K 54)
      (by decide : 7 ≤ 8) (constr4_directSum_hasCurveBorderRankKLe hfam))
  have hch : Nat.choose 8 7 = 8 := by decide
  have hint : ((6 + 1) * (6 + 1) * (6 + 1) + 1) ^ 8 <
      8 * ((7 ^ 7) * (7 ^ 7) * (7 ^ 7) * 54) := by decide
  have hlt : ((((6 + 1) * (6 + 1) * (6 + 1) + 1) ^ 8 : Nat) : ℝ) / (8 : ℝ) <
      (((7 ^ 7) * (7 ^ 7) * (7 ^ 7) * 54 : Nat) : ℝ) := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have hR : ((((6 + 1) * (6 + 1) * (6 + 1) + 1) ^ 8 : Nat) : ℝ) <
        ((8 * ((7 ^ 7) * (7 ^ 7) * (7 ^ 7) * 54) : Nat) : ℝ) := by exact_mod_cast hint
    push_cast at hR ⊢; linarith
  rw [hch] at hle
  exact lt_of_le_of_lt (by simpa using hle) hlt

end PNP.CGZ20OrderDAndDomeBorderRank
