/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGZ20OrderKTensorCore
import Mathlib.Data.ZMod.Basic

/-!
# Border Rank Non-Additivity Constructions (Schönhage, Construction 1, & Construction 2)

This module formalizes Section 2.4 (Schönhage's order-3 construction and upper bound on the
matrix-multiplication exponent) and Section 3 (Constructions 1 and 2, order-4 strict border-rank
subadditivity) of:

- **Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek, & Jeroen Zuiddam**,
  *"Border rank non-additivity for higher order tensors"*,
  *SIAM Journal on Matrix Analysis and Applications* 42(2):503–527 (2021),
  `doi:10.1137/20M1357366` / `doi:10.48550/arXiv.2007.05458`,

together with the foundational order-3 border-rank non-additivity construction of:

- **Arnold Schönhage**, *"Partial and Total Matrix Multiplication"*,
  *SIAM Journal on Computing* 10(3):434–455 (1981), `doi:10.1137/0210032`.

## Main Results

1. **Shared Spider + Single-Slice Lower Bound & Mode-Permutation Invariance (Section 1):**
   - `spider_directSum_lastDimOne_le_curveBorderRankK`: proves the exact conciseness lower bound
     `(∏ i, legs i) + 1 ≤ curveBorderRankK (directSum (spiderTensor K legs) T₂)` over every field
     `K` whenever `1 ≤ d`, `dims₂ (Fin.last d) = 1`, and `T₂` attains `1` at some coordinate.
   - `permuteModes`, `curveBorderRankK_permuteModes`, `asympBorderRank_permuteModes`: invariance
     of `curveBorderRankK` and `asympBorderRank` under arbitrary mode permutations.
2. **Schönhage's Order-3 Construction & `ω(MaMu(2, 2, 2)) < 2.55` (Section 2, Paper §2.4):**
   - `schonhageT1`, `schonhageT2`, `schonhage_directSum_curveBorderRankK`: over every field `K`
     and `1 ≤ n₁, 1 ≤ n₂`, `curveBorderRankK (T₁ ⊕ T₂) = (n₁ + 1) * (n₂ + 1) + 1`, yielding strict
     subadditivity whenever `2 ≤ n₁ ∨ 2 ≤ n₂`.
   - `schonhage_mamu_exponent_general`: proves the exact asymptotic bound for every `0 < K' < N`
     without assuming the Schönhage `τ`-theorem or Grassmannian limits.
   - `schonhage_mamu_two_exponent_lt_255`: proves `tensorExponent (matMulOrder3Tensor K 2 2 2) <
     51 / 20` (`= 2.55`) over every field `K` via `n₁ = n₂ = 3, N = 5, K' = 3` and exact integer
     arithmetic.
3. **Construction 1 — Repaired Theorem 3.1 (Section 3, Paper §3):**
   - `constr1T1`, `constr1T2`, `cgz20_thm31_repaired`: for every odd `3 ≤ n₁` and `2 ≤ n₂, n₃`,
     over every field `K` (of arbitrary characteristic), `curveBorderRankK (T₁ ⊕ T₂) =
     (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1` with `N = ((n₁ - 1) / 2) * (n₂ - 1) * (n₃ - 1)`.
   - Repairs the printed index collision (`Z_{n₁, k₂, 0}` and `Z_{k₁, n₂, 0}` collide with
     `Z_{i₁, i₂, 0}`) by relocating them to `i₃ = n₃`, corrects `w¹` to `w²` in `Z_{011}`, fixes
     the typo in `ω¹`, and guards `3 ≤ n₁`. Explicit witnesses document both printed defects
     (`cgz20_e1_printed_index_collision_witness`, `cgz20_e1_n1_eq_one_boundary_fails`).
4. **Construction 2 — Repaired Theorem 3.2 (Section 4, Paper §3):**
   - `constr2T1`, `constr2T2`, `cgz20_thm32_repaired`: for every `2 ≤ a` over every field `K` with
     `(2 * (a : K)) ≠ 0`, `curveBorderRankK (T₁ ⊕ T₂) = 4 * (a + 2) + 1 = 4 * a + 9` while
     `curveBorderRankK T₁ = 4 * (a + 2)` and `curveBorderRankK T₂ = a`, giving strict subadditivity
     for every `2 ≤ a`.
   - Explicitly witnesses the corrected element count `4 * a + 9 ≠ 4 * a + 1` and the
     characteristic-2 guard (`cgz20_e2_element_count_4a_plus_9`, `cgz20_e2_char2_guard_witness`).
-/

namespace PNP.CGZ20BorderNonAddConstructions

open scoped BigOperators
open Filter Topology
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.CGZ20OrderKTensorCore

@[simp] private theorem spiderDims_two_zero (a b : Nat) : spiderDims ![a, b] 0 = a := rfl
@[simp] private theorem spiderDims_two_one (a b : Nat) : spiderDims ![a, b] 1 = b := rfl
@[simp] private theorem spiderDims_two_two (a b : Nat) :
    spiderDims ![a, b] 2 = a * b := by
  change Fin.lastCases (∏ i : Fin 2, (![a, b] : Fin 2 → Nat) i) ![a, b] (Fin.last 2) = a * b
  rw [Fin.lastCases_last, Fin.prod_univ_two]; rfl
@[simp] private theorem spiderDims_two_last (a b : Nat) :
    spiderDims ![a, b] (Fin.last 2) = a * b := spiderDims_two_two a b
@[simp] private theorem spiderDims_three_zero (a b c : Nat) : spiderDims ![a, b, c] 0 = a := rfl
@[simp] private theorem spiderDims_three_one (a b c : Nat) : spiderDims ![a, b, c] 1 = b := rfl
@[simp] private theorem spiderDims_three_two (a b c : Nat) : spiderDims ![a, b, c] 2 = c := rfl
@[simp] private theorem spiderDims_three_three (a b c : Nat) :
    spiderDims ![a, b, c] 3 = a * b * c := by
  change Fin.lastCases (∏ i : Fin 3, (![a, b, c] : Fin 3 → Nat) i) ![a, b, c] (Fin.last 3) = a * b * c
  rw [Fin.lastCases_last, Fin.prod_univ_three]; rfl
@[simp] private theorem spiderDims_three_last (a b c : Nat) :
    spiderDims ![a, b, c] (Fin.last 3) = a * b * c := spiderDims_three_three a b c

/-! ## Section 1: Shared Spider Direct-Sum Lower Bound & Mode Permutations -/

/-- Shared conciseness lower bound for `spiderTensor K legs ⊕ T₂` when `1 ≤ d`, `T₂` has last-mode
dimension `1`, and `T₂` attains `1` at some multi-index `idx₂`. -/
theorem spider_directSum_lastDimOne_le_curveBorderRankK {K : Type*} [Field K] {d : Nat}
    (hd : 1 ≤ d) {legs : Fin d → Nat} {dims₂ : Fin (d + 1) → Nat}
    (T₂ : OrderKTensor K dims₂) (hlast₂ : dims₂ (Fin.last d) = 1)
    (idx₂ : MultiIdx dims₂) (hT₂ : T₂ idx₂ = 1) :
    (∏ i : Fin d, legs i) + 1 ≤ curveBorderRankK (directSum (spiderTensor K legs) T₂) := by
  classical
  set P := ∏ i : Fin d, legs i
  have hlast_dim : directSumDims (spiderDims legs) dims₂ (Fin.last d) = P + 1 := by
    simp [directSumDims, spiderDims, hlast₂, P]
  have hcast_leg : ∀ p : {j : Fin (d + 1) // j ≠ Fin.last d},
      legs ⟨p.1.val, by have := p.1.isLt; have : p.1.val ≠ d := fun h => p.2 (Fin.ext h); omega⟩ =
        spiderDims legs p.1 := fun p => by
    have hlt : p.1.val < d := by
      have := p.1.isLt; have : p.1.val ≠ d := fun h => p.2 (Fin.ext h); omega
    have heq : p.1 = (⟨p.1.val, hlt⟩ : Fin d).castSucc := Fin.ext rfl
    dsimp only [spiderDims]
    conv_rhs => rw [heq]; rw [Fin.lastCases_castSucc]
  let m0 : Fin (d + 1) := ⟨0, by omega⟩
  have hm0_ne : m0 ≠ Fin.last d := by
    intro h; have := congrArg Fin.val h; simp [m0] at this; omega
  let rowMap : Fin (P + 1) → Fin (directSumDims (spiderDims legs) dims₂ (Fin.last d)) :=
    fun i => Fin.cast hlast_dim.symm i
  let colMap : Fin (P + 1) → OtherIdx (directSumDims (spiderDims legs) dims₂) (Fin.last d) :=
    fun j p =>
      if hj : j.val < P then
        have hlt : p.1.val < d := by
          have := p.1.isLt; have : p.1.val ≠ d := fun h => p.2 (Fin.ext h); omega
        let c := Fin.cast (hcast_leg p) ((spiderCenterEquiv legs).symm ⟨j.val, hj⟩ ⟨p.1.val, hlt⟩)
        ⟨c.val, Nat.lt_add_right (dims₂ p.1) c.isLt⟩
      else
        ⟨spiderDims legs p.1 + (idx₂ p.1).val, Nat.add_lt_add_left (idx₂ p.1).isLt _⟩
  refine le_curveBorderRankK_of_diag_witness (m := Fin.last d)
    (directSum (spiderTensor K legs) T₂) (s := P + 1) (rowMap := rowMap) (colMap := colMap) ?_
  intro i j
  simp only [flattenMode]
  set fidx := insertIdx (Fin.last d) (rowMap i) (colMap j)
  have hrow_val : (fidx (Fin.last d)).val = i.val := by
    simp [fidx, insertIdx, rowMap]
  by_cases hi : i.val < P
  · by_cases hj : j.val < P
    · have hlt_all : ∀ m : Fin (d + 1), (fidx m).val < spiderDims legs m := by
        intro m
        refine Fin.lastCases ?_ ?_ m
        · rw [hrow_val]; simp [spiderDims, P, hi]
        · intro m'
          have hne : m'.castSucc ≠ Fin.last d := Fin.castSucc_ne_last m'
          simp only [fidx, insertIdx, dite_eq_right hne, colMap, dite_eq_left hj]
          exact (Fin.cast _ _).isLt
      rw [directSum, dite_eq_left hlt_all]
      simp only [spiderTensor]
      have hctr : Fin.cast Fin.lastCases_last
          (⟨(fidx (Fin.last d)).val, hlt_all (Fin.last d)⟩ : Fin (spiderDims legs (Fin.last d))) =
          (⟨i.val, hi⟩ : Fin P) := by
        ext; exact hrow_val
      have hleg : (fun m : Fin d => Fin.cast (Fin.lastCases_castSucc m)
          (⟨(fidx m.castSucc).val, hlt_all m.castSucc⟩ : Fin (spiderDims legs m.castSucc))) =
          (spiderCenterEquiv legs).symm ⟨j.val, hj⟩ := by
        funext m; ext
        have hne : m.castSucc ≠ Fin.last d := Fin.castSucc_ne_last m
        simp [fidx, insertIdx, hne, colMap, hj]; rfl
      rw [hctr, hleg, Equiv.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨j.val, hj⟩ : Fin P) ≠ ⟨i.val, hi⟩ := fun h =>
          hij (Fin.ext (congrArg Fin.val h).symm)
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right hij]
      have hnot1 : ¬ ∀ m : Fin (d + 1), (fidx m).val < spiderDims legs m := by
        intro hall
        have h0 := hall m0
        simp only [fidx, insertIdx, dite_eq_right hm0_ne, colMap, dite_eq_right hj] at h0
        omega
      have hnot2 : ¬ ∀ m : Fin (d + 1), spiderDims legs m ≤ (fidx m).val := by
        intro hall
        have h0 := hall (Fin.last d)
        rw [hrow_val] at h0
        simp only [spiderDims, Fin.lastCases_last] at h0
        change P ≤ i.val at h0
        omega
      rw [directSum, dite_eq_right hnot1, dite_eq_right hnot2]
  · have hiP : i.val = P := by have := i.isLt; omega
    by_cases hj : j.val < P
    · have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      rw [ite_eq_right hij]
      have hnot1 : ¬ ∀ m : Fin (d + 1), (fidx m).val < spiderDims legs m := by
        intro hall
        have h0 := hall (Fin.last d)
        rw [hrow_val, hiP] at h0
        simp only [spiderDims, Fin.lastCases_last] at h0
        exact lt_irrefl P h0
      have hnot2 : ¬ ∀ m : Fin (d + 1), spiderDims legs m ≤ (fidx m).val := by
        intro hall
        have h0 := hall m0
        simp only [fidx, insertIdx, dite_eq_right hm0_ne, colMap, dite_eq_left hj] at h0
        have hlt := (Fin.cast (hcast_leg ⟨m0, hm0_ne⟩)
          ((spiderCenterEquiv legs).symm ⟨j.val, hj⟩ ⟨m0.val, by simp [m0]; omega⟩)).isLt
        omega
      rw [directSum, dite_eq_right hnot1, dite_eq_right hnot2]
    · have hjP : j.val = P := by have := j.isLt; omega
      have hij : i = j := Fin.ext (by omega)
      rw [ite_eq_left hij]
      have hnot1 : ¬ ∀ m : Fin (d + 1), (fidx m).val < spiderDims legs m := by
        intro hall
        have h0 := hall (Fin.last d)
        rw [hrow_val, hiP] at h0
        simp only [spiderDims, Fin.lastCases_last] at h0
        exact lt_irrefl P h0
      have hge_all : ∀ m : Fin (d + 1), spiderDims legs m ≤ (fidx m).val := by
        intro m
        refine Fin.lastCases ?_ ?_ m
        · rw [hrow_val, hiP]; simp [spiderDims, P]
        · intro m'
          have hne : m'.castSucc ≠ Fin.last d := Fin.castSucc_ne_last m'
          simp only [fidx, insertIdx, dite_eq_right hne, colMap, dite_eq_right hj]
          exact Nat.le_add_right _ _
      rw [directSum, dite_eq_right hnot1, dite_eq_left hge_all]
      have hidx_eq : (fun m : Fin (d + 1) =>
          (⟨(fidx m).val - spiderDims legs m, by
            have := (fidx m).isLt; dsimp [directSumDims] at this; have := hge_all m; omega⟩ :
            Fin (dims₂ m))) = idx₂ := by
        funext m
        refine Fin.lastCases ?_ ?_ m
        · ext
          have h1 : (idx₂ (Fin.last d)).val < 1 := hlast₂ ▸ (idx₂ (Fin.last d)).isLt
          change (fidx (Fin.last d)).val - spiderDims legs (Fin.last d) = (idx₂ (Fin.last d)).val
          rw [hrow_val, hiP]
          simp only [spiderDims, Fin.lastCases_last]
          change P - P = (idx₂ (Fin.last d)).val
          omega
        · intro m'
          ext
          have hne : m'.castSucc ≠ Fin.last d := Fin.castSucc_ne_last m'
          simp [fidx, insertIdx, hne, colMap, hj]
      rw [hidx_eq, hT₂]

/-- Mode permutation of an order-`k` tensor along `σ : Equiv.Perm (Fin k)`. -/
def permuteModes {K : Type*} {k : Nat} {dims : Fin k → Nat}
    (σ : Equiv.Perm (Fin k)) (T : OrderKTensor K dims) :
    OrderKTensor K (fun m => dims (σ m)) :=
  fun idx => T (fun m => Fin.cast (congrArg dims (σ.apply_symm_apply m)) (idx (σ.symm m)))

/-- Mode permutation preserves curve border rank upper bounds. -/
theorem hasCurveBorderRankKLe_permuteModes {K : Type*} [CommRing K] {k : Nat} {dims : Fin k → Nat}
    (σ : Equiv.Perm (Fin k)) {T : OrderKTensor K dims} {r : Nat}
    (h : HasCurveBorderRankKLe T r) :
    HasCurveBorderRankKLe (permuteModes σ T) r := by
  rcases h with ⟨e, v, rem, hv⟩
  refine ⟨e, fun t m => v t (σ m),
    fun idx => rem (fun m => Fin.cast (congrArg dims (σ.apply_symm_apply m)) (idx (σ.symm m))),
    fun idx => ?_⟩
  have h1 := hv (fun m => Fin.cast (congrArg dims (σ.apply_symm_apply m)) (idx (σ.symm m)))
  dsimp only [permuteModes]
  rw [← h1]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Equiv.prod_comp σ (fun m => v t m (Fin.cast (congrArg dims (σ.apply_symm_apply m))
    (idx (σ.symm m))))]
  refine Finset.prod_congr rfl fun m _ => ?_
  have heq : Fin.cast (congrArg dims (σ.apply_symm_apply (σ m))) (idx (σ.symm (σ m))) = idx m := by
    have haux : ∀ (x : Fin k) (h : σ x = σ m), Fin.cast (congrArg dims h) (idx x) = idx m := by
      intro x h
      have hxm : x = m := σ.injective h
      subst hxm; rfl
    exact haux (σ.symm (σ m)) (σ.apply_symm_apply (σ m))
  rw [heq]

/-- Mode permutation preserves `curveBorderRankK`. -/
theorem curveBorderRankK_permuteModes_le {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (σ : Equiv.Perm (Fin k)) (T : OrderKTensor K dims) :
    curveBorderRankK (permuteModes σ T) ≤ curveBorderRankK T :=
  curveBorderRankK_le_of_hasCurveBorderRankKLe
    (hasCurveBorderRankKLe_permuteModes σ (hasCurveBorderRankKLe_curveBorderRankK T))

/-- Mode permutation commutes with Kronecker powers up to identity coordinates. -/
theorem kronPow_permuteModes_degen {K : Type*} [CommRing K] {k : Nat}
    {dims : Fin k → Nat} (σ : Equiv.Perm (Fin k)) (T : OrderKTensor K dims) (M : Nat) :
    CurveDegeneratesTo (kronPow (permuteModes σ T) M) (permuteModes σ (kronPow T M)) := by
  refine curveDegeneratesTo_of_coordMap (fun _ i => i) fun idx => ?_
  simp only [permuteModes, kronPow_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  funext m
  have hval : ∀ {a b : Nat} (h : a = b) (x : Fin (a ^ M)),
      Fin.cast h (powIdxToTuple x j) = powIdxToTuple (Fin.cast (congrArg (· ^ M) h) x) j := by
    rintro a _ rfl x; rfl
  exact hval (congrArg dims (σ.apply_symm_apply m)) (idx (σ.symm m))

/-- Mode permutation preserves `asympBorderRank`. -/
theorem asympBorderRank_permuteModes_le {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {dims : Fin k → Nat} (σ : Equiv.Perm (Fin k)) (T : OrderKTensor K dims) :
    asympBorderRank (permuteModes σ T) ≤ asympBorderRank T := by
  apply le_ciInf
  intro M
  have h1 := asympBorderRank_le_root (permuteModes σ T) M.pos
  have h2 : curveBorderRankK (kronPow (permuteModes σ T) M.val) ≤
      curveBorderRankK (kronPow T M.val) :=
    (curveBorderRankK_le_of_degeneratesTo (kronPow_permuteModes_degen σ T M.val)).trans
      (curveBorderRankK_permuteModes_le σ (kronPow T M.val))
  exact h1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2) (by positivity))

/-! ## Section 2: Schönhage's Order-3 Construction & `ω(MaMu(2, 2, 2)) < 2.55` (Paper §2.4) -/

/-- First tensor `T₁` in Schönhage's order-3 construction: 2-legged spider with leg weights
`n₁ + 1` and `n₂ + 1` (center at mode `2` of dimension `(n₁ + 1) * (n₂ + 1)`). -/
noncomputable def schonhageT1 (K : Type*) [Zero K] [One K] (n₁ n₂ : Nat) :
    OrderKTensor K (spiderDims ![n₁ + 1, n₂ + 1]) :=
  spiderTensor K ![n₁ + 1, n₂ + 1]

/-- Second tensor `T₂` in Schönhage's order-3 construction: rank-`n₁ * n₂` matrix on modes `0, 1`
in order-3 space. -/
def schonhageT2 (K : Type*) [Zero K] [One K] (n₁ n₂ : Nat) :
    OrderKTensor K (matrixMode01Dims 3 (n₁ * n₂)) :=
  matrixMode01Tensor K 3 (n₁ * n₂) (by decide)

/-- Exact border rank of `schonhageT1` is `(n₁ + 1) * (n₂ + 1)`. -/
theorem schonhageT1_curveBorderRankK_eq {K : Type*} [Field K] (n₁ n₂ : Nat) :
    curveBorderRankK (schonhageT1 K n₁ n₂) = (n₁ + 1) * (n₂ + 1) := by
  rw [schonhageT1, spiderTensor_curveBorderRankK_eq, Fin.prod_univ_two]
  rfl

/-- Exact border rank of `schonhageT2` is `n₁ * n₂`. -/
theorem schonhageT2_curveBorderRankK_eq {K : Type*} [Field K] (n₁ n₂ : Nat) :
    curveBorderRankK (schonhageT2 K n₁ n₂) = n₁ * n₂ :=
  matrixMode01Tensor_curveBorderRankK_eq (by decide) (n₁ * n₂)

/-- **Schönhage's Explicit Border-Rank Upper Bound Over Arbitrary `[CommRing K]`:**
`HasCurveBorderRankKLe (schonhageT1 K n₁ n₂ ⊕ schonhageT2 K n₁ n₂) ((n₁ + 1) * (n₂ + 1) + 1)`. -/
theorem schonhage_directSum_hasCurveBorderRankKLe {K : Type*} [CommRing K] (n₁ n₂ : Nat) :
    HasCurveBorderRankKLe (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂))
      ((n₁ + 1) * (n₂ + 1) + 1) := by
  classical
  set P := (n₁ + 1) * (n₂ + 1)
  have hprod : (∏ i : Fin 2, (![n₁ + 1, n₂ + 1] : Fin 2 → Nat) i) = P := by
    simp [Fin.prod_univ_two, P]
  have hlast : directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂))
      (Fin.last 2) = P + 1 := by
    simp [directSumDims, matrixMode01Dims, P]
  let enc : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
  let legPair : Fin P → Fin (n₁ + 1) × Fin (n₂ + 1) := fun t =>
    let u := (spiderCenterEquiv ![n₁ + 1, n₂ + 1]).symm (Fin.cast hprod.symm t)
    (u 0, u 1)
  let Z0 : Fin (n₁ + 1) → Fin (n₂ + 1) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂)) 0) →
      Polynomial K :=
    fun i j x =>
      if hx : x.val < n₁ + 1 then
        if x.val = i.val then 1 else 0
      else
        let p := enc.symm ⟨x.val - (n₁ + 1), by
          have := x.isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
        if 1 ≤ i.val ∧ 1 ≤ j.val then
          if p.1.val + 1 = i.val ∧ p.2.val + 1 = j.val then Polynomial.X else 0
        else if i.val = 0 ∧ 1 ≤ j.val then
          if p.2.val + 1 = j.val then -Polynomial.X else 0
        else 0
  let Z1 : Fin (n₁ + 1) → Fin (n₂ + 1) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂)) 1) →
      Polynomial K :=
    fun i j y =>
      if hy : y.val < n₂ + 1 then
        if y.val = j.val then 1 else 0
      else
        let q := enc.symm ⟨y.val - (n₂ + 1), by
          have := y.isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
        if 1 ≤ i.val ∧ 1 ≤ j.val then
          if q.1.val + 1 = i.val ∧ q.2.val + 1 = j.val then Polynomial.X else 0
        else if 1 ≤ i.val ∧ j.val = 0 then
          if q.1.val + 1 = i.val then -Polynomial.X else 0
        else 0
  let Z : Fin P → (m : Fin 2) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂)) m.castSucc) →
      Polynomial K :=
    fun t m =>
      match m with
      | ⟨0, _⟩ => Z0 (legPair t).1 (legPair t).2
      | ⟨1, _⟩ => Z1 (legPair t).1 (legPair t).2
  let Zneg : (m : Fin 2) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂)) m.castSucc) →
      Polynomial K :=
    fun m x =>
      match m with
      | ⟨0, _⟩ => if x.val < n₁ + 1 then 1 else 0
      | ⟨1, _⟩ => if x.val < n₂ + 1 then 1 else 0
  refine hasCurveBorderRankKLe_of_spider_plus_slice_curve (e := 2) hlast
    (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂)) Z Zneg ?_ ⟨0, ?_⟩
  · intro t idx
    rw [Fin.prod_univ_two, Polynomial.eval_mul]
    have hZ0_eval : (Z0 (legPair t).1 (legPair t).2 (idx 0)).eval 0 =
        if (idx 0).val < n₁ + 1 ∧ (idx 0).val = (legPair t).1.val then 1 else 0 := by
      by_cases hx : (idx 0).val < n₁ + 1
      · simp only [Z0, dite_eq_left hx, hx, true_and]
        split_ifs <;> simp
      · simp only [Z0, dite_eq_right hx, hx, false_and, ↓reduceIte]
        split_ifs <;> simp
    have hZ1_eval : (Z1 (legPair t).1 (legPair t).2 (idx 1)).eval 0 =
        if (idx 1).val < n₂ + 1 ∧ (idx 1).val = (legPair t).2.val then 1 else 0 := by
      by_cases hy : (idx 1).val < n₂ + 1
      · simp only [Z1, dite_eq_left hy, hy, true_and]
        split_ifs <;> simp
      · simp only [Z1, dite_eq_right hy, hy, false_and, ↓reduceIte]
        split_ifs <;> simp
    change (Z0 (legPair t).1 (legPair t).2 (idx 0)).eval 0 *
        (Z1 (legPair t).1 (legPair t).2 (idx 1)).eval 0 = _
    rw [hZ0_eval, hZ1_eval]
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂))) :=
      Fin.lastCases (⟨t.val, by omega⟩ :
        Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂)) (Fin.last 2))) idx
    by_cases hlt : (idx 0).val < n₁ + 1 ∧ (idx 1).val < n₂ + 1
    · have hall : ∀ m : Fin 3, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1] m := by
        intro m; fin_cases m
        · exact hlt.1
        · exact hlt.2
        · change t.val < ∏ i : Fin 2, (![n₁ + 1, n₂ + 1] : Fin 2 → Nat) i
          rw [hprod]; exact t.isLt
      rw [directSum, dite_eq_left hall]
      simp only [schonhageT1, spiderTensor]
      have hctr : Fin.cast Fin.lastCases_last
          (⟨(fidx (Fin.last 2)).val, hall (Fin.last 2)⟩ :
            Fin (spiderDims ![n₁ + 1, n₂ + 1] (Fin.last 2))) =
          Fin.cast hprod.symm t := by
        ext; simp only [Fin.val_cast, fidx, Fin.lastCases_last]; rfl
      rw [hctr]
      have hiff : ((idx 0).val = (legPair t).1.val ∧ (idx 1).val = (legPair t).2.val) ↔
          spiderCenterEquiv ![n₁ + 1, n₂ + 1]
            (fun m : Fin 2 => Fin.cast (Fin.lastCases_castSucc m)
              ⟨(fidx m.castSucc).val, hall m.castSucc⟩) = Fin.cast hprod.symm t := by
        rw [← (spiderCenterEquiv ![n₁ + 1, n₂ + 1]).eq_symm_apply]
        constructor
        · rintro ⟨h0, h1⟩
          funext m; fin_cases m
          · ext; exact h0
          · ext; exact h1
        · intro heq
          exact ⟨congrArg (fun f => (f 0).val) heq, congrArg (fun f => (f 1).val) heq⟩
      by_cases h0 : (idx 0).val = (legPair t).1.val <;>
        by_cases h1 : (idx 1).val = (legPair t).2.val
      · rw [ite_eq_left ⟨hlt.1, h0⟩, ite_eq_left ⟨hlt.2, h1⟩, mul_one,
          ite_eq_left (hiff.mp ⟨h0, h1⟩)]
      · rw [ite_eq_left ⟨hlt.1, h0⟩, ite_eq_right (fun h => h1 h.2), mul_zero,
          ite_eq_right (fun h => h1 (hiff.mpr h).2)]
      · rw [ite_eq_right (fun h => h0 h.2), zero_mul,
          ite_eq_right (fun h => h0 (hiff.mpr h).1)]
      · rw [ite_eq_right (fun h => h0 h.2), zero_mul,
          ite_eq_right (fun h => h0 (hiff.mpr h).1)]
    · have nh1 : ¬ ∀ m : Fin 3, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1] m := by
        intro hall; exact hlt ⟨hall 0, hall 1⟩
      have nh2 : ¬ ∀ m : Fin 3, spiderDims ![n₁ + 1, n₂ + 1] m ≤ (fidx m).val := by
        intro hall
        have h2 := hall (Fin.last 2)
        change (∏ i : Fin 2, (![n₁ + 1, n₂ + 1] : Fin 2 → Nat) i) ≤ t.val at h2
        rw [hprod] at h2; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2]
      by_cases h0 : (idx 0).val < n₁ + 1
      · have h1 : ¬ (idx 1).val < n₂ + 1 := fun h => hlt ⟨h0, h⟩
        simp [h0, h1]
      · simp [h0]
  · intro idx
    simp only [Pi.zero_apply, mul_zero, add_zero]
    -- Reindex the sum over Fin P to Fin (n₁ + 1) × Fin (n₂ + 1).
    let pairEquiv : Fin (n₁ + 1) × Fin (n₂ + 1) ≃ Fin P :=
      (Equiv.ofBijective
        (fun p : Fin (n₁ + 1) × Fin (n₂ + 1) =>
          (fun m : Fin 2 => match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 :
            MultiIdx ![n₁ + 1, n₂ + 1]))
        ⟨fun a b hab => by
          ext
          · exact congrArg (fun f => (f 0).val) hab
          · exact congrArg (fun f => (f 1).val) hab,
         fun u => ⟨(u 0, u 1), funext fun m => by fin_cases m <;> rfl⟩⟩).trans
        ((spiderCenterEquiv ![n₁ + 1, n₂ + 1]).trans (finCongr hprod))
    have hsum_reindex : (∑ t : Fin P, ∏ m : Fin 2, Z t m (idx m)) =
        ∑ i : Fin (n₁ + 1), ∑ j : Fin (n₂ + 1), Z0 i j (idx 0) * Z1 i j (idx 1) := by
      rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two]
      have hlp : legPair (pairEquiv (i, j)) = (i, j) := by
        have hcast : Fin.cast hprod.symm (pairEquiv (i, j)) =
            spiderCenterEquiv ![n₁ + 1, n₂ + 1]
              (fun m : Fin 2 => match m with | ⟨0, _⟩ => i | ⟨1, _⟩ => j) := by
          ext; rfl
        simp only [legPair, hcast, Equiv.symm_apply_apply]
      change Z0 (legPair (pairEquiv (i, j))).1 (legPair (pairEquiv (i, j))).2 (idx 0) *
          Z1 (legPair (pairEquiv (i, j))).1 (legPair (pairEquiv (i, j))).2 (idx 1) = _
      rw [hlp]
    rw [hsum_reindex, Fin.prod_univ_two]
    change (∑ i : Fin (n₁ + 1), ∑ j : Fin (n₂ + 1), Z0 i j (idx 0) * Z1 i j (idx 1)) -
        (if (idx 0).val < n₁ + 1 then (1 : Polynomial K) else 0) *
          (if (idx 1).val < n₂ + 1 then 1 else 0) = _
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂))) :=
      Fin.lastCases (⟨P, by omega⟩ :
        Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1]) (matrixMode01Dims 3 (n₁ * n₂)) (Fin.last 2))) idx
    have nh1 : ¬ ∀ m : Fin 3, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1] m := by
      intro hall
      have h2 := hall (Fin.last 2)
      change P < ∏ i : Fin 2, (![n₁ + 1, n₂ + 1] : Fin 2 → Nat) i at h2
      rw [hprod] at h2; omega
    by_cases hx : (idx 0).val < n₁ + 1 <;> by_cases hy : (idx 1).val < n₂ + 1
    · -- Block (V₁, V₂): exact cancellation against Zneg
      have nh2 : ¬ ∀ m : Fin 3, spiderDims ![n₁ + 1, n₂ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2]
      have hterm : ∀ (i : Fin (n₁ + 1)) (j : Fin (n₂ + 1)),
          Z0 i j (idx 0) * Z1 i j (idx 1) =
            (if i = ⟨(idx 0).val, hx⟩ then (1 : Polynomial K) else 0) *
              (if j = ⟨(idx 1).val, hy⟩ then 1 else 0) := by
        intro i j
        simp only [Z0, Z1, dite_eq_left hx, dite_eq_left hy]
        have hi_iff : (idx 0).val = i.val ↔ i = ⟨(idx 0).val, hx⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have hj_iff : (idx 1).val = j.val ↔ j = ⟨(idx 1).val, hy⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        simp [hi_iff, hj_iff]
      simp only [hterm, ite_eq_left hx, ite_eq_left hy]
      simp
    · -- Block (V₁, W₂): X¹ cancels between j = q.2 + 1 and j = 0
      have nh2 : ¬ ∀ m : Fin 3, spiderDims ![n₁ + 1, n₂ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_right hy]
      simp only [mul_zero, sub_zero, map_zero]
      set q := enc.symm ⟨(idx 1).val - (n₂ + 1), by
        have := (idx 1).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
      have hinner : ∀ i : Fin (n₁ + 1),
          (∑ j : Fin (n₂ + 1), Z0 i j (idx 0) * Z1 i j (idx 1)) = 0 := by
        intro i
        by_cases hi0 : i.val = 0
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hnot1 : ¬ 1 ≤ i.val := by omega
          simp only [Z1, dite_eq_right hy, hnot1, false_and, ↓reduceIte, mul_zero]
        · have hi1 : 1 ≤ i.val := by omega
          by_cases hix : (idx 0).val = i.val
          · by_cases hiq : q.1.val + 1 = i.val
            · let jpos : Fin (n₂ + 1) := ⟨q.2.val + 1, Nat.succ_lt_succ q.2.isLt⟩
              let j0 : Fin (n₂ + 1) := ⟨0, Nat.zero_lt_succ _⟩
              have hne : jpos ≠ j0 := by intro h; have := congrArg Fin.val h; simp [jpos, j0] at this
              have hval : ∀ j : Fin (n₂ + 1),
                  Z0 i j (idx 0) * Z1 i j (idx 1) =
                    (if j = jpos then Polynomial.X else 0) + (if j = j0 then -Polynomial.X else 0) := by
                intro j
                simp only [Z0, Z1, dite_eq_left hx, dite_eq_right hy, ite_eq_left hix, one_mul]
                by_cases hj0 : j = j0
                · subst hj0
                  have hnot1 : ¬ 1 ≤ j0.val := by simp [j0]
                  have h2 : 1 ≤ i.val ∧ j0.val = 0 := ⟨hi1, rfl⟩
                  rw [ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
                  change (if 1 ≤ i.val ∧ 1 ≤ j0.val then _
                    else if 1 ≤ i.val ∧ j0.val = 0 then
                      if q.1.val + 1 = i.val then -Polynomial.X else 0
                    else 0) = -Polynomial.X
                  rw [ite_eq_right (fun h => hnot1 h.2), ite_eq_left h2, ite_eq_left hiq]
                · have hj1 : 1 ≤ j.val := by
                    have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
                  have hjpos : q.2.val + 1 = j.val ↔ j = jpos :=
                    ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
                  rw [ite_eq_right hj0, add_zero]
                  change (if 1 ≤ i.val ∧ 1 ≤ j.val then
                      if q.1.val + 1 = i.val ∧ q.2.val + 1 = j.val then Polynomial.X else 0
                    else _) = _
                  rw [ite_eq_left ⟨hi1, hj1⟩]
                  simp only [hiq, true_and, hjpos]
              simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
            · refine Finset.sum_eq_zero fun j _ => ?_
              simp only [Z1, dite_eq_right hy]
              have h1 : (if 1 ≤ i.val ∧ 1 ≤ j.val then
                  if q.1.val + 1 = i.val ∧ q.2.val + 1 = j.val then (Polynomial.X : Polynomial K) else 0
                else if 1 ≤ i.val ∧ j.val = 0 then
                  if q.1.val + 1 = i.val then -Polynomial.X else 0
                else 0) = 0 := by simp [hiq]
              change Z0 i j (idx 0) * _ = 0
              rw [h1, mul_zero]
          · refine Finset.sum_eq_zero fun j _ => ?_
            simp only [Z0, dite_eq_left hx, ite_eq_right hix, zero_mul]
      simp_rw [hinner, Finset.sum_const_zero]
    · -- Block (W₁, V₂): X¹ cancels between i = p.1 + 1 and i = 0
      have nh2 : ¬ ∀ m : Fin 3, spiderDims ![n₁ + 1, n₂ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 1; change n₂ + 1 ≤ (idx 1).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx, ite_eq_left hy]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      set p := enc.symm ⟨(idx 0).val - (n₁ + 1), by
        have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin (n₂ + 1),
          (∑ i : Fin (n₁ + 1), Z0 i j (idx 0) * Z1 i j (idx 1)) = 0 := by
        intro j
        by_cases hj0 : j.val = 0
        · refine Finset.sum_eq_zero fun i _ => ?_
          have hnot1 : ¬ 1 ≤ j.val := by omega
          simp only [Z0, dite_eq_right hx, hnot1, and_false, ↓reduceIte, zero_mul]
        · have hj1 : 1 ≤ j.val := by omega
          by_cases hjy : (idx 1).val = j.val
          · by_cases hjp : p.2.val + 1 = j.val
            · let ipos : Fin (n₁ + 1) := ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩
              let i0 : Fin (n₁ + 1) := ⟨0, Nat.zero_lt_succ _⟩
              have hne : ipos ≠ i0 := by intro h; have := congrArg Fin.val h; simp [ipos, i0] at this
              have hval : ∀ i : Fin (n₁ + 1),
                  Z0 i j (idx 0) * Z1 i j (idx 1) =
                    (if i = ipos then Polynomial.X else 0) + (if i = i0 then -Polynomial.X else 0) := by
                intro i
                simp only [Z0, Z1, dite_eq_right hx, dite_eq_left hy, ite_eq_left hjy, mul_one]
                by_cases hi0 : i = i0
                · subst hi0
                  have hnot1 : ¬ 1 ≤ i0.val := by simp [i0]
                  have h2 : i0.val = 0 ∧ 1 ≤ j.val := ⟨rfl, hj1⟩
                  rw [ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
                  change (if 1 ≤ i0.val ∧ 1 ≤ j.val then _
                    else if i0.val = 0 ∧ 1 ≤ j.val then
                      if p.2.val + 1 = j.val then -Polynomial.X else 0
                    else 0) = -Polynomial.X
                  rw [ite_eq_right (fun h => hnot1 h.1), ite_eq_left h2, ite_eq_left hjp]
                · have hi1 : 1 ≤ i.val := by
                    have : i.val ≠ 0 := fun h => hi0 (Fin.ext h); omega
                  have hipos : p.1.val + 1 = i.val ↔ i = ipos :=
                    ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
                  rw [ite_eq_right hi0, add_zero]
                  change (if 1 ≤ i.val ∧ 1 ≤ j.val then
                      if p.1.val + 1 = i.val ∧ p.2.val + 1 = j.val then Polynomial.X else 0
                    else _) = _
                  rw [ite_eq_left ⟨hi1, hj1⟩]
                  simp only [hjp, and_true, hipos]
              simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
            · refine Finset.sum_eq_zero fun i _ => ?_
              simp only [Z0, dite_eq_right hx]
              have h1 : (if 1 ≤ i.val ∧ 1 ≤ j.val then
                  if p.1.val + 1 = i.val ∧ p.2.val + 1 = j.val then (Polynomial.X : Polynomial K) else 0
                else if i.val = 0 ∧ 1 ≤ j.val then
                  if p.2.val + 1 = j.val then -Polynomial.X else 0
                else 0) = 0 := by simp [hjp]
              change _ * Z1 i j (idx 1) = 0
              rw [h1, zero_mul]
          · refine Finset.sum_eq_zero fun i _ => ?_
            simp only [Z1, dite_eq_left hy, ite_eq_right hjy, mul_zero]
      simp_rw [hinner, Finset.sum_const_zero]
    · -- Block (W₁, W₂): recovers X² * u₂(n₁ * n₂)
      have hge_all : ∀ m : Fin 3, spiderDims ![n₁ + 1, n₂ + 1] m ≤ (fidx m).val := by
        intro m; fin_cases m
        · change n₁ + 1 ≤ (idx 0).val; omega
        · change n₂ + 1 ≤ (idx 1).val; omega
        · change (∏ i : Fin 2, (![n₁ + 1, n₂ + 1] : Fin 2 → Nat) i) ≤ P
          rw [hprod]
      rw [directSum, dite_eq_right nh1, dite_eq_left hge_all, ite_eq_right hx, zero_mul, sub_zero]
      simp only [schonhageT2, matrixMode01Tensor]
      set p := enc.symm ⟨(idx 0).val - (n₁ + 1), by
        have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
      set q := enc.symm ⟨(idx 1).val - (n₂ + 1), by
        have := (idx 1).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
      let ipos : Fin (n₁ + 1) := ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩
      let jpos : Fin (n₂ + 1) := ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩
      have hterm : ∀ (i : Fin (n₁ + 1)) (j : Fin (n₂ + 1)),
          Z0 i j (idx 0) * Z1 i j (idx 1) =
            if i = ipos ∧ j = jpos ∧ p = q then Polynomial.X ^ 2 else 0 := by
        intro i j
        simp only [Z0, Z1, dite_eq_right hx, dite_eq_right hy]
        by_cases hi1 : 1 ≤ i.val <;> by_cases hj1 : 1 ≤ j.val
        · have hp_iff : (p.1.val + 1 = i.val ∧ p.2.val + 1 = j.val) ↔ (i = ipos ∧ j = jpos) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
            · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          by_cases hij : i = ipos ∧ j = jpos
          · rcases hij with ⟨rfl, rfl⟩
            have h1 : p.1.val + 1 = ipos.val ∧ p.2.val + 1 = jpos.val := ⟨rfl, rfl⟩
            have hq_iff : (q.1.val + 1 = ipos.val ∧ q.2.val + 1 = jpos.val) ↔ p = q := by
              constructor
              · rintro ⟨h1', h2'⟩
                ext
                · simp [ipos] at h1'; omega
                · simp [jpos] at h2'; omega
              · intro hpq; rw [← hpq]; exact ⟨rfl, rfl⟩
            by_cases hpq : p = q
            · change (if 1 ≤ ipos.val ∧ 1 ≤ jpos.val then
                  if p.1.val + 1 = ipos.val ∧ p.2.val + 1 = jpos.val then Polynomial.X else 0
                else _) * (if 1 ≤ ipos.val ∧ 1 ≤ jpos.val then
                  if q.1.val + 1 = ipos.val ∧ q.2.val + 1 = jpos.val then Polynomial.X else 0
                else _) = _
              rw [ite_eq_left ⟨hi1, hj1⟩, ite_eq_left h1, ite_eq_left ⟨hi1, hj1⟩,
                ite_eq_left (hq_iff.mpr hpq), ite_eq_left ⟨rfl, rfl, hpq⟩, sq]
            · change (if 1 ≤ ipos.val ∧ 1 ≤ jpos.val then
                  if p.1.val + 1 = ipos.val ∧ p.2.val + 1 = jpos.val then Polynomial.X else 0
                else _) * (if 1 ≤ ipos.val ∧ 1 ≤ jpos.val then
                  if q.1.val + 1 = ipos.val ∧ q.2.val + 1 = jpos.val then Polynomial.X else 0
                else _) = _
              rw [ite_eq_left ⟨hi1, hj1⟩, ite_eq_left h1, ite_eq_left ⟨hi1, hj1⟩,
                ite_eq_right (mt hq_iff.mp hpq), mul_zero, ite_eq_right (fun h => hpq h.2.2)]
          · have hnot : ¬ (p.1.val + 1 = i.val ∧ p.2.val + 1 = j.val) := fun h =>
              hij (hp_iff.mp h)
            have hnot_rhs : ¬ (i = ipos ∧ j = jpos ∧ p = q) := fun h => hij ⟨h.1, h.2.1⟩
            rw [ite_eq_right hnot_rhs]
            change (if 1 ≤ i.val ∧ 1 ≤ j.val then
                if p.1.val + 1 = i.val ∧ p.2.val + 1 = j.val then Polynomial.X else 0
              else _) * _ = 0
            rw [ite_eq_left ⟨hi1, hj1⟩, ite_eq_right hnot, zero_mul]
        · have hj0 : j.val = 0 := by omega
          have hne : j ≠ jpos := by intro h; rw [h] at hj0; simp [jpos] at hj0
          simp [hi1, hj1, hne]
        · have hi0 : i.val = 0 := by omega
          have hne : i ≠ ipos := by intro h; rw [h] at hi0; simp [ipos] at hi0
          simp [hi1, hj1, hne]
        · have hi0 : i.val = 0 := by omega
          have hne : i ≠ ipos := by intro h; rw [h] at hi0; simp [ipos] at hi0
          simp [hi1, hj1, hne]
      simp_rw [hterm]
      have hpeq : ((idx 0).val - (n₁ + 1) = (idx 1).val - (n₂ + 1)) ↔ p = q := by
        constructor
        · intro heq
          dsimp only [p, q]
          congr 1; exact Fin.ext heq
        · intro heq
          have := congrArg (fun u => (enc u).val) heq
          simpa [p, q] using this
      by_cases hpq : p = q
      · have hsum : (∑ i : Fin (n₁ + 1), ∑ j : Fin (n₂ + 1),
            if i = ipos ∧ j = jpos ∧ p = q then (Polynomial.X : Polynomial K) ^ 2 else 0) =
            Polynomial.X ^ 2 := by
          simp [hpq, ite_and]
        rw [hsum]
        have hcond : (fidx 0).val - (n₁ + 1) = (fidx 1).val - (n₂ + 1) := hpeq.mpr hpq
        simp [hcond]
      · have hsum : (∑ i : Fin (n₁ + 1), ∑ j : Fin (n₂ + 1),
            if i = ipos ∧ j = jpos ∧ p = q then (Polynomial.X : Polynomial K) ^ 2 else 0) = 0 := by
          simp [hpq]
        rw [hsum]
        have hcond : (fidx 0).val - (n₁ + 1) ≠ (fidx 1).val - (n₂ + 1) := fun h => hpq (hpeq.mp h)
        simp [hcond]

/-- **Section 2.4 (Schönhage's Exact Border Rank & Strict Subadditivity):**
Over every field `K` and `1 ≤ n₁, 1 ≤ n₂`, `curveBorderRankK (T₁ ⊕ T₂) = (n₁ + 1) * (n₂ + 1) + 1`,
which is strictly less than `curveBorderRankK T₁ + curveBorderRankK T₂` whenever `2 ≤ n₁ ∨ 2 ≤ n₂`. -/
theorem schonhage_directSum_curveBorderRankK {K : Type*} [Field K] {n₁ n₂ : Nat}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    curveBorderRankK (schonhageT1 K n₁ n₂) = (n₁ + 1) * (n₂ + 1) ∧
    curveBorderRankK (schonhageT2 K n₁ n₂) = n₁ * n₂ ∧
    curveBorderRankK (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂)) =
      (n₁ + 1) * (n₂ + 1) + 1 ∧
    ((2 ≤ n₁ ∨ 2 ≤ n₂) →
      curveBorderRankK (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂)) <
        curveBorderRankK (schonhageT1 K n₁ n₂) + curveBorderRankK (schonhageT2 K n₁ n₂)) := by
  have h1 := schonhageT1_curveBorderRankK_eq (K := K) n₁ n₂
  have h2 := schonhageT2_curveBorderRankK_eq (K := K) n₁ n₂
  have hds : curveBorderRankK (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂)) =
      (n₁ + 1) * (n₂ + 1) + 1 := by
    apply le_antisymm
    · exact curveBorderRankK_le_of_hasCurveBorderRankKLe
        (schonhage_directSum_hasCurveBorderRankKLe n₁ n₂)
    · have hprod : (∏ i : Fin 2, (![n₁ + 1, n₂ + 1] : Fin 2 → Nat) i) = (n₁ + 1) * (n₂ + 1) := by
        simp [Fin.prod_univ_two]
      rw [← hprod]
      have hpos : 0 < n₁ * n₂ := Nat.mul_pos (by omega) (by omega)
      refine spider_directSum_lastDimOne_le_curveBorderRankK (by decide : 1 ≤ 2)
        (schonhageT2 K n₁ n₂) (by simp [matrixMode01Dims])
        (fun m => ⟨0, by fin_cases m <;> simp [matrixMode01Dims, hpos]⟩) ?_
      simp [schonhageT2, matrixMode01Tensor]
  refine ⟨h1, h2, hds, fun hge => ?_⟩
  rw [h1, h2, hds]
  rcases hge with h | h <;> nlinarith

/-- Matrix-multiplication monotonicity: `a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂` implies
`MaMu(a₁, b₁, c₁) ⊴ MaMu(a₂, b₂, c₂)`. -/
theorem matMulOrder3Tensor_mono_degen {K : Type*} [CommRing K]
    {a₁ b₁ c₁ a₂ b₂ c₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    CurveDegeneratesTo (matMulOrder3Tensor K a₁ b₁ c₁) (matMulOrder3Tensor K a₂ b₂ c₂) := by
  let embA : Fin (a₁ * b₁) → Fin (a₂ * b₂) := fun x =>
    let p := finProdFinEquiv.symm x
    finProdFinEquiv (⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt ha⟩,
      ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt hb⟩)
  let embB : Fin (b₁ * c₁) → Fin (b₂ * c₂) := fun x =>
    let p := finProdFinEquiv.symm x
    finProdFinEquiv (⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt hb⟩,
      ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt hc⟩)
  let embC : Fin (a₁ * c₁) → Fin (a₂ * c₂) := fun x =>
    let p := finProdFinEquiv.symm x
    finProdFinEquiv (⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt ha⟩,
      ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt hc⟩)
  refine curveDegeneratesTo_of_coordMap
    (fun m => match m with | ⟨0, _⟩ => embA | ⟨1, _⟩ => embB | ⟨2, _⟩ => embC) fun idx => ?_
  simp only [matMulOrder3Tensor, ofTensor3, matMulTensor, embA, embB, embC,
    Equiv.symm_apply_apply]
  have hiff :
      ((finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
        (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
        (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2) ↔
      ((⟨(finProdFinEquiv.symm (idx 0)).1.val,
            Nat.lt_of_lt_of_le (finProdFinEquiv.symm (idx 0)).1.isLt ha⟩ : Fin a₂) =
          ⟨(finProdFinEquiv.symm (idx 2)).1.val,
            Nat.lt_of_lt_of_le (finProdFinEquiv.symm (idx 2)).1.isLt ha⟩ ∧
        (⟨(finProdFinEquiv.symm (idx 0)).2.val,
            Nat.lt_of_lt_of_le (finProdFinEquiv.symm (idx 0)).2.isLt hb⟩ : Fin b₂) =
          ⟨(finProdFinEquiv.symm (idx 1)).1.val,
            Nat.lt_of_lt_of_le (finProdFinEquiv.symm (idx 1)).1.isLt hb⟩ ∧
        (⟨(finProdFinEquiv.symm (idx 1)).2.val,
            Nat.lt_of_lt_of_le (finProdFinEquiv.symm (idx 1)).2.isLt hc⟩ : Fin c₂) =
          ⟨(finProdFinEquiv.symm (idx 2)).2.val,
            Nat.lt_of_lt_of_le (finProdFinEquiv.symm (idx 2)).2.isLt hc⟩) := by
    simp [Fin.ext_iff]
  by_cases h : (finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
      (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
      (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Matrix-multiplication Kronecker multiplication:
`MaMu(a₁ * a₂, b₁ * b₂, c₁ * c₂) ⊴ MaMu(a₁, b₁, c₁) ⊠ MaMu(a₂, b₂, c₂)`. -/
theorem matMulOrder3Tensor_kron_degen {K : Type*} [CommRing K]
    (a₁ b₁ c₁ a₂ b₂ c₂ : Nat) :
    CurveDegeneratesTo (matMulOrder3Tensor K (a₁ * a₂) (b₁ * b₂) (c₁ * c₂))
      (kronTensor (matMulOrder3Tensor K a₁ b₁ c₁) (matMulOrder3Tensor K a₂ b₂ c₂)) := by
  let mapPair : ∀ {x₁ x₂ y₁ y₂ : Nat},
      Fin ((x₁ * x₂) * (y₁ * y₂)) → Fin ((x₁ * y₁) * (x₂ * y₂)) := fun {x₁ x₂ y₁ y₂} z =>
    let p := finProdFinEquiv.symm z
    let px := finProdFinEquiv.symm p.1
    let py := finProdFinEquiv.symm p.2
    pairIdx (finProdFinEquiv (px.1, py.1)) (finProdFinEquiv (px.2, py.2))
  refine curveDegeneratesTo_of_coordMap
    (fun m => match m with | ⟨0, _⟩ => mapPair | ⟨1, _⟩ => mapPair | ⟨2, _⟩ => mapPair)
    fun idx => ?_
  simp only [matMulOrder3Tensor, ofTensor3, matMulTensor, kronTensor]
  have h0fst : fstIdx (mapPair (idx 0)) =
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 0)).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm (idx 0)).2).1) := fstIdx_pairIdx _ _
  have h0snd : sndIdx (mapPair (idx 0)) =
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 0)).1).2,
        (finProdFinEquiv.symm (finProdFinEquiv.symm (idx 0)).2).2) := sndIdx_pairIdx _ _
  have h1fst : fstIdx (mapPair (idx 1)) =
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 1)).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm (idx 1)).2).1) := fstIdx_pairIdx _ _
  have h1snd : sndIdx (mapPair (idx 1)) =
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 1)).1).2,
        (finProdFinEquiv.symm (finProdFinEquiv.symm (idx 1)).2).2) := sndIdx_pairIdx _ _
  have h2fst : fstIdx (mapPair (idx 2)) =
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 2)).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm (idx 2)).2).1) := fstIdx_pairIdx _ _
  have h2snd : sndIdx (mapPair (idx 2)) =
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 2)).1).2,
        (finProdFinEquiv.symm (finProdFinEquiv.symm (idx 2)).2).2) := sndIdx_pairIdx _ _
  change (if (finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
        (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
        (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2 then (1 : K) else 0) =
      (if (finProdFinEquiv.symm (fstIdx (mapPair (idx 0)))).1 =
            (finProdFinEquiv.symm (fstIdx (mapPair (idx 2)))).1 ∧
          (finProdFinEquiv.symm (fstIdx (mapPair (idx 0)))).2 =
            (finProdFinEquiv.symm (fstIdx (mapPair (idx 1)))).1 ∧
          (finProdFinEquiv.symm (fstIdx (mapPair (idx 1)))).2 =
            (finProdFinEquiv.symm (fstIdx (mapPair (idx 2)))).2 then 1 else 0) *
      (if (finProdFinEquiv.symm (sndIdx (mapPair (idx 0)))).1 =
            (finProdFinEquiv.symm (sndIdx (mapPair (idx 2)))).1 ∧
          (finProdFinEquiv.symm (sndIdx (mapPair (idx 0)))).2 =
            (finProdFinEquiv.symm (sndIdx (mapPair (idx 1)))).1 ∧
          (finProdFinEquiv.symm (sndIdx (mapPair (idx 1)))).2 =
            (finProdFinEquiv.symm (sndIdx (mapPair (idx 2)))).2 then 1 else 0)
  rw [h0fst, h0snd, h1fst, h1snd, h2fst, h2snd]
  simp only [Equiv.symm_apply_apply]
  set pA := finProdFinEquiv.symm (idx 0)
  set pB := finProdFinEquiv.symm (idx 1)
  set pC := finProdFinEquiv.symm (idx 2)
  have hiff : (pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2) ↔
      (((finProdFinEquiv.symm pA.1).1 = (finProdFinEquiv.symm pC.1).1 ∧
        (finProdFinEquiv.symm pA.2).1 = (finProdFinEquiv.symm pB.1).1 ∧
        (finProdFinEquiv.symm pB.2).1 = (finProdFinEquiv.symm pC.2).1) ∧
       ((finProdFinEquiv.symm pA.1).2 = (finProdFinEquiv.symm pC.1).2 ∧
        (finProdFinEquiv.symm pA.2).2 = (finProdFinEquiv.symm pB.1).2 ∧
        (finProdFinEquiv.symm pB.2).2 = (finProdFinEquiv.symm pC.2).2)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    · rintro ⟨⟨h1a, h2a, h3a⟩, ⟨h1b, h2b, h3b⟩⟩
      exact ⟨finProdFinEquiv.symm.injective (Prod.ext h1a h1b),
        finProdFinEquiv.symm.injective (Prod.ext h2a h2b),
        finProdFinEquiv.symm.injective (Prod.ext h3a h3b)⟩
  by_cases h : pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2
  · rcases hiff.mp h with ⟨h1, h2⟩
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : (finProdFinEquiv.symm pA.1).1 = (finProdFinEquiv.symm pC.1).1 ∧
        (finProdFinEquiv.symm pA.2).1 = (finProdFinEquiv.symm pB.1).1 ∧
        (finProdFinEquiv.symm pB.2).1 = (finProdFinEquiv.symm pC.2).1
    · have h2 : ¬ ((finProdFinEquiv.symm pA.1).2 = (finProdFinEquiv.symm pC.1).2 ∧
          (finProdFinEquiv.symm pA.2).2 = (finProdFinEquiv.symm pB.1).2 ∧
          (finProdFinEquiv.symm pB.2).2 = (finProdFinEquiv.symm pC.2).2) :=
        fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Converse matrix-multiplication Kronecker multiplication:
`MaMu(a₁, b₁, c₁) ⊠ MaMu(a₂, b₂, c₂) ⊴ MaMu(a₁ * a₂, b₁ * b₂, c₁ * c₂)`. -/
theorem matMulOrder3Tensor_kron_degen_symm {K : Type*} [CommRing K]
    (a₁ b₁ c₁ a₂ b₂ c₂ : Nat) :
    CurveDegeneratesTo
      (kronTensor (matMulOrder3Tensor K a₁ b₁ c₁) (matMulOrder3Tensor K a₂ b₂ c₂))
      (matMulOrder3Tensor K (a₁ * a₂) (b₁ * b₂) (c₁ * c₂)) := by
  let unmapPair : ∀ {x₁ x₂ y₁ y₂ : Nat},
      Fin ((x₁ * y₁) * (x₂ * y₂)) → Fin ((x₁ * x₂) * (y₁ * y₂)) := fun {x₁ x₂ y₁ y₂} z =>
    let p1 := finProdFinEquiv.symm (fstIdx z)
    let p2 := finProdFinEquiv.symm (sndIdx z)
    finProdFinEquiv (finProdFinEquiv (p1.1, p2.1), finProdFinEquiv (p1.2, p2.2))
  refine curveDegeneratesTo_of_coordMap
    (fun m => match m with | ⟨0, _⟩ => unmapPair | ⟨1, _⟩ => unmapPair | ⟨2, _⟩ => unmapPair)
    fun idx => ?_
  simp only [matMulOrder3Tensor, ofTensor3, matMulTensor, kronTensor]
  set x0 : Fin ((a₁ * b₁) * (a₂ * b₂)) := idx 0
  set x1 : Fin ((b₁ * c₁) * (b₂ * c₂)) := idx 1
  set x2 : Fin ((a₁ * c₁) * (a₂ * c₂)) := idx 2
  change (if (finProdFinEquiv.symm (fstIdx x0)).1 = (finProdFinEquiv.symm (fstIdx x2)).1 ∧
        (finProdFinEquiv.symm (fstIdx x0)).2 = (finProdFinEquiv.symm (fstIdx x1)).1 ∧
        (finProdFinEquiv.symm (fstIdx x1)).2 = (finProdFinEquiv.symm (fstIdx x2)).2 then
        (1 : K) else 0) *
      (if (finProdFinEquiv.symm (sndIdx x0)).1 = (finProdFinEquiv.symm (sndIdx x2)).1 ∧
        (finProdFinEquiv.symm (sndIdx x0)).2 = (finProdFinEquiv.symm (sndIdx x1)).1 ∧
        (finProdFinEquiv.symm (sndIdx x1)).2 = (finProdFinEquiv.symm (sndIdx x2)).2 then
        1 else 0) =
      if (finProdFinEquiv.symm (unmapPair x0)).1 = (finProdFinEquiv.symm (unmapPair x2)).1 ∧
        (finProdFinEquiv.symm (unmapPair x0)).2 = (finProdFinEquiv.symm (unmapPair x1)).1 ∧
        (finProdFinEquiv.symm (unmapPair x1)).2 = (finProdFinEquiv.symm (unmapPair x2)).2
      then 1 else 0
  simp only [unmapPair, Equiv.symm_apply_apply]
  set pA1 := finProdFinEquiv.symm (fstIdx x0)
  set pA2 := finProdFinEquiv.symm (sndIdx x0)
  set pB1 := finProdFinEquiv.symm (fstIdx x1)
  set pB2 := finProdFinEquiv.symm (sndIdx x1)
  set pC1 := finProdFinEquiv.symm (fstIdx x2)
  set pC2 := finProdFinEquiv.symm (sndIdx x2)
  have hiff :
      ((pA1.1 = pC1.1 ∧ pA1.2 = pB1.1 ∧ pB1.2 = pC1.2) ∧
       (pA2.1 = pC2.1 ∧ pA2.2 = pB2.1 ∧ pB2.2 = pC2.2)) ↔
      (finProdFinEquiv (pA1.1, pA2.1) = finProdFinEquiv (pC1.1, pC2.1) ∧
       finProdFinEquiv (pA1.2, pA2.2) = finProdFinEquiv (pB1.1, pB2.1) ∧
       finProdFinEquiv (pB1.2, pB2.2) = finProdFinEquiv (pC1.2, pC2.2)) := by
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩; simp [h1, h2, h3, h4, h5, h6]
    · rintro ⟨h1, h2, h3⟩
      have e1 := Prod.mk.inj (finProdFinEquiv.injective h1)
      have e2 := Prod.mk.inj (finProdFinEquiv.injective h2)
      have e3 := Prod.mk.inj (finProdFinEquiv.injective h3)
      exact ⟨⟨e1.1, e2.1, e3.1⟩, ⟨e1.2, e2.2, e3.2⟩⟩
  by_cases h1 : pA1.1 = pC1.1 ∧ pA1.2 = pB1.1 ∧ pB1.2 = pC1.2
  · by_cases h2 : pA2.1 = pC2.1 ∧ pA2.2 = pB2.1 ∧ pB2.2 = pC2.2
    · rw [ite_eq_left h1, ite_eq_left h2, mul_one, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, mul_zero,
        ite_eq_right (fun h => h2 (hiff.mpr h).2)]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 (hiff.mpr h).1)]

/-- Matrix-multiplication Kronecker power equivalence in both directions. -/
theorem matMulOrder3Tensor_kronPow_degen {K : Type*} [CommRing K] (a b c : Nat) :
    ∀ N : Nat,
      CurveDegeneratesTo (matMulOrder3Tensor K (a ^ N) (b ^ N) (c ^ N))
        (kronPow (matMulOrder3Tensor K a b c) N)
  | 0 => curveDegeneratesTo_of_coordMap (fun _ _ => ⟨0, by simp⟩) fun idx => by
      simp only [matMulOrder3Tensor, ofTensor3, matMulTensor, kronPow]
      have h0 : (finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
          (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
          (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2 := by
        have ha0 := (finProdFinEquiv.symm (idx 0)).1.isLt
        have ha2 := (finProdFinEquiv.symm (idx 2)).1.isLt
        have hb0 := (finProdFinEquiv.symm (idx 0)).2.isLt
        have hb1 := (finProdFinEquiv.symm (idx 1)).1.isLt
        have hc1 := (finProdFinEquiv.symm (idx 1)).2.isLt
        have hc2 := (finProdFinEquiv.symm (idx 2)).2.isLt
        simp only [pow_zero] at ha0 ha2 hb0 hb1 hc1 hc2
        exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
      rw [ite_eq_left h0]
  | N + 1 =>
      curveDegeneratesTo_trans (matMulOrder3Tensor_kron_degen (a ^ N) (b ^ N) (c ^ N) a b c)
        (curveDegeneratesTo_kron (matMulOrder3Tensor_kronPow_degen a b c N)
          (curveDegeneratesTo_refl _))

/-- Converse matrix-multiplication Kronecker power equivalence. -/
theorem matMulOrder3Tensor_kronPow_degen_symm {K : Type*} [CommRing K] (a b c : Nat) :
    ∀ N : Nat,
      CurveDegeneratesTo (kronPow (matMulOrder3Tensor K a b c) N)
        (matMulOrder3Tensor K (a ^ N) (b ^ N) (c ^ N))
  | 0 => by
      have hpos : ∀ m : Fin 3, 0 < ![a ^ 0 * b ^ 0, b ^ 0 * c ^ 0, a ^ 0 * c ^ 0] m := fun m => by
        fin_cases m <;> simp
      refine curveDegeneratesTo_of_coordMap (fun m _ => ⟨0, hpos m⟩) fun _ => ?_
      simp only [matMulOrder3Tensor, ofTensor3, matMulTensor, kronPow]
      refine (ite_eq_left ?_).symm
      have h1 := (finProdFinEquiv.symm (⟨0, hpos 0⟩ : Fin (a ^ 0 * b ^ 0))).1.isLt
      have h2 := (finProdFinEquiv.symm (⟨0, hpos 2⟩ : Fin (a ^ 0 * c ^ 0))).1.isLt
      have h3 := (finProdFinEquiv.symm (⟨0, hpos 0⟩ : Fin (a ^ 0 * b ^ 0))).2.isLt
      have h4 := (finProdFinEquiv.symm (⟨0, hpos 1⟩ : Fin (b ^ 0 * c ^ 0))).1.isLt
      have h5 := (finProdFinEquiv.symm (⟨0, hpos 1⟩ : Fin (b ^ 0 * c ^ 0))).2.isLt
      have h6 := (finProdFinEquiv.symm (⟨0, hpos 2⟩ : Fin (a ^ 0 * c ^ 0))).2.isLt
      have ha0 : a ^ 0 = 1 := pow_zero a
      have hb0 : b ^ 0 = 1 := pow_zero b
      have hc0 : c ^ 0 = 1 := pow_zero c
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  | N + 1 =>
      curveDegeneratesTo_trans
        (curveDegeneratesTo_kron (matMulOrder3Tensor_kronPow_degen_symm a b c N)
          (curveDegeneratesTo_refl _))
        (matMulOrder3Tensor_kron_degen_symm (a ^ N) (b ^ N) (c ^ N) a b c)

/-- Cyclic symmetry of `asympBorderRank` for `matMulOrder3Tensor`. -/
theorem matMulOrder3Tensor_cyclic_asymp_le {K : Type*} [CommRing K] (a b c : Nat) :
    asympBorderRank (matMulOrder3Tensor K b c a) ≤
      asympBorderRank (matMulOrder3Tensor K a b c) := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
      invFun := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hdeg : CurveDegeneratesTo (matMulOrder3Tensor K b c a)
      (permuteModes σ (matMulOrder3Tensor K a b c)) := by
    let swapCA : Fin (c * a) → Fin (a * c) := fun x =>
      let p := finProdFinEquiv.symm x; finProdFinEquiv (p.2, p.1)
    let swapBA : Fin (b * a) → Fin (a * b) := fun x =>
      let p := finProdFinEquiv.symm x; finProdFinEquiv (p.2, p.1)
    refine curveDegeneratesTo_of_coordMap
      (fun m => match m with | ⟨0, _⟩ => fun x => x | ⟨1, _⟩ => swapCA | ⟨2, _⟩ => swapBA) fun idx => ?_
    set x0 : Fin (b * c) := idx 0
    set x1 : Fin (c * a) := idx 1
    set x2 : Fin (b * a) := idx 2
    simp only [matMulOrder3Tensor, permuteModes, ofTensor3, matMulTensor]
    change (if (finProdFinEquiv.symm x0).1 = (finProdFinEquiv.symm x2).1 ∧
          (finProdFinEquiv.symm x0).2 = (finProdFinEquiv.symm x1).1 ∧
          (finProdFinEquiv.symm x1).2 = (finProdFinEquiv.symm x2).2 then (1 : K) else 0) =
        if (finProdFinEquiv.symm (swapBA x2)).1 = (finProdFinEquiv.symm (swapCA x1)).1 ∧
          (finProdFinEquiv.symm (swapBA x2)).2 = (finProdFinEquiv.symm x0).1 ∧
          (finProdFinEquiv.symm x0).2 = (finProdFinEquiv.symm (swapCA x1)).2 then 1 else 0
    simp only [swapCA, swapBA, Equiv.symm_apply_apply]
    have hiff :
        ((finProdFinEquiv.symm x0).1 = (finProdFinEquiv.symm x2).1 ∧
          (finProdFinEquiv.symm x0).2 = (finProdFinEquiv.symm x1).1 ∧
          (finProdFinEquiv.symm x1).2 = (finProdFinEquiv.symm x2).2) ↔
        ((finProdFinEquiv.symm x2).2 = (finProdFinEquiv.symm x1).2 ∧
          (finProdFinEquiv.symm x2).1 = (finProdFinEquiv.symm x0).1 ∧
          (finProdFinEquiv.symm x0).2 = (finProdFinEquiv.symm x1).1) := by
      tauto
    by_cases h : (finProdFinEquiv.symm x0).1 = (finProdFinEquiv.symm x2).1 ∧
        (finProdFinEquiv.symm x0).2 = (finProdFinEquiv.symm x1).1 ∧
        (finProdFinEquiv.symm x1).2 = (finProdFinEquiv.symm x2).2
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  exact (asympBorderRank_le_of_degeneratesTo hdeg).trans
    (asympBorderRank_permuteModes_le σ (matMulOrder3Tensor K a b c))

/-- `MaMu(n₁ + 1, 1, n₂ + 1) ⊴ schonhageT1 K n₁ n₂`. -/
theorem matMul_le_schonhageT1 {K : Type*} [CommRing K] (n₁ n₂ : Nat) :
    CurveDegeneratesTo (matMulOrder3Tensor K (n₁ + 1) 1 (n₂ + 1)) (schonhageT1 K n₁ n₂) := by
  let mkLeg : Fin (n₁ + 1) → Fin (n₂ + 1) → MultiIdx ![n₁ + 1, n₂ + 1] :=
    fun i j m => match m with | ⟨0, _⟩ => i | ⟨1, _⟩ => j
  let f0 : Fin ((n₁ + 1) * 1) → Fin (spiderDims ![n₁ + 1, n₂ + 1] 0) := fun x =>
    (finProdFinEquiv.symm x).1
  let f1 : Fin (1 * (n₂ + 1)) → Fin (spiderDims ![n₁ + 1, n₂ + 1] 1) := fun x =>
    (finProdFinEquiv.symm x).2
  have h2eq : (∏ i : Fin 2, (![n₁ + 1, n₂ + 1] : Fin 2 → Nat) i) =
      spiderDims ![n₁ + 1, n₂ + 1] 2 := by simp [Fin.prod_univ_two]
  let f2 : Fin ((n₁ + 1) * (n₂ + 1)) → Fin (spiderDims ![n₁ + 1, n₂ + 1] 2) := fun x =>
    let p := finProdFinEquiv.symm x
    Fin.cast h2eq (spiderCenterEquiv ![n₁ + 1, n₂ + 1] (mkLeg p.1 p.2))
  let f : ∀ m : Fin 3,
      Fin (![(n₁ + 1) * 1, 1 * (n₂ + 1), (n₁ + 1) * (n₂ + 1)] m) →
        Fin (spiderDims ![n₁ + 1, n₂ + 1] m) := fun m =>
    match m with | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2
  refine curveDegeneratesTo_of_coordMap f fun idx => ?_
  simp only [matMulOrder3Tensor, ofTensor3, matMulTensor, schonhageT1, spiderTensor]
  have hcast_eq : Fin.cast Fin.lastCases_last (f (Fin.last 2) (idx (Fin.last 2))) =
      spiderCenterEquiv ![n₁ + 1, n₂ + 1]
        (mkLeg (finProdFinEquiv.symm (idx 2)).1 (finProdFinEquiv.symm (idx 2)).2) := Fin.ext rfl
  rw [hcast_eq]
  have hiff :
      ((finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
        (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
        (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2) ↔
      spiderCenterEquiv ![n₁ + 1, n₂ + 1]
        (fun m : Fin 2 => Fin.cast (Fin.lastCases_castSucc m) (f m.castSucc (idx m.castSucc))) =
      spiderCenterEquiv ![n₁ + 1, n₂ + 1]
        (mkLeg (finProdFinEquiv.symm (idx 2)).1 (finProdFinEquiv.symm (idx 2)).2) := by
    rw [(spiderCenterEquiv ![n₁ + 1, n₂ + 1]).injective.eq_iff]
    constructor
    · rintro ⟨h1, _, h3⟩
      funext m; fin_cases m
      · exact h1
      · exact h3
    · intro heq
      exact ⟨congrFun heq 0, Fin.ext (by omega), congrFun heq 1⟩
  by_cases h : (finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
      (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
      (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- `MaMu(1, n₁ * n₂, 1) ⊴ schonhageT2 K n₁ n₂`. -/
theorem matMul_le_schonhageT2 {K : Type*} [CommRing K] (n₁ n₂ : Nat) :
    CurveDegeneratesTo (matMulOrder3Tensor K 1 (n₁ * n₂) 1) (schonhageT2 K n₁ n₂) := by
  let f0 : Fin (1 * (n₁ * n₂)) → Fin (matrixMode01Dims 3 (n₁ * n₂) 0) := fun x =>
    Fin.cast (by simp [matrixMode01Dims]) (finProdFinEquiv.symm x).2
  let f1 : Fin ((n₁ * n₂) * 1) → Fin (matrixMode01Dims 3 (n₁ * n₂) 1) := fun x =>
    Fin.cast (by simp [matrixMode01Dims]) (finProdFinEquiv.symm x).1
  let f2 : Fin (1 * 1) → Fin (matrixMode01Dims 3 (n₁ * n₂) 2) := fun _ =>
    ⟨0, by simp [matrixMode01Dims]⟩
  refine curveDegeneratesTo_of_coordMap
    (fun m => match m with | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2) fun idx => ?_
  simp only [matMulOrder3Tensor, ofTensor3, matMulTensor, schonhageT2, matrixMode01Tensor, f0, f1,
    Fin.val_cast]
  have hiff :
      ((finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
        (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
        (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2) ↔
      (finProdFinEquiv.symm (idx 0)).2.val = (finProdFinEquiv.symm (idx 1)).1.val := by
    constructor
    · rintro ⟨_, h2, _⟩; exact congrArg Fin.val h2
    · intro h2; exact ⟨Fin.ext (by omega), Fin.ext h2, Fin.ext (by omega)⟩
  by_cases h : (finProdFinEquiv.symm (idx 0)).1 = (finProdFinEquiv.symm (idx 2)).1 ∧
      (finProdFinEquiv.symm (idx 0)).2 = (finProdFinEquiv.symm (idx 1)).1 ∧
      (finProdFinEquiv.symm (idx 1)).2 = (finProdFinEquiv.symm (idx 2)).2
  · rw [ite_eq_left h]
    change (1 : K) = if (finProdFinEquiv.symm (idx 0)).2.val = (finProdFinEquiv.symm (idx 1)).1.val
      then 1 else 0
    rw [ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h]
    change (0 : K) = if (finProdFinEquiv.symm (idx 0)).2.val = (finProdFinEquiv.symm (idx 1)).1.val
      then 1 else 0
    rw [ite_eq_right (mt hiff.mpr h)]

/-- Extracting an upper bound on `tensorExponent (matMulOrder3Tensor K 2 2 2)` from any square
matrix-multiplication asymptotic-rank bound `asympBorderRank (MaMu(M, M, M)) ≤ B` (`2 ≤ M`). -/
theorem tensorExponent_matMul_two_le_div {K : Type*} [Field K] {M : Nat} (hM : 2 ≤ M)
    {B : ℝ} (hB_pos : 0 < B)
    (hbound : asympBorderRank (matMulOrder3Tensor K M M M) ≤ B) :
    tensorExponent (matMulOrder3Tensor K 2 2 2) ≤ Real.logb 2 B / Real.logb 2 (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_ge1 : (1 : ℝ) ≤ Real.logb 2 (M : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hM)
  have hlogM_pos : 0 < Real.logb 2 (M : ℝ) := by linarith
  have hge_one : (1 : ℝ) ≤ asympBorderRank (matMulOrder3Tensor K 2 2 2) := by
    apply le_ciInf
    intro m
    have hne : kronPow (matMulOrder3Tensor K 2 2 2) m.val ≠ 0 := by
      intro hz
      have h0 := congrFun hz (fun i => tupleToPowIdx
        (fun _ : Fin m.val => (⟨0, by fin_cases i <;> decide⟩ : Fin (![2 * 2, 2 * 2, 2 * 2] i))))
      rw [kronPow_apply] at h0
      have hp1 : (∏ _j : Fin m.val,
          matMulOrder3Tensor K 2 2 2
            (fun i => powIdxToTuple (tupleToPowIdx
              (fun _ : Fin m.val =>
                (⟨0, by fin_cases i <;> decide⟩ : Fin (![2 * 2, 2 * 2, 2 * 2] i)))) _j)) =
          (1 : K) := by
        refine Finset.prod_eq_one fun j _ => ?_
        simp only [powIdxToTuple_tupleToPowIdx]
        change (if (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).1 =
              (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).1 ∧
            (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).2 =
              (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).1 ∧
            (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).2 =
              (finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2))).2 then (1 : K) else 0) = 1
        have h00 : finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2)) =
            (⟨0, by decide⟩, ⟨0, by decide⟩) := by decide
        rw [h00]; simp
      rw [hp1] at h0
      exact one_ne_zero h0
    exact Real.one_le_rpow (by exact_mod_cast one_le_curveBorderRankK_of_ne_zero hne)
      (by positivity)
  have hpos2 : 0 < asympBorderRank (matMulOrder3Tensor K 2 2 2) := by linarith
  -- For every t ≥ 1, let s = ⌊t * log₂ M⌋ so 2^s ≤ M^t and s * ω(2) ≤ t * log₂ B.
  have hstep : ∀ t : Nat, 2 ≤ t →
      tensorExponent (matMulOrder3Tensor K 2 2 2) ≤
        ((t : ℝ) / ((t : ℝ) * Real.logb 2 (M : ℝ) - 1)) * Real.logb 2 B := by
    intro t ht
    set s := Nat.floor ((t : ℝ) * Real.logb 2 (M : ℝ))
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hprod_nonneg : 0 ≤ (t : ℝ) * Real.logb 2 (M : ℝ) := by positivity
    have hs_le : (s : ℝ) ≤ (t : ℝ) * Real.logb 2 (M : ℝ) := Nat.floor_le hprod_nonneg
    have hlt_s1 : (t : ℝ) * Real.logb 2 (M : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs_pos_R : (0 : ℝ) < (t : ℝ) * Real.logb 2 (M : ℝ) - 1 := by nlinarith
    have hs_ge1 : 1 ≤ s := by
      have hsR : (0 : ℝ) < (s : ℝ) := by linarith
      have hs0 : 0 < s := by exact_mod_cast hsR
      omega
    have h2s_le_Mt : 2 ^ s ≤ M ^ t := by
      have hreal : ((2 ^ s : Nat) : ℝ) ≤ ((M ^ t : Nat) : ℝ) := by
        have h1 : ((2 ^ s : Nat) : ℝ) = (2 : ℝ) ^ (s : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
        have h2 : ((M ^ t : Nat) : ℝ) = (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (M : ℝ)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hM_pos, Real.rpow_natCast]
          norm_cast
        rw [h1, h2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_le
      exact_mod_cast hreal
    have hdeg : CurveDegeneratesTo (kronPow (matMulOrder3Tensor K 2 2 2) s)
        (kronPow (matMulOrder3Tensor K M M M) t) :=
      curveDegeneratesTo_trans (matMulOrder3Tensor_kronPow_degen_symm 2 2 2 s)
        (curveDegeneratesTo_trans (matMulOrder3Tensor_mono_degen h2s_le_Mt h2s_le_Mt h2s_le_Mt)
          (matMulOrder3Tensor_kronPow_degen M M M t))
    have har : (asympBorderRank (matMulOrder3Tensor K 2 2 2)) ^ s ≤ B ^ t := by
      calc (asympBorderRank (matMulOrder3Tensor K 2 2 2)) ^ s
          = asympBorderRank (kronPow (matMulOrder3Tensor K 2 2 2) s) :=
            (asympBorderRank_kronPow_eq _ hs_ge1).symm
        _ ≤ asympBorderRank (kronPow (matMulOrder3Tensor K M M M) t) :=
            asympBorderRank_le_of_degeneratesTo hdeg
        _ = (asympBorderRank (matMulOrder3Tensor K M M M)) ^ t :=
            asympBorderRank_kronPow_eq _ (by omega)
        _ ≤ B ^ t := pow_le_pow_left₀ (asympBorderRank_nonneg _) hbound t
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hpos2 s) har
    rw [Real.logb_pow, Real.logb_pow] at hlog
    have hB_ge1 : (1 : ℝ) ≤ B := by
      have hBt : (1 : ℝ) ≤ B ^ t := (one_le_pow₀ hge_one).trans har
      by_contra hlt; push Not at hlt
      have : B ^ t < 1 ^ t := pow_lt_pow_left₀ hlt (le_of_lt hB_pos) (by omega)
      rw [one_pow] at this; linarith
    have hlogB_nonneg : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hB_ge1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hdiv_le : tensorExponent (matMulOrder3Tensor K 2 2 2) ≤ ((t : ℝ) / (s : ℝ)) * Real.logb 2 B := by
      unfold tensorExponent
      rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]
      linarith
    have hfrac : (t : ℝ) / (s : ℝ) ≤ (t : ℝ) / ((t : ℝ) * Real.logb 2 (M : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by positivity) hs_pos_R (by linarith)
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right hfrac hlogB_nonneg)
  -- Send t → ∞: t / (t * log₂ M - 1) = 1 / (log₂ M - 1 / t) → 1 / log₂ M.
  have htend_den : Tendsto (fun t : Nat => Real.logb 2 (M : ℝ) - (1 : ℝ) / (t : ℝ))
      atTop (nhds (Real.logb 2 (M : ℝ) - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at htend_den
  have htend_inv : Tendsto (fun t : Nat =>
      ((1 : ℝ) / (Real.logb 2 (M : ℝ) - (1 : ℝ) / (t : ℝ))) * Real.logb 2 B)
      atTop (nhds (((1 : ℝ) / Real.logb 2 (M : ℝ)) * Real.logb 2 B)) :=
    (tendsto_const_nhds.div htend_den (ne_of_gt hlogM_pos)).mul_const _
  rw [one_div_mul_eq_div] at htend_inv
  refine ge_of_tendsto htend_inv (eventually_atTop.mpr ⟨2, fun t ht => ?_⟩)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have heq : (t : ℝ) / ((t : ℝ) * Real.logb 2 (M : ℝ) - 1) =
      (1 : ℝ) / (Real.logb 2 (M : ℝ) - (1 : ℝ) / (t : ℝ)) := by
    field_simp [ht0]
  rw [← heq]
  exact hstep t ht

/-- **Section 2.4 General Schönhage Matrix-Multiplication Exponent Bound:**
For every `1 ≤ n₁, 1 ≤ n₂` and `0 < K' < N`, over every field `K`,
`tensorExponent (matMulOrder3Tensor K 2 2 2)` is bounded above by the exact CGZ20 Section 2.4
formula. -/
theorem schonhage_mamu_exponent_general (K : Type*) [Field K] {n₁ n₂ N K' : Nat}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hK' : 0 < K') (hK'N : K' < N) :
    let r := (n₁ + 1) * (n₂ + 1) + 1
    let M := ((n₁ + 1) ^ K') * ((n₁ * n₂) ^ (N - K')) * ((n₂ + 1) ^ K')
    tensorExponent (matMulOrder3Tensor K 2 2 2) ≤
      (3 * (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ)))) /
        Real.logb 2 (M : ℝ) := by
  intro r M
  have hA : 2 ≤ (n₁ + 1) ^ K' := by
    calc 2 ≤ n₁ + 1 := by omega
      _ = (n₁ + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n₁ + 1) ^ K' := Nat.pow_le_pow_right (by omega) hK'
  have hB1 : 1 ≤ (n₁ * n₂) ^ (N - K') := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  have hC1 : 1 ≤ (n₂ + 1) ^ K' := Nat.one_le_pow _ _ (by omega)
  have hM2 : 2 ≤ M := by
    dsimp only [M]
    calc 2 ≤ (n₁ + 1) ^ K' * 1 * 1 := by omega
      _ ≤ (n₁ + 1) ^ K' * (n₁ * n₂) ^ (N - K') * (n₂ + 1) ^ K' := by gcongr
  set a := (n₁ + 1) ^ K'
  set b := (n₁ * n₂) ^ (N - K')
  set c := (n₂ + 1) ^ K'
  have hmix : CurveDegeneratesTo (matMulOrder3Tensor K a b c)
      (kronTensor (kronPow (schonhageT1 K n₁ n₂) K') (kronPow (schonhageT2 K n₁ n₂) (N - K'))) := by
    have h1 : CurveDegeneratesTo (matMulOrder3Tensor K a 1 c)
        (kronPow (schonhageT1 K n₁ n₂) K') :=
      curveDegeneratesTo_trans (matMulOrder3Tensor_mono_degen le_rfl (by simp) le_rfl)
        (curveDegeneratesTo_trans
          (matMulOrder3Tensor_kronPow_degen (K := K) (n₁ + 1) 1 (n₂ + 1) K')
          (curveDegeneratesTo_kronPow (matMul_le_schonhageT1 (K := K) n₁ n₂) K'))
    have h2 : CurveDegeneratesTo (matMulOrder3Tensor K 1 b 1)
        (kronPow (schonhageT2 K n₁ n₂) (N - K')) :=
      curveDegeneratesTo_trans (matMulOrder3Tensor_mono_degen (by simp) le_rfl (by simp))
        (curveDegeneratesTo_trans
          (matMulOrder3Tensor_kronPow_degen (K := K) 1 (n₁ * n₂) 1 (N - K'))
          (curveDegeneratesTo_kronPow (matMul_le_schonhageT2 (K := K) n₁ n₂) (N - K')))
    have hmul : CurveDegeneratesTo (matMulOrder3Tensor K a b c)
        (kronTensor (matMulOrder3Tensor K a 1 c) (matMulOrder3Tensor K 1 b 1)) :=
      curveDegeneratesTo_trans (matMulOrder3Tensor_mono_degen (by omega) (by omega) (by omega))
        (matMulOrder3Tensor_kron_degen (K := K) a 1 c 1 b 1)
    exact curveDegeneratesTo_trans hmul (curveDegeneratesTo_kron h1 h2)
  set B₁ := ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N
  have hB₁_pos : 0 < B₁ := by
    have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by dsimp [r]; omega)
    positivity
  have hbound_abc : asympBorderRank (matMulOrder3Tensor K a b c) ≤ B₁ :=
    (asympBorderRank_le_of_degeneratesTo hmix).trans
      (cgz20_prop26_exact_asymp (by decide : 2 ≤ 3) (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂)
        hK' hK'N (schonhage_directSum_hasCurveBorderRankKLe n₁ n₂))
  have hbound_bca : asympBorderRank (matMulOrder3Tensor K b c a) ≤ B₁ :=
    (matMulOrder3Tensor_cyclic_asymp_le a b c).trans hbound_abc
  have hbound_cab : asympBorderRank (matMulOrder3Tensor K c a b) ≤ B₁ :=
    (matMulOrder3Tensor_cyclic_asymp_le b c a).trans hbound_bca
  have hM_eq1 : a * b * c = M := rfl
  have hM_eq2 : b * c * a = M := by dsimp [M]; ring
  have hM_eq3 : c * a * b = M := by dsimp [M]; ring
  have hM_degen : CurveDegeneratesTo (matMulOrder3Tensor K M M M)
      (kronTensor (kronTensor (matMulOrder3Tensor K a b c) (matMulOrder3Tensor K b c a))
        (matMulOrder3Tensor K c a b)) := by
    have h1 := matMulOrder3Tensor_kron_degen (K := K) (a * b) (b * c) (c * a) c a b
    have h2 := curveDegeneratesTo_kron (matMulOrder3Tensor_kron_degen (K := K) a b c b c a)
      (curveDegeneratesTo_refl (matMulOrder3Tensor K c a b))
    exact curveDegeneratesTo_trans
      (matMulOrder3Tensor_mono_degen (by omega) (by omega) (by omega))
      (curveDegeneratesTo_trans h1 h2)
  have hbound_M : asympBorderRank (matMulOrder3Tensor K M M M) ≤ B₁ ^ 3 := by
    calc asympBorderRank (matMulOrder3Tensor K M M M)
        ≤ asympBorderRank (kronTensor
            (kronTensor (matMulOrder3Tensor K a b c) (matMulOrder3Tensor K b c a))
            (matMulOrder3Tensor K c a b)) := asympBorderRank_le_of_degeneratesTo hM_degen
      _ ≤ asympBorderRank (kronTensor (matMulOrder3Tensor K a b c) (matMulOrder3Tensor K b c a)) *
            asympBorderRank (matMulOrder3Tensor K c a b) := asympBorderRank_kron_le _ _
      _ ≤ (asympBorderRank (matMulOrder3Tensor K a b c) *
            asympBorderRank (matMulOrder3Tensor K b c a)) *
            asympBorderRank (matMulOrder3Tensor K c a b) :=
          mul_le_mul_of_nonneg_right (asympBorderRank_kron_le _ _) (asympBorderRank_nonneg _)
      _ ≤ (B₁ * B₁) * B₁ := by
          gcongr
          · exact asympBorderRank_nonneg _
          · exact asympBorderRank_nonneg _
      _ = B₁ ^ 3 := by ring
  have hmain := tensorExponent_matMul_two_le_div hM2 (pow_pos hB₁_pos 3) hbound_M
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by dsimp [r]; omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ)) := by positivity
  have hlogB : Real.logb 2 (B₁ ^ 3) =
      3 * (N : ℝ) * (Real.logb 2 (r : ℝ) - binaryEntropy ((K' : ℝ) / (N : ℝ))) := by
    rw [Real.logb_pow, show B₁ = ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N from rfl,
      Real.logb_pow, Real.logb_div (ne_of_gt hr_pos) (ne_of_gt h2pos),
      Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  rwa [hlogB] at hmain

/-- **Section 2.4 Concrete Schönhage Bound (`ω(MaMu(2, 2, 2)) < 2.55`):**
Instantiating `n₁ = n₂ = 3, r = 17, N = 5, K' = 3` proves
`tensorExponent (matMulOrder3Tensor K 2 2 2) < 51 / 20` (`= 2.55`) over every field `K`. -/
theorem schonhage_mamu_two_exponent_lt_255 (K : Type*) [Field K] :
    tensorExponent (matMulOrder3Tensor K 2 2 2) < 51 / 20 := by
  have hgen := schonhage_mamu_exponent_general K (n₁ := 3) (n₂ := 3) (N := 5) (K' := 3)
    (by decide) (by decide) (by decide) (by decide)
  dsimp only at hgen
  have hM_val : ((3 + 1) ^ 3 * (3 * 3) ^ (5 - 3) * (3 + 1) ^ 3 : Nat) = 331776 := by decide
  have hr_val : (3 + 1) * (3 + 1) + 1 = 17 := by decide
  rw [hM_val, hr_val] at hgen
  push_cast at hgen
  refine lt_of_le_of_lt hgen ?_
  have hlogM_pos : (0 : ℝ) < Real.logb 2 (331776 : ℝ) :=
    Real.logb_pos (by norm_num) (by norm_num)
  rw [div_lt_iff₀ hlogM_pos]
  -- Exact rational evaluation of 2^(5 * h(3/5)) = 3125 / 108 via two_pow_mul_binaryEntropy_eq.
  have h2ent := two_pow_mul_binaryEntropy_eq (N := 5) (K := 3) (by decide) (by decide)
  push_cast at h2ent
  have h2ent_val : (2 : ℝ) ^ ((5 : ℝ) * binaryEntropy ((3 : ℝ) / (5 : ℝ))) = 3125 / 108 := by
    rw [h2ent]; norm_num
  have hlog_ent : (5 : ℝ) * binaryEntropy ((3 : ℝ) / (5 : ℝ)) = Real.logb 2 (3125 / 108 : ℝ) := by
    rw [← h2ent_val, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlhs : 3 * (5 : ℝ) * (Real.logb 2 (17 : ℝ) - binaryEntropy ((3 : ℝ) / (5 : ℝ))) =
      3 * Real.logb 2 ((17 ^ 5 * 108 : ℝ) / (3125 : ℝ)) := by
    have h1 : 3 * (5 : ℝ) * (Real.logb 2 (17 : ℝ) - binaryEntropy ((3 : ℝ) / (5 : ℝ))) =
        3 * ((5 : ℝ) * Real.logb 2 (17 : ℝ) - (5 : ℝ) * binaryEntropy ((3 : ℝ) / (5 : ℝ))) := by ring
    rw [h1, hlog_ent]
    have h17 : (5 : ℝ) * Real.logb 2 (17 : ℝ) = Real.logb 2 ((17 : ℝ) ^ (5 : Nat)) := by
      rw [Real.logb_pow]; norm_num
    rw [h17, ← Real.logb_div (by positivity) (by positivity)]
    congr 2; ring
  rw [hlhs]
  have hint : ((17 ^ 5 * 108 : ℝ) ^ (60 : Nat)) < (3125 : ℝ) ^ (60 : Nat) * (331776 : ℝ) ^ (51 : Nat) := by
    norm_num
  have hlog_strict : Real.logb 2 (((17 ^ 5 * 108 : ℝ) / 3125) ^ (60 : Nat)) <
      Real.logb 2 ((331776 : ℝ) ^ (51 : Nat)) := by
    refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
    rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith
  rw [Real.logb_pow, Real.logb_pow] at hlog_strict
  push_cast at hlog_strict
  linarith

/-! ## Section 3: Construction 1 — Repaired Theorem 3.1 (Paper §3) -/

/-- Auxiliary parameter `N = ((n₁ - 1) / 2) * (n₂ - 1) * (n₃ - 1)` in Construction 1. -/
def constr1N (n₁ n₂ n₃ : Nat) : Nat :=
  ((n₁ - 1) / 2) * (n₂ - 1) * (n₃ - 1)

/-- First tensor `T₁` of Construction 1: 3-legged order-4 spider with leg weights
`n₁ + 1, n₂ + 1, n₃ + 1`. -/
noncomputable def constr1T1 (K : Type*) [Zero K] [One K] (n₁ n₂ n₃ : Nat) :
    OrderKTensor K (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1]) :=
  spiderTensor K ![n₁ + 1, n₂ + 1, n₃ + 1]

/-- Second tensor `T₂` of Construction 1: rank-`N` matrix on modes `0, 1` in order-4 space. -/
def constr1T2 (K : Type*) [Zero K] [One K] (n₁ n₂ n₃ : Nat) :
    OrderKTensor K (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) :=
  matrixMode01Tensor K 4 (constr1N n₁ n₂ n₃) (by decide)

/-- Exact border rank of `constr1T1` is `(n₁ + 1) * (n₂ + 1) * (n₃ + 1)`. -/
theorem constr1T1_curveBorderRankK_eq {K : Type*} [Field K] (n₁ n₂ n₃ : Nat) :
    curveBorderRankK (constr1T1 K n₁ n₂ n₃) = (n₁ + 1) * (n₂ + 1) * (n₃ + 1) := by
  rw [constr1T1, spiderTensor_curveBorderRankK_eq, Fin.prod_univ_three]
  rfl

/-- Exact border rank of `constr1T2` is `constr1N n₁ n₂ n₃`. -/
theorem constr1T2_curveBorderRankK_eq {K : Type*} [Field K] (n₁ n₂ n₃ : Nat) :
    curveBorderRankK (constr1T2 K n₁ n₂ n₃) = constr1N n₁ n₂ n₃ :=
  matrixMode01Tensor_curveBorderRankK_eq (by decide) (constr1N n₁ n₂ n₃)

private noncomputable def constr1Enc (n₁ n₂ n₃ : Nat) :
    (Fin ((n₁ - 1) / 2) × Fin (n₂ - 1)) × Fin (n₃ - 1) ≃ Fin (constr1N n₁ n₂ n₃) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin (n₃ - 1)))).trans finProdFinEquiv

private noncomputable def constr1Z0 (K : Type*) [CommRing K] (n₁ n₂ n₃ m₁ m₂ m₃ : Nat)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1))
    (x : Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
      (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) 0)) : Polynomial K :=
  if _hx : x.val < n₁ + 1 then
    if x.val = i₁.val then 1 else 0
  else
    let p := (constr1Enc n₁ n₂ n₃).symm ⟨x.val - (n₁ + 1), by
      have := x.isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
    if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃ then
      if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃.val
      then Polynomial.X else 0
    else if m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
        1 ≤ i₃.val ∧ i₃.val ≤ m₃ then
      if m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃.val
      then Polynomial.X else 0
    else if i₁.val = n₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ i₃.val = n₃ then
      if p.1.2.val + 1 = i₂.val then Polynomial.X else 0
    else if i₁.val = 0 ∧ 1 ≤ i₂.val ∧ 1 ≤ i₃.val then
      if p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃.val then -(2 : Polynomial K) * Polynomial.X
      else if p.1.2.val + 1 = i₂.val ∧ i₃.val = n₃ then -Polynomial.X else 0
    else 0

private noncomputable def constr1Z1 (K : Type*) [CommRing K] (n₁ n₂ n₃ m₁ m₂ m₃ : Nat)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1))
    (y : Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
      (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) 1)) : Polynomial K :=
  if _hy : y.val < n₂ + 1 then
    if y.val = i₂.val then 1 else 0
  else
    let q := (constr1Enc n₁ n₂ n₃).symm ⟨y.val - (n₂ + 1), by
      have := y.isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
    if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃ then
      if q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃.val
      then Polynomial.X else 0
    else if m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
        1 ≤ i₃.val ∧ i₃.val ≤ m₃ then
      if m₁ + q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃.val
      then -Polynomial.X else 0
    else if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃.val = n₃ then
      if q.1.1.val + 1 = i₁.val then Polynomial.X else 0
    else if 1 ≤ i₁.val ∧ i₂.val = 0 ∧ 1 ≤ i₃.val then
      if q.1.1.val + 1 = i₁.val ∧ q.2.val + 1 = i₃.val then -Polynomial.X
      else if m₁ + q.1.1.val + 1 = i₁.val ∧ q.2.val + 1 = i₃.val then Polynomial.X
      else if q.1.1.val + 1 = i₁.val ∧ i₃.val = n₃ then -Polynomial.X else 0
    else 0

private noncomputable def constr1Z2 (K : Type*) [CommRing K] (n₁ n₂ n₃ m₁ m₂ m₃ : Nat)
    (i₁ : Fin (n₁ + 1)) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1))
    (z : Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
      (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) 2)) : Polynomial K :=
  if _hz : z.val < n₃ + 1 then
    if z.val = i₃.val then 1 else 0
  else
    if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃ then
      Polynomial.X
    else if i₁.val = n₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ i₃.val = n₃ then
      -Polynomial.X
    else if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃.val = n₃ then
      -Polynomial.X
    else if 1 ≤ i₁.val ∧ 1 ≤ i₂.val ∧ i₃.val = 0 then
      if i₁.val ≤ m₁ ∧ i₂.val ≤ m₂ then -(m₃ : Polynomial K) * Polynomial.X
      else if i₁.val = n₁ ∧ i₂.val ≤ m₂ then Polynomial.X
      else if i₁.val ≤ m₁ ∧ i₂.val = n₂ then Polynomial.X else 0
    else 0

private theorem fin_val_ne_of_ne_mk {n a : Nat} {ha : a < n} {i : Fin n} (h : i ≠ ⟨a, ha⟩) : a ≠ i.val :=
  fun heq => h (Fin.ext heq.symm)

private abbrev Constr1SliceIdx (n₁ n₂ n₃ : Nat) : Type :=
  MultiIdx (fun m : Fin 3 => directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
    (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) m.castSucc)

private theorem constr1_block5_zero {K : Type*} [CommRing K] {n₁ n₂ n₃ : Nat}
    (hn₁ : 3 ≤ n₁) (hodd : Odd n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    (idx : Constr1SliceIdx n₁ n₂ n₃)
    (hx : ¬ (idx 0).val < n₁ + 1) (hy : (idx 1).val < n₂ + 1) (hz : (idx 2).val < n₃ + 1) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      constr1Z0 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 0) *
        constr1Z1 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 1) *
        constr1Z2 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 2)) = 0 := by
  classical
  set m₁ := (n₁ - 1) / 2; set m₂ := n₂ - 1; set m₃ := n₃ - 1
  have ⟨hm₁_eq, hm₁_pos, hm₂_eq, hm₃_eq⟩ :
      2 * m₁ + 1 = n₁ ∧ 1 ≤ m₁ ∧ m₂ + 1 = n₂ ∧ m₃ + 1 = n₃ :=
    ⟨by rcases hodd with ⟨k, rfl⟩; dsimp [m₁]; omega, by omega, by omega, by omega⟩
  let Z0 := constr1Z0 K n₁ n₂ n₃ m₁ m₂ m₃; let Z1 := constr1Z1 K n₁ n₂ n₃ m₁ m₂ m₃
  let Z2 := constr1Z2 K n₁ n₂ n₃ m₁ m₂ m₃
  let i₂₀ : Fin (n₂ + 1) := ⟨(idx 1).val, hy⟩
  let i₃₀ : Fin (n₃ + 1) := ⟨(idx 2).val, hz⟩
  have hcollapse :
      (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
      ∑ i₁ : Fin (n₁ + 1), Z0 i₁ i₂₀ i₃₀ (idx 0) := by
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single i₂₀]
    · rw [Finset.sum_eq_single i₃₀]
      · simp only [Z1, Z2, constr1Z1, constr1Z2, dite_eq_left hy, dite_eq_left hz, i₂₀, i₃₀,
        ↓reduceIte, mul_one]
      · intro i₃ _ hne; simp only [Z2, constr1Z2, dite_eq_left hz, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i₂ _ hne; refine Finset.sum_eq_zero fun i₃ _ => by
        simp only [Z1, constr1Z1, dite_eq_left hy, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse]
  set p := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 0).val - (n₁ + 1), by
    have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
  simp only [Z0, constr1Z0, dite_eq_right hx]
  by_cases hA : p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val
  · let ip1 : Fin (n₁ + 1) := ⟨p.1.1.val + 1, by omega⟩
    let ip2 : Fin (n₁ + 1) := ⟨m₁ + p.1.1.val + 1, by omega⟩
    let i0 : Fin (n₁ + 1) := ⟨0, Nat.zero_lt_succ _⟩
    have hval : ∀ i₁ : Fin (n₁ + 1),
        (if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
           if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val
           then (Polynomial.X : Polynomial K) else 0
         else if m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
             1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
           if m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val
           then Polynomial.X else 0
         else if i₁.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃₀.val = n₃ then
           if p.1.2.val + 1 = i₂₀.val then Polynomial.X else 0
         else if i₁.val = 0 ∧ 1 ≤ i₂₀.val ∧ 1 ≤ i₃₀.val then
           if p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val then -(2 : Polynomial K) * Polynomial.X
           else if p.1.2.val + 1 = i₂₀.val ∧ i₃₀.val = n₃ then -Polynomial.X else 0
         else 0) =
        (if i₁ = ip1 then Polynomial.X else 0) +
          (if i₁ = ip2 then Polynomial.X else 0) +
          (if i₁ = i0 then -(2 : Polynomial K) * Polynomial.X else 0) := by
      intro i₁
      have hi2 : 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ := ⟨by omega, by omega⟩
      have hi3 : 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ := ⟨by omega, by omega⟩
      have hne_n3 : i₃₀.val ≠ n₃ := by omega
      have hne12 : ip1 ≠ ip2 := by intro h; have := congrArg Fin.val h; simp [ip1, ip2] at this; omega
      have hne10 : ip1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [ip1, i0] at this
      have hne20 : ip2 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [ip2, i0] at this
      by_cases h1 : i₁ = ip1
      · subst h1
        have hi : 1 ≤ ip1.val ∧ ip1.val ≤ m₁ := ⟨by simp [ip1], by have := p.1.1.isLt; simp [ip1]; omega⟩
        have hip : p.1.1.val + 1 = ip1.val := rfl
        rw [ite_eq_left rfl, ite_eq_right hne12, ite_eq_right hne10, add_zero, add_zero]
        simp [hi.1, hi.2, hi2.1, hi2.2, hi3.1, hi3.2, hip, hA.1, hA.2]
      · by_cases h2 : i₁ = ip2
        · subst h2
          have hm : ¬ ip2.val ≤ m₁ := by simp [ip2]
          have hm' : m₁ + 1 ≤ ip2.val ∧ ip2.val ≤ 2 * m₁ :=
            ⟨by simp [ip2], by have := p.1.1.isLt; simp [ip2]; omega⟩
          have hip : m₁ + p.1.1.val + 1 = ip2.val := rfl
          rw [ite_eq_right hne12.symm, ite_eq_left rfl, ite_eq_right hne20, zero_add, add_zero]
          simp [hm, hm'.1, hm'.2, hi2.1, hi2.2, hi3.1, hi3.2, hip, hA.1, hA.2]
        · by_cases h0 : i₁ = i0
          · subst h0
            have hc1 : ¬ (1 ≤ i0.val ∧ i0.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := by simp [i0]
            have hc2 : ¬ (m₁ + 1 ≤ i0.val ∧ i0.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := by simp [i0]
            have hc3 : ¬ (i0.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃₀.val = n₃) := by
              simp [i0]; omega
            have hc4 : i0.val = 0 ∧ 1 ≤ i₂₀.val ∧ 1 ≤ i₃₀.val := ⟨rfl, hi2.1, hi3.1⟩
            rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
              ite_eq_left hA, ite_eq_right hne10.symm, ite_eq_right hne20.symm, ite_eq_left rfl,
              zero_add, zero_add]
          · have e1 : p.1.1.val + 1 ≠ i₁.val := fun h => h1 (Fin.ext h.symm)
            have e2 : m₁ + p.1.1.val + 1 ≠ i₁.val := fun h => h2 (Fin.ext h.symm)
            have e0 : i₁.val ≠ 0 := fun h => h0 (Fin.ext h)
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h0, add_zero, add_zero]
            simp only [e1, e2, hne_n3, e0, false_and, and_false, ↓reduceIte]
            by_cases c1 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃
            · rw [ite_eq_left c1]
            · rw [ite_eq_right c1]
              by_cases c2 : m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                  1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ <;> simp [c2]
    rw [Finset.sum_congr rfl fun i₁ _ => hval i₁]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  · by_cases hB : p.1.2.val + 1 = i₂₀.val ∧ i₃₀.val = n₃
    · let iN : Fin (n₁ + 1) := ⟨n₁, Nat.lt_succ_self _⟩
      let i0 : Fin (n₁ + 1) := ⟨0, Nat.zero_lt_succ _⟩
      have hne : iN ≠ i0 := by intro h; have := congrArg Fin.val h; simp [iN, i0] at this; omega
      have hval : ∀ i₁ : Fin (n₁ + 1),
          (if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
             if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val
             then (Polynomial.X : Polynomial K) else 0
           else if m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
               1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
             if m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val
             then Polynomial.X else 0
           else if i₁.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃₀.val = n₃ then
             if p.1.2.val + 1 = i₂₀.val then Polynomial.X else 0
           else if i₁.val = 0 ∧ 1 ≤ i₂₀.val ∧ 1 ≤ i₃₀.val then
             if p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val then -(2 : Polynomial K) * Polynomial.X
             else if p.1.2.val + 1 = i₂₀.val ∧ i₃₀.val = n₃ then -Polynomial.X else 0
           else 0) =
          (if i₁ = iN then Polynomial.X else 0) + (if i₁ = i0 then -Polynomial.X else 0) := by
        intro i₁
        have hnotm3 : ¬ i₃₀.val ≤ m₃ := by omega
        have hi2 : 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ := ⟨by omega, by omega⟩
        have hi3 : 1 ≤ i₃₀.val := by omega
        by_cases hN : i₁ = iN
        · subst hN
          have hc1 : ¬ (1 ≤ iN.val ∧ iN.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
              1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
          have hc2 : ¬ (m₁ + 1 ≤ iN.val ∧ iN.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
              1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
          have hc3 : iN.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃₀.val = n₃ :=
            ⟨rfl, hi2.1, hi2.2, hB.2⟩
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, ite_eq_left hB.1,
            ite_eq_left rfl, ite_eq_right hne, add_zero]
        · by_cases h0 : i₁ = i0
          · subst h0
            have hc1 : ¬ (1 ≤ i0.val ∧ i0.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
            have hc2 : ¬ (m₁ + 1 ≤ i0.val ∧ i0.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
            have hc3 : ¬ (i0.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃₀.val = n₃) := by
              simp [i0]; omega
            have hc4 : i0.val = 0 ∧ 1 ≤ i₂₀.val ∧ 1 ≤ i₃₀.val := ⟨rfl, hi2.1, hi3⟩
            rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
              ite_eq_right hA, ite_eq_left hB, ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
          · have eN : i₁.val ≠ n₁ := fun h => hN (Fin.ext h)
            have e0 : i₁.val ≠ 0 := fun h => h0 (Fin.ext h)
            rw [ite_eq_right hN, ite_eq_right h0, add_zero]
            simp only [hnotm3, eN, e0, false_and, and_false, ↓reduceIte]
      rw [Finset.sum_congr rfl fun i₁ _ => hval i₁]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    · refine Finset.sum_eq_zero fun i₁ _ => ?_
      change (if 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
          if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val
          then (Polynomial.X : Polynomial K) else 0
        else if m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
            1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
          if m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val
          then Polynomial.X else 0
        else if i₁.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃₀.val = n₃ then
          if p.1.2.val + 1 = i₂₀.val then Polynomial.X else 0
        else if i₁.val = 0 ∧ 1 ≤ i₂₀.val ∧ 1 ≤ i₃₀.val then
          if p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃₀.val then -(2 : Polynomial K) * Polynomial.X
          else if p.1.2.val + 1 = i₂₀.val ∧ i₃₀.val = n₃ then -Polynomial.X else 0
        else 0) = 0
      simp only [hA, hB, and_false, ↓reduceIte]
      by_cases c3 : i₁.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃₀.val = n₃
      · have hp2 : ¬ p.1.2.val + 1 = i₂₀.val := fun h => hB ⟨h, c3.2.2.2⟩
        simp only [hp2, ↓reduceIte, ite_self]
      · simp only [c3, ↓reduceIte, ite_self]

private theorem constr1_block6_zero {K : Type*} [CommRing K] {n₁ n₂ n₃ : Nat}
    (hn₁ : 3 ≤ n₁) (hodd : Odd n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    (idx : Constr1SliceIdx n₁ n₂ n₃)
    (hx : ¬ (idx 0).val < n₁ + 1) (hy : (idx 1).val < n₂ + 1) (hz : ¬ (idx 2).val < n₃ + 1) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      constr1Z0 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 0) *
        constr1Z1 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 1) *
        constr1Z2 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 2)) = 0 := by
  classical
  set m₁ := (n₁ - 1) / 2; set m₂ := n₂ - 1; set m₃ := n₃ - 1
  have ⟨hm₁_eq, hm₁_pos, hm₂_eq, hm₃_eq⟩ :
      2 * m₁ + 1 = n₁ ∧ 1 ≤ m₁ ∧ m₂ + 1 = n₂ ∧ m₃ + 1 = n₃ :=
    ⟨by rcases hodd with ⟨k, rfl⟩; dsimp [m₁]; omega, by omega, by omega, by omega⟩
  let Z0 := constr1Z0 K n₁ n₂ n₃ m₁ m₂ m₃; let Z1 := constr1Z1 K n₁ n₂ n₃ m₁ m₂ m₃
  let Z2 := constr1Z2 K n₁ n₂ n₃ m₁ m₂ m₃
  let i₂₀ : Fin (n₂ + 1) := ⟨(idx 1).val, hy⟩
  have hcollapse :
      (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
      ∑ i₁ : Fin (n₁ + 1), ∑ i₃ : Fin (n₃ + 1), Z0 i₁ i₂₀ i₃ (idx 0) * Z2 i₁ i₂₀ i₃ (idx 2) := by
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single i₂₀]
    · refine Finset.sum_congr rfl fun i₃ _ => by
        simp only [Z1, constr1Z1, dite_eq_left hy, i₂₀, ↓reduceIte, mul_one]
    · intro i₂ _ hne; refine Finset.sum_eq_zero fun i₃ _ => by
        simp only [Z1, constr1Z1, dite_eq_left hy, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse]
  set p := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 0).val - (n₁ + 1), by
    have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
  by_cases hp2 : p.1.2.val + 1 = i₂₀.val
  · let ipos : Fin (n₁ + 1) := ⟨p.1.1.val + 1, by omega⟩
    let kpos : Fin (n₃ + 1) := ⟨p.2.val + 1, by omega⟩
    let iN : Fin (n₁ + 1) := ⟨n₁, Nat.lt_succ_self _⟩
    let kN : Fin (n₃ + 1) := ⟨n₃, Nat.lt_succ_self _⟩
    have hval : ∀ i₁ i₃, Z0 i₁ i₂₀ i₃ (idx 0) * Z2 i₁ i₂₀ i₃ (idx 2) =
        (if i₁ = ipos ∧ i₃ = kpos then Polynomial.X ^ 2 else 0) +
          (if i₁ = iN ∧ i₃ = kN then -(Polynomial.X ^ 2) else 0) := by
      intro i₁ i₃
      simp only [Z0, Z2, constr1Z0, constr1Z2, dite_eq_right hx, dite_eq_right hz]
      have hi2 : 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ := ⟨by omega, by omega⟩
      have hne_n2 : i₂₀.val ≠ n₂ := by omega
      by_cases h1 : i₁ = ipos ∧ i₃ = kpos
      · rcases h1 with ⟨rfl, rfl⟩
        have hneN : ¬ (ipos = iN ∧ kpos = kN) := by
          rintro ⟨h, _⟩; have := congrArg Fin.val h; simp [ipos, iN] at this; omega
        have hi : 1 ≤ ipos.val ∧ ipos.val ≤ m₁ := ⟨by simp [ipos], by have := p.1.1.isLt; simp [ipos]; omega⟩
        have hk : 1 ≤ kpos.val ∧ kpos.val ≤ m₃ := ⟨by simp [kpos], by have := p.2.isLt; simp [kpos]; omega⟩
        simp [hi.1, hi.2, hi2.1, hi2.2, hk.1, hk.2, hp2, ipos, kpos, hneN, sq, p]
      · by_cases h2 : i₁ = iN ∧ i₃ = kN
        · rcases h2 with ⟨rfl, rfl⟩
          have hnotm1 : ¬ iN.val ≤ m₁ := by simp [iN]; omega
          have hnot2m1 : ¬ iN.val ≤ 2 * m₁ := by simp [iN]; omega
          have hnotm3 : ¬ kN.val ≤ m₃ := by simp [kN]; omega
          simp [hi2.1, hi2.2, hnotm1, hnot2m1, hnotm3, hp2, iN, kN, h1, p]
          ring
        · have hne1 : ¬ (p.1.1.val + 1 = i₁.val ∧ p.2.val + 1 = i₃.val) := fun ⟨a, b⟩ =>
            h1 ⟨Fin.ext a.symm, Fin.ext b.symm⟩
          have hne2 : ¬ (i₁.val = n₁ ∧ i₃.val = n₃) := fun ⟨a, b⟩ =>
            h2 ⟨Fin.ext a, Fin.ext b⟩
          have hne_z0 : ¬ (p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃.val) :=
            fun h => hne1 ⟨h.1, h.2.2⟩
          rw [ite_eq_right h1, ite_eq_right h2, add_zero]
          by_cases c1 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃
          · rw [ite_eq_left c1]
            change (if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃.val
              then (Polynomial.X : Polynomial K) else 0) * _ = 0
            rw [ite_eq_right hne_z0, zero_mul]
          · by_cases c2 : i₁.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃.val = n₃
            · exact absurd ⟨c2.1, c2.2.2.2⟩ hne2
            · by_cases c3 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ i₃.val = n₃
              · exact absurd c3.2.2.1 hne_n2
              · by_cases c4 : 1 ≤ i₁.val ∧ 1 ≤ i₂₀.val ∧ i₃.val = 0
                · have hnot3 : ¬ 1 ≤ i₃.val := by omega
                  have hne0 : i₁.val ≠ 0 := by omega
                  simp only [c2, hnot3, hne0, false_and, and_false, ↓reduceIte, zero_mul]
                · simp only [c1, c2, c3, c4, ↓reduceIte, mul_zero]
    simp_rw [hval, Finset.sum_add_distrib]
    have s1 : (∑ i₁ : Fin (n₁ + 1), ∑ i₃ : Fin (n₃ + 1),
        if i₁ = ipos ∧ i₃ = kpos then (Polynomial.X : Polynomial K) ^ 2 else 0) =
        Polynomial.X ^ 2 := by simp [ite_and]
    have s2 : (∑ i₁ : Fin (n₁ + 1), ∑ i₃ : Fin (n₃ + 1),
        if i₁ = iN ∧ i₃ = kN then -((Polynomial.X : Polynomial K) ^ 2) else 0) =
        -(Polynomial.X ^ 2) := by simp [ite_and]
    rw [s1, s2]; ring
  · refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₃ _ => ?_
    have hnot1 : ¬ (p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂₀.val ∧ p.2.val + 1 = i₃.val) :=
      fun h => hp2 h.2.1
    by_cases c1 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃
    · have hZ0 : Z0 i₁ i₂₀ i₃ (idx 0) = 0 := by
        simp only [Z0, constr1Z0, dite_eq_right hx]
        rw [ite_eq_left c1]
        exact ite_eq_right hnot1
      rw [hZ0, zero_mul]
    · by_cases c2 : i₁.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃.val = n₃
      · have hZ0 : Z0 i₁ i₂₀ i₃ (idx 0) = 0 := by
          simp only [Z0, constr1Z0, dite_eq_right hx]
          have hnot_m : ¬ (m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
              1 ≤ i₃.val ∧ i₃.val ≤ m₃) := by omega
          rw [ite_eq_right c1, ite_eq_right hnot_m, ite_eq_left c2]
          exact ite_eq_right hp2
        rw [hZ0, zero_mul]
      · by_cases c3 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ i₃.val = n₃
        · have hZ0 : Z0 i₁ i₂₀ i₃ (idx 0) = 0 := by
            simp only [Z0, constr1Z0, dite_eq_right hx]
            have hnot_m : ¬ (m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃.val ∧ i₃.val ≤ m₃) := by omega
            have hne0 : i₁.val ≠ 0 := by omega
            rw [ite_eq_right c1, ite_eq_right hnot_m, ite_eq_right c2,
              ite_eq_right (fun h => hne0 h.1)]
          rw [hZ0, zero_mul]
        · by_cases c4 : 1 ≤ i₁.val ∧ 1 ≤ i₂₀.val ∧ i₃.val = 0
          · have hZ0 : Z0 i₁ i₂₀ i₃ (idx 0) = 0 := by
              simp only [Z0, constr1Z0, dite_eq_right hx]
              have hnot3 : ¬ 1 ≤ i₃.val := by omega
              have hne0 : i₁.val ≠ 0 := by omega
              rw [ite_eq_right c1, ite_eq_right (fun h => hnot3 h.2.2.2.2.1),
                ite_eq_right c2, ite_eq_right (fun h => hne0 h.1)]
            rw [hZ0, zero_mul]
          · have hZ2 : Z2 i₁ i₂₀ i₃ (idx 2) = 0 := by
              simp only [Z2, constr1Z2, dite_eq_right hz]
              rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]
            rw [hZ2, mul_zero]

private theorem constr1_block7_zero {K : Type*} [CommRing K] {n₁ n₂ n₃ : Nat}
    (hn₁ : 3 ≤ n₁) (hodd : Odd n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    (idx : Constr1SliceIdx n₁ n₂ n₃)
    (hx : ¬ (idx 0).val < n₁ + 1) (hy : ¬ (idx 1).val < n₂ + 1) (hz : (idx 2).val < n₃ + 1) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      constr1Z0 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 0) *
        constr1Z1 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 1) *
        constr1Z2 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 2)) = 0 := by
  classical
  set m₁ := (n₁ - 1) / 2; set m₂ := n₂ - 1; set m₃ := n₃ - 1
  have ⟨hm₁_eq, hm₁_pos, hm₂_eq, hm₃_eq⟩ :
      2 * m₁ + 1 = n₁ ∧ 1 ≤ m₁ ∧ m₂ + 1 = n₂ ∧ m₃ + 1 = n₃ :=
    ⟨by rcases hodd with ⟨k, rfl⟩; dsimp [m₁]; omega, by omega, by omega, by omega⟩
  let Z0 := constr1Z0 K n₁ n₂ n₃ m₁ m₂ m₃; let Z1 := constr1Z1 K n₁ n₂ n₃ m₁ m₂ m₃
  let Z2 := constr1Z2 K n₁ n₂ n₃ m₁ m₂ m₃
  let i₃₀ : Fin (n₃ + 1) := ⟨(idx 2).val, hz⟩
  have hcollapse :
      (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
      ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), Z0 i₁ i₂ i₃₀ (idx 0) * Z1 i₁ i₂ i₃₀ (idx 1) := by
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_eq_single i₃₀]
    · simp only [Z2, constr1Z2, dite_eq_left hz, i₃₀, ↓reduceIte, mul_one]
    · intro i₃ _ hne; simp only [Z2, constr1Z2, dite_eq_left hz, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse]
  set p := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 0).val - (n₁ + 1), by
    have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
  set q := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 1).val - (n₂ + 1), by
    have := (idx 1).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
  by_cases hpq : p = q ∧ p.2.val + 1 = i₃₀.val
  · rcases hpq with ⟨hpq_eq, hp3⟩
    let ip1 : Fin (n₁ + 1) := ⟨p.1.1.val + 1, by omega⟩
    let ip2 : Fin (n₁ + 1) := ⟨m₁ + p.1.1.val + 1, by omega⟩
    let jp : Fin (n₂ + 1) := ⟨p.1.2.val + 1, by omega⟩
    have hval : ∀ i₁ i₂, Z0 i₁ i₂ i₃₀ (idx 0) * Z1 i₁ i₂ i₃₀ (idx 1) =
        (if i₁ = ip1 ∧ i₂ = jp then Polynomial.X ^ 2 else 0) +
          (if i₁ = ip2 ∧ i₂ = jp then -(Polynomial.X ^ 2) else 0) := by
      intro i₁ i₂
      simp only [Z0, Z1, constr1Z0, constr1Z1, dite_eq_right hx, dite_eq_right hy]
      have hi3 : 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ := ⟨by omega, by omega⟩
      have hne_n3 : i₃₀.val ≠ n₃ := by omega
      by_cases h1 : i₁ = ip1 ∧ i₂ = jp
      · rcases h1 with ⟨rfl, rfl⟩
        have hne2 : ¬ (ip1 = ip2 ∧ jp = jp) := by
          rintro ⟨h, _⟩; have := congrArg Fin.val h; simp [ip1, ip2] at this; omega
        have hi : 1 ≤ ip1.val ∧ ip1.val ≤ m₁ := ⟨by simp [ip1], by have := p.1.1.isLt; simp [ip1]; omega⟩
        have hj : 1 ≤ jp.val ∧ jp.val ≤ m₂ := ⟨by simp [jp], by have := p.1.2.isLt; simp [jp]; omega⟩
        have hc1 : 1 ≤ ip1.val ∧ ip1.val ≤ m₁ ∧ 1 ≤ jp.val ∧ jp.val ≤ m₂ ∧
            1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ := ⟨hi.1, hi.2, hj.1, hj.2, hi3.1, hi3.2⟩
        have h11 : ip1 = ip1 ∧ jp = jp := ⟨rfl, rfl⟩
        rw [ite_eq_left hc1, ite_eq_left hc1, ite_eq_left h11, ite_eq_right hne2, add_zero]
        change (if p.1.1.val + 1 = ip1.val ∧ p.1.2.val + 1 = jp.val ∧ p.2.val + 1 = i₃₀.val
            then (Polynomial.X : Polynomial K) else 0) *
          (if q.1.1.val + 1 = ip1.val ∧ q.1.2.val + 1 = jp.val ∧ q.2.val + 1 = i₃₀.val
            then Polynomial.X else 0) = Polynomial.X ^ 2
        rw [← hpq_eq, ite_eq_left ⟨rfl, rfl, hp3⟩, sq]
      · by_cases h2 : i₁ = ip2 ∧ i₂ = jp
        · rcases h2 with ⟨rfl, rfl⟩
          have hnotm1 : ¬ ip2.val ≤ m₁ := by simp [ip2]
          have hi : m₁ + 1 ≤ ip2.val ∧ ip2.val ≤ 2 * m₁ :=
            ⟨by simp [ip2], by have := p.1.1.isLt; simp [ip2]; omega⟩
          have hj : 1 ≤ jp.val ∧ jp.val ≤ m₂ := ⟨by simp [jp], by have := p.1.2.isLt; simp [jp]; omega⟩
          have hc1 : ¬ (1 ≤ ip2.val ∧ ip2.val ≤ m₁ ∧ 1 ≤ jp.val ∧ jp.val ≤ m₂ ∧
              1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm1 h.2.1
          have hc2 : m₁ + 1 ≤ ip2.val ∧ ip2.val ≤ 2 * m₁ ∧ 1 ≤ jp.val ∧ jp.val ≤ m₂ ∧
              1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ := ⟨hi.1, hi.2, hj.1, hj.2, hi3.1, hi3.2⟩
          have h22 : ip2 = ip2 ∧ jp = jp := ⟨rfl, rfl⟩
          rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_right hc1, ite_eq_left hc2,
            ite_eq_right h1, ite_eq_left h22, zero_add]
          change (if m₁ + p.1.1.val + 1 = ip2.val ∧ p.1.2.val + 1 = jp.val ∧ p.2.val + 1 = i₃₀.val
              then (Polynomial.X : Polynomial K) else 0) *
            (if m₁ + q.1.1.val + 1 = ip2.val ∧ q.1.2.val + 1 = jp.val ∧ q.2.val + 1 = i₃₀.val
              then -Polynomial.X else 0) = -(Polynomial.X ^ 2)
          rw [← hpq_eq, ite_eq_left ⟨rfl, rfl, hp3⟩, ite_eq_left ⟨rfl, rfl, hp3⟩]
          ring
        · have e1 : ¬ (p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val) := fun ⟨a, b⟩ =>
            h1 ⟨Fin.ext a.symm, Fin.ext b.symm⟩
          have e2 : ¬ (m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val) := fun ⟨a, b⟩ =>
            h2 ⟨Fin.ext a.symm, Fin.ext b.symm⟩
          have hne_z1 : ¬ (p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val) :=
            fun h => e1 ⟨h.1, h.2.1⟩
          have hne_z2 : ¬ (m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val) :=
            fun h => e2 ⟨h.1, h.2.1⟩
          rw [ite_eq_right h1, ite_eq_right h2, add_zero]
          by_cases c1 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃
          · rw [ite_eq_left c1]
            change (if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val
              then (Polynomial.X : Polynomial K) else 0) * _ = 0
            rw [ite_eq_right hne_z1, zero_mul]
          · by_cases c2 : m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃
            · rw [ite_eq_right c1, ite_eq_left c2]
              change (if m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val
                then (Polynomial.X : Polynomial K) else 0) * _ = 0
              rw [ite_eq_right hne_z2, zero_mul]
            · by_cases c3 : i₁.val = 0 ∧ 1 ≤ i₂.val ∧ 1 ≤ i₃₀.val
              · have hnot1 : ¬ 1 ≤ i₁.val := by omega
                simp only [c2, hnot1, hne_n3, false_and, and_false, ↓reduceIte, mul_zero]
              · simp only [c1, c2, hne_n3, c3, and_false, ↓reduceIte, zero_mul]
    simp_rw [hval, Finset.sum_add_distrib]
    have s1 : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1),
        if i₁ = ip1 ∧ i₂ = jp then (Polynomial.X : Polynomial K) ^ 2 else 0) =
        Polynomial.X ^ 2 := by simp [ite_and]
    have s2 : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1),
        if i₁ = ip2 ∧ i₂ = jp then -((Polynomial.X : Polynomial K) ^ 2) else 0) =
        -(Polynomial.X ^ 2) := by simp [ite_and]
    rw [s1, s2]; ring
  · refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => ?_
    simp only [Z0, Z1, constr1Z0, constr1Z1, dite_eq_right hx, dite_eq_right hy]
    have hnot : ¬ ((p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val) ∧
        (q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val)) := by
      rintro ⟨h1, h2⟩
      exact hpq ⟨Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (Fin.ext (by omega)), h1.2.2⟩
    have hnot2 : ¬ ((m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val) ∧
        (m₁ + q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val)) := by
      rintro ⟨h1, h2⟩
      exact hpq ⟨Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (Fin.ext (by omega)), h1.2.2⟩
    by_cases c1 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃
    · rw [ite_eq_left c1, ite_eq_left c1]
      change (if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val
          then (Polynomial.X : Polynomial K) else 0) *
        (if q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
          then Polynomial.X else 0) = 0
      by_cases h1 : p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val
      · have h2 : ¬ (q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val) :=
          fun h2 => hnot ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · by_cases c2 : m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
          1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃
      · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c1, ite_eq_left c2]
        change (if m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val
            then (Polynomial.X : Polynomial K) else 0) *
          (if m₁ + q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
            then -Polynomial.X else 0) = 0
        by_cases h1 : m₁ + p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃₀.val
        · have h2 : ¬ (m₁ + q.1.1.val + 1 = i₁.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val) :=
            fun h2 => hnot2 ⟨h1, h2⟩
          rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · by_cases c3 : i₁.val = n₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ i₃₀.val = n₃
        · have hnot_m1 : ¬ i₁.val ≤ m₁ := by omega
          have hne0 : i₂.val ≠ 0 := by omega
          simp only [c2, hnot_m1, hne0, false_and, and_false, ↓reduceIte, mul_zero]
        · by_cases c4 : i₁.val = 0 ∧ 1 ≤ i₂.val ∧ 1 ≤ i₃₀.val
          · have hnot1 : ¬ 1 ≤ i₁.val := by omega
            simp only [c2, hnot1, false_and, ↓reduceIte, mul_zero]
          · simp only [c1, c2, c3, c4, ↓reduceIte, zero_mul]

private theorem constr1_block8_eq {K : Type*} [CommRing K] {n₁ n₂ n₃ : Nat}
    (hn₁ : 3 ≤ n₁) (hodd : Odd n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    (idx : Constr1SliceIdx n₁ n₂ n₃)
    (hx : ¬ (idx 0).val < n₁ + 1) (hy : ¬ (idx 1).val < n₂ + 1) (hz : ¬ (idx 2).val < n₃ + 1) :
    (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      constr1Z0 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 0) *
        constr1Z1 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 1) *
        constr1Z2 K n₁ n₂ n₃ ((n₁ - 1) / 2) (n₂ - 1) (n₃ - 1) i₁ i₂ i₃ (idx 2)) =
      if (idx 0).val - (n₁ + 1) = (idx 1).val - (n₂ + 1) then Polynomial.X ^ 3 else 0 := by
  classical
  set m₁ := (n₁ - 1) / 2; set m₂ := n₂ - 1; set m₃ := n₃ - 1
  have ⟨hm₁_eq, hm₁_pos, hm₂_eq, hm₃_eq⟩ :
      2 * m₁ + 1 = n₁ ∧ 1 ≤ m₁ ∧ m₂ + 1 = n₂ ∧ m₃ + 1 = n₃ :=
    ⟨by rcases hodd with ⟨k, rfl⟩; dsimp [m₁]; omega, by omega, by omega, by omega⟩
  let Z0 := constr1Z0 K n₁ n₂ n₃ m₁ m₂ m₃; let Z1 := constr1Z1 K n₁ n₂ n₃ m₁ m₂ m₃
  let Z2 := constr1Z2 K n₁ n₂ n₃ m₁ m₂ m₃
  set p := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 0).val - (n₁ + 1), by
    have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
  set q := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 1).val - (n₂ + 1), by
    have := (idx 1).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
  let ipos : Fin (n₁ + 1) := ⟨p.1.1.val + 1, by omega⟩
  let jpos : Fin (n₂ + 1) := ⟨p.1.2.val + 1, by omega⟩
  let kpos : Fin (n₃ + 1) := ⟨p.2.val + 1, by omega⟩
  have hterm : ∀ i₁ i₂ i₃, Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2) =
      if i₁ = ipos ∧ i₂ = jpos ∧ i₃ = kpos ∧ p = q then Polynomial.X ^ 3 else 0 := by
    intro i₁ i₂ i₃
    simp only [Z0, Z1, Z2, constr1Z0, constr1Z1, constr1Z2,
      dite_eq_right hx, dite_eq_right hy, dite_eq_right hz]
    by_cases h1 : i₁ = ipos ∧ i₂ = jpos ∧ i₃ = kpos
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      have hi : 1 ≤ ipos.val ∧ ipos.val ≤ m₁ := ⟨by simp [ipos], by have := p.1.1.isLt; simp [ipos]; omega⟩
      have hj : 1 ≤ jpos.val ∧ jpos.val ≤ m₂ := ⟨by simp [jpos], by have := p.1.2.isLt; simp [jpos]; omega⟩
      have hk : 1 ≤ kpos.val ∧ kpos.val ≤ m₃ := ⟨by simp [kpos], by have := p.2.isLt; simp [kpos]; omega⟩
      have hc1 : 1 ≤ ipos.val ∧ ipos.val ≤ m₁ ∧ 1 ≤ jpos.val ∧ jpos.val ≤ m₂ ∧
          1 ≤ kpos.val ∧ kpos.val ≤ m₃ := ⟨hi.1, hi.2, hj.1, hj.2, hk.1, hk.2⟩
      have hq_iff : (q.1.1.val + 1 = ipos.val ∧ q.1.2.val + 1 = jpos.val ∧ q.2.val + 1 = kpos.val) ↔
          p = q := by
        constructor
        · rintro ⟨a, b, c⟩
          exact Prod.ext (Prod.ext (Fin.ext (by simp [ipos] at a; omega))
            (Fin.ext (by simp [jpos] at b; omega))) (Fin.ext (by simp [kpos] at c; omega))
        · intro hpq; rw [← hpq]; exact ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left hc1, ite_eq_left hc1, ite_eq_left hc1]
      change (if p.1.1.val + 1 = ipos.val ∧ p.1.2.val + 1 = jpos.val ∧ p.2.val + 1 = kpos.val
          then (Polynomial.X : Polynomial K) else 0) *
        (if q.1.1.val + 1 = ipos.val ∧ q.1.2.val + 1 = jpos.val ∧ q.2.val + 1 = kpos.val
          then Polynomial.X else 0) * Polynomial.X = _
      have hp_eq : p.1.1.val + 1 = ipos.val ∧ p.1.2.val + 1 = jpos.val ∧ p.2.val + 1 = kpos.val :=
        ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left hp_eq]
      by_cases hpq : p = q
      · have hrhs : ipos = ipos ∧ jpos = jpos ∧ kpos = kpos ∧ p = q := ⟨rfl, rfl, rfl, hpq⟩
        rw [ite_eq_left (hq_iff.mpr hpq), ite_eq_left hrhs]; ring
      · rw [ite_eq_right (mt hq_iff.mp hpq), ite_eq_right (fun h => hpq h.2.2.2), mul_zero, zero_mul]
    · have hnot : ¬ (p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃.val) :=
        fun ⟨a, b, c⟩ => h1 ⟨Fin.ext a.symm, Fin.ext b.symm, Fin.ext c.symm⟩
      have hrhs : ¬ (i₁ = ipos ∧ i₂ = jpos ∧ i₃ = kpos ∧ p = q) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right hrhs]
      by_cases c1 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃
      · rw [ite_eq_left c1]
        change (if p.1.1.val + 1 = i₁.val ∧ p.1.2.val + 1 = i₂.val ∧ p.2.val + 1 = i₃.val
          then (Polynomial.X : Polynomial K) else 0) * _ * _ = 0
        rw [ite_eq_right hnot, zero_mul, zero_mul]
      · by_cases c2 : i₁.val = n₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ i₃.val = n₃
        · have hnz1 : ¬ (m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
              1 ≤ i₃.val ∧ i₃.val ≤ m₃) := by omega
          have hnz2 : ¬ (1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃.val = n₃) := by omega
          have hnz3 : ¬ (1 ≤ i₁.val ∧ i₂.val = 0 ∧ 1 ≤ i₃.val) := by omega
          simp only [c1, hnz1, hnz2, hnz3, ↓reduceIte, mul_zero, zero_mul]
        · by_cases c3 : 1 ≤ i₁.val ∧ i₁.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃.val = n₃
          · have hnz0 : ¬ (m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                1 ≤ i₃.val ∧ i₃.val ≤ m₃) := by omega
            have hnz1 : ¬ (i₁.val = 0 ∧ 1 ≤ i₂.val ∧ 1 ≤ i₃.val) := by omega
            simp only [c1, c2, hnz0, hnz1, ↓reduceIte, zero_mul]
          · by_cases c4 : 1 ≤ i₁.val ∧ 1 ≤ i₂.val ∧ i₃.val = 0
            · have hnz0 : ¬ (m₁ + 1 ≤ i₁.val ∧ i₁.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                  1 ≤ i₃.val ∧ i₃.val ≤ m₃) := by omega
              have hnz1 : ¬ (i₁.val = 0 ∧ 1 ≤ i₂.val ∧ 1 ≤ i₃.val) := by omega
              simp only [c1, c2, hnz0, hnz1, ↓reduceIte, zero_mul]
            · simp only [c1, c2, c3, c4, ↓reduceIte, mul_zero]
  change (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
      Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) = _
  simp_rw [hterm]
  have hpeq : ((idx 0).val - (n₁ + 1) = (idx 1).val - (n₂ + 1)) ↔ p = q := by
    constructor
    · intro heq; dsimp only [p, q]; congr 1; exact Fin.ext heq
    · intro heq; have := congrArg (fun u => (constr1Enc n₁ n₂ n₃ u).val) heq; simpa [p, q] using this
  by_cases hpq : p = q
  · have hsum : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        if i₁ = ipos ∧ i₂ = jpos ∧ i₃ = kpos ∧ p = q then (Polynomial.X : Polynomial K) ^ 3
        else 0) = Polynomial.X ^ 3 := by simp [hpq, ite_and]
    rw [hsum, ite_eq_left (hpeq.mpr hpq)]
  · have hsum : (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        if i₁ = ipos ∧ i₂ = jpos ∧ i₃ = kpos ∧ p = q then (Polynomial.X : Polynomial K) ^ 3
        else 0) = 0 := by simp [hpq]
    rw [hsum, ite_eq_right (fun h => hpq (hpeq.mp h))]

/-- **Repaired Construction 1 Border-Rank Upper Bound Over Arbitrary `[CommRing K]`:**
Relocates `Z_{101}` to `(n₁, k₂, n₃)` and `Z_{011}` to `(k₁, n₂, n₃)` (strictly disjoint from the
`S₁`-cancellation faces `(i₁, i₂, 0)`), corrects `w¹` to `w²` in `Z_{011}`, and uses exact
characteristic-free `ω¹, ω², ω³` cancellation over any `[CommRing K]`. -/
theorem constr1_directSum_hasCurveBorderRankKLe {K : Type*} [CommRing K] {n₁ n₂ n₃ : Nat}
    (hn₁ : 3 ≤ n₁) (hodd : Odd n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) :
    HasCurveBorderRankKLe (directSum (constr1T1 K n₁ n₂ n₃) (constr1T2 K n₁ n₂ n₃))
      ((n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1) := by
  classical
  set m₁ := (n₁ - 1) / 2
  set m₂ := n₂ - 1
  set m₃ := n₃ - 1
  have hm₁_eq : 2 * m₁ + 1 = n₁ := by
    rcases hodd with ⟨k, rfl⟩
    dsimp [m₁]; omega
  have hm₁_pos : 1 ≤ m₁ := by omega
  have hm₂_eq : m₂ + 1 = n₂ := by omega
  have hm₃_eq : m₃ + 1 = n₃ := by omega
  set P := (n₁ + 1) * (n₂ + 1) * (n₃ + 1)
  have hprod : (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) = P := by
    simp [Fin.prod_univ_three, P]
  have hlast : directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
      (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) (Fin.last 3) = P + 1 := by
    simp [directSumDims, matrixMode01Dims, P]
  let legTriple : Fin P → Fin (n₁ + 1) × Fin (n₂ + 1) × Fin (n₃ + 1) := fun t =>
    let u := (spiderCenterEquiv ![n₁ + 1, n₂ + 1, n₃ + 1]).symm (Fin.cast hprod.symm t)
    (u 0, u 1, u 2)
  let Z0 := constr1Z0 K n₁ n₂ n₃ m₁ m₂ m₃; let Z1 := constr1Z1 K n₁ n₂ n₃ m₁ m₂ m₃
  let Z2 := constr1Z2 K n₁ n₂ n₃ m₁ m₂ m₃
  let Z : Fin P → (m : Fin 3) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
        (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) m.castSucc) → Polynomial K :=
    fun t m =>
      let tr := legTriple t
      match m with
      | ⟨0, _⟩ => Z0 tr.1 tr.2.1 tr.2.2
      | ⟨1, _⟩ => Z1 tr.1 tr.2.1 tr.2.2
      | ⟨2, _⟩ => Z2 tr.1 tr.2.1 tr.2.2
  let Zneg : (m : Fin 3) →
      Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
        (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) m.castSucc) → Polynomial K :=
    fun m x =>
      match m with
      | ⟨0, _⟩ => if x.val < n₁ + 1 then 1 else 0
      | ⟨1, _⟩ => if x.val < n₂ + 1 then 1 else 0
      | ⟨2, _⟩ => if x.val < n₃ + 1 then 1 else 0
  refine hasCurveBorderRankKLe_of_spider_plus_slice_curve (e := 3) hlast
    (directSum (constr1T1 K n₁ n₂ n₃) (constr1T2 K n₁ n₂ n₃)) Z Zneg ?_ ⟨0, ?_⟩
  · intro t idx
    rw [Fin.prod_univ_three, Polynomial.eval_mul, Polynomial.eval_mul]
    set tr := legTriple t
    have h0 : (Z0 tr.1 tr.2.1 tr.2.2 (idx 0)).eval 0 =
        if (idx 0).val < n₁ + 1 ∧ (idx 0).val = tr.1.val then 1 else 0 := by
      by_cases hx : (idx 0).val < n₁ + 1
      · simp only [Z0, constr1Z0, dite_eq_left hx]; simp only [hx, true_and]; split_ifs <;> simp
      · simp only [Z0, constr1Z0, dite_eq_right hx]; simp only [hx, false_and, ↓reduceIte]; split_ifs <;> simp
    have h1 : (Z1 tr.1 tr.2.1 tr.2.2 (idx 1)).eval 0 =
        if (idx 1).val < n₂ + 1 ∧ (idx 1).val = tr.2.1.val then 1 else 0 := by
      by_cases hy : (idx 1).val < n₂ + 1
      · simp only [Z1, constr1Z1, dite_eq_left hy]; simp only [hy, true_and]; split_ifs <;> simp
      · simp only [Z1, constr1Z1, dite_eq_right hy]; simp only [hy, false_and, ↓reduceIte]; split_ifs <;> simp
    have h2 : (Z2 tr.1 tr.2.1 tr.2.2 (idx 2)).eval 0 =
        if (idx 2).val < n₃ + 1 ∧ (idx 2).val = tr.2.2.val then 1 else 0 := by
      by_cases hz : (idx 2).val < n₃ + 1
      · simp only [Z2, constr1Z2, dite_eq_left hz]; simp only [hz, true_and]; split_ifs <;> simp
      · simp only [Z2, constr1Z2, dite_eq_right hz]; simp only [hz, false_and, ↓reduceIte]; split_ifs <;> simp
    change (Z0 tr.1 tr.2.1 tr.2.2 (idx 0)).eval 0 *
        (Z1 tr.1 tr.2.1 tr.2.2 (idx 1)).eval 0 *
        (Z2 tr.1 tr.2.1 tr.2.2 (idx 2)).eval 0 = _
    rw [h0, h1, h2]
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
        (matrixMode01Dims 4 (constr1N n₁ n₂ n₃))) :=
      Fin.lastCases (⟨t.val, by omega⟩ :
        Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
          (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) (Fin.last 3))) idx
    by_cases hlt : (idx 0).val < n₁ + 1 ∧ (idx 1).val < n₂ + 1 ∧ (idx 2).val < n₃ + 1
    · have hall : ∀ m : Fin 4, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m := by
        intro m; fin_cases m
        · exact hlt.1
        · exact hlt.2.1
        · exact hlt.2.2
        · change t.val < ∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i
          rw [hprod]; exact t.isLt
      rw [directSum, dite_eq_left hall]
      simp only [constr1T1, spiderTensor]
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
            congrArg (fun f => (f 1).val) heq,
            congrArg (fun f => (f 2).val) heq⟩
      by_cases e0 : (idx 0).val = tr.1.val
      · by_cases e1 : (idx 1).val = tr.2.1.val
        · by_cases e2 : (idx 2).val = tr.2.2.val
          · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_left ⟨hlt.2.1, e1⟩, ite_eq_left ⟨hlt.2.2, e2⟩,
              mul_one, mul_one, ite_eq_left (hiff.mp ⟨e0, e1, e2⟩)]
          · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_left ⟨hlt.2.1, e1⟩,
              ite_eq_right (fun h => e2 h.2), mul_zero,
              ite_eq_right (fun h => e2 (hiff.mpr h).2.2)]
        · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_right (fun h => e1 h.2), mul_zero, zero_mul,
            ite_eq_right (fun h => e1 (hiff.mpr h).2.1)]
      · rw [ite_eq_right (fun h => e0 h.2), zero_mul, zero_mul,
          ite_eq_right (fun h => e0 (hiff.mpr h).1)]
    · have nh1 : ¬ ∀ m : Fin 4, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m := by
        intro hall; exact hlt ⟨hall 0, hall 1, hall 2⟩
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall
        have h3 := hall (Fin.last 3)
        change (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) ≤ t.val at h3
        rw [hprod] at h3; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2]
      by_cases e0 : (idx 0).val < n₁ + 1
      · by_cases e1 : (idx 1).val < n₂ + 1
        · have e2 : ¬ (idx 2).val < n₃ + 1 := fun h => hlt ⟨e0, e1, h⟩
          simp [e0, e1, e2]
        · simp [e0, e1]
      · simp [e0]
  · intro idx
    simp only [Pi.zero_apply, mul_zero, add_zero]
    let tripleEquiv : Fin (n₁ + 1) × Fin (n₂ + 1) × Fin (n₃ + 1) ≃ Fin P :=
      (Equiv.ofBijective
        (fun p : Fin (n₁ + 1) × Fin (n₂ + 1) × Fin (n₃ + 1) =>
          (fun m : Fin 3 => match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2 :
            MultiIdx ![n₁ + 1, n₂ + 1, n₃ + 1]))
        ⟨fun a b hab => by
          refine Prod.ext (Fin.ext (congrArg (fun f => (f 0).val) hab))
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
      dsimp only [Z]; rw [hlp]
    rw [hsum_reindex, Fin.prod_univ_three]
    change (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) -
        (if (idx 0).val < n₁ + 1 then (1 : Polynomial K) else 0) *
          (if (idx 1).val < n₂ + 1 then 1 else 0) *
          (if (idx 2).val < n₃ + 1 then 1 else 0) = _
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
        (matrixMode01Dims 4 (constr1N n₁ n₂ n₃))) :=
      Fin.lastCases (⟨P, by omega⟩ :
        Fin (directSumDims (spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1])
          (matrixMode01Dims 4 (constr1N n₁ n₂ n₃)) (Fin.last 3))) idx
    have nh1 : ¬ ∀ m : Fin 4, (fidx m).val < spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m := by
      intro hall
      have h3 := hall (Fin.last 3)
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
        simp only [Z0, Z1, Z2, constr1Z0, constr1Z1, constr1Z2,
          dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
        have e0 : (idx 0).val = i₁.val ↔ i₁ = ⟨(idx 0).val, hx⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have e1 : (idx 1).val = i₂.val ↔ i₂ = ⟨(idx 1).val, hy⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have e2 : (idx 2).val = i₃.val ↔ i₃ = ⟨(idx 2).val, hz⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        simp [e0, e1, e2]
      simp only [hterm, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz]
      simp
    · -- Block 2: (V₁, V₂, W₃) — X¹ cancels between Z₁/Z₁₀₁/Z₀₁₁ and Z_{i₁,i₂,0}
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_left hy,
        ite_eq_right hz]
      simp only [mul_zero, sub_zero, map_zero]
      let i₁₀ : Fin (n₁ + 1) := ⟨(idx 0).val, hx⟩
      let i₂₀ : Fin (n₂ + 1) := ⟨(idx 1).val, hy⟩
      have hcollapse :
          (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₃ : Fin (n₃ + 1), Z2 i₁₀ i₂₀ i₃ (idx 2) := by
        rw [Finset.sum_eq_single i₁₀]
        · rw [Finset.sum_eq_single i₂₀]
          · refine Finset.sum_congr rfl fun i₃ _ => by
              simp only [Z0, Z1, constr1Z0, constr1Z1, dite_eq_left hx, dite_eq_left hy, i₁₀, i₂₀,
                ↓reduceIte, one_mul]
          · intro i₂ _ hne; refine Finset.sum_eq_zero fun i₃ _ => by
              simp only [Z1, constr1Z1, dite_eq_left hy, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i₁ _ hne
          refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => by
            simp only [Z0, constr1Z0, dite_eq_left hx, ite_eq_right (fin_val_ne_of_ne_mk hne), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcollapse]
      simp only [Z2, constr1Z2, dite_eq_right hz]
      by_cases hA : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂
      · -- Sum over i₃: 0 gives -(m₃)*X, 1..m₃ each give +X, n₃ gives 0
        have hval : ∀ i₃ : Fin (n₃ + 1),
            (if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃.val ∧ i₃.val ≤ m₃ then (Polynomial.X : Polynomial K)
             else if i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃.val = n₃ then -Polynomial.X
             else if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ i₃.val = n₃ then -Polynomial.X
             else if 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val ∧ i₃.val = 0 then
               if i₁₀.val ≤ m₁ ∧ i₂₀.val ≤ m₂ then -(m₃ : Polynomial K) * Polynomial.X
               else if i₁₀.val = n₁ ∧ i₂₀.val ≤ m₂ then Polynomial.X
               else if i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ then Polynomial.X else 0
             else 0) =
            (if 1 ≤ i₃.val ∧ i₃.val ≤ m₃ then Polynomial.X else 0) +
              (if i₃ = ⟨0, Nat.zero_lt_succ _⟩ then -(m₃ : Polynomial K) * Polynomial.X else 0) := by
          intro i₃
          have hne_n1 : i₁₀.val ≠ n₁ := by omega
          have hne_n2 : i₂₀.val ≠ n₂ := by omega
          by_cases h0 : i₃.val = 0
          · have heq0 : i₃ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
            have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃.val ∧ i₃.val ≤ m₃) := by omega
            have hc2 : ¬ (i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃.val = n₃) := by omega
            have hc3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ i₃.val = n₃) := by omega
            have hc4 : 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val ∧ i₃.val = 0 := ⟨hA.1, hA.2.2.1, h0⟩
            have hnot1 : ¬ (1 ≤ i₃.val ∧ i₃.val ≤ m₃) := by omega
            rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
              ite_eq_left ⟨hA.2.1, hA.2.2.2⟩, ite_eq_right hnot1, ite_eq_left heq0, zero_add]
          · have hne0 : i₃ ≠ ⟨0, Nat.zero_lt_succ _⟩ := fun h => h0 (congrArg Fin.val h)
            by_cases hm : i₃.val ≤ m₃
            · have h1 : 1 ≤ i₃.val := by omega
              simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, h1, hm, hne0, and_self, ↓reduceIte,
                add_zero]
            · simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hm, h0, hne0, hne_n1, hne_n2,
                false_and, and_false, ↓reduceIte, add_zero]
        simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hcard : (Finset.univ.filter fun i₃ : Fin (n₃ + 1) => 1 ≤ i₃.val ∧ i₃.val ≤ m₃).card =
            m₃ := by
          have hbij : (Finset.univ.filter fun i₃ : Fin (n₃ + 1) => 1 ≤ i₃.val ∧ i₃.val ≤ m₃) =
              Finset.image (fun j : Fin m₃ => (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (n₃ + 1)))
                Finset.univ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨x.val - 1, by omega⟩, by ext; dsimp; omega⟩
            · rintro ⟨j, rfl⟩; have := j.isLt; dsimp; omega
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
        ring
      · by_cases hB : i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂
        · -- i₃ = n₃ gives -X, i₃ = 0 gives +X
          let zN : Fin (n₃ + 1) := ⟨n₃, Nat.lt_succ_self _⟩
          let z0 : Fin (n₃ + 1) := ⟨0, Nat.zero_lt_succ _⟩
          have hval : ∀ i₃ : Fin (n₃ + 1),
              (if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                  1 ≤ i₃.val ∧ i₃.val ≤ m₃ then (Polynomial.X : Polynomial K)
               else if i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃.val = n₃ then -Polynomial.X
               else if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ i₃.val = n₃ then -Polynomial.X
               else if 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val ∧ i₃.val = 0 then
                 if i₁₀.val ≤ m₁ ∧ i₂₀.val ≤ m₂ then -(m₃ : Polynomial K) * Polynomial.X
                 else if i₁₀.val = n₁ ∧ i₂₀.val ≤ m₂ then Polynomial.X
                 else if i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ then Polynomial.X else 0
               else 0) =
              (if i₃ = zN then -Polynomial.X else 0) + (if i₃ = z0 then Polynomial.X else 0) := by
            intro i₃
            have hnotm1 : ¬ i₁₀.val ≤ m₁ := by omega
            have h1_i1 : 1 ≤ i₁₀.val := by omega
            have hne0N : zN ≠ z0 := by intro h; have := congrArg Fin.val h; simp [zN, z0] at this; omega
            by_cases hn : i₃ = zN
            · subst hn
              have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                  1 ≤ zN.val ∧ zN.val ≤ m₃) := fun h => hnotm1 h.2.1
              have hc2 : i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ zN.val = n₃ :=
                ⟨hB.1, hB.2.1, hB.2.2, rfl⟩
              rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_left rfl, ite_eq_right hne0N, add_zero]
            · by_cases h0 : i₃ = z0
              · subst h0
                have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                    1 ≤ z0.val ∧ z0.val ≤ m₃) := fun h => hnotm1 h.2.1
                have hc2 : ¬ (i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ z0.val = n₃) := by
                  simp [z0]; omega
                have hc3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ z0.val = n₃) :=
                  fun h => hnotm1 h.2.1
                have hc4 : 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val ∧ z0.val = 0 := ⟨h1_i1, hB.2.1, rfl⟩
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
                  ite_eq_right (fun h => hnotm1 h.1), ite_eq_left ⟨hB.1, hB.2.2⟩,
                  ite_eq_right hne0N.symm, ite_eq_left rfl, zero_add]
              · have hneN : i₃.val ≠ n₃ := fun h => hn (Fin.ext h)
                have hne0 : i₃.val ≠ 0 := fun h => h0 (Fin.ext h)
                simp [hnotm1, hneN, hne0, hn, h0]
          simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        · by_cases hC : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂
          · -- i₃ = n₃ gives -X, i₃ = 0 gives +X
            let zN : Fin (n₃ + 1) := ⟨n₃, Nat.lt_succ_self _⟩
            let z0 : Fin (n₃ + 1) := ⟨0, Nat.zero_lt_succ _⟩
            have hval : ∀ i₃ : Fin (n₃ + 1),
                (if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                    1 ≤ i₃.val ∧ i₃.val ≤ m₃ then (Polynomial.X : Polynomial K)
                 else if i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃.val = n₃ then -Polynomial.X
                 else if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ i₃.val = n₃ then -Polynomial.X
                 else if 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val ∧ i₃.val = 0 then
                   if i₁₀.val ≤ m₁ ∧ i₂₀.val ≤ m₂ then -(m₃ : Polynomial K) * Polynomial.X
                   else if i₁₀.val = n₁ ∧ i₂₀.val ≤ m₂ then Polynomial.X
                   else if i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ then Polynomial.X else 0
                 else 0) =
                (if i₃ = zN then -Polynomial.X else 0) + (if i₃ = z0 then Polynomial.X else 0) := by
              intro i₃
              have hnotm2 : ¬ i₂₀.val ≤ m₂ := by omega
              have h1_i2 : 1 ≤ i₂₀.val := by omega
              have hne_n1 : i₁₀.val ≠ n₁ := by omega
              have hne0N : zN ≠ z0 := by intro h; have := congrArg Fin.val h; simp [zN, z0] at this; omega
              by_cases hn : i₃ = zN
              · subst hn
                have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                    1 ≤ zN.val ∧ zN.val ≤ m₃) := fun h => hnotm2 h.2.2.2.1
                have hc2 : ¬ (i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ zN.val = n₃) :=
                  fun h => hne_n1 h.1
                have hc3 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ zN.val = n₃ :=
                  ⟨hC.1, hC.2.1, hC.2.2, rfl⟩
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, ite_eq_left rfl,
                  ite_eq_right hne0N, add_zero]
              · by_cases h0 : i₃ = z0
                · subst h0
                  have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                      1 ≤ z0.val ∧ z0.val ≤ m₃) := fun h => hnotm2 h.2.2.2.1
                  have hc2 : ¬ (i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ z0.val = n₃) :=
                    fun h => hne_n1 h.1
                  have hc3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ z0.val = n₃) := by
                    simp [z0]; omega
                  have hc4 : 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val ∧ z0.val = 0 := ⟨hC.1, h1_i2, rfl⟩
                  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
                    ite_eq_right (fun h => hnotm2 h.2), ite_eq_right (fun h => hne_n1 h.1),
                    ite_eq_left ⟨hC.2.1, hC.2.2⟩, ite_eq_right hne0N.symm, ite_eq_left rfl,
                    zero_add]
                · have hneN : i₃.val ≠ n₃ := fun h => hn (Fin.ext h)
                  have hne0 : i₃.val ≠ 0 := fun h => h0 (Fin.ext h)
                  simp [hnotm2, hne_n1, hneN, hne0, hn, h0]
            simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          · refine Finset.sum_eq_zero fun i₃ _ => ?_
            have h1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧
                1 ≤ i₃.val ∧ i₃.val ≤ m₃) := fun h => hA ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            have h2 : ¬ (i₁₀.val = n₁ ∧ 1 ≤ i₂₀.val ∧ i₂₀.val ≤ m₂ ∧ i₃.val = n₃) := fun h =>
              hB ⟨h.1, h.2.1, h.2.2.1⟩
            have h3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂₀.val = n₂ ∧ i₃.val = n₃) := fun h =>
              hC ⟨h.1, h.2.1, h.2.2.1⟩
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            by_cases h4 : 1 ≤ i₁₀.val ∧ 1 ≤ i₂₀.val ∧ i₃.val = 0
            · rw [ite_eq_left h4,
                ite_eq_right (fun h => hA ⟨h4.1, h.1, h4.2.1, h.2⟩),
                ite_eq_right (fun h => hB ⟨h.1, h4.2.1, h.2⟩),
                ite_eq_right (fun h => hC ⟨h4.1, h.1, h.2⟩)]
            · rw [ite_eq_right h4]
    · -- Block 3: (V₁, W₂, V₃) — X¹ cancels between Z₁/Z₁₁₀/Z₀₁₁ and Z_{i₁,0,i₃}
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_right hy]
      simp only [mul_zero, zero_mul, sub_zero, map_zero]
      let i₁₀ : Fin (n₁ + 1) := ⟨(idx 0).val, hx⟩
      let i₃₀ : Fin (n₃ + 1) := ⟨(idx 2).val, hz⟩
      have hcollapse :
          (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₂ : Fin (n₂ + 1), Z1 i₁₀ i₂ i₃₀ (idx 1) := by
        rw [Finset.sum_eq_single i₁₀]
        · refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_eq_single i₃₀]
          · simp only [Z0, Z2, constr1Z0, constr1Z2, dite_eq_left hx, dite_eq_left hz, i₁₀, i₃₀, ↓reduceIte,
              one_mul, mul_one]
          · intro i₃ _ hne; simp only [Z2, constr1Z2, dite_eq_left hz, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i₁ _ hne
          refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => by
            simp only [Z0, constr1Z0, dite_eq_left hx, ite_eq_right (fin_val_ne_of_ne_mk hne), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcollapse]
      simp only [Z1, constr1Z1, dite_eq_right hy]
      set q := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 1).val - (n₂ + 1), by
        have := (idx 1).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
      by_cases hA : q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val
      · let jpos : Fin (n₂ + 1) := ⟨q.1.2.val + 1, by omega⟩
        let j0 : Fin (n₂ + 1) := ⟨0, Nat.zero_lt_succ _⟩
        have hne : jpos ≠ j0 := by intro h; have := congrArg Fin.val h; simp [jpos, j0] at this
        have hval : ∀ i₂ : Fin (n₂ + 1),
            (if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
               if q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
               then (Polynomial.X : Polynomial K) else 0
             else if m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
               if m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
               then -Polynomial.X else 0
             else if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃₀.val = n₃ then
               if q.1.1.val + 1 = i₁₀.val then Polynomial.X else 0
             else if 1 ≤ i₁₀.val ∧ i₂.val = 0 ∧ 1 ≤ i₃₀.val then
               if q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val then -Polynomial.X
               else if m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val then Polynomial.X
               else if q.1.1.val + 1 = i₁₀.val ∧ i₃₀.val = n₃ then -Polynomial.X else 0
             else 0) =
            (if i₂ = jpos then Polynomial.X else 0) + (if i₂ = j0 then -Polynomial.X else 0) := by
          intro i₂
          have hi1 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ := ⟨by omega, by omega⟩
          have hi3 : 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ := ⟨by omega, by omega⟩
          have hne_n3 : i₃₀.val ≠ n₃ := by omega
          by_cases h0 : i₂ = j0
          · subst h0
            have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ j0.val ∧ j0.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := by simp [j0]
            have hc2 : ¬ (m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ j0.val ∧ j0.val ≤ m₂ ∧
                1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := by simp [j0]
            have hc3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ j0.val = n₂ ∧ i₃₀.val = n₃) :=
              fun h => hne_n3 h.2.2.2
            have hc4 : 1 ≤ i₁₀.val ∧ j0.val = 0 ∧ 1 ≤ i₃₀.val := ⟨hi1.1, rfl, hi3.1⟩
            rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
              ite_eq_left hA, ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
          · by_cases hp : i₂ = jpos
            · subst hp
              have hj : 1 ≤ jpos.val ∧ jpos.val ≤ m₂ := ⟨by simp [jpos], by have := q.1.2.isLt; simp [jpos]; omega⟩
              have hjv : q.1.2.val + 1 = jpos.val := rfl
              rw [ite_eq_left rfl, ite_eq_right hne, add_zero]
              simp [hi1.1, hi1.2, hj.1, hj.2, hi3.1, hi3.2, hA.1, hjv, hA.2]
            · have hneq : q.1.2.val + 1 ≠ i₂.val := fun h => hp (Fin.ext h.symm)
              have hne0 : i₂.val ≠ 0 := fun h => h0 (Fin.ext h)
              have hnot2 : ¬ m₁ + 1 ≤ i₁₀.val := by omega
              rw [ite_eq_right hp, ite_eq_right h0, add_zero]
              simp only [hneq, hnot2, hne_n3, hne0, false_and, and_false, ↓reduceIte]
              by_cases hc : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                  1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ <;> simp [hc]
        simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      · by_cases hB : m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val
        · let jpos : Fin (n₂ + 1) := ⟨q.1.2.val + 1, by omega⟩
          let j0 : Fin (n₂ + 1) := ⟨0, Nat.zero_lt_succ _⟩
          have hne : jpos ≠ j0 := by intro h; have := congrArg Fin.val h; simp [jpos, j0] at this
          have hval : ∀ i₂ : Fin (n₂ + 1),
              (if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
                 if q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
                 then (Polynomial.X : Polynomial K) else 0
               else if m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                   1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
                 if m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
                 then -Polynomial.X else 0
               else if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃₀.val = n₃ then
                 if q.1.1.val + 1 = i₁₀.val then Polynomial.X else 0
               else if 1 ≤ i₁₀.val ∧ i₂.val = 0 ∧ 1 ≤ i₃₀.val then
                 if q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val then -Polynomial.X
                 else if m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val then Polynomial.X
                 else if q.1.1.val + 1 = i₁₀.val ∧ i₃₀.val = n₃ then -Polynomial.X else 0
               else 0) =
              (if i₂ = jpos then -Polynomial.X else 0) + (if i₂ = j0 then Polynomial.X else 0) := by
            intro i₂
            have hnotm1 : ¬ i₁₀.val ≤ m₁ := by omega
            have hi1 : m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ := ⟨by omega, by omega⟩
            have hi3 : 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ := ⟨by omega, by omega⟩
            by_cases h0 : i₂ = j0
            · subst h0
              have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ j0.val ∧ j0.val ≤ m₂ ∧
                  1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm1 h.2.1
              have hc2 : ¬ (m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ j0.val ∧ j0.val ≤ m₂ ∧
                  1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := by simp [j0]
              have hc3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ j0.val = n₂ ∧ i₃₀.val = n₃) :=
                fun h => hnotm1 h.2.1
              have hc4 : 1 ≤ i₁₀.val ∧ j0.val = 0 ∧ 1 ≤ i₃₀.val := ⟨by omega, rfl, hi3.1⟩
              rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
                ite_eq_right hA, ite_eq_left hB, ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
            · by_cases hp : i₂ = jpos
              · subst hp
                have hj : 1 ≤ jpos.val ∧ jpos.val ≤ m₂ := ⟨by simp [jpos], by have := q.1.2.isLt; simp [jpos]; omega⟩
                have hjv : q.1.2.val + 1 = jpos.val := rfl
                rw [ite_eq_left rfl, ite_eq_right hne, add_zero]
                simp [hnotm1, hi1.1, hi1.2, hj.1, hj.2, hi3.1, hi3.2, hB.1, hjv, hB.2]
              · have hneq : q.1.2.val + 1 ≠ i₂.val := fun h => hp (Fin.ext h.symm)
                have hne0 : i₂.val ≠ 0 := fun h => h0 (Fin.ext h)
                rw [ite_eq_right hp, ite_eq_right h0, add_zero]
                simp only [hnotm1, hneq, hne0, false_and, and_false, ↓reduceIte]
                by_cases hc : m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                    1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ <;> simp [hc]
          simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        · by_cases hC : q.1.1.val + 1 = i₁₀.val ∧ i₃₀.val = n₃
          · let jN : Fin (n₂ + 1) := ⟨n₂, Nat.lt_succ_self _⟩
            let j0 : Fin (n₂ + 1) := ⟨0, Nat.zero_lt_succ _⟩
            have hne : jN ≠ j0 := by intro h; have := congrArg Fin.val h; simp [jN, j0] at this; omega
            have hval : ∀ i₂ : Fin (n₂ + 1),
                (if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
                   if q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
                   then (Polynomial.X : Polynomial K) else 0
                 else if m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                     1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃ then
                   if m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val
                   then -Polynomial.X else 0
                 else if 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃₀.val = n₃ then
                   if q.1.1.val + 1 = i₁₀.val then Polynomial.X else 0
                 else if 1 ≤ i₁₀.val ∧ i₂.val = 0 ∧ 1 ≤ i₃₀.val then
                   if q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val then -Polynomial.X
                   else if m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.2.val + 1 = i₃₀.val then Polynomial.X
                   else if q.1.1.val + 1 = i₁₀.val ∧ i₃₀.val = n₃ then -Polynomial.X else 0
                 else 0) =
                (if i₂ = jN then Polynomial.X else 0) + (if i₂ = j0 then -Polynomial.X else 0) := by
              intro i₂
              have hnotm3 : ¬ i₃₀.val ≤ m₃ := by omega
              have hi1 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ := ⟨by omega, by omega⟩
              have hi3 : 1 ≤ i₃₀.val := by omega
              by_cases h0 : i₂ = j0
              · subst h0
                have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ j0.val ∧ j0.val ≤ m₂ ∧
                    1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
                have hc2 : ¬ (m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ j0.val ∧ j0.val ≤ m₂ ∧
                    1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
                have hc3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ j0.val = n₂ ∧ i₃₀.val = n₃) := by
                  simp [j0]; omega
                have hc4 : 1 ≤ i₁₀.val ∧ j0.val = 0 ∧ 1 ≤ i₃₀.val := ⟨hi1.1, rfl, hi3⟩
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4,
                  ite_eq_right hA, ite_eq_right hB, ite_eq_left hC, ite_eq_right hne.symm,
                  ite_eq_left rfl, zero_add]
              · by_cases hN : i₂ = jN
                · subst hN
                  have hc1 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ jN.val ∧ jN.val ≤ m₂ ∧
                      1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
                  have hc2 : ¬ (m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ jN.val ∧ jN.val ≤ m₂ ∧
                      1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃) := fun h => hnotm3 h.2.2.2.2.2
                  have hc3 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ jN.val = n₂ ∧ i₃₀.val = n₃ :=
                    ⟨hi1.1, hi1.2, rfl, hC.2⟩
                  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, ite_eq_left hC.1,
                    ite_eq_left rfl, ite_eq_right hne, add_zero]
                · have hneN : i₂.val ≠ n₂ := fun h => hN (Fin.ext h)
                  have hne0 : i₂.val ≠ 0 := fun h => h0 (Fin.ext h)
                  rw [ite_eq_right hN, ite_eq_right h0, add_zero]
                  simp only [hnotm3, hneN, hne0, false_and, and_false, ↓reduceIte]
            simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          · refine Finset.sum_eq_zero fun i₂ _ => ?_
            have h1 : ¬ (q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val) :=
              fun h => hA ⟨h.1, h.2.2⟩
            have h2 : ¬ (m₁ + q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃₀.val) :=
              fun h => hB ⟨h.1, h.2.2⟩
            have h3 : ¬ (1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃₀.val = n₃ ∧ q.1.1.val + 1 = i₁₀.val) :=
              fun h => hC ⟨h.2.2.2.2, h.2.2.2.1⟩
            simp only [h1, h2, hA, hB, hC, ↓reduceIte]
            by_cases c1 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃
            · rw [ite_eq_left c1]
            · rw [ite_eq_right c1]
              by_cases c2 : m₁ + 1 ≤ i₁₀.val ∧ i₁₀.val ≤ 2 * m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧
                  1 ≤ i₃₀.val ∧ i₃₀.val ≤ m₃
              · rw [ite_eq_left c2]
              · rw [ite_eq_right c2]
                by_cases c3 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃₀.val = n₃
                · rw [ite_eq_left c3, ite_eq_right (fun h => h3 ⟨c3.1, c3.2.1, c3.2.2.1, c3.2.2.2, h⟩)]
                · rw [ite_eq_right c3]
                  by_cases c4 : 1 ≤ i₁₀.val ∧ i₂.val = 0 ∧ 1 ≤ i₃₀.val <;> simp [c4]
    · -- Block 4: (V₁, W₂, W₃) — X² cancels between Z₁ and Z₀₁₁
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change n₁ + 1 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_right hy]
      simp only [mul_zero, zero_mul, sub_zero, map_zero]
      let i₁₀ : Fin (n₁ + 1) := ⟨(idx 0).val, hx⟩
      have hcollapse :
          (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            Z0 i₁ i₂ i₃ (idx 0) * Z1 i₁ i₂ i₃ (idx 1) * Z2 i₁ i₂ i₃ (idx 2)) =
          ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1), Z1 i₁₀ i₂ i₃ (idx 1) * Z2 i₁₀ i₂ i₃ (idx 2) := by
        rw [Finset.sum_eq_single i₁₀]
        · refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => by
            simp only [Z0, constr1Z0, dite_eq_left hx, i₁₀, ↓reduceIte, one_mul]
        · intro i₁ _ hne
          refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => by
            simp only [Z0, constr1Z0, dite_eq_left hx, ite_eq_right (fin_val_ne_of_ne_mk hne), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcollapse]
      set q := (constr1Enc n₁ n₂ n₃).symm ⟨(idx 1).val - (n₂ + 1), by
        have := (idx 1).isLt; simp [directSumDims, matrixMode01Dims] at this; omega⟩
      by_cases hq1 : q.1.1.val + 1 = i₁₀.val
      · let jpos : Fin (n₂ + 1) := ⟨q.1.2.val + 1, by omega⟩
        let kpos : Fin (n₃ + 1) := ⟨q.2.val + 1, by omega⟩
        let jN : Fin (n₂ + 1) := ⟨n₂, Nat.lt_succ_self _⟩
        let kN : Fin (n₃ + 1) := ⟨n₃, Nat.lt_succ_self _⟩
        have hval : ∀ i₂ i₃, Z1 i₁₀ i₂ i₃ (idx 1) * Z2 i₁₀ i₂ i₃ (idx 2) =
            (if i₂ = jpos ∧ i₃ = kpos then Polynomial.X ^ 2 else 0) +
              (if i₂ = jN ∧ i₃ = kN then -(Polynomial.X ^ 2) else 0) := by
          intro i₂ i₃
          simp only [Z1, Z2, constr1Z1, constr1Z2, dite_eq_right hy, dite_eq_right hz]
          have hi1 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ := ⟨by omega, by omega⟩
          have hne_n1 : i₁₀.val ≠ n₁ := by omega
          by_cases h1 : i₂ = jpos ∧ i₃ = kpos
          · rcases h1 with ⟨rfl, rfl⟩
            have hneN : ¬ (jpos = jN ∧ kpos = kN) := by
              rintro ⟨h, _⟩; have := congrArg Fin.val h; simp [jpos, jN] at this; omega
            have hj : 1 ≤ jpos.val ∧ jpos.val ≤ m₂ := ⟨by simp [jpos], by have := q.1.2.isLt; simp [jpos]; omega⟩
            have hk : 1 ≤ kpos.val ∧ kpos.val ≤ m₃ := ⟨by simp [kpos], by have := q.2.isLt; simp [kpos]; omega⟩
            simp [hi1.1, hi1.2, hj.1, hj.2, hk.1, hk.2, hq1, jpos, kpos, hneN, sq, q]
          · by_cases h2 : i₂ = jN ∧ i₃ = kN
            · rcases h2 with ⟨rfl, rfl⟩
              have hnotm2 : ¬ jN.val ≤ m₂ := by simp [jN]; omega
              have hnotm3 : ¬ kN.val ≤ m₃ := by simp [kN]; omega
              simp [hi1.1, hi1.2, hnotm2, hnotm3, hne_n1, hq1, jN, kN, h1, q]
              ring
            · have hne1 : ¬ (q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃.val) := fun ⟨a, b⟩ =>
                h1 ⟨Fin.ext a.symm, Fin.ext b.symm⟩
              have hne2 : ¬ (i₂.val = n₂ ∧ i₃.val = n₃) := fun ⟨a, b⟩ =>
                h2 ⟨Fin.ext a, Fin.ext b⟩
              have hnot2 : ¬ m₁ + 1 ≤ i₁₀.val := by omega
              have hne_z1 : ¬ (q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃.val) :=
                fun h => hne1 ⟨h.2.1, h.2.2⟩
              rw [ite_eq_right h1, ite_eq_right h2, add_zero]
              by_cases c1 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃
              · rw [ite_eq_left c1]
                change (if q.1.1.val + 1 = i₁₀.val ∧ q.1.2.val + 1 = i₂.val ∧ q.2.val + 1 = i₃.val
                  then (Polynomial.X : Polynomial K) else 0) * _ = 0
                rw [ite_eq_right hne_z1, zero_mul]
              · by_cases c2 : i₁₀.val = n₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ i₃.val = n₃
                · exact absurd c2.1 hne_n1
                · by_cases c3 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃.val = n₃
                  · exact absurd ⟨c3.2.2.1, c3.2.2.2⟩ hne2
                  · by_cases c4 : 1 ≤ i₁₀.val ∧ 1 ≤ i₂.val ∧ i₃.val = 0
                    · have hne0 : ¬ i₂.val = 0 := by omega
                      simp only [c1, hnot2, c3, hne0, false_and, and_false, ↓reduceIte, zero_mul]
                    · simp only [c1, c2, c3, c4, ↓reduceIte, mul_zero]
        simp_rw [hval, Finset.sum_add_distrib]
        have s1 : (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            if i₂ = jpos ∧ i₃ = kpos then (Polynomial.X : Polynomial K) ^ 2 else 0) =
            Polynomial.X ^ 2 := by simp [ite_and]
        have s2 : (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
            if i₂ = jN ∧ i₃ = kN then -((Polynomial.X : Polynomial K) ^ 2) else 0) =
            -(Polynomial.X ^ 2) := by simp [ite_and]
        rw [s1, s2]; ring
      · refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun i₃ _ => ?_
        by_cases c1 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ 1 ≤ i₃.val ∧ i₃.val ≤ m₃
        · have hZ1 : Z1 i₁₀ i₂ i₃ (idx 1) = 0 := by
            simp only [Z1, constr1Z1, dite_eq_right hy]
            rw [ite_eq_left c1]
            exact ite_eq_right (fun h => hq1 h.1)
          rw [hZ1, zero_mul]
        · by_cases c2 : i₁₀.val = n₁ ∧ 1 ≤ i₂.val ∧ i₂.val ≤ m₂ ∧ i₃.val = n₃
          · have hZ1 : Z1 i₁₀ i₂ i₃ (idx 1) = 0 := by
              simp only [Z1, constr1Z1, dite_eq_right hy]
              have hnotm1 : ¬ i₁₀.val ≤ m₁ := by omega
              have hnot2m1 : ¬ i₁₀.val ≤ 2 * m₁ := by omega
              have hne0 : i₂.val ≠ 0 := by omega
              rw [ite_eq_right c1, ite_eq_right (fun h => hnot2m1 h.2.1),
                ite_eq_right (fun h => hnotm1 h.2.1), ite_eq_right (fun h => hne0 h.2.1)]
            rw [hZ1, zero_mul]
          · by_cases c3 : 1 ≤ i₁₀.val ∧ i₁₀.val ≤ m₁ ∧ i₂.val = n₂ ∧ i₃.val = n₃
            · have hZ1 : Z1 i₁₀ i₂ i₃ (idx 1) = 0 := by
                simp only [Z1, constr1Z1, dite_eq_right hy]
                have hnot2 : ¬ m₁ + 1 ≤ i₁₀.val := by omega
                rw [ite_eq_right c1, ite_eq_right (fun h => hnot2 h.1), ite_eq_left c3]
                exact ite_eq_right hq1
              rw [hZ1, zero_mul]
            · by_cases c4 : 1 ≤ i₁₀.val ∧ 1 ≤ i₂.val ∧ i₃.val = 0
              · have hZ1 : Z1 i₁₀ i₂ i₃ (idx 1) = 0 := by
                  simp only [Z1, constr1Z1, dite_eq_right hy]
                  have hnot3 : ¬ 1 ≤ i₃.val := by omega
                  have hne0 : i₂.val ≠ 0 := by omega
                  rw [ite_eq_right c1, ite_eq_right (fun h => hnot3 h.2.2.2.2.1),
                    ite_eq_right c3, ite_eq_right (fun h => hne0 h.2.1)]
                rw [hZ1, zero_mul]
              · have hZ2 : Z2 i₁₀ i₂ i₃ (idx 2) = 0 := by
                  simp only [Z2, constr1Z2, dite_eq_right hz]
                  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]
                rw [hZ2, mul_zero]
    · -- Block 5: (W₁, V₂, V₃)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 1; change n₂ + 1 ≤ (idx 1).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      exact constr1_block5_zero hn₁ hodd hn₂ hn₃ idx hx hy hz
    · -- Block 6: (W₁, V₂, W₃)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 1; change n₂ + 1 ≤ (idx 1).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      exact constr1_block6_zero hn₁ hodd hn₂ hn₃ idx hx hy hz
    · -- Block 7: (W₁, W₂, V₃)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro hall; have := hall 2; change n₃ + 1 ≤ (idx 2).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      exact constr1_block7_zero hn₁ hodd hn₂ hn₃ idx hx hy hz
    · -- Block 8: (W₁, W₂, W₃)
      have hge_all : ∀ m : Fin 4, spiderDims ![n₁ + 1, n₂ + 1, n₃ + 1] m ≤ (fidx m).val := by
        intro m; fin_cases m
        · change n₁ + 1 ≤ (idx 0).val; omega
        · change n₂ + 1 ≤ (idx 1).val; omega
        · change n₃ + 1 ≤ (idx 2).val; omega
        · change (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) ≤ P
          rw [hprod]
      rw [directSum, dite_eq_right nh1, dite_eq_left hge_all, ite_eq_right hx]
      simp only [zero_mul, sub_zero, constr1T2, matrixMode01Tensor]
      rw [constr1_block8_eq hn₁ hodd hn₂ hn₃ idx hx hy hz]
      by_cases hcond : (idx 0).val - (n₁ + 1) = (idx 1).val - (n₂ + 1)
      · have hf : (fidx 0).val - (n₁ + 1) = (fidx 1).val - (n₂ + 1) := hcond
        simp [hcond, hf]
      · have hf : (fidx 0).val - (n₁ + 1) ≠ (fidx 1).val - (n₂ + 1) := hcond
        simp [hcond, hf]

/-- **Repaired Theorem 3.1 (Construction 1 — Exact Order-4 Border Rank & Strict Subadditivity):**
For every odd `3 ≤ n₁` and `2 ≤ n₂, n₃`, over every field `K`:
- `curveBorderRankK T₁ = (n₁ + 1) * (n₂ + 1) * (n₃ + 1)`,
- `curveBorderRankK T₂ = ((n₁ - 1) / 2) * (n₂ - 1) * (n₃ - 1)`,
- `curveBorderRankK (T₁ ⊕ T₂) = (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1`,
and whenever `2 ≤ constr1N n₁ n₂ n₃` (e.g., `(n₁, n₂, n₃) = (5, 2, 2)` or `(3, 3, 2)`), strict
border-rank subadditivity holds. -/
theorem cgz20_thm31_repaired {K : Type*} [Field K] {n₁ n₂ n₃ : Nat}
    (hn₁ : 3 ≤ n₁) (hodd : Odd n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) :
    curveBorderRankK (constr1T1 K n₁ n₂ n₃) = (n₁ + 1) * (n₂ + 1) * (n₃ + 1) ∧
    curveBorderRankK (constr1T2 K n₁ n₂ n₃) = constr1N n₁ n₂ n₃ ∧
    curveBorderRankK (directSum (constr1T1 K n₁ n₂ n₃) (constr1T2 K n₁ n₂ n₃)) =
      (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1 ∧
    (2 ≤ constr1N n₁ n₂ n₃ →
      curveBorderRankK (directSum (constr1T1 K n₁ n₂ n₃) (constr1T2 K n₁ n₂ n₃)) <
        curveBorderRankK (constr1T1 K n₁ n₂ n₃) + curveBorderRankK (constr1T2 K n₁ n₂ n₃)) := by
  have h1 := constr1T1_curveBorderRankK_eq (K := K) n₁ n₂ n₃
  have h2 := constr1T2_curveBorderRankK_eq (K := K) n₁ n₂ n₃
  have hNpos : 0 < constr1N n₁ n₂ n₃ := by
    dsimp [constr1N]
    have hm1 : 1 ≤ (n₁ - 1) / 2 := by omega
    have hm2 : 1 ≤ n₂ - 1 := by omega
    have hm3 : 1 ≤ n₃ - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos hm1 hm2) hm3
  have hds : curveBorderRankK (directSum (constr1T1 K n₁ n₂ n₃) (constr1T2 K n₁ n₂ n₃)) =
      (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1 := by
    apply le_antisymm
    · exact curveBorderRankK_le_of_hasCurveBorderRankKLe
        (constr1_directSum_hasCurveBorderRankKLe hn₁ hodd hn₂ hn₃)
    · have hprod : (∏ i : Fin 3, (![n₁ + 1, n₂ + 1, n₃ + 1] : Fin 3 → Nat) i) =
          (n₁ + 1) * (n₂ + 1) * (n₃ + 1) := by simp [Fin.prod_univ_three]
      rw [← hprod]
      refine spider_directSum_lastDimOne_le_curveBorderRankK (by decide : 1 ≤ 3)
        (constr1T2 K n₁ n₂ n₃) (by simp [matrixMode01Dims])
        (fun m => ⟨0, by fin_cases m <;> simp [matrixMode01Dims, hNpos]⟩) ?_
      simp [constr1T2, matrixMode01Tensor]
  refine ⟨h1, h2, hds, fun hN2 => ?_⟩
  rw [h1, h2, hds]; omega

/-- Concrete strict subadditivity witnesses for Construction 1: `(5, 2, 2)` yields `55 < 56` and
`(3, 3, 2)` yields `49 < 50` over every field `K`. -/
theorem cgz20_thm31_strict_witnesses (K : Type*) [Field K] :
    curveBorderRankK (directSum (constr1T1 K 5 2 2) (constr1T2 K 5 2 2)) = 55 ∧
    curveBorderRankK (constr1T1 K 5 2 2) + curveBorderRankK (constr1T2 K 5 2 2) = 56 ∧
    curveBorderRankK (directSum (constr1T1 K 3 3 2) (constr1T2 K 3 3 2)) = 49 ∧
    curveBorderRankK (constr1T1 K 3 3 2) + curveBorderRankK (constr1T2 K 3 3 2) = 50 := by
  have h522 := cgz20_thm31_repaired (K := K) (n₁ := 5) (n₂ := 2) (n₃ := 2)
    (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  have h332 := cgz20_thm31_repaired (K := K) (n₁ := 3) (n₂ := 3) (n₃ := 2)
    (by decide) ⟨1, rfl⟩ (by decide) (by decide)
  refine ⟨by simpa using h522.2.2.1, ?_, by simpa using h332.2.2.1, ?_⟩
  · rw [h522.1, h522.2.1]; decide
  · rw [h332.1, h332.2.1]; decide

/-- **Erratum Witness (`Theorem 3.1` Printed Index Collision):**
In the printed proof of Theorem 3.1, `Z_{n₁, k₂, 0}` and `Z_{k₁, n₂, 0}` both lie in the
`S₁`-cancellation index set `{(i₁, i₂, 0) | 1 ≤ i₁ ≤ n₁, 1 ≤ i₂ ≤ n₂}`: at `(n₁, n₂, n₃) = (3, 2, 2)`,
the printed triples `(3, 1, 0)` and `(1, 2, 0)` collide directly with `Z_{i₁, i₂, 0}`, whereas our
repaired triples `(3, 1, 2)` and `(1, 2, 2)` have nonzero third coordinate `n₃ = 2` and are strictly
disjoint from all three cancellation faces. -/
theorem cgz20_e1_printed_index_collision_witness :
    let n₁ := 3; let n₂ := 2; let n₃ := 2
    let faceZ0 := fun p : Nat × Nat × Nat => 1 ≤ p.1 ∧ p.1 ≤ n₁ ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ n₂ ∧ p.2.2 = 0
    faceZ0 (n₁, 1, 0) ∧ faceZ0 (1, n₂, 0) ∧ ¬ faceZ0 (n₁, 1, n₃) ∧ ¬ faceZ0 (1, n₂, n₃) := by
  decide

/-- **Erratum Witness (`Theorem 3.1` `n₁ = 1` Boundary):**
At `n₁ = 1`, `constr1N 1 n₂ n₃ = 0`, so `constr1T2` is the zero tensor (`0`-dimensional modes `0, 1`),
and `curveBorderRankK (T₁ ⊕ T₂) = (1 + 1) * (n₂ + 1) * (n₃ + 1)` rather than `+ 1`. -/
theorem cgz20_e1_n1_eq_one_boundary_fails (K : Type*) [Field K] (n₂ n₃ : Nat) :
    constr1N 1 n₂ n₃ = 0 ∧
    curveBorderRankK (directSum (constr1T1 K 1 n₂ n₃) (constr1T2 K 1 n₂ n₃)) =
      2 * (n₂ + 1) * (n₃ + 1) := by
  have hN0 : constr1N 1 n₂ n₃ = 0 := by simp [constr1N]
  refine ⟨hN0, ?_⟩
  apply le_antisymm
  · have hle := curveBorderRankK_directSum_le (constr1T1 K 1 n₂ n₃) (constr1T2 K 1 n₂ n₃)
    have h2 : curveBorderRankK (constr1T2 K 1 n₂ n₃) = 0 := by
      rw [constr1T2_curveBorderRankK_eq, hN0]
    rw [constr1T1_curveBorderRankK_eq, h2] at hle
    simpa using hle
  · have hge := curveBorderRankK_le_of_degeneratesTo
      (degeneratesTo_directSum_left (constr1T1 K 1 n₂ n₃) (constr1T2 K 1 n₂ n₃))
    rw [constr1T1_curveBorderRankK_eq] at hge
    simpa using hge

/-! ## Section 4: Construction 2 — Repaired Theorem 3.2 (Paper §3) -/

/-- First tensor `T₁` of Construction 2: 3-legged order-4 spider with leg weights `2, 2, a + 2`. -/
noncomputable def constr2T1 (K : Type*) [Zero K] [One K] (a : Nat) :
    OrderKTensor K (spiderDims ![2, 2, a + 2]) :=
  spiderTensor K ![2, 2, a + 2]

/-- Second tensor `T₂` of Construction 2: rank-`a` matrix on modes `0, 1` in order-4 space. -/
def constr2T2 (K : Type*) [Zero K] [One K] (a : Nat) :
    OrderKTensor K (matrixMode01Dims 4 a) :=
  matrixMode01Tensor K 4 a (by decide)

/-- Exact border rank of `constr2T1` is `4 * (a + 2)`. -/
theorem constr2T1_curveBorderRankK_eq {K : Type*} [Field K] (a : Nat) :
    curveBorderRankK (constr2T1 K a) = 4 * (a + 2) := by
  rw [constr2T1, spiderTensor_curveBorderRankK_eq, Fin.prod_univ_three]
  simp

/-- Exact border rank of `constr2T2` is `a`. -/
theorem constr2T2_curveBorderRankK_eq {K : Type*} [Field K] (a : Nat) :
    curveBorderRankK (constr2T2 K a) = a :=
  matrixMode01Tensor_curveBorderRankK_eq (by decide) a

/-- **Repaired Construction 2 Border-Rank Upper Bound Over Every Field With `(2 * (a : K)) ≠ 0`:**
`HasCurveBorderRankKLe (constr2T1 K a ⊕ constr2T2 K a) (4 * (a + 2) + 1)`. -/
theorem constr2_directSum_hasCurveBorderRankKLe {K : Type*} [Field K] {a : Nat}
    (ha : 2 ≤ a) (h2a : (2 * (a : K)) ≠ 0) :
    HasCurveBorderRankKLe (directSum (constr2T1 K a) (constr2T2 K a)) (4 * (a + 2) + 1) := by
  classical
  have h2_ne : (2 : K) ≠ 0 := left_ne_zero_of_mul h2a
  have ha_ne : (a : K) ≠ 0 := right_ne_zero_of_mul h2a
  set c : K := 2 / (a : K)
  set d : K := (a : K) / 2
  have hcd : c * d = 1 := by dsimp [c, d]; field_simp [h2_ne, ha_ne]
  have h2d : (a : K) - 2 * d = 0 := by dsimp [d]; field_simp [h2_ne]; ring
  set P := 4 * (a + 2)
  have hprod : (∏ i : Fin 3, (![2, 2, a + 2] : Fin 3 → Nat) i) = P := by
    simp [Fin.prod_univ_three, P]
  have hlast : directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) (Fin.last 3) =
      P + 1 := by
    simp [directSumDims, matrixMode01Dims, P]
  let legTriple : Fin P → Fin 2 × Fin 2 × Fin (a + 2) := fun t =>
    let u := (spiderCenterEquiv ![2, 2, a + 2]).symm (Fin.cast hprod.symm t)
    (u 0, u 1, u 2)
  -- Mode-0 polynomial factor (r = 0 corresponds to paper's -1, r = 1 to 0, r = i + 2 to i = 1..a)
  let Z0 : Fin 2 → Fin 2 → Fin (a + 2) →
      Fin (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) 0) → Polynomial K :=
    fun p q r x =>
      if hx : x.val < 2 then
        if x.val = p.val then 1 else 0
      else
        if 2 ≤ r.val then
          if r.val = (x.val - 2) + 2 then
            if p.val = 0 then Polynomial.X else -Polynomial.X
          else 0
        else if r.val = 1 ∧ q.val = 0 then
          if p.val = 0 then Polynomial.C c * Polynomial.X else -(Polynomial.C c * Polynomial.X)
        else 0
  -- Mode-1 polynomial factor
  let Z1 : Fin 2 → Fin 2 → Fin (a + 2) →
      Fin (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) 1) → Polynomial K :=
    fun p q r y =>
      if hy : y.val < 2 then
        if y.val = q.val then 1 else 0
      else
        if p.val = 0 ∧ 2 ≤ r.val then
          if r.val = (y.val - 2) + 2 then
            if q.val = 0 then Polynomial.X else -Polynomial.X
          else 0
        else if p.val = 0 ∧ r.val = 0 then
          if q.val = 0 then Polynomial.C c * Polynomial.X else -(Polynomial.C c * Polynomial.X)
        else 0
  -- Mode-2 polynomial factor
  let Z2 : Fin 2 → Fin 2 → Fin (a + 2) →
      Fin (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) 2) → Polynomial K :=
    fun p q r z =>
      if hz : z.val < a + 2 then
        if z.val = r.val then 1 else 0
      else
        if p.val = 0 ∧ q.val = 0 then
          if 2 ≤ r.val then Polynomial.X else -(Polynomial.C d * Polynomial.X)
        else 0
  let Z : Fin P → (m : Fin 3) →
      Fin (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) m.castSucc) →
      Polynomial K :=
    fun t m =>
      let tr := legTriple t
      match m with
      | ⟨0, _⟩ => Z0 tr.1 tr.2.1 tr.2.2
      | ⟨1, _⟩ => Z1 tr.1 tr.2.1 tr.2.2
      | ⟨2, _⟩ => Z2 tr.1 tr.2.1 tr.2.2
  let Zneg : (m : Fin 3) →
      Fin (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) m.castSucc) →
      Polynomial K :=
    fun m x =>
      match m with
      | ⟨0, _⟩ => if x.val < 2 then 1 else 0
      | ⟨1, _⟩ => if x.val < 2 then 1 else 0
      | ⟨2, _⟩ => if x.val < a + 2 then 1 else 0
  refine hasCurveBorderRankKLe_of_spider_plus_slice_curve (e := 3) hlast
    (directSum (constr2T1 K a) (constr2T2 K a)) Z Zneg ?_ ⟨0, ?_⟩
  · intro t idx
    rw [Fin.prod_univ_three, Polynomial.eval_mul, Polynomial.eval_mul]
    set tr := legTriple t
    have h0 : (Z0 tr.1 tr.2.1 tr.2.2 (idx 0)).eval 0 =
        if (idx 0).val < 2 ∧ (idx 0).val = tr.1.val then 1 else 0 := by
      by_cases hx : (idx 0).val < 2
      · simp only [Z0, dite_eq_left hx, hx, true_and]; split_ifs <;> simp
      · simp only [Z0, dite_eq_right hx, hx, false_and, ↓reduceIte]; split_ifs <;> simp
    have h1 : (Z1 tr.1 tr.2.1 tr.2.2 (idx 1)).eval 0 =
        if (idx 1).val < 2 ∧ (idx 1).val = tr.2.1.val then 1 else 0 := by
      by_cases hy : (idx 1).val < 2
      · simp only [Z1, dite_eq_left hy, hy, true_and]; split_ifs <;> simp
      · simp only [Z1, dite_eq_right hy, hy, false_and, ↓reduceIte]; split_ifs <;> simp
    have h2 : (Z2 tr.1 tr.2.1 tr.2.2 (idx 2)).eval 0 =
        if (idx 2).val < a + 2 ∧ (idx 2).val = tr.2.2.val then 1 else 0 := by
      by_cases hz : (idx 2).val < a + 2
      · simp only [Z2, dite_eq_left hz, hz, true_and]; split_ifs <;> simp
      · simp only [Z2, dite_eq_right hz, hz, false_and, ↓reduceIte]; split_ifs <;> simp
    change (Z0 tr.1 tr.2.1 tr.2.2 (idx 0)).eval 0 *
        (Z1 tr.1 tr.2.1 tr.2.2 (idx 1)).eval 0 *
        (Z2 tr.1 tr.2.1 tr.2.2 (idx 2)).eval 0 = _
    rw [h0, h1, h2]
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a)) :=
      Fin.lastCases (⟨t.val, by omega⟩ :
        Fin (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) (Fin.last 3))) idx
    by_cases hlt : (idx 0).val < 2 ∧ (idx 1).val < 2 ∧ (idx 2).val < a + 2
    · have hall : ∀ m : Fin 4, (fidx m).val < spiderDims ![2, 2, a + 2] m := by
        intro m; fin_cases m
        · exact hlt.1
        · exact hlt.2.1
        · exact hlt.2.2
        · change t.val < ∏ i : Fin 3, (![2, 2, a + 2] : Fin 3 → Nat) i
          rw [hprod]; exact t.isLt
      rw [directSum, dite_eq_left hall]
      simp only [constr2T1, spiderTensor]
      have hctr : Fin.cast Fin.lastCases_last
          (⟨(fidx (Fin.last 3)).val, hall (Fin.last 3)⟩ :
            Fin (spiderDims ![2, 2, a + 2] (Fin.last 3))) =
          Fin.cast hprod.symm t := by
        ext; simp only [Fin.val_cast, fidx, Fin.lastCases_last]; rfl
      rw [hctr]
      have hiff :
          ((idx 0).val = tr.1.val ∧ (idx 1).val = tr.2.1.val ∧ (idx 2).val = tr.2.2.val) ↔
          spiderCenterEquiv ![2, 2, a + 2]
            (fun m : Fin 3 => Fin.cast (Fin.lastCases_castSucc m)
              ⟨(fidx m.castSucc).val, hall m.castSucc⟩) = Fin.cast hprod.symm t := by
        rw [← (spiderCenterEquiv ![2, 2, a + 2]).eq_symm_apply]
        constructor
        · rintro ⟨e0, e1, e2⟩
          funext m; fin_cases m
          · ext; exact e0
          · ext; exact e1
          · ext; exact e2
        · intro heq
          exact ⟨congrArg (fun f => (f 0).val) heq,
            congrArg (fun f => (f 1).val) heq,
            congrArg (fun f => (f 2).val) heq⟩
      by_cases e0 : (idx 0).val = tr.1.val
      · by_cases e1 : (idx 1).val = tr.2.1.val
        · by_cases e2 : (idx 2).val = tr.2.2.val
          · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_left ⟨hlt.2.1, e1⟩, ite_eq_left ⟨hlt.2.2, e2⟩,
              mul_one, mul_one, ite_eq_left (hiff.mp ⟨e0, e1, e2⟩)]
          · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_left ⟨hlt.2.1, e1⟩,
              ite_eq_right (fun h => e2 h.2), mul_zero,
              ite_eq_right (fun h => e2 (hiff.mpr h).2.2)]
        · rw [ite_eq_left ⟨hlt.1, e0⟩, ite_eq_right (fun h => e1 h.2), mul_zero, zero_mul,
            ite_eq_right (fun h => e1 (hiff.mpr h).2.1)]
      · rw [ite_eq_right (fun h => e0 h.2), zero_mul, zero_mul,
          ite_eq_right (fun h => e0 (hiff.mpr h).1)]
    · have nh1 : ¬ ∀ m : Fin 4, (fidx m).val < spiderDims ![2, 2, a + 2] m := by
        intro hall; exact hlt ⟨hall 0, hall 1, hall 2⟩
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall
        have h3 := hall (Fin.last 3)
        change (∏ i : Fin 3, (![2, 2, a + 2] : Fin 3 → Nat) i) ≤ t.val at h3
        rw [hprod] at h3; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2]
      by_cases e0 : (idx 0).val < 2
      · by_cases e1 : (idx 1).val < 2
        · have e2 : ¬ (idx 2).val < a + 2 := fun h => hlt ⟨e0, e1, h⟩
          simp [e0, e1, e2]
        · simp [e0, e1]
      · simp [e0]
  · intro idx
    simp only [Pi.zero_apply, mul_zero, add_zero]
    let tripleEquiv : Fin 2 × Fin 2 × Fin (a + 2) ≃ Fin P :=
      (Equiv.ofBijective
        (fun p : Fin 2 × Fin 2 × Fin (a + 2) =>
          (fun m : Fin 3 => match m with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2 :
            MultiIdx ![2, 2, a + 2]))
        ⟨fun a b hab => by
          refine Prod.ext (Fin.ext (congrArg (fun f => (f 0).val) hab))
            (Prod.ext (Fin.ext (congrArg (fun f => (f 1).val) hab))
              (Fin.ext (congrArg (fun f => (f 2).val) hab))),
         fun u => ⟨(u 0, u 1, u 2), funext fun m => by fin_cases m <;> rfl⟩⟩).trans
        ((spiderCenterEquiv ![2, 2, a + 2]).trans (finCongr hprod))
    have hsum_reindex : (∑ t : Fin P, ∏ m : Fin 3, Z t m (idx m)) =
        ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
          Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2) := by
      rw [← Equiv.sum_comp tripleEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.prod_univ_three]
      have hlp : legTriple (tripleEquiv (p, q, r)) = (p, q, r) := by
        have hcast : Fin.cast hprod.symm (tripleEquiv (p, q, r)) =
            spiderCenterEquiv ![2, 2, a + 2]
              (fun m : Fin 3 => match m with | ⟨0, _⟩ => p | ⟨1, _⟩ => q | ⟨2, _⟩ => r) := by
          ext; rfl
        simp only [legTriple, hcast, Equiv.symm_apply_apply]
      dsimp only [Z]; rw [hlp]
    rw [hsum_reindex, Fin.prod_univ_three]
    change (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
          Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) -
        (if (idx 0).val < 2 then (1 : Polynomial K) else 0) *
          (if (idx 1).val < 2 then 1 else 0) *
          (if (idx 2).val < a + 2 then 1 else 0) = _
    simp only [sliceLast]
    set fidx : MultiIdx (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a)) :=
      Fin.lastCases (⟨P, by omega⟩ :
        Fin (directSumDims (spiderDims ![2, 2, a + 2]) (matrixMode01Dims 4 a) (Fin.last 3))) idx
    have nh1 : ¬ ∀ m : Fin 4, (fidx m).val < spiderDims ![2, 2, a + 2] m := by
      intro hall
      have h3 := hall (Fin.last 3)
      change P < ∏ i : Fin 3, (![2, 2, a + 2] : Fin 3 → Nat) i at h3
      rw [hprod] at h3; omega
    -- Eight blocks (V/W)^3
    by_cases hx : (idx 0).val < 2 <;>
      by_cases hy : (idx 1).val < 2 <;>
      by_cases hz : (idx 2).val < a + 2
    · -- Block 1: (V₁, V₂, V₃)
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change 2 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2]
      have hterm : ∀ p q r, Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2) =
          (if p = ⟨(idx 0).val, hx⟩ then (1 : Polynomial K) else 0) *
            (if q = ⟨(idx 1).val, hy⟩ then 1 else 0) *
            (if r = ⟨(idx 2).val, hz⟩ then 1 else 0) := by
        intro p q r
        simp only [Z0, Z1, Z2, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
        have e0 : (idx 0).val = p.val ↔ p = ⟨(idx 0).val, hx⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have e1 : (idx 1).val = q.val ↔ q = ⟨(idx 1).val, hy⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have e2 : (idx 2).val = r.val ↔ r = ⟨(idx 2).val, hz⟩ :=
          ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        simp [e0, e1, e2]
      simp only [hterm, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz]
      simp
    · -- Block 2: (V₁, V₂, W₃) — (a - 2 * d) * X = 0
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change 2 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_left hy,
        ite_eq_right hz]
      simp only [mul_zero, sub_zero, map_zero]
      let p0 : Fin 2 := ⟨(idx 0).val, hx⟩
      let q0 : Fin 2 := ⟨(idx 1).val, hy⟩
      have hcol : (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) =
          ∑ r : Fin (a + 2), Z2 p0 q0 r (idx 2) := by
        rw [Finset.sum_eq_single p0]
        · rw [Finset.sum_eq_single q0]
          · refine Finset.sum_congr rfl fun r _ => by
              simp only [Z0, Z1, dite_eq_left hx, dite_eq_left hy, p0, q0, ↓reduceIte, one_mul]
          · intro q _ hne
            refine Finset.sum_eq_zero fun r _ => ?_
            have hne' : (idx 1).val ≠ q.val := fun h => hne (Fin.ext h.symm)
            simp only [Z1, dite_eq_left hy, ite_eq_right hne', mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hne
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by
            simp only [Z0, dite_eq_left hx, ite_eq_right (fin_val_ne_of_ne_mk hne), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol]
      simp only [Z2, dite_eq_right hz]
      by_cases h00 : p0.val = 0 ∧ q0.val = 0
      · simp only [h00, and_self, ↓reduceIte]
        have hcard2 : (Finset.univ.filter fun r : Fin (a + 2) => 2 ≤ r.val).card = a := by
          have hbij : (Finset.univ.filter fun r : Fin (a + 2) => 2 ≤ r.val) =
              Finset.image (fun j : Fin a => (⟨j.val + 2, by have := j.isLt; omega⟩ : Fin (a + 2)))
                Finset.univ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h2; have := x.isLt; exact ⟨⟨x.val - 2, by omega⟩, by ext; dsimp; omega⟩
            · rintro ⟨j, rfl⟩; dsimp; omega
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
        have hcardlt : (Finset.univ.filter fun r : Fin (a + 2) => ¬ 2 ≤ r.val).card = 2 := by
          have hbij : (Finset.univ.filter fun r : Fin (a + 2) => ¬ 2 ≤ r.val) =
              Finset.image (fun j : Fin 2 => (⟨j.val, by have := j.isLt; omega⟩ : Fin (a + 2)))
                Finset.univ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hlt; exact ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩; have := j.isLt; dsimp; omega
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard2, hcardlt,
          nsmul_eq_mul, nsmul_eq_mul]
        have hcalc : (a : Polynomial K) * Polynomial.X +
            ((2 : Nat) : Polynomial K) * -(Polynomial.C d * Polynomial.X) =
            Polynomial.C ((a : K) - 2 * d) * Polynomial.X := by
          rw [Nat.cast_ofNat, map_sub, map_mul, map_natCast, map_ofNat]; ring
        rw [hcalc, h2d, map_zero, zero_mul]
      · simp only [ite_eq_right h00, Finset.sum_const_zero]
    · -- Block 3: (V₁, W₂, V₃) — cancels across q = 0 vs q = 1
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change 2 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_right hy]
      simp only [mul_zero, zero_mul, sub_zero, map_zero]
      let p0 : Fin 2 := ⟨(idx 0).val, hx⟩
      let r0 : Fin (a + 2) := ⟨(idx 2).val, hz⟩
      have hcol : (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) =
          ∑ q : Fin 2, Z1 p0 q r0 (idx 1) := by
        rw [Finset.sum_eq_single p0]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single r0]
          · simp only [Z0, Z2, dite_eq_left hx, dite_eq_left hz, p0, r0, ↓reduceIte,
              one_mul, mul_one]
          · intro r _ hne; simp only [Z2, dite_eq_left hz, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hne
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by
            simp only [Z0, dite_eq_left hx, ite_eq_right (fin_val_ne_of_ne_mk hne), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, Fin.sum_univ_two]
      simp only [Z1, dite_eq_right hy, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> ring
    · -- Block 4: (V₁, W₂, W₃) — X² cancels between r = (y-2)+2 and r = 0
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall; have := hall 0; change 2 ≤ (idx 0).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_left hx, ite_eq_right hy]
      simp only [mul_zero, zero_mul, sub_zero, map_zero]
      let p0 : Fin 2 := ⟨(idx 0).val, hx⟩
      have hcol : (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) =
          ∑ r : Fin (a + 2), Z1 p0 0 r (idx 1) * Z2 p0 0 r (idx 2) := by
        rw [Finset.sum_eq_single p0]
        · rw [Fin.sum_univ_two]
          have hq1 : (∑ r : Fin (a + 2),
              Z0 p0 1 r (idx 0) * Z1 p0 1 r (idx 1) * Z2 p0 1 r (idx 2)) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp only [Z2, dite_eq_right hz]; simp
          rw [hq1, add_zero]
          refine Finset.sum_congr rfl fun r _ => by
            simp only [Z0, dite_eq_left hx, p0, ↓reduceIte, one_mul]
        · intro p _ hne
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by
            simp only [Z0, dite_eq_left hx, ite_eq_right (fin_val_ne_of_ne_mk hne), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol]
      by_cases hp0 : p0.val = 0
      · have hy_lt : (idx 1).val - 2 < a := by
          have := (idx 1).isLt; simp [directSumDims, matrixMode01Dims] at this; omega
        let rpos : Fin (a + 2) := ⟨(idx 1).val - 2 + 2, by omega⟩
        let r0 : Fin (a + 2) := ⟨0, Nat.zero_lt_succ _⟩
        have hne : rpos ≠ r0 := by intro h; have := congrArg Fin.val h; simp [rpos, r0] at this
        have hval : ∀ r : Fin (a + 2), Z1 p0 0 r (idx 1) * Z2 p0 0 r (idx 2) =
            (if r = rpos then Polynomial.X ^ 2 else 0) +
              (if r = r0 then -(Polynomial.C (c * d) * Polynomial.X ^ 2) else 0) := by
          intro r
          simp only [Z1, Z2, dite_eq_right hy, dite_eq_right hz, hp0]
          by_cases h1 : r = rpos
          · subst h1; simp [hne, rpos, sq]
          · by_cases h0 : r = r0
            · subst h0
              rw [ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
              simp [r0, map_mul]; ring
            · have e1 : r.val ≠ (idx 1).val - 2 + 2 := fun h => h1 (Fin.ext h)
              have e0 : r.val ≠ 0 := fun h => h0 (Fin.ext h)
              rw [ite_eq_right h1, ite_eq_right h0, add_zero]
              by_cases h2 : 2 ≤ r.val
              · simp [h2, e1]
              · simp [h2, e0]
        simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hcd, map_one]
        ring
      · refine Finset.sum_eq_zero fun r _ => by simp only [Z1, dite_eq_right hy, hp0, false_and, ↓reduceIte, zero_mul]
    · -- Block 5: (W₁, V₂, V₃) — cancels across p = 0 vs p = 1
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall; have := hall 1; change 2 ≤ (idx 1).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      let q0 : Fin 2 := ⟨(idx 1).val, hy⟩
      let r0 : Fin (a + 2) := ⟨(idx 2).val, hz⟩
      have hcol : (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) =
          ∑ p : Fin 2, Z0 p q0 r0 (idx 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single q0]
        · rw [Finset.sum_eq_single r0]
          · simp only [Z1, Z2, dite_eq_left hy, dite_eq_left hz, q0, r0, ↓reduceIte,
              mul_one]
          · intro r _ hne; simp only [Z2, dite_eq_left hz, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q _ hne; refine Finset.sum_eq_zero fun r _ => by
            simp only [Z1, dite_eq_left hy, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, Fin.sum_univ_two]
      simp only [Z0, dite_eq_right hx, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> ring
    · -- Block 6: (W₁, V₂, W₃) — X² cancels between r = (x-2)+2 and r = 1
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall; have := hall 1; change 2 ≤ (idx 1).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      let q0 : Fin 2 := ⟨(idx 1).val, hy⟩
      have hcol : (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) =
          ∑ r : Fin (a + 2), Z0 0 q0 r (idx 0) * Z2 0 q0 r (idx 2) := by
        rw [Fin.sum_univ_two]
        have hp1 : (∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 1 q r (idx 0) * Z1 1 q r (idx 1) * Z2 1 q r (idx 2)) = 0 :=
          Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by
            simp only [Z2, dite_eq_right hz]; simp
        rw [hp1, add_zero, Finset.sum_eq_single q0]
        · refine Finset.sum_congr rfl fun r _ => by
            simp only [Z1, dite_eq_left hy, q0, ↓reduceIte, mul_one]
        · intro q _ hne; refine Finset.sum_eq_zero fun r _ => by
            simp only [Z1, dite_eq_left hy, ite_eq_right (fin_val_ne_of_ne_mk hne), mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol]
      by_cases hq0 : q0.val = 0
      · have hx_lt : (idx 0).val - 2 < a := by
          have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega
        let rpos : Fin (a + 2) := ⟨(idx 0).val - 2 + 2, by omega⟩
        let r1 : Fin (a + 2) := ⟨1, by omega⟩
        have hne : rpos ≠ r1 := by intro h; have := congrArg Fin.val h; simp [rpos, r1] at this
        have hval : ∀ r : Fin (a + 2), Z0 0 q0 r (idx 0) * Z2 0 q0 r (idx 2) =
            (if r = rpos then Polynomial.X ^ 2 else 0) +
              (if r = r1 then -(Polynomial.C (c * d) * Polynomial.X ^ 2) else 0) := by
          intro r
          simp only [Z0, Z2, dite_eq_right hx, dite_eq_right hz, hq0]
          by_cases h1 : r = rpos
          · subst h1; simp [hne, rpos, sq]
          · by_cases h2 : r = r1
            · subst h2
              rw [ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
              simp [r1, map_mul]; ring
            · have e1 : r.val ≠ (idx 0).val - 2 + 2 := fun h => h1 (Fin.ext h)
              have e2 : r.val ≠ 1 := fun h => h2 (Fin.ext h)
              rw [ite_eq_right h1, ite_eq_right h2, add_zero]
              by_cases h2' : 2 ≤ r.val
              · simp [h2', e1]
              · simp [h2', e2]
        simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hcd, map_one]
        ring
      · refine Finset.sum_eq_zero fun r _ => by simp only [Z2, dite_eq_right hz, hq0, and_false, ↓reduceIte, mul_zero]
    · -- Block 7: (W₁, W₂, V₃) — cancels across q = 0 vs q = 1 at p = 0
      have nh2 : ¬ ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro hall; have := hall 2; change a + 2 ≤ (idx 2).val at this; omega
      rw [directSum, dite_eq_right nh1, dite_eq_right nh2, ite_eq_right hx]
      simp only [zero_mul, sub_zero, map_zero, mul_zero]
      let r0 : Fin (a + 2) := ⟨(idx 2).val, hz⟩
      have hcol : (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) =
          ∑ q : Fin 2, Z0 0 q r0 (idx 0) * Z1 0 q r0 (idx 1) := by
        rw [Fin.sum_univ_two]
        have hp1 : (∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 1 q r (idx 0) * Z1 1 q r (idx 1) * Z2 1 q r (idx 2)) = 0 :=
          Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by
            simp only [Z1, dite_eq_right hy]; simp
        rw [hp1, add_zero]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single r0]
        · simp only [Z2, dite_eq_left hz, r0, ↓reduceIte, mul_one]
        · intro r _ hne
          have hne' : (idx 2).val ≠ r.val := fun h => hne (Fin.ext h.symm)
          simp only [Z2, dite_eq_left hz, ite_eq_right hne', mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, Fin.sum_univ_two]
      simp only [Z0, Z1, dite_eq_right hx, dite_eq_right hy, Fin.val_zero, Fin.val_one,
        Nat.one_ne_zero, true_and, and_true, and_false, ↓reduceIte]
      split_ifs <;> first | (exfalso; omega) | ring
    · -- Block 8: (W₁, W₂, W₃) — recovers X³ * u₂(a) ⊗ w³
      have hge_all : ∀ m : Fin 4, spiderDims ![2, 2, a + 2] m ≤ (fidx m).val := by
        intro m; fin_cases m
        · change 2 ≤ (idx 0).val; omega
        · change 2 ≤ (idx 1).val; omega
        · change a + 2 ≤ (idx 2).val; omega
        · change (∏ i : Fin 3, (![2, 2, a + 2] : Fin 3 → Nat) i) ≤ P
          rw [hprod]
      rw [directSum, dite_eq_right nh1, dite_eq_left hge_all, ite_eq_right hx]
      simp only [zero_mul, sub_zero, constr2T2, matrixMode01Tensor]
      have hcol : (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 p q r (idx 0) * Z1 p q r (idx 1) * Z2 p q r (idx 2)) =
          ∑ r : Fin (a + 2), Z0 0 0 r (idx 0) * Z1 0 0 r (idx 1) * Z2 0 0 r (idx 2) := by
        rw [Fin.sum_univ_two]
        have hp1 : (∑ q : Fin 2, ∑ r : Fin (a + 2),
            Z0 1 q r (idx 0) * Z1 1 q r (idx 1) * Z2 1 q r (idx 2)) = 0 :=
          Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by
            simp only [Z2, dite_eq_right hz]; simp
        rw [hp1, add_zero, Fin.sum_univ_two]
        have hq1 : (∑ r : Fin (a + 2),
            Z0 0 1 r (idx 0) * Z1 0 1 r (idx 1) * Z2 0 1 r (idx 2)) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp only [Z2, dite_eq_right hz]; simp
        rw [hq1, add_zero]
      rw [hcol]
      have hx_lt : (idx 0).val - 2 < a := by
        have := (idx 0).isLt; simp [directSumDims, matrixMode01Dims] at this; omega
      let rpos : Fin (a + 2) := ⟨(idx 0).val - 2 + 2, by omega⟩
      have hterm : ∀ r : Fin (a + 2), Z0 0 0 r (idx 0) * Z1 0 0 r (idx 1) * Z2 0 0 r (idx 2) =
          if r = rpos ∧ (idx 0).val - 2 = (idx 1).val - 2 then Polynomial.X ^ 3 else 0 := by
        intro r
        simp only [Z0, Z1, Z2, dite_eq_right hx, dite_eq_right hy, dite_eq_right hz]
        by_cases h1 : r = rpos
        · subst h1
          by_cases hxy : (idx 0).val - 2 = (idx 1).val - 2
          · simp [hxy, rpos]; ring
          · simp [hxy, rpos]
        · have hne : r.val ≠ (idx 0).val - 2 + 2 := fun h => h1 (Fin.ext h)
          have hnr : ¬ (r = rpos ∧ (idx 0).val - 2 = (idx 1).val - 2) := fun h => h1 h.1
          rw [ite_eq_right hnr]
          by_cases h2 : 2 ≤ r.val
          · simp [h2, hne]
          · by_cases h0 : r.val = 0
            · simp [h0]
            · simp [h2, h0]
      simp_rw [hterm]
      by_cases hxy : (idx 0).val - 2 = (idx 1).val - 2
      · have hsum : (∑ r : Fin (a + 2),
            if r = rpos ∧ (idx 0).val - 2 = (idx 1).val - 2 then (Polynomial.X : Polynomial K) ^ 3
            else 0) = Polynomial.X ^ 3 := by simp [hxy]
        rw [hsum]
        have hcond : (fidx 0).val - 2 = (fidx 1).val - 2 := hxy
        simp [hcond]
      · have hsum : (∑ r : Fin (a + 2),
            if r = rpos ∧ (idx 0).val - 2 = (idx 1).val - 2 then (Polynomial.X : Polynomial K) ^ 3
            else 0) = 0 := by simp [hxy]
        rw [hsum]
        have hcond : (fidx 0).val - 2 ≠ (fidx 1).val - 2 := hxy
        simp [hcond]

/-- **Repaired Theorem 3.2 (Construction 2 — Exact Order-4 Border Rank & Strict Subadditivity):**
For every `2 ≤ a` over every field `K` with `(2 * (a : K)) ≠ 0`:
- `curveBorderRankK T₁ = 4 * (a + 2)`,
- `curveBorderRankK T₂ = a`,
- `curveBorderRankK (T₁ ⊕ T₂) = 4 * (a + 2) + 1 = 4 * a + 9`,
strictly less than `curveBorderRankK T₁ + curveBorderRankK T₂ = 5 * a + 8`. -/
theorem cgz20_thm32_repaired {K : Type*} [Field K] {a : Nat}
    (ha : 2 ≤ a) (h2a : (2 * (a : K)) ≠ 0) :
    curveBorderRankK (constr2T1 K a) = 4 * (a + 2) ∧
    curveBorderRankK (constr2T2 K a) = a ∧
    curveBorderRankK (directSum (constr2T1 K a) (constr2T2 K a)) = 4 * (a + 2) + 1 ∧
    curveBorderRankK (directSum (constr2T1 K a) (constr2T2 K a)) <
      curveBorderRankK (constr2T1 K a) + curveBorderRankK (constr2T2 K a) := by
  have h1 := constr2T1_curveBorderRankK_eq (K := K) a
  have h2 := constr2T2_curveBorderRankK_eq (K := K) a
  have hds : curveBorderRankK (directSum (constr2T1 K a) (constr2T2 K a)) = 4 * (a + 2) + 1 := by
    apply le_antisymm
    · exact curveBorderRankK_le_of_hasCurveBorderRankKLe
        (constr2_directSum_hasCurveBorderRankKLe ha h2a)
    · have hprod : (∏ i : Fin 3, (![2, 2, a + 2] : Fin 3 → Nat) i) = 4 * (a + 2) := by
        simp [Fin.prod_univ_three]
      rw [← hprod]
      have ha_pos : 0 < a := by omega
      refine spider_directSum_lastDimOne_le_curveBorderRankK (by decide : 1 ≤ 3)
        (constr2T2 K a) (by simp [matrixMode01Dims])
        (fun m => ⟨0, by fin_cases m <;> simp [matrixMode01Dims, ha_pos]⟩) ?_
      simp [constr2T2, matrixMode01Tensor]
  refine ⟨h1, h2, hds, ?_⟩
  rw [h1, h2, hds]; omega

/-- **Erratum Witness (`Theorem 3.2` Element Count):**
The family `Z_{-1}, Z_{1,1,-1}, ..., Z_{2,2,a}` contains `4 * (a + 2) + 1 = 4 * a + 9` elements
(not `4 * a + 1` as printed in the proof of Theorem 3.2). -/
theorem cgz20_e2_element_count_4a_plus_9 (a : Nat) :
    4 * (a + 2) + 1 = 4 * a + 9 ∧ 4 * (a + 2) + 1 ≠ 4 * a + 1 := by
  omega

/-- **Erratum Witness (`Theorem 3.2` Characteristic-2 / `char ∣ a` Guard):**
Because Construction 2 uses the scalars `2 / a` and `a / 2`, the condition `(2 * (a : K)) ≠ 0`
fails over `ZMod 2` for every `a : Nat` (and over `ZMod p` whenever `p ∣ a`). -/
theorem cgz20_e2_char2_guard_witness (a : Nat) :
    (2 * (a : ZMod 2)) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

end PNP.CGZ20BorderNonAddConstructions
