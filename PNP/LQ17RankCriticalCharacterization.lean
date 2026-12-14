/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LQ17MatrixSpaceWongCore

/-!
# Rank-Critical Matrix Space Characterization: Theorem 1, Corollary 2, and `so_3(F)` (LQ17)

This module proves **Theorem 1** and **Corollary 2** (Draisma's rank-neutral direction sufficiency)
of Yinan Li and Youming Qiao, *"On rank-critical matrix spaces"*, *Differential Geometry and its
Applications* **55** (2017), `https://doi.org/10.1016/j.difgeo.2017.08.002`, `arXiv:1702.08665v2`,
and builds the `so_3(F)` rank-critical witness bridged to `DerksenMakamMatrixSemiInvariantsCore.skew3Tuple`:

1. **Theorem 1 (`Section 1`):**
   - Proves `rns_eq_univ_of_not_singular`: whenever `spaceRank 𝒜 = min m n`, `RNS(𝒜) = Set.univ`
     unconditionally over every field `F`, so Theorem 1 holds uniformly for both singular and
     non-singular matrix spaces.
   - Proves `(𝒜 : Set _) ⊆ RNS(𝒜)` and `RNS(𝒜) = 𝒜 → IsRankCritical 𝒜` under the sharp
     field-size bound `HasCardGe F (spaceRank 𝒜 + 1)` (inherited from inline `Lemma 7`).
   - Proves `IsRankCritical 𝒜 → RNS(𝒜) = 𝒜` under `HasCardGe F (2 * min m n)` directly via
     `LandsbergExactMatMulRankCore.exists_invertible_submatrix_of_rank_ge` and the product
     polynomial `p₁ * p₂` of degree at most `2 * r + 1 < 2 * min m n`, avoiding basis changes.
   - Proves `GL(m, F) × GL(n, F)`-subgroup stability of `RNS(𝒜)` (`lq17_theorem1`).
2. **Corollary 2 (`Section 2`, Draisma 2006, `https://doi.org/10.1112/S0024609306018741`):**
   - Proves Draisma's sharp threshold (`HasCardGe F (spaceRank 𝒜 + 1)`): `𝒜 ≤ RND(𝒜)` and
     `RND(𝒜) = 𝒜 → IsRankCritical 𝒜`, together with the paper's `HasCardGe F (2 * min m n)`
     statement and `G`-stability (`lq17_corollary2_draisma`).
3. **Concrete `so_3(F)` Witness (`Section 3`):**
   - Defines `skew3Space F` as the `F`-span of `skew3Tuple F`, proves `spaceRank = 2`,
     `RND(skew3Space F) = skew3Space F` over every field `F`, and `IsRankCritical (skew3Space F)`
     for every field with `HasCardGe F 3`.
4. **Primitivity, Compression Spaces, and `GL` Subspace-Mapping Helpers (`Section 4`):**
   - Defines non-degenerate, row-primitive, column-primitive, pre-primitive, and primitive matrix
     spaces, proves invariance under `GL(m, F) × GL(n, F)`, exact transpose duality, and
     `isPrimitive_skew3Space`.
   - Defines maximal compression spaces `C^{m,n}_{U ← V}`, standard compression spaces
     `C^{m,n}_{p,q}`, complements `C̄^{m,n}_{p,q}`, projections `projComp`/`projCompl`, block
     embeddings `embedBlock`, and `GL` subspace-mapping lemmas (`exists_gl_map_submodule_head`,
     `exists_gl_map_submodule_tail`, `spaceAct_maxCompSpace_eq_stdComp`, `spaceRank_maxCompSpace`).
-/

set_option autoImplicit false

namespace PNP.LQ17RankCriticalCharacterization

open scoped BigOperators Matrix
open PNP.DerksenMakamMatrixSemiInvariantsCore PNP.LandsbergExactMatMulRankCore
open PNP.LQ17MatrixSpaceWongCore

/-! ## Section 1: Theorem 1 — Rank-Criticality iff `RNS(𝒜) = 𝒜` and `G`-Stability -/

/-- When a matrix space `𝒜 ≤ M(m × n, F)` is non-singular (`spaceRank 𝒜 = min m n`), every matrix
lies in `RNS(𝒜)` unconditionally over every field `F`. -/
theorem rns_eq_univ_of_not_singular {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hns : spaceRank 𝒜 = min m n) :
    RNS 𝒜 = Set.univ := by
  ext B
  simp only [Set.mem_univ, iff_true]
  rw [mem_RNS_iff_all]
  intro A hA k
  have hr : A.rank = min m n := hA.2.trans hns
  rcases le_total m n with hmn | hnm
  · have hrm : Module.finrank F (LinearMap.range A.mulVecLin) = m := by
      change A.rank = m; rwa [min_eq_left hmn] at hr
    have htop : LinearMap.range A.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin, hrm])
    rw [htop]
    exact le_top
  · have hrn : Module.finrank F (LinearMap.range A.mulVecLin) = n := by
      change A.rank = n; rwa [min_eq_right hnm] at hr
    have hker0 : LinearMap.ker A.mulVecLin = ⊥ := by
      have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin, hrn] at h
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hdom0 : ∀ j : ℕ, wongDom A B j = ⊥ := by
      intro j
      induction j with
      | zero => rfl
      | succ t iht =>
          simp only [wongDom, iht, Submodule.map_bot, Submodule.comap_bot, hker0]
    simp [wongImg, hdom0]

/-- Non-singular rank-criticality collapses to `𝒜 = ⊤` over every field `F`. -/
theorem isRankCritical_iff_eq_top_of_not_singular {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hns : spaceRank 𝒜 = min m n) :
    IsRankCritical 𝒜 ↔ 𝒜 = ⊤ := by
  constructor
  · intro hrc
    rcases isRankCritical_top_or_singular hrc with htop | hsing
    · exact htop
    · exact absurd hsing (by unfold IsSingular; omega)
  · rintro rfl
    exact isRankCritical_top m n

/-- **Sharp `𝒜 ⊆ RNS(𝒜)` (`|F| ≥ spaceRank 𝒜 + 1`):**
Whenever `HasCardGe F (spaceRank 𝒜 + 1)`, every matrix in `𝒜` is rank-neutral for `𝒜`. -/
theorem subset_rns_of_card_ge_rank_succ {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (spaceRank 𝒜 + 1)) :
    (𝒜 : Set (Matrix (Fin m) (Fin n) F)) ⊆ RNS 𝒜 := by
  intro B hB
  rw [mem_RNS_iff_all]
  intro A hA k
  refine lem7_nec_sharp (fun α β => ?_) (by rwa [hA.2]) k
  rw [hA.2]
  exact rank_le_spaceRank (𝒜.add_mem (𝒜.smul_mem α hA.1) (𝒜.smul_mem β hB))

/-- Under `HasCardGe F (2 * min m n)`, `(𝒜 : Set _) ⊆ RNS(𝒜)` holds for every `𝒜 ≤ M(m × n, F)`
(both singular and non-singular). -/
theorem subset_rns_of_card_ge_two_min {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (2 * min m n)) :
    (𝒜 : Set (Matrix (Fin m) (Fin n) F)) ⊆ RNS 𝒜 := by
  by_cases hsing : IsSingular 𝒜
  · exact subset_rns_of_card_ge_rank_succ (hcard.mono (by unfold IsSingular at hsing; omega))
  · have hns : spaceRank 𝒜 = min m n := by
      have := spaceRank_le_min 𝒜; unfold IsSingular at hsing; omega
    rw [rns_eq_univ_of_not_singular hns]
    exact Set.subset_univ _

/-- **Theorem 1, Sufficiency (`RNS(𝒜) = 𝒜 → IsRankCritical 𝒜`) under Sharp `|F| ≥ rk(𝒜) + 1`:** -/
theorem isRankCritical_of_rns_eq_sharp {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (spaceRank 𝒜 + 1))
    (hrns : RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F))) :
    IsRankCritical 𝒜 := by
  rw [isRankCritical_iff_forall_not_mem]
  intro B hB
  by_contra hle
  have heq : spaceRank (𝒜 ⊔ Submodule.span F {B}) = spaceRank 𝒜 :=
    le_antisymm (by omega) (spaceRank_mono le_sup_left)
  have hBrns : B ∈ RNS 𝒜 := by
    rw [mem_RNS_iff_all]
    intro A hA k
    refine lem7_nec_sharp (fun α β => ?_) (by rwa [hA.2]) k
    have hmem : α • A + β • B ∈ 𝒜 ⊔ Submodule.span F {B} :=
      Submodule.add_mem_sup (𝒜.smul_mem α hA.1)
        (Submodule.smul_mem _ β (Submodule.subset_span rfl))
    have hr := rank_le_spaceRank hmem
    rw [hA.2, ← heq]
    exact hr
  rw [hrns] at hBrns
  exact hB hBrns

/-- **Theorem 1, Sufficiency under `HasCardGe F (2 * min m n)`** (handling both singular and
non-singular matrix spaces uniformly). -/
theorem isRankCritical_of_rns_eq {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (2 * min m n))
    (hrns : RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F))) :
    IsRankCritical 𝒜 := by
  by_cases hsing : IsSingular 𝒜
  · exact isRankCritical_of_rns_eq_sharp (hcard.mono (by unfold IsSingular at hsing; omega)) hrns
  · have hns : spaceRank 𝒜 = min m n := by
      have := spaceRank_le_min 𝒜; unfold IsSingular at hsing; omega
    rw [rns_eq_univ_of_not_singular hns] at hrns
    have htop : 𝒜 = ⊤ := by
      ext X
      have : X ∈ (𝒜 : Set (Matrix (Fin m) (Fin n) F)) := hrns ▸ Set.mem_univ X
      simpa using this
    rw [htop]
    exact isRankCritical_top m n

/-- **Theorem 1, Necessity (`IsRankCritical 𝒜 → RNS(𝒜) = 𝒜`) under `HasCardGe F (2 * min m n)`:**
Proved directly via `exists_invertible_submatrix_of_rank_ge` and the product polynomial `p₁ * p₂`
of degree at most `2 * r + 1 < 2 * min m n`. -/
theorem rns_eq_of_isRankCritical {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (2 * min m n))
    (hrc : IsRankCritical 𝒜) :
    RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F)) := by
  apply Set.Subset.antisymm _ (subset_rns_of_card_ge_two_min hcard)
  intro B hBrns
  by_contra hBnot
  rcases isRankCritical_top_or_singular hrc with htop | hsing
  · subst htop; exact hBnot trivial
  set r := spaceRank 𝒜 with hr_def
  have hr_lt : r < min m n := hsing
  -- Since `𝒜` is rank-critical and `B ∉ 𝒜`, `spaceRank (𝒜 ⊔ span {B}) > r`.
  have hgt : r < spaceRank (𝒜 ⊔ Submodule.span F {B}) :=
    (isRankCritical_iff_forall_not_mem 𝒜).mp hrc B hBnot
  obtain ⟨M, hM_mem, hM_rank⟩ := exists_mem_rank_eq_spaceRank (𝒜 ⊔ Submodule.span F {B})
  obtain ⟨A₀, hA₀, S₀, hS₀, rfl⟩ := Submodule.mem_sup.mp hM_mem
  rw [Submodule.mem_span_singleton] at hS₀
  obtain ⟨c, rfl⟩ := hS₀
  have hc_ne : c ≠ 0 := by
    intro hc0
    subst hc0
    simp only [zero_smul, add_zero] at hM_rank
    have := rank_le_spaceRank hA₀
    omega
  -- Rescale `A₀ + c • B` by `c⁻¹` to obtain `A ∈ 𝒜` with `(B + A).rank ≥ r + 1`.
  let A : Matrix (Fin m) (Fin n) F := c⁻¹ • A₀
  have hA_mem : A ∈ 𝒜 := 𝒜.smul_mem c⁻¹ hA₀
  have hBA_rank : r + 1 ≤ (B + A).rank := by
    have hEq : B + A = c⁻¹ • (A₀ + c • B) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, add_comm]
    rw [hEq, matrix_rank_smul_of_ne_zero (inv_ne_zero hc_ne), hM_rank]
    omega
  -- Pick a regular matrix `A' ∈ regSet 𝒜` (`A'.rank = r`).
  obtain ⟨A', hA'_mem, hA'_rank⟩ := regSet_nonempty 𝒜
  -- Extract an `(r + 1) × (r + 1)` invertible submatrix of `B + A`.
  obtain ⟨row₁, col₁, hdet₁⟩ := exists_invertible_submatrix_of_rank_ge hBA_rank
  -- Extract an `r × r` invertible submatrix of `A'`.
  obtain ⟨row₂, col₂, hdet₂⟩ := exists_invertible_submatrix_of_rank_ge (M := A') (r := r) (by omega)
  -- Form the two univariate polynomials `p₁(X) = det((B + A + X A')_{row₁, col₁})` and
  -- `p₂(X) = det((A + X A')_{row₂, col₂})`.
  let M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial F) :=
    ((B + A).submatrix row₁ col₁).map Polynomial.C +
      (Polynomial.X : Polynomial F) • (A'.submatrix row₁ col₁).map Polynomial.C
  let M₂ : Matrix (Fin r) (Fin r) (Polynomial F) :=
    (A.submatrix row₂ col₂).map Polynomial.C +
      (Polynomial.X : Polynomial F) • (A'.submatrix row₂ col₂).map Polynomial.C
  let p₁ : Polynomial F := M₁.det
  let p₂ : Polynomial F := M₂.det
  have hp₁_deg : p₁.natDegree ≤ r + 1 := det_linear_pencil_natDegree_le _ _
  have hp₂_deg : p₂.natDegree ≤ r := det_linear_pencil_natDegree_le _ _
  have hp₁_eval0 : p₁.eval 0 = ((B + A).submatrix row₁ col₁).det := by
    rw [eval_det_poly]
    congr 1
    ext i j
    simp [M₁]
  have hp₁_ne : p₁ ≠ 0 := fun h0 => hdet₁ (by rw [← hp₁_eval0, h0, Polynomial.eval_zero])
  have hp₂_top : p₂.coeff r = (A'.submatrix row₂ col₂).det := det_linear_pencil_coeff_top _ _
  have hp₂_ne : p₂ ≠ 0 := fun h0 => hdet₂ (by rw [← hp₂_top, h0, Polynomial.coeff_zero])
  have hprod_ne : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁_ne hp₂_ne
  have hprod_deg : (p₁ * p₂).natDegree + 1 ≤ 2 * min m n := by
    have h := Polynomial.natDegree_mul_le (p := p₁) (q := p₂)
    omega
  -- Pick `ν : F` avoiding all roots of `p₁ * p₂`.
  obtain ⟨ν, hν⟩ := exists_eval_ne_zero_of_hasCardGe hprod_ne (hcard.mono hprod_deg)
  rw [Polynomial.eval_mul] at hν
  have hν₁ : p₁.eval ν ≠ 0 := left_ne_zero_of_mul hν
  have hν₂ : p₂.eval ν ≠ 0 := right_ne_zero_of_mul hν
  -- At `ν`: `(B + A + ν • A').rank ≥ r + 1` and `(A + ν • A').rank = r`, so `A + ν • A' ∈ regSet 𝒜`.
  have hdet₁_ν : ((B + A + ν • A').submatrix row₁ col₁).det ≠ 0 := by
    rw [eval_det_poly] at hν₁
    convert hν₁ using 2
    ext i j
    simp [M₁]
    ring
  have hdet₂_ν : ((A + ν • A').submatrix row₂ col₂).det ≠ 0 := by
    rw [eval_det_poly] at hν₂
    convert hν₂ using 2
    ext i j
    simp [M₂]
    ring
  have hBAν_rank : r + 1 ≤ (B + (A + ν • A')).rank := by
    have h := rank_ge_of_invertible_submatrix row₁ col₁ hdet₁_ν
    rwa [add_assoc] at h
  have hAν_mem : A + ν • A' ∈ 𝒜 := 𝒜.add_mem hA_mem (𝒜.smul_mem ν hA'_mem)
  have hAν_rank : (A + ν • A').rank = r :=
    le_antisymm (rank_le_spaceRank hAν_mem) (rank_ge_of_invertible_submatrix row₂ col₂ hdet₂_ν)
  have hAν_reg : A + ν • A' ∈ regSet 𝒜 := ⟨hAν_mem, hAν_rank⟩
  -- Since `B ∈ RNS 𝒜`, Lemma 7 (`<=`) implies `(1 • (A + ν • A') + 1 • B).rank ≤ (A + ν • A').rank = r`.
  have hwong := mem_RNS_iff_all.mp hBrns (A + ν • A') hAν_reg
  have hle := lem7_suff (fun k _ => hwong k) 1 1
  simp only [one_smul] at hle
  rw [add_comm] at hle
  omega

/-- Subgroup stability of `RNS(𝒜)`: if `𝒜` is stable under `G ≤ GL(m, F) × GL(n, F)`, then so
is `RNS(𝒜)`. -/
theorem rns_stable_of_stable {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (G : Subgroup (GL (Fin m) F × GL (Fin n) F))
    (hstab : ∀ gh ∈ G, spaceAct gh.1 gh.2 𝒜 = 𝒜) :
    ∀ gh ∈ G, matAct gh.1 gh.2 '' RNS 𝒜 = RNS 𝒜 := by
  intro gh hgh
  rw [← rns_spaceAct gh.1 gh.2 𝒜, hstab gh hgh]

/-- **Theorem 1 (Li–Qiao 2017):**
For any matrix space `𝒜 ≤ M(m × n, F)` over a field with `|F| ≥ 2 · min(m, n)`:
1. `𝒜 ⊆ RNS(𝒜)`,
2. `𝒜` is rank-critical if and only if `RNS(𝒜) = 𝒜`, and
3. for any subgroup `G ≤ GL(m, F) × GL(n, F)` stabilizing `𝒜`, `G` also stabilizes `RNS(𝒜)`. -/
theorem lq17_theorem1 {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (hcard : HasCardGe F (2 * min m n)) :
    ((𝒜 : Set (Matrix (Fin m) (Fin n) F)) ⊆ RNS 𝒜) ∧
    (IsRankCritical 𝒜 ↔ RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F))) ∧
    (∀ G : Subgroup (GL (Fin m) F × GL (Fin n) F),
      (∀ gh ∈ G, spaceAct gh.1 gh.2 𝒜 = 𝒜) →
      ∀ gh ∈ G, matAct gh.1 gh.2 '' RNS 𝒜 = RNS 𝒜) :=
  ⟨subset_rns_of_card_ge_two_min hcard,
    ⟨rns_eq_of_isRankCritical hcard, isRankCritical_of_rns_eq hcard⟩,
    fun G hG => rns_stable_of_stable G hG⟩

/-! ## Section 2: Corollary 2 — Draisma's Rank-Neutral Direction Sufficiency -/

/-- Under `HasCardGe F (spaceRank 𝒜 + 1)` (Draisma's sharp threshold `|F| > rk(𝒜)`), `𝒜 ≤ RND(𝒜)`. -/
theorem subset_rnd_of_card_ge_rank_succ {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (spaceRank 𝒜 + 1)) :
    𝒜 ≤ RND 𝒜 :=
  fun _ hB => rns_subset_rnd 𝒜 (subset_rns_of_card_ge_rank_succ hcard hB)

/-- Under `HasCardGe F (2 * min m n)`, `𝒜 ≤ RND(𝒜)` for every `𝒜 ≤ M(m × n, F)`. -/
theorem subset_rnd_of_card_ge_two_min {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (2 * min m n)) :
    𝒜 ≤ RND 𝒜 :=
  fun _ hB => rns_subset_rnd 𝒜 (subset_rns_of_card_ge_two_min hcard hB)

/-- **Draisma's Sharp Sufficiency Criterion (Draisma 2006, Prop. 3, `|F| > rk(𝒜)`):**
If `HasCardGe F (spaceRank 𝒜 + 1)` and `RND(𝒜) = 𝒜`, then `RNS(𝒜) = 𝒜` and `𝒜` is rank-critical. -/
theorem isRankCritical_of_rnd_eq_sharp {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hcard : HasCardGe F (spaceRank 𝒜 + 1))
    (hrnd : RND 𝒜 = 𝒜) :
    RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F)) ∧ IsRankCritical 𝒜 := by
  have hrns : RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F)) := by
    apply Set.Subset.antisymm _ (subset_rns_of_card_ge_rank_succ hcard)
    calc RNS 𝒜 ⊆ (RND 𝒜 : Set (Matrix (Fin m) (Fin n) F)) := rns_subset_rnd 𝒜
      _ = (𝒜 : Set (Matrix (Fin m) (Fin n) F)) := by rw [hrnd]
  exact ⟨hrns, isRankCritical_of_rns_eq_sharp hcard hrns⟩

/-- Subgroup stability of `RND(𝒜)`: if `𝒜` is stable under `G ≤ GL(m, F) × GL(n, F)`, then so
is `RND(𝒜)`. -/
theorem rnd_stable_of_stable {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (G : Subgroup (GL (Fin m) F × GL (Fin n) F))
    (hstab : ∀ gh ∈ G, spaceAct gh.1 gh.2 𝒜 = 𝒜) :
    ∀ gh ∈ G, spaceAct gh.1 gh.2 (RND 𝒜) = RND 𝒜 := by
  intro gh hgh
  rw [← rnd_spaceAct gh.1 gh.2 𝒜, hstab gh hgh]

/-- **Corollary 2 (Li–Qiao 2017 / Draisma 2006, Proposition 3):**
For any matrix space `𝒜 ≤ M(m × n, F)` with `|F| ≥ 2 · min(m, n)`:
1. `𝒜 ≤ RND(𝒜)`,
2. `RND(𝒜) = 𝒜 → IsRankCritical 𝒜`, and
3. any subgroup `G ≤ GL(m, F) × GL(n, F)` stabilizing `𝒜` also stabilizes `RND(𝒜)`. -/
theorem lq17_corollary2_draisma {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (hcard : HasCardGe F (2 * min m n)) :
    (𝒜 ≤ RND 𝒜) ∧
    (RND 𝒜 = 𝒜 → IsRankCritical 𝒜) ∧
    (∀ G : Subgroup (GL (Fin m) F × GL (Fin n) F),
      (∀ gh ∈ G, spaceAct gh.1 gh.2 𝒜 = 𝒜) →
      ∀ gh ∈ G, spaceAct gh.1 gh.2 (RND 𝒜) = RND 𝒜) := by
  refine ⟨subset_rnd_of_card_ge_two_min hcard, fun hrnd => ?_,
    fun G hG => rnd_stable_of_stable G hG⟩
  have hrns : RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F)) := by
    apply Set.Subset.antisymm _ (subset_rns_of_card_ge_two_min hcard)
    calc RNS 𝒜 ⊆ (RND 𝒜 : Set (Matrix (Fin m) (Fin n) F)) := rns_subset_rnd 𝒜
      _ = (𝒜 : Set (Matrix (Fin m) (Fin n) F)) := by rw [hrnd]
  exact isRankCritical_of_rns_eq hcard hrns

/-! ## Section 3: Concrete Rank-Critical Witness `so_3(F)` Bridged to `skew3Tuple` -/

/-- The `3 × 3` alternating/skew-symmetric matrix space `so_3(F)` defined as the `F`-span of
`DerksenMakamMatrixSemiInvariantsCore.skew3Tuple F`. -/
def skew3Space (F : Type*) [Field F] : RectMatSpace F 3 3 :=
  Submodule.span F (Set.range (skew3Tuple F))

/-- The skew-symmetric matrix `skew3Mat v` associated to a vector `v : Fin 3 → F`, realizing the
cross-product operator `x ↦ !![0, v 2, -v 1; -v 2, 0, v 0; v 1, -v 0, 0] *ᵥ x`. -/
def skew3Mat {F : Type*} [Ring F] (v : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  v 2 • skew3Tuple F 0 + (-v 1) • skew3Tuple F 1 + v 0 • skew3Tuple F 2

/-- `skew3Mat v` always lies in `skew3Space F`. -/
theorem skew3Mat_mem {F : Type*} [Field F] (v : Fin 3 → F) :
    skew3Mat v ∈ skew3Space F := by
  have hmem : ∀ i : Fin 3, skew3Tuple F i ∈ skew3Space F :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  exact (skew3Space F).add_mem
    ((skew3Space F).add_mem ((skew3Space F).smul_mem _ (hmem 0))
      ((skew3Space F).smul_mem _ (hmem 1)))
    ((skew3Space F).smul_mem _ (hmem 2))

/-- Entrywise characterization of `skew3Space F`: a `3 × 3` matrix lies in `skew3Space F` if and
only if its diagonal vanishes and `A j i = - A i j` for all `i, j` (valid in every characteristic,
including characteristic `2`). -/
theorem mem_skew3Space_iff {F : Type*} [Field F] (A : Matrix (Fin 3) (Fin 3) F) :
    A ∈ skew3Space F ↔ (∀ i : Fin 3, A i i = 0) ∧ (∀ i j : Fin 3, A j i = - A i j) := by
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem X hX =>
        obtain ⟨k, rfl⟩ := hX
        fin_cases k
        · constructor <;> intro i <;> (try intro j) <;>
            fin_cases i <;> (try fin_cases j) <;> simp [skew3Tuple]
        · constructor <;> intro i <;> (try intro j) <;>
            fin_cases i <;> (try fin_cases j) <;> simp [skew3Tuple]
        · constructor <;> intro i <;> (try intro j) <;>
            fin_cases i <;> (try fin_cases j) <;> simp [skew3Tuple]
    | zero =>
        exact ⟨fun _ => rfl, fun _ _ => by simp⟩
    | add X Y _ _ ihX ihY =>
        exact ⟨fun i => by simp [ihX.1 i, ihY.1 i],
          fun i j => by simp [ihX.2 i j, ihY.2 i j]; ring⟩
    | smul c X _ ihX =>
        exact ⟨fun i => by simp [ihX.1 i],
          fun i j => by simp [ihX.2 i j]⟩
  · rintro ⟨hdiag, hskew⟩
    have hEq : A = skew3Mat ![A 1 2, -A 0 2, A 0 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [skew3Mat, skew3Tuple, hdiag 0, hdiag 1, hdiag 2, hskew 0 1, hskew 0 2, hskew 1 2]
    rw [hEq]
    exact skew3Mat_mem _

/-- Every matrix in `skew3Space F` has the form `skew3Mat v` for a vector `v : Fin 3 → F`. -/
theorem exists_skew3Mat_of_mem {F : Type*} [Field F] {A : Matrix (Fin 3) (Fin 3) F}
    (hA : A ∈ skew3Space F) :
    ∃ v : Fin 3 → F, A = skew3Mat v := by
  obtain ⟨hdiag, hskew⟩ := (mem_skew3Space_iff A).mp hA
  refine ⟨![A 1 2, -A 0 2, A 0 1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew3Mat, skew3Tuple, hdiag 0, hdiag 1, hdiag 2, hskew 0 1, hskew 0 2, hskew 1 2]

/-- `skew3Mat v` annihilates `v`. -/
theorem skew3Mat_mulVec_self {F : Type*} [CommRing F] (v : Fin 3 → F) :
    (skew3Mat v).mulVec v = 0 := by
  ext i
  fin_cases i <;>
    simp [skew3Mat, skew3Tuple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Every output of `skew3Mat v` is `dotProduct`-orthogonal to `v`. -/
theorem dotProduct_skew3Mat_mulVec {F : Type*} [CommRing F] (v x : Fin 3 → F) :
    dotProduct v ((skew3Mat v).mulVec x) = 0 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, skew3Mat, skew3Tuple]
  ring

/-- Every `skew3Mat v` has determinant `0` (hence rank at most `2`). -/
theorem skew3Mat_det_zero {F : Type*} [CommRing F] (v : Fin 3 → F) :
    (skew3Mat v).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [skew3Mat, skew3Tuple]
  ring

/-- Every `skew3Mat v` has rank at most `2`. -/
theorem skew3Mat_rank_le_two {F : Type*} [Field F] (v : Fin 3 → F) :
    (skew3Mat v).rank ≤ 2 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : skew3Mat (0 : Fin 3 → F) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [skew3Mat, skew3Tuple]
    rw [h0]
    have hr0 : LinearMap.range (0 : Matrix (Fin 3) (Fin 3) F).mulVecLin = ⊥ := by
      ext y; simp
    change Module.finrank F (LinearMap.range (0 : Matrix (Fin 3) (Fin 3) F).mulVecLin) ≤ 2
    rw [hr0, finrank_bot]
    exact Nat.zero_le 2
  · have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker (skew3Mat v).mulVecLin) := by
      have hsub : Submodule.span F {v} ≤ LinearMap.ker (skew3Mat v).mulVecLin :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (skew3Mat_mulVec_self v))
      have h := Submodule.finrank_mono hsub
      rwa [finrank_span_singleton hv] at h
    have hrn := LinearMap.finrank_range_add_finrank_ker (skew3Mat v).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Module.finrank F (LinearMap.range (skew3Mat v).mulVecLin) ≤ 2
    omega

/-- For every nonzero `v : Fin 3 → F`, `skew3Mat v` has rank exactly `2`. -/
theorem skew3Mat_rank_eq_two {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) :
    (skew3Mat v).rank = 2 := by
  apply le_antisymm (skew3Mat_rank_le_two v)
  have hex : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rcases hex with hv0 | hv1 | hv2
  · let idx : Fin 2 → Fin 3 := ![1, 2]
    apply rank_ge_of_invertible_submatrix idx idx
    rw [Matrix.det_fin_two]
    have hdet : ((skew3Mat v).submatrix idx idx 0 0 * (skew3Mat v).submatrix idx idx 1 1 -
        (skew3Mat v).submatrix idx idx 0 1 * (skew3Mat v).submatrix idx idx 1 0) =
        v 0 * v 0 := by
      simp [idx, skew3Mat, skew3Tuple]
    rw [hdet]
    exact mul_ne_zero hv0 hv0
  · let idx : Fin 2 → Fin 3 := ![0, 2]
    apply rank_ge_of_invertible_submatrix idx idx
    rw [Matrix.det_fin_two]
    have hdet : ((skew3Mat v).submatrix idx idx 0 0 * (skew3Mat v).submatrix idx idx 1 1 -
        (skew3Mat v).submatrix idx idx 0 1 * (skew3Mat v).submatrix idx idx 1 0) =
        v 1 * v 1 := by
      simp [idx, skew3Mat, skew3Tuple]
    rw [hdet]
    exact mul_ne_zero hv1 hv1
  · let idx : Fin 2 → Fin 3 := ![0, 1]
    apply rank_ge_of_invertible_submatrix idx idx
    rw [Matrix.det_fin_two]
    have hdet : ((skew3Mat v).submatrix idx idx 0 0 * (skew3Mat v).submatrix idx idx 1 1 -
        (skew3Mat v).submatrix idx idx 0 1 * (skew3Mat v).submatrix idx idx 1 0) =
        v 2 * v 2 := by
      simp [idx, skew3Mat, skew3Tuple]
    rw [hdet]
    exact mul_ne_zero hv2 hv2

/-- The rank of `skew3Space F` is `2` over every field `F` (hence `skew3Space F` is singular). -/
theorem spaceRank_skew3Space (F : Type*) [Field F] :
    spaceRank (skew3Space F) = 2 := by
  apply le_antisymm
  · rw [spaceRank_le_iff]
    intro A hA
    obtain ⟨v, rfl⟩ := exists_skew3Mat_of_mem hA
    exact skew3Mat_rank_le_two v
  · let v₀ : Fin 3 → F := Pi.single (0 : Fin 3) (1 : F)
    have hv : v₀ ≠ 0 := fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [v₀] using congrFun h 0)
    have hr := skew3Mat_rank_eq_two hv
    have hle := rank_le_spaceRank (skew3Mat_mem v₀)
    omega

/-- `skew3Space F` is singular over every field `F`. -/
theorem isSingular_skew3Space (F : Type*) [Field F] : IsSingular (skew3Space F) := by
  unfold IsSingular
  rw [spaceRank_skew3Space]
  omega

/-- For any nonzero `v : Fin 3 → F`, `ker(skew3Mat v) = span {v}` and
`im(skew3Mat v) = dotOrth (span {v})`. -/
theorem skew3Mat_ker_and_range {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) :
    LinearMap.ker (skew3Mat v).mulVecLin = Submodule.span F {v} ∧
    LinearMap.range (skew3Mat v).mulVecLin = dotOrth (Submodule.span F {v}) := by
  have hrank := skew3Mat_rank_eq_two hv
  have hrn := LinearMap.finrank_range_add_finrank_ker (skew3Mat v).mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hker_ge : Submodule.span F {v} ≤ LinearMap.ker (skew3Mat v).mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (skew3Mat_mulVec_self v))
  have hker_eq : LinearMap.ker (skew3Mat v).mulVecLin = Submodule.span F {v} := by
    have hfr : Module.finrank F (Submodule.span F {v}) = 1 := finrank_span_singleton hv
    have hfrk : Module.finrank F (LinearMap.ker (skew3Mat v).mulVecLin) = 1 := by
      have : (skew3Mat v).rank = Module.finrank F (LinearMap.range (skew3Mat v).mulVecLin) := rfl
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hker_ge (by omega)).symm
  have hrange_le : LinearMap.range (skew3Mat v).mulVecLin ≤ dotOrth (Submodule.span F {v}) := by
    rintro y ⟨x, rfl⟩ w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [Matrix.mulVecLin_apply, dotProduct_smul, dotProduct_comm,
      dotProduct_skew3Mat_mulVec, smul_zero]
  have hdim_orth := finrank_add_finrank_dotOrth (Submodule.span F {v})
  rw [finrank_span_singleton hv] at hdim_orth
  have hrange_eq : LinearMap.range (skew3Mat v).mulVecLin = dotOrth (Submodule.span F {v}) :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (by
      have : (skew3Mat v).rank = Module.finrank F (LinearMap.range (skew3Mat v).mulVecLin) := rfl
      omega)
  exact ⟨hker_eq, hrange_eq⟩

/-- **Draisma `RND` Equality for `so_3(F)` Over Every Field `F`:**
`RND (skew3Space F) = skew3Space F` unconditionally over every `[Field F]`. -/
theorem rnd_skew3Space_eq (F : Type*) [Field F] :
    RND (skew3Space F) = skew3Space F := by
  ext B
  rw [mem_RND_iff, mem_skew3Space_iff]
  constructor
  · intro hB
    have hquad : ∀ v : Fin 3 → F, dotProduct v (B.mulVec v) = 0 := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp
      · have hreg : skew3Mat v ∈ regSet (skew3Space F) :=
          ⟨skew3Mat_mem v, by rw [skew3Mat_rank_eq_two hv, spaceRank_skew3Space]⟩
        have ⟨hker, hrange⟩ := skew3Mat_ker_and_range hv
        have hmem := hB (skew3Mat v) hreg v (by rw [hker]; exact Submodule.subset_span rfl)
        rw [hrange, mem_dotOrth_iff] at hmem
        have := hmem v (Submodule.subset_span rfl)
        rwa [dotProduct_comm] at this
    have hdiag : ∀ i : Fin 3, B i i = 0 := by
      intro i
      have h := hquad (Pi.single i 1)
      fin_cases i <;>
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.single_apply] using h
    refine ⟨hdiag, fun i j => ?_⟩
    have hij := hquad (Pi.single i 1 + Pi.single j 1)
    by_cases h : i = j
    · subst h; simp [hdiag i]
    · have hexp : dotProduct (Pi.single i (1 : F) + Pi.single j 1)
          (B.mulVec (Pi.single i 1 + Pi.single j 1)) = B i j + B j i := by
        fin_cases i <;> fin_cases j <;>
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.single_apply,
            hdiag 0, hdiag 1, hdiag 2] at h ⊢ <;> ring
      rw [hexp] at hij
      exact eq_neg_of_add_eq_zero_right hij
  · rintro ⟨hdiag, hskew⟩ A hA x hx
    obtain ⟨v, rfl⟩ := exists_skew3Mat_of_mem hA.1
    have hv : v ≠ 0 := by
      intro hv0
      subst hv0
      have h0 : skew3Mat (0 : Fin 3 → F) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [skew3Mat, skew3Tuple]
      have hr : (skew3Mat (0 : Fin 3 → F)).rank = 2 := by
        rw [hA.2, spaceRank_skew3Space]
      rw [h0] at hr
      have hr0 : LinearMap.range (0 : Matrix (Fin 3) (Fin 3) F).mulVecLin = ⊥ := by
        ext y; simp
      have : (0 : Matrix (Fin 3) (Fin 3) F).rank = 0 := by
        change Module.finrank F (LinearMap.range (0 : Matrix (Fin 3) (Fin 3) F).mulVecLin) = 0
        rw [hr0, finrank_bot]
      omega
    have ⟨hker, hrange⟩ := skew3Mat_ker_and_range hv
    rw [hker, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [hrange, mem_dotOrth_iff]
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨d, rfl⟩ := hw
    have h0 : dotProduct v (B.mulVec v) = 0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        hdiag 0, hdiag 1, hdiag 2, hskew 0 1, hskew 0 2, hskew 1 2]
      ring
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_comm, h0,
      smul_zero, smul_zero]

/-- `skew3Space F` is rank-critical over every field `F` with `HasCardGe F 3` (immediate from
Draisma's sharp Corollary 2 applied to `rnd_skew3Space_eq`). -/
theorem isRankCritical_skew3Space {F : Type*} [Field F] (hcard : HasCardGe F 3) :
    IsRankCritical (skew3Space F) :=
  (isRankCritical_of_rnd_eq_sharp (by rw [spaceRank_skew3Space]; exact hcard)
    (rnd_skew3Space_eq F)).2

/-! ## Section 4: Primitivity, Compression Spaces, and `GL` Subspace-Mapping Helpers -/

/-- Sum over `Fin n` supported on a contiguous slice `[q, q + s)` equals the sum over `Fin s`. -/
theorem sum_fin_slice {R : Type*} [AddCommMonoid R] {n q s : ℕ} (hs : q + s ≤ n)
    (g : Fin n → R) (hzero : ∀ j : Fin n, ¬ (q ≤ j.val ∧ j.val < q + s) → g j = 0) :
    ∑ j : Fin n, g j = ∑ j : Fin s, g ⟨q + j.val, by omega⟩ := by
  let f : Fin s ↪ Fin n :=
    ⟨fun j => ⟨q + j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
  · rw [Finset.sum_map]; rfl
  · intro j _ hj
    apply hzero j
    rintro ⟨hq1, hq2⟩
    apply hj
    rw [Finset.mem_map]
    refine ⟨⟨j.val - q, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (show q + (j.val - q) = j.val by omega)

/-- An injective linear map preserves the `finrank` of any submodule. -/
theorem finrank_map_of_inj {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [FiniteDimensional F M]
    {f : M →ₗ[F] N} (hf : Function.Injective f) (S : Submodule F M) :
    Module.finrank F (S.map f) = Module.finrank F S := by
  have hr : LinearMap.range (f.comp S.subtype) = S.map f := by
    ext y; simp [Submodule.mem_map]
  rw [← hr]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

/-- Common kernel `⋂_{A ∈ 𝒜} ker(A) ≤ F^n` of a matrix space `𝒜`. -/
def commonKer {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    Submodule F (Fin n → F) :=
  ⨅ A : 𝒜, LinearMap.ker A.1.mulVecLin

/-- Total image `span(⋃_{A ∈ 𝒜} im(A)) ≤ F^m` of a matrix space `𝒜`. -/
def totalImg {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    Submodule F (Fin m → F) :=
  ⨆ A : 𝒜, LinearMap.range A.1.mulVecLin

/-- Common image of regular matrices `⋂_{A ∈ 𝒜_reg} im(A) ≤ F^m`. -/
def commonRegImg {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    Submodule F (Fin m → F) :=
  ⨅ A : regSet 𝒜, LinearMap.range A.1.mulVecLin

/-- Span of kernels of regular matrices `span(⋃_{A ∈ 𝒜_reg} ker(A)) ≤ F^n`. -/
def spanRegKer {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    Submodule F (Fin n → F) :=
  ⨆ A : regSet 𝒜, LinearMap.ker A.1.mulVecLin

/-- Membership in `commonKer 𝒜`. -/
theorem mem_commonKer_iff {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {v : Fin n → F} :
    v ∈ commonKer 𝒜 ↔ ∀ A ∈ 𝒜, A.mulVec v = 0 := by
  simp only [commonKer, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Subtype.forall]

/-- Membership in `commonRegImg 𝒜`. -/
theorem mem_commonRegImg_iff {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {u : Fin m → F} :
    u ∈ commonRegImg 𝒜 ↔ ∀ A ∈ regSet 𝒜, u ∈ LinearMap.range A.mulVecLin := by
  simp only [commonRegImg, Submodule.mem_iInf, Subtype.forall]

/-- A matrix space `𝒜 ≤ M(m × n, F)` is non-degenerate if `commonKer 𝒜 = ⊥` and `totalImg 𝒜 = ⊤`. -/
def IsNonDegenerate {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : Prop :=
  commonKer 𝒜 = ⊥ ∧ totalImg 𝒜 = ⊤

/-- A matrix space `𝒜 ≤ M(m × n, F)` is row-primitive if `⋂_{A ∈ 𝒜_reg} im(A) = ⊥`. -/
def IsRowPrimitive {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : Prop :=
  commonRegImg 𝒜 = ⊥

/-- A matrix space `𝒜 ≤ M(m × n, F)` is column-primitive if `span(⋃_{A ∈ 𝒜_reg} ker(A)) = ⊤`. -/
def IsColPrimitive {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : Prop :=
  spanRegKer 𝒜 = ⊤

/-- A matrix space `𝒜` is pre-primitive if it is both row-primitive and column-primitive. -/
def IsPrePrimitive {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : Prop :=
  IsRowPrimitive 𝒜 ∧ IsColPrimitive 𝒜

/-- A matrix space `𝒜` is primitive if it is non-degenerate, row-primitive, and column-primitive. -/
def IsPrimitive {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : Prop :=
  IsNonDegenerate 𝒜 ∧ IsRowPrimitive 𝒜 ∧ IsColPrimitive 𝒜

/-- Section 1.2 remark: the zero matrix space `⊥ ≤ M(m × n, F)` is always pre-primitive. -/
theorem isPrePrimitive_bot {F : Type*} [Field F] (m n : ℕ) :
    IsPrePrimitive (⊥ : RectMatSpace F m n) := by
  have h0reg : (0 : Matrix (Fin m) (Fin n) F) ∈ regSet (⊥ : RectMatSpace F m n) := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    rw [spaceRank_bot]
    have hr0 : LinearMap.range (0 : Matrix (Fin m) (Fin n) F).mulVecLin = ⊥ := by ext y; simp
    change Module.finrank F (LinearMap.range (0 : Matrix (Fin m) (Fin n) F).mulVecLin) = 0
    rw [hr0, finrank_bot]
  constructor
  · rw [IsRowPrimitive, eq_bot_iff]
    intro u hu
    have hmem := (mem_commonRegImg_iff.mp hu) 0 h0reg
    simpa using hmem
  · rw [IsColPrimitive, eq_top_iff]
    intro v _
    refine le_iSup (fun A : regSet (⊥ : RectMatSpace F m n) => LinearMap.ker A.1.mulVecLin)
      ⟨0, h0reg⟩ ?_
    simp

/-- For positive dimensions `1 ≤ m` or `1 ≤ n`, the zero space `⊥` is NOT primitive. -/
theorem not_isPrimitive_bot {F : Type*} [Field F] {m n : ℕ} (hpos : 1 ≤ m ∨ 1 ≤ n) :
    ¬ IsPrimitive (⊥ : RectMatSpace F m n) := by
  rintro ⟨⟨hker, himg⟩, -, -⟩
  rcases hpos with hm | hn
  · have hbot : totalImg (⊥ : RectMatSpace F m n) = ⊥ := by
      refine iSup_eq_bot.mpr fun ⟨A, hA⟩ => ?_
      rw [Submodule.mem_bot] at hA
      subst hA
      ext y; simp
    rw [hbot] at himg
    have hne : (Pi.single (⟨0, hm⟩ : Fin m) (1 : F) : Fin m → F) ≠ 0 := fun h =>
      (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h ⟨0, hm⟩)
    have hmem : (Pi.single (⟨0, hm⟩ : Fin m) (1 : F) : Fin m → F) ∈
        (⊥ : Submodule F (Fin m → F)) := by
      rw [himg]; trivial
    exact hne ((Submodule.mem_bot F).mp hmem)
  · have htop : commonKer (⊥ : RectMatSpace F m n) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [mem_commonKer_iff]
      intro A hA
      rw [Submodule.mem_bot] at hA
      subst hA
      simp
    rw [htop] at hker
    have hne : (Pi.single (⟨0, hn⟩ : Fin n) (1 : F) : Fin n → F) ≠ 0 := fun h =>
      (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h ⟨0, hn⟩)
    have hmem : (Pi.single (⟨0, hn⟩ : Fin n) (1 : F) : Fin n → F) ∈
        (⊥ : Submodule F (Fin n → F)) := by
      rw [← hker]; trivial
    exact hne ((Submodule.mem_bot F).mp hmem)

/-- For a non-degenerate (hence any primitive) matrix space `Psp ≤ M(r × s, F)`, `r = 0 ↔ s = 0`. -/
theorem isNonDegenerate_zero_iff {F : Type*} [Field F] {r s : ℕ}
    {Psp : RectMatSpace F r s} (hnd : IsNonDegenerate Psp) :
    r = 0 ↔ s = 0 := by
  constructor
  · intro hr
    subst hr
    by_contra hs
    have hsp : 0 < s := Nat.pos_of_ne_zero hs
    let v : Fin s → F := Pi.single ⟨0, hsp⟩ 1
    have hv_ker : v ∈ commonKer Psp := by
      rw [mem_commonKer_iff]
      intro A _
      ext i; exact Fin.elim0 i
    rw [hnd.1, Submodule.mem_bot] at hv_ker
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [v] using congrFun hv_ker ⟨0, hsp⟩)
  · intro hs
    subst hs
    by_contra hr
    have hrp : 0 < r := Nat.pos_of_ne_zero hr
    have hbot : totalImg Psp = ⊥ := by
      refine iSup_eq_bot.mpr fun ⟨A, _⟩ => ?_
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_bot]
      constructor
      · rintro ⟨x, rfl⟩
        ext i; simp [Matrix.mulVec, dotProduct]
      · rintro rfl; exact ⟨0, by simp⟩
    rw [IsNonDegenerate, hbot] at hnd
    let u : Fin r → F := Pi.single ⟨0, hrp⟩ 1
    have hu : u ∈ (⊥ : Submodule F (Fin r → F)) := by rw [hnd.2]; trivial
    exact (one_ne_zero : (1 : F) ≠ 0)
      (by simpa [u] using congrFun ((Submodule.mem_bot F).mp hu) ⟨0, hrp⟩)

/-- Every pre-primitive matrix space `Psp ≤ M(r × s, F)` with `0 < r` and `0 < s` is singular. -/
theorem isPrePrimitive_isSingular_of_pos {F : Type*} [Field F] {r s : ℕ}
    {Psp : RectMatSpace F r s} (hpre : IsPrePrimitive Psp) (hr : 0 < r) (hs : 0 < s) :
    IsSingular Psp := by
  by_contra hnot
  have hns : spaceRank Psp = min r s := by
    have := spaceRank_le_min Psp; unfold IsSingular at hnot; omega
  rcases le_total r s with hrs | hsr
  · have htop : commonRegImg Psp = ⊤ := by
      rw [eq_top_iff]
      intro u _
      rw [mem_commonRegImg_iff]
      intro A hA
      have hAr : Module.finrank F (LinearMap.range A.mulVecLin) = r := by
        change A.rank = r
        rw [hA.2, hns, min_eq_left hrs]
      have hrt : LinearMap.range A.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin, hAr])
      rw [hrt]; trivial
    rw [IsPrePrimitive, IsRowPrimitive, htop] at hpre
    let u : Fin r → F := Pi.single ⟨0, hr⟩ 1
    have hu : u ∈ (⊥ : Submodule F (Fin r → F)) := by rw [← hpre.1]; trivial
    exact (one_ne_zero : (1 : F) ≠ 0)
      (by simpa [u] using congrFun ((Submodule.mem_bot F).mp hu) ⟨0, hr⟩)
  · have hbot : spanRegKer Psp = ⊥ := by
      refine iSup_eq_bot.mpr fun ⟨A, hA⟩ => ?_
      have hAr : Module.finrank F (LinearMap.range A.mulVecLin) = s := by
        change A.rank = s
        rw [hA.2, hns, min_eq_right hsr]
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin, hAr] at hrn
      change LinearMap.ker A.mulVecLin = ⊥
      exact Submodule.finrank_eq_zero.mp (by omega)
    rw [IsPrePrimitive, IsColPrimitive, hbot] at hpre
    let v : Fin s → F := Pi.single ⟨0, hs⟩ 1
    have hv : v ∈ (⊥ : Submodule F (Fin s → F)) := by rw [hpre.2]; trivial
    exact (one_ne_zero : (1 : F) ≠ 0)
      (by simpa [v] using congrFun ((Submodule.mem_bot F).mp hv) ⟨0, hs⟩)

/-- Transformation of `commonRegImg`, `spanRegKer`, `commonKer`, and `totalImg` under `spaceAct`. -/
theorem primitivity_subspaces_spaceAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    commonRegImg (spaceAct g h 𝒜) = (commonRegImg 𝒜).map g.val.mulVecLin ∧
    spanRegKer (spaceAct g h 𝒜) = (spanRegKer 𝒜).map h.val.mulVecLin ∧
    commonKer (spaceAct g h 𝒜) = (commonKer 𝒜).map h.val.mulVecLin ∧
    totalImg (spaceAct g h 𝒜) = (totalImg 𝒜).map g.val.mulVecLin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    rw [mem_commonRegImg_iff, Submodule.mem_map]
    constructor
    · intro hy
      refine ⟨g.inv.mulVec y, mem_commonRegImg_iff.mpr fun A hA => ?_, ?_⟩
      · have hA' : matAct g h A ∈ regSet (spaceAct g h 𝒜) := by
          rw [regSet_spaceAct]; exact ⟨A, hA, rfl⟩
        have hmem := hy (matAct g h A) hA'
        rw [range_matAct] at hmem
        obtain ⟨z, hz, hgz⟩ := hmem
        have hEq : g.inv.mulVec y = z := by
          apply (vecActEquiv g).injective
          change g.val.mulVec (g.inv.mulVec y) = g.val.mulVec z
          rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec]
          exact hgz.symm
        exact hEq ▸ hz
      · change g.val.mulVec (g.inv.mulVec y) = y
        rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec]
    · rintro ⟨z, hz, rfl⟩ A' hA'
      rw [regSet_spaceAct] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [range_matAct]
      exact ⟨z, mem_commonRegImg_iff.mp hz A hA, rfl⟩
  · apply le_antisymm
    · refine iSup_le fun ⟨A', hA'⟩ => ?_
      rw [regSet_spaceAct] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [ker_matAct]
      exact Submodule.map_mono (le_iSup (fun B : regSet 𝒜 => LinearMap.ker B.1.mulVecLin) ⟨A, hA⟩)
    · rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun ⟨A, hA⟩ => ?_
      rw [← Submodule.map_le_iff_le_comap, ← ker_matAct g h A]
      exact le_iSup (fun B : regSet (spaceAct g h 𝒜) => LinearMap.ker B.1.mulVecLin)
        ⟨matAct g h A, by rw [regSet_spaceAct]; exact ⟨A, hA, rfl⟩⟩
  · ext x
    rw [mem_commonKer_iff, Submodule.mem_map]
    constructor
    · intro hx
      refine ⟨h.inv.mulVec x, mem_commonKer_iff.mpr fun A hA => ?_, ?_⟩
      · have hmem : matAct g h A ∈ spaceAct g h 𝒜 := ⟨A, hA, rfl⟩
        have h0 := hx (matAct g h A) hmem
        have h1 : g.val.mulVec (A.mulVec (h.inv.mulVec x)) = 0 := by
          simpa [matAct, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h0
        have h2 := congrArg g.inv.mulVec h1
        simpa [Matrix.mulVec_mulVec, g.inv_val, Matrix.mulVec_zero] using h2
      · change h.val.mulVec (h.inv.mulVec x) = x
        rw [Matrix.mulVec_mulVec, h.val_inv, Matrix.one_mulVec]
    · rintro ⟨v, hv, rfl⟩ A' hA'
      rw [mem_spaceAct_iff] at hA'
      have h0 := mem_commonKer_iff.mp hv (matAct g⁻¹ h⁻¹ A') hA'
      have h1 := congrArg g.val.mulVec h0
      have h2 : g.val.mulVec ((matAct g⁻¹ h⁻¹ A').mulVec v) = A'.mulVec (h.val.mulVec v) := by
        change g.val.mulVec ((g.inv * A' * h.val).mulVec v) = A'.mulVec (h.val.mulVec v)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          g.val_inv, Matrix.one_mul]
      simpa [h2, Matrix.mulVec_zero] using h1
  · apply le_antisymm
    · refine iSup_le fun ⟨A', hA'⟩ => ?_
      have hA : matAct g⁻¹ h⁻¹ A' ∈ 𝒜 := (mem_spaceAct_iff g h 𝒜 A').mp hA'
      have hEq : A' = matAct g h (matAct g⁻¹ h⁻¹ A') := by
        rw [← matAct_mul, mul_inv_cancel, mul_inv_cancel, matAct_one]
      change LinearMap.range A'.mulVecLin ≤ (totalImg 𝒜).map g.val.mulVecLin
      rw [hEq, range_matAct]
      exact Submodule.map_mono (le_iSup (fun B : 𝒜 => LinearMap.range B.1.mulVecLin) ⟨_, hA⟩)
    · rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun ⟨A, hA⟩ => ?_
      rw [← Submodule.map_le_iff_le_comap, ← range_matAct g h A]
      exact le_iSup (fun B : spaceAct g h 𝒜 => LinearMap.range B.1.mulVecLin)
        ⟨matAct g h A, ⟨A, hA, rfl⟩⟩

/-- Primitivity properties are invariant under `spaceAct g h`. -/
theorem primitivity_spaceAct_iff {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    (IsRowPrimitive (spaceAct g h 𝒜) ↔ IsRowPrimitive 𝒜) ∧
    (IsColPrimitive (spaceAct g h 𝒜) ↔ IsColPrimitive 𝒜) ∧
    (IsPrePrimitive (spaceAct g h 𝒜) ↔ IsPrePrimitive 𝒜) ∧
    (IsNonDegenerate (spaceAct g h 𝒜) ↔ IsNonDegenerate 𝒜) ∧
    (IsPrimitive (spaceAct g h 𝒜) ↔ IsPrimitive 𝒜) := by
  have ⟨h1, h2, h3, h4⟩ := primitivity_subspaces_spaceAct g h 𝒜
  have hmap_bot : ∀ {k : ℕ} (e : GL (Fin k) F) (U : Submodule F (Fin k → F)),
      U.map e.val.mulVecLin = ⊥ ↔ U = ⊥ := by
    intro k e U
    constructor
    · intro hU
      rw [eq_bot_iff]
      intro x hx
      have hx' : e.val.mulVec x ∈ (⊥ : Submodule F (Fin k → F)) := hU ▸ ⟨x, hx, rfl⟩
      rw [Submodule.mem_bot] at hx' ⊢
      exact (vecActEquiv e).injective (by simpa [vecActEquiv] using hx')
    · rintro rfl; simp
  have hmap_top : ∀ {k : ℕ} (e : GL (Fin k) F) (U : Submodule F (Fin k → F)),
      U.map e.val.mulVecLin = ⊤ ↔ U = ⊤ := by
    intro k e U
    constructor
    · intro hU
      rw [eq_top_iff]
      intro x _
      have hx' : e.val.mulVec x ∈ U.map e.val.mulVecLin := by rw [hU]; trivial
      obtain ⟨y, hy, hyx⟩ := hx'
      have heq : y = x := (vecActEquiv e).injective hyx
      exact heq ▸ hy
    · rintro rfl
      rw [eq_top_iff]
      intro y _
      refine ⟨e.inv.mulVec y, trivial, ?_⟩
      change e.val.mulVec (e.inv.mulVec y) = y
      rw [Matrix.mulVec_mulVec, e.val_inv, Matrix.one_mulVec]
  have hr : IsRowPrimitive (spaceAct g h 𝒜) ↔ IsRowPrimitive 𝒜 := by
    simp only [IsRowPrimitive, h1, hmap_bot]
  have hc : IsColPrimitive (spaceAct g h 𝒜) ↔ IsColPrimitive 𝒜 := by
    simp only [IsColPrimitive, h2, hmap_top]
  have hnd : IsNonDegenerate (spaceAct g h 𝒜) ↔ IsNonDegenerate 𝒜 := by
    simp only [IsNonDegenerate, h3, h4, hmap_bot, hmap_top]
  exact ⟨hr, hc, and_congr hr hc, hnd, and_congr hnd (and_congr hr hc)⟩

/-- Exact transpose duality for primitivity subspaces via `dotOrth`. -/
theorem primitivity_subspaces_transpose {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) :
    commonRegImg (spaceTranspose 𝒜) = dotOrth (spanRegKer 𝒜) ∧
    commonKer (spaceTranspose 𝒜) = dotOrth (totalImg 𝒜) := by
  constructor
  · ext w
    rw [mem_commonRegImg_iff, mem_dotOrth_iff]
    constructor
    · intro hw v hv
      have hsub : spanRegKer 𝒜 ≤ dotOrth (Submodule.span F {w}) := by
        refine iSup_le fun ⟨A, hA⟩ => ?_
        intro x hx
        have hAT : Aᵀ ∈ regSet (spaceTranspose 𝒜) := by
          rw [regSet_spaceTranspose]; exact ⟨A, hA, rfl⟩
        have hwA := hw Aᵀ hAT
        rw [range_transpose_eq_dotOrth_ker, mem_dotOrth_iff] at hwA
        intro u hu
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        rw [dotProduct_smul, dotProduct_comm, hwA x hx, smul_zero]
      have hvw := hsub hv w (Submodule.subset_span rfl)
      rwa [dotProduct_comm] at hvw
    · intro hw A' hA'
      rw [regSet_spaceTranspose] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [range_transpose_eq_dotOrth_ker, mem_dotOrth_iff]
      intro v hv
      exact hw v (le_iSup (fun B : regSet 𝒜 => LinearMap.ker B.1.mulVecLin) ⟨A, hA⟩ hv)
  · ext u
    rw [mem_commonKer_iff, mem_dotOrth_iff]
    constructor
    · intro hu y hy
      have hsub : totalImg 𝒜 ≤ dotOrth (Submodule.span F {u}) := by
        refine iSup_le fun ⟨A, hA⟩ => ?_
        rintro _ ⟨v, rfl⟩ w hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        have hAT : Aᵀ ∈ spaceTranspose 𝒜 := (mem_spaceTranspose_iff 𝒜 Aᵀ).mpr hA
        have h0 := hu Aᵀ hAT
        rw [Matrix.mulVecLin_apply, dotProduct_smul, dotProduct_comm,
          ← dotProduct_transpose_mulVec, h0, zero_dotProduct, smul_zero]
      have huy := hsub hy u (Submodule.subset_span rfl)
      rwa [dotProduct_comm] at huy
    · intro hu A' hA'
      have hAT : A'ᵀ ∈ 𝒜 := (mem_spaceTranspose_iff 𝒜 A').mp hA'
      have hmem : u ∈ LinearMap.ker A'.mulVecLin := by
        have : A' = (A'ᵀ)ᵀ := rfl
        rw [this, ker_transpose_eq_dotOrth_range, mem_dotOrth_iff]
        intro y hy
        exact hu y (le_iSup (fun B : 𝒜 => LinearMap.range B.1.mulVecLin) ⟨A'ᵀ, hAT⟩ hy)
      exact hmem

/-- Transpose duality for all primitivity notions (`row ↔ col`, `pre-primitive`, `primitive`). -/
theorem primitivity_spaceTranspose_iff {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) :
    (IsRowPrimitive (spaceTranspose 𝒜) ↔ IsColPrimitive 𝒜) ∧
    (IsColPrimitive (spaceTranspose 𝒜) ↔ IsRowPrimitive 𝒜) ∧
    (IsPrePrimitive (spaceTranspose 𝒜) ↔ IsPrePrimitive 𝒜) ∧
    (IsNonDegenerate (spaceTranspose 𝒜) ↔ IsNonDegenerate 𝒜) ∧
    (IsPrimitive (spaceTranspose 𝒜) ↔ IsPrimitive 𝒜) := by
  have ⟨hrc1, hkt1⟩ := primitivity_subspaces_transpose 𝒜
  have ⟨hrc2, hkt2⟩ := primitivity_subspaces_transpose (spaceTranspose 𝒜)
  rw [spaceTranspose_transpose] at hrc2 hkt2
  have hr : IsRowPrimitive (spaceTranspose 𝒜) ↔ IsColPrimitive 𝒜 := by
    rw [IsRowPrimitive, IsColPrimitive, hrc1, dotOrth_eq_bot_iff]
  have hc : IsColPrimitive (spaceTranspose 𝒜) ↔ IsRowPrimitive 𝒜 := by
    rw [IsColPrimitive, IsRowPrimitive, ← dotOrth_eq_bot_iff, ← hrc2]
  have hnd : IsNonDegenerate (spaceTranspose 𝒜) ↔ IsNonDegenerate 𝒜 := by
    rw [IsNonDegenerate, IsNonDegenerate, hkt1, dotOrth_eq_bot_iff,
      ← dotOrth_eq_bot_iff (totalImg (spaceTranspose 𝒜)), ← hkt2]
    exact and_comm
  exact ⟨hr, hc, ⟨fun h => ⟨hc.mp h.2, hr.mp h.1⟩, fun h => ⟨hr.mpr h.2, hc.mpr h.1⟩⟩,
    hnd, ⟨fun h => ⟨hnd.mp h.1, hc.mp h.2.2, hr.mp h.2.1⟩,
      fun h => ⟨hnd.mpr h.1, hr.mpr h.2.2, hc.mpr h.2.1⟩⟩⟩

/-- `skew3Space F` (`so_3(F)`) is primitive over every field `F`. -/
theorem isPrimitive_skew3Space (F : Type*) [Field F] : IsPrimitive (skew3Space F) := by
  have he_ne : ∀ i : Fin 3, (Pi.single i (1 : F) : Fin 3 → F) ≠ 0 := fun i h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h i)
  have he_reg : ∀ i : Fin 3, skew3Mat (Pi.single i (1 : F)) ∈ regSet (skew3Space F) := fun i =>
    ⟨skew3Mat_mem _, by rw [skew3Mat_rank_eq_two (he_ne i), spaceRank_skew3Space]⟩
  have hrow : IsRowPrimitive (skew3Space F) := by
    rw [IsRowPrimitive, eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    ext i
    have hmem := mem_commonRegImg_iff.mp hy (skew3Mat (Pi.single i 1)) (he_reg i)
    rw [(skew3Mat_ker_and_range (he_ne i)).2, mem_dotOrth_iff] at hmem
    have hdot := hmem (Pi.single i 1) (Submodule.subset_span rfl)
    simpa [dotProduct, Pi.single_apply] using hdot
  have hcol : IsColPrimitive (skew3Space F) := by
    rw [IsColPrimitive, eq_top_iff]
    intro v _
    have hv_eq : v = ∑ i : Fin 3, v i • (Pi.single i (1 : F) : Fin 3 → F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine le_iSup (fun A : regSet (skew3Space F) => LinearMap.ker A.1.mulVecLin)
      ⟨skew3Mat (Pi.single i 1), he_reg i⟩ ?_
    rw [(skew3Mat_ker_and_range (he_ne i)).1]
    exact Submodule.subset_span rfl
  have hnd : IsNonDegenerate (skew3Space F) := by
    constructor
    · rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have h0 := mem_commonKer_iff.mp hv (skew3Mat (Pi.single (0 : Fin 3) 1)) (skew3Mat_mem _)
      have h1 := mem_commonKer_iff.mp hv (skew3Mat (Pi.single (1 : Fin 3) 1)) (skew3Mat_mem _)
      have h0m : v ∈ LinearMap.ker (skew3Mat (Pi.single (0 : Fin 3) 1)).mulVecLin := h0
      have h1m : v ∈ LinearMap.ker (skew3Mat (Pi.single (1 : Fin 3) 1)).mulVecLin := h1
      rw [(skew3Mat_ker_and_range (he_ne 0)).1, Submodule.mem_span_singleton] at h0m
      rw [(skew3Mat_ker_and_range (he_ne 1)).1, Submodule.mem_span_singleton] at h1m
      obtain ⟨a, ha⟩ := h0m
      obtain ⟨b, hb⟩ := h1m
      have ha0 : a = 0 := by
        have := congrFun (ha.trans hb.symm) 0
        simpa [Pi.single_apply] using this
      subst ha0; simpa using ha.symm
    · rw [eq_top_iff]
      intro y _
      have hy_eq : y = ∑ i : Fin 3, y i • (Pi.single i (1 : F) : Fin 3 → F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      let j : Fin 3 := if i = 0 then 1 else 0
      have hji : j ≠ i := by fin_cases i <;> decide
      refine le_iSup (fun A : skew3Space F => LinearMap.range A.1.mulVecLin)
        ⟨skew3Mat (Pi.single j 1), skew3Mat_mem _⟩ ?_
      rw [(skew3Mat_ker_and_range (he_ne j)).2, mem_dotOrth_iff]
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [dotProduct_smul]
      have h0 : dotProduct (Pi.single i (1 : F)) (Pi.single j (1 : F)) = 0 := by
        simp [dotProduct, Pi.single_apply, hji]
      rw [h0, smul_zero]
  exact ⟨hnd, hrow, hcol⟩

/-- Maximal compression matrix space `C^{m,n}_{U ← V} = { A ∈ M(m × n, F) : A(V) ≤ U }`. -/
def maxCompSpace {F : Type*} [Field F] {m n : ℕ}
    (U : Submodule F (Fin m → F)) (V : Submodule F (Fin n → F)) : RectMatSpace F m n where
  carrier := { A | Submodule.map A.mulVecLin V ≤ U }
  add_mem' {A B} hA hB := by
    rintro y ⟨v, hv, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by simp
    rw [hadd]
    exact U.add_mem (hA ⟨v, hv, rfl⟩) (hB ⟨v, hv, rfl⟩)
  zero_mem' := by rintro y ⟨v, -, rfl⟩; simp
  smul_mem' c {A} hA := by
    rintro y ⟨v, hv, rfl⟩
    have hsm : (c • A).mulVecLin v = c • A.mulVecLin v := by simp
    rw [hsm]
    exact U.smul_mem c (hA ⟨v, hv, rfl⟩)

/-- Standard maximal compression matrix space `C^{m,n}_{p,q}`: all `m × n` matrices vanishing on
rows `≥ p` and columns `≥ q`. -/
def stdComp (F : Type*) [Field F] (m n p q : ℕ) : RectMatSpace F m n where
  carrier := { A | ∀ (i : Fin m) (j : Fin n), p ≤ i.val → q ≤ j.val → A i j = 0 }
  add_mem' {A B} hA hB i j hi hj := by simp [hA i j hi hj, hB i j hi hj]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c {A} hA i j hi hj := by simp [hA i j hi hj]

/-- Standard complement `C̄^{m,n}_{p,q}` of `stdComp`: all `m × n` matrices vanishing on the first
`p` rows and first `q` columns. -/
def stdCompCompl (F : Type*) [Field F] (m n p q : ℕ) : RectMatSpace F m n where
  carrier := { A | ∀ (i : Fin m) (j : Fin n), (i.val < p ∨ j.val < q) → A i j = 0 }
  add_mem' {A B} hA hB i j h := by simp [hA i j h, hB i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' c {A} hA i j h := by simp [hA i j h]

/-- `C^{m,n}_{0,0} = ⊥` (Section 1.2 remark). -/
@[simp]
theorem stdComp_zero_zero (F : Type*) [Field F] (m n : ℕ) :
    stdComp F m n 0 0 = ⊥ := by
  ext A
  simp only [Submodule.mem_bot]
  constructor
  · intro hA; ext i j; exact hA i j (Nat.zero_le _) (Nat.zero_le _)
  · rintro rfl _ _ _ _; rfl

/-- Linear projection `projComp p q` onto `stdComp F m n p q` along `stdCompCompl F m n p q`. -/
def projComp {F : Type*} [CommRing F] {m n : ℕ} (p q : ℕ) :
    Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun A := Matrix.of fun i j => if p ≤ i.val ∧ q ≤ j.val then 0 else A i j
  map_add' A B := by ext i j; by_cases h : p ≤ i.val ∧ q ≤ j.val <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : p ≤ i.val ∧ q ≤ j.val <;> simp [h]

/-- Linear projection `projCompl p q` onto `stdCompCompl F m n p q` along `stdComp F m n p q`. -/
def projCompl {F : Type*} [CommRing F] {m n : ℕ} (p q : ℕ) :
    Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun A := Matrix.of fun i j => if p ≤ i.val ∧ q ≤ j.val then A i j else 0
  map_add' A B := by ext i j; by_cases h : p ≤ i.val ∧ q ≤ j.val <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : p ≤ i.val ∧ q ≤ j.val <;> simp [h]

/-- Decomposition identity `projComp p q A + projCompl p q A = A`. -/
theorem projComp_add_projCompl {F : Type*} [CommRing F] {m n : ℕ} (p q : ℕ)
    (A : Matrix (Fin m) (Fin n) F) :
    projComp p q A + projCompl p q A = A := by
  ext i j
  by_cases h : p ≤ i.val ∧ q ≤ j.val <;> simp [projComp, projCompl, h]

/-- `stdComp F m n p q` and `stdCompCompl F m n p q` are complementary subspaces of `M(m × n, F)`. -/
theorem isCompl_stdComp_stdCompCompl (F : Type*) [Field F] (m n p q : ℕ) :
    IsCompl (stdComp F m n p q) (stdCompCompl F m n p q) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro A ⟨h1, h2⟩
    rw [Submodule.mem_bot]
    ext i j
    by_cases h : p ≤ i.val ∧ q ≤ j.val
    · exact h1 i j h.1 h.2
    · exact h2 i j (by omega)
  · rw [codisjoint_iff, eq_top_iff]
    intro A _
    rw [← projComp_add_projCompl p q A]
    refine Submodule.add_mem_sup ?_ ?_
    · intro i j hi hj; simp [projComp, hi, hj]
    · intro i j h
      have hnot : ¬ (p ≤ i.val ∧ q ≤ j.val) := by omega
      simp [projCompl, hnot]

/-- Block embedding `embedBlock p q r s hr hs` placing an `r × s` matrix `P` at rows `[p, p + r)`
and columns `[q, q + s)` inside `M(m × n, F)` with zeros elsewhere. -/
def embedBlock {F : Type*} [CommRing F] {m n r s : ℕ}
    (p q : ℕ) (_hr : p + r ≤ m) (_hs : q + s ≤ n) :
    Matrix (Fin r) (Fin s) F →ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun P := Matrix.of fun i j =>
    if h : p ≤ i.val ∧ i.val < p + r ∧ q ≤ j.val ∧ j.val < q + s then
      P ⟨i.val - p, by omega⟩ ⟨j.val - q, by omega⟩
    else 0
  map_add' P Q := by
    ext i j
    by_cases h : p ≤ i.val ∧ i.val < p + r ∧ q ≤ j.val ∧ j.val < q + s <;> simp [h]
  map_smul' c P := by
    ext i j
    by_cases h : p ≤ i.val ∧ i.val < p + r ∧ q ≤ j.val ∧ j.val < q + s <;> simp [h]

/-- `embedBlock` is injective. -/
theorem embedBlock_injective {F : Type*} [CommRing F] {m n r s : ℕ}
    (p q : ℕ) (hr : p + r ≤ m) (hs : q + s ≤ n) :
    Function.Injective (embedBlock (F := F) (m := m) (n := n) (r := r) (s := s) p q hr hs) := by
  intro P Q hPQ
  ext i j
  have h := congrFun (congrFun hPQ ⟨p + i.val, by omega⟩) ⟨q + j.val, by omega⟩
  have hcond : p ≤ p + i.val ∧ p + i.val < p + r ∧ q ≤ q + j.val ∧ q + j.val < q + s := by omega
  simpa [embedBlock, hcond] using h

/-- `embedBlock` lands inside `stdCompCompl F m n p q` and is fixed by `projCompl p q`. -/
theorem projCompl_embedBlock {F : Type*} [CommRing F] {m n r s : ℕ}
    (p q : ℕ) (hr : p + r ≤ m) (hs : q + s ≤ n) (P : Matrix (Fin r) (Fin s) F) :
    projCompl p q (embedBlock p q hr hs P) = embedBlock p q hr hs P := by
  ext i j
  by_cases h : p ≤ i.val ∧ i.val < p + r ∧ q ≤ j.val ∧ j.val < q + s
  · simp [projCompl, embedBlock, h]
  · by_cases h2 : p ≤ i.val ∧ q ≤ j.val <;> simp [projCompl, embedBlock, h, h2]

/-- `embedBlock` preserves matrix rank: `(embedBlock p q hr hs P).rank = P.rank`. -/
theorem rank_embedBlock {F : Type*} [Field F] {m n r s : ℕ}
    (p q : ℕ) (hr : p + r ≤ m) (hs : q + s ≤ n) (P : Matrix (Fin r) (Fin s) F) :
    (embedBlock p q hr hs P).rank = P.rank := by
  let embV : (Fin r → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun y i => if h : p ≤ i.val ∧ i.val < p + r then y ⟨i.val - p, by omega⟩ else 0
      map_add' := fun y₁ y₂ => by ext i; by_cases h : p ≤ i.val ∧ i.val < p + r <;> simp [h]
      map_smul' := fun c y => by ext i; by_cases h : p ≤ i.val ∧ i.val < p + r <;> simp [h] }
  have hinj : Function.Injective embV := by
    intro y₁ y₂ h
    ext i
    have hi := congrFun h ⟨p + i.val, by omega⟩
    have hc : p ≤ p + i.val ∧ p + i.val < p + r := by omega
    simpa [embV, hc] using hi
  have hrange : LinearMap.range (embedBlock p q hr hs P).mulVecLin =
      (LinearMap.range P.mulVecLin).map embV := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨P.mulVec (fun j => x ⟨q + j.val, by omega⟩), ⟨_, rfl⟩, ?_⟩
      ext i
      by_cases hi : p ≤ i.val ∧ i.val < p + r
      · simp only [embV, LinearMap.coe_mk, AddHom.coe_mk, hi]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, embedBlock]
        symm
        rw [sum_fin_slice hs _ (fun j hj => by
          have hnot : ¬ (p ≤ i.val ∧ i.val < p + r ∧ q ≤ j.val ∧ j.val < q + s) :=
            fun h => hj h.2.2
          simp [hnot])]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : p ≤ i.val ∧ i.val < p + r ∧ q ≤ q + j.val ∧ q + j.val < q + s := by omega
        simp [hc]
      · simp only [embV, LinearMap.coe_mk, AddHom.coe_mk, hi]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, embedBlock]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ (p ≤ i.val ∧ i.val < p + r ∧ q ≤ j.val ∧ j.val < q + s) :=
          fun h => hi ⟨h.1, h.2.1⟩
        simp [hnot]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨fun j => if h : q ≤ j.val ∧ j.val < q + s then x ⟨j.val - q, by omega⟩ else 0, ?_⟩
      ext i
      by_cases hi : p ≤ i.val ∧ i.val < p + r
      · simp only [embV, LinearMap.coe_mk, AddHom.coe_mk, hi]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, embedBlock]
        rw [sum_fin_slice hs _ (fun j hj => by simp [hj])]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc1 : q ≤ q + j.val ∧ q + j.val < q + s := by omega
        have hc2 : p ≤ i.val ∧ i.val < p + r ∧ q ≤ q + j.val ∧ q + j.val < q + s := by omega
        simp [hc1, hc2]
      · simp only [embV, LinearMap.coe_mk, AddHom.coe_mk, hi]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, embedBlock]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ (p ≤ i.val ∧ i.val < p + r ∧ q ≤ j.val ∧ j.val < q + s) :=
          fun h => hi ⟨h.1, h.2.1⟩
        simp [hnot]
  unfold Matrix.rank
  rw [hrange]
  exact finrank_map_of_inj hinj _

/-- Universal block rank ceiling: if `projCompl p q M = embedBlock p q hr hs P`, then
`M.rank ≤ p + q + P.rank`. -/
theorem rank_le_p_add_q_add_block {F : Type*} [Field F] {m n r s : ℕ}
    {p q : ℕ} (hr : p + r ≤ m) (hs : q + s ≤ n)
    (M : Matrix (Fin m) (Fin n) F) (P : Matrix (Fin r) (Fin s) F)
    (hblock : projCompl p q M = embedBlock p q hr hs P) :
    M.rank ≤ p + q + P.rank := by
  let Mrow : Matrix (Fin m) (Fin n) F := Matrix.of fun i j => if i.val < p then M i j else 0
  let Mcol : Matrix (Fin m) (Fin n) F :=
    Matrix.of fun i j => if p ≤ i.val ∧ j.val < q then M i j else 0
  have hsum : M = Mrow + Mcol + embedBlock p q hr hs P := by
    rw [← hblock]
    ext i j
    by_cases hi : i.val < p
    · have hnot : ¬ (p ≤ i.val) := by omega
      simp [Mrow, Mcol, projCompl, hi, hnot]
    · have hi' : p ≤ i.val := by omega
      by_cases hj : j.val < q
      · have hnot : ¬ (q ≤ j.val) := by omega
        simp [Mrow, Mcol, projCompl, hi, hi', hj, hnot]
      · have hj' : q ≤ j.val := by omega
        simp [Mrow, Mcol, projCompl, hi, hi', hj, hj']
  have hrow_rank : Mrow.rank ≤ p := by
    let U : Submodule F (Fin m → F) :=
      { carrier := { y | ∀ i : Fin m, p ≤ i.val → y i = 0 }
        add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c {a} ha i hi => by simp [ha i hi] }
    have hsub : LinearMap.range Mrow.mulVecLin ≤ U := by
      rintro _ ⟨x, rfl⟩ i hi
      have hnot : ¬ (i.val < p) := by omega
      simp [Matrix.mulVec, dotProduct, Mrow, hnot]
    have hU : Module.finrank F U ≤ p := by
      let f : U →ₗ[F] (Fin (min p m) → F) :=
        { toFun := fun y i => y.1 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right p m)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        ext i
        by_cases hi : i.val < p
        · exact congrFun hab ⟨i.val, lt_min hi i.isLt⟩
        · rw [a.2 i (by omega), b.2 i (by omega)]
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_pi, Fintype.card_fin] at hle
      exact hle.trans (min_le_left p m)
    exact (Submodule.finrank_mono hsub).trans hU
  have hcol_rank : Mcol.rank ≤ q := by
    let V : Submodule F (Fin n → F) :=
      { carrier := { x | ∀ j : Fin n, j.val < q → x j = 0 }
        add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c {a} ha j hj => by simp [ha j hj] }
    have hV : V ≤ LinearMap.ker Mcol.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker]
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Mcol, Matrix.of_apply,
        Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < q
      · simp [hx j hj]
      · simp [hj]
    have hcodim : n - q ≤ Module.finrank F V := by
      let f : (Fin n → F) →ₗ[F] (Fin (min q n) → F) :=
        { toFun := fun x j => x ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right q n)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker : LinearMap.ker f = V := by
        ext x
        simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · intro hx j hj
          exact congrFun hx ⟨j.val, lt_min hj j.isLt⟩
        · intro hx
          ext j
          exact hx ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right q n)⟩
            (lt_of_lt_of_le j.isLt (min_le_left q n))
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hker, Module.finrank_pi, Fintype.card_fin] at hrn
      have hrle : Module.finrank F (LinearMap.range f) ≤ min q n := by
        have h := Submodule.finrank_le (LinearMap.range f)
        rwa [Module.finrank_pi, Fintype.card_fin] at h
      have hmin : min q n ≤ q := min_le_left q n
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker Mcol.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hker_ge := hcodim.trans (Submodule.finrank_mono hV)
    have hrank : Mcol.rank = Module.finrank F (LinearMap.range Mcol.mulVecLin) := rfl
    omega
  calc M.rank = (Mrow + Mcol + embedBlock p q hr hs P).rank := by rw [hsum]
    _ ≤ (Mrow + Mcol).rank + (embedBlock p q hr hs P).rank := matrix_rank_add_le _ _
    _ ≤ Mrow.rank + Mcol.rank + P.rank := by
        rw [rank_embedBlock]
        have := matrix_rank_add_le Mrow Mcol
        omega
    _ ≤ p + q + P.rank := by omega

/-- Rank of the standard maximal compression space `stdComp F m n p q`: when `p + q ≤ min m n`,
`spaceRank (stdComp F m n p q) = p + q`. -/
theorem spaceRank_stdComp {F : Type*} [Field F] {m n p q : ℕ} (hpq : p + q ≤ min m n) :
    spaceRank (stdComp F m n p q) = p + q := by
  apply le_antisymm
  · rw [spaceRank_le_iff]
    intro M hM
    have h0 : projCompl p q M = embedBlock p q (r := 0) (s := 0) (by omega) (by omega) 0 := by
      ext i j
      by_cases h : p ≤ i.val ∧ q ≤ j.val
      · simp [projCompl, embedBlock, h, hM i j h.1 h.2]
      · simp [projCompl, embedBlock, h]
    have hle := rank_le_p_add_q_add_block (r := 0) (s := 0) (by omega) (by omega) M 0 h0
    have h0r : (0 : Matrix (Fin 0) (Fin 0) F).rank = 0 := by
      have : LinearMap.range (0 : Matrix (Fin 0) (Fin 0) F).mulVecLin = ⊥ := by ext y; simp
      change Module.finrank F (LinearMap.range (0 : Matrix (Fin 0) (Fin 0) F).mulVecLin) = 0
      rw [this, finrank_bot]
    omega
  · let M : Matrix (Fin m) (Fin n) F := Matrix.of fun i j =>
      if (i.val < p ∧ j.val = q + i.val) ∨ (p ≤ i.val ∧ i.val < p + q ∧ j.val = i.val - p)
      then (1 : F) else 0
    have hM_mem : M ∈ stdComp F m n p q := by
      intro i j hi hj
      have hnot : ¬ ((i.val < p ∧ j.val = q + i.val) ∨
          (p ≤ i.val ∧ i.val < p + q ∧ j.val = i.val - p)) := by omega
      simp [M, hnot]
    let rowIdx : Fin (p + q) → Fin m := fun k => ⟨k.val, by omega⟩
    let colIdx : Fin (p + q) → Fin n := fun k =>
      if h : k.val < p then ⟨q + k.val, by omega⟩ else ⟨k.val - p, by omega⟩
    have hsub : M.submatrix rowIdx colIdx = (1 : Matrix (Fin (p + q)) (Fin (p + q)) F) := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.one_apply, M, rowIdx, colIdx, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a.val < p
        · simp [ha]
        · have hc : p ≤ a.val ∧ a.val < p + q := by omega
          simp [ha, hc]
      · have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
        by_cases hb : b.val < p
        · simp only [hab, ↓reduceIte, hb, ↓reduceDIte]
          split_ifs with hc
          · exfalso; omega
          · rfl
        · simp only [hab, ↓reduceIte, hb, ↓reduceDIte]
          split_ifs with hc
          · exfalso; omega
          · rfl
    have hrank : p + q ≤ M.rank :=
      rank_ge_of_invertible_submatrix rowIdx colIdx (by rw [hsub, Matrix.det_one]; exact one_ne_zero)
    exact hrank.trans (rank_le_spaceRank hM_mem)

/-- A compression matrix space of parameter `(p, q)` is a subspace of `maxCompSpace U V`
(`dim U = p`, `n - dim V = q`, `p + q < min m n`) whose rank equals `p + q`. -/
def IsCompressionSpace {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (p q : ℕ) : Prop :=
  p + q < min m n ∧ spaceRank 𝒜 = p + q ∧
  ∃ (U : Submodule F (Fin m → F)) (V : Submodule F (Fin n → F)),
    Module.finrank F U = p ∧ Module.finrank F V + q = n ∧ 𝒜 ≤ maxCompSpace U V

/-- Convert any `F`-linear automorphism of `F^m` to an element of `GL(m, F)`. -/
noncomputable def glOfLinearEquiv {F : Type*} [Field F] {m : ℕ}
    (e : (Fin m → F) ≃ₗ[F] (Fin m → F)) : GL (Fin m) F where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

/-- Action of `glOfLinearEquiv e` on vectors agrees with `e`. -/
@[simp]
theorem glOfLinearEquiv_mulVec {F : Type*} [Field F] {m : ℕ}
    (e : (Fin m → F) ≃ₗ[F] (Fin m → F)) (v : Fin m → F) :
    (glOfLinearEquiv e).val.mulVec v = e v := by
  change (LinearMap.toMatrix' e.toLinearMap).mulVec v = e.toLinearMap v
  exact LinearMap.toMatrix'_mulVec e.toLinearMap v

/-- Standard head subspace `span {e_0, ..., e_{k-1}} ≤ F^m`. -/
def headSubspace (F : Type*) [Field F] (m k : ℕ) : Submodule F (Fin m → F) where
  carrier := { v | ∀ i : Fin m, k ≤ i.val → v i = 0 }
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {a} ha i hi := by simp [ha i hi]

/-- Standard tail subspace `span {e_k, ..., e_{m-1}} ≤ F^m`. -/
def tailSubspace (F : Type*) [Field F] (m k : ℕ) : Submodule F (Fin m → F) where
  carrier := { v | ∀ i : Fin m, i.val < k → v i = 0 }
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {a} ha i hi := by simp [ha i hi]

/-- `headSubspace F m k` and `tailSubspace F m k` are complementary subspaces of `F^m`, with
dimensions `k` and `m - k` when `k ≤ m`. -/
theorem headSubspace_tailSubspace_props (F : Type*) [Field F] {m k : ℕ} (hk : k ≤ m) :
    IsCompl (headSubspace F m k) (tailSubspace F m k) ∧
    Module.finrank F (headSubspace F m k) = k ∧
    Module.finrank F (tailSubspace F m k) = m - k := by
  have hcompl : IsCompl (headSubspace F m k) (tailSubspace F m k) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro v ⟨h1, h2⟩
      rw [Submodule.mem_bot]
      ext i
      by_cases hi : i.val < k
      · exact h2 i hi
      · exact h1 i (by omega)
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      let vH : Fin m → F := fun i => if i.val < k then v i else 0
      let vT : Fin m → F := fun i => if i.val < k then 0 else v i
      have hEq : v = vH + vT := by
        ext i; by_cases hi : i.val < k <;> simp [vH, vT, hi]
      rw [hEq]
      refine Submodule.add_mem_sup ?_ ?_
      · intro i hi
        have hnot : ¬ (i.val < k) := by omega
        simp [vH, hnot]
      · intro i hi; simp [vT, hi]
  let eH : headSubspace F m k ≃ₗ[F] (Fin k → F) :=
    { toFun := fun v i => v.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      invFun := fun y =>
        ⟨fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else 0,
         fun i hi => by
           have hnot : ¬ (i.val < k) := by omega
           simp [hnot]⟩
      left_inv := fun v => by
        apply Subtype.ext; ext i
        by_cases hi : i.val < k
        · simp [hi]
        · simp [hi, v.2 i (by omega)]
      right_inv := fun y => by ext i; simp [i.isLt]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdimH : Module.finrank F (headSubspace F m k) = k := by
    rw [eH.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (headSubspace F m k) (tailSubspace F m k)
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_pi, Fintype.card_fin, hdimH] at hsum
  exact ⟨hcompl, hdimH, by omega⟩

/-- For any subspace `U ≤ F^m` of dimension `k`, there exists `g ∈ GL(m, F)` mapping `U` onto
`headSubspace F m k`. -/
theorem exists_gl_map_submodule_head {F : Type*} [Field F] {m : ℕ}
    (U : Submodule F (Fin m → F)) :
    ∃ g : GL (Fin m) F, U.map g.val.mulVecLin = headSubspace F m (Module.finrank F U) := by
  set k := Module.finrank F U with hk_def
  have hk : k ≤ m := by
    have h := Submodule.finrank_le U
    rwa [Module.finrank_pi, Fintype.card_fin] at h
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have ⟨hHT, hdimH, hdimT⟩ := headSubspace_tailSubspace_props F hk
  have hdimW : Module.finrank F W = m - k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_fin] at h
    omega
  let e1 : U ≃ₗ[F] headSubspace F m k := LinearEquiv.ofFinrankEq U (headSubspace F m k) (by omega)
  let e2 : W ≃ₗ[F] tailSubspace F m k := LinearEquiv.ofFinrankEq W (tailSubspace F m k) (by omega)
  let eUW : (U × W) ≃ₗ[F] (Fin m → F) := Submodule.prodEquivOfIsCompl U W hUW
  let eHT : (headSubspace F m k × tailSubspace F m k) ≃ₗ[F] (Fin m → F) :=
    Submodule.prodEquivOfIsCompl (headSubspace F m k) (tailSubspace F m k) hHT
  let e : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    eUW.symm.trans ((e1.prodCongr e2).trans eHT)
  refine ⟨glOfLinearEquiv e, ?_⟩
  ext y
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply, glOfLinearEquiv_mulVec]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : eUW.symm u = (⟨u, hu⟩, 0) :=
      eUW.symm_apply_eq.mpr (by simp [eUW])
    have h2 : e u = (e1 ⟨u, hu⟩).1 := by
      simp [e, h1, eHT]
    rw [h2]
    exact (e1 ⟨u, hu⟩).2
  · intro hy
    let u := e1.symm ⟨y, hy⟩
    refine ⟨u.1, u.2, ?_⟩
    have h1 : eUW.symm u.1 = (u, 0) :=
      eUW.symm_apply_eq.mpr (by simp [eUW])
    simp [e, h1, eHT, u]

/-- For any subspace `V ≤ F^n` of dimension `n - s` (with `s ≤ n`), there exists `h ∈ GL(n, F)`
mapping `V` onto `tailSubspace F n s`. -/
theorem exists_gl_map_submodule_tail {F : Type*} [Field F] {n s : ℕ}
    (V : Submodule F (Fin n → F)) (hdim : Module.finrank F V + s = n) :
    ∃ h : GL (Fin n) F, V.map h.val.mulVecLin = tailSubspace F n s := by
  have hs : s ≤ n := by omega
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have ⟨hHT, hdimH, hdimT⟩ := headSubspace_tailSubspace_props F hs
  have hdimW : Module.finrank F W = s := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hVW.sup_eq_top, hVW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_fin] at h
    omega
  let e1 : V ≃ₗ[F] tailSubspace F n s := LinearEquiv.ofFinrankEq V (tailSubspace F n s) (by omega)
  let e2 : W ≃ₗ[F] headSubspace F n s := LinearEquiv.ofFinrankEq W (headSubspace F n s) (by omega)
  let eVW : (V × W) ≃ₗ[F] (Fin n → F) := Submodule.prodEquivOfIsCompl V W hVW
  let eTH : (tailSubspace F n s × headSubspace F n s) ≃ₗ[F] (Fin n → F) :=
    Submodule.prodEquivOfIsCompl (tailSubspace F n s) (headSubspace F n s) hHT.symm
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    eVW.symm.trans ((e1.prodCongr e2).trans eTH)
  refine ⟨glOfLinearEquiv e, ?_⟩
  ext y
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply, glOfLinearEquiv_mulVec]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : eVW.symm v = (⟨v, hv⟩, 0) :=
      eVW.symm_apply_eq.mpr (by simp [eVW])
    have h2 : e v = (e1 ⟨v, hv⟩).1 := by
      simp [e, h1, eTH]
    rw [h2]
    exact (e1 ⟨v, hv⟩).2
  · intro hy
    let v := e1.symm ⟨y, hy⟩
    refine ⟨v.1, v.2, ?_⟩
    have h1 : eVW.symm v.1 = (v, 0) :=
      eVW.symm_apply_eq.mpr (by simp [eVW])
    simp [e, h1, eTH, v]

/-- Any `maxCompSpace U V` with `dim U = p` and `dim V + q = n` is `GL(m, F) × GL(n, F)`-equivalent
to the standard maximal compression space `stdComp F m n p q`. -/
theorem exists_spaceAct_maxCompSpace_eq_stdComp {F : Type*} [Field F] {m n p q : ℕ}
    (U : Submodule F (Fin m → F)) (V : Submodule F (Fin n → F))
    (hU : Module.finrank F U = p) (hV : Module.finrank F V + q = n) :
    ∃ (g : GL (Fin m) F) (h : GL (Fin n) F),
      spaceAct g h (maxCompSpace U V) = stdComp F m n p q := by
  obtain ⟨g, hg⟩ := exists_gl_map_submodule_head U
  obtain ⟨h, hh⟩ := exists_gl_map_submodule_tail V hV
  rw [hU] at hg
  refine ⟨g, h, ?_⟩
  ext B
  rw [mem_spaceAct_iff]
  constructor
  · intro hB i j hi hj
    have hj_tail : (Pi.single j (1 : F) : Fin n → F) ∈ tailSubspace F n q := by
      intro k hk
      have hne : k ≠ j := fun hEq => by omega
      simp [hne]
    rw [← hh, Submodule.mem_map] at hj_tail
    obtain ⟨v, hv, hhv⟩ := hj_tail
    have hmemU : (matAct g⁻¹ h⁻¹ B).mulVec v ∈ U := hB ⟨v, hv, rfl⟩
    have hmemH : g.val.mulVec ((matAct g⁻¹ h⁻¹ B).mulVec v) ∈ headSubspace F m p := by
      rw [← hg]; exact ⟨_, hmemU, rfl⟩
    have hsimp : g.val.mulVec ((matAct g⁻¹ h⁻¹ B).mulVec v) = B.mulVec (Pi.single j 1) := by
      change g.val.mulVec ((g.inv * B * h.val).mulVec v) = B.mulVec (Pi.single j 1)
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.val_inv, Matrix.one_mul,
        ← Matrix.mulVec_mulVec]
      exact congrArg B.mulVec hhv
    rw [hsimp] at hmemH
    simpa [Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_mul, mul_one] using hmemH i hi
  · intro hB
    rintro y ⟨v, hv, rfl⟩
    have hhv : h.val.mulVec v ∈ tailSubspace F n q := by rw [← hh]; exact ⟨v, hv, rfl⟩
    have hBy : B.mulVec (h.val.mulVec v) ∈ headSubspace F m p := by
      intro i hi
      change ∑ j : Fin n, B i j * (h.val.mulVec v) j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < q
      · rw [hhv j hj, mul_zero]
      · rw [hB i j hi (by omega), zero_mul]
    rw [← hg, Submodule.mem_map] at hBy
    obtain ⟨u, hu, hgu⟩ := hBy
    have hEq : (matAct g⁻¹ h⁻¹ B).mulVecLin v = u := by
      apply (vecActEquiv g).injective
      change g.val.mulVec ((g.inv * B * h.val).mulVec v) = g.val.mulVec u
      have hgu' : g.val.mulVec u = B.mulVec (h.val.mulVec v) := hgu
      rw [hgu', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, g.val_inv, Matrix.one_mul]
    exact hEq ▸ hu

/-- Rank of `maxCompSpace U V` equals `dim U + (n - dim V)` whenever `dim U + (n - dim V) ≤ min m n`. -/
theorem spaceRank_maxCompSpace {F : Type*} [Field F] {m n : ℕ}
    (U : Submodule F (Fin m → F)) (V : Submodule F (Fin n → F))
    (hbound : Module.finrank F U + (n - Module.finrank F V) ≤ min m n) :
    spaceRank (maxCompSpace U V) = Module.finrank F U + (n - Module.finrank F V) := by
  have hV_le : Module.finrank F V ≤ n := by
    have h := Submodule.finrank_le V
    rwa [Module.finrank_pi, Fintype.card_fin] at h
  obtain ⟨g, h, hact⟩ :=
    exists_spaceAct_maxCompSpace_eq_stdComp (q := n - Module.finrank F V) U V rfl (by omega)
  rw [← spaceRank_spaceAct g h, hact, spaceRank_stdComp hbound]

end PNP.LQ17RankCriticalCharacterization
