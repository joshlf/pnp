/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lovett18GMMDSZeroPatternCore
import PNP.STV01ReedSolomonListDecodingCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Order `MDS(L)`, `GM-MDS` Duality, and the Generalized Singleton Bound (`BGM23`)

This module formalizes higher-order `MDS(L)` codes (Roth, *IEEE Trans. Inf. Theory '22*,
`doi:10.1109/tit.2022.3194521`; Shangguan–Tamo, *STOC '20*, `doi:10.1145/3357713.3384295`;
Goldberg–Shangguan–Tamo, *IEEE Trans. Inf. Theory '23*, `doi:10.1109/tit.2022.3222877`) and
the full equivalence theorem of Brakensiek–Gopi–Makam (*STOC '23*,
`doi:10.1145/3564246.3585128`; *SICOMP '24*, `doi:10.1137/23m1598064`; also crediting
Brakensiek–Dhar–Gopi, *IEEE Trans. Inf. Theory '24*, `doi:10.1109/tit.2024.3449030` on
field-size constructions and lower bounds):

## Main Results

1. **Column-span intersections & `MDS(L)` (`Section 1`):**
   - Defines `colSpan G A`, set partitions `FinPart L`, and the combinatorial generic
     intersection dimension `genericInterDim k A`.
   - Defines `IsMDSOrder L G` (`MDS(L)`) and proves `IsMDSOrder 1 G ↔ IsMDSMatrix G ↔ IsMDSOrder 2 G`,
     order monotonicity `L₁ ≤ L₂ → IsMDSOrder L₂ G → IsMDSOrder L₁ G`, and the unconditional lower
     bound `genericInterDim k A ≤ finrank (⨅ j, colSpan G (A j))` for all MDS matrices `G`.
2. **Submodular partition uncrossing & Order-`L` Generic Zero Patterns (`Section 2`):**
   - Proves that tight partitions minimizing the submodular partition score are closed under both
     refinement (`meet`) and coarsening (`join`), yielding both the **Unique Finest Tight Partition**
     and the **Unique Coarsest Tight Partition**.
   - Proves the BGM23 order-`L` generic zero-pattern characterization (`orderGZP_partition_iff_weights`)
     and the maximal `|A'_j| = k - δ j` padding lemma (`gzp_pad_to_tight_weights`).
3. **`MDS(L) ⇔ GZP(L)` equivalence & finite-field Vandermonde realization (`Section 3`):**
   - Proves `isGZP_iff_isMDSOrder` (`GZP(L) ⇔ MDS(L)`) for all `L ≥ 1`, and the null-intersection
     reduction (`isMDSOrder_iff_null_intersection`).
   - Uses `Lovett18GMMDSZeroPatternCore` to construct Vandermonde codes simultaneously satisfying
     `IsGZP L` and `IsMDSOrder L` over finite fields.
4. **Duality `MDS(L + 1) ⇔ LD-MDS(≤ L)` & Generalized Singleton Bound (`Section 4`):**
   - Defines the dual linear code `dualCode G = LinearMap.ker G.mulVecLin` and average-radius
     list-decodability `IsLDMDSLe L C`, proving `isMDSOrder_succ_iff_dual_isLDMDSLe`.
   - Proves the **Generalized Singleton Bound** (`generalized_singleton_list_size_bound`): every
     Hamming ball of radius `r ≤ (L / (L + 1)) * (n - dim C)` contains at most `L` codewords.
   - Bridges to `PNP.STV01ReedSolomonListDecodingCore.johnson_list_size_bound` showing that
     `(L / (L + 1)) * (1 - R)` strictly exceeds the Johnson radius `1 - √R` whenever `1 / L^2 < R < 1`.
-/

set_option autoImplicit false

namespace PNP.BGM23HigherOrderMDSSingletonCore

open PNP.Lovett18GMMDS
open scoped Matrix

/-! ## Section 1: Column-Span Subspaces, Partitions, and Higher-Order `MDS(L)` -/

section SubspacesAndMDSOrder

variable {F : Type*} [Field F]

/-- The `j`-th column vector of a `k × n` matrix `G`. -/
def colVec {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (j : Fin n) : Fin k → F := fun i => G i j

/-- The column-span subspace `G_A ≤ (Fin k → F)` spanned by columns indexed by `A : Finset (Fin n)`. -/
def colSpan {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (A : Finset (Fin n)) :
    Submodule F (Fin k → F) := Submodule.span F (Set.range fun j : A => colVec G j.1)

/-- Every column vector `colVec G j` with `j ∈ A` lies in `colSpan G A`. -/
theorem mem_colSpan_colVec {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) {A : Finset (Fin n)}
    {j : Fin n} (hj : j ∈ A) : colVec G j ∈ colSpan G A := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

/-- Monotonicity of `colSpan G` under column-subset inclusion. -/
theorem colSpan_mono {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) {A B : Finset (Fin n)}
    (hAB : A ⊆ B) : colSpan G A ≤ colSpan G B := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  exact mem_colSpan_colVec G (hAB hj)

/-- The empty column span `colSpan G ∅` is the trivial subspace `⊥`. -/
theorem colSpan_empty {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    colSpan G (∅ : Finset (Fin n)) = ⊥ := by
  rw [colSpan]
  convert Submodule.span_empty (R := F) (M := Fin k → F)
  ext v
  simp

/-- Column span of `A ∪ B` equals `colSpan G A ⊔ colSpan G B`. -/
theorem colSpan_union {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (A B : Finset (Fin n)) :
    colSpan G (A ∪ B) = colSpan G A ⊔ colSpan G B := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact Submodule.mem_sup_left (mem_colSpan_colVec G hjA)
    · exact Submodule.mem_sup_right (mem_colSpan_colVec G hjB)
  · exact sup_le (colSpan_mono G Finset.subset_union_left)
      (colSpan_mono G Finset.subset_union_right)

/-- Dimension of `colSpan G A` is at most `A.card`. -/
theorem finrank_colSpan_le_card {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (A : Finset (Fin n)) :
    Module.finrank F (colSpan G A) ≤ A.card := by
  change (Set.range fun j : A => colVec G j.1).finrank F ≤ A.card
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R := F) fun j : A => colVec G j.1)

/-- Left multiplication by an invertible matrix `M` transforms `colSpan G A` via `M.mulVecLin`. -/
theorem colSpan_mul_left {k n : ℕ} (M : Matrix (Fin k) (Fin k) F) (G : Matrix (Fin k) (Fin n) F)
    (A : Finset (Fin n)) :
    colSpan (M * G) A = (colSpan G A).map M.mulVecLin := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    refine ⟨colVec G j, mem_colSpan_colVec G hj, ?_⟩
    ext i
    simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have hvec : M.mulVecLin (colVec G j) = colVec (M * G) j := by
      ext i
      simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hvec]
    exact mem_colSpan_colVec (M * G) hj

/-- Linear equivalence induced by an invertible `k × k` matrix `M` on `Fin k → F`. -/
noncomputable def mulVecEquivOfDetNeZero {k : ℕ} {M : Matrix (Fin k) (Fin k) F}
    (hM : M.det ≠ 0) : (Fin k → F) ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective M.mulVecLin <| by
    classical
    refine ⟨fun v₁ v₂ h => ?_, fun w => ⟨M⁻¹ *ᵥ w, ?_⟩⟩
    · have hinv := congrArg (fun v => M⁻¹ *ᵥ v) h
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hM)] using hinv
    · simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hM)]

private theorem mulVecEquivOfDetNeZero_toLinearMap {k : ℕ} {M : Matrix (Fin k) (Fin k) F} (hM : M.det ≠ 0) :
    (mulVecEquivOfDetNeZero hM).toLinearMap = M.mulVecLin := rfl

/-- Left multiplication by an invertible matrix preserves the dimension of any intersection
of column spans. -/
theorem finrank_iInf_colSpan_mul_left {L k n : ℕ} {M : Matrix (Fin k) (Fin k) F}
    (hM : M.det ≠ 0) (G : Matrix (Fin k) (Fin n) F) (A : Fin L → Finset (Fin n)) :
    Module.finrank F (↥(⨅ j : Fin L, (colSpan (M * G) (A j) : Submodule F (Fin k → F)))) =
      Module.finrank F (↥(⨅ j : Fin L, (colSpan G (A j) : Submodule F (Fin k → F)))) := by
  let e : (Fin k → F) ≃ₗ[F] (Fin k → F) := mulVecEquivOfDetNeZero hM
  have him : (⨅ j : Fin L, colSpan G (A j)).map e.toLinearMap = ⨅ j : Fin L, colSpan (M * G) (A j) := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_iInf]
    refine ⟨?_, fun hx => ⟨e.symm x, fun j => ?_, e.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩ j
      exact (colSpan_mul_left M G (A j)).symm ▸ ⟨y, hy j, rfl⟩
    · have hxj : x ∈ (colSpan G (A j)).map e.toLinearMap := by
        rw [mulVecEquivOfDetNeZero_toLinearMap, ← colSpan_mul_left M G (A j)]; exact hx j
      rcases hxj with ⟨y, hy, hyx⟩
      rwa [show e.symm x = y from (congrArg e.symm hyx.symm).trans (e.symm_apply_apply y)]
  rw [← him, LinearEquiv.finrank_map_eq]

/-- A vector `v : Fin n → F` supported on `A` satisfies `G *ᵥ v = ∑ j ∈ A, v j • colVec G j`. -/
theorem mulVec_eq_sum_colVec_of_support {k n : ℕ} (G : Matrix (Fin k) (Fin n) F)
    {A : Finset (Fin n)} {v : Fin n → F} (hv : ∀ j, v j ≠ 0 → j ∈ A) :
    G *ᵥ v = ∑ j ∈ A, v j • colVec G j := by
  ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec]
  simp_rw [mul_comm (G i _)]
  refine (Finset.sum_subset (Finset.subset_univ A) (f := fun j => v j * G i j) fun j _ hjA => ?_).symm
  have hv0 : v j = 0 := by by_contra hne; exact hjA (hv j hne)
  simp [hv0]

/-- In an MDS matrix `G` (`k ≤ n`), the columns indexed by any `A` of size `≤ k` are linearly
independent. -/
theorem linearIndependent_colVec_of_isMDSMatrix {k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) {A : Finset (Fin n)}
    (hA : A.card ≤ k) :
    LinearIndependent F (fun j : A => colVec G j.1) := by
  classical
  have hdiff : k - A.card ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
  let S := A ∪ B
  have hScard : S.card = k := by rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
  let emb : Fin k ↪ Fin n := (S.orderEmbOfFin hScard).toEmbedding
  have hdet : (G.submatrix id emb).det ≠ 0 := hG.2 emb
  rw [Fintype.linearIndependent_iff]; intro c hc
  let c' : Fin k → F := fun r => if hr : emb r ∈ A then c ⟨emb r, hr⟩ else 0
  have hmul : (G.submatrix id emb) *ᵥ c' = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
    have himg : (Finset.univ : Finset (Fin k)).image emb = S := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, emb, RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem S hScard r, fun hx =>
        ⟨(S.orderIsoOfFin hScard).symm ⟨x, hx⟩,
          congrArg Subtype.val ((S.orderIsoOfFin hScard).apply_symm_apply ⟨x, hx⟩)⟩⟩
    have hsplit : ∑ r : Fin k, G i (emb r) * c' r = ∑ j : A, c j * colVec G j.1 i := by
      calc ∑ r : Fin k, G i (emb r) * c' r
          = ∑ x ∈ S, G i x * (if hx : x ∈ A then c ⟨x, hx⟩ else 0) := by
              rw [← himg, Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
        _ = ∑ x ∈ A, G i x * (if hx : x ∈ A then c ⟨x, hx⟩ else 0) := by
              refine (Finset.sum_subset Finset.subset_union_left fun x _ hxA => ?_).symm; simp [hxA]
        _ = ∑ j : A, c j * colVec G j.1 i := by
              rw [← Finset.sum_coe_sort A (fun x => G i x * (if hx : x ∈ A then c ⟨x, hx⟩ else 0))]
              exact Finset.sum_congr rfl fun j _ => by simp [j.2, colVec, mul_comm]
    rw [hsplit]; simpa [Finset.sum_apply, smul_eq_mul] using congrFun hc i
  have hc'0 : c' = 0 := by
    have hinv := congrArg (fun v => (G.submatrix id emb)⁻¹ *ᵥ v) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  intro j; have hjS : j.1 ∈ S := Finset.mem_union_left B j.2
  let r : Fin k := (S.orderIsoOfFin hScard).symm ⟨j.1, hjS⟩
  have hr : emb r = j.1 := congrArg Subtype.val ((S.orderIsoOfFin hScard).apply_symm_apply ⟨j.1, hjS⟩)
  have hr0 := congrFun hc'0 r; simp only [c', Pi.zero_apply, hr, j.2, ↓reduceDIte] at hr0; exact hr0

/-- In an MDS `k × n` matrix, any `≤ k` columns have full `finrank = A.card`. -/
theorem finrank_colSpan_eq_card_of_isMDSMatrix {k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) {A : Finset (Fin n)} (hA : A.card ≤ k) :
    Module.finrank F (colSpan G A) = A.card := by
  rw [colSpan, finrank_span_eq_card (linearIndependent_colVec_of_isMDSMatrix hkn hG hA), Fintype.card_coe]

/-- In an MDS `k × n` matrix, any `≥ k` columns span the whole `F^k`. -/
theorem colSpan_eq_top_of_isMDSMatrix {k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) {A : Finset (Fin n)} (hA : k ≤ A.card) :
    colSpan G A = ⊤ := by
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hA
  have hBtop : colSpan G B = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_colSpan_eq_card_of_isMDSMatrix hkn hG hBcard.le, hBcard, Module.finrank_fin_fun])
  exact top_le_iff.mp (hBtop ▸ colSpan_mono G hBA)

/-- In an MDS `k × n` matrix, `finrank (colSpan G A) = min k A.card`. -/
theorem finrank_colSpan_eq_min_of_isMDSMatrix {k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) (A : Finset (Fin n)) :
    Module.finrank F (colSpan G A) = min k A.card := by
  by_cases hA : A.card ≤ k
  · rw [finrank_colSpan_eq_card_of_isMDSMatrix hkn hG hA, min_eq_right hA]
  · have hge : k ≤ A.card := by omega
    rw [colSpan_eq_top_of_isMDSMatrix hkn hG hge, finrank_top, Module.finrank_fin_fun, min_eq_left hge]

/-- Injection of `colSpan G A` coordinates into `G *ᵥ v`: every `w ∈ colSpan G A` comes from a
vector `v` supported in `A`, uniquely when `|A| ≤ k` and `G` is MDS. -/
theorem mem_colSpan_iff_exists_mulVec {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (A : Finset (Fin n)) (w : Fin k → F) :
    w ∈ colSpan G A ↔ ∃ v : Fin n → F, (∀ j, v j ≠ 0 → j ∈ A) ∧ G *ᵥ v = w := by
  classical
  constructor
  · intro hw
    rw [colSpan, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    let v : Fin n → F := fun j => if hj : j ∈ A then c ⟨j, hj⟩ else 0
    have hv_supp : ∀ j, v j ≠ 0 → j ∈ A := by
      intro j hj
      dsimp only [v] at hj
      split_ifs at hj with hjA
      · exact hjA
      · exact absurd rfl hj
    refine ⟨v, hv_supp, ?_⟩
    rw [mulVec_eq_sum_colVec_of_support G hv_supp]
    rw [← Finset.sum_coe_sort A (fun j => v j • colVec G j)]
    calc ∑ j : A, v j.1 • colVec G j.1
        = ∑ j : A, c j • colVec G j.1 := Finset.sum_congr rfl fun j _ => by simp [v, j.2]
      _ = w := hc
  · rintro ⟨v, hv, rfl⟩
    rw [mulVec_eq_sum_colVec_of_support G hv]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (mem_colSpan_colVec G hj)

/-- Vectors supported in `A` (`|A| ≤ k`) are uniquely determined by `G *ᵥ v` when `G` is MDS. -/
theorem mulVec_inj_on_support_of_isMDSMatrix {k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) {A : Finset (Fin n)}
    (hA : A.card ≤ k) {v₁ v₂ : Fin n → F}
    (hv₁ : ∀ j, v₁ j ≠ 0 → j ∈ A) (hv₂ : ∀ j, v₂ j ≠ 0 → j ∈ A) (heq : G *ᵥ v₁ = G *ᵥ v₂) :
    v₁ = v₂ := by
  have hli := linearIndependent_colVec_of_isMDSMatrix hkn hG hA
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ j : A, (v₁ j.1 - v₂ j.1) • colVec G j.1 = 0 := by
    have hdiff : G *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    have hsupp : ∀ j, (v₁ - v₂) j ≠ 0 → j ∈ A := fun j hj => by
      by_contra hjA
      have h1 : v₁ j = 0 := by by_contra h; exact hjA (hv₁ j h)
      have h2 : v₂ j = 0 := by by_contra h; exact hjA (hv₂ j h)
      exact hj (by simp [h1, h2])
    rw [mulVec_eq_sum_colVec_of_support G hsupp] at hdiff
    rw [Finset.sum_coe_sort A (fun j => (v₁ j - v₂ j) • colVec G j)]
    exact hdiff
  have hzero := hli (fun j => v₁ j.1 - v₂ j.1) hsum
  ext j
  by_cases hj : j ∈ A
  · exact sub_eq_zero.mp (hzero ⟨j, hj⟩)
  · have h1 : v₁ j = 0 := by by_contra h; exact hj (hv₁ j h)
    have h2 : v₂ j = 0 := by by_contra h; exact hj (hv₂ j h)
    rw [h1, h2]

/-- Every nonzero codeword in `dualCode G` of an MDS `k × n` matrix has weight `≥ k + 1`. -/
theorem support_card_gt_of_mem_dualCode_ne_zero [DecidableEq F] {k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) {v : Fin n → F}
    (hv0 : v ≠ 0) (hGv : G *ᵥ v = 0) :
    k < (Finset.univ.filter fun j => v j ≠ 0).card := by
  by_contra hle
  have hcard : (Finset.univ.filter fun j => v j ≠ 0).card ≤ k := by omega
  have hv_eq := mulVec_inj_on_support_of_isMDSMatrix hkn hG hcard (v₂ := 0)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) (fun j hj => absurd rfl hj)
    (by rw [hGv, Matrix.mulVec_zero])
  exact hv0 hv_eq

end SubspacesAndMDSOrder

section PartitionsAndGenericDim

/-- A finite set partition of `Fin L` stored as a subtype of `Finset (Finset (Fin L))`. -/
abbrev FinPart (L : ℕ) :=
  { P : Finset (Finset (Fin L)) //
    (∀ p ∈ P, p.Nonempty) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) ∧ P.biUnion id = Finset.univ }

/-- The discrete partition `{{0}, {1}, ..., {L - 1}}` of `Fin L`. -/
def discreteFinPart (L : ℕ) : FinPart L := ⟨Finset.univ.image (fun i : Fin L => ({i} : Finset (Fin L))), ⟨by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact Finset.singleton_nonempty i, by
        intro p hp q hq hne
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        refine Finset.disjoint_singleton.mpr ?_
        intro hij
        exact hne (congrArg (fun x : Fin L => ({x} : Finset (Fin L))) hij), by
        ext i
        simp⟩⟩

/-- The indiscrete (single-part) partition `{Finset.univ}` when `1 ≤ L`, or `∅` when `L = 0`. -/
def indiscreteFinPart (L : ℕ) : FinPart L := if hL : L = 0 then
    ⟨∅, ⟨by simp, by simp, by subst hL; ext i; exact Fin.elim0 i⟩⟩
  else
    ⟨{Finset.univ}, ⟨by
          intro p hp
          rw [Finset.mem_singleton.mp hp]
          exact ⟨⟨0, Nat.pos_of_ne_zero hL⟩, Finset.mem_univ _⟩, by
          intro p hp q hq hne
          rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at hne
          exact absurd rfl hne, by simp⟩⟩

instance instNonemptyFinPart (L : ℕ) : Nonempty (FinPart L) := ⟨discreteFinPart L⟩

private theorem finPart_eq_discrete_of_card_eq {L : ℕ} (P : FinPart L) (hcard : P.1.card = L) :
    P = discreteFinPart L := by
  apply Subtype.ext
  have hle1 : ∀ p ∈ P.1, p.card = 1 := by
    by_contra hnot; push Not at hnot; obtain ⟨p₀, hp₀, hne1⟩ := hnot
    have hge1 : ∀ p ∈ P.1, 1 ≤ p.card := fun p hp => Finset.Nonempty.card_pos (P.2.1 p hp)
    have hge2 : 2 ≤ p₀.card := by have := hge1 p₀ hp₀; omega
    have hsum : ∑ p ∈ P.1, p.card = L := by
      have hu := Finset.card_biUnion fun p hp q hq hne => P.2.2.1 p hp q hq hne
      have hbi : P.1.biUnion (fun p => p) = Finset.univ := P.2.2.2
      rw [hbi, Finset.card_univ, Fintype.card_fin] at hu; exact hu.symm
    have hsum_ge : P.1.card + 1 ≤ ∑ p ∈ P.1, p.card := by
      rw [← Finset.add_sum_erase P.1 (fun p => p.card) hp₀]
      have hrest : P.1.card - 1 ≤ ∑ p ∈ P.1.erase p₀, p.card :=
        calc P.1.card - 1 = (P.1.erase p₀).card := (Finset.card_erase_of_mem hp₀).symm
          _ = ∑ _ ∈ P.1.erase p₀, 1 := by simp
          _ ≤ ∑ p ∈ P.1.erase p₀, p.card := Finset.sum_le_sum fun p hp => hge1 p (Finset.mem_of_mem_erase hp)
      omega
    omega
  ext s; simp only [discreteFinPart, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hs => by obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hle1 s hs); exact ⟨j, hj.symm⟩, ?_⟩
  rintro ⟨j, rfl⟩
  have hj_mem : j ∈ P.1.biUnion id := P.2.2.2.symm ▸ Finset.mem_univ j
  rcases Finset.mem_biUnion.mp hj_mem with ⟨s, hs, hjs⟩
  obtain ⟨j', hj'⟩ := Finset.card_eq_one.mp (hle1 s hs); subst hj'
  simp only [id_eq, Finset.mem_singleton] at hjs
  rwa [hjs]

/-- Number of parts in a partition `FinPart t` is at most `t`. -/
theorem finPart_card_le {L : ℕ} (P : FinPart L) : P.1.card ≤ L := by
  have hsum : ∑ p ∈ P.1, p.card = L := by
    have hu := Finset.card_biUnion fun p hp q hq hne => P.2.2.1 p hp q hq hne
    have hbi : P.1.biUnion (fun p => p) = Finset.univ := P.2.2.2
    rw [hbi, Finset.card_univ, Fintype.card_fin] at hu; exact hu.symm
  calc P.1.card = ∑ _ ∈ P.1, 1 := by simp
    _ ≤ ∑ p ∈ P.1, p.card := Finset.sum_le_sum fun p hp => Finset.Nonempty.card_pos (P.2.1 p hp)
    _ = L := hsum

/-- Every `x : Fin t` belongs to some part `p ∈ P.1`. -/
theorem mem_part_exists_of_finPart {L : ℕ} (P : FinPart L) (j : Fin L) : ∃ p ∈ P.1, j ∈ p :=
  Finset.mem_biUnion.mp (P.2.2.2.symm ▸ Finset.mem_univ j)

/-- Two parts of `P : FinPart t` containing the same element `x` coincide. -/
theorem eq_part_of_mem_finPart {L : ℕ} (P : FinPart L) {p q : Finset (Fin L)}
    (hp : p ∈ P.1) (hq : q ∈ P.1) {j : Fin L} (hjp : j ∈ p) (hjq : j ∈ q) : p = q := by
  by_contra hne; exact Finset.disjoint_left.mp (P.2.2.1 p hp q hq hne) hjp hjq

/-- Common intersection `⋂_{j ∈ p} A j` computed safely for any `p : Finset (Fin L)`. -/
def interFinset {L n : ℕ} (A : Fin L → Finset (Fin n)) (p : Finset (Fin L)) : Finset (Fin n) :=
  Finset.univ.filter fun col => ∀ j ∈ p, col ∈ A j

/-- Characterization of membership in `interFinset A q`. -/
@[simp] theorem mem_interFinset {L n : ℕ} {A : Fin L → Finset (Fin n)}
    {p : Finset (Fin L)} {col : Fin n} :
    col ∈ interFinset A p ↔ ∀ j ∈ p, col ∈ A j := by
  simp [interFinset]

/-- Common complement columns on a singleton `{r}` equal `A r`. -/
theorem interFinset_singleton {L n : ℕ} (A : Fin L → Finset (Fin n)) (j : Fin L) :
    interFinset A {j} = A j := by
  ext col; simp

private theorem interFinset_union {L n : ℕ} (A : Fin L → Finset (Fin n)) (p q : Finset (Fin L)) :
    interFinset A (p ∪ q) = interFinset A p ∩ interFinset A q := by
  ext col
  simp only [mem_interFinset, Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩, fun h j hj => hj.elim (h.1 j) (h.2 j)⟩

private theorem interFinset_anti {L n : ℕ} (A : Fin L → Finset (Fin n)) {p q : Finset (Fin L)} (hpq : p ⊆ q) :
    interFinset A q ⊆ interFinset A p := fun _ hcol =>
  mem_interFinset.mpr fun j hj => mem_interFinset.mp hcol j (hpq hj)

private theorem union_interFinset_subset_interFinset_inter {L n : ℕ} (A : Fin L → Finset (Fin n))
    (p q : Finset (Fin L)) :
    interFinset A p ∪ interFinset A q ⊆ interFinset A (p ∩ q) := by
  intro col hcol
  rw [mem_interFinset]
  intro j hj
  rcases Finset.mem_union.mp hcol with hp | hq
  · exact mem_interFinset.mp hp j (Finset.mem_inter.mp hj).1
  · exact mem_interFinset.mp hq j (Finset.mem_inter.mp hj).2

private theorem interFinset_card_supermodular {L n : ℕ} (A : Fin L → Finset (Fin n)) (p q : Finset (Fin L)) :
    (interFinset A p).card + (interFinset A q).card ≤
      (interFinset A (p ∪ q)).card + (interFinset A (p ∩ q)).card := by
  have h1 := Finset.card_inter_add_card_union (interFinset A p) (interFinset A q)
  rw [← interFinset_union] at h1
  have h2 := Finset.card_le_card (union_interFinset_subset_interFinset_inter A p q)
  omega

/-- Partition score `∑_{p ∈ P} |⋂_{j ∈ p} A_j| - (|P| - 1) * k` as an integer. -/
def partitionScore {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) (P : FinPart L) : ℤ :=
  (∑ p ∈ P.1, ((interFinset A p).card : ℤ)) - ((P.1.card : ℤ) - 1) * k

/-- Alternative form `k - ∑_{p ∈ P} (k - |A_p|) = partitionScore k A P`. -/
theorem partitionScore_eq_sub_sum {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) (P : FinPart L) :
    partitionScore k A P = (k : ℤ) - ∑ p ∈ P.1, ((k : ℤ) - (interFinset A p).card) := by
  simp only [partitionScore, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem partitionScore_le_k_of_card_le {L n : ℕ} (k : ℕ) {A : Fin L → Finset (Fin n)}
    (hA : ∀ j : Fin L, (A j).card ≤ k) (P : FinPart L) :
    partitionScore k A P ≤ k := by
  rw [partitionScore_eq_sub_sum]
  have hnonneg : 0 ≤ ∑ p ∈ P.1, ((k : ℤ) - (interFinset A p).card) := by
    refine Finset.sum_nonneg fun p hp => ?_
    obtain ⟨j, hj⟩ := P.2.1 p hp
    have hle : (interFinset A p).card ≤ k :=
      (Finset.card_le_card (interFinset_anti A (Finset.singleton_subset_iff.mpr hj))).trans
        (by rw [interFinset_singleton]; exact hA j)
    omega
  omega

/-- Generic intersection dimension `d_gen(k, A_1, ..., A_L)` characterized combinatorially by
Brakensiek–Gopi–Makam (*STOC '23*, Theorem 1.15). -/
def genericInterDim {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) : ℕ :=
  Int.toNat (Finset.univ.sup' Finset.univ_nonempty (partitionScore k A))

private theorem partitionScore_le_genericInterDim {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) (P : FinPart L) :
    partitionScore k A P ≤ (genericInterDim k A : ℤ) := by
  have hle : partitionScore k A P ≤ Finset.univ.sup' Finset.univ_nonempty (partitionScore k A) :=
    Finset.le_sup' (partitionScore k A) (Finset.mem_univ P)
  have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (partitionScore k A) := by
    refine le_trans ?_ (Finset.le_sup' (partitionScore k A) (Finset.mem_univ (indiscreteFinPart L)))
    by_cases hL : L = 0
    · simp [indiscreteFinPart, hL, partitionScore]
    · simp [indiscreteFinPart, hL, partitionScore]
  rw [genericInterDim, Int.toNat_of_nonneg h0]
  exact hle

/-- Existence of a tight partition attaining `genericInterDim k A`. -/
theorem exists_tight_finPart_of_genericInterDim {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) :
    ∃ P : FinPart L, partitionScore k A P = (genericInterDim k A : ℤ) := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partitionScore k A)
  have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (partitionScore k A) := by
    refine le_trans ?_ (Finset.le_sup' (partitionScore k A) (Finset.mem_univ (indiscreteFinPart L)))
    by_cases hL : L = 0
    · simp [indiscreteFinPart, hL, partitionScore]
    · simp [indiscreteFinPart, hL, partitionScore]
  refine ⟨P, ?_⟩
  rw [genericInterDim, Int.toNat_of_nonneg h0, hP]

private theorem genericInterDim_le_k_of_card_le {L n : ℕ} (k : ℕ) {A : Fin L → Finset (Fin n)}
    (hA : ∀ j : Fin L, (A j).card ≤ k) :
    genericInterDim k A ≤ k := by
  obtain ⟨P, hP⟩ := exists_tight_finPart_of_genericInterDim k A
  have := partitionScore_le_k_of_card_le k hA P
  omega

/-- Higher-order `MDS(L)` property for a `k × n` generator matrix `G` over field `F`
(Brakensiek–Gopi–Makam *STOC '23* / Roth *IEEE TIT '22*): `G` is MDS (`k ≤ n`) and every `L`
column subspaces `G_{A_j}` (`|A_j| ≤ k`) intersect in dimension at most `genericInterDim k A`. -/
def IsMDSOrder {F : Type*} [Field F] (L : ℕ) {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Prop :=
  k ≤ n ∧ IsMDSMatrix G ∧ ∀ A : Fin L → Finset (Fin n), (∀ j, (A j).card ≤ k) →
      Module.finrank F (↥(⨅ j : Fin L, (colSpan G (A j) : Submodule F (Fin k → F)))) ≤ genericInterDim k A

section UniversalLowerBound

variable {F : Type*} [Field F]

/-- Grassmann lower bound on finite intersections of subspaces in `Fin k → F`:
`k - ∑ p ∈ P, (k - finrank (U p)) ≤ finrank (⨅ p ∈ P, U p)`. -/
private theorem int_sub_sum_codim_le_finrank_biInf {k : ℕ} {ι : Type*} (s : Finset ι)
    (U : ι → Submodule F (Fin k → F)) :
    (k : ℤ) - ∑ p ∈ s, ((k : ℤ) - Module.finrank F (U p)) ≤
      (Module.finrank F (↥(⨅ p ∈ s, (U p : Submodule F (Fin k → F)))) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have htop : (⨅ p ∈ (∅ : Finset ι), (U p : Submodule F (Fin k → F))) = ⊤ := by simp
      rw [Finset.sum_empty, sub_zero, htop, finrank_top, Module.finrank_fin_fun]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.iInf_insert]
      let W : Submodule F (Fin k → F) := ⨅ p ∈ s, U p
      have hW_eq : Module.finrank F (↥W) = Module.finrank F (↥(⨅ p ∈ s, (U p : Submodule F (Fin k → F)))) := rfl
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (U a) W
      have hsup : Module.finrank F (↥(U a ⊔ W)) ≤ k := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U a ⊔ W)
      change (k : ℤ) - (((k : ℤ) - Module.finrank F (U a)) + ∑ p ∈ s, ((k : ℤ) - Module.finrank F (U p))) ≤
        (Module.finrank F (↥(U a ⊓ W)) : ℤ)
      omega

/-- Unconditional lower bound: for EVERY MDS matrix `G` (`k ≤ n`) and every `A : Fin L → Finset (Fin n)`
with `∀ j, (A j).card ≤ k`, `genericInterDim k A ≤ Module.finrank F (⨅ j, colSpan G (A j))`. -/
theorem genericInterDim_le_finrank_iInf_of_isMDSMatrix {L k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G)
    {A : Fin L → Finset (Fin n)} (hA : ∀ j, (A j).card ≤ k) :
    genericInterDim k A ≤ Module.finrank F (↥(⨅ j : Fin L, (colSpan G (A j) : Submodule F (Fin k → F)))) := by
  obtain ⟨P, hP⟩ := exists_tight_finPart_of_genericInterDim k A
  have hle_sub : (⨅ p ∈ P.1, (colSpan G (interFinset A p) : Submodule F (Fin k → F))) ≤
      ⨅ j : Fin L, colSpan G (A j) := by
    refine le_iInf fun j => ?_
    obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
    refine iInf₂_le_of_le p hp ?_
    exact colSpan_mono G fun x hx => mem_interFinset.mp hx j hjp
  have hrank_mono :
      Module.finrank F (↥(⨅ p ∈ P.1, (colSpan G (interFinset A p) : Submodule F (Fin k → F)))) ≤
      Module.finrank F (↥(⨅ j : Fin L, (colSpan G (A j) : Submodule F (Fin k → F)))) := Submodule.finrank_mono hle_sub
  have hgrass := int_sub_sum_codim_le_finrank_biInf P.1 (fun p => colSpan G (interFinset A p))
  have hcard_eq : ∀ p ∈ P.1, Module.finrank F (colSpan G (interFinset A p)) = (interFinset A p).card := fun p hp => by
      obtain ⟨j, hj⟩ := P.2.1 p hp
      have hle : (interFinset A p).card ≤ k :=
        (Finset.card_le_card (interFinset_anti A (Finset.singleton_subset_iff.mpr hj))).trans
          (by rw [interFinset_singleton]; exact hA j)
      exact finrank_colSpan_eq_card_of_isMDSMatrix hkn hG hle
  have hsum_eq : ∑ p ∈ P.1, ((k : ℤ) - Module.finrank F (colSpan G (interFinset A p))) =
      ∑ p ∈ P.1, ((k : ℤ) - (interFinset A p).card) := Finset.sum_congr rfl fun p hp => by rw [hcard_eq p hp]
  rw [hsum_eq, ← partitionScore_eq_sub_sum, hP] at hgrass
  omega

/-- Exact generic intersection dimension equality for any `IsMDSOrder L G` matrix. -/
theorem finrank_iInf_eq_genericInterDim_of_isMDSOrder {L k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSOrder L G)
    {A : Fin L → Finset (Fin n)} (hA : ∀ j, (A j).card ≤ k) :
    Module.finrank F (↥(⨅ j : Fin L, (colSpan G (A j) : Submodule F (Fin k → F)))) = genericInterDim k A :=
  le_antisymm (hG.2.2 A hA) (genericInterDim_le_finrank_iInf_of_isMDSMatrix hG.1 hG.2.1 hA)

/-- Every MDS matrix satisfies the base order-`0` condition `IsMDSOrder 0`. -/
theorem isMDSOrder_zero {k n : ℕ} (hkn : k ≤ n) {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) :
    IsMDSOrder 0 G := by
  refine ⟨hkn, hG, fun A _ => ?_⟩
  have htop : (⨅ j : Fin 0, (colSpan G (A j) : Submodule F (Fin k → F))) = ⊤ := iInf_of_empty _
  have hpart0 : partitionScore k A (discreteFinPart 0) = k := by simp [partitionScore, discreteFinPart]
  have hle := partitionScore_le_genericInterDim k A (discreteFinPart 0)
  rw [hpart0] at hle
  rw [htop, finrank_top, Module.finrank_fin_fun]
  omega

/-- Equivalence between `IsMDSOrder 1 G` and `IsMDSMatrix G`. -/
theorem isMDSOrder_one_iff {k n : ℕ} (hkn : k ≤ n) {G : Matrix (Fin k) (Fin n) F} :
    IsMDSOrder 1 G ↔ IsMDSMatrix G := by
  constructor
  · intro h; exact h.2.1
  · intro hG
    refine ⟨hkn, hG, fun A hA => ?_⟩
    have hinf : (⨅ j : Fin 1, (colSpan G (A j) : Submodule F (Fin k → F))) = colSpan G (A 0) := by
      rw [iInf_unique]
      rfl
    have hle := partitionScore_le_genericInterDim k A (discreteFinPart 1)
    have hsc : partitionScore k A (discreteFinPart 1) = ((A 0).card : ℤ) := by
      simp [partitionScore, discreteFinPart, interFinset_singleton]
    rw [hsc] at hle
    rw [hinf, finrank_colSpan_eq_card_of_isMDSMatrix hkn hG (hA 0)]
    omega

/-- Equivalence between `IsMDSOrder 2 G` and `IsMDSMatrix G`. -/
theorem isMDSOrder_two_iff {k n : ℕ} (hkn : k ≤ n) {G : Matrix (Fin k) (Fin n) F} :
    IsMDSOrder 2 G ↔ IsMDSMatrix G := by
  refine ⟨fun h => h.2.1, fun hG => ⟨hkn, hG, fun A hA => ?_⟩⟩
  have hinf : (⨅ j : Fin 2, (colSpan G (A j) : Submodule F (Fin k → F))) = colSpan G (A 0) ⊓ colSpan G (A 1) :=
    le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
      (le_iInf fun j => by fin_cases j; exact inf_le_left; exact inf_le_right)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (colSpan G (A 0)) (colSpan G (A 1))
  rw [← colSpan_union, finrank_colSpan_eq_card_of_isMDSMatrix hkn hG (hA 0),
    finrank_colSpan_eq_card_of_isMDSMatrix hkn hG (hA 1),
    finrank_colSpan_eq_min_of_isMDSMatrix hkn hG (A 0 ∪ A 1), ← hinf] at hgrass
  have hcard_int := Finset.card_inter_add_card_union (A 0) (A 1)
  have h01 : A 0 ∩ A 1 = interFinset A Finset.univ := by ext x; simp [Fin.forall_fin_two]
  have hP1 := partitionScore_le_genericInterDim k A (indiscreteFinPart 2)
  have hP2 := partitionScore_le_genericInterDim k A (discreteFinPart 2)
  have hsc1 : partitionScore k A (indiscreteFinPart 2) = ((A 0 ∩ A 1).card : ℤ) := by
    simp [indiscreteFinPart, partitionScore, h01]
  have hsc2 : partitionScore k A (discreteFinPart 2) = ((A 0).card : ℤ) + ((A 1).card : ℤ) - k := by
    have hinj : Function.Injective (fun a : Fin 2 => ({a} : Finset (Fin 2))) :=
      fun _ _ h => Finset.singleton_injective h
    simp only [partitionScore, discreteFinPart, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin, Finset.sum_image fun _ _ _ _ h => hinj h,
      Fin.sum_univ_two, interFinset_singleton]
    ring
  rw [hsc1] at hP1; rw [hsc2] at hP2
  rcases le_total k (A 0 ∪ A 1).card with hmin | hmin
  · rw [min_eq_left hmin] at hgrass; omega
  · rw [min_eq_right hmin] at hgrass; omega

/-- Monotonicity of `IsMDSOrder`: `L₁ ≤ L₂` and `IsMDSOrder L₂ G` imply `IsMDSOrder L₁ G`. -/
theorem isMDSOrder_mono {L₁ L₂ k n : ℕ} (hL : L₁ ≤ L₂) {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSOrder L₂ G) :
    IsMDSOrder L₁ G := by
  by_cases hL₁ : L₁ = 0
  · subst hL₁; exact isMDSOrder_zero hG.1 hG.2.1
  · have hpos₁ : 0 < L₁ := Nat.pos_of_ne_zero hL₁
    have hpos₂ : 0 < L₂ := lt_of_lt_of_le hpos₁ hL
    refine ⟨hG.1, hG.2.1, fun A hA => ?_⟩
    let j0 : Fin L₁ := ⟨0, hpos₁⟩
    let proj : Fin L₂ → Fin L₁ := fun j => if h : j.1 < L₁ then ⟨j.1, h⟩ else j0
    let A' : Fin L₂ → Finset (Fin n) := fun j => A (proj j)
    have hA' : ∀ j, (A' j).card ≤ k := fun j => hA (proj j)
    have hinf_eq : (⨅ j : Fin L₁, (colSpan G (A j) : Submodule F (Fin k → F))) = ⨅ j : Fin L₂, colSpan G (A' j) := by
      apply le_antisymm
      · exact le_iInf fun j => iInf_le _ (proj j)
      · refine le_iInf fun i => ?_
        have hi : i.1 < L₂ := lt_of_lt_of_le i.isLt hL
        have hproj : proj ⟨i.1, hi⟩ = i := by
          dsimp only [proj]; exact Fin.ext (by split_ifs; rfl; exact absurd i.isLt ‹_›)
        simpa [A', hproj] using iInf_le (fun j => colSpan G (A' j)) ⟨i.1, hi⟩
    have hdim_le : genericInterDim k A' ≤ genericInterDim k A := by
      obtain ⟨P', hP'⟩ := exists_tight_finPart_of_genericInterDim k A'
      let embed : Fin L₁ ↪ Fin L₂ := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.isLt hL⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
      let restrictPart : Finset (Fin L₂) → Finset (Fin L₁) := fun p =>
        Finset.univ.filter fun i => embed i ∈ p
      let Qs : Finset (Finset (Fin L₁)) := (P'.1.image restrictPart).filter Finset.Nonempty
      have hQ_part : (∀ q ∈ Qs, q.Nonempty) ∧ (∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, q₁ ≠ q₂ → Disjoint q₁ q₂) ∧
          Qs.biUnion id = Finset.univ := by
        refine ⟨fun q hq => (Finset.mem_filter.mp hq).2, ?_, ?_⟩
        · intro q₁ hq₁ q₂ hq₂ hne
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hq₁).1 with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hq₂).1 with ⟨p₂, hp₂, rfl⟩
          have hp_ne : p₁ ≠ p₂ := fun h => hne (by rw [h])
          refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => ?_
          have h1 : embed i ∈ p₁ := (Finset.mem_filter.mp hi₁).2
          have h2 : embed i ∈ p₂ := (Finset.mem_filter.mp hi₂).2
          exact Finset.disjoint_left.mp (P'.2.2.1 p₁ hp₁ p₂ hp₂ hp_ne) h1 h2
        · ext i
          simp only [Finset.mem_biUnion, id_eq, Qs, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, iff_true]
          obtain ⟨p, hp, hip⟩ := mem_part_exists_of_finPart P' (embed i)
          have hne : (restrictPart p).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hip⟩⟩
          exact ⟨restrictPart p, ⟨⟨p, hp, rfl⟩, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hip⟩⟩
      let Q : FinPart L₁ := ⟨Qs, hQ_part⟩
      have hcodim_nonneg : ∀ p ∈ P'.1, (0 : ℤ) ≤ (k : ℤ) - (interFinset A' p).card := by
        intro p hp
        obtain ⟨j, hj⟩ := P'.2.1 p hp
        have hle : (interFinset A' p).card ≤ k :=
          (Finset.card_le_card (interFinset_anti A' (Finset.singleton_subset_iff.mpr hj))).trans
            (by rw [interFinset_singleton]; exact hA' j)
        omega
      have hcodim_le : ∀ p ∈ P'.1, (restrictPart p).Nonempty → (k : ℤ) - (interFinset A (restrictPart p)).card ≤
            (k : ℤ) - (interFinset A' p).card := by
        intro p _ _
        have hsub : interFinset A' p ⊆ interFinset A (restrictPart p) := by
          intro x hx
          rw [mem_interFinset] at hx ⊢
          intro i hi
          have hproj : proj (embed i) = i := by
            dsimp only [proj, embed]; exact Fin.ext (by split_ifs; rfl; exact absurd i.isLt ‹_›)
          simpa [A', hproj] using hx (embed i) (Finset.mem_filter.mp hi).2
        have := Finset.card_le_card hsub
        omega
      let P'non : Finset (Finset (Fin L₂)) := P'.1.filter fun p => (restrictPart p).Nonempty
      have him_Q : P'non.image restrictPart = Q.1 := by
        ext q
        simp only [Q, Qs, P'non, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨p, ⟨hp, hne⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hne⟩
        · rintro ⟨⟨p, hp, rfl⟩, hne⟩; exact ⟨p, ⟨hp, hne⟩, rfl⟩
      have hinj_on : ∀ p₁ ∈ P'non, ∀ p₂ ∈ P'non, restrictPart p₁ = restrictPart p₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hp₁).2
        have h1 : embed i ∈ p₁ := (Finset.mem_filter.mp hi).2
        have hi2 : i ∈ restrictPart p₂ := heq ▸ hi
        have h2 : embed i ∈ p₂ := (Finset.mem_filter.mp hi2).2
        exact eq_part_of_mem_finPart P' (Finset.mem_filter.mp hp₁).1
          (Finset.mem_filter.mp hp₂).1 h1 h2
      have hsum_Q : ∑ q ∈ Q.1, ((k : ℤ) - (interFinset A q).card) ≤
          ∑ p ∈ P'.1, ((k : ℤ) - (interFinset A' p).card) := by
        calc ∑ q ∈ Q.1, ((k : ℤ) - (interFinset A q).card)
            = ∑ q ∈ P'non.image restrictPart, ((k : ℤ) - (interFinset A q).card) := by rw [him_Q]
          _ = ∑ p ∈ P'non, ((k : ℤ) - (interFinset A (restrictPart p)).card) := Finset.sum_image hinj_on
          _ ≤ ∑ p ∈ P'non, ((k : ℤ) - (interFinset A' p).card) := Finset.sum_le_sum fun p hp =>
                  hcodim_le p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
          _ ≤ ∑ p ∈ P'.1, ((k : ℤ) - (interFinset A' p).card) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun p hp _ => hcodim_nonneg p hp
      have hsc_Q : partitionScore k A' P' ≤ partitionScore k A Q := by
        rw [partitionScore_eq_sub_sum, partitionScore_eq_sub_sum]
        omega
      have hbd := partitionScore_le_genericInterDim k A Q
      omega
    calc Module.finrank F (↥(⨅ j : Fin L₁, (colSpan G (A j) : Submodule F (Fin k → F))))
        = Module.finrank F (↥(⨅ j : Fin L₂, (colSpan G (A' j) : Submodule F (Fin k → F)))) := by rw [hinf_eq]
      _ ≤ genericInterDim k A' := hG.2.2 A' hA'
      _ ≤ genericInterDim k A := hdim_le

end UniversalLowerBound

end PartitionsAndGenericDim

/-! ## Section 2: Submodular Partition Uncrossing, Tight Partitions, and Order-`L` GZP -/

section TightPartitionsAndGZP

/-- Partition refinement partial order: `P.Refines Q` (`P ≤ Q`) iff every part of `P` is contained
in some part of `Q`. -/
def FinPart.Refines {L : ℕ} (P Q : FinPart L) : Prop := ∀ p ∈ P.1, ∃ q ∈ Q.1, p ⊆ q

private theorem FinPart.refines_refl {L : ℕ} (P : FinPart L) : P.Refines P := fun _ hp => ⟨_, hp, Finset.Subset.rfl⟩

private theorem FinPart.refines_trans {L : ℕ} {P Q R : FinPart L}
    (hPQ : P.Refines Q) (hQR : Q.Refines R) : P.Refines R := fun p hp => by
  obtain ⟨q, hq, hpq⟩ := hPQ p hp
  obtain ⟨r, hr, hqr⟩ := hQR q hq
  exact ⟨r, hr, hpq.trans hqr⟩

private theorem FinPart.refines_antisymm {L : ℕ} {P Q : FinPart L}
    (hPQ : P.Refines Q) (hQP : Q.Refines P) : P = Q := by
  apply Subtype.ext
  ext s
  constructor
  · intro hs
    obtain ⟨q, hq, hsq⟩ := hPQ s hs
    obtain ⟨p', hp', hqp'⟩ := hQP q hq
    obtain ⟨j, hj⟩ := P.2.1 s hs
    have hsp' : s = p' := eq_part_of_mem_finPart P hs hp' hj (hqp' (hsq hj))
    have heq : s = q := hsq.antisymm (hsp'.symm ▸ hqp')
    exact heq ▸ hq
  · intro hs
    obtain ⟨p, hp, hsp⟩ := hQP s hs
    obtain ⟨q', hq', hpq'⟩ := hPQ p hp
    obtain ⟨j, hj⟩ := Q.2.1 s hs
    have hsq' : s = q' := eq_part_of_mem_finPart Q hs hq' hj (hpq' (hsp hj))
    have heq : s = p := hsp.antisymm (hsq'.symm ▸ hpq')
    exact heq ▸ hp

/-- Coarsen partition `P` by merging all parts intersecting a nonempty block `q`. -/
def coarsenByPart {L : ℕ} (P : FinPart L) (q : Finset (Fin L)) (hq : q.Nonempty) : FinPart L :=
  let hit := P.1.filter fun p => (p ∩ q).Nonempty
  let miss := P.1.filter fun p => ¬ (p ∩ q).Nonempty
  let merged := hit.biUnion id
  ⟨insert merged miss, by
    have hhit_ne : hit.Nonempty := by
      obtain ⟨j, hj⟩ := hq
      obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨j, Finset.mem_inter.mpr ⟨hjp, hj⟩⟩⟩⟩
    have hmerged_ne : merged.Nonempty := by
      obtain ⟨p, hp⟩ := hhit_ne
      obtain ⟨j, hj⟩ := P.2.1 p (Finset.mem_filter.mp hp).1
      exact ⟨j, Finset.mem_biUnion.mpr ⟨p, hp, hj⟩⟩
    have hdisj_merged : ∀ p ∈ miss, Disjoint merged p := by
      intro p hp
      refine Finset.disjoint_left.mpr fun j hj_m hj_p => ?_
      rcases Finset.mem_biUnion.mp hj_m with ⟨p', hp', hj_p'⟩
      have hpp' : p' = p := eq_part_of_mem_finPart P (Finset.mem_filter.mp hp').1 (Finset.mem_filter.mp hp).1
          hj_p' hj_p
      exact (Finset.mem_filter.mp hp).2 (hpp' ▸ (Finset.mem_filter.mp hp').2)
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hmiss
      · exact hmerged_ne
      · exact P.2.1 r (Finset.mem_filter.mp hmiss).1
    · intro r₁ hr₁ r₂ hr₂ hne
      rcases Finset.mem_insert.mp hr₁ with rfl | hm₁ <;>
        rcases Finset.mem_insert.mp hr₂ with rfl | hm₂
      · exact absurd rfl hne
      · exact hdisj_merged r₂ hm₂
      · exact (hdisj_merged r₁ hm₁).symm
      · exact P.2.2.1 r₁ (Finset.mem_filter.mp hm₁).1 r₂ (Finset.mem_filter.mp hm₂).1 hne
    · ext j
      simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
      by_cases hhit : (p ∩ q).Nonempty
      · exact ⟨merged, Or.inl rfl,
          Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hhit⟩, hjp⟩⟩
      · exact ⟨p, Or.inr (Finset.mem_filter.mpr ⟨hp, hhit⟩), hjp⟩⟩

private theorem refines_coarsenByPart {L : ℕ} (P : FinPart L) (q : Finset (Fin L)) (hq : q.Nonempty) :
    P.Refines (coarsenByPart P q hq) := by
  intro p hp
  by_cases hhit : (p ∩ q).Nonempty
  · refine ⟨(P.1.filter fun r => (r ∩ q).Nonempty).biUnion id, Finset.mem_insert_self _ _, ?_⟩
    exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨hp, hhit⟩)
  · exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hhit⟩), Finset.Subset.rfl⟩

private theorem subset_part_of_coarsenByPart {L : ℕ} (P : FinPart L) (q : Finset (Fin L)) (hq : q.Nonempty) :
    ∃ r ∈ (coarsenByPart P q hq).1, q ⊆ r := by
  refine ⟨(P.1.filter fun p => (p ∩ q).Nonempty).biUnion id, Finset.mem_insert_self _ _, ?_⟩
  intro j hj
  obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
  exact Finset.mem_biUnion.mpr
    ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨j, Finset.mem_inter.mpr ⟨hjp, hj⟩⟩⟩, hjp⟩

/-- Refine partition `Q` at a single part `q ∈ Q` by intersecting `q` with all parts of `P`. -/
def splitPartBy {L : ℕ} (Q P : FinPart L) (q : Finset (Fin L)) (hq : q ∈ Q.1) : FinPart L :=
  let hit := P.1.filter fun p => (p ∩ q).Nonempty
  let splits := hit.image fun p => p ∩ q
  let rest := Q.1.erase q
  ⟨splits ∪ rest, by
    have hdisj_q : ∀ r ∈ rest, Disjoint q r := fun r hr =>
      Q.2.2.1 q hq r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr).symm
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with hs | hr
      · rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      · exact Q.2.1 s (Finset.mem_of_mem_erase hr)
    · intro s₁ hs₁ s₂ hs₂ hne
      rcases Finset.mem_union.mp hs₁ with hs₁ | hr₁ <;>
        rcases Finset.mem_union.mp hs₂ with hs₂ | hr₂
      · rcases Finset.mem_image.mp hs₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨p₂, hp₂, rfl⟩
        have hp_ne : p₁ ≠ p₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ =>
          Finset.disjoint_left.mp
            (P.2.2.1 p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 hp_ne)
            (Finset.mem_inter.mp hj₁).1 (Finset.mem_inter.mp hj₂).1
      · rcases Finset.mem_image.mp hs₁ with ⟨p₁, _, rfl⟩
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ =>
          Finset.disjoint_left.mp (hdisj_q s₂ hr₂) (Finset.mem_inter.mp hj₁).2 hj₂
      · rcases Finset.mem_image.mp hs₂ with ⟨p₂, _, rfl⟩
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ =>
          Finset.disjoint_left.mp (hdisj_q s₁ hr₁) (Finset.mem_inter.mp hj₂).2 hj₁
      · exact Q.2.2.1 s₁ (Finset.mem_of_mem_erase hr₁) s₂ (Finset.mem_of_mem_erase hr₂) hne
    · ext j
      simp only [Finset.mem_biUnion, Finset.mem_union, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨r, hr, hjr⟩ := mem_part_exists_of_finPart Q j
      by_cases hrq : r = q
      · subst hrq
        obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
        have hhit : p ∈ hit := Finset.mem_filter.mpr ⟨hp, ⟨j, Finset.mem_inter.mpr ⟨hjp, hjr⟩⟩⟩
        exact ⟨p ∩ r, Or.inl (Finset.mem_image.mpr ⟨p, hhit, rfl⟩), Finset.mem_inter.mpr ⟨hjp, hjr⟩⟩
      · exact ⟨r, Or.inr (Finset.mem_erase.mpr ⟨hrq, hr⟩), hjr⟩⟩

private theorem splitPartBy_refines {L : ℕ} (Q P : FinPart L) (q : Finset (Fin L)) (hq : q ∈ Q.1) :
    (splitPartBy Q P q hq).Refines Q := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs | hr
  · rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    exact ⟨q, hq, Finset.inter_subset_right⟩
  · exact ⟨s, Finset.mem_of_mem_erase hr, Finset.Subset.rfl⟩

/-- Per-part codimension `k - |⋂_{j ∈ p} A j|` used in submodular uncrossing proofs. -/
def partCodim {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) (p : Finset (Fin L)) : ℤ :=
  (k : ℤ) - (interFinset A p).card

private theorem partCodim_union_add_inter {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) (p q : Finset (Fin L)) :
    partCodim k A (p ∪ q) + partCodim k A (p ∩ q) ≤ partCodim k A p + partCodim k A q := by
  have hsup := interFinset_card_supermodular A p q
  simp only [partCodim]
  omega

private theorem uncross_hit_subset {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n))
    (P : FinPart L) (q : Finset (Fin L)) (s : Finset (Finset (Fin L)))
    (hs : s ⊆ P.1) :
    partCodim k A (s.biUnion id ∪ q) + ∑ p ∈ s, partCodim k A (p ∩ q) ≤
      partCodim k A q + ∑ p ∈ s, partCodim k A p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert p s hps ih =>
      have hpP : p ∈ P.1 := hs (Finset.mem_insert_self p s)
      have hsP : s ⊆ P.1 := fun p' hp' => hs (Finset.mem_insert_of_mem hp')
      have hdisj : Disjoint (s.biUnion id) p := by
        refine Finset.disjoint_left.mpr fun j hj_s hj_p => ?_
        rcases Finset.mem_biUnion.mp hj_s with ⟨p', hp's, hj_p'⟩
        have hpp' : p = p' := eq_part_of_mem_finPart P hpP (hsP hp's) hj_p hj_p'
        exact hps (hpp'.symm ▸ hp's)
      have hinter_eq : (s.biUnion id ∪ q) ∩ p = p ∩ q := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hs' | hq', hp'⟩
          · exact absurd hp' (Finset.disjoint_left.mp hdisj hs')
          · exact ⟨hp', hq'⟩
        · rintro ⟨hp', hq'⟩
          exact ⟨Or.inr hq', hp'⟩
      have hunion_eq : (insert p s).biUnion id ∪ q = (s.biUnion id ∪ q) ∪ p := by
        ext j
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, id_eq]
        constructor
        · rintro (⟨p', rfl | hp's, hj⟩ | hq')
          · exact Or.inr hj
          · exact Or.inl (Or.inl ⟨p', hp's, hj⟩)
          · exact Or.inl (Or.inr hq')
        · rintro ((⟨p', hp's, hj⟩ | hq') | hp')
          · exact Or.inl ⟨p', Or.inr hp's, hj⟩
          · exact Or.inr hq'
          · exact Or.inl ⟨p, Or.inl rfl, hp'⟩
      have hsub := partCodim_union_add_inter k A (s.biUnion id ∪ q) p
      rw [← hunion_eq, hinter_eq] at hsub
      have ih' := ih hsP
      rw [Finset.sum_insert hps, Finset.sum_insert hps]
      linarith

/-- Submodular uncrossing inequality: for any partitions `P, Q` and any part `q ∈ Q`,
`score(P) + score(Q) ≤ score(coarsenByPart P q) + score(splitPartBy Q P q)`. -/
theorem uncross_partitionScore_add_le {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n))
    (P Q : FinPart L) {q : Finset (Fin L)} (hq : q ∈ Q.1) :
    partitionScore k A P + partitionScore k A Q ≤ partitionScore k A (coarsenByPart P q (Q.2.1 q hq)) +
      partitionScore k A (splitPartBy Q P q hq) := by
  let hq_ne := Q.2.1 q hq
  let hit := P.1.filter fun p => (p ∩ q).Nonempty
  let miss := P.1.filter fun p => ¬ (p ∩ q).Nonempty
  let merged := hit.biUnion id
  have hm_not_miss : merged ∉ miss := by
    intro hm
    have hmP := Finset.mem_filter.mp hm
    obtain ⟨j, hjq⟩ := hq_ne
    obtain ⟨p, hpP, hjp⟩ := mem_part_exists_of_finPart P j
    have hhit : p ∈ hit := Finset.mem_filter.mpr ⟨hpP, ⟨j, Finset.mem_inter.mpr ⟨hjp, hjq⟩⟩⟩
    have hjm : j ∈ merged := Finset.mem_biUnion.mpr ⟨p, hhit, hjp⟩
    have heq : p = merged := eq_part_of_mem_finPart P hpP hmP.1 hjp hjm
    exact hmP.2 (heq ▸ ⟨j, Finset.mem_inter.mpr ⟨hjp, hjq⟩⟩)
  have hP_split : ∑ p ∈ P.1, partCodim k A p = (∑ p ∈ hit, partCodim k A p) + ∑ p ∈ miss, partCodim k A p := by
    have hu : hit ∪ miss = P.1 := by
      ext p
      simp only [hit, miss, Finset.mem_union, Finset.mem_filter]
      tauto
    have hd : Disjoint hit miss := Finset.disjoint_left.mpr fun p hp1 hp2 =>
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    rw [← hu, Finset.sum_union hd]
  have hcoarsen_sum : ∑ r ∈ (coarsenByPart P q hq_ne).1, partCodim k A r =
      partCodim k A merged + ∑ p ∈ miss, partCodim k A p := by
    change ∑ r ∈ insert merged miss, partCodim k A r = _
    rw [Finset.sum_insert hm_not_miss]
  let splits := hit.image fun p => p ∩ q
  let rest := Q.1.erase q
  have hsplits_disj : Disjoint splits rest := by
    refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
    rcases Finset.mem_image.mp hs1 with ⟨p, hp, rfl⟩
    have hq_disj := Q.2.2.1 q hq (p ∩ q) (Finset.mem_of_mem_erase hs2) (Finset.ne_of_mem_erase hs2).symm
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.disjoint_left.mp hq_disj (Finset.mem_inter.mp hj).2 hj
  have hinj_hit : ∀ p₁ ∈ hit, ∀ p₂ ∈ hit, p₁ ∩ q = p₂ ∩ q → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨j, hj₁⟩ := (Finset.mem_filter.mp hp₁).2
    have hj₂ : j ∈ p₂ ∩ q := heq ▸ hj₁
    exact eq_part_of_mem_finPart P (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1
      (Finset.mem_inter.mp hj₁).1 (Finset.mem_inter.mp hj₂).1
  have hsplit_sum : ∑ r ∈ (splitPartBy Q P q hq).1, partCodim k A r =
      (∑ p ∈ hit, partCodim k A (p ∩ q)) + ∑ r ∈ rest, partCodim k A r := by
    change ∑ r ∈ splits ∪ rest, partCodim k A r = _
    rw [Finset.sum_union hsplits_disj, Finset.sum_image hinj_hit]
  have hQ_sum : ∑ r ∈ Q.1, partCodim k A r = partCodim k A q + ∑ r ∈ rest, partCodim k A r := by
    rw [← Finset.insert_erase hq, Finset.sum_insert (Finset.notMem_erase q Q.1)]
  have hq_sub_merged : q ⊆ merged := by
    intro j hj
    obtain ⟨p, hpP, hjp⟩ := mem_part_exists_of_finPart P j
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hpP, ⟨j, Finset.mem_inter.mpr ⟨hjp, hj⟩⟩⟩, hjp⟩
  have hmerged_union : merged ∪ q = merged := Finset.union_eq_left.mpr hq_sub_merged
  have hunc := uncross_hit_subset k A P q hit (Finset.filter_subset _ _)
  change partCodim k A (merged ∪ q) + ∑ p ∈ hit, partCodim k A (p ∩ q) ≤
    partCodim k A q + ∑ p ∈ hit, partCodim k A p at hunc
  rw [hmerged_union] at hunc
  rw [partitionScore_eq_sub_sum, partitionScore_eq_sub_sum, partitionScore_eq_sub_sum, partitionScore_eq_sub_sum]
  change (k : ℤ) - ∑ p ∈ P.1, partCodim k A p + ((k : ℤ) - ∑ r ∈ Q.1, partCodim k A r) ≤
    (k : ℤ) - ∑ r ∈ (coarsenByPart P q hq_ne).1, partCodim k A r +
    ((k : ℤ) - ∑ r ∈ (splitPartBy Q P q hq).1, partCodim k A r)
  rw [hP_split, hQ_sum, hcoarsen_sum, hsplit_sum]
  omega

/-- A partition `P` is tight for `(k, A)` if its partition score achieves `genericInterDim k A`. -/
def IsTightPart {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) (P : FinPart L) : Prop :=
  partitionScore k A P = (genericInterDim k A : ℤ)

private theorem coarsenByPart_isTight {L n : ℕ} {k : ℕ} {A : Fin L → Finset (Fin n)}
    {P Q : FinPart L} (hP : IsTightPart k A P) (hQ : IsTightPart k A Q)
    {q : Finset (Fin L)} (hq : q ∈ Q.1) :
    IsTightPart k A (coarsenByPart P q (Q.2.1 q hq)) := by
  have hunc := uncross_partitionScore_add_le k A P Q hq
  have hle1 := partitionScore_le_genericInterDim k A (coarsenByPart P q (Q.2.1 q hq))
  have hle2 := partitionScore_le_genericInterDim k A (splitPartBy Q P q hq)
  rw [hP, hQ] at hunc
  exact le_antisymm hle1 (by omega)

private theorem splitPartBy_isTight {L n : ℕ} {k : ℕ} {A : Fin L → Finset (Fin n)}
    {P Q : FinPart L} (hP : IsTightPart k A P) (hQ : IsTightPart k A Q)
    {q : Finset (Fin L)} (hq : q ∈ Q.1) :
    IsTightPart k A (splitPartBy Q P q hq) := by
  have hunc := uncross_partitionScore_add_le k A P Q hq
  have hle1 := partitionScore_le_genericInterDim k A (coarsenByPart P q (Q.2.1 q hq))
  have hle2 := partitionScore_le_genericInterDim k A (splitPartBy Q P q hq)
  rw [hP, hQ] at hunc
  exact le_antisymm hle2 (by omega)

private def coarsenByList {L : ℕ} (P : FinPart L) (Q : FinPart L) :
    (qs : List (Finset (Fin L))) → (∀ q ∈ qs, q ∈ Q.1) → FinPart L
  | [], _ => P
  | q :: qs, hq =>
      let P' := coarsenByPart P q (Q.2.1 q (hq q (by simp)))
      coarsenByList P' Q qs fun q' hq' => hq q' (List.mem_cons_of_mem q hq')

private theorem refines_coarsenByList {L : ℕ} (P Q : FinPart L) :
    ∀ (qs : List (Finset (Fin L))) (hqs : ∀ q ∈ qs, q ∈ Q.1), P.Refines (coarsenByList P Q qs hqs)
  | [], _ => FinPart.refines_refl P
  | q :: qs, hqs =>
      FinPart.refines_trans
        (refines_coarsenByPart P q (Q.2.1 q (hqs q (by simp))))
        (refines_coarsenByList _ Q qs _)

private theorem subset_part_coarsenByList {L : ℕ} (P Q : FinPart L) :
    ∀ (qs : List (Finset (Fin L))) (hqs : ∀ q ∈ qs, q ∈ Q.1), ∀ q ∈ qs, ∃ r ∈ (coarsenByList P Q qs hqs).1, q ⊆ r
  | [], _, _, hq => nomatch hq
  | q₀ :: qs, hqs, q, hq => by
      rcases List.mem_cons.mp hq with rfl | hmem
      · obtain ⟨r₀, hr₀, hqr₀⟩ :=
          subset_part_of_coarsenByPart P q (Q.2.1 q (hqs q (by simp)))
        obtain ⟨r, hr, hr₀r⟩ := refines_coarsenByList _ Q qs _ r₀ hr₀
        exact ⟨r, hr, hqr₀.trans hr₀r⟩
      · exact subset_part_coarsenByList _ Q qs _ q hmem

private theorem coarsenByList_isTight {L n : ℕ} {k : ℕ} {A : Fin L → Finset (Fin n)}
    (Q : FinPart L) (hQ : IsTightPart k A Q) :
    ∀ (P : FinPart L) (qs : List (Finset (Fin L))) (hqs : ∀ q ∈ qs, q ∈ Q.1),
      IsTightPart k A P → IsTightPart k A (coarsenByList P Q qs hqs)
  | P, [], _, hP => hP
  | P, q :: qs, hqs, hP =>
      coarsenByList_isTight Q hQ _ qs _
        (coarsenByPart_isTight hP hQ (hqs q (by simp)))

/-- Partition join of two tight partitions `P, Q`, remaining tight and coarser than both `P` and `Q`. -/
noncomputable def joinTightFinPart {L : ℕ} (P Q : FinPart L) : FinPart L :=
  coarsenByList P Q Q.1.toList fun _ hq => Finset.mem_toList.mp hq

private theorem tightPartition_join_tight {L n : ℕ} {k : ℕ} {A : Fin L → Finset (Fin n)}
    {P Q : FinPart L} (hP : IsTightPart k A P) (hQ : IsTightPart k A Q) :
    IsTightPart k A (joinTightFinPart P Q) ∧ P.Refines (joinTightFinPart P Q) ∧ Q.Refines (joinTightFinPart P Q) := by
  refine ⟨coarsenByList_isTight Q hQ P Q.1.toList _ hP, ?_, ?_⟩
  · exact refines_coarsenByList P Q Q.1.toList _
  · intro q hq
    exact subset_part_coarsenByList P Q Q.1.toList _ q (Finset.mem_toList.mpr hq)

private def splitByNodup {L : ℕ} (Q P : FinPart L) :
    (qs : List (Finset (Fin L))) → qs.Nodup → (∀ q ∈ qs, q ∈ Q.1) → FinPart L
  | [], _, _ => Q
  | q :: qs, hnd, hqs =>
      let hq : q ∈ Q.1 := hqs q (by simp)
      let Q' := splitPartBy Q P q hq
      have hqs' : ∀ q' ∈ qs, q' ∈ Q'.1 := fun q' hq' => by
        have hne : q' ≠ q := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hq')
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hqs q' (List.mem_cons_of_mem q hq')⟩)
      splitByNodup Q' P qs (List.nodup_cons.mp hnd).2 hqs'

private theorem splitByNodup_refines {L : ℕ} (P : FinPart L) :
    ∀ (Q : FinPart L) (qs : List (Finset (Fin L))) (hnd : qs.Nodup) (hqs : ∀ q ∈ qs, q ∈ Q.1),
      (splitByNodup Q P qs hnd hqs).Refines Q
  | Q, [], _, _ => FinPart.refines_refl Q
  | Q, q :: qs, hnd, hqs =>
      FinPart.refines_trans
        (splitByNodup_refines P _ qs (List.nodup_cons.mp hnd).2 _)
        (splitPartBy_refines Q P q (hqs q (by simp)))

private theorem splitByNodup_part_dichotomy {L : ℕ} (P : FinPart L) :
    ∀ (Q : FinPart L) (qs : List (Finset (Fin L))) (hnd : qs.Nodup) (hqs : ∀ q ∈ qs, q ∈ Q.1)
      (r : Finset (Fin L)), r ∈ (splitByNodup Q P qs hnd hqs).1 → (∃ p ∈ P.1, r ⊆ p) ∨ (r ∈ Q.1 ∧ r ∉ qs)
  | Q, [], _, _, r, hr => Or.inr ⟨hr, List.not_mem_nil⟩
  | Q, q :: qs, hnd, hqs, r, hr => by
      have hrec := splitByNodup_part_dichotomy P (splitPartBy Q P q (hqs q (by simp)))
        qs (List.nodup_cons.mp hnd).2 _ r hr
      rcases hrec with ⟨p, hp, hrp⟩ | ⟨hrQ', hrqs⟩
      · exact Or.inl ⟨p, hp, hrp⟩
      · rcases Finset.mem_union.mp hrQ' with hs | hr_er
        · rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
          exact Or.inl ⟨p, (Finset.mem_filter.mp hp).1, Finset.inter_subset_left⟩
        · exact Or.inr ⟨Finset.mem_of_mem_erase hr_er, fun hm => by
            rcases List.mem_cons.mp hm with rfl | hmem
            · exact Finset.ne_of_mem_erase hr_er rfl
            · exact hrqs hmem⟩

private theorem splitByNodup_isTight {L n : ℕ} {k : ℕ} {A : Fin L → Finset (Fin n)}
    (P : FinPart L) (hP : IsTightPart k A P) :
    ∀ (Q : FinPart L) (qs : List (Finset (Fin L))) (hnd : qs.Nodup) (hqs : ∀ q ∈ qs, q ∈ Q.1),
      IsTightPart k A Q → IsTightPart k A (splitByNodup Q P qs hnd hqs)
  | Q, [], _, _, hQ => hQ
  | Q, q :: qs, hnd, hqs, hQ =>
      splitByNodup_isTight P hP _ qs (List.nodup_cons.mp hnd).2 _
        (splitPartBy_isTight hP hQ (hqs q (by simp)))

/-- Common refinement `meet` of two tight partitions `P, Q`, remaining tight and refining both. -/
noncomputable def meetTightFinPart {L : ℕ} (P Q : FinPart L) : FinPart L :=
  splitByNodup Q P Q.1.toList (Finset.nodup_toList Q.1) fun _ hq => Finset.mem_toList.mp hq

private theorem tightPartition_meet_tight {L n : ℕ} {k : ℕ} {A : Fin L → Finset (Fin n)}
    {P Q : FinPart L} (hP : IsTightPart k A P) (hQ : IsTightPart k A Q) :
    IsTightPart k A (meetTightFinPart P Q) ∧ (meetTightFinPart P Q).Refines P ∧ (meetTightFinPart P Q).Refines Q := by
  refine ⟨splitByNodup_isTight P hP Q Q.1.toList _ _ hQ, ?_, ?_⟩
  · intro r hr
    rcases splitByNodup_part_dichotomy P Q Q.1.toList _ _ r hr with ⟨p, hp, hrp⟩ | ⟨hrQ, hrn⟩
    · exact ⟨p, hp, hrp⟩
    · exact absurd (Finset.mem_toList.mpr hrQ) hrn
  · exact splitByNodup_refines P Q Q.1.toList _ _

private noncomputable def foldJoinTight {L : ℕ} : FinPart L → List (FinPart L) → FinPart L
  | acc, [] => acc
  | acc, Q :: Qs => foldJoinTight (joinTightFinPart acc Q) Qs

private theorem foldJoinTight_spec {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) :
    ∀ (Qs : List (FinPart L)) (acc : FinPart L), IsTightPart k A acc → (∀ Q ∈ Qs, IsTightPart k A Q) →
      IsTightPart k A (foldJoinTight acc Qs) ∧ acc.Refines (foldJoinTight acc Qs) ∧
      ∀ Q ∈ Qs, Q.Refines (foldJoinTight acc Qs)
  | [], acc, hacc, _ => ⟨hacc, FinPart.refines_refl acc, fun _ h => nomatch h⟩
  | Q :: Qs, acc, hacc, hQs => by
      have hQ : IsTightPart k A Q := hQs Q (by simp)
      obtain ⟨hj, hacc_j, hQ_j⟩ := tightPartition_join_tight hacc hQ
      obtain ⟨hf, hj_f, hQs_f⟩ := foldJoinTight_spec k A Qs (joinTightFinPart acc Q) hj fun R hR =>
          hQs R (List.mem_cons_of_mem Q hR)
      refine ⟨hf, FinPart.refines_trans hacc_j hj_f, fun R hR => ?_⟩
      rcases List.mem_cons.mp hR with rfl | hmem
      · exact FinPart.refines_trans hQ_j hj_f
      · exact hQs_f R hmem

/-- **Unique Coarsest Tight Partition** for `(k, A)` (`BGM23` submodular partition lattice):
every tight partition refines `P_max`. -/
theorem exists_unique_coarsest_tight_partition {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) :
    ∃! P_max : FinPart L, IsTightPart k A P_max ∧ ∀ P : FinPart L, IsTightPart k A P → P.Refines P_max := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_tight_finPart_of_genericInterDim k A
  let tightList : List (FinPart L) := (Finset.univ.filter (fun P : FinPart L => IsTightPart k A P)).toList
  let P_max := foldJoinTight P₀ tightList
  have hspec := foldJoinTight_spec k A tightList P₀ hP₀ fun Q hQ =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hQ)).2
  refine ⟨P_max, ⟨hspec.1, fun P hP => hspec.2.2 P ?_⟩, ?_⟩
  · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩)
  · rintro Q ⟨hQt, hQall⟩
    exact FinPart.refines_antisymm (hspec.2.2 Q (Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQt⟩))) (hQall P_max hspec.1)

private noncomputable def foldMeetTight {L : ℕ} : FinPart L → List (FinPart L) → FinPart L
  | acc, [] => acc
  | acc, Q :: Qs => foldMeetTight (meetTightFinPart acc Q) Qs

private theorem foldMeetTight_spec {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) :
    ∀ (Qs : List (FinPart L)) (acc : FinPart L), IsTightPart k A acc → (∀ Q ∈ Qs, IsTightPart k A Q) →
      IsTightPart k A (foldMeetTight acc Qs) ∧ (foldMeetTight acc Qs).Refines acc ∧
      ∀ Q ∈ Qs, (foldMeetTight acc Qs).Refines Q
  | [], acc, hacc, _ => ⟨hacc, FinPart.refines_refl acc, fun _ h => nomatch h⟩
  | Q :: Qs, acc, hacc, hQs => by
      have hQ : IsTightPart k A Q := hQs Q (by simp)
      obtain ⟨hm, hm_acc, hm_Q⟩ := tightPartition_meet_tight hacc hQ
      obtain ⟨hf, hf_m, hQs_f⟩ := foldMeetTight_spec k A Qs (meetTightFinPart acc Q) hm fun R hR =>
          hQs R (List.mem_cons_of_mem Q hR)
      refine ⟨hf, FinPart.refines_trans hf_m hm_acc, fun R hR => ?_⟩
      rcases List.mem_cons.mp hR with rfl | hmem
      · exact FinPart.refines_trans hf_m hm_Q
      · exact hQs_f R hmem

/-- **Unique Finest Tight Partition** for `(k, A)`: `P_min` refines every tight partition. -/
theorem exists_unique_finest_tight_partition {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) :
    ∃! P_min : FinPart L, IsTightPart k A P_min ∧ ∀ P : FinPart L, IsTightPart k A P → P_min.Refines P := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_tight_finPart_of_genericInterDim k A
  let tightList : List (FinPart L) := (Finset.univ.filter (fun P : FinPart L => IsTightPart k A P)).toList
  let P_min := foldMeetTight P₀ tightList
  have hspec := foldMeetTight_spec k A tightList P₀ hP₀ fun Q hQ =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hQ)).2
  refine ⟨P_min, ⟨hspec.1, fun P hP => hspec.2.2 P ?_⟩, ?_⟩
  · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩)
  · rintro Q ⟨hQt, hQall⟩
    exact FinPart.refines_antisymm (hQall P_min hspec.1) (hspec.2.2 Q (Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQt⟩)))

/-- Weight-admissibility (`IsWeightAdmissible k A δ`): `∑ δ_j ≤ k` and every nonempty subset `I`
satisfies `|⋂_{j ∈ I} A_j| + ∑_{j ∈ I} δ_j ≤ k`. -/
def IsWeightAdmissible {L n : ℕ} (k : ℕ) (A : Fin L → Finset (Fin n)) (δ : Fin L → ℕ) : Prop :=
  (∑ j : Fin L, δ j ≤ k) ∧ ∀ I : Finset (Fin L), I.Nonempty → (interFinset A I).card + ∑ j ∈ I, δ j ≤ k

/-- Order-`L` Generic Zero Pattern (`IsOrderGZP L`): for every `L`-tuple `A` of column subsets of size
`≤ k` with `genericInterDim k A = 0`, there exist Hall-admissible weights `δ` summing to `k`. -/
def IsOrderGZP (L k n : ℕ) (A : Fin L → Finset (Fin n)) : Prop := (∀ j, (A j).card ≤ k) ∧
  ∃ δ : Fin L → ℕ, (∑ j : Fin L, δ j = k - genericInterDim k A) ∧ IsWeightAdmissible k A δ

private theorem partCodim_le_sum_weights_of_admissible {L n : ℕ} {k : ℕ} {A : Fin L → Finset (Fin n)}
    {δ : Fin L → ℕ} (hδ : IsWeightAdmissible k A δ) (I : Finset (Fin L)) (hI : I.Nonempty) :
    (∑ j ∈ I, (δ j : ℤ)) ≤ partCodim k A I := by
  have h := hδ.2 I hI
  rw [← Nat.cast_sum (R := ℤ)]
  simp only [partCodim]
  omega

/-- If `IsWeightAdmissible k A δ` holds with `∑ δ j = k - d`, then `genericInterDim k A ≤ d`. -/
theorem genericInterDim_le_of_weights {L n : ℕ} {k d : ℕ} {A : Fin L → Finset (Fin n)}
    {δ : Fin L → ℕ} (hδ : IsWeightAdmissible k A δ) (hsum : ∑ j : Fin L, δ j = k - d)
    (hd : d ≤ k) :
    genericInterDim k A ≤ d := by
  obtain ⟨P, hP⟩ := exists_tight_finPart_of_genericInterDim k A
  have hsumP : (∑ p ∈ P.1, ∑ j ∈ p, (δ j : ℤ)) ≤ ∑ p ∈ P.1, partCodim k A p :=
    Finset.sum_le_sum fun p hp => partCodim_le_sum_weights_of_admissible hδ p (P.2.1 p hp)
  have hpart_all : ∑ p ∈ P.1, ∑ j ∈ p, δ j = ∑ j : Fin L, δ j := by
    rw [← Finset.sum_biUnion (fun p hp q hq hne => P.2.2.1 p hp q hq hne)]
    change ∑ j ∈ P.1.biUnion id, δ j = ∑ j : Fin L, δ j
    rw [P.2.2.2]
  have hpart_int : (∑ p ∈ P.1, ∑ j ∈ p, (δ j : ℤ)) = (k - d : ℤ) := by
    have hz := congrArg (fun m : ℕ => (m : ℤ)) hpart_all
    simp only [Nat.cast_sum] at hz
    have hsum_z : (∑ j : Fin L, (δ j : ℤ)) = (k : ℤ) - d := by rw [← Nat.cast_sum (R := ℤ), hsum, Nat.cast_sub hd]
    exact hz.trans hsum_z
  rw [partitionScore_eq_sub_sum] at hP
  change (k : ℤ) - ∑ p ∈ P.1, partCodim k A p = (genericInterDim k A : ℤ) at hP
  omega

private theorem interFinset_update_eq_of_notMem {L n : ℕ} (B : Fin L → Finset (Fin n)) (j₀ : Fin L)
    (T : Finset (Fin n)) {p : Finset (Fin L)} (hj₀ : j₀ ∉ p) :
    interFinset (Function.update B j₀ T) p = interFinset B p := by
  ext c; simp only [mem_interFinset]
  exact forall₂_congr fun j hj => by simp [show j ≠ j₀ from fun h => hj₀ (h ▸ hj)]

private theorem interFinset_update_insert_subset {L n : ℕ} (B : Fin L → Finset (Fin n))
    (j₀ : Fin L) (x : Fin n) (p : Finset (Fin L)) :
    interFinset (Function.update B j₀ (insert x (B j₀))) p ⊆ insert x (interFinset B p) := by
  intro c hc
  by_cases hcx : c = x
  · exact Finset.mem_insert.mpr (Or.inl hcx)
  · refine Finset.mem_insert_of_mem (mem_interFinset.mpr fun j hj => ?_)
    have hcj := mem_interFinset.mp hc j hj
    by_cases hjj : j = j₀
    · subst hjj; simp only [Function.update_self, Finset.mem_insert] at hcj
      exact hcj.elim (fun h => absurd h hcx) id
    · simpa [hjj] using hcj

private theorem interFinset_update_erase_subset {L n : ℕ} (B : Fin L → Finset (Fin n))
    (j₀ : Fin L) (x : Fin n) (p : Finset (Fin L)) :
    interFinset B p ⊆ insert x (interFinset (Function.update B j₀ ((B j₀).erase x)) p) := by
  intro c hc
  by_cases hcx : c = x
  · exact Finset.mem_insert.mpr (Or.inl hcx)
  · refine Finset.mem_insert_of_mem (mem_interFinset.mpr fun j hj => ?_)
    have hcj := mem_interFinset.mp hc j hj
    by_cases hjj : j = j₀
    · subst hjj; simp [Finset.mem_erase, hcx, hcj]
    · simp [hjj, hcj]

/-- Padding lemma (`BGM23` Corollary 2.6): any weight-admissible `A` can be enlarged to `A'` with
`|A' j| = k - δ j` while preserving `IsWeightAdmissible k A' δ`. -/
theorem gzp_pad_to_tight_weights {L n : ℕ} {k : ℕ} (hkn : k ≤ n)
    {A : Fin L → Finset (Fin n)} {δ : Fin L → ℕ} (hδ : IsWeightAdmissible k A δ) :
    ∃ A' : Fin L → Finset (Fin n), (∀ j, A j ⊆ A' j) ∧ (∀ j, (A' j).card = k - δ j) ∧ IsWeightAdmissible k A' δ := by
  classical
  have hcard_le : ∀ (B : Fin L → Finset (Fin n)), IsWeightAdmissible k B δ →
      ∀ j, (B j).card ≤ k - δ j := fun B hB j => by
    have := hB.2 {j} (Finset.singleton_nonempty j)
    rw [interFinset_singleton, Finset.sum_singleton] at this; omega
  suffices hmain : ∀ m : ℕ, ∀ B : Fin L → Finset (Fin n),
      IsWeightAdmissible k B δ → (∑ j : Fin L, (k - δ j - (B j).card)) = m → ∃ A' : Fin L → Finset (Fin n),
        (∀ j, B j ⊆ A' j) ∧ (∀ j, (A' j).card = k - δ j) ∧ IsWeightAdmissible k A' δ from
    hmain _ A hδ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro B hB hm
      by_cases hdone : ∀ j : Fin L, (B j).card = k - δ j
      · exact ⟨B, fun _ => Finset.Subset.rfl, hdone, hB⟩
      · obtain ⟨j₀, hj₀_ne⟩ := not_forall.mp hdone
        have hj₀_lt : (B j₀).card < k - δ j₀ := lt_of_le_of_ne (hcard_le B hB j₀) hj₀_ne
        let slack : Finset (Fin L) → ℤ := fun I =>
          (k : ℤ) - (interFinset B I).card - ∑ i ∈ I, (δ i : ℤ)
        have hslack_nonneg : ∀ I : Finset (Fin L), I.Nonempty → 0 ≤ slack I := fun I hI => by
          have hz : ((interFinset B I).card : ℤ) + ∑ j ∈ I, (δ j : ℤ) ≤ k := by exact_mod_cast hB.2 I hI
          simp only [slack]; omega
        let tightSets := Finset.univ.filter fun I : Finset (Fin L) => j₀ ∈ I ∧ slack I = 0
        have hex_x : ∃ x : Fin n, x ∉ B j₀ ∧ ∀ I ∈ tightSets, x ∉ interFinset B (I.erase j₀) := by
          by_cases htight : tightSets.Nonempty
          · obtain ⟨Imin, hImin_mem, hImin_min⟩ := Finset.exists_min_image tightSets Finset.card htight
            have hj₀_Imin : j₀ ∈ Imin := (Finset.mem_filter.mp hImin_mem).2.1
            have hslack_Imin : slack Imin = 0 := (Finset.mem_filter.mp hImin_mem).2.2
            have hslack_sub : ∀ I₁ ∈ tightSets, ∀ I₂ ∈ tightSets, I₁ ∩ I₂ ∈ tightSets := fun I₁ h₁ I₂ h₂ => by
              have h1 := Finset.mem_filter.mp h₁; have h2 := Finset.mem_filter.mp h₂
              have hj_inter : j₀ ∈ I₁ ∩ I₂ := Finset.mem_inter.mpr ⟨h1.2.1, h2.2.1⟩
              have hsup := interFinset_card_supermodular B I₁ I₂
              have hsum_ui : (∑ i ∈ I₁ ∪ I₂, (δ i : ℤ)) + ∑ i ∈ I₁ ∩ I₂, (δ i : ℤ) =
                  (∑ i ∈ I₁, (δ i : ℤ)) + ∑ i ∈ I₂, (δ i : ℤ) := Finset.sum_union_inter
              have hs_u := hslack_nonneg (I₁ ∪ I₂) ⟨j₀, Finset.mem_union_left _ h1.2.1⟩
              have hs_i := hslack_nonneg (I₁ ∩ I₂) ⟨j₀, hj_inter⟩
              have hadd : slack (I₁ ∪ I₂) + slack (I₁ ∩ I₂) ≤ slack I₁ + slack I₂ := by simp only [slack]; omega
              rw [h1.2.2, h2.2.2, add_zero] at hadd
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_inter, by omega⟩
            have hImin_sub : ∀ I ∈ tightSets, Imin ⊆ I := fun I hI => by
              have hle_c := hImin_min (Imin ∩ I) (hslack_sub Imin hImin_mem I hI)
              exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle_c) ▸ Finset.inter_subset_right
            let U := interFinset B (Imin.erase j₀)
            have hne_er : (Imin.erase j₀).Nonempty := by
              by_contra hmt
              rw [Finset.not_nonempty_iff_eq_empty] at hmt
              have heq : Imin = {j₀} := by
                ext i; constructor
                · intro hi; by_cases hij : i = j₀
                  · exact hij ▸ Finset.mem_singleton_self i
                  · exact absurd (Finset.mem_erase.mpr ⟨hij, hi⟩) (by rw [hmt]; simp)
                · intro hi; exact (Finset.mem_singleton.mp hi) ▸ hj₀_Imin
              have h0 : slack {j₀} = 0 := heq ▸ hslack_Imin
              simp only [slack, interFinset_singleton, Finset.sum_singleton] at h0; omega
            have hU_bd : (U.card : ℤ) + ∑ i ∈ Imin.erase j₀, (δ i : ℤ) ≤ k := by
              exact_mod_cast hB.2 (Imin.erase j₀) hne_er
            have hImin_inter : interFinset B Imin = U ∩ B j₀ := by
              ext c; simp only [U, mem_interFinset, Finset.mem_inter, Finset.mem_erase]
              refine ⟨fun hc => ⟨fun i hi => hc i hi.2, hc j₀ hj₀_Imin⟩, fun ⟨h1, h2⟩ i hi => ?_⟩
              by_cases hij : i = j₀
              · subst hij; exact h2
              · exact h1 i ⟨hij, hi⟩
            have hU_diff : ((Finset.univ \ B j₀) ∩ U).card ≤ δ j₀ := by
              have h1 := Finset.card_sdiff_add_card_inter U (B j₀)
              have hsum_er := (Finset.add_sum_erase Imin (fun i => (δ i : ℤ)) hj₀_Imin).symm
              have hsub_u : (Finset.univ \ B j₀) ∩ U = U \ B j₀ := by
                ext c; simp [Finset.mem_inter, Finset.mem_sdiff]; tauto
              rw [hsub_u]; simp only [slack] at hslack_Imin
              rw [hImin_inter, hsum_er] at hslack_Imin; omega
            have hcomp_big : δ j₀ < (Finset.univ \ B j₀).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
              have h1 := Finset.card_sdiff_add_card_inter (Finset.univ \ B j₀) U; omega :
              0 < ((Finset.univ \ B j₀) \ U).card)
            have hx_sdiff := Finset.mem_sdiff.mp hx
            refine ⟨x, (Finset.mem_sdiff.mp hx_sdiff.1).2, fun I hI hxI => ?_⟩
            exact hx_sdiff.2 (interFinset_anti B (Finset.erase_subset_erase j₀ (hImin_sub I hI)) hxI)
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
              omega : 0 < (Finset.univ \ B j₀).card)
            exact ⟨x, (Finset.mem_sdiff.mp hx).2, fun I hI => by
              rw [Finset.not_nonempty_iff_eq_empty] at htight; rw [htight] at hI; exact nomatch hI⟩
        obtain ⟨x, hx_notB, hx_tight⟩ := hex_x
        let B' : Fin L → Finset (Fin n) := Function.update B j₀ (insert x (B j₀))
        have hB'_sub : ∀ j, B j ⊆ B' j := fun j => by
          by_cases hj : j = j₀
          · subst hj; simp [B', Finset.subset_insert]
          · simp [B', hj]
        have hB'_adm : IsWeightAdmissible k B' δ := ⟨hB.1, fun I hI => by
          by_cases hj₀I : j₀ ∈ I
          · by_cases htightI : I ∈ tightSets
            · have hinter_eq : interFinset B' I = interFinset B I := by
                apply Finset.Subset.antisymm _ fun c hc => mem_interFinset.mpr fun j hj =>
                  hB'_sub j (mem_interFinset.mp hc j hj)
                intro c hc; rw [mem_interFinset] at hc ⊢; intro j hj
                by_cases hjj : j = j₀
                · subst hjj; rcases Finset.mem_insert.mp (by simpa [B'] using hc j hj) with rfl | hcb
                  · have hc_er : c ∈ interFinset B (I.erase j) := mem_interFinset.mpr fun i hi => by
                      simpa [B', Finset.ne_of_mem_erase hi] using hc i (Finset.mem_of_mem_erase hi)
                    exact absurd hc_er (hx_tight I htightI)
                  · exact hcb
                · simpa [B', hjj] using hc j hj
              rw [hinter_eq]; exact hB.2 I hI
            · have hnot0 : slack I ≠ 0 := fun hz => htightI (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hj₀I, hz⟩)
              have hsl1 : 1 ≤ slack I := lt_of_le_of_ne (hslack_nonneg I hI) (Ne.symm hnot0)
              have hcard_le1 : (interFinset B' I).card ≤ (interFinset B I).card + 1 :=
                (Finset.card_le_card (interFinset_update_insert_subset B j₀ x I)).trans
                  (Finset.card_insert_le _ _)
              have hsum_nat : (∑ j ∈ I, (δ j : ℤ)) = ((∑ j ∈ I, δ j : ℕ) : ℤ) := (Nat.cast_sum I δ).symm
              simp only [slack] at hsl1; omega
          · rw [interFinset_update_eq_of_notMem B j₀ _ hj₀I]; exact hB.2 I hI⟩
        have hm'_lt : ∑ j : Fin L, (k - δ j - (B' j).card) < m := by
          rw [← hm]; refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · intro j _; by_cases hjj : j = j₀
            · subst hjj; simp only [B', Function.update_self, Finset.card_insert_of_notMem hx_notB]; omega
            · simp [B', hjj]
          · simp only [B', Function.update_self, Finset.card_insert_of_notMem hx_notB]; omega
        obtain ⟨A', hBA', hcardA', hA'adm⟩ := ih _ hm'_lt B' hB'_adm rfl
        exact ⟨A', fun j => (hB'_sub j).trans (hBA' j), hcardA', hA'adm⟩

private theorem finPart_card_eq_one_iff_indiscrete {L : ℕ} (hL : 0 < L) (P : FinPart L) :
    P.1.card = 1 ↔ P = indiscreteFinPart L := by
  constructor
  · intro h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    apply Subtype.ext
    have hpu : p = Finset.univ := by
      have hu := P.2.2.2
      rw [hp] at hu
      simpa using hu
    rw [hp, hpu]
    simp [indiscreteFinPart, hL.ne']
  · rintro rfl
    simp [indiscreteFinPart, hL.ne']

private theorem padded_to_tight_nontrivial {L k n : ℕ} (hL : 2 ≤ L) (hkn : k ≤ n) :
    ∀ (m : ℕ) (B : Fin L → Finset (Fin n)), (∀ j, (B j).card ≤ k) →
      L * k - ∑ j : Fin L, (B j).card = m → ∃ B' : Fin L → Finset (Fin n),
        (∀ j, B j ⊆ B' j) ∧ (∀ j, (B' j).card ≤ k) ∧
        genericInterDim k B' = genericInterDim k B ∧ ∃ P : FinPart L, 2 ≤ P.1.card ∧ IsTightPart k B' P := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro B hB hm
      let d := genericInterDim k B
      by_cases hex : ∃ P : FinPart L, 2 ≤ P.1.card ∧ IsTightPart k B P
      · exact ⟨B, fun _ => Finset.Subset.rfl, hB, rfl, hex⟩
      · have hno : ∀ P : FinPart L, 2 ≤ P.1.card → partitionScore k B P ≤ (d : ℤ) - 1 := by
          intro P hP2
          have hle := partitionScore_le_genericInterDim k B P
          have hne : partitionScore k B P ≠ (d : ℤ) := fun heq => hex ⟨P, hP2, heq⟩
          omega
        have hposL : 0 < L := by omega
        have hind_eq : (interFinset B (Finset.univ : Finset (Fin L))).card = d := by
          obtain ⟨Pt, hPt⟩ := exists_tight_finPart_of_genericInterDim k B
          have hcard_lt2 : ¬ 2 ≤ Pt.1.card := fun h2 => hex ⟨Pt, h2, hPt⟩
          have hcard_pos : 1 ≤ Pt.1.card := by
            obtain ⟨p, hp, _⟩ := mem_part_exists_of_finPart Pt ⟨0, hposL⟩
            exact Finset.card_pos.mpr ⟨p, hp⟩
          have hcard1 : Pt.1.card = 1 := by omega
          have hPt_eq : Pt = indiscreteFinPart L := (finPart_card_eq_one_iff_indiscrete hposL Pt).mp hcard1
          rw [hPt_eq] at hPt
          change partitionScore k B (indiscreteFinPart L) = (genericInterDim k B : ℤ) at hPt
          simp only [indiscreteFinPart, hposL.ne', ↓reduceDIte, partitionScore,
            Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero] at hPt
          omega
        let C := interFinset B (Finset.univ : Finset (Fin L))
        have hC_sub : ∀ j : Fin L, C ⊆ B j := fun j x hx =>
          mem_interFinset.mp hx j (Finset.mem_univ j)
        let Sfull := Finset.univ.filter fun j : Fin L => (B j).card = k
        let U := Finset.univ \ Sfull
        have hsum_disc : (∑ j : Fin L, ((B j).card : ℤ)) ≤ ((L : ℤ) - 1) * k + (d : ℤ) - 1 := by
          have hdisc_sc := hno (discreteFinPart L) (by
            simp only [discreteFinPart]
            rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
              Finset.card_univ, Fintype.card_fin]
            exact hL)
          have hcard_d : (discreteFinPart L).1.card = L := by
            simp only [discreteFinPart]
            rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
              Finset.card_univ, Fintype.card_fin]
          have hsum_d : ∑ p ∈ (discreteFinPart L).1, ((interFinset B p).card : ℤ) =
              ∑ j : Fin L, ((B j).card : ℤ) := by
            simp only [discreteFinPart]
            rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [interFinset_singleton]
          simp only [partitionScore, hcard_d, hsum_d] at hdisc_sc
          linarith
        have hSfull_lt : Sfull.card ≤ L - 2 := by
          by_contra hbig
          have hge : L - 1 ≤ Sfull.card := by omega
          rcases Nat.eq_or_lt_of_le hge with hLm1 | hgt
          · have hU1 : U.card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, ← hLm1]
              omega
            obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp hU1
            have hS_eq : Sfull = Finset.univ.erase j₁ := by
              ext j
              have hjU : j ∈ U ↔ j = j₁ := by rw [hj₁, Finset.mem_singleton]
              simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase] at hjU ⊢
              tauto
            have hsum_b : ∑ j : Fin L, ((B j).card : ℤ) = ((Sfull.card : ℤ)) * k + ((B j₁).card : ℤ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), ← hS_eq]
              have hS : ∑ j ∈ Sfull, ((B j).card : ℤ) = (Sfull.card : ℤ) * k := by
                have hcon : ∑ j ∈ Sfull, ((B j).card : ℤ) = ∑ _ ∈ Sfull, (k : ℤ) :=
                  Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
                rw [hcon, Finset.sum_const, nsmul_eq_mul]
              rw [hS, add_comm]
            have hC_j1 : d ≤ (B j₁).card := by
              rw [← hind_eq]
              exact Finset.card_le_card (hC_sub j₁)
            have hS_int : (Sfull.card : ℤ) = (L : ℤ) - 1 := by rw [← hLm1]; omega
            rw [hsum_b, hS_int] at hsum_disc
            omega
          · have hSL : Sfull.card = L := by
              have hle : Sfull.card ≤ L := by simpa [Fintype.card_fin] using Finset.card_le_univ Sfull
              omega
            have hS_eq : Sfull = Finset.univ := Finset.eq_univ_of_card Sfull (by simpa [Fintype.card_fin] using hSL)
            have hsum_b : ∑ j : Fin L, ((B j).card : ℤ) = (L : ℤ) * k := by
              have hcon : ∑ j : Fin L, ((B j).card : ℤ) = ∑ _ : Fin L, (k : ℤ) := Finset.sum_congr rfl fun j _ => by
                  have hj : j ∈ Sfull := hS_eq ▸ Finset.mem_univ j
                  rw [(Finset.mem_filter.mp hj).2]
              rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hdk : d ≤ k := genericInterDim_le_k_of_card_le k hB
            rw [hsum_b] at hsum_disc
            nlinarith
        have hU_ge2 : 2 ≤ U.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hd_lt_k : d < k := by
          by_contra hge
          have hdk : d ≤ k := genericInterDim_le_k_of_card_le k hB
          have hdeq : d = k := by omega
          have hSall : ∀ j : Fin L, j ∈ Sfull := fun j => by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ j, ?_⟩
            have h1 := Finset.card_le_card (hC_sub j)
            have h2 := hB j
            have hc : C.card = k := hind_eq.trans hdeq
            omega
          have hSL : Sfull.card = L := by rw [Finset.eq_univ_iff_forall.mpr hSall, Finset.card_univ, Fintype.card_fin]
          omega
        let V := Finset.univ \ C
        have hV_card : (V.card : ℤ) = (n : ℤ) - (d : ℤ) := by
          have hC_sub_u : C ⊆ Finset.univ := Finset.subset_univ C
          rw [Finset.card_sdiff_of_subset hC_sub_u, Finset.card_univ, Fintype.card_fin, hind_eq]
          omega
        have hsum_diff : (∑ j ∈ U, ((B j \ C).card : ℤ)) < ((U.card : ℤ) - 1) * (V.card : ℤ) := by
          have hsplit : ∑ j : Fin L, ((B j).card : ℤ) =
              (∑ j ∈ Sfull, ((B j).card : ℤ)) + ∑ j ∈ U, ((B j).card : ℤ) := by
            have hu : Sfull ∪ U = Finset.univ := by ext j; simp [U, Finset.mem_union]
            have hd : Disjoint Sfull U := disjoint_sdiff_self_right
            rw [← hu, Finset.sum_union hd]
          have hS_val : ∑ j ∈ Sfull, ((B j).card : ℤ) = (Sfull.card : ℤ) * k := by
            have hcon : ∑ j ∈ Sfull, ((B j).card : ℤ) = ∑ _ ∈ Sfull, (k : ℤ) :=
              Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
            rw [hcon, Finset.sum_const, nsmul_eq_mul]
          have hU_val : ∑ j ∈ U, ((B j).card : ℤ) = (U.card : ℤ) * d + ∑ j ∈ U, ((B j \ C).card : ℤ) := by
            have hcon : ∑ j ∈ U, ((B j).card : ℤ) = ∑ j ∈ U, ((d : ℤ) + ((B j \ C).card : ℤ)) :=
              Finset.sum_congr rfl fun j _ => by
                have hc := Finset.card_sdiff_add_card_inter (B j) C
                rw [Finset.inter_eq_right.mpr (hC_sub j), hind_eq] at hc
                omega
            rw [hcon, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hSU : (Sfull.card : ℤ) + (U.card : ℤ) = L := by
            have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) Sfull
            rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hc
            have huc : U.card + Sfull.card = L := hc
            omega
          have hmul_le : ((U.card : ℤ) - 1) * ((k : ℤ) - d) ≤ ((U.card : ℤ) - 1) * ((n : ℤ) - d) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [hsplit, hS_val, hU_val] at hsum_disc
          have hbound_kd : (∑ j ∈ U, ((B j \ C).card : ℤ)) ≤ ((U.card : ℤ) - 1) * ((k : ℤ) - d) - 1 := by nlinarith
          rw [hV_card]
          linarith
        have hswap : (∑ j ∈ U, ((B j \ C).card : ℤ)) = ∑ x ∈ V, ((U.filter fun j => x ∈ B j).card : ℤ) := by
          have hl : ∀ j ∈ U, ((B j \ C).card : ℤ) = ∑ x ∈ V, (if x ∈ B j then (1 : ℤ) else 0) := by
            intro j _
            have hfilt : B j \ C = V.filter fun x => x ∈ B j := by
              ext x
              simp only [V, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            rw [hfilt, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          have hr : ∀ x ∈ V, ((U.filter fun j => x ∈ B j).card : ℤ) = ∑ j ∈ U, (if x ∈ B j then (1 : ℤ) else 0) := by
            intro x _
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          calc (∑ j ∈ U, ((B j \ C).card : ℤ))
              = ∑ j ∈ U, ∑ x ∈ V, (if x ∈ B j then (1 : ℤ) else 0) := Finset.sum_congr rfl hl
            _ = ∑ x ∈ V, ∑ j ∈ U, (if x ∈ B j then (1 : ℤ) else 0) := Finset.sum_comm
            _ = ∑ x ∈ V, ((U.filter fun j => x ∈ B j).card : ℤ) := (Finset.sum_congr rfl hr).symm
        have hex_x : ∃ x ∈ V, (U.filter fun j => x ∈ B j).card + 1 < U.card := by
          by_contra hall
          push Not at hall
          have hge_sum : ((U.card : ℤ) - 1) * (V.card : ℤ) ≤ ∑ x ∈ V, ((U.filter fun j => x ∈ B j).card : ℤ) := by
            have hconst : ((U.card : ℤ) - 1) * (V.card : ℤ) = ∑ _ ∈ V, ((U.card : ℤ) - 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
            rw [hconst]
            refine Finset.sum_le_sum fun x hx => ?_
            have hx_bd := hall x hx
            omega
          omega
        obtain ⟨x, hxV, hx_bd⟩ := hex_x
        let Um := U.filter fun j => x ∉ B j
        have hUm_ge2 : 1 < Um.card := by
          have hu : (U.filter fun j => x ∈ B j) ∪ Um = U := by
            ext j; simp only [Um, Finset.mem_union, Finset.mem_filter]; tauto
          have hd : Disjoint (U.filter fun j => x ∈ B j) Um :=
            Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hc := Finset.card_union_of_disjoint hd
          rw [hu] at hc
          omega
        obtain ⟨j₀, hj₀, j₁, hj₁, hjne⟩ := Finset.one_lt_card.mp hUm_ge2
        have hj₀_U : j₀ ∈ U := (Finset.mem_filter.mp hj₀).1
        have hx_not_j0 : x ∉ B j₀ := (Finset.mem_filter.mp hj₀).2
        have hx_not_j1 : x ∉ B j₁ := (Finset.mem_filter.mp hj₁).2
        let Bnext : Fin L → Finset (Fin n) := Function.update B j₀ (insert x (B j₀))
        have hBnext_sub : ∀ j, B j ⊆ Bnext j := fun j => by
          by_cases hj : j = j₀
          · subst hj; simp [Bnext, Finset.subset_insert]
          · simp [Bnext, hj]
        have hBnext_card : ∀ j, (Bnext j).card ≤ k := fun j => by
          by_cases hj : j = j₀
          · subst hj
            have hnot_full : j ∉ Sfull := (Finset.mem_sdiff.mp hj₀_U).2
            have hlt : (B j).card < k := lt_of_le_of_ne (hB j) (fun heq =>
              hnot_full (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩))
            simp only [Bnext, Function.update_self, Finset.card_insert_of_notMem hx_not_j0]
            omega
          · simp [Bnext, hj, hB j]
        have hC_eq : interFinset Bnext Finset.univ = C := by
          apply Finset.Subset.antisymm _ (fun c hc => by
            rw [mem_interFinset] at hc ⊢
            exact fun j hj => hBnext_sub j (hc j hj))
          intro c hc
          rw [mem_interFinset] at hc ⊢
          intro j hj
          have hcj1 : c ∈ Bnext j₁ := hc j₁ (Finset.mem_univ j₁)
          have hcj1' : c ∈ B j₁ := by simpa [Bnext, hjne.symm] using hcj1
          have hc_nex : c ≠ x := fun heq => hx_not_j1 (heq ▸ hcj1')
          by_cases hjj0 : j = j₀
          · subst hjj0
            have hcj0 := hc j (Finset.mem_univ j)
            simp only [Bnext, Function.update_self, Finset.mem_insert] at hcj0
            exact hcj0.elim (fun h => absurd h hc_nex) id
          · simpa [Bnext, hjj0] using hc j hj
        have hBnext_dim : genericInterDim k Bnext = d := by
          apply le_antisymm
          · obtain ⟨Pt, hPt⟩ := exists_tight_finPart_of_genericInterDim k Bnext
            by_cases hPt2 : 2 ≤ Pt.1.card
            · obtain ⟨p₀, hp₀, hj₀p₀⟩ := mem_part_exists_of_finPart Pt j₀
              have hsc_le : partitionScore k Bnext Pt ≤ partitionScore k B Pt + 1 := by
                rw [partitionScore_eq_sub_sum, partitionScore_eq_sub_sum]
                have hsum_le : (∑ p ∈ Pt.1, partCodim k B p) ≤ 1 + ∑ p ∈ Pt.1, partCodim k Bnext p := by
                  rw [← Finset.insert_erase hp₀, Finset.sum_insert (Finset.notMem_erase p₀ Pt.1),
                    Finset.sum_insert (Finset.notMem_erase p₀ Pt.1)]
                  have hrest_eq : ∑ p ∈ Pt.1.erase p₀, partCodim k B p =
                      ∑ p ∈ Pt.1.erase p₀, partCodim k Bnext p := by
                    refine Finset.sum_congr rfl fun p hp => ?_
                    have hj₀_np : j₀ ∉ p := fun hm =>
                      Finset.disjoint_left.mp (Pt.2.2.1 p (Finset.mem_of_mem_erase hp) p₀ hp₀
                        (Finset.ne_of_mem_erase hp)) hm hj₀p₀
                    dsimp only [partCodim, Bnext]
                    rw [interFinset_update_eq_of_notMem B j₀ _ hj₀_np]
                  have hp₀_le : (interFinset Bnext p₀).card ≤ (interFinset B p₀).card + 1 :=
                    (Finset.card_le_card (interFinset_update_insert_subset B j₀ x p₀)).trans
                      (Finset.card_insert_le _ _)
                  simp only [partCodim] at hrest_eq ⊢; omega
                change (k : ℤ) - ∑ p ∈ Pt.1, partCodim k Bnext p ≤ (k : ℤ) - ∑ p ∈ Pt.1, partCodim k B p + 1
                omega
              have hB_lt := hno Pt hPt2
              omega
            · have hcard1 : Pt.1.card = 1 := by
                have hpos : 1 ≤ Pt.1.card := by
                  obtain ⟨p, hp, _⟩ := mem_part_exists_of_finPart Pt j₀
                  exact Finset.card_pos.mpr ⟨p, hp⟩
                omega
              have hPt_eq : Pt = indiscreteFinPart L := (finPart_card_eq_one_iff_indiscrete hposL Pt).mp hcard1
              rw [hPt_eq] at hPt
              simp only [indiscreteFinPart, hposL.ne', ↓reduceDIte, partitionScore,
                Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero, hC_eq] at hPt
              have hc_eq : C.card = d := hind_eq
              omega
          · have hsc := partitionScore_le_genericInterDim k Bnext (indiscreteFinPart L)
            simp only [indiscreteFinPart, hposL.ne', ↓reduceDIte, partitionScore,
              Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero, hC_eq] at hsc
            have hc_eq : C.card = d := hind_eq
            omega
        have hm'_lt : L * k - ∑ j : Fin L, (Bnext j).card < m := by
          have hsum_gt : ∑ j : Fin L, (B j).card < ∑ j : Fin L, (Bnext j).card := by
            refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
            · intro j _
              exact Finset.card_le_card (hBnext_sub j)
            · simp [Bnext, Finset.card_insert_of_notMem hx_not_j0]
          have hsum_le_Lk : ∑ j : Fin L, (Bnext j).card ≤ L * k := by
            calc ∑ j : Fin L, (Bnext j).card ≤ ∑ _ : Fin L, k :=
                  Finset.sum_le_sum fun j _ => hBnext_card j
              _ = L * k := by simp
          omega
        obtain ⟨B', hB'sub, hB'card, hB'dim, P, hP2, hPt⟩ := ih _ hm'_lt Bnext hBnext_card rfl
        exact ⟨B', fun j => (hBnext_sub j).trans (hB'sub j), hB'card, hB'dim.trans hBnext_dim, P, hP2, hPt⟩

/-- **Order-`L` GZP Partition-to-Weights Equivalence** (`BGM23` Lemma 2.8): for any `1 ≤ L`,
`k ≤ n`, and `A : Fin L → Finset (Fin n)` with `|A_j| ≤ k`, `IsOrderGZP L k n A` holds unconditionally:
there exist weights `δ : Fin L → ℕ` summing to `k - genericInterDim k A` with `IsWeightAdmissible k A δ`. -/
theorem exists_weights_of_genericInterDim :
    ∀ (L : ℕ), 1 ≤ L → ∀ (k n : ℕ), k ≤ n → ∀ A : Fin L → Finset (Fin n), (∀ j, (A j).card ≤ k) →
      ∃ δ : Fin L → ℕ, (∑ j : Fin L, δ j = k - genericInterDim k A) ∧ IsWeightAdmissible k A δ := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro hL1 k n hkn A hA
      by_cases hL2 : 2 ≤ L
      · obtain ⟨B, hAB, hB_card, hB_dim, P, hP2, hPt⟩ :=
          padded_to_tight_nontrivial hL2 hkn _ A hA rfl
        have hpart_weights : ∀ p ∈ P.1, ∃ δ_p : Fin L → ℕ, (∀ j ∉ p, δ_p j = 0) ∧
            (∑ j ∈ p, δ_p j = k - (interFinset B p).card) ∧
            (∀ q ⊆ p, q.Nonempty → (interFinset B q).card + ∑ j ∈ q, δ_p j ≤ k) := by
          intro p hp
          have hp_ne : p.Nonempty := P.2.1 p hp
          have hp_pos : 1 ≤ p.card := Finset.card_pos.mpr hp_ne
          have hp_lt_L : p.card < L := by
            have h1lt : 1 < (P.1.erase p).card + 1 := by rw [Finset.card_erase_add_one hp]; exact hP2
            obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (P.1.erase p).card)
            have hle := Finset.card_le_card (Finset.subset_univ (p ∪ r))
            have hr_pos := Finset.card_pos.mpr (P.2.1 r (Finset.mem_of_mem_erase hr))
            rw [Finset.card_union_of_disjoint (P.2.2.1 p hp r (Finset.mem_of_mem_erase hr)
              (Finset.ne_of_mem_erase hr).symm), Finset.card_univ, Fintype.card_fin] at hle
            omega
          let Cp := interFinset B p
          obtain ⟨j_p, hj_p⟩ := hp_ne
          have hCp_sub : ∀ j ∈ p, Cp ⊆ B j := fun j hj c hc => mem_interFinset.mp hc j hj
          have hCp_le_k : Cp.card ≤ k := (Finset.card_le_card (hCp_sub j_p hj_p)).trans (hB_card j_p)
          let kp := k - Cp.card; let np := n - Cp.card
          have hkp_np : kp ≤ np := Nat.sub_le_sub_right hkn Cp.card
          let eL : Fin p.card ≃ p := (Fintype.equivFinOfCardEq (Fintype.card_coe p)).symm
          let Vp := (Finset.univ : Finset (Fin n)) \ Cp
          have hVp_card : Vp.card = np := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          let en : Fin np ≃ Vp := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hVp_card])).symm
          have hinj_en : Function.Injective (fun c : Fin np => (en c).1) :=
            fun a b hab => en.injective (Subtype.ext hab)
          let D : Fin p.card → Finset (Fin np) := fun t => Finset.univ.filter fun c : Fin np => (en c).1 ∈ B (eL t).1
          have hD_card : ∀ t : Fin p.card, (D t).card ≤ kp := fun t => by
            let jt := (eL t).1; have hjt : jt ∈ p := (eL t).2
            have him : (D t).image (fun c => (en c).1) = B jt \ Cp := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, D, Finset.mem_sdiff, Vp]
              refine ⟨fun ⟨c, hc, hce⟩ => ⟨hce ▸ hc, hce ▸ (Finset.mem_sdiff.mp (en c).2).2⟩, fun ⟨hxB, hxCp⟩ => ?_⟩
              have hxV : x ∈ Vp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxCp⟩
              exact ⟨en.symm ⟨x, hxV⟩, by simpa using hxB, congrArg Subtype.val (en.apply_symm_apply ⟨x, hxV⟩)⟩
            have hcard_eq : (D t).card = (B jt \ Cp).card := by rw [← Finset.card_image_of_injective (D t) hinj_en, him]
            have hsub_sdiff := Finset.card_sdiff_add_card_inter (B jt) Cp
            rw [Finset.inter_eq_right.mpr (hCp_sub jt hjt)] at hsub_sdiff; have hBj := hB_card jt; omega
          have hD_dim0 : genericInterDim kp D = 0 := by
            have hscore_le0 : ∀ Qsub : FinPart p.card, partitionScore kp D Qsub ≤ 0 := fun Qsub => by
              let mapQ : Finset (Fin p.card) → Finset (Fin L) := fun q => q.image fun t => (eL t).1
              have hmap_inj : Function.Injective mapQ :=
                Finset.image_injective fun a b hab => eL.injective (Subtype.ext hab)
              let Qimg := Qsub.1.image mapQ; let Prest := P.1.erase p
              have hdisj_QR : Disjoint Qimg Prest := Finset.disjoint_left.mpr fun s hs1 hs2 => by
                rcases Finset.mem_image.mp hs1 with ⟨q, hq, rfl⟩; obtain ⟨t, ht⟩ := Qsub.2.1 q hq
                exact Finset.disjoint_left.mp (P.2.2.1 p hp _ (Finset.mem_of_mem_erase hs2)
                  (Finset.ne_of_mem_erase hs2).symm) (eL t).2 (Finset.mem_image_of_mem _ ht)
              let PQ : FinPart L := ⟨Qimg ∪ Prest, by
                refine ⟨fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ hne => ?_, ?_⟩
                · rcases Finset.mem_union.mp hs with hs1 | hs2
                  · rcases Finset.mem_image.mp hs1 with ⟨q, hq, rfl⟩; obtain ⟨t, ht⟩ := Qsub.2.1 q hq
                    exact ⟨(eL t).1, Finset.mem_image_of_mem _ ht⟩
                  · exact P.2.1 s (Finset.mem_of_mem_erase hs2)
                · rcases Finset.mem_union.mp hs₁ with h1 | h1 <;> rcases Finset.mem_union.mp hs₂ with h2 | h2
                  · rcases Finset.mem_image.mp h1 with ⟨q₁, hq₁, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨q₂, hq₂, rfl⟩
                    have hqne : q₁ ≠ q₂ := fun heq => hne (by rw [heq])
                    exact Finset.disjoint_left.mpr fun j hj₁ hj₂ => by
                      rcases Finset.mem_image.mp hj₁ with ⟨t₁, ht₁, rfl⟩
                      rcases Finset.mem_image.mp hj₂ with ⟨t₂, ht₂, heq_t⟩
                      exact Finset.disjoint_left.mp (Qsub.2.2.1 q₁ hq₁ q₂ hq₂ hqne) ht₁
                        ((eL.injective (Subtype.ext heq_t.symm)) ▸ ht₂)
                  · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                    exact Finset.disjoint_left.mpr fun j hj1 hj2 => by
                      rcases Finset.mem_image.mp hj1 with ⟨t, _, rfl⟩
                      exact Finset.disjoint_left.mp (P.2.2.1 p hp s₂ (Finset.mem_of_mem_erase h2)
                        (Finset.ne_of_mem_erase h2).symm) (eL t).2 hj2
                  · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
                    exact Finset.disjoint_left.mpr fun j hj1 hj2 => by
                      rcases Finset.mem_image.mp hj2 with ⟨t, _, rfl⟩
                      exact Finset.disjoint_left.mp (P.2.2.1 s₁ (Finset.mem_of_mem_erase h1) p hp
                        (Finset.ne_of_mem_erase h1)) hj1 (eL t).2
                  · exact P.2.2.1 s₁ (Finset.mem_of_mem_erase h1) s₂ (Finset.mem_of_mem_erase h2) hne
                · ext j; simp only [Finset.mem_biUnion, Finset.mem_union, id_eq, Finset.mem_univ, iff_true]
                  obtain ⟨r, hr, hjr⟩ := mem_part_exists_of_finPart P j
                  by_cases hrp : r = p
                  · subst hrp; obtain ⟨q, hq, htq⟩ := mem_part_exists_of_finPart Qsub (eL.symm ⟨j, hjr⟩)
                    exact ⟨mapQ q, Or.inl (Finset.mem_image_of_mem _ hq), Finset.mem_image.mpr
                      ⟨_, htq, congrArg Subtype.val (eL.apply_symm_apply ⟨j, hjr⟩)⟩⟩
                  · exact ⟨r, Or.inr (Finset.mem_erase.mpr ⟨hrp, hr⟩), hjr⟩⟩
              have hcodim_eq : ∀ q ∈ Qsub.1, partCodim kp D q = partCodim k B (mapQ q) := fun q _ => by
                have him_inter : (interFinset D q).image (fun c => (en c).1) = interFinset B (mapQ q) \ Cp := by
                  ext x; simp only [Finset.mem_image, Finset.mem_sdiff, mem_interFinset, Finset.mem_univ,
                    true_and, D, Finset.mem_filter, Vp]
                  refine ⟨fun ⟨c, hc, hce⟩ => ⟨fun j hj => ?_,
                      hce ▸ (Finset.mem_sdiff.mp (en c).2).2⟩, fun ⟨hxB, hxCp⟩ => ?_⟩
                  · rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩; exact hce ▸ hc t ht
                  · have hxV : x ∈ Vp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxCp⟩
                    exact ⟨en.symm ⟨x, hxV⟩, fun t ht => by
                      have hsub_eq : (en (en.symm ⟨x, hxV⟩)).1 = x :=
                        congrArg Subtype.val (en.apply_symm_apply ⟨x, hxV⟩)
                      rw [hsub_eq]; exact hxB _ (Finset.mem_image_of_mem _ ht),
                      congrArg Subtype.val (en.apply_symm_apply ⟨x, hxV⟩)⟩
                have hCp_sub_q : Cp ⊆ interFinset B (mapQ q) := interFinset_anti B fun j hj => by
                  rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩; exact (eL t).2
                have hcard_sdiff := Finset.card_sdiff_add_card_inter (interFinset B (mapQ q)) Cp
                rw [Finset.inter_eq_right.mpr hCp_sub_q, ← him_inter,
                  Finset.card_image_of_injective _ hinj_en] at hcard_sdiff
                simp only [partCodim, kp]; omega
              have hPQ_sum : ∑ r ∈ PQ.1, partCodim k B r =
                  (∑ q ∈ Qsub.1, partCodim k B (mapQ q)) + ∑ r ∈ Prest, partCodim k B r := by
                change ∑ r ∈ Qimg ∪ Prest, partCodim k B r = _
                rw [Finset.sum_union hdisj_QR, Finset.sum_image (fun a _ b _ h => hmap_inj h)]
              have hP_sum : ∑ r ∈ P.1, partCodim k B r = partCodim k B p + ∑ r ∈ Prest, partCodim k B r := by
                rw [← Finset.insert_erase hp, Finset.sum_insert (Finset.notMem_erase p P.1)]
              have hPQ_le := partitionScore_le_genericInterDim k B PQ
              change partitionScore k B P = (genericInterDim k B : ℤ) at hPt
              rw [partitionScore_eq_sub_sum] at hPt hPQ_le ⊢
              change (kp : ℤ) - ∑ q ∈ Qsub.1, partCodim kp D q ≤ 0
              rw [Finset.sum_congr rfl hcodim_eq]
              change (k : ℤ) - ∑ r ∈ PQ.1, partCodim k B r ≤ (genericInterDim k B : ℤ) at hPQ_le
              change (k : ℤ) - ∑ r ∈ P.1, partCodim k B r = (genericInterDim k B : ℤ) at hPt
              rw [hPQ_sum] at hPQ_le; rw [hP_sum] at hPt
              have hCp_eq : (kp : ℤ) = partCodim k B p := by
                have hCp_def : Cp = interFinset B p := rfl
                rw [hCp_def] at hCp_le_k; simp only [kp, partCodim, Cp]; omega
              omega
            obtain ⟨Q0, _⟩ := exists_tight_finPart_of_genericInterDim kp D; have := hscore_le0 Q0; omega
          obtain ⟨δ_sub, hδ_sum, hδ_adm⟩ := ih p.card hp_lt_L hp_pos kp np hkp_np D hD_card
          rw [hD_dim0, Nat.sub_zero] at hδ_sum
          let δ_p : Fin L → ℕ := fun j => if hj : j ∈ p then δ_sub (eL.symm ⟨j, hj⟩) else 0
          have hδ_supp : ∀ j ∉ p, δ_p j = 0 := fun j hj => by simp [δ_p, hj]
          have heq_sub_sum : ∀ q ⊆ p, ∑ j ∈ q, δ_p j =
              ∑ t ∈ Finset.univ.filter (fun t : Fin p.card => (eL t).1 ∈ q), δ_sub t := by
            intro q hqp
            let q' : Finset (Fin p.card) := Finset.univ.filter fun t : Fin p.card => (eL t).1 ∈ q
            have him_q : q'.image (fun t => (eL t).1) = q := by
              ext j
              simp only [q', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨t, ht, rfl⟩; exact ht
              · intro hj
                have hjp := hqp hj
                refine ⟨eL.symm ⟨j, hjp⟩, ?_, ?_⟩
                · simpa [eL.apply_symm_apply] using hj
                · exact congrArg Subtype.val (eL.apply_symm_apply ⟨j, hjp⟩)
            have hinj_eL : Function.Injective (fun t : Fin p.card => (eL t).1) := fun a b hab =>
              eL.injective (Subtype.ext hab)
            calc ∑ j ∈ q, δ_p j
                = ∑ t ∈ q', δ_p (eL t).1 := by rw [← him_q, Finset.sum_image (fun a _ b _ h => hinj_eL h)]
              _ = ∑ t ∈ q', δ_sub t := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    simp [δ_p, eL.symm_apply_apply]
          have hδ_p_sum : ∑ j ∈ p, δ_p j = k - Cp.card := by
            rw [heq_sub_sum p Finset.Subset.rfl]
            have huniv : Finset.univ.filter (fun t : Fin p.card => (eL t).1 ∈ p) = Finset.univ := by ext t; simp
            rw [huniv, hδ_sum]
          have hδ_p_q : ∀ q ⊆ p, q.Nonempty → (interFinset B q).card + ∑ j ∈ q, δ_p j ≤ k := by
            intro q hqp hqne
            let q' : Finset (Fin p.card) := Finset.univ.filter fun t : Fin p.card => (eL t).1 ∈ q
            have hq'ne : q'.Nonempty := by
              obtain ⟨j, hj⟩ := hqne
              refine ⟨eL.symm ⟨j, hqp hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              simpa [eL.apply_symm_apply] using hj
            have hadm := hδ_adm.2 q' hq'ne
            have him_inter : (interFinset D q').image (fun c => (en c).1) = interFinset B q \ Cp := by
              ext x
              simp only [q', Finset.mem_image, Finset.mem_sdiff, mem_interFinset,
                Finset.mem_univ, true_and, D, Finset.mem_filter, Vp]
              constructor
              · rintro ⟨c, hc, rfl⟩
                refine ⟨fun j hj => ?_, (Finset.mem_sdiff.mp (en c).2).2⟩
                have hjp := hqp hj
                have ht : (eL (eL.symm ⟨j, hjp⟩)).1 ∈ q := by simpa [eL.apply_symm_apply] using hj
                have h1 := hc (eL.symm ⟨j, hjp⟩) ht
                have hsub : (eL (eL.symm ⟨j, hjp⟩)).1 = j := congrArg Subtype.val (eL.apply_symm_apply ⟨j, hjp⟩)
                rwa [hsub] at h1
              · rintro ⟨hxB, hxCp⟩
                have hxV : x ∈ Vp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxCp⟩
                refine ⟨en.symm ⟨x, hxV⟩, fun t ht => ?_, ?_⟩
                · have hsub_eq : (en (en.symm ⟨x, hxV⟩)).1 = x :=
                    congrArg Subtype.val (en.apply_symm_apply ⟨x, hxV⟩)
                  rw [hsub_eq]; exact hxB _ ht
                · exact congrArg Subtype.val (en.apply_symm_apply ⟨x, hxV⟩)
            have hinj_en : Function.Injective (fun c : Fin np => (en c).1) := fun a b hab =>
              en.injective (Subtype.ext hab)
            have hCp_sub_q : Cp ⊆ interFinset B q := interFinset_anti B hqp
            have hcard_sdiff := Finset.card_sdiff_add_card_inter (interFinset B q) Cp
            rw [Finset.inter_eq_right.mpr hCp_sub_q, ← him_inter,
              Finset.card_image_of_injective _ hinj_en] at hcard_sdiff
            have hcp_le_q : Cp.card ≤ (interFinset B q).card := Finset.card_le_card hCp_sub_q
            have hq'_def : (Finset.univ.filter fun t : Fin p.card => (eL t).1 ∈ q) = q' := rfl
            have hq_eq : ∑ j ∈ q, δ_p j = ∑ t ∈ q', δ_sub t := by rw [heq_sub_sum q hqp, hq'_def]
            rw [hq_eq]
            omega
          exact ⟨δ_p, hδ_supp, hδ_p_sum, hδ_p_q⟩
        choose δ_p hδ_supp hδ_p_sum hδ_p_q using hpart_weights
        let δ : Fin L → ℕ := fun j => ∑ p : P.1, δ_p p.1 p.2 j
        have hδ_on_part : ∀ (p : Finset (Fin L)) (hp : p ∈ P.1) (q : Finset (Fin L)),
            q ⊆ p → ∑ j ∈ q, δ j = ∑ j ∈ q, δ_p p hp j := by
          intro p hp q hqp
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only [δ]
          rw [Finset.sum_eq_single (⟨p, hp⟩ : P.1)]
          · intro r _ hne
            have hjr : j ∉ r.1 := fun hm =>
              Finset.disjoint_left.mp (P.2.2.1 r.1 r.2 p hp (fun h => hne (Subtype.ext h))) hm (hqp hj)
            exact hδ_supp r.1 r.2 j hjr
          · intro hnot; exact absurd (Finset.mem_univ (⟨p, hp⟩ : P.1)) hnot
        have hδ_total : ∑ j : Fin L, δ j = k - genericInterDim k B := by
          have hPsum : ∑ j : Fin L, δ j = ∑ p : P.1, ∑ j ∈ p.1, δ j := by
            calc ∑ j : Fin L, δ j
                = ∑ j ∈ P.1.biUnion id, δ j := by rw [P.2.2.2]
              _ = ∑ p ∈ P.1, ∑ j ∈ p, δ j := Finset.sum_biUnion (fun p hp q hq hne => P.2.2.1 p hp q hq hne)
              _ = ∑ p : P.1, ∑ j ∈ p.1, δ j := (Finset.sum_coe_sort P.1 _).symm
          have hPeq : ∑ p : P.1, ∑ j ∈ p.1, δ j = ∑ p : P.1, (k - (interFinset B p.1).card) :=
            Finset.sum_congr rfl fun p _ => by rw [hδ_on_part p.1 p.2 p.1 Finset.Subset.rfl, hδ_p_sum p.1 p.2]
          have hP_int : (∑ j : Fin L, (δ j : ℤ)) = ∑ p ∈ P.1, partCodim k B p := by
            have hz := congrArg (fun m : ℕ => (m : ℤ)) (hPsum.trans hPeq)
            simp only [Nat.cast_sum] at hz
            rw [hz, Finset.sum_coe_sort P.1 (fun p => ((k - (interFinset B p).card : ℕ) : ℤ))]
            refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨j, hj⟩ := P.2.1 p hp
            have hle : (interFinset B p).card ≤ k :=
              (Finset.card_le_card (interFinset_anti B (Finset.singleton_subset_iff.mpr hj))).trans
                (by rw [interFinset_singleton]; exact hB_card j)
            simp only [partCodim]
            omega
          change partitionScore k B P = (genericInterDim k B : ℤ) at hPt
          rw [partitionScore_eq_sub_sum] at hPt
          have hkd := genericInterDim_le_k_of_card_le k hB_card
          have hsum_z : (∑ j : Fin L, (δ j : ℤ)) = (k : ℤ) - (genericInterDim k B : ℤ) := by
            change (k : ℤ) - ∑ p ∈ P.1, partCodim k B p = (genericInterDim k B : ℤ) at hPt
            omega
          have hsum_n : ((∑ j : Fin L, δ j : ℕ) : ℤ) = ((k - genericInterDim k B : ℕ) : ℤ) := by
            rw [Nat.cast_sum, hsum_z, Nat.cast_sub hkd]
          exact Nat.cast_injective hsum_n
        have hδ_bad : ∀ I : Finset (Fin L), I.Nonempty → (interFinset B I).card + ∑ j ∈ I, δ j ≤ k := fun I hI => by
          let S := P.1.filter fun p => (p ∩ I).Nonempty
          let rest := P.1 \ S; let U := S.biUnion id
          have hS_ne : S.Nonempty := by
            obtain ⟨j, hj⟩ := hI; obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
            exact ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨j, Finset.mem_inter.mpr ⟨hjp, hj⟩⟩⟩⟩
          have hU_ne : U.Nonempty := by
            obtain ⟨p, hp⟩ := hS_ne; obtain ⟨j, hj⟩ := P.2.1 p (Finset.mem_filter.mp hp).1
            exact ⟨j, Finset.mem_biUnion.mpr ⟨p, hp, hj⟩⟩
          have hI_sub_U : I ⊆ U := fun j hj => by
            obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
            exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨j, Finset.mem_inter.mpr ⟨hjp, hj⟩⟩⟩, hjp⟩
          let partsM := insert U rest
          have hpartsM_part : (∀ r ∈ partsM, r.Nonempty) ∧ (∀ r₁ ∈ partsM, ∀ r₂ ∈ partsM, r₁ ≠ r₂ → Disjoint r₁ r₂) ∧
              partsM.biUnion id = Finset.univ := by
            refine ⟨fun r hr => (Finset.mem_insert.mp hr).elim (fun h => h ▸ hU_ne)
              fun h => P.2.1 r (Finset.mem_sdiff.mp h).1, fun r₁ hr₁ r₂ hr₂ hne => ?_, ?_⟩
            · rcases Finset.mem_insert.mp hr₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hr₂ with rfl | h2
              · exact absurd rfl hne
              · exact Finset.disjoint_left.mpr fun j hj1 hj2 => by
                  rcases Finset.mem_biUnion.mp hj1 with ⟨p, hpS, hjp⟩
                  have hpne : p ≠ r₂ := fun heq => (Finset.mem_sdiff.mp h2).2 (heq ▸ hpS)
                  exact Finset.disjoint_left.mp
                    (P.2.2.1 p (Finset.mem_filter.mp hpS).1 r₂ (Finset.mem_sdiff.mp h2).1 hpne) hjp hj2
              · exact Finset.disjoint_left.mpr fun j hj1 hj2 => by
                  rcases Finset.mem_biUnion.mp hj2 with ⟨p, hpS, hjp⟩
                  have hpne : r₁ ≠ p := fun heq => (Finset.mem_sdiff.mp h1).2 (heq ▸ hpS)
                  exact Finset.disjoint_left.mp
                    (P.2.2.1 r₁ (Finset.mem_sdiff.mp h1).1 p (Finset.mem_filter.mp hpS).1 hpne) hj1 hjp
              · exact P.2.2.1 r₁ (Finset.mem_sdiff.mp h1).1 r₂ (Finset.mem_sdiff.mp h2).1 hne
            · ext j; simp only [partsM, Finset.mem_biUnion, Finset.mem_insert, id_eq, Finset.mem_univ, iff_true]
              obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
              by_cases hpS : p ∈ S
              · exact ⟨U, Or.inl rfl, Finset.mem_biUnion.mpr ⟨p, hpS, hjp⟩⟩
              · exact ⟨p, Or.inr (Finset.mem_sdiff.mpr ⟨hp, hpS⟩), hjp⟩
          let PM : FinPart L := ⟨partsM, hpartsM_part⟩
          have hPM_le := partitionScore_le_genericInterDim k B PM
          change partitionScore k B P = (genericInterDim k B : ℤ) at hPt
          rw [partitionScore_eq_sub_sum] at hPt hPM_le
          have hU_not_rest : U ∉ rest := fun hre => by
            obtain ⟨j, hj⟩ := hU_ne; rcases Finset.mem_biUnion.mp hj with ⟨p, hpS, hjp⟩
            exact (Finset.mem_sdiff.mp hre).2 ((eq_part_of_mem_finPart P (Finset.mem_filter.mp hpS).1
              (Finset.mem_sdiff.mp hre).1 hjp hj) ▸ hpS)
          have hPM_sum : ∑ r ∈ PM.1, partCodim k B r = partCodim k B U + ∑ r ∈ rest, partCodim k B r := by
            change ∑ r ∈ insert U rest, partCodim k B r = _; exact Finset.sum_insert hU_not_rest
          have hP_split : ∑ r ∈ P.1, partCodim k B r = (∑ p ∈ S, partCodim k B p) + ∑ r ∈ rest, partCodim k B r := by
            have hu : S ∪ rest = P.1 := by
              ext p; simp only [S, rest, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
            rw [← hu, Finset.sum_union disjoint_sdiff_self_right]
          have hS_le_U : ∑ p ∈ S, partCodim k B p ≤ partCodim k B U := by
            change (k : ℤ) - ∑ r ∈ PM.1, partCodim k B r ≤ (genericInterDim k B : ℤ) at hPM_le
            change (k : ℤ) - ∑ r ∈ P.1, partCodim k B r = (genericInterDim k B : ℤ) at hPt
            rw [hPM_sum] at hPM_le; rw [hP_split] at hPt; omega
          have hunc := uncross_hit_subset k B P I S (Finset.filter_subset _ _)
          rw [Finset.union_eq_left.mpr hI_sub_U] at hunc
          have hI_sum_eq : ∑ j ∈ I, (δ j : ℤ) = ∑ p ∈ S, ∑ j ∈ p ∩ I, (δ j : ℤ) := by
            have him_I : (S.biUnion fun p => p ∩ I) = I := by
              ext j; simp only [Finset.mem_biUnion, Finset.mem_inter, S, Finset.mem_filter]
              refine ⟨fun ⟨_, _, _, hjI⟩ => hjI, fun hjI => ?_⟩
              obtain ⟨p, hp, hjp⟩ := mem_part_exists_of_finPart P j
              exact ⟨p, ⟨hp, ⟨j, Finset.mem_inter.mpr ⟨hjp, hjI⟩⟩⟩, hjp, hjI⟩
            have hdisj_I : (S : Set (Finset (Fin L))).PairwiseDisjoint (fun p => p ∩ I) := fun p₁ hp₁ p₂ hp₂ hne =>
              Finset.disjoint_left.mpr fun j hj1 hj2 => Finset.disjoint_left.mp
                (P.2.2.1 p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 hne)
                (Finset.mem_inter.mp hj1).1 (Finset.mem_inter.mp hj2).1
            conv_lhs => rw [← him_I]; rw [Finset.sum_biUnion hdisj_I]
          have hS_wt_le : ∑ p ∈ S, ∑ j ∈ p ∩ I, (δ j : ℤ) ≤ ∑ p ∈ S, partCodim k B (p ∩ I) :=
            Finset.sum_le_sum fun p hp => by
              have hq' : (interFinset B (p ∩ I)).card + ∑ j ∈ p ∩ I, δ j ≤ k :=
                (hδ_on_part p (Finset.mem_filter.mp hp).1 (p ∩ I) Finset.inter_subset_left) ▸
                  hδ_p_q p (Finset.mem_filter.mp hp).1 (p ∩ I) Finset.inter_subset_left (Finset.mem_filter.mp hp).2
              have hq'_z : ((interFinset B (p ∩ I)).card : ℤ) + ∑ j ∈ p ∩ I, (δ j : ℤ) ≤ k := by exact_mod_cast hq'
              simp only [partCodim]; omega
          have hsum_inter_val : (∑ p ∈ S, ∑ j ∈ p ∩ I, (δ j : ℤ)) ≤ partCodim k B I := hS_wt_le.trans (by omega)
          rw [← hI_sum_eq] at hsum_inter_val
          have hsum_I_z : ((∑ j ∈ I, δ j : ℕ) : ℤ) = ∑ j ∈ I, (δ j : ℤ) := Nat.cast_sum I δ
          simp only [partCodim] at hsum_inter_val; omega
        refine ⟨δ, ?_, ?_, fun I hI => ?_⟩
        · rw [hδ_total, hB_dim]
        · have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL1⟩, Finset.mem_univ _⟩
          have hbd := hδ_bad Finset.univ hne
          omega
        · have hsub_ab : interFinset A I ⊆ interFinset B I := fun c hc =>
            mem_interFinset.mpr fun j hj => hAB j (mem_interFinset.mp hc j hj)
          have hsub := Finset.card_le_card hsub_ab
          have hbd := hδ_bad I hI
          omega
      · have hL_eq1 : L = 1 := by omega
        subst hL_eq1
        let δ : Fin 1 → ℕ := fun _ => k - (A 0).card
        have hdim_eq : genericInterDim k A = (A 0).card := by
          apply le_antisymm
          · obtain ⟨P, hP⟩ := exists_tight_finPart_of_genericInterDim k A
            have h1 : P.1.card = 1 := by
              have hle := finPart_card_le P
              have hpos : 1 ≤ P.1.card := by
                obtain ⟨p, hp, _⟩ := mem_part_exists_of_finPart P 0
                exact Finset.card_pos.mpr ⟨p, hp⟩
              omega
            have hPeq := (finPart_card_eq_one_iff_indiscrete Nat.one_pos P).mp h1
            rw [hPeq] at hP
            simp only [indiscreteFinPart, Nat.one_ne_zero, ↓reduceDIte, partitionScore,
              Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero] at hP
            have h0 : interFinset A Finset.univ = A 0 := by ext x; simp
            rw [h0] at hP
            omega
          · have hsc := partitionScore_le_genericInterDim k A (discreteFinPart 1)
            have hdisc : partitionScore k A (discreteFinPart 1) = ((A 0).card : ℤ) := by
              simp [partitionScore, discreteFinPart, interFinset_singleton]
            rw [hdisc] at hsc
            omega
        refine ⟨δ, ?_, ?_, fun I hI => ?_⟩
        · simp [δ, hdim_eq]
        · simp [δ]
        · obtain ⟨j, hj⟩ := hI
          have hj0 : j = 0 := Fin.ext (by omega)
          subst hj0
          have hIeq : I = {0} := by ext x; simp [Fin.eq_zero x, hj]
          rw [hIeq, interFinset_singleton, Finset.sum_singleton]
          have h0 := hA 0
          simp only [δ]
          omega

/-- Partition-to-weights characterization (`BGM23` Lemma 2.8): every `(k, A)` with `|A_j| ≤ k ≤ n`
satisfies `IsOrderGZP L k n A`. -/
theorem orderGZP_iff_genericInterDim_le {L k n : ℕ} (hL : 1 ≤ L) (hkn : k ≤ n)
    (A : Fin L → Finset (Fin n)) (hA : ∀ j, (A j).card ≤ k) :
    IsOrderGZP L k n A := ⟨hA, exists_weights_of_genericInterDim L hL k n hkn A hA⟩

end TightPartitionsAndGZP

/-! ## Section 3: `MDS(L) ⇔ GZP(L)` Equivalence, Null-Intersection Reduction, and Vandermonde `MDS(L)` -/

section GZPEquivMDSOrder

/-- Prefix sum `∑_{i < m} δ i` defining contiguous row blocks inside `Fin k`. -/
def prefixWeight {L : ℕ} (δ : Fin L → ℕ) (m : ℕ) : ℕ := ∑ i : Fin L, if i.1 < m then δ i else 0

private theorem prefixWeight_zero {L : ℕ} (δ : Fin L → ℕ) : prefixWeight δ 0 = 0 := by simp [prefixWeight]

private theorem prefixWeight_succ {L : ℕ} (δ : Fin L → ℕ) {j : ℕ} (hj : j < L) :
    prefixWeight δ (j + 1) = prefixWeight δ j + δ ⟨j, hj⟩ := by
  simp only [prefixWeight]
  have hsplit : ∀ i : Fin L, (if i.1 < j + 1 then δ i else 0) =
      (if i.1 < j then δ i else 0) + (if i = ⟨j, hj⟩ then δ i else 0) := fun i => by
    by_cases h1 : i.1 < j
    · have hne : i ≠ ⟨j, hj⟩ := fun h => by subst h; exact Nat.lt_irrefl _ h1
      have h2 : i.1 < j + 1 := Nat.lt_succ_of_lt h1
      simp [h1, h2, hne]
    · by_cases h2 : i = ⟨j, hj⟩
      · subst h2; simp
      · have hne : i.1 ≠ j := fun h => h2 (Fin.ext h)
        have h3 : ¬ i.1 < j + 1 := by omega
        simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

private theorem prefixWeight_mono {L : ℕ} (δ : Fin L → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    prefixWeight δ m₁ ≤ prefixWeight δ m₂ := Finset.sum_le_sum fun i _ => by split_ifs <;> omega

private theorem prefixWeight_eq_sum {L : ℕ} (δ : Fin L → ℕ) :
    prefixWeight δ L = ∑ i : Fin L, δ i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

private def rowGroupLoop {L : ℕ} (δ : Fin L → ℕ) (r : ℕ) : (m : ℕ) → m ≤ L → Option (Fin L)
  | 0, _ => none
  | m + 1, hm =>
      if prefixWeight δ m ≤ r ∧ r < prefixWeight δ (m + 1) then some ⟨m, hm⟩
      else rowGroupLoop δ r m (Nat.le_of_lt hm)

private theorem rowGroupLoop_eq_some {L : ℕ} (δ : Fin L → ℕ) (r : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ L) (j : Fin L), rowGroupLoop δ r m hm = some j ↔
        j.1 < m ∧ prefixWeight δ j.1 ≤ r ∧ r < prefixWeight δ (j.1 + 1)
  | 0, _, j => by simp [rowGroupLoop]
  | m + 1, hm, j => by
      simp only [rowGroupLoop]
      split_ifs with hcond
      · constructor
        · intro heq
          have hj : (⟨m, hm⟩ : Fin L) = j := Option.some.inj heq
          subst hj
          exact ⟨Nat.lt_succ_self m, hcond⟩
        · rintro ⟨hjlt, hb⟩
          by_cases hjm : j.1 = m
          · exact congrArg some (Fin.ext hjm.symm)
          · have hle : prefixWeight δ (j.1 + 1) ≤ prefixWeight δ m :=
              prefixWeight_mono δ (by omega)
            omega
      · rw [rowGroupLoop_eq_some δ r m (Nat.le_of_lt hm) j]
        constructor
        · rintro ⟨hjlt, hb⟩; exact ⟨Nat.lt_succ_of_lt hjlt, hb⟩
        · rintro ⟨hjlt, hb⟩
          refine ⟨?_, hb⟩
          by_contra hge
          have hjm : j.1 = m := by omega
          exact hcond (hjm ▸ hb)

/-- Assigns row `r : Fin k` to block `some j` if `prefixWeight δ j ≤ r < prefixWeight δ (j + 1)`,
or `none` if `r ≥ ∑ j, δ j`. -/
def rowGroup {L k : ℕ} (δ : Fin L → ℕ) (r : Fin k) : Option (Fin L) := rowGroupLoop δ r.1 L le_rfl

private theorem rowGroup_eq_some_iff {L k : ℕ} (δ : Fin L → ℕ) (r : Fin k) (j : Fin L) :
    rowGroup δ r = some j ↔ prefixWeight δ j.1 ≤ r.1 ∧ r.1 < prefixWeight δ (j.1 + 1) := by
  rw [rowGroup, rowGroupLoop_eq_some]
  exact ⟨fun h => h.2, fun h => ⟨j.isLt, h⟩⟩

private theorem rowGroup_isSome_of_lt_sum {L k : ℕ} (δ : Fin L → ℕ) (r : Fin k) (hr : r.1 < ∑ j : Fin L, δ j) :
    ∃ j : Fin L, rowGroup δ r = some j := by
  suffices haux : ∀ m ≤ L, r.1 < prefixWeight δ m →
      ∃ j : Fin L, j.1 < m ∧ prefixWeight δ j.1 ≤ r.1 ∧ r.1 < prefixWeight δ (j.1 + 1) by
    obtain ⟨j, _, hj⟩ := haux L le_rfl (by rw [prefixWeight_eq_sum]; exact hr)
    exact ⟨j, (rowGroup_eq_some_iff δ r j).mpr hj⟩
  intro m hm hlt
  induction m with
  | zero => simp [prefixWeight_zero] at hlt
  | succ m ih =>
      have hm_lt : m < L := hm
      by_cases hle : r.1 < prefixWeight δ m
      · obtain ⟨j, hj_lt, hj⟩ := ih (Nat.le_of_lt hm_lt) hle
        exact ⟨j, Nat.lt_succ_of_lt hj_lt, hj⟩
      · refine ⟨⟨m, hm_lt⟩, Nat.lt_succ_self m, by dsimp; omega, ?_⟩
        simpa [prefixWeight_succ δ hm_lt] using hlt

private theorem card_rowGroup_eq_some_le {L k : ℕ} (δ : Fin L → ℕ) (j : Fin L) :
    (Finset.univ.filter fun r : Fin k => rowGroup δ r = some j).card ≤ δ j := by
  let S := Finset.univ.filter fun r : Fin k => rowGroup δ r = some j
  let T := Finset.Ico (prefixWeight δ j.1) (prefixWeight δ (j.1 + 1))
  have hsub : S.image Fin.val ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have h := (rowGroup_eq_some_iff δ r j).mp (Finset.mem_filter.mp hr).2
    exact Finset.mem_Ico.mpr h
  have hle : S.card ≤ T.card :=
    (Finset.card_image_of_injective S Fin.val_injective).symm.le.trans (Finset.card_le_card hsub)
  have hT : T.card = δ j := by
    simp only [T, Nat.card_Ico, prefixWeight_succ δ j.isLt, Fin.eta]
    omega
  exact hle.trans_eq hT

/-- Zero pattern induced by weights `δ`: rows in block `j` vanish on `A j`; excess rows vanish on `∅`. -/
def weightZeroPattern {L k n : ℕ} (A : Fin L → Finset (Fin n)) (δ : Fin L → ℕ) : ZeroPattern k n :=
  fun r => match rowGroup δ r with
    | some j => A j
    | none => ∅

/-- Weight-admissible `(A, δ)` produces a Hall-admissible `weightZeroPattern A δ`. -/
theorem isHallAdmissible_weightZeroPattern {L k n : ℕ} {A : Fin L → Finset (Fin n)}
    {δ : Fin L → ℕ} (hδ : IsWeightAdmissible k A δ) :
    IsHallAdmissible (k := k) (weightZeroPattern A δ) := by
  classical
  intro I hI
  by_cases hnone : ∃ r ∈ I, rowGroup δ r = none
  · obtain ⟨r, hrI, hrn⟩ := hnone
    have hsub : commonZeros (weightZeroPattern A δ) I ⊆ weightZeroPattern A δ r := fun c hc =>
      mem_commonZeros.mp hc r hrI
    have hemp : weightZeroPattern A δ r = ∅ := by simp [weightZeroPattern, hrn]
    rw [hemp] at hsub
    have h0 : (commonZeros (weightZeroPattern A δ) I).card = 0 := by
      rw [Finset.subset_empty.mp hsub, Finset.card_empty]
    have hIk : I.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ I
    omega
  · push Not at hnone
    let J := (Finset.univ : Finset (Fin L)).filter fun j => ∃ r ∈ I, rowGroup δ r = some j
    have hJ : J.Nonempty := by
      obtain ⟨r, hrI⟩ := hI
      cases hrg : rowGroup δ r with
      | none => exact absurd hrg (hnone r hrI)
      | some j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨r, hrI, hrg⟩⟩⟩
    have hI_sub : I ⊆ J.biUnion fun j => Finset.univ.filter fun r : Fin k => rowGroup δ r = some j := by
      intro r hrI
      cases hrg : rowGroup δ r with
      | none => exact absurd hrg (hnone r hrI)
      | some j =>
          exact Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨r, hrI, hrg⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrg⟩⟩
    have hI_card : I.card ≤ ∑ j ∈ J, δ j := by
      calc I.card ≤ (J.biUnion fun j => Finset.univ.filter fun r : Fin k => rowGroup δ r = some j).card :=
              Finset.card_le_card hI_sub
        _ ≤ ∑ j ∈ J, (Finset.univ.filter fun r : Fin k => rowGroup δ r = some j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ J, δ j := Finset.sum_le_sum fun j _ => card_rowGroup_eq_some_le δ j
    have hcom_sub : commonZeros (weightZeroPattern A δ) I ⊆ interFinset A J := by
      intro c hc
      rw [mem_interFinset]
      intro j hj
      obtain ⟨r, hrI, hrg⟩ := (Finset.mem_filter.mp hj).2
      have hcr := mem_commonZeros.mp hc r hrI
      simpa [weightZeroPattern, hrg] using hcr
    have hcom_le := Finset.card_le_card hcom_sub
    have hadm := hδ.2 J hJ
    omega

/-- **Order-`L` Generic Zero Pattern realizability (`GZP(L)`):** `k ≤ n`, `G` is MDS, and for every
weight-admissible `(A, δ)` there exists an invertible `M` such that `M * G` realizes
`weightZeroPattern A δ`. -/
def IsGZP {F : Type*} [Field F] (L : ℕ) {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Prop := k ≤ n ∧ IsMDSMatrix G ∧
    ∀ (A : Fin L → Finset (Fin n)) (δ : Fin L → ℕ), IsWeightAdmissible k A δ → ∃ M : Matrix (Fin k) (Fin k) F,
        M.det ≠ 0 ∧ RealizesZeroPattern (M * G) (weightZeroPattern A δ)

/-- Direct direction `GZP(L) ⇒ MDS(L)`: weight-admissible zero patterns enforce generic intersections. -/
theorem isGZP_implies_isMDSOrder {F : Type*} [Field F] {L k n : ℕ} (hL : 1 ≤ L)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsGZP L G) :
    IsMDSOrder L G := by
  classical
  refine ⟨hG.1, hG.2.1, fun A hA => ?_⟩
  obtain ⟨δ, hδ_sum, hδ_adm⟩ := exists_weights_of_genericInterDim L hL k n hG.1 A hA
  obtain ⟨M, hM, hReal⟩ := hG.2.2 A δ hδ_adm
  rw [← finrank_iInf_colSpan_mul_left hM G A]
  let m := ∑ j : Fin L, δ j
  let W : Submodule F (Fin k → F) := ⨅ j : Fin L, colSpan (M * G) (A j)
  have hzero_rows : ∀ w ∈ W, ∀ r : Fin k, r.1 < m → w r = 0 := by
    intro w hw r hr
    obtain ⟨j, hrg⟩ := rowGroup_isSome_of_lt_sum δ r hr
    have hwj : w ∈ colSpan (M * G) (A j) := (Submodule.mem_iInf _).mp hw j
    rw [colSpan, Submodule.mem_span_range_iff_exists_fun] at hwj
    obtain ⟨c, hc⟩ := hwj
    have hval := congrFun hc r
    rw [← hval, Finset.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hz : (M * G) r t.1 = 0 := hReal r t.1 (by simp [weightZeroPattern, hrg, t.2])
    simp [colVec, hz]
  let d := genericInterDim k A
  have hm_le : m ≤ k := hδ_adm.1
  have hd_eq : k - m = d := by
    have := genericInterDim_le_k_of_card_le k hA
    omega
  let tail : W →ₗ[F] (Fin (k - m) → F) :=
    { toFun := fun w t => w.1 ⟨m + t.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker tail = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    ext i
    by_cases him : i.1 < m
    · exact hzero_rows w.1 w.2 i him
    · have ht : i.1 - m < k - m := by omega
      have heq : (⟨m + (i.1 - m), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      have h0 := congrFun (LinearMap.mem_ker.mp hw) ⟨i.1 - m, ht⟩
      simpa [tail, heq] using h0
  have hrank := LinearMap.finrank_range_add_finrank_ker tail
  rw [hker, finrank_bot, add_zero] at hrank
  have hle := Submodule.finrank_le (LinearMap.range tail)
  simp only [Module.finrank_fin_fun, hd_eq] at hle
  change Module.finrank F ↥W ≤ d
  omega

private noncomputable def dotDualEquiv (F : Type*) [Field F] (k : ℕ) :
    (Fin k → F) ≃ₗ[F] Module.Dual F (Fin k → F) where
  toFun u :=
    { toFun := fun w => u ⬝ᵥ w
      map_add' := fun w₁ w₂ => dotProduct_add u w₁ w₂
      map_smul' := fun a w => dotProduct_smul a u w }
  map_add' u₁ u₂ := by apply LinearMap.ext; intro w; simp [add_dotProduct]
  map_smul' a u := by apply LinearMap.ext; intro w; simp [smul_dotProduct]
  invFun φ i := by classical exact φ (Pi.single i 1)
  left_inv u := by
    classical
    ext i
    simp [dotProduct, Pi.single_apply]
  right_inv φ := by
    classical
    apply LinearMap.ext
    intro w
    have hw : w = ∑ i : Fin k, w i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private noncomputable def submoduleFinBasis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) [Module.Finite F W] {m : ℕ} (hm : Module.finrank F W = m) :
    Module.Basis (Fin m) F W := letI : Module.Free F ↥W := Module.Free.of_divisionRing F ↥W
  (Module.finBasis F ↥W).reindex (finCongr hm)

/-- Converse direction `MDS(L) ⇒ GZP(L)` via dual annihilator bases on tight weights. -/
theorem isMDSOrder_implies_isGZP {F : Type*} [Field F] {L k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSOrder L G) :
    IsGZP L G := by
  classical
  refine ⟨hG.1, hG.2.1, fun A δ hδ => ?_⟩
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨1, by simp, fun r j hj => ?_⟩
    have hnone : rowGroup δ r = none := by simp only [rowGroup, rowGroupLoop]
    rw [weightZeroPattern, hnone] at hj
    exact nomatch hj
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  obtain ⟨A', hAA', hA'card, hA'adm⟩ := gzp_pad_to_tight_weights hG.1 hδ
  let m := ∑ j : Fin L, δ j
  have hm_le : m ≤ k := hA'adm.1
  let d := k - m
  have hdim_le : genericInterDim k A' ≤ d :=
    genericInterDim_le_of_weights hA'adm (show ∑ j, δ j = k - d by omega) (Nat.sub_le k m)
  let W : Fin L → Submodule F (Fin k → F) := fun j => colSpan G (A' j)
  let U : Submodule F (Fin k → F) := ⨅ j : Fin L, W j
  have hU_le : Module.finrank F U ≤ d := by
    refine (hG.2.2 A' fun j => by rw [hA'card j]; omega).trans hdim_le
  let Φ : Submodule F (Module.Dual F (Fin k → F)) := ⨆ j : Fin L, (W j).dualAnnihilator
  have hΦ_co : Φ.dualCoannihilator = U := by
    simp only [Φ, U, Submodule.dualCoannihilator_iSup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
  have hΦ_rank : Module.finrank F Φ = k - Module.finrank F U := by
    have hadd := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
    rw [hΦ_co, Module.finrank_fin_fun] at hadd
    omega
  have hWj_rank : ∀ j : Fin L, Module.finrank F (W j).dualAnnihilator = δ j := fun j => by
    have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq (W j)
    have hW := finrank_colSpan_eq_card_of_isMDSMatrix hG.1 hG.2.1 (by rw [hA'card j]; omega)
    have hdj : δ j ≤ k := (Finset.single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hm_le
    rw [hW, hA'card j, Module.finrank_fin_fun] at hadd
    omega
  let b : ∀ j : Fin L, Module.Basis (Fin (δ j)) F (↥(W j).dualAnnihilator) := fun j =>
    submoduleFinBasis ((W j).dualAnnihilator) (hWj_rank j)
  let rowsΦ : Fin m → Module.Dual F (Fin k → F) := fun t =>
    match hrg : rowGroup δ (⟨t.1, lt_of_lt_of_le t.2 hm_le⟩ : Fin k) with
    | some j =>
        let r : Fin k := ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩
        have hbounds := (rowGroup_eq_some_iff δ r j).mp hrg
        have hlt : r.1 - prefixWeight δ j.1 < δ j := by rw [prefixWeight_succ δ j.isLt, Fin.eta] at hbounds; omega
        (b j ⟨r.1 - prefixWeight δ j.1, hlt⟩).1
    | none => 0
  have hrowsΦ_span : Φ ≤ Submodule.span F (Set.range rowsΦ) := by
    refine iSup_le fun j => ?_
    have hsp : ((W j).dualAnnihilator : Submodule F (Module.Dual F (Fin k → F))) =
        Submodule.span F (Set.range fun t : Fin (δ j) => (b j t).1) := by
      apply le_antisymm
      · intro φ hφ
        have hrep := (b j).sum_repr ⟨φ, hφ⟩
        have hval := congrArg Subtype.val hrep
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
        rw [← hval]
        exact Submodule.sum_mem _ fun t _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨t, rfl⟩; exact (b j t).2
    rw [hsp]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    have hidx : prefixWeight δ j.1 + s.1 < m := by
      have hsucc : prefixWeight δ (j.1 + 1) ≤ prefixWeight δ L := prefixWeight_mono δ j.isLt
      rw [prefixWeight_eq_sum, prefixWeight_succ δ j.isLt, Fin.eta] at hsucc
      have hm_def : m = ∑ i : Fin L, δ i := rfl
      have hs := s.isLt
      omega
    let t : Fin m := ⟨prefixWeight δ j.1 + s.1, hidx⟩
    have hrg : rowGroup δ (⟨t.1, lt_of_lt_of_le t.2 hm_le⟩ : Fin k) = some j := by
      rw [rowGroup_eq_some_iff]
      have hs := s.isLt
      rw [prefixWeight_succ δ j.isLt, Fin.eta]
      exact ⟨Nat.le_add_right _ _, by dsimp [t]; omega⟩
    refine ⟨t, ?_⟩
    simp only [rowsΦ]
    split
    next j' hj' =>
      have hjj' : j' = j := Option.some.inj (hj'.symm.trans hrg)
      subst hjj'
      congr 1
      ext
      simp [t]
    next hn => exact absurd hrg (by rw [hn]; simp)
  have hm_eq_rank : Module.finrank F Φ = m := by
    have h1 : m ≤ Module.finrank F Φ := by omega
    have h2 : Module.finrank F Φ ≤ m := (Submodule.finrank_mono hrowsΦ_span).trans (by
        have := finrank_range_le_card (R := F) rowsΦ
        simpa [Set.finrank, Fintype.card_fin] using this)
    omega
  have hΦ_eq_span : Φ = Submodule.span F (Set.range rowsΦ) := by
    apply Submodule.eq_of_le_of_finrank_le hrowsΦ_span
    rw [hm_eq_rank]
    have := finrank_range_le_card (R := F) rowsΦ
    simpa [Set.finrank, Fintype.card_fin] using this
  obtain ⟨C, hΦC⟩ := Submodule.exists_isCompl Φ
  have hC_rank : Module.finrank F C = k - m := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Φ C
    rw [hΦC.sup_eq_top, hΦC.inf_eq_bot, finrank_bot, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun, hm_eq_rank] at hadd
    omega
  let cBasis : Module.Basis (Fin (k - m)) F (↥C) := submoduleFinBasis C hC_rank
  let eDual := dotDualEquiv F k
  let rowsDual : Fin k → Module.Dual F (Fin k → F) := fun r =>
    if hr : r.1 < m then rowsΦ ⟨r.1, hr⟩ else (cBasis ⟨r.1 - m, by omega⟩).1
  let M : Matrix (Fin k) (Fin k) F := Matrix.of fun r => eDual.symm (rowsDual r)
  have hspan_dual : ⊤ ≤ Submodule.span F (Set.range rowsDual) := by
    intro φ _
    have hmem : φ ∈ Φ ⊔ C := hΦC.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩
    have h1 : φ₁ ∈ Submodule.span F (Set.range rowsDual) := by
      rw [hΦ_eq_span] at hφ₁
      refine Submodule.span_le.mpr ?_ hφ₁
      rintro _ ⟨t, rfl⟩
      refine Submodule.subset_span ⟨⟨t.1, lt_of_lt_of_le t.2 hm_le⟩, ?_⟩
      simp [rowsDual, t.2]
    have h2 : φ₂ ∈ Submodule.span F (Set.range rowsDual) := by
      have hrep := cBasis.sum_repr ⟨φ₂, hφ₂⟩
      have hval := congrArg Subtype.val hrep
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
      rw [← hval]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨m + t.1, by omega⟩, ?_⟩
      have hnot : ¬ m + t.1 < m := by omega
      simp [rowsDual, hnot]
    exact Submodule.add_mem _ h1 h2
  have hspan_top : Submodule.span F (Set.range fun r : Fin k => M r) = ⊤ := by
    rw [← top_le_iff]
    intro v _
    have hφ : eDual v ∈ Submodule.span F (Set.range rowsDual) := hspan_dual trivial
    have him : (Submodule.span F (Set.range rowsDual)).map eDual.symm.toLinearMap =
        Submodule.span F (Set.range fun r : Fin k => M r) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hv : v ∈ (Submodule.span F (Set.range rowsDual)).map eDual.symm.toLinearMap :=
      ⟨eDual v, hφ, eDual.symm_apply_apply v⟩
    rwa [him] at hv
  have hli : LinearIndependent F fun r : Fin k => M r := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have hfr := congrArg (fun S : Submodule F (Fin k → F) => Module.finrank F S) hspan_top
    simpa [Set.finrank, Module.finrank_fin_fun] using hfr.symm
  let B : Module.Basis (Fin k) F (Fin k → F) := Module.Basis.mk hli (le_of_eq hspan_top.symm)
  have hM_det : M.det ≠ 0 := by
    let R : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => B.repr (Pi.single j 1) i
    have hmul_one : Mᵀ * R = 1 := by
      ext i j
      have hrep := B.sum_repr (Pi.single j (1 : F))
      have hi := congrFun hrep i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Matrix.one_apply]
      have hB : ∀ r : Fin k, B r = M r := fun r => Module.Basis.mk_apply hli _ r
      have hi' : (∑ x : Fin k, M x i * B.repr (Pi.single j (1 : F)) x) = (Pi.single j (1 : F) : Fin k → F) i := by
        simpa [hB, mul_comm] using hi
      rw [hi', Pi.single_apply, eq_comm]
    have hdet_mul := congrArg Matrix.det hmul_one
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet_mul
    exact left_ne_zero_of_mul_eq_one hdet_mul
  refine ⟨M, hM_det, fun r col hcol => ?_⟩
  simp only [weightZeroPattern] at hcol
  cases hrg : rowGroup δ r with
  | none => simp [hrg] at hcol
  | some j =>
      rw [hrg] at hcol
      have hrm : r.1 < m := by
        have hb := (rowGroup_eq_some_iff δ r j).mp hrg
        have hmono : prefixWeight δ (j.1 + 1) ≤ prefixWeight δ L := prefixWeight_mono δ j.isLt
        rw [prefixWeight_eq_sum] at hmono
        have hm_def : m = ∑ i : Fin L, δ i := rfl
        omega
      have hmul_row : (M * G) r col = (M r) ⬝ᵥ colVec G col := by simp [Matrix.mul_apply, dotProduct, colVec]
      have hMr_eq : M r = eDual.symm (rowsDual r) := rfl
      have hev : (M r) ⬝ᵥ colVec G col = rowsDual r (colVec G col) := by
        change eDual (eDual.symm (rowsDual r)) (colVec G col) = _
        rw [eDual.apply_symm_apply]
      rw [hmul_row, hev]
      have hrows_mem : rowsDual r ∈ (W j).dualAnnihilator := by
        simp only [rowsDual, hrm, ↓reduceDIte, rowsΦ]
        split
        next j' hj' =>
          have hjj' : j' = j := Option.some.inj (hj'.symm.trans hrg)
          rw [← hjj']
          exact Subtype.coe_prop _
        next hn =>
          have heq : (⟨r.1, r.isLt⟩ : Fin k) = r := Fin.ext rfl
          rw [heq] at hn
          exact absurd hrg (by rw [hn]; simp)
      rw [Submodule.mem_dualAnnihilator] at hrows_mem
      exact hrows_mem _ (mem_colSpan_colVec G (hAA' j hcol))

/-- **Full equivalence `GZP(L) ⇔ MDS(L)`** (`BGM23` Theorem 2.5): for all `L ≥ 1`,
a `k × n` matrix is `IsGZP L` iff it is `IsMDSOrder L`. -/
theorem isGZP_iff_isMDSOrder {F : Type*} [Field F] {L k n : ℕ} (hL : 1 ≤ L)
    {G : Matrix (Fin k) (Fin n) F} :
    IsGZP L G ↔ IsMDSOrder L G := ⟨isGZP_implies_isMDSOrder hL, isMDSOrder_implies_isGZP⟩

/-- Helper: deleting one column `x` reduces the dimension of a subspace intersection by at most `1`. -/
private theorem finrank_erase_le_add_one {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (A₀ : Finset (Fin n)) (x : Fin n)
    (W : Submodule F (Fin k → F)) :
    Module.finrank F (↥(colSpan G A₀ ⊓ W)) ≤ Module.finrank F (↥(colSpan G (A₀.erase x) ⊓ W)) + 1 := by
  let U := colSpan G A₀
  let U' := colSpan G (A₀.erase x)
  let φ : ↥(U ⊓ W) →ₗ[F] ((Fin k → F) ⧸ U') := U'.mkQ.comp (Submodule.subtype (U ⊓ W))
  have hker : LinearMap.ker φ = Submodule.comap (Submodule.subtype (U ⊓ W)) (U' ⊓ W) := by
    ext ⟨v, hvU, hvW⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_inf]
    exact ⟨fun h => ⟨h, hvW⟩, fun h => h.1⟩
  have hker_eq : Module.finrank F (LinearMap.ker φ) = Module.finrank F (↥(U' ⊓ W)) := by
    have hle : U' ⊓ W ≤ U ⊓ W := inf_le_inf (colSpan_mono G (Finset.erase_subset x A₀)) le_rfl
    have heq : LinearMap.ker φ = (U' ⊓ W).comap (U ⊓ W).subtype := hker
    rw [heq]
    have e : ↥((U' ⊓ W).comap (U ⊓ W).subtype) ≃ₗ[F] ↥(U' ⊓ W) :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨⟨v.1, hle v.2⟩, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrange_le : LinearMap.range φ ≤ Submodule.span F {U'.mkQ (colVec G x)} := by
    rintro _ ⟨⟨v, hvU, _⟩, rfl⟩
    have hv_sup : v ∈ U' ⊔ Submodule.span F {colVec G x} := by
      have hU_le : U ≤ colSpan G (insert x (A₀.erase x)) := colSpan_mono G fun j hj => by
          by_cases hjx : j = x <;> simp [Finset.mem_insert, hjx, hj]
      have hsp : colSpan G (insert x (A₀.erase x)) = U' ⊔ Submodule.span F {colVec G x} := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨⟨j, hj⟩, rfl⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
          · exact Submodule.mem_sup_left (mem_colSpan_colVec G hj')
        · refine sup_le (colSpan_mono G (Finset.subset_insert x _)) ?_
          rw [Submodule.span_singleton_le_iff_mem]
          exact mem_colSpan_colVec G (Finset.mem_insert_self x _)
      exact hsp ▸ hU_le hvU
    rcases Submodule.mem_sup.mp hv_sup with ⟨u', hu', s, hs, rfl⟩
    rcases Submodule.mem_span_singleton.mp hs with ⟨a, rfl⟩
    simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, map_add, map_smul]
    have hu'0 : U'.mkQ u' = 0 := (Submodule.Quotient.mk_eq_zero U').mpr hu'
    rw [hu'0, zero_add]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
  have hr_fin : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    refine (Submodule.finrank_mono hrange_le).trans ?_
    have hsp : Submodule.span F {U'.mkQ (colVec G x)} =
        Submodule.span F (Set.range fun _ : Fin 1 => U'.mkQ (colVec G x)) := by
      simp
    rw [hsp]
    have := finrank_range_le_card (R := F) fun _ : Fin 1 => U'.mkQ (colVec G x)
    simpa [Set.finrank, Fintype.card_fin] using this
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker_eq] at hrank
  change Module.finrank F (↥(U ⊓ W)) ≤ Module.finrank F (↥(U' ⊓ W)) + 1
  omega

/-- **Null-Intersection Reduction (`BGM23` Lemma 3.4):** an MDS matrix `G` is `MDS(L)` iff every
`L`-tuple `A` with `|A_j| ≤ k` and `genericInterDim k A = 0` has trivial intersection `⨅ = ⊥`. -/
theorem isMDSOrder_iff_null_intersection {F : Type*} [Field F] {L k n : ℕ}
    (hkn : k ≤ n) {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) :
    IsMDSOrder L G ↔
      ∀ A : Fin L → Finset (Fin n), (∀ j, (A j).card ≤ k) → genericInterDim k A = 0 →
        (⨅ j : Fin L, (colSpan G (A j) : Submodule F (Fin k → F))) = ⊥ := by
  classical
  constructor
  · intro hMDS A hA hdim
    rw [← Submodule.finrank_eq_zero]
    have hle := hMDS.2.2 A hA
    omega
  · intro hnull
    refine ⟨hkn, hG, fun A hA => ?_⟩
    suffices hmain : ∀ d : ℕ, ∀ B : Fin L → Finset (Fin n), (∀ j, (B j).card ≤ k) → genericInterDim k B = d →
        Module.finrank F (↥(⨅ j : Fin L, (colSpan G (B j) : Submodule F (Fin k → F)))) ≤ d by
      exact hmain (genericInterDim k A) A hA rfl
    intro d
    induction d with
    | zero =>
        intro B hB hdim0
        rw [hnull B hB hdim0, finrank_bot]
    | succ d ih =>
        intro B hB hdimS
        by_cases hL0 : L = 0
        · subst hL0
          have htop : (⨅ j : Fin 0, (colSpan G (B j) : Submodule F (Fin k → F))) = ⊤ := iInf_of_empty _
          have hdim_k : genericInterDim k B = k := by
            have h1 := partitionScore_le_genericInterDim k B (discreteFinPart 0)
            have h2 := genericInterDim_le_k_of_card_le k hB
            simp [partitionScore, discreteFinPart] at h1
            omega
          rw [htop, finrank_top, Module.finrank_fin_fun]
          omega
        have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
        obtain ⟨Pmax, ⟨hPt, hPmax⟩, _⟩ := exists_unique_coarsest_tight_partition k B
        have hex_col : ∃ p₀ ∈ Pmax.1, (interFinset B p₀).Nonempty := by
          by_contra hnone
          push Not at hnone
          have h0sum : ∑ p ∈ Pmax.1, ((interFinset B p).card : ℤ) = 0 :=
            Finset.sum_eq_zero fun p hp => by simp [hnone p hp]
          have hPcard : 1 ≤ Pmax.1.card := by
            obtain ⟨p, hp, _⟩ := mem_part_exists_of_finPart Pmax ⟨0, hLpos⟩
            exact Finset.card_pos.mpr ⟨p, hp⟩
          change partitionScore k B Pmax = (genericInterDim k B : ℤ) at hPt
          simp only [partitionScore, h0sum, zero_sub] at hPt
          have hmul : (0 : ℤ) ≤ ((Pmax.1.card : ℤ) - 1) * k := mul_nonneg (by omega) (Nat.cast_nonneg k)
          omega
        obtain ⟨p₀, hp₀, x, hx⟩ := hex_col
        obtain ⟨j₀, hj₀p₀⟩ := Pmax.2.1 p₀ hp₀
        let B' : Fin L → Finset (Fin n) := Function.update B j₀ ((B j₀).erase x)
        have hB'card : ∀ j, (B' j).card ≤ k := fun j => by
          by_cases hj : j = j₀
          · subst hj; simpa [B'] using (Finset.card_le_card (Finset.erase_subset x _)).trans (hB j)
          · simp [B', hj, hB j]
        have hB'sub : ∀ j, B' j ⊆ B j := fun j => by
          by_cases hj : j = j₀
          · subst hj; simp [B', Finset.erase_subset]
          · simp [B', hj]
        have hB'_dim : genericInterDim k B' = d := by
          apply le_antisymm
          · obtain ⟨Pt, hPt'⟩ := exists_tight_finPart_of_genericInterDim k B'
            by_cases htightB : IsTightPart k B Pt
            · have hRef := hPmax Pt htightB
              obtain ⟨p, hp, hj₀p⟩ := mem_part_exists_of_finPart Pt j₀
              obtain ⟨q, hq, hpq⟩ := hRef p hp
              have hqp₀ : q = p₀ := eq_part_of_mem_finPart Pmax hq hp₀ (hpq hj₀p) hj₀p₀
              have hx_in : x ∈ interFinset B p := interFinset_anti B (hqp₀ ▸ hpq) hx
              have hx_out : x ∉ interFinset B' p := fun hin => by
                have := mem_interFinset.mp hin j₀ hj₀p
                simp [B'] at this
              have hlt_p : (interFinset B' p).card < (interFinset B p).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨fun c hc => mem_interFinset.mpr fun j hj => hB'sub j (mem_interFinset.mp hc j hj),
                    fun heq => hx_out (heq ▸ hx_in)⟩)
              have hsum_lt : ∑ r ∈ Pt.1, ((interFinset B' r).card : ℤ) <
                  ∑ r ∈ Pt.1, ((interFinset B r).card : ℤ) := by
                refine Finset.sum_lt_sum ?_ ⟨p, hp, ?_⟩
                · intro r _
                  have hsub_r : interFinset B' r ⊆ interFinset B r := fun c hc =>
                    mem_interFinset.mpr fun j hj => hB'sub j (mem_interFinset.mp hc j hj)
                  exact_mod_cast Finset.card_le_card hsub_r
                · exact_mod_cast hlt_p
              change partitionScore k B Pt = (genericInterDim k B : ℤ) at htightB
              simp only [partitionScore] at hPt' htightB
              omega
            · have hle_B := partitionScore_le_genericInterDim k B Pt
              have hne_B : partitionScore k B Pt ≠ (genericInterDim k B : ℤ) := htightB
              have hle_B' : partitionScore k B' Pt ≤ partitionScore k B Pt := by
                simp only [partitionScore]
                have hsum_le : ∑ r ∈ Pt.1, ((interFinset B' r).card : ℤ) ≤ ∑ r ∈ Pt.1, ((interFinset B r).card : ℤ) :=
                  Finset.sum_le_sum fun r _ => by
                    exact_mod_cast Finset.card_le_card fun c hc =>
                      mem_interFinset.mpr fun j hj => hB'sub j (mem_interFinset.mp hc j hj)
                omega
              omega
          · have hsc := partitionScore_le_genericInterDim k B' Pmax
            have hx_sub : interFinset B p₀ ⊆ insert x (interFinset B' p₀) := by
              intro c hc
              by_cases hcx : c = x
              · exact Finset.mem_insert.mpr (Or.inl hcx)
              · refine Finset.mem_insert_of_mem (mem_interFinset.mpr fun j hj => ?_)
                have hcj := mem_interFinset.mp hc j hj
                by_cases hjj : j = j₀
                · subst hjj; simp [B', Finset.mem_erase, hcx, hcj]
                · simp [B', hjj, hcj]
            have hle_p₀ : (interFinset B p₀).card ≤ (interFinset B' p₀).card + 1 :=
              (Finset.card_le_card (interFinset_update_erase_subset B j₀ x p₀)).trans
                (Finset.card_insert_le _ _)
            have hsum_le : ∑ p ∈ Pmax.1, ((interFinset B p).card : ℤ) ≤
                1 + ∑ p ∈ Pmax.1, ((interFinset B' p).card : ℤ) := by
              rw [← Finset.insert_erase hp₀, Finset.sum_insert (Finset.notMem_erase p₀ Pmax.1),
                Finset.sum_insert (Finset.notMem_erase p₀ Pmax.1)]
              have hrest : ∑ p ∈ Pmax.1.erase p₀, ((interFinset B p).card : ℤ) =
                  ∑ p ∈ Pmax.1.erase p₀, ((interFinset B' p).card : ℤ) := Finset.sum_congr rfl fun p hp => by
                  have hj₀_np : j₀ ∉ p := fun hm => Finset.disjoint_left.mp
                    (Pmax.2.2.1 p (Finset.mem_of_mem_erase hp) p₀ hp₀ (Finset.ne_of_mem_erase hp))
                    hm hj₀p₀
                  rw [interFinset_update_eq_of_notMem B j₀ _ hj₀_np]
              omega
            change partitionScore k B Pmax = (genericInterDim k B : ℤ) at hPt
            simp only [partitionScore] at hPt hsc
            omega
        let W : Submodule F (Fin k → F) := ⨅ j ∈ Finset.univ.erase j₀, colSpan G (B j)
        have hinfB : (⨅ j : Fin L, (colSpan G (B j) : Submodule F (Fin k → F))) = colSpan G (B j₀) ⊓ W := by
          apply le_antisymm
          · exact le_inf (iInf_le _ j₀) (le_iInf₂ fun j _ => iInf_le _ j)
          · refine le_iInf fun j => ?_
            by_cases hj : j = j₀
            · subst hj; exact inf_le_left
            · exact inf_le_right.trans (iInf₂_le j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
        have hinfB' : (⨅ j : Fin L, (colSpan G (B' j) : Submodule F (Fin k → F))) =
            colSpan G ((B j₀).erase x) ⊓ W := by
          apply le_antisymm
          · refine le_inf ?_ (le_iInf₂ fun j hj => ?_)
            · simpa [B'] using iInf_le (fun t => colSpan G (B' t)) j₀
            · have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
              simpa [B', hne] using iInf_le (fun t => colSpan G (B' t)) j
          · refine le_iInf fun j => ?_
            by_cases hj : j = j₀
            · subst hj; simp [B']
            · have hne : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
              simpa [B', hj] using inf_le_right.trans (iInf₂_le j hne)
        have hdrop := finrank_erase_le_add_one G (B j₀) x W
        have hrec := ih B' hB'card hB'_dim
        rw [hinfB]
        rw [hinfB'] at hrec
        omega

private theorem degreeOf_coeff_prod_X_sub_le_aux (F : Type*) [Field F] {n : ℕ} :
    ∀ (S : Finset (Fin n)) (j : Fin n) (d : ℕ), ((∏ t ∈ S, (Polynomial.X - Polynomial.C (MvPolynomial.X t) :
        Polynomial (MvPolynomial (Fin n) F))).coeff d).degreeOf j ≤ if j ∈ S then 1 else 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro j d
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte, Polynomial.coeff_one]
      split_ifs <;> simp
  | insert a S ha ih =>
      intro j d
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.degreeOf_sub_le j _ _).trans ?_
      have h1 : ((Polynomial.X * ∏ t ∈ S, (Polynomial.X - Polynomial.C (MvPolynomial.X t) :
          Polynomial (MvPolynomial (Fin n) F))).coeff d).degreeOf j ≤ if j ∈ S then 1 else 0 := by
        cases d with
        | zero => simp
        | succ d' => rw [Polynomial.coeff_X_mul]; exact ih j d'
      have h2 : ((MvPolynomial.X a : MvPolynomial (Fin n) F) *
          (∏ t ∈ S, (Polynomial.X - Polynomial.C (MvPolynomial.X t) :
            Polynomial (MvPolynomial (Fin n) F))).coeff d).degreeOf j ≤
          (if j = a then 1 else 0) + (if j ∈ S then 1 else 0) := by
        refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
        have hXa : (MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j ≤ if j = a then 1 else 0 := by
          by_cases hja : j = a
          · subst hja; simp [MvPolynomial.degreeOf_X_self]
          · simp [MvPolynomial.degreeOf_X_of_ne hja]
        exact Nat.add_le_add hXa (ih j d)
      exact max_le (h1.trans (by by_cases hja : j = a <;> simp [hja, ha]))
        (h2.trans (by by_cases hja : j = a <;> simp [hja, ha]))

private theorem poly_eq_sum_fin_deg {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (p : Polynomial R) (hp : p.natDegree ≤ k - 1) :
    (∑ d : Fin k, Polynomial.C (p.coeff d.1) * Polynomial.X ^ d.1) = p := by
  have h1 : (∑ d : Fin k, Polynomial.C (p.coeff d.1) * Polynomial.X ^ d.1) =
      ∑ d ∈ Finset.range k, Polynomial.C (p.coeff d) * Polynomial.X ^ d := by
    rw [← Fin.sum_univ_eq_sum_range]
  rw [h1]
  have hsub : Finset.range (p.natDegree + 1) ⊆ Finset.range k := Finset.range_subset.mpr fun _ hx =>
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx (Nat.add_le_of_le_sub hk hp))
  calc ∑ d ∈ Finset.range k, Polynomial.C (p.coeff d) * Polynomial.X ^ d
      = ∑ d ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff d) * Polynomial.X ^ d := by
          refine (Finset.sum_subset hsub fun d hd hnot => ?_).symm
          have hlt : p.natDegree < d := by simp only [Finset.mem_range, not_lt] at hnot; omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    _ = p := (Polynomial.as_sum_range_C_mul_X_pow p).symm

private theorem exists_det_poly_for_hall_pattern (F : Type*) [Field F] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {Z : ZeroPattern k n} (hZadm : IsHallAdmissible Z) :
    ∃ (Tpoly : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F)),
      Tpoly.det ≠ 0 ∧ (∀ j : Fin n, Tpoly.det.degreeOf j ≤ k) ∧ ∀ α : Fin n → F,
        RealizesZeroPattern ((MvPolynomial.eval α).mapMatrix Tpoly * vandermondeRect k α) Z := by
  classical
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  obtain ⟨Z', hsub, hcard, hZ'⟩ := hall_pad_to_pred hk hkn hZadm
  let V : Fin k → (Fin n → ℕ) := fun i j => if j ∈ Z' i then 1 else 0
  have hwt : ∀ i : Fin k, rowWeight (V i) = k - 1 := fun i => by simp [rowWeight, V, hcard i]
  have hV : SatisfiesVStar k V :=
    { rowWeight_le := fun i => by rw [hwt i]
      interior_le_one := fun i j _ => by dsimp [V]; split_ifs <;> omega
      hall_cond := fun I hI => by
        have hsum : ∑ i ∈ I, (k - rowWeight (V i)) = I.card := by
          calc ∑ i ∈ I, (k - rowWeight (V i)) = ∑ _ ∈ I, 1 := Finset.sum_congr rfl fun i _ => by rw [hwt i]; omega
            _ = I.card := by simp
        have hinf : ∑ j : Fin n, I.inf' hI (fun i => V i j) = (commonZeros Z' I).card := by
          have hite : ∀ j : Fin n, I.inf' hI (fun i => V i j) = if j ∈ commonZeros Z' I then 1 else 0 := fun j => by
            by_cases hj : j ∈ commonZeros Z' I
            · simp only [hj, ↓reduceIte]
              apply le_antisymm
              · have ⟨i₀, hi₀⟩ := hI; exact (Finset.inf'_le _ hi₀).trans (by simp [V, (mem_commonZeros.mp hj) i₀ hi₀])
              · exact Finset.le_inf' hI _ fun i hi => by simp [V, (mem_commonZeros.mp hj) i hi]
            · simp only [hj, ↓reduceIte]; rw [mem_commonZeros] at hj; push Not at hj
              have ⟨i₀, hi₀, hnot⟩ := hj
              exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ hi₀).trans (by simp [V, hnot]))
          simp_rw [hite, Finset.sum_boole, Nat.cast_id]; congr 1; ext j; simp
        rw [hsum, hinf]; exact hZ' I hI
      total_gap := by
        calc ∑ i : Fin k, (k - rowWeight (V i)) = ∑ _ : Fin k, 1 := Finset.sum_congr rfl fun i _ => by rw [hwt i]; omega
          _ = k := by simp }
  let l := vstarPolyList F k V
  have hl : l.length = k := vstarPolyList_length F hV.total_gap
  let Tpoly : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F) := polyListMatrix k l hl
  have hTdet : Tpoly.det ≠ 0 := lovett_vstar_det_ne_zero F hn hk V hV
  have hflat_map : ∀ (m : ℕ) (f : Fin m → Polynomial (MvPolynomial (Fin n) F)),
      (List.finRange m).flatMap (fun i => [f i]) = (List.finRange m).map f := fun m f => by
    induction (List.finRange m) with | nil => simp | cons _ _ ih => simp [ih]
  have hlist_eq : l = (List.finRange k).map fun i => rowPoly F (V i) 0 := by
    simp only [l, vstarPolyList]
    have hfn : (fun i : Fin k => (List.range (k - rowWeight (V i))).map fun e => rowPoly F (V i) e) =
        fun i => [rowPoly F (V i) 0] := funext fun i => by rw [hwt i, show k - (k - 1) = 1 by omega]; rfl
    rw [hfn, hflat_map]
  have hrow_eq : ∀ i c : Fin k, Tpoly i c = (rowPoly F (V i) 0).coeff c.1 := fun i c => by
    simp only [Tpoly, polyListMatrix, Matrix.of_apply]
    have hlt : i.1 < l.length := by rw [hl]; exact i.isLt
    have hget : l[i.1]'hlt = rowPoly F (V i) 0 := by simp [hlist_eq]
    rw [hget]
  have hrow_prod : ∀ i : Fin k, rowPoly F (V i) 0 =
      ∏ t ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X t)) := fun i => by
    simp only [rowPoly, pow_zero, one_mul, V]
    have hunion : Z' i ∪ (Finset.univ \ Z' i) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsplit : (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
          Polynomial (MvPolynomial (Fin n) F)) ^ (if j ∈ Z' i then 1 else 0)) =
        (∏ j ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (if j ∈ Z' i then 1 else 0)) *
        (∏ j ∈ Finset.univ \ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (if j ∈ Z' i then 1 else 0)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, hunion]
    have h1 : ∏ j ∈ Finset.univ \ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
        Polynomial (MvPolynomial (Fin n) F)) ^ (if j ∈ Z' i then 1 else 0) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
    have h2 : ∏ j ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
        Polynomial (MvPolynomial (Fin n) F)) ^ (if j ∈ Z' i then 1 else 0) =
        ∏ j ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) := Finset.prod_congr rfl fun j hj => by simp [hj]
    rw [hsplit, h1, h2, mul_one]
  have hdeg : ∀ j : Fin n, Tpoly.det.degreeOf j ≤ k := fun j => by
    rw [Matrix.det_apply]; refine (MvPolynomial.degreeOf_sum_le j _ _).trans ?_
    refine Finset.sup_le fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le j _ _).trans ?_)
    calc ∑ i : Fin k, (Tpoly (σ i) i).degreeOf j ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ => by
          rw [hrow_eq (σ i) i, hrow_prod (σ i)]
          exact (degreeOf_coeff_prod_X_sub_le_aux F (Z' (σ i)) j i.1).trans (by split_ifs <;> omega)
      _ = k := by simp
  refine ⟨Tpoly, hTdet, hdeg, fun α i j hj => ?_⟩
  let p_i : Polynomial (MvPolynomial (Fin n) F) := rowPoly F (V i) 0
  have hdeg_p : (p_i.map (MvPolynomial.eval α)).natDegree ≤ k - 1 := by
    refine Polynomial.natDegree_map_le.trans ?_
    rw [show p_i = ∏ t ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X t)) from hrow_prod i]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ _ ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X _) :
          Polynomial (MvPolynomial (Fin n) F)).natDegree
        ≤ ∑ _ ∈ Z' i, 1 := Finset.sum_le_sum fun _ _ => le_of_eq (Polynomial.natDegree_X_sub_C _)
      _ = k - 1 := by simpa using hcard i
  have hsum_eval : ((MvPolynomial.eval α).mapMatrix Tpoly * vandermondeRect k α) i j =
      (p_i.map (MvPolynomial.eval α)).eval (α j) := by
    have hev := congrArg (Polynomial.eval (α j)) (poly_eq_sum_fin_deg hk (p_i.map (MvPolynomial.eval α)) hdeg_p)
    rw [Polynomial.eval_finsetSum] at hev; rw [← hev, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, vandermondeRect_apply, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_map, p_i]
    rw [hrow_eq i d]
  rw [hsum_eval, show p_i = ∏ t ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X t)) from hrow_prod i]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero (hsub i hj) (sub_self _)

private noncomputable def vanderDistinctPoly (F : Type*) [Field F] (n : ℕ) : MvPolynomial (Fin n) F :=
  ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), (MvPolynomial.X b - MvPolynomial.X a)

private theorem vanderDistinctPoly_ne_zero (F : Type*) [Field F] (n : ℕ) :
    vanderDistinctPoly F n ≠ 0 := by
  rw [vanderDistinctPoly, Finset.prod_ne_zero_iff]; intro a _
  rw [Finset.prod_ne_zero_iff]; intro b hb h0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (Finsupp.single b 1)) h0
  have hne : b ≠ a := ((Finset.mem_filter.mp hb).2).ne'
  have hns : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h => hne ((Finsupp.single_left_inj (by omega)).mp h).symm
  have hca : (MvPolynomial.X a : MvPolynomial (Fin n) F).coeff (Finsupp.single b 1) = 0 := by
    rw [MvPolynomial.coeff_X]; split_ifs with h <;> [exact absurd h hns; rfl]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_same, hca, sub_zero, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

private theorem vanderDistinctPoly_degreeOf_le (F : Type*) [Field F] {n : ℕ} (j : Fin n) :
    (vanderDistinctPoly F n).degreeOf j ≤ n - 1 := by
  rw [vanderDistinctPoly]; refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  have hinner : ∑ a : Fin n, (∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
      (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin n) F)).degreeOf j ≤
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
        ((if a = j then 1 else 0) + (if b = j then 1 else 0)) :=
    Finset.sum_le_sum fun a _ => (MvPolynomial.degreeOf_prod_le j _ _).trans
      (Finset.sum_le_sum fun b _ => (MvPolynomial.degreeOf_sub_le j _ _).trans (by
        have hb : (MvPolynomial.X b : MvPolynomial (Fin n) F).degreeOf j ≤ if b = j then 1 else 0 := by
          by_cases hjb : j = b <;> simp [hjb, MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_of_ne]
        have ha : (MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j ≤ if a = j then 1 else 0 := by
          by_cases hja : j = a <;> simp [hja, MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_of_ne]
        omega))
  refine hinner.trans ?_
  have hsplit : ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
      ((if a = j then 1 else 0) + (if b = j then 1 else 0)) = (Finset.univ.filter (fun b : Fin n => j < b)).card +
      (Finset.univ.filter (fun a : Fin n => a < j)).card := by
    simp_rw [Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro a _ hne; simp [hne]
      · simp
    · have hinner2 : ∀ a : Fin n, (∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
          (if b = j then 1 else 0)) = if a < j then 1 else 0 := fun a => by
        by_cases haj : a < j
        · simp only [haj, ↓reduceIte]; rw [Finset.sum_eq_single j] <;> simp [Finset.mem_filter, haj]
        · simp only [haj, ↓reduceIte]; exact Finset.sum_eq_zero fun b hb => by
            split_ifs with h <;> [exact absurd (h ▸ (Finset.mem_filter.mp hb).2) haj; rfl]
      simp_rw [hinner2, Finset.sum_boole, Nat.cast_id]
  have hunion : (Finset.univ.filter (fun b : Fin n => j < b)) ∪
      (Finset.univ.filter (fun a : Fin n => a < j)) = Finset.univ.erase j := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  have hdisj : Disjoint (Finset.univ.filter (fun b : Fin n => j < b)) (Finset.univ.filter (fun a : Fin n => a < j)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hsplit, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private theorem vanderDistinctPoly_eval_ne_zero_inj {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hV : MvPolynomial.eval α (vanderDistinctPoly F n) ≠ 0) : Function.Injective α := by
  intro a b hab; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> apply hV <;>
    simp only [vanderDistinctPoly, map_prod, map_sub, MvPolynomial.eval_X]
  · exact Finset.prod_eq_zero (Finset.mem_univ a)
      (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩) (by rw [hab, sub_self]))
  · exact Finset.prod_eq_zero (Finset.mem_univ b)
      (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩) (by rw [hab, sub_self]))

/-- **Vandermonde `MDS(L)` Realization (`Finset F` Core):** given any subset `S : Finset F` of size
`|S| ≥ n + k * 2 ^ (k * n)` (`1 ≤ k ≤ n`, `1 ≤ L`), there exists `α : Fin n → S` injective such
that `vandermondeRect k α` is both `IsGZP L` and `IsMDSOrder L`. -/
theorem exists_vandermonde_isGZP_and_isMDSOrder_on_finset (F : Type*) [Field F]
    {L k n : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (hkn : k ≤ n) (S : Finset F)
    (hS : n + k * 2 ^ (k * n) ≤ S.card) :
    ∃ α : Fin n → F, (∀ j, α j ∈ S) ∧ Function.Injective α ∧
      IsGZP L (vandermondeRect k α) ∧ IsMDSOrder L (vandermondeRect k α) := by
  classical
  set Halls := (Finset.univ : Finset (ZeroPattern k n)).filter IsHallAdmissible
  have hHall_le : Halls.card ≤ 2 ^ (k * n) := by
    calc Halls.card ≤ (Finset.univ : Finset (ZeroPattern k n)).card := Finset.card_filter_le _ _
      _ = 2 ^ (k * n) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          simp [Fintype.card_finset, ← pow_mul, Nat.mul_comm]
  have hpoly_per : ∀ Z : ZeroPattern k n, IsHallAdmissible Z →
      ∃ Tpoly : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F),
        Tpoly.det ≠ 0 ∧ (∀ j : Fin n, Tpoly.det.degreeOf j ≤ k) ∧
        ∀ α : Fin n → F, RealizesZeroPattern ((MvPolynomial.eval α).mapMatrix Tpoly * vandermondeRect k α) Z :=
    fun Z hZ => exists_det_poly_for_hall_pattern F hk hkn hZ
  let Tof : ZeroPattern k n → Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F) := fun Z =>
    if hZ : IsHallAdmissible Z then Classical.choose (hpoly_per Z hZ) else 1
  have hTdet : ∀ Z ∈ Halls, (Tof Z).det ≠ 0 := fun Z hZ => by
    have hZadm : IsHallAdmissible Z := (Finset.mem_filter.mp hZ).2
    simpa [Tof, hZadm] using (Classical.choose_spec (hpoly_per Z hZadm)).1
  have hTdeg : ∀ Z ∈ Halls, ∀ j : Fin n, (Tof Z).det.degreeOf j ≤ k := fun Z hZ j => by
    have hZadm : IsHallAdmissible Z := (Finset.mem_filter.mp hZ).2
    simpa [Tof, hZadm] using (Classical.choose_spec (hpoly_per Z hZadm)).2.1 j
  have hTreal : ∀ Z ∈ Halls, ∀ α : Fin n → F,
      RealizesZeroPattern ((MvPolynomial.eval α).mapMatrix (Tof Z) * vandermondeRect k α) Z := fun Z hZ α => by
    have hZadm : IsHallAdmissible Z := (Finset.mem_filter.mp hZ).2
    simpa [Tof, hZadm] using (Classical.choose_spec (hpoly_per Z hZadm)).2.2 α
  let Pdet : MvPolynomial (Fin n) F := ∏ Z ∈ Halls, (Tof Z).det
  have hPdet_ne : Pdet ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Z hZ => hTdet Z hZ
  have hQ_ne : vanderDistinctPoly F n * Pdet ≠ 0 := mul_ne_zero (vanderDistinctPoly_ne_zero F n) hPdet_ne
  have hQ_deg : ∀ j : Fin n, (vanderDistinctPoly F n * Pdet).degreeOf j < S.card := fun j => by
    have hprod_deg : Pdet.degreeOf j ≤ Halls.card * k := by
      calc Pdet.degreeOf j ≤ ∑ Z ∈ Halls, (Tof Z).det.degreeOf j := MvPolynomial.degreeOf_prod_le j _ _
        _ ≤ ∑ _ ∈ Halls, k := Finset.sum_le_sum fun Z hZ => hTdeg Z hZ j
        _ = Halls.card * k := by simp
    calc (vanderDistinctPoly F n * Pdet).degreeOf j
        ≤ (vanderDistinctPoly F n).degreeOf j + Pdet.degreeOf j := MvPolynomial.degreeOf_mul_le j _ _
      _ ≤ (n - 1) + Halls.card * k := Nat.add_le_add (vanderDistinctPoly_degreeOf_le F j) hprod_deg
      _ ≤ (n - 1) + 2 ^ (k * n) * k := by gcongr
      _ < S.card := by rw [Nat.mul_comm (2 ^ (k * n)) k]; omega
  obtain ⟨α, hαS, hQeval⟩ := mvPoly_ne_zero_exists_eval_ne_zero (vanderDistinctPoly F n * Pdet) S hQ_ne hQ_deg
  have hVeval : MvPolynomial.eval α (vanderDistinctPoly F n) ≠ 0 := fun h0 => hQeval (by simp [h0])
  have hPdet_eval : MvPolynomial.eval α Pdet ≠ 0 := fun h0 => hQeval (by simp [h0])
  have hα_inj := vanderDistinctPoly_eval_ne_zero_inj hVeval
  have hGZP : IsGZP L (vandermondeRect k α) := by
    refine ⟨hkn, isMDSMatrix_vandermondeRect_of_injective hkn hα_inj, fun A δ hδ => ?_⟩
    let Z : ZeroPattern k n := weightZeroPattern (k := k) A δ
    have hZmem : Z ∈ Halls := Finset.mem_filter.mpr ⟨Finset.mem_univ Z, isHallAdmissible_weightZeroPattern hδ⟩
    have hdet_nz : MvPolynomial.eval α (Tof Z).det ≠ 0 := fun h0 => hPdet_eval (by
      change MvPolynomial.eval α (∏ W ∈ Halls, (Tof W).det) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero hZmem h0)
    exact ⟨(MvPolynomial.eval α).mapMatrix (Tof Z),
      by rwa [← RingHom.map_det (MvPolynomial.eval α)], hTreal Z hZmem α⟩
  exact ⟨α, hαS, hα_inj, hGZP, isGZP_implies_isMDSOrder hL hGZP⟩

/-- **Vandermonde `MDS(L)` Theorem (Finite Fields):** over any finite field `F` with
`|F| ≥ n + k * 2 ^ (k * n)` (`1 ≤ L`, `1 ≤ k ≤ n`), a single Vandermonde matrix satisfies both
`IsGZP L` and `IsMDSOrder L`. -/
theorem exists_vandermonde_isGZP_and_isMDSOrder (F : Type*) [Field F] [Fintype F]
    {L k n : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hq : n + k * 2 ^ (k * n) ≤ Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ IsGZP L (vandermondeRect k α) ∧ IsMDSOrder L (vandermondeRect k α) := by
  obtain ⟨α, _, hα, hGZP, hMDS⟩ :=
    exists_vandermonde_isGZP_and_isMDSOrder_on_finset F hL hk hkn Finset.univ (by simpa using hq)
  exact ⟨α, hα, hGZP, hMDS⟩

/-- **Vandermonde `MDS(L)` Theorem (Infinite Fields):** over any infinite field `F`, there exist
distinct evaluation points `α` such that `vandermondeRect k α` is both `IsGZP L` and `IsMDSOrder L`. -/
theorem exists_vandermonde_isGZP_and_isMDSOrder_infinite (F : Type*) [Field F] [Infinite F]
    {L k n : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ α : Fin n → F, Function.Injective α ∧ IsGZP L (vandermondeRect k α) ∧ IsMDSOrder L (vandermondeRect k α) := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq F (n + k * 2 ^ (k * n))
  obtain ⟨α, _, hα, hGZP, hMDS⟩ := exists_vandermonde_isGZP_and_isMDSOrder_on_finset F hL hk hkn S (by rw [hS])
  exact ⟨α, hα, hGZP, hMDS⟩

end GZPEquivMDSOrder

/-! ## Section 4: `MDS(L + 1) ⇔ LD-MDS(≤ L)`, Generalized Singleton Bound, & Johnson Gap -/

section GeneralizedSingletonBound

open PNP.STV01ReedSolomonListDecodingCore

/-- The dual linear code `ker G.mulVecLin` of a `k × n` parity-check matrix `G`. -/
def dualCode {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    Submodule F (Fin n → F) := LinearMap.ker G.mulVecLin

/-- Dimension `finrank F (dualCode G) = n - k` for any `k × n` MDS matrix `G`. -/
theorem finrank_dualCode_of_isMDSMatrix {F : Type*} [Field F] {k n : ℕ} (hkn : k ≤ n)
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) :
    Module.finrank F (dualCode G) = n - k := by
  have htop : colSpan G Finset.univ = ⊤ := colSpan_eq_top_of_isMDSMatrix hkn hG (by simpa using hkn)
  have hrange : LinearMap.range G.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : w ∈ colSpan G Finset.univ := htop.symm ▸ Submodule.mem_top
    obtain ⟨v, _, rfl⟩ := (mem_colSpan_iff_exists_mulVec G Finset.univ w).mp hw
    exact ⟨v, rfl⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
  exact eq_tsub_of_add_eq (by rw [add_comm]; exact hrank)

/-- Average-radius `(≤ L)`-list-decodability (`LD-MDS(≤ L)`) for a linear code `C ≤ F^n`:
every `m` distinct codewords (`2 ≤ m ≤ L + 1`) have total Hamming distance to any received
word `y` strictly exceeding `(m - 1) * (n - dim C)`. -/
def IsLDMDSLe {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (L : ℕ) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → m ≤ L + 1 → ∀ (y : Fin n → F) (c : Fin m → Fin n → F), Function.Injective c → (∀ j, c j ∈ C) →
      (m - 1) * (n - Module.finrank F C) < ∑ j : Fin m, hammingDist y (c j)

/-- Direct duality `MDS(L + 1) ⇒ LD-MDS(≤ L)` for `dualCode G`. -/
theorem isMDSOrder_succ_implies_dual_isLDMDSLe {F : Type*} [Field F] [DecidableEq F] {L k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSOrder (L + 1) G) :
    IsLDMDSLe L (dualCode G) := by
  intro m hm2 hmL y c hc_inj hc_mem
  have hdim : n - Module.finrank F (dualCode G) = k := by
    have := hG.1; rw [finrank_dualCode_of_isMDSMatrix hG.1 hG.2.1]; omega
  rw [hdim]; by_contra hnot
  have hsum_le : ∑ j : Fin m, hammingDist y (c j) ≤ (m - 1) * k := by omega
  let v : Fin m → Fin n → F := fun j => y - c j
  let S : Fin m → Finset (Fin n) := fun j => Finset.univ.filter fun i => v j i ≠ 0
  have hcard_S : ∀ j, (S j).card = hammingDist y (c j) := fun j => by congr 1; ext i; simp [S, v, sub_ne_zero]
  let s : Fin k → F := G *ᵥ y
  have hGv : ∀ j, G *ᵥ v j = s := fun j => by
    have hc0 : G *ᵥ c j = 0 := LinearMap.mem_ker.mp (hc_mem j)
    simp only [v, Matrix.mulVec_sub, hc0, sub_zero, s]
  by_cases hs0 : s = 0
  · have hker : ∀ j, G *ᵥ v j = 0 := fun j => (hGv j).trans hs0
    let Jpos := Finset.univ.filter fun j : Fin m => v j ≠ 0
    have hzero1 : (Finset.univ.filter fun j : Fin m => v j = 0).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => hc_inj (sub_right_injective
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    have hsplit_m : Jpos.card + (Finset.univ.filter fun j : Fin m => v j = 0).card = m := by
      rw [add_comm]
      simpa [Jpos, not_not] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin m => v j = 0)
    have hlow : Jpos.card * (k + 1) ≤ ∑ j : Fin m, (S j).card :=
      calc Jpos.card * (k + 1) = ∑ _ ∈ Jpos, (k + 1) := by simp
        _ ≤ ∑ j ∈ Jpos, (S j).card := Finset.sum_le_sum fun j hj =>
            support_card_gt_of_mem_dualCode_ne_zero hG.1 hG.2.1 (Finset.mem_filter.mp hj).2 (hker j)
        _ ≤ ∑ j : Fin m, (S j).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hj_ge : m - 1 ≤ Jpos.card := by omega
    have hmul_ge := Nat.mul_le_mul_right (k + 1) hj_ge
    have hsum_eq : ∑ j : Fin m, (S j).card = ∑ j : Fin m, hammingDist y (c j) :=
      Finset.sum_congr rfl fun j _ => hcard_S j
    nlinarith
  · have hSpos : ∀ j, 1 ≤ (S j).card := fun j => by
      by_contra h0
      have hv0 : v j = 0 := by ext i; by_contra hne; exact h0 (Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩)
      exact hs0 (by rw [← hGv j, hv0, Matrix.mulVec_zero])
    have hk_pos : 1 ≤ k := by
      by_contra hk0; have hk0' : k = 0 := by omega
      apply hs0; ext i; exact Fin.elim0 (hk0' ▸ i)
    let J := Finset.univ.filter fun j : Fin m => (S j).card < k
    have hJsum : (∑ j ∈ J, (S j).card) + (m - J.card) * k ≤ (m - 1) * k := by
      let Jc := Finset.univ \ J
      have hJc : Jc.card = m - J.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hsplit : ∑ j : Fin m, (S j).card = (∑ j ∈ J, (S j).card) + ∑ j ∈ Jc, (S j).card := by
        rw [← Finset.union_sdiff_of_subset (Finset.subset_univ J), Finset.sum_union disjoint_sdiff_self_right]
      have hJc_ge : Jc.card * k ≤ ∑ j ∈ Jc, (S j).card := calc Jc.card * k = ∑ _ ∈ Jc, k := by simp
          _ ≤ ∑ j ∈ Jc, (S j).card := Finset.sum_le_sum fun j hj => by
              have hnj : j ∉ J := (Finset.mem_sdiff.mp hj).2
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnj; exact hnj
      have hsum_eq : ∑ j : Fin m, (S j).card = ∑ j : Fin m, hammingDist y (c j) :=
        Finset.sum_congr rfl fun j _ => hcard_S j
      rw [← hJc]; omega
    have hJle : J.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ J
    have hJge2 : 2 ≤ J.card := by
      by_contra hlt2
      rcases Nat.lt_or_eq_of_le (show J.card ≤ 1 by omega) with h0 | h1
      · have he : J = ∅ := Finset.card_eq_zero.mp (by omega)
        simp only [he, Finset.sum_empty, Finset.card_empty, Nat.sub_zero, zero_add] at hJsum
        zify [show 1 ≤ m by omega] at hJsum; nlinarith
      · have hmin : 1 ≤ ∑ j ∈ J, (S j).card := by
          calc 1 = J.card := h1.symm
            _ = ∑ _ ∈ J, 1 := by simp
            _ ≤ ∑ j ∈ J, (S j).card := Finset.sum_le_sum fun j _ => hSpos j
        rw [h1] at hJsum; zify [show 1 ≤ m by omega] at hJsum; nlinarith
    have hJsum_le : ∑ j ∈ J, (S j).card ≤ (J.card - 1) * k := by
      zify [hJle, show 1 ≤ J.card by omega, show 1 ≤ m by omega] at hJsum ⊢; nlinarith
    let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let SJ : Fin J.card → Finset (Fin n) := fun t => S (eJ t).1
    have hSJ_lt : ∀ t, (SJ t).card < k := fun t => (Finset.mem_filter.mp (eJ t).2).2
    have hGJ : IsMDSOrder J.card G := isMDSOrder_mono (hJle.trans hmL) hG
    let d := genericInterDim k SJ
    obtain ⟨P, hPt⟩ := exists_tight_finPart_of_genericInterDim k SJ
    let Uall : Submodule F (Fin k → F) := ⨅ t : Fin J.card, colSpan G (SJ t)
    have hs_mem : s ∈ Uall := (Submodule.mem_iInf _).mpr fun t =>
      (mem_colSpan_iff_exists_mulVec G (SJ t) s).mpr ⟨v (eJ t).1,
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hGv (eJ t).1⟩
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hu0 : Module.finrank F Uall ≤ 0 := (hGJ.2.2 SJ fun t => (hSJ_lt t).le).trans (by omega)
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hu0)] at hs_mem
      exact hs0 ((Submodule.mem_bot F).mp hs_mem)
    have hPcard_lt : P.1.card < J.card := by
      by_contra hge
      have hpeq : P = discreteFinPart J.card :=
        finPart_eq_discrete_of_card_eq P (le_antisymm (finPart_card_le P) (by omega))
      have hinj_s : Function.Injective (fun a : Fin J.card => ({a} : Finset (Fin J.card))) :=
        fun _ _ h => Finset.singleton_injective h
      have hsum_d : ∑ p ∈ (discreteFinPart J.card).1, ((interFinset SJ p).card : ℤ) =
          ∑ t : Fin J.card, ((SJ t).card : ℤ) := by
        simp only [discreteFinPart, Finset.sum_image fun _ _ _ _ h => hinj_s h, interFinset_singleton]
      have hcd : (discreteFinPart J.card).1.card = J.card := by
        simp only [discreteFinPart, Finset.card_image_of_injective _ hinj_s, Finset.card_univ, Fintype.card_fin]
      have hSJ_sum : ∑ t : Fin J.card, (SJ t).card = ∑ j ∈ J, (S j).card := by
        have hinj : Function.Injective (fun t : Fin J.card => (eJ t).1) := fun a b h => eJ.injective (Subtype.ext h)
        have him : Finset.univ.image (fun t : Fin J.card => (eJ t).1) = J := by
          ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht⟩ => ht ▸ (eJ t).2, fun hj =>
            ⟨eJ.symm ⟨j, hj⟩, congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)⟩⟩
        have hsum_im : ∑ x ∈ Finset.univ.image (fun t : Fin J.card => (eJ t).1), (S x).card =
            ∑ t : Fin J.card, (SJ t).card := Finset.sum_image fun a _ b _ h => hinj h
        rw [← hsum_im, him]
      have hSJ_z : ∑ t : Fin J.card, ((SJ t).card : ℤ) ≤ (((J.card : ℤ) - 1) * k) := by
        rw [← Nat.cast_sum, hSJ_sum]; zify [show 1 ≤ J.card by omega] at hJsum_le ⊢; exact hJsum_le
      change partitionScore k SJ P = (d : ℤ) at hPt
      rw [hpeq] at hPt; simp only [partitionScore, hcd, hsum_d] at hPt
      have hdz : (d : ℤ) ≤ 0 := by linarith
      omega
    have hex_ge2 : ∃ p ∈ P.1, 2 ≤ p.card := by
      by_contra hnone; push Not at hnone
      have hdisj : (P.1 : Set (Finset (Fin J.card))).PairwiseDisjoint id := fun p hp q hq hne => P.2.2.1 p hp q hq hne
      have hsum : ∑ p ∈ P.1, p.card = J.card := by
        have := Finset.card_biUnion hdisj
        have hbi : P.1.biUnion id = Finset.univ := P.2.2.2
        rw [hbi, Finset.card_univ, Fintype.card_fin] at this; exact this.symm
      have hle : ∑ p ∈ P.1, p.card ≤ P.1.card := by
        calc ∑ p ∈ P.1, p.card ≤ ∑ _ ∈ P.1, 1 := Finset.sum_le_sum fun p hp => by have := hnone p hp; omega
          _ = P.1.card := by simp
      omega
    obtain ⟨p, hp, hp2⟩ := hex_ge2
    obtain ⟨t₁, ht₁p, t₂, ht₂p, htne⟩ := Finset.one_lt_card.mp hp2
    let UP : Submodule F (Fin k → F) := ⨅ q ∈ P.1, (colSpan G (interFinset SJ q) : Submodule F (Fin k → F))
    have hUP_le : UP ≤ Uall := le_iInf fun t => by
      obtain ⟨q, hq, htq⟩ := mem_part_exists_of_finPart P t
      exact iInf₂_le_of_le q hq (colSpan_mono G fun x hx => mem_interFinset.mp hx t htq)
    have hUP_rank : d ≤ Module.finrank F UP := by
      have hgr := int_sub_sum_codim_le_finrank_biInf P.1 (fun q => colSpan G (interFinset SJ q))
      have hce : ∀ q ∈ P.1, Module.finrank F (colSpan G (interFinset SJ q)) = (interFinset SJ q).card := fun q hq => by
        obtain ⟨t, ht⟩ := P.2.1 q hq
        exact finrank_colSpan_eq_card_of_isMDSMatrix hG.1 hG.2.1
          ((Finset.card_le_card (interFinset_anti SJ (Finset.singleton_subset_iff.mpr ht))).trans
            (by rw [interFinset_singleton]; exact (hSJ_lt t).le))
      have hse : ∑ q ∈ P.1, ((k : ℤ) - Module.finrank F (colSpan G (interFinset SJ q))) =
          ∑ q ∈ P.1, ((k : ℤ) - (interFinset SJ q).card) := Finset.sum_congr rfl fun q hq => by rw [hce q hq]
      rw [hse, ← partitionScore_eq_sub_sum, hPt] at hgr; exact_mod_cast hgr
    have hUP_eq : UP = Uall :=
      Submodule.eq_of_le_of_finrank_le hUP_le ((hGJ.2.2 SJ fun t => (hSJ_lt t).le).trans hUP_rank)
    have hs_p : s ∈ colSpan G (interFinset SJ p) :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (hUP_eq ▸ hs_mem) p) hp
    obtain ⟨w, hw_supp, hw_mul⟩ := (mem_colSpan_iff_exists_mulVec G (interFinset SJ p) s).mp hs_p
    have hv1 : v (eJ t₁).1 = w := mulVec_inj_on_support_of_isMDSMatrix hG.1 hG.2.1 (hSJ_lt t₁).le
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      (fun i hi => mem_interFinset.mp (hw_supp i hi) t₁ ht₁p) ((hGv (eJ t₁).1).trans hw_mul.symm)
    have hv2 : v (eJ t₂).1 = w := mulVec_inj_on_support_of_isMDSMatrix hG.1 hG.2.1 (hSJ_lt t₂).le
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      (fun i hi => mem_interFinset.mp (hw_supp i hi) t₂ ht₂p) ((hGv (eJ t₂).1).trans hw_mul.symm)
    exact htne (eJ.injective (Subtype.ext (hc_inj (sub_right_injective (hv1.trans hv2.symm)))))

/-- Converse duality `LD-MDS(≤ L) ⇒ MDS(L + 1)` for `dualCode G` (`1 ≤ L`). -/
theorem dual_isLDMDSLe_implies_isMDSOrder_succ {F : Type*} [Field F] [DecidableEq F] {L k n : ℕ}
    (hkn : k ≤ n) (_hL : 1 ≤ L) {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G)
    (hLD : IsLDMDSLe L (dualCode G)) :
    IsMDSOrder (L + 1) G := by
  rw [isMDSOrder_iff_null_intersection hkn hG]
  intro A hA hdim0
  rw [Submodule.eq_bot_iff]
  intro s hs
  by_contra hs0
  have hex_v : ∀ j : Fin (L + 1), ∃ v : Fin n → F, (∀ i, v i ≠ 0 → i ∈ A j) ∧ G *ᵥ v = s := fun j =>
    (mem_colSpan_iff_exists_mulVec G (A j) s).mp ((Submodule.mem_iInf _).mp hs j)
  choose v hv_supp hv_mul using hex_v
  let img := (Finset.univ : Finset (Fin (L + 1))).image v
  let m := img.card
  have hm_ge1 : 1 ≤ m := Finset.card_pos.mpr ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
  have hm_le : m ≤ L + 1 := (Finset.card_image_le).trans (by simp)
  by_cases hm1 : m = 1
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hm1
    have hveq : ∀ j, v j = w := fun j =>
      Finset.mem_singleton.mp (hw ▸ Finset.mem_image_of_mem v (Finset.mem_univ j))
    have hw_nz : w ≠ 0 := fun h => hs0 (by rw [← hv_mul 0, hveq 0, h, Matrix.mulVec_zero])
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_nz
    have hi₀_in : i₀ ∈ interFinset A Finset.univ :=
      mem_interFinset.mpr fun j _ => hv_supp j i₀ (by rw [hveq j]; exact hi₀)
    have hsc := partitionScore_le_genericInterDim k A (indiscreteFinPart (L + 1))
    simp only [indiscreteFinPart, Nat.succ_ne_zero, ↓reduceDIte, partitionScore,
      Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero] at hsc
    have hpos : 1 ≤ (interFinset A Finset.univ).card := Finset.card_pos.mpr ⟨i₀, hi₀_in⟩
    omega
  · have hm2 : 2 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    let e : Fin m ≃ img := (Fintype.equivFinOfCardEq (Fintype.card_coe img)).symm
    let w : Fin m → Fin n → F := fun r => (e r).1
    have hw_inj : Function.Injective w := fun a b h => e.injective (Subtype.ext h)
    let y : Fin n → F := w 0
    let c : Fin m → Fin n → F := fun r => y - w r
    have hc_inj : Function.Injective c := fun a b h => hw_inj (sub_right_injective h)
    have hw_mul : ∀ r : Fin m, G *ᵥ w r = s := fun r => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e r).2
      rw [show w r = v j from hj.symm]; exact hv_mul j
    have hc_mem : ∀ r, c r ∈ dualCode G := fun r => by
      change G *ᵥ (y - w r) = 0
      rw [Matrix.mulVec_sub, hw_mul 0, hw_mul r, sub_self]
    let partOf : Fin m → Finset (Fin (L + 1)) := fun r => Finset.univ.filter fun j => v j = w r
    have hpart_ne : ∀ r, (partOf r).Nonempty := fun r => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e r).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hpart_inj : Function.Injective partOf := fun r₁ r₂ h => by
      obtain ⟨j, hj⟩ := hpart_ne r₁
      have hj2 : j ∈ partOf r₂ := h ▸ hj
      exact hw_inj ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj2).2)
    let P : FinPart (L + 1) := ⟨Finset.univ.image partOf, by
      refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_, ?_⟩
      · rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩; exact hpart_ne r
      · rcases Finset.mem_image.mp hp₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨r₂, _, rfl⟩
        have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_left.mpr fun j hj1 hj2 =>
          hrne (hw_inj ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2))
      · ext j; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
        let vj : img := ⟨v j, Finset.mem_image_of_mem v (Finset.mem_univ j)⟩
        let r := e.symm vj
        exact ⟨partOf r, ⟨r, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (congrArg Subtype.val (e.apply_symm_apply vj)).symm⟩⟩⟩
    have hcard_P : P.1.card = m := by
      change (Finset.univ.image partOf).card = m
      rw [Finset.card_image_of_injective _ hpart_inj, Finset.card_univ, Fintype.card_fin]
    have hhd_le : ∀ r : Fin m, hammingDist y (c r) ≤ (interFinset A (partOf r)).card := fun r => by
      refine Finset.card_le_card fun i hi => mem_interFinset.mpr fun j hj => ?_
      change i ∈ Finset.univ.filter (fun i => y i ≠ c r i) at hi
      rw [Finset.mem_filter] at hi
      have hiw : w r i ≠ 0 := fun h0 => hi.2 (by simp [c, y, h0])
      exact hv_supp j i (by rw [(Finset.mem_filter.mp hj).2]; exact hiw)
    have hsum_hd : (∑ r : Fin m, hammingDist y (c r) : ℤ) ≤ ((m : ℤ) - 1) * k := by
      have h1 : ∑ r : Fin m, hammingDist y (c r) ≤ ∑ r : Fin m, (interFinset A (partOf r)).card :=
        Finset.sum_le_sum fun r _ => hhd_le r
      have h2 : ∑ p ∈ P.1, (interFinset A p).card = ∑ r : Fin m, (interFinset A (partOf r)).card := by
        change ∑ p ∈ Finset.univ.image partOf, (interFinset A p).card = _
        exact Finset.sum_image (fun a _ b _ h => hpart_inj h)
      have hsc := partitionScore_le_genericInterDim k A P
      simp only [partitionScore, hcard_P, hdim0, Nat.cast_zero] at hsc
      zify at h1 h2; rw [← h2] at h1; linarith
    have hld := hLD m hm2 hm_le y c hc_inj hc_mem
    have hdim_dual : n - Module.finrank F (dualCode G) = k := by rw [finrank_dualCode_of_isMDSMatrix hkn hG]; omega
    rw [hdim_dual] at hld
    zify [show 1 ≤ m by omega] at hld; omega

/-- **`MDS(L + 1) ⇔ LD-MDS(≤ L)` Duality (`BGM23` Theorem 1.5 / Theorem 3.5):**
for `1 ≤ L` and any MDS `k × n` matrix `G`, `G` is order-`(L + 1)` MDS iff its dual code
`dualCode G` achieves `(≤ L)`-average-radius list-decodability. -/
theorem isMDSOrder_succ_iff_dual_isLDMDSLe {F : Type*} [Field F] [DecidableEq F] {L k n : ℕ}
    (hkn : k ≤ n) (hL : 1 ≤ L) {G : Matrix (Fin k) (Fin n) F} (hG : IsMDSMatrix G) :
    IsMDSOrder (L + 1) G ↔ IsLDMDSLe L (dualCode G) :=
  ⟨isMDSOrder_succ_implies_dual_isLDMDSLe, dual_isLDMDSLe_implies_isMDSOrder_succ hkn hL hG⟩

/-- **Generalized Singleton Bound (`BGM23`):** every `(≤ L)` list-decodable `[n, dim C]` linear
code has at most `L` codewords in every Hamming ball of radius `r` satisfying
`(L + 1) * r ≤ L * (n - Module.finrank F C)`. -/
theorem generalized_singleton_list_size_bound {F : Type*} [Field F] [DecidableEq F] {L n r : ℕ}
    (hL : 1 ≤ L) {C : Submodule F (Fin n → F)} (hLD : IsLDMDSLe L C)
    (hr : (L + 1) * r ≤ L * (n - Module.finrank F C))
    (y : Fin n → F) (S : Finset (Fin n → F))
    (hS : ∀ c ∈ S, c ∈ C ∧ hammingDist y c ≤ r) :
    S.card ≤ L := by
  by_contra hnot
  have hL1 : L + 1 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hL1
  let e : Fin (L + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hTcard])).symm
  let c : Fin (L + 1) → Fin n → F := fun j => (e j).1
  have hsum_le : ∑ j : Fin (L + 1), hammingDist y (c j) ≤ (L + 1) * r :=
    (Finset.sum_le_sum fun j _ => (hS (c j) (hTS (e j).2)).2).trans (by simp)
  have hld := hLD (L + 1) (by omega) le_rfl y c (fun a b h => e.injective (Subtype.ext h))
    fun j => (hS (c j) (hTS (e j).2)).1
  rw [Nat.add_sub_cancel] at hld; linarith

/-- Rational form of the **Generalized Singleton Bound**: `(r : ℚ) ≤ (L / (L + 1)) * (n - dim C)`
implies `S.card ≤ L` (for `1 ≤ L`). -/
theorem generalized_singleton_list_size_bound_rat {F : Type*} [Field F] [DecidableEq F]
    {L n r : ℕ} (hL : 1 ≤ L) {C : Submodule F (Fin n → F)} (hLD : IsLDMDSLe L C)
    (hr : (r : ℚ) ≤ ((L : ℚ) / ((L : ℚ) + 1)) * ((n : ℚ) - (Module.finrank F C : ℚ)))
    (y : Fin n → F) (S : Finset (Fin n → F))
    (hS : ∀ c ∈ S, c ∈ C ∧ hammingDist y c ≤ r) :
    S.card ≤ L := by
  have hdim_le : Module.finrank F C ≤ n := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le C
  have hLpos : (0 : ℚ) < (L : ℚ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hLpos] at hr
  have hr_nat : (L + 1) * r ≤ L * (n - Module.finrank F C) := by
    exact_mod_cast (show ((L + 1 : ℕ) : ℚ) * (r : ℚ) ≤ (L : ℚ) * ((n - Module.finrank F C : ℕ) : ℚ) by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hdim_le]; linarith)
  exact generalized_singleton_list_size_bound hL hLD hr_nat y S hS

/-- **Strict Gap Beyond the Johnson Bound:** for every `L ≥ 1`, rate `R ∈ (1 / L^2, 1)`, and any
Johnson-admissible normalized radius `τ ∈ [0, 1]` satisfying `R ≤ (1 - τ)^2` (i.e. `τ ≤ 1 - √R`),
the Generalized Singleton Bound radius `(L / (L + 1)) * (1 - R)` strictly exceeds `τ`. -/
theorem generalized_singleton_strict_gap_over_johnson {L : ℕ} (hL : 1 ≤ L) {R τ : ℚ}
    (hR_lo : (1 : ℚ) / (L : ℚ) ^ 2 < R) (hR_hi : R < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hJ : R ≤ (1 - τ) ^ 2) :
    τ < ((L : ℚ) / ((L : ℚ) + 1)) * (1 - R) := by
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hLp1 : (0 : ℚ) < (L : ℚ) + 1 := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hLp1]
  by_cases hτz : τ = 0
  · subst hτz; nlinarith
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
    have hsq : 1 < ((L : ℚ) * (1 - τ)) ^ 2 := by
      have h1 := lt_of_lt_of_le hR_lo hJ; rw [div_lt_iff₀ (sq_pos_of_pos hLpos)] at h1; nlinarith
    have hnn : 0 ≤ (L : ℚ) * (1 - τ) := by nlinarith
    have hLτ : 1 < (L : ℚ) * (1 - τ) := by nlinarith
    nlinarith

/-- **Concrete `STV01ReedSolomonListDecodingCore` Bridge (`n = 18, dim = 9, L = 2, r = 6`):**
at exact `[18, 9]` Generalized Singleton equality `(2 + 1) * 6 ≤ 2 * (18 - 9)`, `johnson_list_size_bound`
is inapplicable because its hypothesis `d * S.card < t ^ 2` (`8 * 18 < 12 ^ 2`) is false, whereas
every `LD-MDS(≤ 2)` `[18, 9]` code has at most `2` codewords in every Hamming ball of radius `6`. -/
theorem stv01_johnson_inapplicable_at_gsb {F : Type*} [Field F] [DecidableEq F]
    {C : Submodule F (Fin 18 → F)} (hdim : Module.finrank F C = 9) (hLD : IsLDMDSLe 2 C) :
    ¬ (8 * 18 < (18 - 6) ^ 2) ∧ (2 + 1) * 6 ≤ 2 * (18 - Module.finrank F C) ∧
    (∀ (y : Fin 18 → F) (Lset : Finset (Fin 18 → F)), (∀ c ∈ Lset, c ∈ C ∧ hammingDist y c ≤ 6) → Lset.card ≤ 2) ∧
    (∀ (S : Finset F) (r : F → F) {d t : ℕ}, d * S.card < t ^ 2 → ∀ (L : Finset (Polynomial F)),
        (∀ p ∈ L, p.natDegree ≤ d ∧ t ≤ rsAgreeCount S r p) → L.card * (t ^ 2 - d * S.card) ≤ S.card * (t - d)) :=
  ⟨by decide, by rw [hdim],
    fun y Lset hLset => generalized_singleton_list_size_bound (by omega) hLD (by rw [hdim]) y Lset hLset,
    fun S r {_ _} ht L hL => johnson_list_size_bound S r ht L hL⟩

end GeneralizedSingletonBound

end PNP.BGM23HigherOrderMDSSingletonCore
