/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.ConicalJuntaAndNonnegRankCore

/-!
# Nonnegative Rank Measures, Weakly Monotone ABPs, and Ordered-Field Separations

This module formalizes Sections 1, 2.1, 2.2, and 3 (Proposition 6) of Fournier, Malod, Szusterman,
and Tavenas (*Nonnegative rank measures and monotone algebraic branching programs*, ECCC `TR19-100`,
`https://eccc.weizmann.ac.il/report/2019/100/`), anchored onto `PNP.Nisan91NonCommABPCore`,
`PNP.Nisan91ExactRankCharCore`, and `PNP.ConicalJuntaAndNonnegRankCore`:

1. **Rank Measures & Pairwise Cover Bounds (`Section 1`):**
   - Defines relative weakly nonnegative rank `HasWeakNonnegRankPair` / `weakNonnegRankPair`
     (`rkw(M, S)`), self weakly nonnegative rank `weakNonnegRank` (`rkw M`), relative boolean
     rectangle cover `HasRectPairCover` / `covPairRank` (`cov(M, S)`), and self rectangle cover
     `covRank` (`cov M`), alongside `PNP.ConicalJuntaAndNonnegRankCore.nonnegRank` (`rk+ M`).
   - Proves `Proposition 2` and `Proposition 8`: `cov(M, S) ≤ rkw(M, S)`, `cov M ≤ rkw M`,
     `rk M ≤ rkw M`, `rkw M ≤ rk+ M`, and exact full-support collapse `rkw M = rk M`.
   - Proves fooling-set lower bounds (`covPairRank_ge_of_foolingSet`), zero-extension invariance,
     and the `4 × 4` Cohen–Rothblum separation `rk R = 3 < 4 = cov R = rkw R = rk+ R`.
2. **Monotone & Weakly Monotone `NCABP` Width Characterizations (`Section 2`):**
   - Defines monotone (`IsMonotoneNCABP`) and pathwise weakly monotone (`IsWeaklyMonotoneNCABP`)
     non-commutative layered ABPs, proving `IsMonotoneNCABP → IsWeaklyMonotoneNCABP` over any
     strict ordered ring and endpoint-compression preservation.
   - Proves `Proposition 1` (`nonnegRank (nisanMat P d i) ≤ B.width i` and constructive monotone
     trie achievability) and `Proposition 3` (`weakNonnegRank (nisanMat P d i)` exact minimum
     layer-`i` width over all weakly monotone `NCABP`s computing `P`, over every field `F`).
3. **Coordinate-Hyperplane Support & `ℚ`-Constructive Perturbation (`Section 3`):**
   - Proves `Proposition 6` (`prop6_coordHyperplane`): every weakly monotone linear combination
     lying in an intersection of coordinate hyperplanes restricts termwise onto that intersection.
   - Proves `Proposition 4` constructively over `ℚ` and every linearly ordered field (`[Field F]
     [LinearOrder F] [IsStrictOrderedRing F]`) without `Real.sqrt`, using the rational cutoff
     `τ = min(1, m_min / (2 * |X| * (M_max + 2) + 2))` and `ε ≤ τ^2` with `‖aᵢ‖_∞ = 1`.
-/

namespace PNP.NonnegRankWeakRankMeasuresCore

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.AlgebraicNaturalProofsCore (HasFactorRank Matrix.rank_le_of_hasFactorRank)
open PNP.ConicalJuntaAndNonnegRankCore (HasNonnegRank nonnegRank hasNonnegRank_mono
  hasNonnegRank_submatrix nonnegRank_spec nonnegRank_le_of_hasNonnegRank)

/-! ## Section 1: Weakly Nonnegative Rank, Rectangle Covers, and Pairwise Hierarchies -/

/-- Relative weakly nonnegative rank `rkw(M, S) ≤ r`: `M` decomposes as a sum of `r` outer-product
matrices `u t v t^T` whose supports lie inside `supp S`. -/
def HasWeakNonnegRankPair {X Y F : Type} [CommSemiring F]
    (M S : Matrix X Y F) (r : Nat) : Prop :=
  ∃ (u : Fin r → X → F) (v : Fin r → Y → F),
    (∀ t x y, u t x * v t y ≠ 0 → S x y ≠ 0) ∧
    M = ∑ t : Fin r, Matrix.vecMulVec (u t) (v t)

/-- Self weakly nonnegative rank `rkw M ≤ r`, specialized from `HasWeakNonnegRankPair M M r`. -/
abbrev HasWeakNonnegRank {X Y F : Type} [CommSemiring F]
    (M : Matrix X Y F) (r : Nat) : Prop :=
  HasWeakNonnegRankPair M M r

/-- Minimum relative weakly nonnegative rank `rkw(M, S)`. -/
noncomputable def weakNonnegRankPair {X Y F : Type} [CommSemiring F]
    (M S : Matrix X Y F) : Nat :=
  sInf { r : Nat | HasWeakNonnegRankPair M S r }

/-- Minimum self weakly nonnegative rank `rkw M`. -/
noncomputable abbrev weakNonnegRank {X Y F : Type} [CommSemiring F]
    (M : Matrix X Y F) : Nat :=
  weakNonnegRankPair M M

/-- Relative combinatorial rectangle cover `cov(M, S) ≤ r`: `r` rectangles contained in `supp S`
whose union covers `supp M`. -/
def HasRectPairCover {X Y F : Type} [Zero F]
    (M S : Matrix X Y F) (r : Nat) : Prop :=
  ∃ (A : Fin r → X → Prop) (B : Fin r → Y → Prop),
    (∀ t x y, A t x → B t y → S x y ≠ 0) ∧
    (∀ x y, M x y ≠ 0 → ∃ t : Fin r, A t x ∧ B t y)

/-- Self combinatorial rectangle cover `cov M ≤ r`. -/
abbrev HasMatrixRectCover {X Y F : Type} [Zero F]
    (M : Matrix X Y F) (r : Nat) : Prop :=
  HasRectPairCover M M r

/-- Minimum size `cov(M, S)` of a combinatorial rectangle cover of `supp M` inside `supp S`. -/
noncomputable def covPairRank {X Y F : Type} [Zero F]
    (M S : Matrix X Y F) : Nat :=
  sInf { r : Nat | HasRectPairCover M S r }

/-- Minimum size `cov M` of a combinatorial rectangle cover of `supp M`. -/
noncomputable abbrev covRank {X Y F : Type} [Zero F]
    (M : Matrix X Y F) : Nat :=
  covPairRank M M

/-- Monotonicity of `HasWeakNonnegRankPair` in the rank bound `r`. -/
theorem hasWeakNonnegRankPair_mono {X Y F : Type} [CommSemiring F]
    {M S : Matrix X Y F} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂)
    (h : HasWeakNonnegRankPair M S r₁) : HasWeakNonnegRankPair M S r₂ := by
  obtain ⟨u, v, hsupp, rfl⟩ := h
  refine ⟨fun t x => if ht : t.val < r₁ then u ⟨t.val, ht⟩ x else 0,
          fun t y => if ht : t.val < r₁ then v ⟨t.val, ht⟩ y else 0, ?_, ?_⟩
  · intro t x y hxy
    dsimp only at hxy
    split_ifs at hxy with ht
    · exact hsupp ⟨t.val, ht⟩ x y hxy
    · simp at hxy
  · ext x y
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    let g : Nat → F := fun k => if hk : k < r₁ then u ⟨k, hk⟩ x * v ⟨k, hk⟩ y else 0
    have hL : (∑ t : Fin r₁, u t x * v t y) = ∑ k ∈ Finset.range r₁, g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [g, t.isLt]
    have hR : (∑ t : Fin r₂, (if ht : t.val < r₁ then u ⟨t.val, ht⟩ x else 0) *
        (if ht : t.val < r₁ then v ⟨t.val, ht⟩ y else 0)) = ∑ k ∈ Finset.range r₂, g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.val < r₁ <;> simp [g, ht]
    rw [hL, hR]
    refine Finset.sum_subset (Finset.range_mono hle) fun k _ hnot => ?_
    rw [Finset.mem_range] at hnot
    simp [g, hnot]

/-- Monotonicity of `HasRectPairCover` in the cover size `r`. -/
theorem hasRectPairCover_mono {X Y F : Type} [Zero F]
    {M S : Matrix X Y F} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂)
    (h : HasRectPairCover M S r₁) : HasRectPairCover M S r₂ := by
  obtain ⟨A, B, hsupp, hcov⟩ := h
  refine ⟨fun t x => ∃ ht : t.val < r₁, A ⟨t.val, ht⟩ x,
          fun t y => ∃ ht : t.val < r₁, B ⟨t.val, ht⟩ y, ?_, ?_⟩
  · rintro t x y ⟨ht, hA⟩ ⟨_, hB⟩
    exact hsupp ⟨t.val, ht⟩ x y hA hB
  · intro x y hxy
    obtain ⟨t, hA, hB⟩ := hcov x y hxy
    exact ⟨⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩, ⟨t.isLt, hA⟩, ⟨t.isLt, hB⟩⟩

/-- Every matrix `M` has `HasWeakNonnegRankPair M S (Fintype.card X)` when `supp M ⊆ supp S`. -/
theorem hasWeakNonnegRankPair_card_rows {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] (M S : Matrix X Y F) (hsupp : ∀ x y, M x y ≠ 0 → S x y ≠ 0) :
    HasWeakNonnegRankPair M S (Fintype.card X) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨fun t x => if e x = t then 1 else 0, fun t y => M (e.symm t) y, ?_, ?_⟩
  · intro t x y hxy
    dsimp only at hxy
    split_ifs at hxy with hex
    · rw [one_mul] at hxy
      have hx : x = e.symm t := by rw [← hex, e.symm_apply_apply]
      rw [hx]
      exact hsupp (e.symm t) y hxy
    · simp at hxy
  · ext x y
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [Finset.sum_eq_single (e x)]
    · simp
    · intro t _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_univ (e x)) hnot

/-- Every matrix `M` has `HasRectPairCover M S (Fintype.card X)` when `supp M ⊆ supp S`. -/
theorem hasRectPairCover_card_rows {X Y F : Type} [Fintype X] [DecidableEq X]
    [Zero F] (M S : Matrix X Y F) (hsupp : ∀ x y, M x y ≠ 0 → S x y ≠ 0) :
    HasRectPairCover M S (Fintype.card X) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨fun t x => e x = t, fun t y => M (e.symm t) y ≠ 0, ?_, ?_⟩
  · intro t x y hex hne
    have hx : x = e.symm t := by rw [← hex, e.symm_apply_apply]
    rw [hx]
    exact hsupp (e.symm t) y hne
  · intro x y hne
    exact ⟨e x, rfl, by simpa using hne⟩

/-- Upper bound `weakNonnegRankPair M S ≤ r` from `HasWeakNonnegRankPair M S r`. -/
theorem weakNonnegRankPair_le_of {X Y F : Type} [CommSemiring F]
    {M S : Matrix X Y F} {r : Nat} (h : HasWeakNonnegRankPair M S r) :
    weakNonnegRankPair M S ≤ r :=
  Nat.sInf_le h

/-- Upper bound `covPairRank M S ≤ r` from `HasRectPairCover M S r`. -/
theorem covPairRank_le_of {X Y F : Type} [Zero F]
    {M S : Matrix X Y F} {r : Nat} (h : HasRectPairCover M S r) :
    covPairRank M S ≤ r :=
  Nat.sInf_le h

/-- Witness attainment for `weakNonnegRankPair` when `supp M ⊆ supp S`. -/
theorem weakNonnegRankPair_spec {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] (M S : Matrix X Y F) (hsupp : ∀ x y, M x y ≠ 0 → S x y ≠ 0) :
    HasWeakNonnegRankPair M S (weakNonnegRankPair M S) ∧
    weakNonnegRankPair M S ≤ Fintype.card X := by
  have hex : ({r : Nat | HasWeakNonnegRankPair M S r}).Nonempty :=
    ⟨Fintype.card X, hasWeakNonnegRankPair_card_rows M S hsupp⟩
  exact ⟨Nat.sInf_mem hex, Nat.sInf_le (hasWeakNonnegRankPair_card_rows M S hsupp)⟩

/-- Witness attainment for `weakNonnegRank M`. -/
theorem weakNonnegRank_spec {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] (M : Matrix X Y F) :
    HasWeakNonnegRank M (weakNonnegRank M) ∧ weakNonnegRank M ≤ Fintype.card X :=
  weakNonnegRankPair_spec M M fun _ _ h => h

/-- Witness attainment for `covPairRank` when `supp M ⊆ supp S`. -/
theorem covPairRank_spec {X Y F : Type} [Fintype X] [DecidableEq X]
    [Zero F] (M S : Matrix X Y F) (hsupp : ∀ x y, M x y ≠ 0 → S x y ≠ 0) :
    HasRectPairCover M S (covPairRank M S) ∧ covPairRank M S ≤ Fintype.card X := by
  have hex : ({r : Nat | HasRectPairCover M S r}).Nonempty :=
    ⟨Fintype.card X, hasRectPairCover_card_rows M S hsupp⟩
  exact ⟨Nat.sInf_mem hex, Nat.sInf_le (hasRectPairCover_card_rows M S hsupp)⟩

/-- Witness attainment for `covRank M`. -/
theorem covRank_spec {X Y F : Type} [Fintype X] [DecidableEq X]
    [Zero F] (M : Matrix X Y F) :
    HasMatrixRectCover M (covRank M) ∧ covRank M ≤ Fintype.card X :=
  covPairRank_spec M M fun _ _ h => h

/-- Constructive factor-rank witness `HasFactorRank M M.rank` over any field `F`. -/
theorem hasFactorRank_of_rank {X Y F : Type} [Fintype X] [Fintype Y]
    [Field F] (M : Matrix X Y F) : HasFactorRank M M.rank := by
  classical
  let R := Submodule.span F (Set.range M.row)
  have hfin : Module.finrank F R = M.rank := M.rank_eq_finrank_span_row.symm
  let b := Module.finBasisOfFinrankEq F R hfin
  refine ⟨fun t x => (b.repr ⟨M.row x, Submodule.subset_span ⟨x, rfl⟩⟩) t,
          fun t y => (b t : Y → F) y, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hsum := congrArg (fun (z : R) => (z : Y → F) y)
    (b.sum_repr ⟨M.row x, Submodule.subset_span ⟨x, rfl⟩⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.row_apply] at hsum
  exact hsum.symm

/-- Every `HasWeakNonnegRankPair M S r` forgets support constraints to `HasFactorRank M r`. -/
theorem hasWeakNonnegRankPair_implies_hasFactorRank {X Y F : Type} [CommSemiring F]
    {M S : Matrix X Y F} {r : Nat} (h : HasWeakNonnegRankPair M S r) : HasFactorRank M r := by
  obtain ⟨u, v, _, hM⟩ := h
  exact ⟨u, v, hM⟩

/-- Every `HasWeakNonnegRankPair M S r` bounds ordinary field rank: `M.rank ≤ r`. -/
theorem matrix_rank_le_of_hasWeakNonnegRankPair {X Y F : Type} [Fintype Y] [DecidableEq Y]
    [Field F] {M S : Matrix X Y F} {r : Nat} (h : HasWeakNonnegRankPair M S r) : M.rank ≤ r :=
  Matrix.rank_le_of_hasFactorRank (hasWeakNonnegRankPair_implies_hasFactorRank h)

/-- Ordinary field rank is at most weakly nonnegative rank: `M.rank ≤ weakNonnegRank M`
(`Proposition 2`, part 2). -/
theorem matrix_rank_le_weakNonnegRank {X Y F : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] (M : Matrix X Y F) :
    M.rank ≤ weakNonnegRank M :=
  matrix_rank_le_of_hasWeakNonnegRankPair (weakNonnegRank_spec M).1

/-- Every rank-`1` sum `HasWeakNonnegRankPair M S r` yields a boolean rectangle cover
`HasRectPairCover M S r` over any integral domain / field (`Proposition 8`). -/
theorem hasWeakNonnegRankPair_implies_hasRectPairCover {X Y F : Type} [CommSemiring F]
    [NoZeroDivisors F] {M S : Matrix X Y F} {r : Nat}
    (h : HasWeakNonnegRankPair M S r) : HasRectPairCover M S r := by
  obtain ⟨u, v, hsupp, hM⟩ := h
  refine ⟨fun t x => u t x ≠ 0, fun t y => v t y ≠ 0, ?_, ?_⟩
  · intro t x y hux hvy
    exact hsupp t x y (mul_ne_zero hux hvy)
  · intro x y hne
    rw [hM] at hne
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hux : u t x = 0
    · simp [hux]
    · have hvy : v t y = 0 := hall t hux
      simp [hvy]

/-- **Proposition 8:** `cov(M, S) ≤ rkw(M, S)` whenever `supp M ⊆ supp S`. -/
theorem prop8_covPairRank_le_weakNonnegRankPair {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] [NoZeroDivisors F] (M S : Matrix X Y F)
    (hsupp : ∀ x y, M x y ≠ 0 → S x y ≠ 0) :
    covPairRank M S ≤ weakNonnegRankPair M S :=
  covPairRank_le_of (hasWeakNonnegRankPair_implies_hasRectPairCover
    (weakNonnegRankPair_spec M S hsupp).1)

/-- **Proposition 2 (cover lower bound):** `cov M ≤ rkw M` over any field/domain. -/
theorem prop2_covRank_le_weakNonnegRank {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] [NoZeroDivisors F] (M : Matrix X Y F) :
    covRank M ≤ weakNonnegRank M :=
  prop8_covPairRank_le_weakNonnegRankPair M M fun _ _ h => h

/-- Every nonnegative factorization `HasNonnegRank M r` over an ordered ring with zero-cancellation
is a weakly nonnegative factorization `HasWeakNonnegRank M r`. -/
theorem hasNonnegRank_implies_hasWeakNonnegRank {X Y F : Type} [CommSemiring F]
    [PartialOrder F] [IsOrderedRing F] {M : Matrix X Y F} {r : Nat}
    (h : HasNonnegRank M r) : HasWeakNonnegRank M r := by
  obtain ⟨u, v, hu, hv, hM⟩ := h
  refine ⟨u, v, fun t x y hxy => ?_, hM⟩
  have hnonneg : ∀ s : Fin r, 0 ≤ u s x * v s y := fun s => mul_nonneg (hu s x) (hv s y)
  have hpos : 0 < u t x * v t y := lt_of_le_of_ne (hnonneg t) (Ne.symm hxy)
  have hsum_pos : 0 < ∑ s : Fin r, u s x * v s y :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun s _ => hnonneg s) (Finset.mem_univ t))
  rw [hM, Matrix.sum_apply]
  simpa only [Matrix.vecMulVec_apply] using ne_of_gt hsum_pos

/-- **Proposition 2 (monotone upper bound):** for any entrywise nonnegative matrix `M`,
`rkw M ≤ rk+ M`. -/
theorem prop2_weakNonnegRank_le_nonnegRank {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    (M : Matrix X Y F) (hnn : ∀ x y, 0 ≤ M x y) :
    weakNonnegRank M ≤ nonnegRank M :=
  weakNonnegRankPair_le_of (hasNonnegRank_implies_hasWeakNonnegRank (nonnegRank_spec M hnn).1)

/-- Full support collapse: if `M x y ≠ 0` for all `x, y`, then `weakNonnegRank M = M.rank`. -/
theorem weakNonnegRank_eq_rank_of_all_ne_zero {X Y F : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] (M : Matrix X Y F)
    (hfull : ∀ x y, M x y ≠ 0) : weakNonnegRank M = M.rank := by
  apply le_antisymm
  · obtain ⟨u, v, hM⟩ := hasFactorRank_of_rank M
    exact weakNonnegRankPair_le_of ⟨u, v, fun _ x y _ => hfull x y, hM⟩
  · exact matrix_rank_le_weakNonnegRank M

/-- Submatrix restriction preserves `HasWeakNonnegRankPair`. -/
theorem hasWeakNonnegRankPair_submatrix {X X' Y Y' F : Type} [CommSemiring F]
    {M S : Matrix X Y F} {r : Nat} (h : HasWeakNonnegRankPair M S r)
    (φ : X' → X) (ψ : Y' → Y) :
    HasWeakNonnegRankPair (M.submatrix φ ψ) (S.submatrix φ ψ) r := by
  obtain ⟨u, v, hsupp, hM⟩ := h
  refine ⟨fun t x' => u t (φ x'), fun t y' => v t (ψ y'), ?_, ?_⟩
  · intro t x' y' hxy
    exact hsupp t (φ x') (ψ y') hxy
  · ext x' y'
    simp [hM, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Submatrix restriction preserves `HasRectPairCover`. -/
theorem hasRectPairCover_submatrix {X X' Y Y' F : Type} [Zero F]
    {M S : Matrix X Y F} {r : Nat} (h : HasRectPairCover M S r)
    (φ : X' → X) (ψ : Y' → Y) :
    HasRectPairCover (M.submatrix φ ψ) (S.submatrix φ ψ) r := by
  obtain ⟨A, B, hsupp, hcov⟩ := h
  refine ⟨fun t x' => A t (φ x'), fun t y' => B t (ψ y'), ?_, ?_⟩
  · intro t x' y' hA hB
    exact hsupp t (φ x') (ψ y') hA hB
  · intro x' y' hne
    exact hcov (φ x') (ψ y') hne

/-- Submatrix monotonicity for `weakNonnegRank`. -/
theorem weakNonnegRank_submatrix_le {X X' Y Y' F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] (M : Matrix X Y F) (φ : X' → X) (ψ : Y' → Y) :
    weakNonnegRank (M.submatrix φ ψ) ≤ weakNonnegRank M :=
  weakNonnegRankPair_le_of (hasWeakNonnegRankPair_submatrix (weakNonnegRank_spec M).1 φ ψ)

/-- Submatrix monotonicity for `covRank`. -/
theorem covRank_submatrix_le {X X' Y Y' F : Type} [Fintype X] [DecidableEq X]
    [Zero F] (M : Matrix X Y F) (φ : X' → X) (ψ : Y' → Y) :
    covRank (M.submatrix φ ψ) ≤ covRank M :=
  covPairRank_le_of (hasRectPairCover_submatrix (covRank_spec M).1 φ ψ)

/-- Submatrix monotonicity for `nonnegRank`. -/
theorem nonnegRank_submatrix_le {X X' Y Y' F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    (M : Matrix X Y F) (hnn : ∀ x y, 0 ≤ M x y) (φ : X' → X) (ψ : Y' → Y) :
    nonnegRank (M.submatrix φ ψ) ≤ nonnegRank M :=
  nonnegRank_le_of_hasNonnegRank (hasNonnegRank_submatrix (nonnegRank_spec M hnn).1 φ ψ)

/-- Zero-extension invariance: if `M'` embeds `M` via `(φ, ψ)` and vanishes outside
`range φ × range ψ`, then `M'`, `M` share identical `rank`, `weakNonnegRank`, `covRank`,
and `nonnegRank`. -/
theorem zeroExtension_rank_measures_eq {X X' Y Y' F : Type} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Matrix X Y F) (M' : Matrix X' Y' F) (φ : X → X') (ψ : Y → Y')
    (hsub : M'.submatrix φ ψ = M)
    (hzero : ∀ x' y', (¬ ∃ x, φ x = x') ∨ (¬ ∃ y, ψ y = y') → M' x' y' = 0)
    (hnn : ∀ x y, 0 ≤ M x y) :
    M'.rank = M.rank ∧
    weakNonnegRank M' = weakNonnegRank M ∧
    covRank M' = covRank M ∧
    nonnegRank M' = nonnegRank M := by
  classical
  have liftW : ∀ {r : Nat}, HasWeakNonnegRank M r → HasWeakNonnegRank M' r := by
    rintro r ⟨u, v, hsupp, hM⟩
    let u' : Fin r → X' → F := fun t x' => if hx : ∃ x, φ x = x' then u t hx.choose else 0
    let v' : Fin r → Y' → F := fun t y' => if hy : ∃ y, ψ y = y' then v t hy.choose else 0
    refine ⟨u', v', ?_, ?_⟩
    · intro t x' y' hxy
      dsimp only [u', v'] at hxy
      split_ifs at hxy with hx hy
      · have hne : M hx.choose hy.choose ≠ 0 := hsupp t hx.choose hy.choose hxy
        have hm := congrFun (congrFun hsub hx.choose) hy.choose
        simp only [Matrix.submatrix_apply] at hm
        rw [← hx.choose_spec, ← hy.choose_spec]
        exact hm.symm ▸ hne
      · simp at hxy
      · simp at hxy
      · simp at hxy
    · ext x' y'
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, u', v']
      by_cases hx : ∃ x, φ x = x'
      · by_cases hy : ∃ y, ψ y = y'
        · simp only [hx, hy, ↓reduceDIte]
          have hm := congrFun (congrFun hsub hx.choose) hy.choose
          simp only [Matrix.submatrix_apply] at hm
          rw [hx.choose_spec, hy.choose_spec] at hm
          rw [hm, hM]
          simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
        · simp only [hx, hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
          exact hzero x' y' (Or.inr hy)
      · simp only [hx, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
        exact hzero x' y' (Or.inl hx)
  have liftC : ∀ {r : Nat}, HasMatrixRectCover M r → HasMatrixRectCover M' r := by
    rintro r ⟨A, B, hsupp, hcov⟩
    refine ⟨fun t x' => ∃ x, φ x = x' ∧ A t x, fun t y' => ∃ y, ψ y = y' ∧ B t y, ?_, ?_⟩
    · rintro t x' y' ⟨x, rfl, hAx⟩ ⟨y, rfl, hBy⟩
      have hm := congrFun (congrFun hsub x) y
      simp only [Matrix.submatrix_apply] at hm
      exact hm.symm ▸ hsupp t x y hAx hBy
    · intro x' y' hne
      have hx : ∃ x, φ x = x' := by
        by_contra hno
        exact hne (hzero x' y' (Or.inl hno))
      have hy : ∃ y, ψ y = y' := by
        by_contra hno
        exact hne (hzero x' y' (Or.inr hno))
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      have hm := congrFun (congrFun hsub x) y
      simp only [Matrix.submatrix_apply] at hm
      obtain ⟨t, hAx, hBy⟩ := hcov x y (hm ▸ hne)
      exact ⟨t, ⟨x, rfl, hAx⟩, ⟨y, rfl, hBy⟩⟩
  have liftNN : ∀ {r : Nat}, HasNonnegRank M r → HasNonnegRank M' r := by
    rintro r ⟨u, v, hu, hv, hM⟩
    let u' : Fin r → X' → F := fun t x' => if hx : ∃ x, φ x = x' then u t hx.choose else 0
    let v' : Fin r → Y' → F := fun t y' => if hy : ∃ y, ψ y = y' then v t hy.choose else 0
    refine ⟨u', v', ?_, ?_, ?_⟩
    · intro t x'
      dsimp only [u']
      split_ifs with hx
      · exact hu t hx.choose
      · exact le_rfl
    · intro t y'
      dsimp only [v']
      split_ifs with hy
      · exact hv t hy.choose
      · exact le_rfl
    · ext x' y'
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, u', v']
      by_cases hx : ∃ x, φ x = x'
      · by_cases hy : ∃ y, ψ y = y'
        · simp only [hx, hy, ↓reduceDIte]
          have hm := congrFun (congrFun hsub hx.choose) hy.choose
          simp only [Matrix.submatrix_apply] at hm
          rw [hx.choose_spec, hy.choose_spec] at hm
          rw [hm, hM]
          simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
        · simp only [hx, hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
          exact hzero x' y' (Or.inr hy)
      · simp only [hx, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
        exact hzero x' y' (Or.inl hx)
  have liftF : ∀ {r : Nat}, HasFactorRank M r → HasFactorRank M' r := by
    rintro r ⟨u, v, hM⟩
    let u' : Fin r → X' → F := fun t x' => if hx : ∃ x, φ x = x' then u t hx.choose else 0
    let v' : Fin r → Y' → F := fun t y' => if hy : ∃ y, ψ y = y' then v t hy.choose else 0
    refine ⟨u', v', ?_⟩
    ext x' y'
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, u', v']
    by_cases hx : ∃ x, φ x = x'
    · by_cases hy : ∃ y, ψ y = y'
      · simp only [hx, hy, ↓reduceDIte]
        have hm := congrFun (congrFun hsub hx.choose) hy.choose
        simp only [Matrix.submatrix_apply] at hm
        rw [hx.choose_spec, hy.choose_spec] at hm
        rw [hm, hM]
        simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
      · simp only [hx, hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
        exact hzero x' y' (Or.inr hy)
    · simp only [hx, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      exact hzero x' y' (Or.inl hx)
  have hrank_le : M'.rank ≤ M.rank :=
    Matrix.rank_le_of_hasFactorRank (liftF (hasFactorRank_of_rank M))
  have hrank_ge : M.rank ≤ M'.rank := by
    rw [← hsub]
    obtain ⟨u, v, hM'⟩ := hasFactorRank_of_rank M'
    exact Matrix.rank_le_of_hasFactorRank ⟨fun t x => u t (φ x), fun t y => v t (ψ y), by
      ext x y; simp [hM', Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]⟩
  have hw_eq : weakNonnegRank M' = weakNonnegRank M := by
    apply le_antisymm
    · exact weakNonnegRankPair_le_of (liftW (weakNonnegRank_spec M).1)
    · calc weakNonnegRank M = weakNonnegRank (M'.submatrix φ ψ) := by rw [hsub]
        _ ≤ weakNonnegRank M' := weakNonnegRank_submatrix_le M' φ ψ
  have hc_eq : covRank M' = covRank M := by
    apply le_antisymm
    · exact covPairRank_le_of (liftC (covRank_spec M).1)
    · calc covRank M = covRank (M'.submatrix φ ψ) := by rw [hsub]
        _ ≤ covRank M' := covRank_submatrix_le M' φ ψ
  have hnn_eq : nonnegRank M' = nonnegRank M := by
    apply le_antisymm
    · exact nonnegRank_le_of_hasNonnegRank (liftNN (nonnegRank_spec M hnn).1)
    · have hnn' : ∀ x' y', 0 ≤ M' x' y' := by
        intro x' y'
        by_cases hx : ∃ x, φ x = x'
        · by_cases hy : ∃ y, ψ y = y'
          · obtain ⟨x, rfl⟩ := hx
            obtain ⟨y, rfl⟩ := hy
            have hm := congrFun (congrFun hsub x) y
            simp only [Matrix.submatrix_apply] at hm
            rw [hm]
            exact hnn x y
          · rw [hzero x' y' (Or.inr hy)]
        · rw [hzero x' y' (Or.inl hx)]
      calc nonnegRank M = nonnegRank (M'.submatrix φ ψ) := by rw [hsub]
        _ ≤ nonnegRank M' := nonnegRank_submatrix_le M' hnn' φ ψ
  exact ⟨le_antisymm hrank_le hrank_ge, hw_eq, hc_eq, hnn_eq⟩

/-- **Fooling-Set Cover Lower Bound (`covPairRank_ge_of_foolingSet`):**
if `k` entries `(xs t, ys t)` are nonzero in `M` while every distinct pair `t₁ ≠ t₂` has an
off-diagonal zero in `S`, then `k ≤ cov(M, S)`. -/
theorem covPairRank_ge_of_foolingSet {X Y F : Type} [Fintype X] [DecidableEq X] [Zero F]
    {M S : Matrix X Y F} (hsupp : ∀ x y, M x y ≠ 0 → S x y ≠ 0)
    {k : Nat} (xs : Fin k → X) (ys : Fin k → Y)
    (hnz : ∀ t : Fin k, M (xs t) (ys t) ≠ 0)
    (hcross : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → S (xs t₁) (ys t₂) = 0 ∨ S (xs t₂) (ys t₁) = 0) :
    k ≤ covPairRank M S := by
  classical
  obtain ⟨A, B, hS, hcov⟩ := (covPairRank_spec M S hsupp).1
  choose f hfA hfB using fun t : Fin k => hcov (xs t) (ys t) (hnz t)
  have hinj : Function.Injective f := by
    intro t₁ t₂ heq
    by_contra hne
    rcases hcross t₁ t₂ hne with h0 | h0
    · exact hS (f t₁) (xs t₁) (ys t₂) (hfA t₁) (heq ▸ hfB t₂) h0
    · exact hS (f t₂) (xs t₂) (ys t₁) (hfA t₂) (heq.symm ▸ hfB t₁) h0
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- The `4 × 4` Cohen–Rothblum separation matrix `R` from Section 2.1 of TR19-100. -/
def cohenRothblumR (F : Type) [Zero F] [One F] : Matrix (Fin 4) (Fin 4) F :=
  !![1, 0, 1, 0;
     0, 1, 0, 1;
     0, 1, 1, 0;
     1, 0, 0, 1]

/-- Over every field `F`, `cohenRothblumR` has field rank `3`. -/
theorem cohenRothblumR_rank (F : Type) [Field F] : (cohenRothblumR F).rank = 3 := by
  have hle : (cohenRothblumR F).rank ≤ 3 := by
    refine Matrix.rank_le_of_hasFactorRank ⟨fun t x =>
        if t.val = 0 then (if x = 0 ∨ x = 3 then 1 else 0)
        else if t.val = 1 then (if x = 1 ∨ x = 3 then 1 else 0)
        else (if x = 2 then 1 else if x = 3 then -1 else 0),
      fun t y =>
        if t.val = 0 then (if y = 0 ∨ y = 2 then 1 else 0)
        else if t.val = 1 then (if y = 1 ∨ y = 3 then 1 else 0)
        else (if y = 1 ∨ y = 2 then 1 else 0), ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;> simp [cohenRothblumR, Fin.sum_univ_three, Matrix.vecMulVec_apply]
  have hge : 3 ≤ (cohenRothblumR F).rank := by
    let φ : Fin 3 → Fin 4 := Fin.castSucc
    let ψ : Fin 3 → Fin 4 := Fin.castSucc
    have hdet : ((cohenRothblumR F).submatrix φ ψ).det = 1 := by
      rw [Matrix.det_fin_three]
      simp [cohenRothblumR, φ, ψ]
    have hunit : IsUnit ((cohenRothblumR F).submatrix φ ψ).det := by rw [hdet]; exact isUnit_one
    have hr3 : ((cohenRothblumR F).submatrix φ ψ).rank = 3 := by
      simpa only [Fintype.card_fin] using
        Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
    calc 3 = ((cohenRothblumR F).submatrix φ ψ).rank := hr3.symm
      _ ≤ (cohenRothblumR F).rank := by
          have hfr := hasFactorRank_of_rank (cohenRothblumR F)
          obtain ⟨u, v, hM⟩ := hfr
          exact Matrix.rank_le_of_hasFactorRank ⟨fun t x => u t (φ x), fun t y => v t (ψ y), by
            ext x y; simp [hM, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]⟩
  omega

/-- Over every ordered field `F`, `cohenRothblumR` realizes the strict separation
`rk R = 3 < 4 = cov R = rkw R = rk+ R`. -/
theorem cohenRothblumR_rank_vs_cov_sep (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (cohenRothblumR F).rank = 3 ∧
    covRank (cohenRothblumR F) = 4 ∧
    weakNonnegRank (cohenRothblumR F) = 4 ∧
    nonnegRank (cohenRothblumR F) = 4 := by
  have hcov_ge : 4 ≤ covRank (cohenRothblumR F) := by
    refine covPairRank_ge_of_foolingSet (fun _ _ h => h) id id ?_ ?_
    · intro t
      fin_cases t <;> simp [cohenRothblumR]
    · intro t₁ t₂ hne
      fin_cases t₁ <;> fin_cases t₂ <;> simp_all [cohenRothblumR]
  have hnn : ∀ x y : Fin 4, 0 ≤ cohenRothblumR F x y := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [cohenRothblumR]
  have hnn_le : nonnegRank (cohenRothblumR F) ≤ 4 := by
    simpa only [Fintype.card_fin] using (nonnegRank_spec (cohenRothblumR F) hnn).2
  have hcov_le_w : covRank (cohenRothblumR F) ≤ weakNonnegRank (cohenRothblumR F) :=
    prop2_covRank_le_weakNonnegRank _
  have hw_le_nn : weakNonnegRank (cohenRothblumR F) ≤ nonnegRank (cohenRothblumR F) :=
    prop2_weakNonnegRank_le_nonnegRank _ hnn
  refine ⟨cohenRothblumR_rank F, by omega, by omega, by omega⟩

/-! ## Section 2: Monotone and Weakly Monotone `NCABP`s, `Prop 1`, and `Prop 3` -/

/-- Monotonicity (`Definition 2`): every endpoint and edge weight in `B` is nonnegative. -/
def IsMonotoneNCABP {F : Type*} [Semiring F] [LE F] {n d : Nat} (B : NCABP F n d) : Prop :=
  (∀ q, 0 ≤ B.init q) ∧
  (∀ q, 0 ≤ B.final q) ∧
  (∀ (k : Nat) (hk : k < d) (i : Fin n) p q, 0 ≤ B.edge k hk i p q)

/-- Predicate stating that vertex path `q : ∀ k, Fin (B.width k)` along word `w : Fin d → Fin n`
carries nonzero weight at every endpoint and edge transition. -/
def ncAbpPathNonzero {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    (q : ∀ k : Fin (d + 1), Fin (B.width k)) (w : Fin d → Fin n) : Prop :=
  B.init (q ⟨0, Nat.zero_lt_succ d⟩) ≠ 0 ∧
  B.final (q ⟨d, Nat.lt_succ_self d⟩) ≠ 0 ∧
  ∀ (k : Nat) (hk : k < d),
    B.edge k hk (w ⟨k, hk⟩) (q ⟨k, Nat.lt_succ_of_lt hk⟩) (q ⟨k + 1, Nat.succ_lt_succ hk⟩) ≠ 0

/-- Weak monotonicity (`Definition 4`): every monomial produced along a nonzero path from layer `0`
to layer `d` appears with nonzero coefficient in `B.evalPoly`. -/
def IsWeaklyMonotoneNCABP {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d) : Prop :=
  ∀ (q : ∀ k : Fin (d + 1), Fin (B.width k)) (w : Fin d → Fin n),
    ncAbpPathNonzero B q w → ncCoeff (List.ofFn w) B.evalPoly ≠ 0

/-- Minimum total size of a monotone `NCABP F n d` computing `f`. -/
noncomputable def minMonNCABPSize (F : Type*) [Semiring F] [LE F] {n : Nat}
    (d : Nat) (f : NCPoly F n) : Nat :=
  sInf { s : Nat | ∃ B : NCABP F n d, IsMonotoneNCABP B ∧ B.evalPoly = f ∧ B.totalSize = s }

/-- Minimum total size of a weakly monotone `NCABP F n d` computing `f`. -/
noncomputable def minWeakMonNCABPSize (F : Type*) [Semiring F] {n : Nat}
    (d : Nat) (f : NCPoly F n) : Nat :=
  sInf { s : Nat | ∃ B : NCABP F n d, IsWeaklyMonotoneNCABP B ∧ B.evalPoly = f ∧ B.totalSize = s }

/-- Minimum layer-`i` width over all weakly monotone `NCABP F n d`s computing `f`. -/
noncomputable def minWeakMonNCABPWidth (F : Type*) [Semiring F] {n : Nat}
    (d : Nat) (i : Fin (d + 1)) (f : NCPoly F n) : Nat :=
  sInf { w : Nat | ∃ B : NCABP F n d, IsWeaklyMonotoneNCABP B ∧ B.evalPoly = f ∧ B.width i = w }

/-- Minimum layer-`i` width over all monotone `NCABP F n d`s computing `f`. -/
noncomputable def minMonNCABPWidth (F : Type*) [Semiring F] [LE F] {n : Nat}
    (d : Nat) (i : Fin (d + 1)) (f : NCPoly F n) : Nat :=
  sInf { w : Nat | ∃ B : NCABP F n d, IsMonotoneNCABP B ∧ B.evalPoly = f ∧ B.width i = w }

/-- Endpoint compression preserves `IsMonotoneNCABP` over any ordered semiring. -/
theorem isMonotoneNCABP_compressEndpoints {F : Type*} [Semiring F] [PartialOrder F]
    [IsOrderedRing F] {n d : Nat} (hd : 1 ≤ d) {B : NCABP F n d}
    (hB : IsMonotoneNCABP B) : IsMonotoneNCABP (B.compressEndpoints hd) := by
  obtain ⟨hi, hf, he⟩ := hB
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          refine ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun k hk i p q => ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0
          dsimp only [NCABP.compressEndpoints]
          erw [Matrix.of_apply]
          simp only [dotProduct, mulVec]
          refine Finset.sum_nonneg fun p' _ => mul_nonneg (hi p') ?_
          exact Finset.sum_nonneg fun q' _ => mul_nonneg (he 0 hk i p' q') (hf q')
      | succ m' =>
          refine ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun k hk i p q => ?_⟩
          dsimp only [NCABP.compressEndpoints]
          split_ifs <;> erw [Matrix.of_apply]
          · simp only [vecMul, dotProduct, Function.comp_apply]
            exact Finset.sum_nonneg fun r _ => mul_nonneg (hi _) (he k hk i _ _)
          · simp only [mulVec, dotProduct, Function.comp_apply]
            exact Finset.sum_nonneg fun r _ => mul_nonneg (he k hk i _ _) (hf _)
          · exact he k hk i _ _

private theorem evalPrefix_nonneg {F : Type*} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n d : Nat} (B : NCABP F n d) (hB : IsMonotoneNCABP B) :
    ∀ (k : Nat) (hk : k ≤ d) (u : Fin k → Fin n) q₀ qk,
      0 ≤ B.evalPrefix k hk u q₀ qk
  | 0, _, _, q₀, qk => by
      simp only [NCABP.evalPrefix, Matrix.one_apply]
      split_ifs <;> [exact zero_le_one; exact le_rfl]
  | k + 1, hk, u, q₀, qk => by
      simp only [NCABP.evalPrefix, Matrix.mul_apply]
      refine Finset.sum_nonneg fun r _ => ?_
      exact mul_nonneg (evalPrefix_nonneg B hB k (Nat.le_of_succ_le hk) _ q₀ r)
        (hB.2.2 k hk (u ⟨k, Nat.lt_succ_self k⟩) r qk)

private theorem evalPrefix_pos_of_path {F : Type*} [Semiring F] [PartialOrder F]
    [IsStrictOrderedRing F] {n d : Nat} (B : NCABP F n d) (hB : IsMonotoneNCABP B) :
    ∀ (k : Nat) (hk : k ≤ d) (w : Fin k → Fin n)
      (q : ∀ j : Fin (k + 1), Fin (B.width ⟨j.val, by omega⟩)),
      (∀ (j : Nat) (hj : j < k),
        B.edge j (by omega) (w ⟨j, hj⟩) (q ⟨j, by omega⟩) (q ⟨j + 1, by omega⟩) ≠ 0) →
      0 < B.evalPrefix k hk w (q ⟨0, Nat.zero_lt_succ k⟩) (q ⟨k, Nat.lt_succ_self k⟩)
  | 0, _, _, q, _ => by
      simp only [NCABP.evalPrefix, Matrix.one_apply, ↓reduceIte]
      exact zero_lt_one
  | k + 1, hk, w, q, hstep => by
      have ih := evalPrefix_pos_of_path B hB k (Nat.le_of_succ_le hk) (fun j => w j.castSucc)
        (fun j => q j.castSucc) (fun j hj => by simpa using hstep j (Nat.lt_succ_of_lt hj))
      have he_pos :
          0 < B.edge k hk (w ⟨k, Nat.lt_succ_self k⟩)
            (q ⟨k, by omega⟩) (q ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) :=
        lt_of_le_of_ne (hB.2.2 k hk _ _ _) (Ne.symm (hstep k (Nat.lt_succ_self k)))
      have hterm_pos :
          0 < B.evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc)
                (q ⟨0, Nat.zero_lt_succ (k + 1)⟩) (q ⟨k, by omega⟩) *
              B.edge k hk (w ⟨k, Nat.lt_succ_self k⟩)
                (q ⟨k, by omega⟩) (q ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) :=
        mul_pos ih he_pos
      simp only [NCABP.evalPrefix, Matrix.mul_apply]
      have hle := Finset.single_le_sum
        (fun r _ => mul_nonneg
          (evalPrefix_nonneg B hB k (Nat.le_of_succ_le hk) (fun j => w j.castSucc)
            (q ⟨0, Nat.zero_lt_succ (k + 1)⟩) r)
          (hB.2.2 k hk (w ⟨k, Nat.lt_succ_self k⟩) r (q ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)))
        (Finset.mem_univ (q ⟨k, by omega⟩))
      exact lt_of_lt_of_le hterm_pos hle

/-- Every monotone `NCABP` over a strict ordered ring is weakly monotone. -/
theorem isMonotoneNCABP_implies_isWeaklyMonotoneNCABP {F : Type*} [Semiring F] [PartialOrder F]
    [IsStrictOrderedRing F] {n d : Nat} {B : NCABP F n d} (hB : IsMonotoneNCABP B) :
    IsWeaklyMonotoneNCABP B := by
  intro q w hpath
  rw [NCABP.ncCoeff_evalPoly_ofFn, NCABP.evalWordCoeff]
  have h0_pos : 0 < B.init (q ⟨0, Nat.zero_lt_succ d⟩) :=
    lt_of_le_of_ne (hB.1 _) (Ne.symm hpath.1)
  have hd_pos : 0 < B.final (q ⟨d, Nat.lt_succ_self d⟩) :=
    lt_of_le_of_ne (hB.2.1 _) (Ne.symm hpath.2.1)
  have hev_pos := evalPrefix_pos_of_path B hB d (le_refl d) w (fun j => q j) hpath.2.2
  have hmul_pos : 0 < B.init (q ⟨0, Nat.zero_lt_succ d⟩) *
      (B.evalPrefix d (le_refl d) w (q ⟨0, Nat.zero_lt_succ d⟩) (q ⟨d, Nat.lt_succ_self d⟩) *
        B.final (q ⟨d, Nat.lt_succ_self d⟩)) :=
    mul_pos h0_pos (mul_pos hev_pos hd_pos)
  have hterm_le :
      B.init (q ⟨0, Nat.zero_lt_succ d⟩) *
        (B.evalPrefix d (le_refl d) w (q ⟨0, Nat.zero_lt_succ d⟩) (q ⟨d, Nat.lt_succ_self d⟩) *
          B.final (q ⟨d, Nat.lt_succ_self d⟩)) ≤
      dotProduct B.init (B.evalPrefix d (le_refl d) w *ᵥ B.final) := by
    simp only [dotProduct, mulVec]
    have hinner :
        B.evalPrefix d (le_refl d) w (q ⟨0, Nat.zero_lt_succ d⟩) (q ⟨d, Nat.lt_succ_self d⟩) *
          B.final (q ⟨d, Nat.lt_succ_self d⟩) ≤
        ∑ j, B.evalPrefix d (le_refl d) w (q ⟨0, Nat.zero_lt_succ d⟩) j * B.final j :=
      Finset.single_le_sum (fun j _ =>
        mul_nonneg (evalPrefix_nonneg B hB d (le_refl d) w _ j) (hB.2.1 j))
        (Finset.mem_univ (q ⟨d, Nat.lt_succ_self d⟩))
    have hleft := mul_le_mul_of_nonneg_left hinner (hB.1 (q ⟨0, Nat.zero_lt_succ d⟩))
    have houter :
        B.init (q ⟨0, Nat.zero_lt_succ d⟩) *
          ∑ j, B.evalPrefix d (le_refl d) w (q ⟨0, Nat.zero_lt_succ d⟩) j * B.final j ≤
        ∑ i, B.init i * ∑ j, B.evalPrefix d (le_refl d) w i j * B.final j :=
      Finset.single_le_sum (fun i _ =>
        mul_nonneg (hB.1 i) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (evalPrefix_nonneg B hB d (le_refl d) w i j) (hB.2.1 j)))
        (Finset.mem_univ (q ⟨0, Nat.zero_lt_succ d⟩))
    exact le_trans hleft houter
  exact ne_of_gt (lt_of_lt_of_le hmul_pos hterm_le)

private theorem evalSeg_nonneg {F : Type*} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n d : Nat} (B : NCABP F n d) (hB : IsMonotoneNCABP B) (k : Nat) :
    ∀ (m : Nat) (hkm : k + m ≤ d) (v : Fin m → Fin n) q₁ q₂,
      0 ≤ B.evalSeg k m hkm v q₁ q₂
  | 0, _, _, q₁, q₂ => by
      simp only [NCABP.evalSeg, Matrix.one_apply]
      split_ifs <;> [exact zero_le_one; exact le_rfl]
  | m + 1, hkm, v, q₁, q₂ => by
      simp only [NCABP.evalSeg, Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ =>
        mul_nonneg (evalSeg_nonneg B hB k m (by omega) _ q₁ r)
          (hB.2.2 (k + m) hkm (v ⟨m, Nat.lt_succ_self m⟩) r q₂)

/-- `prefixMat` and `suffixMat` of a monotone `NCABP` are entrywise nonnegative. -/
theorem prefixMat_suffixMat_nonneg {F : Type*} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n d : Nat} (B : NCABP F n d) (hB : IsMonotoneNCABP B) (k : Nat) (hk : k ≤ d) :
    (∀ u q, 0 ≤ B.prefixMat k hk u q) ∧ (∀ q v, 0 ≤ B.suffixMat k hk q v) := by
  refine ⟨fun u q => ?_, fun q v => ?_⟩
  · simp only [NCABP.prefixMat, NCABP.prefixVec, vecMul, dotProduct]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hB.1 p) (evalPrefix_nonneg B hB k hk u p q)
  · simp only [NCABP.suffixMat, NCABP.suffixVec, mulVec, dotProduct]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (evalSeg_nonneg B hB k (d - k) (by omega) v q p)
      (hB.2.1 _)

/-- **Proposition 1 (lower bound direction):** every monotone `NCABP` computing `f` has
`nonnegRank (nisanMat f d k) ≤ B.width k` at every layer `k`, and total size at least
`∑ k, nonnegRank (nisanMat f d k)`. -/
theorem prop1_monotone_width_ge_nonnegRank {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n d : Nat} (B : NCABP F n d) (hB : IsMonotoneNCABP B)
    {f : NCPoly F n} (hf : B.evalPoly = f) :
    (∀ k : Fin (d + 1), nonnegRank (nisanMat f d k.val) ≤ B.width k) ∧
    ∑ k : Fin (d + 1), nonnegRank (nisanMat f d k.val) ≤ B.totalSize := by
  have hlayer : ∀ k : Fin (d + 1), nonnegRank (nisanMat f d k.val) ≤ B.width k := by
    intro k
    have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    have hnn := prefixMat_suffixMat_nonneg B hB k.val hk
    refine nonnegRank_le_of_hasNonnegRank
      ⟨fun q u => B.prefixMat k.val hk u q, fun q v => B.suffixMat k.val hk q v,
        fun q u => hnn.1 u q, fun q v => hnn.2 q v, ?_⟩
    rw [← hf, nisanMat_evalPoly_eq_mul B k.val hk]
    ext u v
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact ⟨hlayer, Finset.sum_le_sum fun k _ => hlayer k⟩

private theorem dep_fin_val_eq {α : Type*} {w : α → Nat} {f : ∀ a, Fin (w a)}
    {a₁ a₂ : α} (h : a₁ = a₂) : (f a₁).val = (f a₂).val := by
  subst h; rfl

private theorem ncabp_edge_congr {F : Type*} {n d : Nat} (B : NCABP F n d)
    {k₁ k₂ : Nat} (hk₁ : k₁ < d) (hk₂ : k₂ < d) (heq : k₁ = k₂)
    {a₁ a₂ : Fin n} (ha : a₁ = a₂)
    {p₁ : Fin (B.width ⟨k₁, by omega⟩)} {p₂ : Fin (B.width ⟨k₂, by omega⟩)}
    (hp : p₁.val = p₂.val)
    {q₁ : Fin (B.width ⟨k₁ + 1, by omega⟩)} {q₂ : Fin (B.width ⟨k₂ + 1, by omega⟩)}
    (hq : q₁.val = q₂.val) :
    B.edge k₁ hk₁ a₁ p₁ q₁ = B.edge k₂ hk₂ a₂ p₂ q₂ := by
  subst heq; subst ha
  have hp' : p₁ = p₂ := Fin.ext hp
  have hq' : q₁ = q₂ := Fin.ext hq
  subst hp'; subst hq'; rfl

private theorem ncabp_evalSeg_congr {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d)
    {k₁ k₂ m₁ m₂ : Nat} (hkm₁ : k₁ + m₁ ≤ d) (hkm₂ : k₂ + m₂ ≤ d)
    (hk : k₁ = k₂) (hm : m₁ = m₂)
    {v₁ : Fin m₁ → Fin n} {v₂ : Fin m₂ → Fin n}
    (hv : ∀ (t : Nat) (ht₁ : t < m₁) (ht₂ : t < m₂), v₁ ⟨t, ht₁⟩ = v₂ ⟨t, ht₂⟩)
    {p₁ : Fin (B.width ⟨k₁, by omega⟩)} {p₂ : Fin (B.width ⟨k₂, by omega⟩)}
    (hp : p₁.val = p₂.val)
    {q₁ : Fin (B.width ⟨k₁ + m₁, by omega⟩)} {q₂ : Fin (B.width ⟨k₂ + m₂, by omega⟩)}
    (hq : q₁.val = q₂.val) :
    B.evalSeg k₁ m₁ hkm₁ v₁ p₁ q₁ = B.evalSeg k₂ m₂ hkm₂ v₂ p₂ q₂ := by
  subst hk; subst hm
  have hv' : v₁ = v₂ := funext fun t => hv t.val t.isLt t.isLt
  subst hv'
  have hp' : p₁ = p₂ := Fin.ext hp
  have hq' : q₁ = q₂ := Fin.ext hq
  subst hp'; subst hq'; rfl

private abbrev reindexWord {n a b : Nat} (h : a = b) (w : Fin b → Fin n) : Fin a → Fin n :=
  w ∘ Fin.cast h

private theorem exists_prefixPath_of_evalPrefix_ne_zero {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) :
    ∀ (k : Nat) (hk : k ≤ d) (u : Fin k → Fin n)
      (q₀ : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩))
      (qk : Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)),
      B.evalPrefix k hk u q₀ qk ≠ 0 →
      ∃ q : ∀ j : Fin (k + 1), Fin (B.width ⟨j.val, by omega⟩),
        q ⟨0, Nat.zero_lt_succ k⟩ = q₀ ∧
        q ⟨k, Nat.lt_succ_self k⟩ = qk ∧
        ∀ (j : Nat) (hj : j < k),
          B.edge j (by omega) (u ⟨j, hj⟩) (q ⟨j, by omega⟩) (q ⟨j + 1, by omega⟩) ≠ 0
  | 0, _, _, q₀, qk, hne => by
      simp only [NCABP.evalPrefix, Matrix.one_apply] at hne
      split_ifs at hne with h
      · subst h
        refine ⟨fun j => Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) q₀,
          ?_, ?_, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        · apply Fin.ext; rfl
        · apply Fin.ext; rfl
      · exact absurd rfl hne
  | k + 1, hk, u, q₀, qk, hne => by
      simp only [NCABP.evalPrefix, Matrix.mul_apply] at hne
      have hex : ∃ r, B.evalPrefix k (Nat.le_of_succ_le hk) (fun j => u j.castSucc) q₀ r *
          B.edge k hk (u ⟨k, Nat.lt_succ_self k⟩) r qk ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun r _ => hall r)
      obtain ⟨r, hr⟩ := hex
      have hr1 : B.evalPrefix k (Nat.le_of_succ_le hk) (fun j => u j.castSucc) q₀ r ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hr; exact hr rfl
      have hr2 : B.edge k hk (u ⟨k, Nat.lt_succ_self k⟩) r qk ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr; exact hr rfl
      obtain ⟨q', hq0, hqk, hstep⟩ := exists_prefixPath_of_evalPrefix_ne_zero B k
        (Nat.le_of_succ_le hk) (fun j => u j.castSucc) q₀ r hr1
      refine ⟨fun j => if hj : j.val ≤ k then
            Fin.cast (congrArg B.width (Fin.ext rfl)) (q' ⟨j.val, Nat.lt_succ_of_le hj⟩)
          else
            Fin.cast (congrArg B.width (Fin.ext (by dsimp; have := j.isLt; omega))) qk,
        ?_, ?_, ?_⟩
      · simp only [Nat.zero_le, ↓reduceDIte]
        apply Fin.ext; exact congrArg Fin.val hq0
      · have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [hnot, ↓reduceDIte]
        apply Fin.ext; rfl
      · intro j hj
        by_cases hjk : j < k
        · have hj1 : j ≤ k := Nat.le_of_lt hjk
          have hj2 : j + 1 ≤ k := hjk
          simp only [hj1, hj2, ↓reduceDIte]
          exact hstep j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          have hj1 : j ≤ j := le_rfl
          have hj2 : ¬ (j + 1 ≤ j) := by omega
          simp only [hj1, hj2, ↓reduceDIte]
          have hq1 : (Fin.cast (congrArg B.width (Fin.ext rfl))
              (q' ⟨j, Nat.lt_succ_of_le hj1⟩)).val = r.val := congrArg Fin.val hqk
          have he :
              B.edge j (by omega) (u ⟨j, hj⟩)
                (Fin.cast (congrArg B.width (Fin.ext rfl)) (q' ⟨j, Nat.lt_succ_of_le hj1⟩))
                (Fin.cast (congrArg B.width (Fin.ext rfl)) qk) =
              B.edge j hk (u ⟨j, Nat.lt_succ_self j⟩) r qk :=
            ncabp_edge_congr B (by omega) hk rfl rfl hq1 rfl
          rw [he]
          exact hr2

private theorem exists_suffixPath_of_evalSeg_ne_zero {F : Type*} [Semiring F] {n d : Nat}
    (B : NCABP F n d) (k : Nat) :
    ∀ (m : Nat) (hkm : k + m ≤ d) (v : Fin m → Fin n)
      (qk : Fin (B.width ⟨k, by omega⟩))
      (qm : Fin (B.width ⟨k + m, by omega⟩)),
      B.evalSeg k m hkm v qk qm ≠ 0 →
      ∃ q : ∀ j : Fin (m + 1), Fin (B.width ⟨k + j.val, by omega⟩),
        q ⟨0, Nat.zero_lt_succ m⟩ = qk ∧
        q ⟨m, Nat.lt_succ_self m⟩ = qm ∧
        ∀ (j : Nat) (hj : j < m),
          B.edge (k + j) (by omega) (v ⟨j, hj⟩) (q ⟨j, by omega⟩) (q ⟨j + 1, by omega⟩) ≠ 0
  | 0, _, _, qk, qm, hne => by
      simp only [NCABP.evalSeg, Matrix.one_apply] at hne
      split_ifs at hne with h
      · refine ⟨fun j => Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) qk,
          ?_, ?_, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        · apply Fin.ext; rfl
        · apply Fin.ext; simpa using congrArg Fin.val h
      · exact absurd rfl hne
  | m + 1, hkm, v, qk, qm, hne => by
      simp only [NCABP.evalSeg, Matrix.mul_apply] at hne
      have hex : ∃ r, B.evalSeg k m (by omega) (fun j => v j.castSucc) qk r *
          B.edge (k + m) hkm (v ⟨m, Nat.lt_succ_self m⟩) r qm ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun r _ => hall r)
      obtain ⟨r, hr⟩ := hex
      have hr1 : B.evalSeg k m (by omega) (fun j => v j.castSucc) qk r ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hr; exact hr rfl
      have hr2 : B.edge (k + m) hkm (v ⟨m, Nat.lt_succ_self m⟩) r qm ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr; exact hr rfl
      obtain ⟨q', hq0, hqm, hstep⟩ := exists_suffixPath_of_evalSeg_ne_zero B k m (by omega)
        (fun j => v j.castSucc) qk r hr1
      refine ⟨fun j => if hj : j.val ≤ m then
            Fin.cast (congrArg B.width (Fin.ext rfl)) (q' ⟨j.val, Nat.lt_succ_of_le hj⟩)
          else
            Fin.cast (congrArg B.width (Fin.ext (by dsimp; have := j.isLt; omega))) qm,
        ?_, ?_, ?_⟩
      · simp only [Nat.zero_le, ↓reduceDIte]
        apply Fin.ext; exact congrArg Fin.val hq0
      · have hnot : ¬ (m + 1 ≤ m) := by omega
        simp only [hnot, ↓reduceDIte]
        apply Fin.ext; rfl
      · intro j hj
        by_cases hjm : j < m
        · have hj1 : j ≤ m := Nat.le_of_lt hjm
          have hj2 : j + 1 ≤ m := hjm
          simp only [hj1, hj2, ↓reduceDIte]
          exact hstep j hjm
        · have hjeq : j = m := by omega
          subst hjeq
          have hj1 : j ≤ j := le_rfl
          have hj2 : ¬ (j + 1 ≤ j) := by omega
          simp only [hj1, hj2, ↓reduceDIte]
          have hq1 : (Fin.cast (congrArg B.width (Fin.ext rfl))
              (q' ⟨j, Nat.lt_succ_of_le hj1⟩)).val = r.val := congrArg Fin.val hqm
          have hkj : k + j < d := by omega
          have he :
              B.edge (k + j) hkj (v ⟨j, hj⟩)
                (Fin.cast (congrArg B.width (Fin.ext rfl)) (q' ⟨j, Nat.lt_succ_of_le hj1⟩))
                (Fin.cast (congrArg B.width (Fin.ext rfl)) qm) =
              B.edge (k + j) hkm (v ⟨j, Nat.lt_succ_self j⟩) r qm :=
            ncabp_edge_congr B hkj hkm rfl rfl hq1 rfl
          rw [he]
          exact hr2

/-- **Proposition 3 (lower bound direction):** over every field `F`, any weakly monotone `NCABP`
computing `f` satisfies `weakNonnegRank (nisanMat f d k) ≤ B.width k` at every layer `k`, and
`∑ k, weakNonnegRank (nisanMat f d k) ≤ B.totalSize`. -/
theorem prop3_weaklyMonotone_width_ge_weakNonnegRank {F : Type} [Field F] {n d : Nat}
    (B : NCABP F n d) (hB : IsWeaklyMonotoneNCABP B) {f : NCPoly F n} (hf : B.evalPoly = f) :
    (∀ k : Fin (d + 1), weakNonnegRank (nisanMat f d k.val) ≤ B.width k) ∧
    ∑ k : Fin (d + 1), weakNonnegRank (nisanMat f d k.val) ≤ B.totalSize := by
  have hlayer : ∀ k : Fin (d + 1), weakNonnegRank (nisanMat f d k.val) ≤ B.width k := by
    intro k
    have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    refine weakNonnegRankPair_le_of
      ⟨fun q u => B.prefixMat k.val hk u q, fun q v => B.suffixMat k.val hk q v, ?_, ?_⟩
    · intro q u v hprod
      have hpu : B.prefixMat k.val hk u q ≠ 0 := left_ne_zero_of_mul hprod
      have hqv : B.suffixMat k.val hk q v ≠ 0 := right_ne_zero_of_mul hprod
      simp only [NCABP.prefixMat, NCABP.prefixVec, vecMul, dotProduct] at hpu
      have hex_p : ∃ q₀, B.init q₀ * B.evalPrefix k.val hk u q₀ q ≠ 0 := by
        by_contra hall; push Not at hall; exact hpu (Finset.sum_eq_zero fun r _ => hall r)
      obtain ⟨q₀, hq₀⟩ := hex_p
      have hinit0 : B.init q₀ ≠ 0 := left_ne_zero_of_mul hq₀
      have heval_p : B.evalPrefix k.val hk u q₀ q ≠ 0 := right_ne_zero_of_mul hq₀
      simp only [NCABP.suffixMat, NCABP.suffixVec, mulVec, dotProduct] at hqv
      have hex_s : ∃ qd, B.evalSeg k.val (d - k.val) (by omega) v q qd *
          B.final (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) qd) ≠ 0 := by
        by_contra hall; push Not at hall; exact hqv (Finset.sum_eq_zero fun r _ => hall r)
      obtain ⟨qd, hqd⟩ := hex_s
      have heval_s : B.evalSeg k.val (d - k.val) (by omega) v q qd ≠ 0 := left_ne_zero_of_mul hqd
      have hfin_d : B.final (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) qd) ≠ 0 :=
        right_ne_zero_of_mul hqd
      obtain ⟨qp, hqp0, hqpk, hstep_p⟩ := exists_prefixPath_of_evalPrefix_ne_zero B k.val hk u q₀ q
        heval_p
      obtain ⟨qs, hqs0, hqsm, hstep_s⟩ := exists_suffixPath_of_evalSeg_ne_zero B k.val (d - k.val)
        (by omega) v q qd heval_s
      have hkd : k.val + (d - k.val) = d := Nat.add_sub_of_le hk
      have hkd_w : B.width ⟨k.val + (d - k.val), by omega⟩ =
          B.width ⟨d, Nat.lt_succ_self d⟩ := congrArg B.width (Fin.ext hkd)
      have hfin_d' : B.final (Fin.cast hkd_w qd) ≠ 0 := by
        simpa using hfin_d
      let w : Fin d → Fin n := fun j => finWordAppend u v (Fin.cast hkd.symm j)
      let qfull : ∀ j : Fin (d + 1), Fin (B.width j) := fun j =>
        if hj : j.val ≤ k.val then
          Fin.cast (congrArg B.width (Fin.ext rfl)) (qp ⟨j.val, Nat.lt_succ_of_le hj⟩)
        else
          Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega)))
            (qs ⟨j.val - k.val, by omega⟩)
      have hpath : ncAbpPathNonzero B qfull w := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [qfull, Nat.zero_le, ↓reduceDIte]
          have hv : (qp ⟨0, Nat.zero_lt_succ k.val⟩).val = q₀.val := congrArg Fin.val hqp0
          have hq0' : Fin.cast (congrArg B.width (Fin.ext rfl))
              (qp ⟨0, Nat.zero_lt_succ k.val⟩) = q₀ := Fin.ext hv
          rw [hq0']; exact hinit0
        · by_cases hkd_le : d ≤ k.val
          · have hkeq : d = k.val := by omega
            have hq_val : (qp ⟨d, Nat.lt_succ_of_le hkd_le⟩).val = q.val :=
              (dep_fin_val_eq (f := fun x : Fin (k.val + 1) => qp x) (Fin.ext hkeq)).trans
                (congrArg Fin.val hqpk)
            have hqd_val : q.val = qd.val := by
              have hs0 := congrArg Fin.val hqs0
              have hsm := congrArg Fin.val hqsm
              have h0eq : (⟨0, Nat.zero_lt_succ (d - k.val)⟩ : Fin (d - k.val + 1)) =
                  ⟨d - k.val, Nat.lt_succ_self (d - k.val)⟩ := Fin.ext (by dsimp; omega)
              exact hs0.symm.trans ((dep_fin_val_eq h0eq).trans hsm)
            have hfeq : qfull ⟨d, Nat.lt_succ_self d⟩ = Fin.cast hkd_w qd := by
              simp only [qfull, hkd_le, ↓reduceDIte]
              exact Fin.ext (hq_val.trans hqd_val)
            rw [hfeq]; exact hfin_d'
          · have hfeq : qfull ⟨d, Nat.lt_succ_self d⟩ = Fin.cast hkd_w qd := by
              simp only [qfull, hkd_le, ↓reduceDIte]
              have hsm' : (qs ⟨d - k.val, by omega⟩).val = qd.val := by
                have hdeq : (⟨d - k.val, by omega⟩ : Fin (d - k.val + 1)) =
                    ⟨d - k.val, Nat.lt_succ_self (d - k.val)⟩ := Fin.ext rfl
                exact (dep_fin_val_eq hdeq).trans (congrArg Fin.val hqsm)
              exact Fin.ext hsm'
            rw [hfeq]; exact hfin_d'
        · intro j hj
          by_cases hjk : j < k.val
          · have hj1 : j ≤ k.val := Nat.le_of_lt hjk
            have hj2 : j + 1 ≤ k.val := hjk
            simp only [qfull, hj1, hj2, ↓reduceDIte]
            have hwj : w ⟨j, hj⟩ = u ⟨j, hjk⟩ := by
              simp [w, finWordAppend, hjk]
            have he :
                B.edge j hj (w ⟨j, hj⟩)
                  (Fin.cast (congrArg B.width (Fin.ext rfl)) (qp ⟨j, Nat.lt_succ_of_le hj1⟩))
                  (Fin.cast (congrArg B.width (Fin.ext rfl)) (qp ⟨j + 1, Nat.lt_succ_of_le hj2⟩)) =
                B.edge j (by omega) (u ⟨j, hjk⟩) (qp ⟨j, Nat.lt_succ_of_le hj1⟩)
                  (qp ⟨j + 1, Nat.lt_succ_of_le hj2⟩) :=
              ncabp_edge_congr B hj (by omega) rfl hwj rfl rfl
            rw [he]
            exact hstep_p j hjk
          · have hjn : ¬ (j + 1 ≤ k.val) := by omega
            have hjm : j - k.val < d - k.val := by omega
            have hwj : w ⟨j, hj⟩ = v ⟨j - k.val, hjm⟩ := by
              simp [w, finWordAppend, hjk]
            by_cases hj1 : j ≤ k.val
            · have hjk_eq : j = k.val := by omega
              have hk_lt : k.val < d := hjk_eq ▸ hj
              have hkj0 : k.val + 0 < d := hk_lt
              have h1_lt : 1 < d - k.val + 1 := Nat.succ_lt_succ (Nat.sub_pos_of_lt hk_lt)
              have hv1 : (qfull ⟨j, Nat.lt_succ_of_lt hj⟩).val =
                  (qs ⟨0, Nat.zero_lt_succ (d - k.val)⟩).val := by
                simp only [qfull, hj1, ↓reduceDIte]
                exact (dep_fin_val_eq (f := fun x : Fin (k.val + 1) => qp x)
                  (Fin.ext hjk_eq)).trans ((congrArg Fin.val hqpk).trans (congrArg Fin.val hqs0.symm))
              have hv2 : (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩).val =
                  (qs ⟨1, h1_lt⟩).val := by
                simp only [qfull, hjn, ↓reduceDIte]
                exact dep_fin_val_eq (f := fun x : Fin (d - k.val + 1) => qs x)
                  (Fin.ext (by dsimp; omega))
              have he :
                  B.edge j hj (w ⟨j, hj⟩)
                    (qfull ⟨j, Nat.lt_succ_of_lt hj⟩)
                    (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩) =
                  B.edge (k.val + 0) hkj0 (v ⟨0, Nat.sub_pos_of_lt hk_lt⟩)
                    (qs ⟨0, Nat.zero_lt_succ (d - k.val)⟩) (qs ⟨1, h1_lt⟩) :=
                ncabp_edge_congr B hj hkj0 hjk_eq
                  (hwj.trans (congrArg v (Fin.ext (by dsimp; omega)))) hv1 hv2
              rw [he]
              exact hstep_s 0 (Nat.sub_pos_of_lt hk_lt)
            · have hkj_le : k.val ≤ j := Nat.le_of_not_le hj1
              have hkj_eq : j = k.val + (j - k.val) := (Nat.add_sub_of_le hkj_le).symm
              have hkj_lt : k.val + (j - k.val) < d := hkj_eq ▸ hj
              have hjk_lt1 : j - k.val + 1 < d - k.val + 1 :=
                Nat.succ_lt_succ (Nat.sub_lt_sub_right hkj_le hj)
              have hv1 : (qfull ⟨j, Nat.lt_succ_of_lt hj⟩).val =
                  (qs ⟨j - k.val, Nat.lt_succ_of_lt hjm⟩).val := by
                simp only [qfull, hj1, ↓reduceDIte]; rfl
              have hv2 : (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩).val =
                  (qs ⟨j - k.val + 1, hjk_lt1⟩).val := by
                simp only [qfull, hjn, ↓reduceDIte]
                exact dep_fin_val_eq (f := fun x : Fin (d - k.val + 1) => qs x)
                  (Fin.ext (by dsimp; omega))
              have he :
                  B.edge j hj (w ⟨j, hj⟩)
                    (qfull ⟨j, Nat.lt_succ_of_lt hj⟩)
                    (qfull ⟨j + 1, Nat.succ_lt_succ hj⟩) =
                  B.edge (k.val + (j - k.val)) hkj_lt (v ⟨j - k.val, hjm⟩)
                    (qs ⟨j - k.val, Nat.lt_succ_of_lt hjm⟩) (qs ⟨j - k.val + 1, hjk_lt1⟩) :=
                ncabp_edge_congr B hj hkj_lt hkj_eq hwj hv1 hv2
              rw [he]
              exact hstep_s (j - k.val) hjm
      have hcoeff := hB qfull w hpath
      have hw_list : List.ofFn w = List.ofFn u ++ List.ofFn v := by
        rw [← list_ofFn_finWordAppend]
        apply List.ext_getElem
        · simp [hkd]
        · intro a _ _; simp [w]
      rw [← hf, nisanMat]
      rw [← hw_list]
      exact hcoeff
    · rw [← hf, nisanMat_evalPoly_eq_mul B k.val hk]
      ext u v
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact ⟨hlayer, Finset.sum_le_sum fun k _ => hlayer k⟩

/-! ### Constructive Gluing and Prefix/Suffix Tries (`Prop 1` & `Prop 3` Converse) -/

/-- Glue two layered `NCABP`s `L : NCABP F n i` and `R : NCABP F n j` (`1 ≤ i`, `1 ≤ j`)
along their shared boundary layer `i` (requiring `L.width i = R.width 0`), keeping all internal
widths and weighting the new boundary via `L.final` / `R.init` entrywise products. -/
def glueNCABP {F : Type*} [Semiring F] {n i j : Nat}
    (_hi : 1 ≤ i) (_hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩) :
    NCABP F n (i + j) where
  width k :=
    if hk : k.val ≤ i then L.width ⟨k.val, Nat.lt_succ_of_le hk⟩
    else R.width ⟨k.val - i, by omega⟩
  init q :=
    L.init (Fin.cast (by simp) q)
  final q :=
    R.final (Fin.cast (by
      have hnot : ¬ (i + j ≤ i) := by omega
      simp [hnot]) q)
  edge k hk a :=
    if hki : k + 1 ≤ i then
      Matrix.of fun p q =>
        L.edge k (by omega) a
          (Fin.cast (by simp [Nat.le_of_lt hki]) p)
          (Fin.cast (by simp [hki]) q)
    else if hkeq : k = i then
      Matrix.of fun p q =>
        let pL := Fin.cast (by simp [hkeq]) p
        let pR := Fin.cast hw pL
        L.final pL * R.init pR *
          R.edge 0 (by omega) a pR (Fin.cast (by simp [hkeq]) q)
    else
      Matrix.of fun p q =>
        R.edge (k - i) (by omega) a
          (Fin.cast (by
            have hnot : ¬ (k ≤ i) := by omega
            simp [hnot]) p)
          (Fin.cast (by
            have hnot : ¬ (k + 1 ≤ i) := hki
            have hsub : k + 1 - i = k - i + 1 := by omega
            simp [hnot, hsub]) q)

private theorem glueNCABP_edge_left {F : Type*} [Semiring F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩)
    {k : Nat} (hk : k < i + j) (hki : k + 1 ≤ i) (a : Fin n)
    (p : Fin ((glueNCABP hi hj L R hw).width ⟨k, by omega⟩))
    (q : Fin ((glueNCABP hi hj L R hw).width ⟨k + 1, by omega⟩)) :
    (glueNCABP hi hj L R hw).edge k hk a p q =
      L.edge k (by omega) a
        (Fin.cast (by simp [glueNCABP, Nat.le_of_lt hki]) p)
        (Fin.cast (by simp [glueNCABP, hki]) q) := by
  dsimp only [glueNCABP]
  rw [dite_eq_left_of_eq_true (eq_true hki)]
  erw [Matrix.of_apply]

private theorem glueNCABP_edge_mid {F : Type*} [Semiring F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩)
    {k : Nat} (hk : k < i + j) (hki : ¬ (k + 1 ≤ i)) (hkeq : k = i) (a : Fin n)
    (p : Fin ((glueNCABP hi hj L R hw).width ⟨k, by omega⟩))
    (q : Fin ((glueNCABP hi hj L R hw).width ⟨k + 1, by omega⟩)) :
    (glueNCABP hi hj L R hw).edge k hk a p q =
      let pL := Fin.cast (by simp [glueNCABP, hkeq]) p
      let pR := Fin.cast hw pL
      L.final pL * R.init pR *
        R.edge 0 (by omega) a pR (Fin.cast (by
          have hnot : ¬ (k + 1 ≤ i) := hki
          have hsub : k + 1 - i = 1 := by omega
          simp [glueNCABP, hnot, hsub]) q) := by
  dsimp only [glueNCABP]
  rw [dite_eq_right_of_eq_false (eq_false hki), dite_eq_left_of_eq_true (eq_true hkeq)]
  erw [Matrix.of_apply]

private theorem glueNCABP_edge_right {F : Type*} [Semiring F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩)
    {k : Nat} (hk : k < i + j) (hki : ¬ (k + 1 ≤ i)) (hkeq : k ≠ i) (a : Fin n)
    (p : Fin ((glueNCABP hi hj L R hw).width ⟨k, by omega⟩))
    (q : Fin ((glueNCABP hi hj L R hw).width ⟨k + 1, by omega⟩)) :
    (glueNCABP hi hj L R hw).edge k hk a p q =
      R.edge (k - i) (by omega) a
        (Fin.cast (by
          have hnot : ¬ (k ≤ i) := by omega
          simp [glueNCABP, hnot]) p)
        (Fin.cast (by
          have hnot : ¬ (k + 1 ≤ i) := hki
          have hsub : k + 1 - i = k - i + 1 := by omega
          simp [glueNCABP, hnot, hsub]) q) := by
  dsimp only [glueNCABP]
  rw [dite_eq_right_of_eq_false (eq_false hki), dite_eq_right_of_eq_false (eq_false hkeq)]
  erw [Matrix.of_apply]

/-- Gluing preserves `IsMonotoneNCABP`. -/
theorem isMonotoneNCABP_glue {F : Type*} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    {n i j : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) {L : NCABP F n i} {R : NCABP F n j}
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩)
    (hL : IsMonotoneNCABP L) (hR : IsMonotoneNCABP R) :
    IsMonotoneNCABP (glueNCABP hi hj L R hw) := by
  refine ⟨fun q => hL.1 _, fun q => hR.2.1 _, fun k hk a p q => ?_⟩
  by_cases h1 : k + 1 ≤ i
  · rw [glueNCABP_edge_left hi hj L R hw hk h1]
    exact hL.2.2 _ _ _ _ _
  · by_cases h2 : k = i
    · rw [glueNCABP_edge_mid hi hj L R hw hk h1 h2]
      exact mul_nonneg (mul_nonneg (hL.2.1 _) (hR.1 _)) (hR.2.2 _ _ _ _ _)
    · rw [glueNCABP_edge_right hi hj L R hw hk h1 h2]
      exact hR.2.2 _ _ _ _ _

/-- Total size of `glueNCABP` equals `L.totalSize + R.totalSize - R.width 0`. -/
theorem glueNCABP_totalSize {F : Type*} [Semiring F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩) :
    (glueNCABP hi hj L R hw).totalSize + R.width ⟨0, Nat.zero_lt_succ j⟩ =
      L.totalSize + R.totalSize := by
  unfold NCABP.totalSize
  let wG := (glueNCABP hi hj L R hw).width
  have hsumL : (∑ k : Fin (i + 1), wG ⟨k.val, by omega⟩) =
      ∑ k : Fin (i + 1), L.width k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [wG, glueNCABP, Nat.le_of_lt_succ k.isLt]
  have hsumR : (∑ k : Fin j, wG ⟨i + 1 + k.val, by omega⟩) =
      ∑ k : Fin j, R.width k.succ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ (i + 1 + k.val ≤ i) := by omega
    simp [wG, glueNCABP, hnot, show i + 1 + k.val - i = k.val + 1 by omega]
    rfl
  have hsplit : (∑ k : Fin (i + j + 1), wG k) =
      (∑ k : Fin (i + 1), wG ⟨k.val, by omega⟩) +
      (∑ k : Fin j, wG ⟨i + 1 + k.val, by omega⟩) := by
    have heq : (∑ k : Fin (i + j + 1), wG k) =
        ∑ k : Fin ((i + 1) + j), wG ⟨k.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
    rw [heq, Fin.sum_univ_add]
    congr 1
  rw [hsplit, hsumL, hsumR]
  have hR : (∑ k : Fin (j + 1), R.width k) =
      R.width ⟨0, Nat.zero_lt_succ j⟩ + ∑ k : Fin j, R.width k.succ :=
    Fin.sum_univ_succ _
  omega

private theorem glueNCABP_evalPrefix_left {F : Type*} [Semiring F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩) :
    ∀ (k : Nat) (hk : k ≤ i) (u : Fin k → Fin n) p q,
      (glueNCABP hi hj L R hw).evalPrefix k (by omega) u p q =
        L.evalPrefix k hk u
          (Fin.cast (by simp [glueNCABP]) p)
          (Fin.cast (by simp [glueNCABP, hk]) q)
  | 0, _, _, p, q => by
      simp only [NCABP.evalPrefix, Matrix.one_apply]
      have hiff : p = q ↔
          (Fin.cast (by simp [glueNCABP]) p : Fin (L.width ⟨0, Nat.zero_lt_succ i⟩)) =
            Fin.cast (by simp [glueNCABP]) q :=
        ⟨fun h => Fin.ext (congrArg Fin.val h), fun h => Fin.ext (congrArg Fin.val h)⟩
      by_cases h : p = q
      · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
      · have h' : ¬ ((Fin.cast (by simp [glueNCABP]) p :
            Fin (L.width ⟨0, Nat.zero_lt_succ i⟩)) = Fin.cast (by simp [glueNCABP]) q) :=
          fun he => h (hiff.mpr he)
        simp only [eq_false h, eq_false h', ↓reduceIte]
  | k + 1, hk, u, p, q => by
      have ih := glueNCABP_evalPrefix_left hi hj L R hw k (Nat.le_of_succ_le hk)
        (fun t => u t.castSucc) p
      simp only [NCABP.evalPrefix, Matrix.mul_apply]
      have hwk : (glueNCABP hi hj L R hw).width ⟨k, by omega⟩ =
          L.width ⟨k, by omega⟩ := by
        simp [glueNCABP, show k ≤ i by omega]
      refine Fintype.sum_equiv (finCongr hwk) _ _ fun r => ?_
      rw [ih r]
      have he : (glueNCABP hi hj L R hw).edge k (by omega) (u ⟨k, Nat.lt_succ_self k⟩) r q =
          L.edge k hk (u ⟨k, Nat.lt_succ_self k⟩)
            (Fin.cast (by simp [glueNCABP, Nat.le_of_lt hk]) r)
            (Fin.cast (by simp [glueNCABP, hk]) q) := by
        rw [glueNCABP_edge_left hi hj L R hw (by omega) hk]
      rw [he]
      rfl

private theorem glueNCABP_evalSeg_right {F : Type*} [Semiring F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩) :
    ∀ (m : Nat) (hm1 : 1 ≤ m) (hmj : m ≤ j) (v : Fin m → Fin n) p q,
      (glueNCABP hi hj L R hw).evalSeg i m (by omega) v p q =
        L.final (Fin.cast (by simp [glueNCABP]) p) *
        R.init (Fin.cast hw (Fin.cast (by simp [glueNCABP]) p)) *
        R.evalSeg 0 m (by omega) v
          (Fin.cast hw (Fin.cast (by simp [glueNCABP]) p))
          (Fin.cast (by
            have hnot : ¬ (i + m ≤ i) := by omega
            simp [glueNCABP, hnot]) q)
  | 0, hm1, _, _, _, _ => absurd hm1 (by omega)
  | 1, _, hmj, v, p, q => by
      simp only [NCABP.evalSeg, Matrix.one_mul]
      rw [glueNCABP_edge_mid hi hj L R hw (by omega) (by omega) (by omega)]
  | m + 2, _, hmj, v, p, q => by
      have ih := glueNCABP_evalSeg_right hi hj L R hw (m + 1) (by omega) (by omega)
        (fun t => v t.castSucc) p
      have hL : (glueNCABP hi hj L R hw).evalSeg i (m + 2) (by omega) v p q =
          ∑ r : Fin ((glueNCABP hi hj L R hw).width ⟨i + (m + 1), by omega⟩),
            (glueNCABP hi hj L R hw).evalSeg i (m + 1) (by omega)
              (fun t => v t.castSucc) p r *
            (glueNCABP hi hj L R hw).edge (i + (m + 1)) (by omega)
              (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) r q := rfl
      have hwm : (glueNCABP hi hj L R hw).width ⟨i + (m + 1), by omega⟩ =
          R.width ⟨0 + (m + 1), by omega⟩ := by
        have hnot : ¬ (i + (m + 1) ≤ i) := by omega
        simp [glueNCABP, hnot]
      have hsum :
          (∑ r, (glueNCABP hi hj L R hw).evalSeg i (m + 1) (by omega)
              (fun t => v t.castSucc) p r *
            (glueNCABP hi hj L R hw).edge (i + (m + 1)) (by omega)
              (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) r q) =
          ∑ rR : Fin (R.width ⟨0 + (m + 1), by omega⟩),
            (L.final (Fin.cast (by simp [glueNCABP]) p) *
              R.init (Fin.cast hw (Fin.cast (by simp [glueNCABP]) p)) *
              R.evalSeg 0 (m + 1) (by omega) (fun t => v t.castSucc)
                (Fin.cast hw (Fin.cast (by simp [glueNCABP]) p)) rR) *
            R.edge (0 + (m + 1)) (by omega) (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) rR
              (Fin.cast (by
                have hnot : ¬ (i + (m + 2) ≤ i) := by omega
                simp [glueNCABP, hnot]) q) := by
        refine Fintype.sum_equiv (finCongr hwm) _ _ fun r => ?_
        rw [ih r]
        have he : (glueNCABP hi hj L R hw).edge (i + (m + 1)) (by omega)
              (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) r q =
            R.edge (0 + (m + 1)) (by omega) (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
              (Fin.cast hwm r)
              (Fin.cast (by
                have hnot : ¬ (i + (m + 2) ≤ i) := by omega
                simp [glueNCABP, hnot]) q) := by
          rw [glueNCABP_edge_right hi hj L R hw (by omega) (by omega) (by omega)]
          exact ncabp_edge_congr R (by omega) (by omega) (by omega) rfl (by simp) (by simp)
        rw [he]
        rfl
      rw [hL, hsum]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rfl

private theorem evalSeg_zero_eq_evalPrefix_apply {F : Type*} [Semiring F] {n d : Nat}
    (R : NCABP F n d) :
    ∀ (m : Nat) (hm : m ≤ d) (v : Fin m → Fin n)
      (p : Fin (R.width ⟨0, Nat.zero_lt_succ d⟩))
      (q : Fin (R.width ⟨m, Nat.lt_succ_of_le hm⟩)),
      R.evalSeg 0 m (by omega) v p
          (Fin.cast (congrArg R.width (Fin.ext (by dsimp; omega))) q) =
        R.evalPrefix m hm v p q
  | 0, _, _, p, q => by
      simp only [NCABP.evalSeg, NCABP.evalPrefix, Matrix.one_apply]
      have hiff : p = Fin.cast (congrArg R.width (Fin.ext rfl)) q ↔ p = q :=
        ⟨fun h => Fin.ext (congrArg Fin.val h), fun h => Fin.ext (congrArg Fin.val h)⟩
      by_cases h : p = Fin.cast (congrArg R.width (Fin.ext rfl)) q
      · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
      · have h' : ¬ (p = q) := fun he => h (hiff.mpr he)
        simp only [eq_false h, eq_false h', ↓reduceIte]
  | m + 1, hm, v, p, q => by
      have ih := evalSeg_zero_eq_evalPrefix_apply R m (Nat.le_of_succ_le hm)
        (fun t => v t.castSucc) p
      simp only [NCABP.evalSeg, NCABP.evalPrefix, Matrix.mul_apply]
      have hcast : R.width ⟨0 + m, by omega⟩ = R.width ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ :=
        congrArg R.width (Fin.ext (by dsimp; omega))
      refine Fintype.sum_equiv (finCongr hcast) _ _ fun r => ?_
      have hcr : Fin.cast (congrArg R.width (Fin.ext (by dsimp; omega))) (Fin.cast hcast r) = r := by
        apply Fin.ext; rfl
      have ihr := ih (Fin.cast hcast r)
      rw [hcr] at ihr
      rw [ihr]
      have he : R.edge (0 + m) (by omega) (v ⟨m, Nat.lt_succ_self m⟩) r
            (Fin.cast (congrArg R.width (Fin.ext (by dsimp; omega))) q) =
          R.edge m hm (v ⟨m, Nat.lt_succ_self m⟩) (Fin.cast hcast r) q :=
        ncabp_edge_congr R _ hm (by omega) rfl (by simp) (by simp)
      rw [he]
      rfl

/-- Gluing endpoint-unit `NCABP`s multiplies their evaluated polynomials. -/
theorem glueNCABP_evalPoly_eq_mul {F : Type*} [Semiring F] {n i j : Nat}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (L : NCABP F n i) (R : NCABP F n j)
    (hw : L.width ⟨i, Nat.lt_succ_self i⟩ = R.width ⟨0, Nat.zero_lt_succ j⟩)
    (hwL : L.width ⟨i, Nat.lt_succ_self i⟩ = 1)
    (hfL : ∀ q, L.final q = 1) (hiR : ∀ q, R.init q = 1) :
    (glueNCABP hi hj L R hw).evalPoly = L.evalPoly * R.evalPoly := by
  let B := glueNCABP hi hj L R hw
  apply eq_of_isHomog_of_ncCoeff_ofFn B.evalPoly_isHomog
  · intro w hw0
    rw [ncCoeff_mul] at hw0
    have hex : ∃ k : Fin (w.length + 1),
        ncCoeff (w.take k.val) L.evalPoly * ncCoeff (w.drop k.val) R.evalPoly ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (Finset.sum_eq_zero fun k _ => hall k)
    obtain ⟨k, hk⟩ := hex
    have h1 := L.evalPoly_isHomog (w.take k.val) (left_ne_zero_of_mul hk)
    have h2 := R.evalPoly_isHomog (w.drop k.val) (right_ne_zero_of_mul hk)
    rw [List.length_take] at h1
    rw [List.length_drop] at h2
    omega
  · intro w
    let u : Fin i → Fin n := fun t => w ⟨t.val, by omega⟩
    let v : Fin j → Fin n := fun t => w ⟨i + t.val, by omega⟩
    have hw_app : List.ofFn w = List.ofFn u ++ List.ofFn v := by
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        simp only [List.length_ofFn] at ht1
        by_cases ht : t < i
        · simp [u, List.getElem_append_left, ht]
        · have hi_le : (List.ofFn u).length ≤ t := by simp [Nat.le_of_not_lt ht]
          rw [List.getElem_append_right hi_le]
          simp [v, show i + (t - i) = t by omega]
    have hmul_c : ncCoeff (List.ofFn w) (L.evalPoly * R.evalPoly) =
        L.evalWordCoeff u * R.evalWordCoeff v := by
      rw [hw_app, ncCoeff_mul]
      have hlen : (List.ofFn u).length < (List.ofFn u ++ List.ofFn v).length + 1 := by simp
      rw [Finset.sum_eq_single ⟨(List.ofFn u).length, hlen⟩]
      · simp only [List.length_ofFn]
        rw [List.take_left', List.drop_left']
        · rw [L.ncCoeff_evalPoly_ofFn, R.ncCoeff_evalPoly_ofFn]
        · simp
        · simp
      · intro k _ hk
        have hk_ne : k.val ≠ i := by
          intro h; apply hk; apply Fin.ext; simpa using h
        by_cases hk_lt : k.val < i
        · have hz : ncCoeff ((List.ofFn u ++ List.ofFn v).take k.val) L.evalPoly = 0 := by
            by_contra hnz
            have := L.evalPoly_isHomog _ hnz
            simp only [List.length_take, List.length_append, List.length_ofFn] at this
            omega
          rw [hz, zero_mul]
        · have hz : ncCoeff ((List.ofFn u ++ List.ofFn v).drop k.val) R.evalPoly = 0 := by
            by_contra hnz
            have := R.evalPoly_isHomog _ hnz
            simp only [List.length_drop, List.length_append, List.length_ofFn] at this
            omega
          rw [hz, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hmul_c, B.ncCoeff_evalPoly_ofFn, NCABP.evalWordCoeff]
    have hfw : finWordAppend u v = w := by
      funext t
      simp only [finWordAppend]
      split_ifs with ht
      · rfl
      · simp [v, show i + (t.val - i) = t.val by omega]
    have hpre_split : B.evalPrefix (i + j) (le_refl (i + j)) w =
        B.evalPrefix i (by omega) u * B.evalSeg i j (le_refl (i + j)) v := by
      have h := B.evalPrefix_add i j (le_refl (i + j)) u v
      rwa [hfw] at h
    rw [hpre_split, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hbw : B.width ⟨i, by omega⟩ = 1 := by simp [B, glueNCABP, hwL]
    have hbw_pos : 0 < B.width ⟨i, by omega⟩ := by omega
    have hlwi_pos : 0 < L.width ⟨i, Nat.lt_succ_self i⟩ := by omega
    have hrw0 : R.width ⟨0, Nat.zero_lt_succ j⟩ = 1 := hw ▸ hwL
    have hrw0_pos : 0 < R.width ⟨0, Nat.zero_lt_succ j⟩ := by omega
    simp only [dotProduct, vecMul, mulVec]
    rw [Finset.sum_eq_single ⟨0, hbw_pos⟩]
    · have hpref :
          (∑ x, B.init x * B.evalPrefix i (by omega) u x ⟨0, hbw_pos⟩) =
          L.evalWordCoeff u := by
        simp only [NCABP.evalWordCoeff, dotProduct, mulVec]
        have hb0 : B.width ⟨0, Nat.zero_lt_succ (i + j)⟩ =
            L.width ⟨0, Nat.zero_lt_succ i⟩ := by simp [B, glueNCABP]
        refine Fintype.sum_equiv (finCongr hb0) _ _ fun x => ?_
        have hinit : B.init x = L.init (Fin.cast (by simp [B, glueNCABP]) x) := rfl
        rw [hinit, glueNCABP_evalPrefix_left hi hj L R hw i le_rfl]
        congr 1
        have hsumL : (∑ q : Fin (L.width ⟨i, Nat.lt_succ_self i⟩),
            L.evalPrefix i le_rfl u ((finCongr hb0) x) q * L.final q) =
            L.evalPrefix i le_rfl u ((finCongr hb0) x) ⟨0, hlwi_pos⟩ := by
          rw [Finset.sum_eq_single ⟨0, hlwi_pos⟩]
          · rw [hfL _, mul_one]
          · intro q _ hq; exfalso; apply hq; apply Fin.ext; have := q.isLt; dsimp; omega
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsumL]
        rfl
      have hsuf :
          (∑ x, B.evalSeg i j (le_refl (i + j)) v ⟨0, hbw_pos⟩ x * B.final x) =
          R.evalWordCoeff v := by
        simp only [NCABP.evalWordCoeff, dotProduct, mulVec]
        have hbd : B.width ⟨i + j, Nat.lt_succ_self (i + j)⟩ =
            R.width ⟨j, Nat.lt_succ_self j⟩ := by
          have hnot : ¬ (i + j ≤ i) := by omega
          simp [B, glueNCABP, hnot]
        have hseg_sum :
            (∑ x, B.evalSeg i j (le_refl (i + j)) v ⟨0, hbw_pos⟩ x * B.final x) =
            ∑ xR : Fin (R.width ⟨j, Nat.lt_succ_self j⟩),
              R.evalSeg 0 j (by omega) v ⟨0, hrw0_pos⟩
                (Fin.cast (congrArg R.width (Fin.ext (by dsimp; omega))) xR) *
              R.final xR := by
          refine Fintype.sum_equiv (finCongr hbd) _ _ fun x => ?_
          rw [glueNCABP_evalSeg_right hi hj L R hw j hj (le_refl j) v]
          rw [hfL _, hiR _, one_mul, one_mul]
          have h0eq : (Fin.cast hw (Fin.cast (by simp [B, glueNCABP])
              (⟨0, hbw_pos⟩ : Fin (B.width ⟨i, by omega⟩)))) =
              (⟨0, hrw0_pos⟩ : Fin (R.width ⟨0, Nat.zero_lt_succ j⟩)) := by
            apply Fin.ext; rfl
          rw [h0eq]
          congr 1
        rw [hseg_sum]
        have hpre_eq :
            (∑ xR : Fin (R.width ⟨j, Nat.lt_succ_self j⟩),
              R.evalSeg 0 j (by omega) v ⟨0, hrw0_pos⟩
                (Fin.cast (congrArg R.width (Fin.ext (by dsimp; omega))) xR) *
              R.final xR) =
            ∑ xR : Fin (R.width ⟨j, Nat.lt_succ_self j⟩),
              R.evalPrefix j (le_refl j) v ⟨0, hrw0_pos⟩ xR * R.final xR := by
          refine Finset.sum_congr rfl fun xR _ => ?_
          rw [evalSeg_zero_eq_evalPrefix_apply]
        rw [hpre_eq]
        have hsumR : (∑ q : Fin (R.width ⟨0, Nat.zero_lt_succ j⟩),
            R.init q * ∑ xR, R.evalPrefix j (le_refl j) v q xR * R.final xR) =
            ∑ xR, R.evalPrefix j (le_refl j) v ⟨0, hrw0_pos⟩ xR * R.final xR := by
          rw [Finset.sum_eq_single ⟨0, hrw0_pos⟩]
          · rw [hiR _, one_mul]
          · intro q _ hq; exfalso; apply hq; apply Fin.ext; have := q.isLt; dsimp; omega
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsumR]
      rw [hpref, hsuf]
    · intro q _ hq; exfalso; apply hq; apply Fin.ext; have := q.isLt; dsimp; omega
    · intro hm; exact absurd (Finset.mem_univ _) hm

-- Width function for `prefixTrieABP` (`1 ≤ d`).
private def prefixTrieWidth (n d r k : Nat) : Nat :=
  if k = 0 then 1
  else if k = d then r
  else r * Fintype.card (Fin k → Fin n)

private theorem prefixTrieWidth_full (n d r : Nat) (hd : 1 ≤ d) :
    prefixTrieWidth n d r d = r := by
  simp [prefixTrieWidth, Nat.ne_of_gt hd]

private noncomputable def prefixTrieEquiv (n d r k : Nat) (hk0 : k ≠ 0) (hkd : k ≠ d) :
    Fin r × (Fin k → Fin n) ≃ Fin (prefixTrieWidth n d r k) :=
  (Equiv.prodCongr (Equiv.refl (Fin r)) (Fintype.equivFin (Fin k → Fin n))).trans
    (finProdFinEquiv.trans (finCongr (by simp [prefixTrieWidth, hk0, hkd])))

-- Constructive prefix trie `NCABP F n d` (`1 ≤ d`) whose layer-`d` vertices compute
-- `L_q = ∑_u uVec q u · u`.
private noncomputable def prefixTrieABP {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (uVec : Fin r → (Fin d → Fin n) → F) : NCABP F n d where
  width k := prefixTrieWidth n d r k.val
  init _ := 1
  final _ := 1
  edge k hk a :=
    if hk0 : k = 0 then
      if hkd : k + 1 = d then
        Matrix.of fun _ q =>
          uVec (Fin.cast (by simp [prefixTrieWidth, hkd, Nat.ne_of_gt hd]) q)
            (reindexWord (by omega) fun _ : Fin 1 => a)
      else
        Matrix.of fun _ q =>
          let (qr, w') := (prefixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
          if w' ⟨0, Nat.zero_lt_succ k⟩ = a then 1 else 0
    else if hkd : k + 1 = d then
      Matrix.of fun p q =>
        let (pr, w) := (prefixTrieEquiv n d r k hk0 (by omega)).symm p
        let qFin := Fin.cast (by simp [prefixTrieWidth, hkd, Nat.ne_of_gt hd]) q
        if pr = qFin then uVec pr (reindexWord (by omega) (Fin.snoc (α := fun _ => Fin n) w a))
        else 0
    else
      Matrix.of fun p q =>
        let (pr, w) := (prefixTrieEquiv n d r k hk0 (by omega)).symm p
        let (qr, w') := (prefixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
        if pr = qr ∧ w' = Fin.snoc (α := fun _ => Fin n) w a then 1 else 0

private theorem prefixTrieABP_isMonotone {F : Type*} [Semiring F] [PartialOrder F]
    [IsOrderedRing F] {n d r : Nat} (hd : 1 ≤ d) {uVec : Fin r → (Fin d → Fin n) → F}
    (hu : ∀ q w, 0 ≤ uVec q w) : IsMonotoneNCABP (prefixTrieABP hd uVec) := by
  refine ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun k hk a p q => ?_⟩
  dsimp only [prefixTrieABP]
  split_ifs <;> erw [Matrix.of_apply]
  · exact hu _ _
  · split_ifs <;> [exact zero_le_one; exact le_rfl]
  · split_ifs <;> [exact hu _ _; exact le_rfl]
  · split_ifs <;> [exact zero_le_one; exact le_rfl]

private theorem prefixTrieABP_edge_zero_eq {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (uVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k = 0) (hkd : k + 1 = d) (a : Fin n)
    (p : Fin ((prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((prefixTrieABP hd uVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (prefixTrieABP hd uVec).edge k hk a p q =
      uVec (Fin.cast (hkd ▸ prefixTrieWidth_full n d r hd) q)
        (reindexWord (by omega) fun _ : Fin 1 => a) := by
  dsimp only [prefixTrieABP]
  rw [dite_eq_left_of_eq_true (eq_true hk0), dite_eq_left_of_eq_true (eq_true hkd)]
  erw [Matrix.of_apply]

private theorem prefixTrieABP_edge_zero_lt {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (uVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k = 0) (hkd : k + 1 ≠ d) (a : Fin n)
    (p : Fin ((prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((prefixTrieABP hd uVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (prefixTrieABP hd uVec).edge k hk a p q =
      let (_, w') := (prefixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
      if w' ⟨0, Nat.zero_lt_succ k⟩ = a then 1 else 0 := by
  dsimp only [prefixTrieABP]
  rw [dite_eq_left_of_eq_true (eq_true hk0), dite_eq_right_of_eq_false (eq_false hkd)]
  erw [Matrix.of_apply]

private theorem prefixTrieABP_edge_last {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (uVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k ≠ 0) (hkd : k + 1 = d) (a : Fin n)
    (p : Fin ((prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((prefixTrieABP hd uVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (prefixTrieABP hd uVec).edge k hk a p q =
      let (pr, w) := (prefixTrieEquiv n d r k hk0 (by omega)).symm p
      let qFin := Fin.cast (hkd ▸ prefixTrieWidth_full n d r hd) q
      if pr = qFin then uVec pr (reindexWord (by omega) (Fin.snoc (α := fun _ => Fin n) w a))
      else 0 := by
  dsimp only [prefixTrieABP]
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_left_of_eq_true (eq_true hkd)]
  erw [Matrix.of_apply]

private theorem prefixTrieABP_edge_mid {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (uVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k ≠ 0) (hkd : k + 1 ≠ d) (a : Fin n)
    (p : Fin ((prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((prefixTrieABP hd uVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (prefixTrieABP hd uVec).edge k hk a p q =
      let (pr, w) := (prefixTrieEquiv n d r k hk0 (by omega)).symm p
      let (qr, w') := (prefixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
      if pr = qr ∧ w' = Fin.snoc (α := fun _ => Fin n) w a then 1 else 0 := by
  dsimp only [prefixTrieABP]
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hkd)]
  erw [Matrix.of_apply]

private noncomputable def ptVert {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (uVec : Fin r → (Fin d → Fin n) → F) (k : Nat) (hk : k ≤ d)
    (hk0 : k ≠ 0) (hkd : k ≠ d) (qr : Fin r) (w : Fin k → Fin n) :
    Fin ((prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_le hk⟩) :=
  Fin.cast (show prefixTrieWidth n d r k =
    (prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_le hk⟩ from rfl)
    (prefixTrieEquiv n d r k hk0 hkd (qr, w))

private noncomputable def ptUnpack {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (uVec : Fin r → (Fin d → Fin n) → F) (k : Nat) (hk : k ≤ d)
    (hk0 : k ≠ 0) (hkd : k ≠ d)
    (p : Fin ((prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_le hk⟩)) :
    Fin r × (Fin k → Fin n) :=
  (prefixTrieEquiv n d r k hk0 hkd).symm
    (Fin.cast (show (prefixTrieABP hd uVec).width ⟨k, Nat.lt_succ_of_le hk⟩ =
      prefixTrieWidth n d r k from rfl) p)

private theorem ptUnpack_ptVert {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (uVec : Fin r → (Fin d → Fin n) → F) (k : Nat) (hk : k ≤ d)
    (hk0 : k ≠ 0) (hkd : k ≠ d) (hk0' : k ≠ 0) (hkd' : k ≠ d) (qr : Fin r) (w : Fin k → Fin n) :
    ptUnpack hd uVec k hk hk0 hkd (ptVert hd uVec k hk hk0' hkd' qr w) = (qr, w) := by
  dsimp only [ptUnpack, ptVert]
  exact (prefixTrieEquiv n d r k hk0 hkd).symm_apply_apply _

private theorem prefixTrieABP_evalPrefix_lt {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (uVec : Fin r → (Fin d → Fin n) → F) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hkd : k < d) (u : Fin k → Fin n)
      (q₀ : Fin ((prefixTrieABP hd uVec).width ⟨0, Nat.zero_lt_succ d⟩))
      (qr : Fin r) (w : Fin k → Fin n),
      (prefixTrieABP hd uVec).evalPrefix k (by omega) u q₀
        (ptVert hd uVec k (by omega) (by omega) (by omega) qr w) =
        if w = u then 1 else 0
  | 0, hk1, _, _, _, _, _ => absurd hk1 (by omega)
  | 1, _, hkd, u, q₀, qr, w => by
      simp only [NCABP.evalPrefix, Matrix.one_mul]
      have hkd1 : (0 + 1 : Nat) ≠ d := by omega
      rw [prefixTrieABP_edge_zero_lt hd uVec (by omega) rfl hkd1]
      have hup : (prefixTrieEquiv n d r (0 + 1) (by omega) hkd1).symm
          (ptVert hd uVec 1 (by omega) (by omega) (by omega) qr w) = (qr, w) :=
        ptUnpack_ptVert hd uVec 1 (by omega) (by omega) hkd1 (by omega) (by omega) qr w
      rw [hup]
      have hweq : (w ⟨0, Nat.zero_lt_succ 0⟩ = u ⟨0, Nat.zero_lt_succ 0⟩) ↔ w = u := by
        constructor
        · intro h; funext j; fin_cases j; exact h
        · intro h; rw [h]
      by_cases h1 : w ⟨0, Nat.zero_lt_succ 0⟩ = u ⟨0, Nat.zero_lt_succ 0⟩
      · simp only [eq_true h1, eq_true (hweq.mp h1), ↓reduceIte]
      · simp only [eq_false h1, eq_false (fun h2 => h1 (hweq.mpr h2)), ↓reduceIte]
  | k + 2, _, hkd, u, q₀, qr, w => by
      have ih := prefixTrieABP_evalPrefix_lt hd uVec (k + 1) (by omega) (by omega)
        (fun t => u t.castSucc) q₀
      have hmul :
          (prefixTrieABP hd uVec).evalPrefix (k + 2) (by omega) u q₀
            (ptVert hd uVec (k + 2) (by omega) (by omega) (by omega) qr w) =
          ∑ p, (prefixTrieABP hd uVec).evalPrefix (k + 1) (by omega)
              (fun t => u t.castSucc) q₀ p *
            (prefixTrieABP hd uVec).edge (k + 1) (by omega)
              (u ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) p
              (ptVert hd uVec (k + 2) (by omega) (by omega) (by omega) qr w) := rfl
      have hk_ne0 : k + 1 ≠ 0 := by omega
      have hkd1 : k + 1 + 1 ≠ d := by omega
      have hkdn : k + 1 ≠ d := by omega
      let eK : Fin r × (Fin (k + 1) → Fin n) ≃
          Fin ((prefixTrieABP hd uVec).width ⟨k + 1, Nat.lt_succ_of_lt (by omega)⟩) :=
        prefixTrieEquiv n d r (k + 1) hk_ne0 hkdn
      have hsum :
          (∑ p, (prefixTrieABP hd uVec).evalPrefix (k + 1) (by omega)
              (fun t => u t.castSucc) q₀ p *
            (prefixTrieABP hd uVec).edge (k + 1) (by omega)
              (u ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) p
              (ptVert hd uVec (k + 2) (by omega) (by omega) (by omega) qr w)) =
          ∑ p : Fin r × (Fin (k + 1) → Fin n),
            (if p.2 = (fun t => u t.castSucc) then 1 else 0) *
            (if p.1 = qr ∧ w = Fin.snoc (α := fun _ => Fin n) p.2
                (u ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) then 1 else 0) := by
        refine Fintype.sum_equiv eK.symm _ _ fun p => ?_
        have hpe : p = ptVert hd uVec (k + 1) (by omega) hk_ne0 hkdn (eK.symm p).1 (eK.symm p).2 :=
          (eK.apply_symm_apply p).symm
        refine congrArg₂ (· * ·) ?_ ?_
        · conv_lhs => arg 6; rw [hpe]
          exact ih (eK.symm p).1 (eK.symm p).2
        · rw [prefixTrieABP_edge_mid hd uVec (by omega) hk_ne0 hkd1]
          have hup : (prefixTrieEquiv n d r (k + 1 + 1) (by omega) hkd1).symm
              (ptVert hd uVec (k + 2) (by omega) (by omega) (by omega) qr w) = (qr, w) :=
            ptUnpack_ptVert hd uVec (k + 2) (by omega) (by omega) hkd1 (by omega) (by omega) qr w
          rw [hup]
          rfl
      rw [hmul, hsum, Finset.sum_eq_single (qr, fun t : Fin (k + 1) => u t.castSucc)]
      · have hsnoc : Fin.snoc (α := fun _ => Fin n) (fun t : Fin (k + 1) => u t.castSucc)
            (u ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = u := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]; rfl
          · intro t; simp
        simp only [hsnoc, ↓reduceIte, one_mul, true_and]
      · intro p _ hp
        by_cases h1 : p.2 = fun t => u t.castSucc
        · have hne1 : p.1 ≠ qr := fun h => hp (Prod.ext h h1)
          simp [hne1]
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem prefixTrieABP_evalPrefix_full {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (uVec : Fin r → (Fin d → Fin n) → F) (u : Fin d → Fin n)
    (q₀ : Fin ((prefixTrieABP hd uVec).width ⟨0, Nat.zero_lt_succ d⟩))
    (q : Fin ((prefixTrieABP hd uVec).width ⟨d, Nat.lt_succ_self d⟩)) :
    (prefixTrieABP hd uVec).evalPrefix d (le_refl d) u q₀ q =
      uVec (Fin.cast (show (prefixTrieABP hd uVec).width ⟨d, Nat.lt_succ_self d⟩ = r from
        prefixTrieWidth_full n d r hd) q) u := by
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          simp only [NCABP.evalPrefix, Matrix.one_mul]
          rw [prefixTrieABP_edge_zero_eq hd uVec (by omega) rfl rfl]
          congr 1
          funext j; fin_cases j; rfl
      | succ m' =>
          have hm_ne0 : m' + 1 ≠ 0 := by omega
          have hmd : m' + 1 ≠ m' + 2 := by omega
          let eM : Fin r × (Fin (m' + 1) → Fin n) ≃
              Fin ((prefixTrieABP hd uVec).width ⟨m' + 1, Nat.lt_succ_of_lt (by omega)⟩) :=
            prefixTrieEquiv n (m' + 2) r (m' + 1) hm_ne0 hmd
          let qFin : Fin r := Fin.cast (prefixTrieWidth_full n (m' + 2) r hd) q
          have hmul :
              (prefixTrieABP hd uVec).evalPrefix (m' + 2) (le_refl (m' + 2)) u q₀ q =
              ∑ p, (prefixTrieABP hd uVec).evalPrefix (m' + 1) (by omega)
                  (fun t => u t.castSucc) q₀ p *
                (prefixTrieABP hd uVec).edge (m' + 1) (by omega)
                  (u ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) p q := rfl
          have hsum :
              (∑ p, (prefixTrieABP hd uVec).evalPrefix (m' + 1) (by omega)
                  (fun t => u t.castSucc) q₀ p *
                (prefixTrieABP hd uVec).edge (m' + 1) (by omega)
                  (u ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) p q) =
              ∑ p : Fin r × (Fin (m' + 1) → Fin n),
                (if p.2 = (fun t => u t.castSucc) then 1 else 0) *
                (if p.1 = qFin then uVec p.1 (reindexWord (by omega)
                  (Fin.snoc (α := fun _ => Fin n) p.2
                    (u ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩))) else 0) := by
            refine Fintype.sum_equiv eM.symm _ _ fun p => ?_
            have hpe : p = ptVert hd uVec (m' + 1) (by omega) hm_ne0 hmd
                (eM.symm p).1 (eM.symm p).2 := (eM.apply_symm_apply p).symm
            refine congrArg₂ (· * ·) ?_ ?_
            · conv_lhs => arg 6; rw [hpe]
              exact prefixTrieABP_evalPrefix_lt hd uVec (m' + 1) (by omega) (by omega)
                (fun t => u t.castSucc) q₀ (eM.symm p).1 (eM.symm p).2
            · rw [prefixTrieABP_edge_last hd uVec (by omega) hm_ne0 rfl]
              rfl
          rw [hmul, hsum, Finset.sum_eq_single (qFin, fun t : Fin (m' + 1) => u t.castSucc)]
          · simp only [↓reduceIte, one_mul]
            congr 1
            funext j
            simp only [reindexWord, Function.comp_apply]
            have hsnoc : Fin.snoc (α := fun _ => Fin n) (fun t : Fin (m' + 1) => u t.castSucc)
                (u ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) (Fin.cast rfl j) = u j := by
              refine Fin.lastCases ?_ ?_ j
              · rw [show Fin.cast rfl (Fin.last (m' + 1)) = Fin.last (m' + 1) from Fin.ext rfl,
                  Fin.snoc_last]
                rfl
              · intro t; simp
            exact hsnoc
          · intro p _ hp
            by_cases h1 : p.2 = fun t => u t.castSucc
            · have hne1 : p.1 ≠ qFin := fun h => hp (Prod.ext h h1)
              simp [hne1]
            · simp [h1]
          · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem prefixTrieABP_path_implies {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (uVec : Fin r → (Fin d → Fin n) → F)
    (q : ∀ k : Fin (d + 1), Fin ((prefixTrieABP hd uVec).width k)) (u : Fin d → Fin n)
    (hstep : ∀ (k : Nat) (hk : k < d),
      (prefixTrieABP hd uVec).edge k hk (u ⟨k, hk⟩)
        (q ⟨k, Nat.lt_succ_of_lt hk⟩) (q ⟨k + 1, Nat.succ_lt_succ hk⟩) ≠ 0) :
    uVec (Fin.cast (prefixTrieWidth_full n d r hd) (q ⟨d, Nat.lt_succ_self d⟩)) u ≠ 0 := by
  have hmid : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkd : k < d),
      (ptUnpack hd uVec k (by omega) (by omega) (by omega) (q ⟨k, by omega⟩)).2 =
        (fun t : Fin k => u ⟨t.val, by omega⟩) := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ k' ih =>
        by_cases hk0 : k' = 0
        · subst hk0
          have hs := hstep 0 (by omega)
          have h0d : (0 + 1 : Nat) ≠ d := by omega
          rw [prefixTrieABP_edge_zero_lt hd uVec (by omega) rfl h0d] at hs
          dsimp only at hs
          split_ifs at hs with heq
          · change (ptUnpack hd uVec 1 (by omega) (by omega) (by omega) (q ⟨1, by omega⟩)).2 = _
            funext t; fin_cases t; exact heq
          · exact absurd rfl hs
        · have ih' := ih (by omega) (by omega)
          have hs := hstep k' (by omega)
          have hkd1 : k' + 1 ≠ d := by omega
          rw [prefixTrieABP_edge_mid hd uVec (by omega) hk0 hkd1] at hs
          dsimp only at hs
          split_ifs at hs with heq
          · change (ptUnpack hd uVec (k' + 1) (by omega) (by omega) (by omega)
                (q ⟨k' + 1, by omega⟩)).2 = _
            have hup : (prefixTrieEquiv n d r (k' + 1) (by omega) hkd1).symm
                (q ⟨k' + 1, Nat.succ_lt_succ (by omega)⟩) =
                ptUnpack hd uVec (k' + 1) (by omega) (by omega) (by omega)
                  (q ⟨k' + 1, by omega⟩) := rfl
            have hup0 : (prefixTrieEquiv n d r k' hk0 (by omega)).symm
                (q ⟨k', Nat.lt_succ_of_lt (by omega)⟩) =
                ptUnpack hd uVec k' (by omega) (by omega) (by omega)
                  (q ⟨k', by omega⟩) := rfl
            rw [hup] at heq
            rw [heq.2, hup0, ih']
            funext t
            refine Fin.lastCases ?_ ?_ t
            · simp
            · intro j; simp
          · exact absurd rfl hs
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          have hs := hstep 0 (by omega)
          rw [prefixTrieABP_edge_zero_eq hd uVec (by omega) rfl rfl] at hs
          have hu : uVec (Fin.cast (prefixTrieWidth_full n (0 + 1) r hd)
                (q ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩)) u =
              uVec (Fin.cast (prefixTrieWidth_full n (0 + 1) r hd)
                (q ⟨0 + 1, Nat.succ_lt_succ (by omega)⟩))
                (reindexWord (by omega) fun _ : Fin 1 => u ⟨0, by omega⟩) :=
            congrArg₂ uVec (Fin.ext rfl) (by funext j; fin_cases j; rfl)
          rw [hu]; exact hs
      | succ m' =>
          have hlast := hmid (m' + 1) (by omega) (by omega)
          have hs := hstep (m' + 1) (by omega)
          have hm0 : m' + 1 ≠ 0 := by omega
          rw [prefixTrieABP_edge_last hd uVec (by omega) hm0 rfl] at hs
          dsimp only at hs
          split_ifs at hs with heq
          · have hu : uVec (Fin.cast (prefixTrieWidth_full n (m' + 2) r hd)
                  (q ⟨m' + 2, Nat.lt_succ_self (m' + 2)⟩)) u =
                uVec ((prefixTrieEquiv n (m' + 2) r (m' + 1) hm0 (by omega)).symm
                  (q ⟨m' + 1, Nat.lt_succ_of_lt (by omega)⟩)).1
                  (reindexWord (by omega) (Fin.snoc (α := fun _ => Fin n)
                    ((prefixTrieEquiv n (m' + 2) r (m' + 1) hm0 (by omega)).symm
                      (q ⟨m' + 1, Nat.lt_succ_of_lt (by omega)⟩)).2
                    (u ⟨m' + 1, by omega⟩))) := by
              refine congrArg₂ uVec (Fin.ext (congrArg Fin.val heq.symm)) ?_
              funext j
              simp only [reindexWord, Function.comp_apply]
              have hup : ((prefixTrieEquiv n (m' + 2) r (m' + 1) hm0 (by omega)).symm
                  (q ⟨m' + 1, Nat.lt_succ_of_lt (by omega)⟩)).2 =
                  (ptUnpack hd uVec (m' + 1) (by omega) (by omega) (by omega)
                    (q ⟨m' + 1, by omega⟩)).2 := rfl
              rw [hup, hlast]
              refine Fin.lastCases ?_ ?_ j
              · rw [show Fin.cast (by omega) (Fin.last (m' + 1)) = Fin.last (m' + 1)
                  from Fin.ext rfl, Fin.snoc_last]
                rfl
              · intro t
                rw [show Fin.cast (by omega) t.castSucc = t.castSucc from Fin.ext rfl,
                  Fin.snoc_castSucc]
                rfl
            rw [hu]; exact hs
          · exact absurd rfl hs

-- Width function for `suffixTrieABP` (`1 ≤ d`).
private def suffixTrieWidth (n d r k : Nat) : Nat :=
  if k = d then 1
  else if k = 0 then r
  else r * Fintype.card (Fin (d - k) → Fin n)

private theorem suffixTrieWidth_zero (n d r : Nat) (hd : 1 ≤ d) :
    suffixTrieWidth n d r 0 = r := by
  simp [suffixTrieWidth, Nat.ne_of_lt hd]

private noncomputable def suffixTrieEquiv (n d r k : Nat) (hk0 : k ≠ 0) (hkd : k ≠ d) :
    Fin r × (Fin (d - k) → Fin n) ≃ Fin (suffixTrieWidth n d r k) :=
  (Equiv.prodCongr (Equiv.refl (Fin r)) (Fintype.equivFin (Fin (d - k) → Fin n))).trans
    (finProdFinEquiv.trans (finCongr (by simp [suffixTrieWidth, hk0, hkd])))

private def trieWordCons {n m : Nat} (a : Fin n) (v : Fin m → Fin n) : Fin (m + 1) → Fin n :=
  Fin.cons a v

-- Constructive suffix trie `NCABP F n d` (`1 ≤ d`) whose layer-`0` vertices compute
-- `R_q = ∑_v vVec q v · v`.
private noncomputable def suffixTrieABP {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (vVec : Fin r → (Fin d → Fin n) → F) : NCABP F n d where
  width k := suffixTrieWidth n d r k.val
  init _ := 1
  final _ := 1
  edge k hk a :=
    if hk0 : k = 0 then
      if hkd : k + 1 = d then
        Matrix.of fun p _ =>
          vVec (Fin.cast (by subst hk0; exact suffixTrieWidth_zero n d r hd) p)
            (reindexWord (by omega) fun _ : Fin 1 => a)
      else
        Matrix.of fun p q =>
          let pFin := Fin.cast (by subst hk0; exact suffixTrieWidth_zero n d r hd) p
          let (qr, w') := (suffixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
          if pFin = qr then vVec pFin (reindexWord (by omega) (trieWordCons a w')) else 0
    else if hkd : k + 1 = d then
      Matrix.of fun p _ =>
        let (pr, w) := (suffixTrieEquiv n d r k hk0 (by omega)).symm p
        if w ⟨0, by omega⟩ = a then 1 else 0
    else
      Matrix.of fun p q =>
        let (pr, w) := (suffixTrieEquiv n d r k hk0 (by omega)).symm p
        let (qr, w') := (suffixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
        if pr = qr ∧ reindexWord (by omega) w = trieWordCons a w' then 1 else 0

private theorem suffixTrieABP_isMonotone {F : Type*} [Semiring F] [PartialOrder F]
    [IsOrderedRing F] {n d r : Nat} (hd : 1 ≤ d) {vVec : Fin r → (Fin d → Fin n) → F}
    (hv : ∀ q w, 0 ≤ vVec q w) : IsMonotoneNCABP (suffixTrieABP hd vVec) := by
  refine ⟨fun _ => zero_le_one, fun _ => zero_le_one, fun k hk a p q => ?_⟩
  dsimp only [suffixTrieABP]
  split_ifs <;> erw [Matrix.of_apply]
  · exact hv _ _
  · split_ifs <;> [exact hv _ _; exact le_rfl]
  · split_ifs <;> [exact zero_le_one; exact le_rfl]
  · split_ifs <;> [exact zero_le_one; exact le_rfl]

private theorem suffixTrieABP_edge_zero_eq {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (vVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k = 0) (hkd : k + 1 = d) (a : Fin n)
    (p : Fin ((suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((suffixTrieABP hd vVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (suffixTrieABP hd vVec).edge k hk a p q =
      vVec (Fin.cast (hk0 ▸ suffixTrieWidth_zero n d r hd) p)
        (reindexWord (by omega) fun _ : Fin 1 => a) := by
  dsimp only [suffixTrieABP]
  rw [dite_eq_left_of_eq_true (eq_true hk0), dite_eq_left_of_eq_true (eq_true hkd)]
  erw [Matrix.of_apply]

private theorem suffixTrieABP_edge_zero_lt {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (vVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k = 0) (hkd : k + 1 ≠ d) (a : Fin n)
    (p : Fin ((suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((suffixTrieABP hd vVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (suffixTrieABP hd vVec).edge k hk a p q =
      let pFin := Fin.cast (hk0 ▸ suffixTrieWidth_zero n d r hd) p
      let (qr, w') := (suffixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
      if pFin = qr then vVec pFin (reindexWord (by omega) (trieWordCons a w')) else 0 := by
  dsimp only [suffixTrieABP]
  rw [dite_eq_left_of_eq_true (eq_true hk0), dite_eq_right_of_eq_false (eq_false hkd)]
  erw [Matrix.of_apply]

private theorem suffixTrieABP_edge_last {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (vVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k ≠ 0) (hkd : k + 1 = d) (a : Fin n)
    (p : Fin ((suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((suffixTrieABP hd vVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (suffixTrieABP hd vVec).edge k hk a p q =
      let (_, w) := (suffixTrieEquiv n d r k hk0 (by omega)).symm p
      if w ⟨0, by omega⟩ = a then 1 else 0 := by
  dsimp only [suffixTrieABP]
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_left_of_eq_true (eq_true hkd)]
  erw [Matrix.of_apply]

private theorem suffixTrieABP_edge_mid {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (vVec : Fin r → (Fin d → Fin n) → F)
    {k : Nat} (hk : k < d) (hk0 : k ≠ 0) (hkd : k + 1 ≠ d) (a : Fin n)
    (p : Fin ((suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_lt hk⟩))
    (q : Fin ((suffixTrieABP hd vVec).width ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    (suffixTrieABP hd vVec).edge k hk a p q =
      let (pr, w) := (suffixTrieEquiv n d r k hk0 (by omega)).symm p
      let (qr, w') := (suffixTrieEquiv n d r (k + 1) (by omega) hkd).symm q
      if pr = qr ∧ reindexWord (by omega) w = trieWordCons a w' then 1 else 0 := by
  dsimp only [suffixTrieABP]
  rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hkd)]
  erw [Matrix.of_apply]

private noncomputable def stVert {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (vVec : Fin r → (Fin d → Fin n) → F) (k : Nat) (hk : k ≤ d)
    (hk0 : k ≠ 0) (hkd : k ≠ d) (qr : Fin r) (w : Fin (d - k) → Fin n) :
    Fin ((suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_le hk⟩) :=
  Fin.cast (show suffixTrieWidth n d r k =
    (suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_le hk⟩ from rfl)
    (suffixTrieEquiv n d r k hk0 hkd (qr, w))

private noncomputable def stUnpack {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (vVec : Fin r → (Fin d → Fin n) → F) (k : Nat) (hk : k ≤ d)
    (hk0 : k ≠ 0) (hkd : k ≠ d)
    (p : Fin ((suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_le hk⟩)) :
    Fin r × (Fin (d - k) → Fin n) :=
  (suffixTrieEquiv n d r k hk0 hkd).symm
    (Fin.cast (show (suffixTrieABP hd vVec).width ⟨k, Nat.lt_succ_of_le hk⟩ =
      suffixTrieWidth n d r k from rfl) p)

private theorem stUnpack_stVert {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (vVec : Fin r → (Fin d → Fin n) → F) (k : Nat) (hk : k ≤ d)
    (hk0 : k ≠ 0) (hkd : k ≠ d) (hk0' : k ≠ 0) (hkd' : k ≠ d)
    (qr : Fin r) (w : Fin (d - k) → Fin n) :
    stUnpack hd vVec k hk hk0 hkd (stVert hd vVec k hk hk0' hkd' qr w) = (qr, w) := by
  dsimp only [stUnpack, stVert]
  exact (suffixTrieEquiv n d r k hk0 hkd).symm_apply_apply _

private theorem evalSeg_cons_apply {F : Type*} [Semiring F] {n d : Nat} (B : NCABP F n d) :
    ∀ (m k : Nat) (hkm : k + (m + 1) ≤ d) (v : Fin (m + 1) → Fin n)
      (p : Fin (B.width ⟨k, by omega⟩))
      (q : Fin (B.width ⟨k + (m + 1), by omega⟩)),
      B.evalSeg k (m + 1) hkm v p q =
        ∑ r : Fin (B.width ⟨k + 1, by omega⟩),
          B.edge k (by omega) (v 0) p r *
          B.evalSeg (k + 1) m (by omega) (Fin.tail v) r
            (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) q)
  | 0, k, hkm, v, p, q => by
      simp [NCABP.evalSeg, Matrix.mul_apply, Matrix.one_apply]
  | m + 1, k, hkm, v, p, q => by
      have ih := evalSeg_cons_apply B m k (by omega) (fun t => v t.castSucc) p
      have hL : B.evalSeg k (m + 2) hkm v p q =
          ∑ r' : Fin (B.width ⟨k + (m + 1), by omega⟩),
            B.evalSeg k (m + 1) (by omega) (fun t => v t.castSucc) p r' *
            B.edge (k + (m + 1)) hkm (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) r' q := rfl
      have hsub :
          (∑ r' : Fin (B.width ⟨k + (m + 1), by omega⟩),
            B.evalSeg k (m + 1) (by omega) (fun t => v t.castSucc) p r' *
            B.edge (k + (m + 1)) hkm (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) r' q) =
          ∑ r' : Fin (B.width ⟨k + (m + 1), by omega⟩),
            (∑ r : Fin (B.width ⟨k + 1, by omega⟩),
              B.edge k (by omega) (v 0) p r *
              B.evalSeg (k + 1) m (by omega) (fun t => Fin.tail v t.castSucc) r
                (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) r')) *
            B.edge (k + (m + 1)) hkm (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) r' q := by
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [ih r']
        rfl
      rw [hL, hsub]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hk1m : k + 1 + m < d := by omega
      have hkeq : k + (m + 1) = k + 1 + m := Nat.add_right_comm k m 1
      change _ = ∑ r' : Fin (B.width ⟨k + 1 + m, by omega⟩),
        B.evalSeg (k + 1) m (by omega) (fun t => Fin.tail v t.castSucc) r r' *
        B.edge (k + 1 + m) hk1m (Fin.tail v ⟨m, Nat.lt_succ_self m⟩) r'
          (Fin.cast (congrArg B.width (Fin.ext (by dsimp; omega))) q)
      refine Fintype.sum_equiv (finCongr (congrArg B.width (Fin.ext (by dsimp; omega)))) _ _
        fun r' => ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · exact ncabp_evalSeg_congr B (by omega) (by omega) rfl rfl (fun _ _ _ => rfl) rfl rfl
      · exact ncabp_edge_congr B hkm hk1m hkeq rfl rfl (by simp)

private theorem suffixTrieABP_evalSeg_gt {F : Type*} [Semiring F] {n d r : Nat} (hd : 1 ≤ d)
    (vVec : Fin r → (Fin d → Fin n) → F) :
    ∀ (m k : Nat) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hkm : k + m = d) (v : Fin m → Fin n)
      (qr : Fin r) (w : Fin (d - k) → Fin n)
      (qd : Fin ((suffixTrieABP hd vVec).width ⟨k + m, by omega⟩)),
      (suffixTrieABP hd vVec).evalSeg k m (by omega) v
        (stVert hd vVec k (by omega) (by omega) (by omega) qr w) qd =
        if (fun t : Fin m => w ⟨t.val, by omega⟩) = v then 1 else 0
  | 0, _, _, hm1, _, _, _, _, _ => absurd hm1 (by omega)
  | 1, k, hk1, _, hkm, v, qr, w, qd => by
      simp only [NCABP.evalSeg, Matrix.one_mul]
      have hk0 : k ≠ 0 := by omega
      erw [suffixTrieABP_edge_last hd vVec (by omega) hk0 hkm]
      have hup : (suffixTrieEquiv n d r k hk0 (by omega)).symm
          (stVert hd vVec k (by omega) (by omega) (by omega) qr w) = (qr, w) :=
        stUnpack_stVert hd vVec k (by omega) hk0 (by omega) (by omega) (by omega) qr w
      rw [hup]
      have hweq : (w ⟨0, by omega⟩ = v ⟨0, Nat.zero_lt_succ 0⟩) ↔
          (fun t : Fin 1 => w ⟨t.val, by omega⟩) = v := by
        constructor
        · intro h; funext j; fin_cases j; exact h
        · intro h; exact congrFun h 0
      by_cases h1 : w ⟨0, by omega⟩ = v ⟨0, Nat.zero_lt_succ 0⟩
      · simp only [eq_true h1, eq_true (hweq.mp h1), ↓reduceIte]
      · simp only [eq_false h1, eq_false (fun h2 => h1 (hweq.mpr h2)), ↓reduceIte]
  | m + 2, k, hk1, _, hkm, v, qr, w, qd => by
      have ih := suffixTrieABP_evalSeg_gt hd vVec (m + 1) (k + 1) (by omega) (by omega)
        (by omega) (Fin.tail v)
      rw [evalSeg_cons_apply]
      have hk0 : k ≠ 0 := by omega
      have hkd1 : k + 1 ≠ d := by omega
      let eK1 : Fin r × (Fin (d - (k + 1)) → Fin n) ≃
          Fin ((suffixTrieABP hd vVec).width ⟨k + 1, Nat.lt_succ_of_lt (by omega)⟩) :=
        suffixTrieEquiv n d r (k + 1) (by omega) hkd1
      have hsum :
          (∑ q, (suffixTrieABP hd vVec).edge k (by omega) (v 0)
              (stVert hd vVec k (by omega) (by omega) (by omega) qr w) q *
            (suffixTrieABP hd vVec).evalSeg (k + 1) (m + 1) (by omega) (Fin.tail v) q
              (Fin.cast (congrArg (suffixTrieABP hd vVec).width (Fin.ext (by dsimp; omega))) qd)) =
          ∑ q : Fin r × (Fin (d - (k + 1)) → Fin n),
            (if qr = q.1 ∧ reindexWord (by omega) w = trieWordCons (v 0) q.2 then 1 else 0) *
            (if (fun t : Fin (m + 1) => q.2 ⟨t.val, by omega⟩) = Fin.tail v then 1 else 0) := by
        refine Fintype.sum_equiv eK1.symm _ _ fun q => ?_
        have hqe : q = stVert hd vVec (k + 1) (by omega) (by omega) hkd1
            (eK1.symm q).1 (eK1.symm q).2 := (eK1.apply_symm_apply q).symm
        refine congrArg₂ (· * ·) ?_ ?_
        · erw [suffixTrieABP_edge_mid hd vVec (by omega) hk0 hkd1]
          have hs1 : (suffixTrieEquiv n d r k hk0 (by omega)).symm
              (stVert hd vVec k (by omega) (by omega) (by omega) qr w) = (qr, w) :=
            stUnpack_stVert hd vVec k (by omega) hk0 (by omega) (by omega) (by omega) qr w
          rw [hs1]
          rfl
        · conv_lhs => arg 6; rw [hqe]
          exact ih (eK1.symm q).1 (eK1.symm q).2 _
      rw [hsum]
      let wTail : Fin (d - (k + 1)) → Fin n := fun t => w ⟨t.val + 1, by omega⟩
      rw [Finset.sum_eq_single (qr, wTail)]
      · by_cases hhead : w ⟨0, by omega⟩ = v 0
        · have hcons : reindexWord (by omega) w = trieWordCons (v 0) wTail := by
            funext j
            simp only [reindexWord, Function.comp_apply]
            refine Fin.cases ?_ ?_ j
            · simp only [trieWordCons, Fin.cons_zero, ← hhead]
              exact congrArg w (Fin.ext rfl)
            · intro t
              simp only [trieWordCons, Fin.cons_succ, wTail]
              exact congrArg w (Fin.ext rfl)
          simp only [hcons, true_and, ↓reduceIte, one_mul]
          have htail_eq : (fun t : Fin (m + 1) => wTail ⟨t.val, by omega⟩) = Fin.tail v ↔
              (fun t : Fin (m + 2) => w ⟨t.val, by omega⟩) = v := by
            constructor
            · intro ht
              funext j
              refine Fin.cases hhead ?_ j
              · intro t; exact congrFun ht t
            · intro hwv
              funext t
              exact congrFun hwv t.succ
          by_cases h1 : (fun t : Fin (m + 1) => wTail ⟨t.val, by omega⟩) = Fin.tail v
          · simp only [eq_true h1, eq_true (htail_eq.mp h1), ↓reduceIte]
          · simp only [eq_false h1, eq_false (fun h2 => h1 (htail_eq.mpr h2)), ↓reduceIte]
        · have hne : ¬ (reindexWord (by omega) w = trieWordCons (v 0) wTail) := by
            intro heq
            apply hhead
            exact congrFun heq 0
          have hne_full : ¬ ((fun t : Fin (m + 2) => w ⟨t.val, by omega⟩) = v) := by
            intro heq; apply hhead; exact congrFun heq 0
          simp [hne, hne_full]
      · intro q _ hq
        by_cases h1 : qr = q.1 ∧ reindexWord (by omega) w = trieWordCons (v 0) q.2
        · exfalso
          apply hq
          refine Prod.ext h1.1.symm ?_
          funext t
          have hts := congrFun h1.2 t.succ
          simp only [reindexWord, Function.comp_apply, trieWordCons, Fin.cons_succ] at hts
          exact hts.symm.trans (congrArg w (Fin.ext (by simp)))
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem suffixTrieABP_evalSeg_zero {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (vVec : Fin r → (Fin d → Fin n) → F) (v : Fin d → Fin n)
    (p : Fin ((suffixTrieABP hd vVec).width ⟨0, Nat.zero_lt_succ d⟩))
    (qd : Fin ((suffixTrieABP hd vVec).width ⟨0 + d, by omega⟩)) :
    (suffixTrieABP hd vVec).evalSeg 0 d (by omega) v p qd =
      vVec (Fin.cast (suffixTrieWidth_zero n d r hd) p) v := by
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          simp only [NCABP.evalSeg, Matrix.one_mul]
          erw [suffixTrieABP_edge_zero_eq hd vVec (by omega) rfl rfl]
          congr 1
          funext j; fin_cases j; rfl
      | succ m' =>
          rw [evalSeg_cons_apply]
          have h1d : (0 + 1 : Nat) ≠ m' + 2 := by omega
          let e1 : Fin r × (Fin (m' + 2 - 1) → Fin n) ≃
              Fin ((suffixTrieABP hd vVec).width ⟨1, Nat.lt_succ_of_lt (by omega)⟩) :=
            suffixTrieEquiv n (m' + 2) r 1 (by omega) h1d
          let pFin : Fin r := Fin.cast (suffixTrieWidth_zero n (m' + 2) r hd) p
          have hsum :
              (∑ q, (suffixTrieABP hd vVec).edge 0 (by omega) (v 0) p q *
                (suffixTrieABP hd vVec).evalSeg 1 (m' + 1) (by omega) (Fin.tail v) q
                  (Fin.cast (congrArg (suffixTrieABP hd vVec).width
                    (Fin.ext (by dsimp; omega))) qd)) =
              ∑ q : Fin r × (Fin (m' + 2 - 1) → Fin n),
                (if pFin = q.1 then vVec pFin (reindexWord (by omega) (trieWordCons (v 0) q.2))
                  else 0) *
                (if (fun t : Fin (m' + 1) => q.2 ⟨t.val, by omega⟩) = Fin.tail v then 1 else 0) := by
            refine Fintype.sum_equiv e1.symm _ _ fun q => ?_
            have hqe : q = stVert hd vVec 1 (by omega) (by omega) h1d (e1.symm q).1 (e1.symm q).2 :=
              (e1.apply_symm_apply q).symm
            refine congrArg₂ (· * ·) ?_ ?_
            · erw [suffixTrieABP_edge_zero_lt hd vVec (by omega) rfl h1d]
              rfl
            · conv_lhs => arg 6; rw [hqe]
              exact suffixTrieABP_evalSeg_gt hd vVec (m' + 1) 1 (le_refl 1) (by omega)
                (by omega) (Fin.tail v) (e1.symm q).1 (e1.symm q).2 _
          rw [hsum, Finset.sum_eq_single (pFin, reindexWord (by omega) (Fin.tail v))]
          · have htail_rw : (fun t : Fin (m' + 1) =>
                (reindexWord (by omega) (Fin.tail v) : Fin (m' + 2 - 1) → Fin n) ⟨t.val, by omega⟩) =
                Fin.tail v := by
              funext t; rfl
            rw [htail_rw]
            simp only [↓reduceIte, mul_one]
            congr 1
            funext j
            simp only [reindexWord, Function.comp_apply]
            refine Fin.cases ?_ ?_ j
            · simp [trieWordCons]
            · intro t; rfl
          · intro q _ hq
            by_cases h1 : pFin = q.1
            · have hne2 : ¬ ((fun t : Fin (m' + 1) => q.2 ⟨t.val, by omega⟩) = Fin.tail v) := by
                intro heq
                apply hq
                refine Prod.ext h1.symm ?_
                funext t
                exact congrFun heq ⟨t.val, by omega⟩
              simp only [eq_false hne2, ↓reduceIte, mul_zero]
            · simp only [eq_false h1, ↓reduceIte, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem stUnpack_cast_snd {F : Type*} [Semiring F] {n d r k₁ k₂ : Nat} (hd : 1 ≤ d)
    (vVec : Fin r → (Fin d → Fin n) → F)
    (hk₁ : k₁ ≤ d) (hk0₁ : k₁ ≠ 0) (hkd₁ : k₁ ≠ d)
    (hk₂ : k₂ ≤ d) (hk0₂ : k₂ ≠ 0) (hkd₂ : k₂ ≠ d) (hk : k₁ = k₂)
    (p₁ : Fin ((suffixTrieABP hd vVec).width ⟨k₁, Nat.lt_succ_of_le hk₁⟩))
    (p₂ : Fin ((suffixTrieABP hd vVec).width ⟨k₂, Nat.lt_succ_of_le hk₂⟩))
    (hp : p₁.val = p₂.val) :
    (stUnpack hd vVec k₁ hk₁ hk0₁ hkd₁ p₁).2 =
      reindexWord (by omega) (stUnpack hd vVec k₂ hk₂ hk0₂ hkd₂ p₂).2 := by
  subst hk
  have hp' : p₁ = p₂ := Fin.ext hp
  subst hp'
  rfl

private theorem suffixTrieABP_path_implies {F : Type*} [Semiring F] {n d r : Nat}
    (hd : 1 ≤ d) (vVec : Fin r → (Fin d → Fin n) → F)
    (q : ∀ k : Fin (d + 1), Fin ((suffixTrieABP hd vVec).width k)) (v : Fin d → Fin n)
    (hstep : ∀ (k : Nat) (hk : k < d),
      (suffixTrieABP hd vVec).edge k hk (v ⟨k, hk⟩)
        (q ⟨k, Nat.lt_succ_of_lt hk⟩) (q ⟨k + 1, Nat.succ_lt_succ hk⟩) ≠ 0) :
    vVec (Fin.cast (suffixTrieWidth_zero n d r hd) (q ⟨0, Nat.zero_lt_succ d⟩)) v ≠ 0 := by
  have hmid : ∀ (m : Nat) (hm1 : 1 ≤ m) (hmd : m < d),
      (stUnpack hd vVec (d - m) (by omega) (by omega) (by omega) (q ⟨d - m, by omega⟩)).2 =
        (fun t : Fin (d - (d - m)) => v ⟨(d - m) + t.val, by omega⟩) := by
    intro m hm1 hmd
    induction m with
    | zero => omega
    | succ m' ih =>
        by_cases hm0 : m' = 0
        · subst hm0
          have hs := hstep (d - 1) (by omega)
          have h10 : d - 1 ≠ 0 := by omega
          have h1d : d - 1 + 1 = d := by omega
          rw [suffixTrieABP_edge_last hd vVec (by omega) h10 h1d] at hs
          dsimp only at hs
          split_ifs at hs with heq
          · change (stUnpack hd vVec (d - 1) (by omega) (by omega) (by omega)
                (q ⟨d - 1, by omega⟩)).2 = _
            have hup : (suffixTrieEquiv n d r (d - 1) h10 (by omega)).symm
                (q ⟨d - 1, Nat.lt_succ_of_lt (by omega)⟩) =
                stUnpack hd vVec (d - 1) (by omega) (by omega) (by omega)
                  (q ⟨d - 1, by omega⟩) := rfl
            rw [hup] at heq
            funext t
            have ht0 : t.val = 0 := by have := t.isLt; omega
            have ht : t = ⟨0, by omega⟩ := Fin.ext ht0
            rw [ht, heq]
            exact congrArg v (Fin.ext rfl)
          · exact absurd rfl hs
        · have ih' := ih (by omega) (by omega)
          have hsub1 : d - (m' + 1) + 1 = d - m' := by omega
          have hne0 : d - (m' + 1) ≠ 0 := by omega
          have hned : d - (m' + 1) + 1 ≠ d := by omega
          have hs := hstep (d - (m' + 1)) (by omega)
          rw [suffixTrieABP_edge_mid hd vVec (by omega) hne0 hned] at hs
          dsimp only at hs
          split_ifs at hs with heq
          · have h2' := stUnpack_cast_snd hd vVec
              (by omega) (by omega) hned (by omega) (by omega) (by omega) hsub1
              (q ⟨d - (m' + 1) + 1, Nat.succ_lt_succ (by omega)⟩)
              (q ⟨d - m', by omega⟩)
              (dep_fin_val_eq (Fin.ext (by dsimp; exact hsub1)))
            change (stUnpack hd vVec (d - (m' + 1)) (by omega) (by omega) (by omega)
                (q ⟨d - (m' + 1), by omega⟩)).2 = _
            have hup : (suffixTrieEquiv n d r (d - (m' + 1)) hne0 (by omega)).symm
                (q ⟨d - (m' + 1), Nat.lt_succ_of_lt (by omega)⟩) =
                stUnpack hd vVec (d - (m' + 1)) (by omega) (by omega) (by omega)
                  (q ⟨d - (m' + 1), by omega⟩) := rfl
            have hup2 : (suffixTrieEquiv n d r (d - (m' + 1) + 1) (by omega) hned).symm
                (q ⟨d - (m' + 1) + 1, Nat.succ_lt_succ (by omega)⟩) =
                stUnpack hd vVec (d - (m' + 1) + 1) (by omega) (by omega) hned
                  (q ⟨d - (m' + 1) + 1, Nat.succ_lt_succ (by omega)⟩) := rfl
            rw [hup, hup2] at heq
            funext t
            by_cases ht0 : t.val = 0
            · have ht_zero : t = ⟨0, by omega⟩ := Fin.ext ht0
              have hcast0 := congrFun heq.2 0
              simp only [reindexWord, Function.comp_apply, trieWordCons] at hcast0
              have h0eq : (⟨0, Nat.zero_lt_succ _⟩ :
                  Fin (d - (d - (m' + 1) + 1) + 1)) = 0 := rfl
              change (stUnpack hd vVec (d - (m' + 1)) (by omega) hne0 (by omega)
                  (q ⟨d - (m' + 1), by omega⟩)).2 t = _
              have hidx0 : Fin.cast (by omega) (0 : Fin (d - (d - (m' + 1) + 1) + 1)) = t :=
                Fin.ext ht0.symm
              rw [hidx0] at hcast0
              rw [hcast0, ht_zero]
              rfl
            · have ht_sub : t.val - 1 < d - (d - (m' + 1) + 1) := by omega
              have hcast1 := congrFun heq.2 (Fin.succ ⟨t.val - 1, ht_sub⟩)
              have ht_eq : Fin.cast (by omega) (Fin.succ ⟨t.val - 1, ht_sub⟩) = t :=
                Fin.ext (by dsimp; omega)
              simp only [reindexWord, Function.comp_apply, trieWordCons, Fin.cons_succ] at hcast1
              rw [ht_eq] at hcast1
              change (stUnpack hd vVec (d - (m' + 1)) (by omega) hne0 (by omega)
                  (q ⟨d - (m' + 1), by omega⟩)).2 t = _
              rw [hcast1, h2']
              simp only [reindexWord]
              rw [ih']
              exact congrArg v (Fin.ext (by dsimp; omega))
          · exact absurd rfl hs
  cases d with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          have hs := hstep 0 (by omega)
          rw [suffixTrieABP_edge_zero_eq hd vVec (by omega) rfl rfl] at hs
          have hv : vVec (Fin.cast (suffixTrieWidth_zero n (0 + 1) r hd)
                (q ⟨0, Nat.zero_lt_succ (0 + 1)⟩)) v =
              vVec (Fin.cast (suffixTrieWidth_zero n (0 + 1) r hd)
                (q ⟨0, Nat.lt_succ_of_lt (by omega)⟩))
                (reindexWord (by omega) fun _ : Fin 1 => v ⟨0, by omega⟩) :=
            congrArg₂ vVec (Fin.ext rfl) (by funext j; fin_cases j; rfl)
          rw [hv]; exact hs
      | succ m' =>
          have hfirst := hmid (m' + 1) (by omega) (by omega)
          have h0d : (0 + 1 : Nat) ≠ m' + 2 := by omega
          have hs := hstep 0 (by omega)
          rw [suffixTrieABP_edge_zero_lt hd vVec (by omega) rfl h0d] at hs
          dsimp only at hs
          split_ifs at hs with heq
          · have hsub : 0 + 1 = (m' + 2) - (m' + 1) := by omega
            have hidx : (⟨0 + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (m' + 2 + 1)) =
                ⟨(m' + 2) - (m' + 1), by omega⟩ := Fin.ext (by dsimp; exact hsub)
            have hfirst' := stUnpack_cast_snd hd vVec
              (by omega) (by omega) h0d (by omega) (by omega) (by omega) hsub
              (q ⟨0 + 1, Nat.succ_lt_succ (by omega)⟩)
              (q ⟨(m' + 2) - (m' + 1), by omega⟩)
              (dep_fin_val_eq (f := fun x : Fin (m' + 2 + 1) => q x) hidx)
            have hup1 : (suffixTrieEquiv n (m' + 2) r (0 + 1) (by omega) h0d).symm
                (q ⟨0 + 1, Nat.succ_lt_succ (by omega)⟩) =
                stUnpack hd vVec (0 + 1) (by omega) (by omega) h0d
                  (q ⟨0 + 1, Nat.succ_lt_succ (by omega)⟩) := rfl
            erw [hup1] at heq hs
            have hv : vVec (Fin.cast (suffixTrieWidth_zero n (m' + 2) r hd)
                  (q ⟨0, Nat.zero_lt_succ (m' + 2)⟩)) v =
                vVec (Fin.cast (suffixTrieWidth_zero n (m' + 2) r hd)
                  (q ⟨0, Nat.zero_lt_succ (m' + 2)⟩))
                  (reindexWord (by omega) (trieWordCons (v ⟨0, by omega⟩)
                    (stUnpack hd vVec (0 + 1) (by omega) (by omega) h0d
                      (q ⟨0 + 1, Nat.succ_lt_succ (by omega)⟩)).2)) := by
              refine congrArg₂ vVec (Fin.ext rfl) ?_
              funext j
              have hj_lt := j.isLt
              simp only [reindexWord, Function.comp_apply]
              by_cases hj : j.val = 0
              · have h0 : Fin.cast rfl j = 0 := Fin.ext hj
                rw [h0, trieWordCons, Fin.cons_zero]
                exact congrArg v (Fin.ext (by simp [hj]))
              · have hj_sub : j.val - 1 < (m' + 2) - (0 + 1) := by omega
                have hcast_j : Fin.cast (by omega) j =
                    Fin.succ ⟨j.val - 1, hj_sub⟩ := Fin.ext (by dsimp; omega)
                rw [hcast_j]
                simp only [trieWordCons, Fin.cons_succ]
                have h1' := congrFun hfirst' ⟨j.val - 1, hj_sub⟩
                rw [h1']
                simp only [reindexWord, Function.comp_apply]
                rw [hfirst]
                exact congrArg v (Fin.ext (by
                  dsimp; rw [show (m' + 2) - (m' + 1) = 1 by omega]; omega))
            erw [hv]
            exact hs
          · exact absurd rfl hs

-- Cast degree of an `NCABP` along a `Nat` equality.
private def castDegNCABP {F : Type*} {n d₁ d₂ : Nat} (hd : d₁ = d₂) (B : NCABP F n d₁) :
    NCABP F n d₂ :=
  hd ▸ B

private theorem castDegNCABP_evalPoly {F : Type*} [Semiring F] {n d₁ d₂ : Nat} (hd : d₁ = d₂)
    (B : NCABP F n d₁) : (castDegNCABP hd B).evalPoly = B.evalPoly := by
  subst hd; rfl

private theorem castDegNCABP_width {F : Type*} {n d₁ d₂ : Nat} (hd : d₁ = d₂)
    (B : NCABP F n d₁) (k : Fin (d₂ + 1)) :
    (castDegNCABP hd B).width k = B.width (Fin.cast (by rw [hd]) k) := by
  subst hd; rfl

private theorem castDegNCABP_isMonotone {F : Type*} [Semiring F] [LE F] {n d₁ d₂ : Nat}
    (hd : d₁ = d₂) {B : NCABP F n d₁} (hB : IsMonotoneNCABP B) :
    IsMonotoneNCABP (castDegNCABP hd B) := by
  subst hd; exact hB

private theorem castDegNCABP_isWeaklyMonotone {F : Type*} [Semiring F] {n d₁ d₂ : Nat}
    (hd : d₁ = d₂) {B : NCABP F n d₁} (hB : IsWeaklyMonotoneNCABP B) :
    IsWeaklyMonotoneNCABP (castDegNCABP hd B) := by
  subst hd; exact hB

-- Unified constructive trie ABP realizing `nisanMat f d i = ∑ q, u q v q^T`.
private noncomputable def outerProductABP {F : Type} [Field F] {n d r : Nat} (i : Fin (d + 1))
    (u : Fin r → (Fin i.val → Fin n) → F) (v : Fin r → (Fin (d - i.val) → Fin n) → F) :
    NCABP F n d :=
  if hr0 : r = 0 then
    { width := fun _ => 0
      init := Fin.elim0
      final := Fin.elim0
      edge := fun _ _ _ => Matrix.of fun p _ => Fin.elim0 p }
  else if hd0 : d = 0 then
    castDegNCABP hd0.symm
      { width := fun _ => r
        init := fun q => u q (reindexWord (by omega) emptyWord)
        final := fun q => v q (reindexWord (by omega) (emptySuffix (n := n) (d := d)))
        edge := fun _ hk => absurd hk (Nat.not_lt_zero _) }
  else if hi0 : i.val = 0 then
    suffixTrieABP (Nat.pos_of_ne_zero hd0) fun q v' =>
      u q (reindexWord (by omega) emptyWord) * v q (reindexWord (by omega) v')
  else if hid : i.val = d then
    prefixTrieABP (Nat.pos_of_ne_zero hd0) fun q u' =>
      u q (reindexWord (by omega) u') * v q (reindexWord (by omega) (emptySuffix (n := n) (d := d)))
  else
    let hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
    let hj1 : 1 ≤ d - i.val := by have := i.isLt; omega
    let hsum_deg : i.val + (d - i.val) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
    let L := prefixTrieABP hi1 u
    let R := suffixTrieABP hj1 v
    have hw_match : L.width ⟨i.val, Nat.lt_succ_self i.val⟩ =
        R.width ⟨0, Nat.zero_lt_succ (d - i.val)⟩ :=
      (prefixTrieWidth_full n i.val r hi1).trans (suffixTrieWidth_zero n (d - i.val) r hj1).symm
    castDegNCABP hsum_deg (glueNCABP hi1 hj1 L R hw_match)

private theorem outerProductABP_width {F : Type} [Field F] {n d r : Nat} (i : Fin (d + 1))
    (u : Fin r → (Fin i.val → Fin n) → F) (v : Fin r → (Fin (d - i.val) → Fin n) → F) :
    (outerProductABP i u v).width i = r := by
  dsimp only [outerProductABP]
  split_ifs with hr0 hd0 hi0 hid
  · exact hr0.symm
  · rw [castDegNCABP_width]
  · have hi_eq : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0
    exact (congrArg (suffixTrieABP (Nat.pos_of_ne_zero hd0)
      (fun q v' => u q (reindexWord hi0 emptyWord) * v q (reindexWord (by omega) v'))).width
      hi_eq).trans (suffixTrieWidth_zero n d r (Nat.pos_of_ne_zero hd0))
  · have hi_eq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
    exact (congrArg (prefixTrieABP (Nat.pos_of_ne_zero hd0)
      (fun q u' => u q (reindexWord hid u') *
        v q (reindexWord (by omega) (emptySuffix (n := n) (d := d))))).width
      hi_eq).trans (prefixTrieWidth_full n d r (Nat.pos_of_ne_zero hd0))
  · rw [castDegNCABP_width]
    dsimp only [glueNCABP]
    rw [dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
    exact prefixTrieWidth_full n i.val r (Nat.pos_of_ne_zero hi0)

private theorem outerProductABP_evalPoly {F : Type} [Field F] {n d r : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (i : Fin (d + 1))
    (u : Fin r → (Fin i.val → Fin n) → F) (v : Fin r → (Fin (d - i.val) → Fin n) → F)
    (hM : nisanMat f d i.val = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q)) :
    (outerProductABP i u v).evalPoly = f := by
  by_cases hr0 : r = 0
  · have hB_eq : outerProductABP i u v =
        { width := fun _ => 0
          init := Fin.elim0
          final := Fin.elim0
          edge := fun _ _ _ => Matrix.of fun p _ => Fin.elim0 p } := by
      dsimp only [outerProductABP]; rw [dite_eq_left_of_eq_true (eq_true hr0)]
    rw [hB_eq]
    subst hr0
    have hf0 : f = 0 := by
      apply eq_of_isHomog_of_ncCoeff_ofFn hf (isHomogNCPoly_zero d)
      intro w
      have hi_le : i.val ≤ d := Nat.le_of_lt_succ i.isLt
      let u' : Fin i.val → Fin n := fun t => w ⟨t.val, by omega⟩
      let v' : Fin (d - i.val) → Fin n := fun t => w ⟨i.val + t.val, by omega⟩
      have hw_app : List.ofFn u' ++ List.ofFn v' = List.ofFn w := by
        apply List.ext_getElem
        · simp; omega
        · intro t ht1 _
          simp only [List.length_append, List.length_ofFn] at ht1
          by_cases ht : t < i.val
          · simp [u', List.getElem_append_left, ht]
          · have hi_le' : (List.ofFn u').length ≤ t := by simp [Nat.le_of_not_lt ht]
            rw [List.getElem_append_right hi_le']
            simp [v', show i.val + (t - i.val) = t by omega]
      have hm := congrFun (congrFun hM u') v'
      simp only [nisanMat, hw_app, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply] at hm
      simpa using hm
    rw [hf0]
    apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog _) (isHomogNCPoly_zero d)
    intro w
    rw [NCABP.ncCoeff_evalPoly_ofFn, NCABP.evalWordCoeff]
    simp
  · by_cases hd0 : d = 0
    · let B0 : NCABP F n 0 :=
        { width := fun _ => r
          init := fun q => u q (reindexWord (by omega) emptyWord)
          final := fun q => v q (reindexWord (by omega) (emptySuffix (n := n) (d := d)))
          edge := fun _ hk => absurd hk (Nat.not_lt_zero _) }
      have hB_eq : outerProductABP i u v = castDegNCABP hd0.symm B0 := by
        dsimp only [outerProductABP]
        rw [dite_eq_right_of_eq_false (eq_false hr0), dite_eq_left_of_eq_true (eq_true hd0)]
      rw [hB_eq, castDegNCABP_evalPoly]
      have hf0 : IsHomogNCPoly 0 f := hd0 ▸ hf
      apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog B0) hf0
      intro w'
      rw [NCABP.ncCoeff_evalPoly_ofFn, NCABP.evalWordCoeff]
      have hi0' : i.val = 0 := by have := i.isLt; omega
      have hm := congrFun (congrFun hM (reindexWord (by omega) emptyWord))
        (reindexWord (by omega) (emptySuffix (n := n) (d := d)))
      have happ : List.ofFn (reindexWord (by omega) (emptyWord (n := n)) : Fin i.val → Fin n) ++
          List.ofFn (reindexWord (by omega) (emptySuffix (n := n) (d := d)) :
            Fin (d - i.val) → Fin n) = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_append, List.length_ofFn, hi0', hd0, Nat.sub_self, Nat.add_zero]
      simp only [nisanMat, happ, Matrix.sum_apply, Matrix.vecMulVec_apply] at hm
      have hw' : List.ofFn w' = [] := List.eq_nil_of_length_eq_zero (by simp)
      rw [hw', hm]
      simp only [NCABP.evalPrefix, Matrix.one_mulVec, dotProduct, B0]
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      by_cases hi0 : i.val = 0
      · let S := suffixTrieABP hd1 (fun q v' =>
            u q (reindexWord hi0 emptyWord) * v q (reindexWord (by omega) v'))
        have hB_eq : outerProductABP i u v = S := by
          dsimp only [outerProductABP]
          rw [dite_eq_right_of_eq_false (eq_false hr0),
            dite_eq_right_of_eq_false (eq_false hd0),
            dite_eq_left_of_eq_true (eq_true hi0)]
        rw [hB_eq]
        apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog S) hf
        intro w
        rw [NCABP.ncCoeff_evalPoly_ofFn, NCABP.evalWordCoeff]
        have hm := congrFun (congrFun hM (reindexWord (by omega) emptyWord))
          (reindexWord (by omega) w)
        have hw_app : List.ofFn (reindexWord (by omega) (emptyWord (n := n)) :
              Fin i.val → Fin n) ++
            List.ofFn (reindexWord (by omega) w : Fin (d - i.val) → Fin n) = List.ofFn w := by
          apply List.ext_getElem
          · simp [hi0]
          · intro t _ _
            have hlen0 : (List.ofFn (reindexWord (by omega) (emptyWord (n := n)) :
                Fin i.val → Fin n)).length = 0 := by simp [hi0]
            rw [List.getElem_append_right (by omega)]
            simp [reindexWord, hlen0]
        simp only [nisanMat, hw_app, Matrix.sum_apply, Matrix.vecMulVec_apply] at hm
        rw [hm]
        simp only [dotProduct, mulVec]
        have hS0 : S.width ⟨0, Nat.zero_lt_succ d⟩ = r := suffixTrieWidth_zero n d r hd1
        refine Fintype.sum_equiv (finCongr hS0) _ _ fun q => ?_
        rw [Finset.sum_eq_single ⟨0, by simp [S, suffixTrieABP, suffixTrieWidth]⟩]
        · rw [← evalSeg_zero_eq_evalPrefix_apply S d (le_refl d) w]
          rw [suffixTrieABP_evalSeg_zero hd1]
          have hini : S.init q = 1 := rfl
          have hfin : S.final ⟨0, by simp [S, suffixTrieABP, suffixTrieWidth]⟩ = 1 := rfl
          rw [hini, hfin, one_mul, mul_one]
          rfl
        · intro qd _ hqd
          exfalso; apply hqd; apply Fin.ext
          have := qd.isLt; simp [S, suffixTrieABP, suffixTrieWidth] at this; omega
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases hid : i.val = d
        · let P := prefixTrieABP hd1 (fun q u' => u q (reindexWord hid u') *
              v q (reindexWord (by omega) (emptySuffix (n := n) (d := d))))
          have hB_eq : outerProductABP i u v = P := by
            dsimp only [outerProductABP]
            rw [dite_eq_right_of_eq_false (eq_false hr0),
              dite_eq_right_of_eq_false (eq_false hd0),
              dite_eq_right_of_eq_false (eq_false hi0),
              dite_eq_left_of_eq_true (eq_true hid)]
          rw [hB_eq]
          apply eq_of_isHomog_of_ncCoeff_ofFn (NCABP.evalPoly_isHomog P) hf
          intro w
          rw [NCABP.ncCoeff_evalPoly_ofFn, NCABP.evalWordCoeff]
          have hm := congrFun (congrFun hM (reindexWord (by omega) w))
            (reindexWord (by omega) (emptySuffix (n := n) (d := d)))
          have hw_app : List.ofFn (reindexWord (by omega) w : Fin i.val → Fin n) ++
              List.ofFn (reindexWord (by omega) (emptySuffix (n := n) (d := d)) :
                Fin (d - i.val) → Fin n) = List.ofFn w := by
            apply List.ext_getElem
            · simp [hid]
            · intro t _ ht2
              have ht' : t < (List.ofFn (reindexWord (by omega) w :
                  Fin i.val → Fin n)).length := by
                simp [hid]; simp at ht2; exact ht2
              rw [List.getElem_append_left ht']
              simp [reindexWord]
          simp only [nisanMat, hw_app, Matrix.sum_apply, Matrix.vecMulVec_apply] at hm
          rw [hm]
          simp only [dotProduct, mulVec]
          rw [Finset.sum_eq_single ⟨0, by simp [P, prefixTrieABP, prefixTrieWidth]⟩]
          · have hini : P.init ⟨0, by simp [P, prefixTrieABP, prefixTrieWidth]⟩ = 1 := rfl
            rw [hini, one_mul]
            have hPd : P.width ⟨d, Nat.lt_succ_self d⟩ = r := prefixTrieWidth_full n d r hd1
            refine Fintype.sum_equiv (finCongr hPd) _ _ fun q => ?_
            rw [prefixTrieABP_evalPrefix_full hd1]
            have hfin : P.final q = 1 := rfl
            rw [hfin, mul_one]
            rfl
          · intro q0 _ hq0
            exfalso; apply hq0; apply Fin.ext
            have := q0.isLt; simp [P, prefixTrieABP, prefixTrieWidth] at this; omega
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
          have hj1 : 1 ≤ d - i.val := by have := i.isLt; omega
          have hsum_deg : i.val + (d - i.val) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
          let L := prefixTrieABP hi1 u
          let R := suffixTrieABP hj1 v
          have hw_match : L.width ⟨i.val, Nat.lt_succ_self i.val⟩ =
              R.width ⟨0, Nat.zero_lt_succ (d - i.val)⟩ :=
            (prefixTrieWidth_full n i.val r hi1).trans (suffixTrieWidth_zero n (d - i.val) r hj1).symm
          let G := glueNCABP hi1 hj1 L R hw_match
          have hB_eq : outerProductABP i u v = castDegNCABP hsum_deg G := by
            dsimp only [outerProductABP]
            rw [dite_eq_right_of_eq_false (eq_false hr0),
              dite_eq_right_of_eq_false (eq_false hd0),
              dite_eq_right_of_eq_false (eq_false hi0),
              dite_eq_right_of_eq_false (eq_false hid)]
          rw [hB_eq, castDegNCABP_evalPoly]
          have hG_hom : IsHomogNCPoly d G.evalPoly :=
            Eq.mp (congrArg (fun k => IsHomogNCPoly k G.evalPoly) hsum_deg) G.evalPoly_isHomog
          apply eq_of_isHomog_of_ncCoeff_ofFn hG_hom hf
          intro w
          let wu : Fin i.val → Fin n := fun t => w ⟨t.val, by omega⟩
          let wv : Fin (d - i.val) → Fin n := fun t => w ⟨i.val + t.val, by omega⟩
          have hfw : finWordAppend wu wv = reindexWord hsum_deg w := by
            funext t; simp only [finWordAppend, reindexWord, Function.comp_apply]
            split_ifs with ht
            · rfl
            · dsimp only [wv]; congr 1; apply Fin.ext; dsimp; omega
          have hsplit := G.evalPrefix_add i.val (d - i.val) (le_refl _) wu wv
          rw [hfw] at hsplit
          have hGeq : G.evalWordCoeff (reindexWord hsum_deg w) =
              ∑ q : Fin r, u q wu * v q wv := by
            rw [NCABP.evalWordCoeff, hsplit, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            have hgw0 : G.width ⟨0, Nat.zero_lt_succ _⟩ = 1 := by
              dsimp only [G, glueNCABP]
              rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le _))]
              dsimp only [L, prefixTrieABP, prefixTrieWidth]
              simp only [↓reduceIte]
            have hgwd : G.width ⟨i.val + (d - i.val), Nat.lt_succ_self _⟩ = 1 := by
              have hnot : ¬ (i.val + (d - i.val) ≤ i.val) := by omega
              dsimp only [G, glueNCABP]
              rw [dite_eq_right_of_eq_false (eq_false hnot)]
              dsimp only [R, suffixTrieABP, suffixTrieWidth]
              have heq_sub : i.val + (d - i.val) - i.val = d - i.val := by omega
              simp only [eq_true heq_sub, ↓reduceIte]
            have hgwi : G.width ⟨i.val, by omega⟩ = r := by
              dsimp only [G, glueNCABP]
              rw [dite_eq_left_of_eq_true (eq_true (le_refl i.val))]
              exact prefixTrieWidth_full n i.val r hi1
            have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
            change ∑ q : Fin (G.width ⟨i.val, by omega⟩),
                (∑ x : Fin (G.width ⟨0, Nat.zero_lt_succ _⟩),
                  G.init x * G.evalPrefix i.val (by omega) wu x q) *
                (∑ y : Fin (G.width ⟨i.val + (d - i.val), Nat.lt_succ_self _⟩),
                  G.evalSeg i.val (d - i.val) (le_refl _) wv q y * G.final y) =
              ∑ q : Fin r, u q wu * v q wv
            refine Fintype.sum_equiv (finCongr hgwi) _ _ fun q => ?_
            have hLpart :
                (∑ x, G.init x * G.evalPrefix i.val (by omega) wu x q) =
                u (Fin.cast hgwi q) wu := by
              rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · have hinit : G.init ⟨0, by omega⟩ = 1 := rfl
                rw [hinit, one_mul, glueNCABP_evalPrefix_left hi1 hj1 L R hw_match i.val le_rfl]
                exact prefixTrieABP_evalPrefix_full hi1 u wu _ _
              · intro x _ hx; exfalso; apply hx; apply Fin.ext; have := x.isLt; omega
              · intro hm; exact absurd (Finset.mem_univ _) hm
            have hRpart :
                (∑ y, G.evalSeg i.val (d - i.val) (le_refl _) wv q y * G.final y) =
                v (Fin.cast hgwi q) wv := by
              rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · have hfin : G.final ⟨0, by omega⟩ = 1 := rfl
                rw [hfin, mul_one,
                  glueNCABP_evalSeg_right hi1 hj1 L R hw_match (d - i.val) hj1 (le_refl _) wv]
                have hfL : ∀ x, L.final x = 1 := fun _ => rfl
                have hiR : ∀ x, R.init x = 1 := fun _ => rfl
                rw [hfL _, hiR _, one_mul, one_mul, suffixTrieABP_evalSeg_zero hj1 v wv]
                rfl
              · intro y _ hy; exfalso; apply hy; apply Fin.ext; have := y.isLt; omega
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hLpart, hRpart]
            rfl
          have hcoeff_cast : ncCoeff (List.ofFn w) G.evalPoly =
              ncCoeff (List.ofFn (reindexWord hsum_deg w)) G.evalPoly := by
            congr 1
            apply List.ext_getElem
            · simp only [List.length_ofFn, hsum_deg]
            · intro t _ _
              simp only [List.getElem_ofFn, reindexWord, Function.comp_apply]
              rfl
          rw [hcoeff_cast, NCABP.ncCoeff_evalPoly_ofFn G (reindexWord hsum_deg w), hGeq]
          have hm := congrFun (congrFun hM wu) wv
          have hw_app : List.ofFn wu ++ List.ofFn wv = List.ofFn w := by
            apply List.ext_getElem
            · simp [hsum_deg]
            · intro t ht1 _
              simp only [List.length_append, List.length_ofFn] at ht1
              by_cases ht : t < i.val
              · simp [wu, List.getElem_append_left, ht]
              · have hi_le' : (List.ofFn wu).length ≤ t := by simp [Nat.le_of_not_lt ht]
                rw [List.getElem_append_right hi_le']
                simp only [wv, List.getElem_ofFn, List.length_ofFn]
                exact congrArg w (Fin.ext (by dsimp; omega))
          simp only [nisanMat, Matrix.sum_apply, Matrix.vecMulVec_apply] at hm
          rw [hw_app] at hm
          exact hm.symm

private theorem outerProductABP_isWeaklyMonotone {F : Type} [Field F] {n d r : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (i : Fin (d + 1))
    (u : Fin r → (Fin i.val → Fin n) → F) (v : Fin r → (Fin (d - i.val) → Fin n) → F)
    (hsupp : ∀ q x y, u q x * v q y ≠ 0 → nisanMat f d i.val x y ≠ 0)
    (hM : nisanMat f d i.val = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q)) :
    IsWeaklyMonotoneNCABP (outerProductABP i u v) := by
  have hev : (outerProductABP i u v).evalPoly = f := outerProductABP_evalPoly hf i u v hM
  by_cases hr0 : r = 0
  · have hB_eq : outerProductABP i u v =
        { width := fun _ => 0
          init := Fin.elim0
          final := Fin.elim0
          edge := fun _ _ _ => Matrix.of fun p _ => Fin.elim0 p } := by
      dsimp only [outerProductABP]
      rw [dite_eq_left_of_eq_true (eq_true hr0)]
    rw [hB_eq]
    intro q; exact Fin.elim0 (q ⟨0, Nat.zero_lt_succ d⟩)
  · by_cases hd0 : d = 0
    · let B0 : NCABP F n 0 :=
        { width := fun _ => r
          init := fun q => u q (reindexWord (by omega) emptyWord)
          final := fun q => v q (reindexWord (by omega) (emptySuffix (n := n) (d := d)))
          edge := fun _ hk => absurd hk (Nat.not_lt_zero _) }
      have hB_eq : outerProductABP i u v = castDegNCABP hd0.symm B0 := by
        dsimp only [outerProductABP]
        rw [dite_eq_right_of_eq_false (eq_false hr0), dite_eq_left_of_eq_true (eq_true hd0)]
      rw [hB_eq] at hev ⊢
      refine castDegNCABP_isWeaklyMonotone hd0.symm ?_
      intro q w hpath
      rw [castDegNCABP_evalPoly] at hev
      rw [hev]
      have hnz : u _ (reindexWord (by omega) emptyWord) *
          v _ (reindexWord (by omega) (emptySuffix (n := n) (d := d))) ≠ 0 :=
        mul_ne_zero hpath.1 hpath.2.1
      have hs := hsupp _ _ _ hnz
      have happ : List.ofFn (reindexWord (by omega) (emptyWord (n := n)) : Fin i.val → Fin n) ++
          List.ofFn (reindexWord (by omega) (emptySuffix (n := n) (d := d)) :
            Fin (d - i.val) → Fin n) = List.ofFn w := by
        have hi0' : i.val = 0 := by have := i.isLt; omega
        have hl12 : (List.ofFn (reindexWord (by omega) (emptyWord (n := n)) :
              Fin i.val → Fin n) ++
            List.ofFn (reindexWord (by omega) (emptySuffix (n := n) (d := d)) :
              Fin (d - i.val) → Fin n)).length = 0 := by
          simp only [List.length_append, List.length_ofFn, hi0', hd0, Nat.sub_self, Nat.add_zero]
        have hl3 : (List.ofFn w).length = 0 := by simp
        rw [List.eq_nil_of_length_eq_zero hl3, List.eq_nil_of_length_eq_zero hl12]
      simpa [nisanMat, happ] using hs
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      by_cases hi0 : i.val = 0
      · have hB_eq : outerProductABP i u v = suffixTrieABP hd1 (fun q v' =>
            u q (reindexWord (by omega) emptyWord) * v q (reindexWord (by omega) v')) := by
          dsimp only [outerProductABP]
          rw [dite_eq_right_of_eq_false (eq_false hr0),
            dite_eq_right_of_eq_false (eq_false hd0),
            dite_eq_left_of_eq_true (eq_true hi0)]
        rw [hB_eq] at hev ⊢
        intro q w hpath
        rw [hev]
        have hnz := suffixTrieABP_path_implies hd1 _ q w hpath.2.2
        have hs := hsupp _ (reindexWord (by omega) emptyWord) (reindexWord (by omega) w) hnz
        have hw_app : List.ofFn (reindexWord (by omega) (emptyWord (n := n)) : Fin i.val → Fin n) ++
            List.ofFn (reindexWord (by omega) w : Fin (d - i.val) → Fin n) = List.ofFn w := by
          apply List.ext_getElem
          · simp [hi0]
          · intro t _ _
            have hlen0 : (List.ofFn (reindexWord (by omega) (emptyWord (n := n)) :
                Fin i.val → Fin n)).length = 0 := by simp [hi0]
            rw [List.getElem_append_right (by omega)]
            simp [reindexWord, hlen0]
        simpa [nisanMat, hw_app] using hs
      · by_cases hid : i.val = d
        · have hB_eq : outerProductABP i u v = prefixTrieABP hd1 (fun q u' =>
              u q (reindexWord (by omega) u') *
                v q (reindexWord (by omega) (emptySuffix (n := n) (d := d)))) := by
            dsimp only [outerProductABP]
            rw [dite_eq_right_of_eq_false (eq_false hr0),
              dite_eq_right_of_eq_false (eq_false hd0),
              dite_eq_right_of_eq_false (eq_false hi0),
              dite_eq_left_of_eq_true (eq_true hid)]
          rw [hB_eq] at hev ⊢
          intro q w hpath
          rw [hev]
          have hnz := prefixTrieABP_path_implies hd1 _ q w hpath.2.2
          have hs := hsupp _ (reindexWord (by omega) w)
            (reindexWord (by omega) (emptySuffix (n := n) (d := d))) hnz
          have hw_app : List.ofFn (reindexWord (by omega) w : Fin i.val → Fin n) ++
              List.ofFn (reindexWord (by omega) (emptySuffix (n := n) (d := d)) :
                Fin (d - i.val) → Fin n) = List.ofFn w := by
            apply List.ext_getElem
            · simp [hid]
            · intro t _ ht2
              have ht' : t < (List.ofFn (reindexWord (by omega) w : Fin i.val → Fin n)).length := by
                simp [hid]; simp at ht2; exact ht2
              rw [List.getElem_append_left ht']
              simp [reindexWord]
          simpa [nisanMat, hw_app] using hs
        · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
          have hj1 : 1 ≤ d - i.val := by have := i.isLt; omega
          have hsum_deg : i.val + (d - i.val) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
          let L := prefixTrieABP hi1 u
          let R := suffixTrieABP hj1 v
          have hw_match : L.width ⟨i.val, Nat.lt_succ_self i.val⟩ =
              R.width ⟨0, Nat.zero_lt_succ (d - i.val)⟩ :=
            (prefixTrieWidth_full n i.val r hi1).trans (suffixTrieWidth_zero n (d - i.val) r hj1).symm
          let G := glueNCABP hi1 hj1 L R hw_match
          have hB_eq : outerProductABP i u v = castDegNCABP hsum_deg G := by
            dsimp only [outerProductABP]
            rw [dite_eq_right_of_eq_false (eq_false hr0),
              dite_eq_right_of_eq_false (eq_false hd0),
              dite_eq_right_of_eq_false (eq_false hi0),
              dite_eq_right_of_eq_false (eq_false hid)]
          rw [hB_eq] at hev ⊢
          rw [castDegNCABP_evalPoly] at hev
          refine castDegNCABP_isWeaklyMonotone hsum_deg ?_
          intro qG wG hpathG
          have hG_coeff : ∀ w' : Fin (i.val + (d - i.val)) → Fin n,
              ncCoeff (List.ofFn w') G.evalPoly =
                ncCoeff (List.ofFn (reindexWord hsum_deg.symm w')) f := by
            intro w'
            rw [hev]
            congr 1
            apply List.ext_getElem
            · simp [hsum_deg]
            · intro t _ _; simp [reindexWord]
          let wu : Fin i.val → Fin n := fun t => wG ⟨t.val, by omega⟩
          let wv : Fin (d - i.val) → Fin n := fun t => wG ⟨i.val + t.val, by omega⟩
          let qL : ∀ k : Fin (i.val + 1), Fin (L.width k) := fun k =>
            Fin.cast (by simp [G, glueNCABP, Nat.le_of_lt_succ k.isLt]) (qG ⟨k.val, by omega⟩)
          let qR : ∀ k : Fin (d - i.val + 1), Fin (R.width k) := fun k =>
            if hk0 : k.val = 0 then
              Fin.cast (show R.width ⟨0, Nat.zero_lt_succ (d - i.val)⟩ = R.width k from
                congrArg R.width (Fin.ext hk0.symm))
                (Fin.cast hw_match (qL ⟨i.val, Nat.lt_succ_self i.val⟩))
            else Fin.cast (by
                have hnot : ¬ (i.val + k.val ≤ i.val) := by omega
                simp [G, glueNCABP, hnot])
              (qG ⟨i.val + k.val, by omega⟩)
          have hL_step : ∀ (k : Nat) (hk : k < i.val),
              L.edge k hk (wu ⟨k, hk⟩) (qL ⟨k, Nat.lt_succ_of_lt hk⟩)
                (qL ⟨k + 1, Nat.succ_lt_succ hk⟩) ≠ 0 := by
            intro k hk
            have hs := hpathG.2.2 k (by omega)
            rw [glueNCABP_edge_left hi1 hj1 L R hw_match (by omega) hk] at hs
            have hp1 : (Fin.cast (show G.width ⟨k, Nat.lt_succ_of_lt (by omega)⟩ =
                L.width ⟨k, Nat.lt_succ_of_lt hk⟩ from by
                dsimp only [G, glueNCABP]; exact dite_eq_left_of_eq_true (eq_true (Nat.le_of_lt hk)))
                (qG ⟨k, by omega⟩)).val = (qL ⟨k, Nat.lt_succ_of_lt hk⟩).val := rfl
            have hq1 : (Fin.cast (show G.width ⟨k + 1, Nat.succ_lt_succ (by omega)⟩ =
                L.width ⟨k + 1, Nat.succ_lt_succ hk⟩ from by
                dsimp only [G, glueNCABP]; exact dite_eq_left_of_eq_true (eq_true hk))
                (qG ⟨k + 1, by omega⟩)).val = (qL ⟨k + 1, Nat.succ_lt_succ hk⟩).val := rfl
            have he := ncabp_edge_congr L (by omega) hk rfl
              (rfl : wG ⟨k, by omega⟩ = wu ⟨k, hk⟩) hp1 hq1
            rw [he] at hs
            exact hs
          have hR_step : ∀ (k : Nat) (hk : k < d - i.val),
              R.edge k hk (wv ⟨k, hk⟩) (qR ⟨k, Nat.lt_succ_of_lt hk⟩)
                (qR ⟨k + 1, Nat.succ_lt_succ hk⟩) ≠ 0 := by
            intro k hk
            by_cases hk0 : k = 0
            · subst hk0
              have hs := hpathG.2.2 i.val (by omega)
              rw [glueNCABP_edge_mid hi1 hj1 L R hw_match (by omega) (by omega) rfl] at hs
              have hneR := right_ne_zero_of_mul hs
              have hp1 : (Fin.cast hw_match (Fin.cast (show G.width ⟨i.val, by omega⟩ =
                  L.width ⟨i.val, Nat.lt_succ_self i.val⟩ from by
                  dsimp only [G, glueNCABP]
                  exact dite_eq_left_of_eq_true (eq_true (le_refl i.val)))
                  (qG ⟨i.val, by omega⟩))).val =
                  (qR ⟨0, Nat.zero_lt_succ (d - i.val)⟩).val := rfl
              have hq1 : (Fin.cast (show G.width ⟨i.val + 1, by omega⟩ =
                  R.width ⟨1, Nat.succ_lt_succ hk⟩ from by
                  have hnot : ¬ (i.val + 1 ≤ i.val) := by omega
                  dsimp only [G, glueNCABP]
                  rw [dite_eq_right_of_eq_false (eq_false hnot)]
                  exact congrArg R.width (Fin.ext (by dsimp; omega)))
                  (qG ⟨i.val + 1, by omega⟩)).val =
                  (qR ⟨1, Nat.succ_lt_succ hk⟩).val := by
                dsimp only [qR]; rw [dite_eq_right_of_eq_false (eq_false Nat.one_ne_zero)]
              have he := ncabp_edge_congr R (by omega) hk rfl
                (rfl : wG ⟨i.val, by omega⟩ = wv ⟨0, hk⟩) hp1 hq1
              rw [he] at hneR
              exact hneR
            · have hs := hpathG.2.2 (i.val + k) (by omega)
              rw [glueNCABP_edge_right hi1 hj1 L R hw_match (by omega) (by omega) (by omega)] at hs
              have hp1 : (Fin.cast (show G.width ⟨i.val + k, by omega⟩ =
                  R.width ⟨i.val + k - i.val, by omega⟩ from by
                  have hnot : ¬ (i.val + k ≤ i.val) := by omega
                  dsimp only [G, glueNCABP]
                  exact dite_eq_right_of_eq_false (eq_false hnot))
                  (qG ⟨i.val + k, by omega⟩)).val =
                  (qR ⟨k, Nat.lt_succ_of_lt hk⟩).val := by
                dsimp only [qR]; rw [dite_eq_right_of_eq_false (eq_false hk0)]; rfl
              have hq1 : (Fin.cast (show G.width ⟨i.val + k + 1, by omega⟩ =
                  R.width ⟨i.val + k - i.val + 1, by omega⟩ from by
                  have hnot : ¬ (i.val + k + 1 ≤ i.val) := by omega
                  dsimp only [G, glueNCABP]
                  rw [dite_eq_right_of_eq_false (eq_false hnot)]
                  exact congrArg R.width (Fin.ext (by dsimp; omega)))
                  (qG ⟨i.val + k + 1, by omega⟩)).val =
                  (qR ⟨k + 1, Nat.succ_lt_succ hk⟩).val := by
                dsimp only [qR]
                rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero k))]
                exact dep_fin_val_eq (f := qG) (Fin.ext (Nat.add_assoc i.val k 1))
              have he := ncabp_edge_congr R (by omega) hk (by omega)
                (rfl : wG ⟨i.val + k, by omega⟩ = wv ⟨k, hk⟩) hp1 hq1
              rw [he] at hs
              exact hs
          have hu_nz := prefixTrieABP_path_implies hi1 u qL wu hL_step
          have hv_nz := suffixTrieABP_path_implies hj1 v qR wv hR_step
          have hqr_eq : Fin.cast (prefixTrieWidth_full n i.val r hi1)
              (qL ⟨i.val, Nat.lt_succ_self i.val⟩) =
              Fin.cast (suffixTrieWidth_zero n (d - i.val) r hj1)
                (qR ⟨0, Nat.zero_lt_succ (d - i.val)⟩) := by
            apply Fin.ext; rfl
          have hsup := hsupp _ wu wv (mul_ne_zero hu_nz hv_nz)
          have hw_app : List.ofFn wu ++ List.ofFn wv =
              List.ofFn (reindexWord hsum_deg.symm wG) := by
            apply List.ext_getElem
            · simp [hsum_deg]
            · intro t ht1 _
              simp only [List.length_append, List.length_ofFn] at ht1
              by_cases ht : t < i.val
              · simp [wu, reindexWord, List.getElem_append_left, ht]
              · have hi_le' : (List.ofFn wu).length ≤ t := by simp [Nat.le_of_not_lt ht]
                rw [List.getElem_append_right hi_le']
                simp [wv, reindexWord, show i.val + (t - i.val) = t by omega]
          have hsup' : ncCoeff (List.ofFn (reindexWord hsum_deg.symm wG)) f ≠ 0 := by
            simpa [nisanMat, hw_app] using hsup
          rwa [hG_coeff wG]

private theorem outerProductABP_isMonotone {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n d r : Nat} (i : Fin (d + 1))
    (u : Fin r → (Fin i.val → Fin n) → F) (v : Fin r → (Fin (d - i.val) → Fin n) → F)
    (hu : ∀ q x, 0 ≤ u q x) (hv : ∀ q y, 0 ≤ v q y) :
    IsMonotoneNCABP (outerProductABP i u v) := by
  dsimp only [outerProductABP]
  split_ifs with hr0 hd0 hi0 hid
  · exact ⟨fun q => Fin.elim0 q, fun q => Fin.elim0 q, fun _ _ _ p => Fin.elim0 p⟩
  · refine castDegNCABP_isMonotone _ ⟨fun q => hu q _, fun q => hv q _,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · exact suffixTrieABP_isMonotone _ fun q v' => mul_nonneg (hu q _) (hv q _)
  · exact prefixTrieABP_isMonotone _ fun q u' => mul_nonneg (hu q _) (hv q _)
  · exact castDegNCABP_isMonotone _ (isMonotoneNCABP_glue _ _ _
      (prefixTrieABP_isMonotone _ hu) (suffixTrieABP_isMonotone _ hv))

/-- **Proposition 3 (constructive trie realization):** given any outer-product witness of
`weakNonnegRank (nisanMat f d i)`, constructs a weakly monotone `NCABP F n d` computing `f` with
exact layer-`i` width `r`. -/
theorem prop3_converse_exists_abp {F : Type} [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (i : Fin (d + 1))
    {r : Nat} (hdecomp : HasWeakNonnegRank (nisanMat f d i.val) r) :
    ∃ B : NCABP F n d, IsWeaklyMonotoneNCABP B ∧ B.evalPoly = f ∧ B.width i = r := by
  obtain ⟨u, v, hsupp, hM⟩ := hdecomp
  exact ⟨outerProductABP i u v,
    outerProductABP_isWeaklyMonotone hf i u v hsupp hM,
    outerProductABP_evalPoly hf i u v hM,
    outerProductABP_width i u v⟩

/-- **Proposition 3 (exact layer-width characterization):** over every field `F` and for every
homogeneous degree-`d` polynomial `f : NCPoly F n` and layer `i : Fin (d + 1)`, the minimum
`i`-th layer width of a weakly monotone `NCABP` computing `f` equals `weakNonnegRank (nisanMat f d i)`. -/
theorem prop3_minWeakMonNCABPWidth_eq_weakNonnegRank {F : Type} [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (i : Fin (d + 1)) :
    minWeakMonNCABPWidth F d i f = weakNonnegRank (nisanMat f d i.val) := by
  obtain ⟨B, hBwm, hBeval, hBwidth⟩ := prop3_converse_exists_abp hf i (weakNonnegRank_spec _).1
  apply le_antisymm
  · exact Nat.sInf_le ⟨B, hBwm, hBeval, hBwidth⟩
  · exact le_csInf ⟨_, ⟨B, hBwm, hBeval, hBwidth⟩⟩ fun w ⟨B', hB', hev', hw'⟩ =>
      hw' ▸ (prop3_weaklyMonotone_width_ge_weakNonnegRank B' hB' hev').1 i

/-- **Proposition 1 (exact monotone layer-width characterization):** over every ordered field `F`
and for every nonnegative homogeneous degree-`d` polynomial `f : NCPoly F n`, the minimum `i`-th
layer width of a monotone `NCABP` computing `f` equals `nonnegRank (nisanMat f d i)`. -/
theorem prop1_minMonNCABPWidth_eq_nonnegRank {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n d : Nat} {f : NCPoly F n} (hf : IsHomogNCPoly d f)
    (hnn : ∀ w, 0 ≤ ncCoeff w f) (i : Fin (d + 1)) :
    minMonNCABPWidth F d i f = nonnegRank (nisanMat f d i.val) := by
  have hMnn : ∀ u v, 0 ≤ nisanMat f d i.val u v := fun u v => hnn _
  obtain ⟨u, v, hu, hv, hM⟩ := (nonnegRank_spec (nisanMat f d i.val) hMnn).1
  let B := outerProductABP i u v
  have hB : IsMonotoneNCABP B := outerProductABP_isMonotone i u v hu hv
  have hev : B.evalPoly = f := outerProductABP_evalPoly hf i u v hM
  have hw : B.width i = nonnegRank (nisanMat f d i.val) := outerProductABP_width i u v
  apply le_antisymm
  · exact Nat.sInf_le ⟨B, hB, hev, hw⟩
  · exact le_csInf ⟨_, ⟨B, hB, hev, hw⟩⟩ fun w ⟨B', hB', hev', hw'⟩ =>
      hw' ▸ (prop1_monotone_width_ge_nonnegRank B' hB' hev').1 i

/-! ## Section 3: Coordinate-Hyperplane Lemma (`Prop 6`) & `ℚ`-Constructive `Prop 4` -/

/-- A vector `v` is a weakly monotone linear combination of `u 0, ..., u (m-1)` with scalars `c`
when `v = ∑ j, c j • u j` and `supp(u j) ⊆ supp v` whenever `c j ≠ 0`. -/
def IsWeaklyMonotoneCombo {α F : Type*} [Semiring F] {m : Nat}
    (v : α → F) (c : Fin m → F) (u : Fin m → α → F) : Prop :=
  (∀ x, v x = ∑ j : Fin m, c j * u j x) ∧
  ∀ (j : Fin m) (x : α), c j ≠ 0 → u j x ≠ 0 → v x ≠ 0

/-- **Proposition 6:** if `v` is a weakly monotone linear combination of `u 0, ..., u (m-1)` and
`v` vanishes on coordinates `I` (`∀ i ∈ I, v i = 0`), then every `u j` with `c j ≠ 0` vanishes
on `I`; moreover, if `v ≠ 0`, at least one nonzero `u j₀` vanishes on `I` with `c j₀ ≠ 0`. -/
theorem prop6_coordHyperplane {α F : Type*} [Semiring F] {m : Nat}
    {v : α → F} {c : Fin m → F} {u : Fin m → α → F}
    (hwm : IsWeaklyMonotoneCombo v c u) (I : α → Prop) (hvI : ∀ x, I x → v x = 0) :
    (∀ j : Fin m, c j ≠ 0 → ∀ x, I x → u j x = 0) ∧
    ((∃ x, v x ≠ 0) →
      ∃ j₀ : Fin m, c j₀ ≠ 0 ∧ (∃ x, u j₀ x ≠ 0) ∧ ∀ x, I x → u j₀ x = 0) := by
  have h1 : ∀ j : Fin m, c j ≠ 0 → ∀ x, I x → u j x = 0 := by
    intro j hj x hx
    by_contra hne
    exact (hwm.2 j x hj hne) (hvI x hx)
  refine ⟨h1, fun ⟨x₀, hx₀⟩ => ?_⟩
  have hex : ∃ j₀ : Fin m, c j₀ * u j₀ x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx₀
    rw [hwm.1 x₀]
    exact Finset.sum_eq_zero fun j _ => hall j
  obtain ⟨j₀, hj₀⟩ := hex
  have hc0 : c j₀ ≠ 0 := fun h => hj₀ (by simp [h])
  have hu0 : u j₀ x₀ ≠ 0 := fun h => hj₀ (by simp [h])
  exact ⟨j₀, hc0, ⟨x₀, hu0⟩, h1 j₀ hc0⟩

/-- Explicit rational/ordered-field perturbation threshold `τ(M)` for Proposition 4, avoiding
square roots completely (`[TR19-100-E2]`). -/
noncomputable def prop4Threshold {X Y F : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Matrix X Y F) : F :=
  let nz := (Finset.univ : Finset (X × Y)).filter (fun p => M p.1 p.2 ≠ 0)
  if hnz : nz.Nonempty then
    let mMin := nz.inf' hnz (fun p => M p.1 p.2)
    let mMax := (Finset.univ : Finset (X × Y)).sup' ⟨hnz.choose, Finset.mem_univ _⟩
      (fun p => M p.1 p.2)
    min 1 (mMin / (2 * ((Fintype.card X : F) * (mMax + 2)) + 2))
  else
    1

/-- `prop4Threshold M` is strictly positive and at most `1` for every nonnegative matrix `M`. -/
theorem prop4Threshold_pos_le_one {X Y F : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Matrix X Y F) (hnn : ∀ x y, 0 ≤ M x y) :
    0 < prop4Threshold M ∧ prop4Threshold M ≤ 1 := by
  classical
  dsimp only [prop4Threshold]
  split_ifs with hnz
  · set mMin := ((Finset.univ : Finset (X × Y)).filter (fun p => M p.1 p.2 ≠ 0)).inf' hnz
      (fun p => M p.1 p.2)
    set mMax := (Finset.univ : Finset (X × Y)).sup' ⟨hnz.choose, Finset.mem_univ _⟩
      (fun p => M p.1 p.2)
    have hmin_pos : 0 < mMin := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      rw [Finset.mem_filter] at hp
      exact lt_of_le_of_ne (hnn p.1 p.2) (Ne.symm hp.2)
    have hmax_nn : 0 ≤ mMax :=
      le_trans (hnn hnz.choose.1 hnz.choose.2) (Finset.le_sup' (fun p : X × Y => M p.1 p.2)
        (Finset.mem_univ hnz.choose))
    have hden_pos : 0 < 2 * ((Fintype.card X : F) * (mMax + 2)) + 2 := by positivity
    exact ⟨lt_min zero_lt_one (div_pos hmin_pos hden_pos), min_le_left _ _⟩
  · exact ⟨zero_lt_one, le_rfl⟩

/-- **Proposition 4 (`[TR19-100-E2]` `ℚ`-Constructive Separation):**
for every entrywise nonnegative matrix `M` over any linearly ordered field `F` (including `ℚ` and `ℝ`),
and every `0 < ε ≤ (prop4Threshold M)^2`, the all-ones perturbation `N = M + ε • J` satisfies
`rkw(M + ε J) ≤ rk(M) + 1` and `cov(M) ≤ rk+(M + ε J)` without `Real.sqrt`. -/
theorem prop4_weak_vs_nonneg_perturbation {X Y F : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Matrix X Y F) (hnn : ∀ x y, 0 ≤ M x y) {ε : F}
    (hε_pos : 0 < ε) (hε_le : ε ≤ prop4Threshold M ^ 2) :
    weakNonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : F))) ≤ M.rank + 1 ∧
    covRank M ≤ nonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : F))) := by
  classical
  let J : Matrix X Y F := Matrix.of fun _ _ => (1 : F)
  let N : Matrix X Y F := M + ε • J
  have hfull : ∀ x y, N x y ≠ 0 := by
    intro x y
    have hpos : 0 < N x y := by
      change 0 < M x y + ε * 1
      linarith [hnn x y]
    exact ne_of_gt hpos
  have hw_ub : weakNonnegRank N ≤ M.rank + 1 := by
    rw [weakNonnegRank_eq_rank_of_all_ne_zero N hfull]
    obtain ⟨u, v, hM⟩ := hasFactorRank_of_rank M
    refine Matrix.rank_le_of_hasFactorRank
      ⟨fun t x => if ht : t.val < M.rank then u ⟨t.val, ht⟩ x else ε,
       fun t y => if ht : t.val < M.rank then v ⟨t.val, ht⟩ y else 1, ?_⟩
    ext x y
    simp only [N, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin M.rank, (if ht : i.castSucc.val < M.rank then u ⟨i.castSucc.val, ht⟩ x else ε) *
        (if ht : i.castSucc.val < M.rank then v ⟨i.castSucc.val, ht⟩ y else 1)) = M x y := by
      have hm := congrFun (congrFun hM x) y
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at hm
      rw [hm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : i.castSucc.val < M.rank := i.isLt
      rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
      rfl
    have hnot : ¬ ((Fin.last M.rank).val < M.rank) := by simp
    rw [h1, dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hnot),
      mul_one]
  have hcov_lb : covRank M ≤ nonnegRank N := by
    let nz := (Finset.univ : Finset (X × Y)).filter (fun p => M p.1 p.2 ≠ 0)
    by_cases hnz : nz.Nonempty
    · have hN_nn : ∀ x y, 0 ≤ N x y := by
        intro x y
        change 0 ≤ M x y + ε * 1
        linarith [hnn x y]
      let r := nonnegRank N
      obtain ⟨⟨a, b, ha, hb, hN⟩, hr_le⟩ := nonnegRank_spec N hN_nn
      obtain ⟨hτ_pos, hτ_le1⟩ := prop4Threshold_pos_le_one M hnn
      set τ := prop4Threshold M
      have hτ_eq : τ = min 1 (nz.inf' hnz (fun p => M p.1 p.2) /
          (2 * ((Fintype.card X : F) *
            ((Finset.univ : Finset (X × Y)).sup' ⟨hnz.choose, Finset.mem_univ _⟩
              (fun p => M p.1 p.2) + 2)) + 2)) := by
        dsimp only [τ, prop4Threshold]
        simp [hnz, nz]
      set mMin := nz.inf' hnz (fun p => M p.1 p.2)
      set mMax := (Finset.univ : Finset (X × Y)).sup' ⟨hnz.choose, Finset.mem_univ _⟩
        (fun p => M p.1 p.2)
      have hτ_sq : τ ^ 2 ≤ 1 := by rw [sq]; nlinarith [hτ_pos.le, hτ_le1]
      have hε_le1 : ε ≤ 1 := le_trans hε_le hτ_sq
      have : Nonempty X := ⟨hnz.choose.1⟩
      -- Rescale each nonzero `a t` so `‖a' t‖_∞ = 1`, giving `‖b' t‖_∞ ≤ mMax + 1`.
      let scaleA : Fin r → X → F := fun t x =>
        if ht : ∃ x₀ : X, a t x₀ ≠ 0 then
          let s := Finset.univ.sup' Finset.univ_nonempty (fun x' => a t x')
          s⁻¹ * a t x
        else 0
      let scaleB : Fin r → Y → F := fun t y =>
        if ht : ∃ x₀ : X, a t x₀ ≠ 0 then
          let s := Finset.univ.sup' Finset.univ_nonempty (fun x' => a t x')
          s * b t y
        else 0
      have hscale_prod : ∀ t x y, scaleA t x * scaleB t y = a t x * b t y := by
        intro t x y
        dsimp only [scaleA, scaleB]
        split_ifs with ht
        · set s := Finset.univ.sup' Finset.univ_nonempty (fun x' => a t x')
          have hs_pos : 0 < s := by
            obtain ⟨x₀, hx₀⟩ := ht
            have hx_pos : 0 < a t x₀ := lt_of_le_of_ne (ha t x₀) (Ne.symm hx₀)
            exact lt_of_lt_of_le hx_pos (Finset.le_sup' (fun x' => a t x') (Finset.mem_univ x₀))
          field_simp [ne_of_gt hs_pos]
        · push Not at ht
          simp [ht x]
      have hscaleA_le1 : ∀ t x, scaleA t x ≤ 1 := by
        intro t x
        dsimp only [scaleA]
        split_ifs with ht
        · set s := Finset.univ.sup' Finset.univ_nonempty (fun x' => a t x')
          have hs_pos : 0 < s := by
            obtain ⟨x₀, hx₀⟩ := ht
            exact lt_of_lt_of_le (lt_of_le_of_ne (ha t x₀) (Ne.symm hx₀))
              (Finset.le_sup' (fun x' => a t x') (Finset.mem_univ x₀))
          have hle_s : a t x ≤ s := Finset.le_sup' (fun x' => a t x') (Finset.mem_univ x)
          rw [inv_mul_le_one₀ hs_pos]
          exact hle_s
        · exact zero_le_one
      have hscaleA_nn : ∀ t x, 0 ≤ scaleA t x := by
        intro t x
        dsimp only [scaleA]
        split_ifs with ht
        · set s := Finset.univ.sup' Finset.univ_nonempty (fun x' => a t x')
          have hs_pos : 0 < s := by
            obtain ⟨x₀, hx₀⟩ := ht
            exact lt_of_le_of_ne (ha t x₀) (Ne.symm hx₀)
              |>.trans_le (Finset.le_sup' (fun x' => a t x') (Finset.mem_univ x₀))
          exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (ha t x)
        · exact le_rfl
      have hscaleB_le : ∀ t y, scaleB t y ≤ mMax + 1 := by
        intro t y
        dsimp only [scaleB]
        split_ifs with ht
        · set s := Finset.univ.sup' Finset.univ_nonempty (fun x' => a t x')
          obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x' => a t x')
          have hprod_le : s * b t y ≤ N x₀ y := by
            rw [show s = a t x₀ from hx₀]
            have hN_xy := congrFun (congrFun hN x₀) y
            simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at hN_xy
            rw [hN_xy]
            exact Finset.single_le_sum (fun k _ => mul_nonneg (ha k x₀) (hb k y)) (Finset.mem_univ t)
          have hM_le : M x₀ y ≤ mMax :=
            Finset.le_sup' (fun p : X × Y => M p.1 p.2) (Finset.mem_univ (x₀, y))
          have hN_le : N x₀ y ≤ mMax + 1 := by
            change M x₀ y + ε * 1 ≤ mMax + 1
            linarith
          exact hprod_le.trans hN_le
        · have hmax_nn : 0 ≤ mMax :=
            le_trans (hnn hnz.choose.1 hnz.choose.2)
              (Finset.le_sup' (fun p : X × Y => M p.1 p.2) (Finset.mem_univ hnz.choose))
          linarith
      have hscaleB_nn : ∀ t y, 0 ≤ scaleB t y := by
        intro t y
        dsimp only [scaleB]
        split_ifs with ht
        · set s := Finset.univ.sup' Finset.univ_nonempty (fun x' => a t x')
          have hs_nn : 0 ≤ s :=
            le_trans (ha t hnz.choose.1) (Finset.le_sup' (fun x' => a t x')
              (Finset.mem_univ hnz.choose.1))
          exact mul_nonneg hs_nn (hb t y)
        · exact le_rfl
      refine covPairRank_le_of ⟨fun t x => τ < scaleA t x, fun t y => τ < scaleB t y, ?_, ?_⟩
      · intro t x y hAx hBy
        have hmul_gt : τ ^ 2 < scaleA t x * scaleB t y := by
          rw [sq]
          exact mul_lt_mul'' hAx hBy hτ_pos.le hτ_pos.le
        have hle_N : scaleA t x * scaleB t y ≤ N x y := by
          rw [hscale_prod]
          have hN_xy := congrFun (congrFun hN x) y
          simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at hN_xy
          rw [hN_xy]
          exact Finset.single_le_sum (fun k _ => mul_nonneg (ha k x) (hb k y)) (Finset.mem_univ t)
        have hN_gt : ε < N x y := lt_of_le_of_lt hε_le (lt_of_lt_of_le hmul_gt hle_N)
        change ε < M x y + ε * 1 at hN_gt
        have hM_pos : 0 < M x y := by linarith
        exact ne_of_gt hM_pos
      · intro x y hM_ne
        let aTilde : Fin r → X → F := fun t x => if τ < scaleA t x then scaleA t x else 0
        let bTilde : Fin r → Y → F := fun t y => if τ < scaleB t y then scaleB t y else 0
        have hdiff_t : ∀ t : Fin r,
            scaleA t x * scaleB t y - aTilde t x * bTilde t y ≤ τ * (mMax + 2) := by
          intro t
          dsimp only [aTilde, bTilde]
          have hmax_nn : 0 ≤ mMax :=
            le_trans (hnn hnz.choose.1 hnz.choose.2)
              (Finset.le_sup' (fun p : X × Y => M p.1 p.2) (Finset.mem_univ hnz.choose))
          by_cases ha_gt : τ < scaleA t x
          · by_cases hb_gt : τ < scaleB t y
            · simp only [ha_gt, hb_gt, ↓reduceIte, sub_self]
              exact mul_nonneg hτ_pos.le (by linarith)
            · push Not at hb_gt
              simp only [ha_gt, ↓reduceIte, not_lt.mpr hb_gt, mul_zero, sub_zero]
              have h1 := mul_le_mul (hscaleA_le1 t x) hb_gt (hscaleB_nn t y) zero_le_one
              rw [one_mul] at h1
              exact le_trans h1 (le_mul_of_one_le_right hτ_pos.le (by linarith))
          · push Not at ha_gt
            simp only [not_lt.mpr ha_gt, ↓reduceIte, zero_mul, sub_zero]
            have h1 := mul_le_mul ha_gt (hscaleB_le t y) (hscaleB_nn t y) hτ_pos.le
            exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le)
        have hsum_diff :
            N x y - ∑ t : Fin r, aTilde t x * bTilde t y ≤ (r : F) * (τ * (mMax + 2)) := by
          have hN_xy := congrFun (congrFun hN x) y
          simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at hN_xy
          rw [hN_xy]
          have hrew : (∑ t : Fin r, a t x * b t y) - ∑ t : Fin r, aTilde t x * bTilde t y =
              ∑ t : Fin r, (scaleA t x * scaleB t y - aTilde t x * bTilde t y) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hscale_prod]
          rw [hrew]
          have hle := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hdiff_t t
          simpa using hle
        have hmax_nn : 0 ≤ mMax :=
          le_trans (hnn hnz.choose.1 hnz.choose.2)
            (Finset.le_sup' (fun p : X × Y => M p.1 p.2) (Finset.mem_univ hnz.choose))
        have hτ_frac : τ ≤ mMin / (2 * ((Fintype.card X : F) * (mMax + 2)) + 2) := by
          rw [hτ_eq]; exact min_le_right _ _
        have hr_cast : (r : F) ≤ (Fintype.card X : F) := by exact_mod_cast hr_le
        have hden_pos : 0 < 2 * ((Fintype.card X : F) * (mMax + 2)) + 2 := by positivity
        have hbound : (r : F) * (τ * (mMax + 2)) ≤ mMin / 2 := by
          have h1 : (r : F) * (τ * (mMax + 2)) ≤ (Fintype.card X : F) * (τ * (mMax + 2)) :=
            mul_le_mul_of_nonneg_right hr_cast (mul_nonneg hτ_pos.le (by linarith))
          have h2 : (Fintype.card X : F) * (τ * (mMax + 2)) =
              τ * ((Fintype.card X : F) * (mMax + 2)) := by ring
          have h3 : τ * ((Fintype.card X : F) * (mMax + 2)) ≤
              (mMin / (2 * ((Fintype.card X : F) * (mMax + 2)) + 2)) *
                ((Fintype.card X : F) * (mMax + 2)) :=
            mul_le_mul_of_nonneg_right hτ_frac (by positivity)
          have hmin_pos : 0 < mMin := by
            rw [Finset.lt_inf'_iff]
            intro p hp
            rw [Finset.mem_filter] at hp
            exact lt_of_le_of_ne (hnn p.1 p.2) (Ne.symm hp.2)
          have h4 : (mMin / (2 * ((Fintype.card X : F) * (mMax + 2)) + 2)) *
                ((Fintype.card X : F) * (mMax + 2)) ≤ mMin / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by norm_num)]
            have hcard_nn : (0 : F) ≤ (Fintype.card X : F) := Nat.cast_nonneg _
            nlinarith
          exact le_trans h1 (h2 ▸ le_trans h3 h4)
        have hm_min_le : mMin ≤ M x y :=
          Finset.inf'_le (fun p => M p.1 p.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hM_ne⟩)
        have hmin_pos : 0 < mMin := by
          rw [Finset.lt_inf'_iff]
          intro p hp
          rw [Finset.mem_filter] at hp
          exact lt_of_le_of_ne (hnn p.1 p.2) (Ne.symm hp.2)
        have hsum_pos : 0 < ∑ t : Fin r, aTilde t x * bTilde t y := by
          have hN_gt : mMin / 2 < N x y := by
            change mMin / 2 < M x y + ε * 1
            linarith
          linarith
        have hex_t : ∃ t : Fin r, 0 < aTilde t x * bTilde t y := by
          by_contra hall
          push Not at hall
          have hle0 : ∑ t : Fin r, aTilde t x * bTilde t y ≤ 0 :=
            Finset.sum_nonpos fun t _ => hall t
          linarith
        obtain ⟨t, ht⟩ := hex_t
        have ha_gt : τ < scaleA t x := by
          by_contra hno
          simp [aTilde, hno] at ht
        have hb_gt : τ < scaleB t y := by
          by_contra hno
          simp [bTilde, hno] at ht
        exact ⟨t, ha_gt, hb_gt⟩
    · have hM0 : ∀ x y, M x y = 0 := by
        intro x y
        by_contra hne
        exact hnz ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      have hcov0 : covRank M = 0 :=
        Nat.eq_zero_of_le_zero (covPairRank_le_of ⟨Fin.elim0, Fin.elim0,
          fun t => Fin.elim0 t, fun x y hne => absurd (hM0 x y) hne⟩)
      rw [hcov0]
      exact Nat.zero_le _
  exact ⟨hw_ub, hcov_lb⟩

/-- Concrete `ℚ` specialization of `Proposition 4` at `ε = (prop4Threshold M)^2`. -/
theorem prop4_rat_perturbation {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℚ) (hnn : ∀ x y, 0 ≤ M x y) :
    let ε := prop4Threshold M ^ 2
    0 < ε ∧
    weakNonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℚ))) ≤ M.rank + 1 ∧
    covRank M ≤ nonnegRank (M + ε • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℚ))) := by
  have hτ := (prop4Threshold_pos_le_one M hnn).1
  have hε : 0 < prop4Threshold M ^ 2 := sq_pos_of_pos hτ
  exact ⟨hε, prop4_weak_vs_nonneg_perturbation M hnn hε le_rfl⟩

end PNP.NonnegRankWeakRankMeasuresCore
