/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Koiran24CommutingExtensionsCore
import PNP.Koiran24CommutingExtAlgoCore
import PNP.Koiran24CommutingExtGenericityCore

/-!
# Koiran (2024) Commuting Extensions Atlas (`0`-Direct-`Mathlib`)

This module serves as the zero-direct-`Mathlib` summary atlas for the formalization of Pascal
Koiran (*"On the Uniqueness and Computation of Commuting Extensions"*, `arXiv:2401.01302v1`,
*Linear Algebra and its Applications* 2024, `doi:10.1016/j.laa.2024.10.004`), unifying:

1. **Core Definitions, Structural Uniqueness, Boundaries, and Strassen Bridges
   (`PNP.Koiran24CommutingExtensionsCore`):**
   - Block commuting extensions (`IsCommutingExt`, `HasCommutingExt`), `GL_{r-n}` gauge action
     (`rhoAction`), conjugacy equivalence (`ExtEquiv`), and essential uniqueness
     (`EssentiallyUnique`).
   - Direct bridges to simultaneous bilinear tensor rank (`HasMatrixFamilyRank`, `bilinearRank`,
     `rankOneMat` in `PNP.HK71BilinearTensorRankCore`) and matrix-space spans (`InMatrixSpan`,
     `IsCShrunk` in `PNP.IQSArbitraryCharNonCommRankCore`).
   - Sharp boundaries: `r = n` (`commutingExt_size_self`), `r = 2n` nilpotent non-uniqueness
     (`nilpotentExt_nonunique_witness`), and `p = 2` non-uniqueness over `ℚ[√2]` (`Example 2`).
   - Structural commutator direct sums (`Lemma 3`, `Proposition 4`, `Corollary 5`, `Lemma 6`,
     `Lemma 8`, `Lemma 9`), uniqueness from `B_k` (`Theorem 7`), `p = 3` minimality and
     essential uniqueness (`Theorem 1`), and arbitrary `p ≥ 3` uniqueness (`Theorem 10`).
2. **Exact Gaussian-Elimination Algorithm, Field Descent, and Published-Step-2 Refutation
   (`PNP.Koiran24CommutingExtAlgoCore`):**
   - Formal impossibility proof `published_step2_inconsistent` showing the swapped subspace
     constraints in the published `Section 4.1` Step 2 have no solution for any `r > n`.
   - Repaired `p = 3` algorithm (`algSize3`, `Theorem 11`) and general `p ≥ 3` algorithm with
     shared `B_0` basis lock (`algGeneral`, `Theorem 13`), with polynomial operation bounds
     (`algSize3_ops_poly`, `algGeneral_ops_poly`).
   - Arbitrary extension field descent (`Remark 12`) and an exact `ℚ` sanity witness for
     `(p, n, r) = (3, 3, 4)` (`witness34_valid`).
3. **Constructive Cauchy Minor and Zariski Genericity Core
   (`PNP.Koiran24CommutingExtGenericityCore`):**
   - Totally nonsingular Cauchy matrices (`cauchyMat_det_ne_zero`, `cauchySquare_det_ne_zero`,
     `cauchySquare_submatrix_det_ne_zero`).
   - Repaired `Lemma 18` block-inverse identities (`U * V' = 1`, `U * V = 0`, `U' * V' = 0`,
     `U' * V = 1`) and full-rank minor guarantees (`rowBotBlock_minor_det_ne_zero`,
     `rowTopBlock_minor_rank_eq`, `colLeftBlock_minor_rank_eq`).
   - Repaired `Lemma 19` and constructive disjoint-support `0/1` Cauchy diagonal witnesses over
     any field with `|K| ≥ 2r` (`cor20_indicator_ranks`, `prop21_thm22_cor23_pair`,
     `prop24_thm25_triple_witness`).
   - Quantitative Schwartz–Zippel multivariate minor genericity (`genBadPoly_totalDegree_le`,
     `theorem14_zariski_schwartz_zippel`), infinite-field genericity (`theorem14_infinite_field`),
     and simultaneously diagonalizable extensions (`remark17_simultaneous_diagonalizable_generic`).
-/

set_option autoImplicit false

namespace PNP.Koiran24CommutingExtAtlas

open scoped BigOperators
open PNP.HK71BilinearTensorRankCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.Koiran24CommutingExtensionsCore
open PNP.Koiran24CommutingExtAlgoCore
open PNP.Koiran24CommutingExtGenericityCore

/-- Unified summary package assembling every structural uniqueness theorem, boundary witness,
repaired exact algorithm, field-descent theorem, constructive Cauchy/Zariski genericity theorem,
and bilinear-rank / matrix-span bridge for commuting extensions. -/
structure Koiran24CommutingExtPackage : Type where
  -- Strassen (1983) forward bridge: simultaneously diagonalizable extensions bound `bilinearRank`.
  strassen_forward :
    ∀ {K : Type} [CommRing K] {p n r : Nat} (hnr : n ≤ r)
      {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K},
      IsDiagCommutingExt hnr A Z →
      HasMatrixFamilyRank A r ∧
        bilinearRank (fun k i j => A k i j) ≤ r ∧
        ∃ (U : Matrix (Fin n) (Fin r) K) (V' : Matrix (Fin r) (Fin n) K) (d : Fin p → Fin r → K),
          U * V' = 1 ∧ ∀ k : Fin p, A k = U * Matrix.diagonal (d k) * V'
  -- Strassen (1983) reverse lift from a rank-`r` decomposition and `1 ∈ InMatrixSpan A`.
  strassen_reverse :
    ∀ {K : Type} [Field K] {p n r : Nat} {A : Fin p → Matrix (Fin n) (Fin n) K}
      (u : Fin r → Fin n → K) (v : Fin r → Fin n → K) (c : Fin p → Fin r → K),
      (∀ k : Fin p, A k = ∑ t : Fin r, c k t • rankOneMat (u t) (v t)) →
      ∀ (α : Fin p → K),
      (1 : Matrix (Fin n) (Fin n) K) = ∑ k : Fin p, α k • A k →
      (∀ t : Fin r, ∑ k : Fin p, α k * c k t ≠ 0) →
      ∃ (hnr : n ≤ r) (Z : Fin p → Matrix (Fin r) (Fin r) K), IsDiagCommutingExt hnr A Z
  -- Boundary `r = n`: commuting extensions exist iff the matrices already pairwise commute.
  boundary_self :
    ∀ {K : Type} [CommSemiring K] {p n : Nat} (A : Fin p → Matrix (Fin n) (Fin n) K),
      (HasCommutingExt (le_refl n) A ↔ ∀ k l : Fin p, A k * A l = A l * A k) ∧
        EssentiallyUnique (le_refl n) A
  -- Boundary `r = 2n`: nilpotent size-`2n` extension breaks essential uniqueness for `n ≥ 1`.
  boundary_nilpotent :
    ∀ {K : Type} [Field K] {p n : Nat}, 1 ≤ p → 1 ≤ n →
      let A : Fin p → Matrix (Fin n) (Fin n) K := fun _ => 1
      let Z : Fin p → Matrix (Fin (n + n)) (Fin (n + n)) K := fun _ => 1
      IsDiagCommutingExt (Nat.le_add_right n n) A Z ∧
        IsCommutingExt (Nat.le_add_right n n) A (nilpotentExt A) ∧
        ¬ ExtEquiv (Nat.le_add_right n n) Z (nilpotentExt A)
  -- Boundary `p = 2` (`Example 2` over `ℚ[√2]`): size-`3` extensions are not essentially unique.
  boundary_example2 :
    let hnr : 2 ≤ 3 := by omega
    let Z1 : Fin 2 → Matrix (Fin 3) (Fin 3) QSqrt2 :=
      Fin.cases (ex2Aext 1 1) (fun _ => ex2Bext 1 1)
    let Z2 : Fin 2 → Matrix (Fin 3) (Fin 3) QSqrt2 :=
      Fin.cases (ex2Aext 1 2) (fun _ => ex2Bext 1 2)
    IsCommutingExt hnr (Fin.cases ex2A (fun _ => ex2B)) Z1 ∧
      IsCommutingExt hnr (Fin.cases ex2A (fun _ => ex2B)) Z2 ∧
      ¬ ExtEquiv hnr Z1 Z2
  -- Structural commutator decomposition (`Lemma 3`) and full-rank `Im(B_k) ⊕ Im(B_l)` split.
  sec3_lemma3 :
    ∀ {K : Type} [Field K] {p n r : Nat} (hnr : n ≤ r)
      {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K},
      IsCommutingExt hnr A Z → ∀ {k l : Fin p},
      (commMat (A k) (A l)).rank = 2 * (r - n) →
      2 * (r - n) ≤ n ∧
        (topRightBlock hnr (Z k)).rank = r - n ∧
        (topRightBlock hnr (Z l)).rank = r - n ∧
        (botLeftBlock hnr (Z k)).rank = r - n ∧
        (botLeftBlock hnr (Z l)).rank = r - n ∧
        Disjoint (colSpace (topRightBlock hnr (Z k))) (colSpace (topRightBlock hnr (Z l)))
  -- `Theorem 1` (`p = 3`, `r ≤ 4n/3`): minimality (`< r` impossible) and essential uniqueness.
  sec3_theorem1 :
    ∀ {K : Type} [Field K] {n r : Nat} (hnr : n ≤ r)
      {A : Fin 3 → Matrix (Fin n) (Fin n) K},
      TripleHypothesis hnr A 0 1 2 →
      (∀ {s : Nat} (hns : n ≤ s), s < r → ¬ HasCommutingExt hns A) ∧
        EssentiallyUnique hnr A
  -- `Theorem 10` (general `p ≥ 3`): star of triples guarantees minimality and essential uniqueness.
  sec3_theorem10 :
    ∀ {K : Type} [Field K] {p n r : Nat} [NeZero p] (hnr : n ≤ r) (_hp : 3 ≤ p)
      {A : Fin p → Matrix (Fin n) (Fin n) K},
      (∀ l : Fin p, l ≠ 0 → ∃ m : Fin p, m ≠ 0 ∧ m ≠ l ∧ TripleHypothesis hnr A 0 l m) →
      (∀ s : Nat, ∀ hns : n ≤ s, s < r → ¬ HasCommutingExt hns A) ∧
        EssentiallyUnique hnr A
  -- Refutation of the published `Section 4.1` Step 2 direct-sum constraint whenever `r > n`.
  sec4_published_step2_refuted :
    ∀ {K : Type} [Field K] {n r : Nat}, n < r →
      ∀ {A₀ A₁ : Matrix (Fin n) (Fin n) K} {B₀ B₁ : Matrix (Fin n) (Fin (r - n)) K}
        {M₁ M₂ : Matrix (Fin n) (Fin n) K} {C₁ : Matrix (Fin (r - n)) (Fin n) K},
      (commMat A₀ A₁).rank = 2 * (r - n) →
      B₀.rank = r - n →
      Disjoint (colSpace B₀) (colSpace B₁) →
      M₁ - M₂ = commMat A₀ A₁ →
      colSpace M₁ ≤ colSpace B₀ →
      colSpace M₂ ≤ colSpace B₁ →
      B₀ * C₁ = M₂ → False
  -- `Theorem 11`: repaired exact `p = 3` algorithm soundness, completeness, and `O(r^3)` bound.
  sec4_alg_size3 :
    (∀ {K : Type} [Field K] [DecidableEq K] {n r : Nat} (hnr : n ≤ r)
      (A : Fin 3 → Matrix (Fin n) (Fin n) K) (Z : Fin 3 → Matrix (Fin r) (Fin r) K),
      algSize3 hnr A = some Z → IsCommutingExt hnr A Z) ∧
    (∀ {K : Type} [Field K] [DecidableEq K] {n r : Nat} (hnr : n ≤ r)
      (A : Fin 3 → Matrix (Fin n) (Fin n) K),
      TripleHypothesis hnr A 0 1 2 → HasCommutingExt hnr A →
      ∃ Z : Fin 3 → Matrix (Fin r) (Fin r) K, algSize3 hnr A = some Z) ∧
    (∀ n r : Nat, n ≤ r → algSize3Ops n r ≤ 500 * (r + 1) ^ 3)
  -- `Theorem 13`: repaired `p ≥ 3` algorithm (shared `B_0` lock) soundness, completeness, poly ops.
  sec4_alg_general :
    (∀ {K : Type} [Field K] [DecidableEq K] {p n r : Nat} (hnr : n ≤ r)
      (A : Fin p → Matrix (Fin n) (Fin n) K) (Z : Fin p → Matrix (Fin r) (Fin r) K),
      algGeneral hnr A = some Z → IsCommutingExt hnr A Z) ∧
    (∀ {K : Type} [Field K] [DecidableEq K] {p n r : Nat} (hp : 3 ≤ p) (hnr : n ≤ r)
      (A : Fin p → Matrix (Fin n) (Fin n) K),
      (∀ k : Fin p, 2 ≤ k.val → TripleHypothesis hnr A ⟨0, by omega⟩ ⟨1, by omega⟩ k) →
      HasCommutingExt hnr A →
      ∃ Z : Fin p → Matrix (Fin r) (Fin r) K, algGeneral hnr A = some Z) ∧
    (∀ p n r : Nat, n ≤ r → algGeneralOps p n r ≤ 1000 * (p + 1) ^ 2 * (r + 1) ^ 3)
  -- `Remark 12`: descent from any extension field `[Algebra K L]` back to base field `K`.
  sec4_remark12_descent :
    (∀ {K L : Type} [Field K] [Field L] [Algebra K L] {n r : Nat} (hnr : n ≤ r)
      (A : Fin 3 → Matrix (Fin n) (Fin n) K),
      TripleHypothesis hnr A 0 1 2 →
      HasCommutingExt hnr (fun i => (A i).map (algebraMap K L)) →
      HasCommutingExt hnr A) ∧
    (∀ {K L : Type} [Field K] [Field L] [Algebra K L] {p n r : Nat} (hp : 3 ≤ p) (hnr : n ≤ r)
      (A : Fin p → Matrix (Fin n) (Fin n) K),
      (∀ k : Fin p, 2 ≤ k.val → TripleHypothesis hnr A ⟨0, by omega⟩ ⟨1, by omega⟩ k) →
      HasCommutingExt hnr (fun i => (A i).map (algebraMap K L)) →
      HasCommutingExt hnr A)
  -- Repaired `Lemma 18` block-inverse identities and full-rank `0/1` Cauchy triple witness (`|K| ≥ 2r`).
  sec5_cauchy_and_triple_witness :
    (∀ {K : Type} [CommRing K] {n r : Nat} (hnr : n ≤ r) (R RInv : Matrix (Fin r) (Fin r) K),
      R * RInv = 1 → RInv * R = 1 →
      rowTopBlock hnr R * colLeftBlock hnr RInv = 1 ∧
        rowTopBlock hnr R * colRightBlock hnr RInv = 0 ∧
        rowBotBlock hnr R * colLeftBlock hnr RInv = 0 ∧
        rowBotBlock hnr R * colRightBlock hnr RInv = 1) ∧
    (∀ {K : Type} [Field K] {n r : Nat} (hnr : n ≤ r) (_h3 : 3 * (r - n) ≤ n)
      (s : Fin (2 * r) ↪ K) (I₀ I₁ I₂ : Finset (Fin r)),
      I₀.card = r - n → I₁.card = r - n → I₂.card = r - n →
      Disjoint I₀ I₁ → Disjoint I₀ I₂ → Disjoint I₁ I₂ →
      let RInv := cauchySquare s
      let R := RInv⁻¹
      let d : Fin 3 → Fin r → K
        | ⟨0, _⟩ => indicatorVec I₀
        | ⟨1, _⟩ => indicatorVec I₁
        | ⟨2, _⟩ => indicatorVec I₂
      let Z : Fin 3 → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * RInv
      let A : Fin 3 → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
      IsCommutingExt hnr A Z ∧ TripleHypothesis hnr A 0 1 2 ∧ EssentiallyUnique hnr A)
  -- `Theorem 14` & `Remark 17`: constructive Zariski genericity over finite boxes & infinite fields.
  sec5_zariski_genericity :
    (∀ {K : Type} [Field K] [DecidableEq K] {p n r : Nat} (hnr : n ≤ r)
      (_h3 : 3 * (r - n) ≤ n) (_hp : 3 ≤ p) (S : Finset K), genDegBound p n r < S.card →
      ∃ (A : Fin p → Matrix (Fin n) (Fin n) K),
        HasCommutingExt hnr A ∧ EssentiallyUnique hnr A ∧
        (∀ i j : Fin p, i ≠ j → (commMat (A i) (A j)).rank = 2 * (r - n)) ∧
        (∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l)) ∧
    (∀ {K : Type} [Field K] [Infinite K] {p n r : Nat} (hnr : n ≤ r)
      (_h3 : 3 * (r - n) ≤ n) (_hp : 3 ≤ p),
      ∃ (R : Matrix (Fin r) (Fin r) K) (d : Fin p → Fin r → K),
        R.det ≠ 0 ∧
        let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * R⁻¹
        let A : Fin p → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
        IsCommutingExt hnr A Z ∧
        (∀ i j : Fin p, i ≠ j → (commMat (A i) (A j)).rank = 2 * (r - n)) ∧
        (∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l) ∧
        EssentiallyUnique hnr A)

/-- Canonical `Koiran24` atlas instance assembling all verified theorems across `Section 1`–`5`
inside the standard Lean axioms `{propext, Classical.choice, Quot.sound}`. -/
def koiran24_commuting_ext_atlas : Koiran24CommutingExtPackage where
  strassen_forward := fun hnr => fun {_ _} hZ =>
    diagCommutingExt_implies_hasMatrixFamilyRank hnr hZ
  strassen_reverse := fun u v c hDecomp α hOne hFull =>
    hasMatrixFamilyRank_lifts_of_unit_in_span u v c hDecomp α hOne hFull
  boundary_self := fun A => commutingExt_size_self A
  boundary_nilpotent := fun hp hn => nilpotentExt_nonunique_witness hp hn
  boundary_example2 := ex2_not_extEquiv
  sec3_lemma3 := fun hnr => fun {_ _} hZ => fun {_ _} hFull =>
    let h := lemma3_full_rank_decomp hnr hZ hFull
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  sec3_theorem1 := fun hnr => fun {_} hH =>
    ⟨fun hns hsr => theorem1_minimality hnr hH hns hsr, theorem1_essentially_unique hnr hH⟩
  sec3_theorem10 := fun hnr hp => fun {_} hH => theorem10_uniqueness hnr hp hH
  sec4_published_step2_refuted := fun hlt => fun {_ _ _ _ _ _ _} hRk hB hDisj hEq hIm1 hIm2 hPub =>
    published_step2_inconsistent hlt hRk hB hDisj hEq hIm1 hIm2 hPub
  sec4_alg_size3 :=
    ⟨fun hnr A Z h => algSize3_sound hnr A Z h,
     fun hnr A hT hHas => algSize3_complete hnr A hT hHas,
     fun n r hnr => algSize3_ops_poly n r hnr⟩
  sec4_alg_general :=
    ⟨fun hnr A Z h => algGeneral_sound hnr A Z h,
     fun hp hnr A hTri hHas => algGeneral_complete hp hnr A hTri hHas,
     fun p n r hnr => algGeneral_ops_poly p n r hnr⟩
  sec4_remark12_descent :=
    ⟨fun hnr A hT hExtL => remark12_descend_size3 hnr A hT hExtL,
     fun hp hnr A hTri hExtL => remark12_descend_general hp hnr A hTri hExtL⟩
  sec5_cauchy_and_triple_witness :=
    ⟨fun hnr R RInv hRR hRInv =>
       let h := lemma18_block_identities hnr R RInv hRR hRInv
       ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
     fun hnr h3 s I₀ I₁ I₂ h0 h1 h2 h01 h02 h12 =>
       let h := prop24_thm25_triple_witness hnr h3 s I₀ I₁ I₂ h0 h1 h2 h01 h02 h12
       ⟨h.1, h.2.1, h.2.2.2⟩⟩
  sec5_zariski_genericity :=
    ⟨fun hnr h3 hp S hCard => remark17_simultaneous_diagonalizable_generic hnr h3 hp S hCard,
     fun hnr h3 hp => theorem14_infinite_field hnr h3 hp⟩

/-- Cross-anchor Strassen–IQS bridge theorem: a non-degenerate `HasMatrixFamilyRank A r`
decomposition containing `1` in `InMatrixSpan A` lifts to a simultaneously diagonalizable size-`r`
commuting extension witnessing `bilinearRank ≤ r`, paired with the arbitrary-field non-commutative
shrunk-subspace witness `iqsWitnessTuple` from `PNP.IQSArbitraryCharNonCommRankCore`. -/
theorem koiran24_strassen_iqs_bridge {K : Type} [Field K] {p n r : Nat}
    {A : Fin p → Matrix (Fin n) (Fin n) K}
    (u : Fin r → Fin n → K) (v : Fin r → Fin n → K) (c : Fin p → Fin r → K)
    (hDecomp : ∀ k : Fin p, A k = ∑ t : Fin r, c k t • rankOneMat (u t) (v t))
    (hUnit : InMatrixSpan A (1 : Matrix (Fin n) (Fin n) K))
    (hFull : ∃ α : Fin p → K,
      (1 : Matrix (Fin n) (Fin n) K) = ∑ k : Fin p, α k • A k ∧
      ∀ t : Fin r, ∑ k : Fin p, α k * c k t ≠ 0) :
    InMatrixSpan A (1 : Matrix (Fin n) (Fin n) K) ∧
      (∃ (hnr : n ≤ r) (Z : Fin p → Matrix (Fin r) (Fin r) K),
        IsDiagCommutingExt hnr A Z ∧
        HasMatrixFamilyRank A r ∧
        bilinearRank (fun k i j => A k i j) ≤ r) ∧
      ∃ V : Submodule K (Fin 3 → K), IsCShrunk (iqsWitnessTuple K) V 1 := by
  obtain ⟨α, hOne, hNonZero⟩ := hFull
  obtain ⟨hnr, Z, hDiag⟩ := hasMatrixFamilyRank_lifts_of_unit_in_span u v c hDecomp α hOne hNonZero
  have hRank := diagCommutingExt_implies_hasMatrixFamilyRank hnr hDiag
  have hIqs := iqsWitnessTuple_shrunk_arbitrary_field K
  exact ⟨hUnit, ⟨hnr, Z, hDiag, hRank.1, hRank.2.1⟩, ⟨_, hIqs.1⟩⟩

/-- Concrete `ℚ` sanity witness at `(p, n, r) = (3, 3, 4)` together with the unified
`Koiran24CommutingExtPackage` certificate. -/
theorem koiran24_unified_synthesis :
    Nonempty Koiran24CommutingExtPackage ∧
    TripleHypothesis (by omega : 3 ≤ 4) witness34_A 0 1 2 ∧
    IsCommutingExt (by omega : 3 ≤ 4) witness34_A witness34_Z ∧
    (∃ Z : Fin 3 → Matrix (Fin 4) (Fin 4) ℚ, algSize3 (by omega : 3 ≤ 4) witness34_A = some Z) :=
  ⟨⟨koiran24_commuting_ext_atlas⟩, witness34_valid⟩

end PNP.Koiran24CommutingExtAtlas
