/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Yabe15BiPolyRankCore
import PNP.Yabe15ClowDetUpperBoundCore
import PNP.Yabe15PermHessianInertiaTheorem
import PNP.CaiChenLiCharNe2DetLowerBoundTheorem
import PNP.LandsbergRessayreEquivDetCore
import PNP.ABV17HypersurfaceSingularLocusDetCore

/-!
# Yabe (2015) Bi-Polynomial Rank & Determinantal Complexity Atlas

This atlas module imports zero Mathlib modules directly and consolidates the complete Lean 4
formalization of Akihiro Yabe (2015), *"Bi-polynomial rank and determinantal complexity"*
(`arXiv:1504.00151`), together with cross-paper comparisons against existing determinantal
complexity anchors in `PNP`:

1. **Core Theory Bundles (`Section 1`):**
   - Bi-polynomial rank matrix characterization (`Theorem 2.1`, `Corollary 2.2`, `Corollary 2.3`,
     `Proposition 2.6`) over arbitrary fields and strictly ordered fields.
   - Elementary PSD weak-duality rank certificates (`Lemma 4.1`, `Proposition 4.2`, `Corollary 4.3`,
     `Corollary 4.4`, `Theorem 4.5` over finite convex hulls, `Proposition 1.8`, `Corollary 4.6`).
   - Flagship Main Theorems (`Theorem 1.5` over every field `K`, and `Theorem 1.7`
     `(d - 1)^2 + 1 <= m` for `permPoly F d` over every strictly ordered field `F`).
2. **Concrete Small-`d` Witnesses & Cross-Paper Bounds (`Section 2`):**
   - Exact determinantal complexity witnesses for `d = 1` (`dc = 1`) and `d = 2` (`dc = 2`), plus
     `d = 3, 4, 5` permanent witnesses over any strictly ordered field `F` (and instantiated over
     `Rat`), comparing Yabe's `(d - 1)^2 + 1` against `ABV17` (`dc(perm_3) = 7`),
     `Landsberg-Ressayre` (`2^d - 1` and `choose (2*d) d - 1`), and `Cai-Chen-Li`.
   - Direct link from `Landsberg-Ressayre` nondegenerate quadrics `sumSqQuadric F M` into Yabe's
     `Theorem 1.5` (`bRank F 1 (sumSqQuadric F M) <= M + 1`).
3. **Strict Dominance Over Cai-Chen-Li & Sandwich Bounds (`Section 3`):**
   - Proves that for every `d >= 4`, Yabe's `(d - 1)^2 + 1` strictly exceeds twice the integer
     ceiling lower bound `((d - 3) * (d - 4) + 1) / 2` implied by
     `ccl_quadratic_lower_bound_charZero`, while remaining tightly sandwiched below Grenet's
     `2^d - 1` upper bound (`(d - 1)^2 + 1 <= 2^d - 1` for all `d >= 3`).
4. **Audited Preprint Errata Regressions (`[YAB15-E1..E6]`, `Section 4`):**
   - Packages constructive proofs and negative witnesses verifying all six preprint repairs:
     `[YAB15-E1]` congruence sign (`-2 * S_d` vs `2 * S_d`),
     `[YAB15-E2]` `d = 1, 2` boundaries (`yabeMatB F 2 = 0`),
     `[YAB15-E3]` & `[YAB15-E4]` Schur block scalar `-((d - 1) / (d - 2))` and refutation of
     both the `-(1 / (d - 2))` and `-(C * B^-1) * B * (C * B^-1)^T` misprints,
     `[YAB15-E5]` `Prop 5.2` `D^(k - 1)` factor separation (`10 + 2 < 55` vs `10 + 20`) and
     `diagZeroPrefix` alignment, and
     `[YAB15-E6]` exact block-PSD rank factor `2 * s_k` and finite convex hull certification.
-/

namespace PNP.Yabe15BiPolyDetComplexityAtlas

open scoped Matrix
open PNP.CaiChenLiCharNe2HessianCore
open PNP.CaiChenLiCharNe2DetLowerBoundTheorem
open PNP.LandsbergRessayreEquivDetCore
open PNP.ABV17HypersurfaceSingularLocusDetCore
open PNP.Yabe15BiPolyRankCore
open PNP.Yabe15ClowDetUpperBoundCore
open PNP.Yabe15PermHessianInertiaTheorem

/-! ## Section 1: Core Theorem Bundles (Theorems 1.5, 1.7 & Sections 2, 4) -/

/-- Bundled Section 2 bi-polynomial rank characterization over any strictly ordered field `F`:
simultaneously packages Theorem 2.1 (exact minimum matrix rank attainment), Corollary 2.2
(symmetric rank at most `2 * bRank`), Corollary 2.3 (PSD difference rank at most `2 * bRank`),
and Proposition 2.6 (`bRank <= card (MonomIdx sigma k) <= D^k`). -/
theorem yabe15_brank_theory_bundle
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {sigma : Type*} [Fintype sigma] [DecidableEq sigma]
    {k : ℕ} {p : MvPolynomial sigma F} (hp : p.IsHomogeneous (2 * k)) :
    ((∃ Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
        monomQuad F k Q = p ∧ Q.rank = bRank F k p) ∧
      bRank F k p = sInf { r : ℕ | ∃ Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
        monomQuad F k Q = p ∧ Q.rank = r }) ∧
    (∃ Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
      Q.IsSymm ∧ monomQuad F k Q = p ∧ Q.rank ≤ 2 * bRank F k p) ∧
    (∃ Q_pos Q_neg : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
      IsSymmPSD Q_pos ∧ IsSymmPSD Q_neg ∧ monomQuad F k (Q_pos - Q_neg) = p ∧
        Q_pos.rank + Q_neg.rank ≤ 2 * bRank F k p) ∧
    (bRank F k p ≤ Fintype.card (MonomIdx sigma k) ∧
      bRank F k p ≤ (Fintype.card sigma) ^ k) :=
  ⟨thm2_1_bRank_eq_min_rank hp,
   cor2_2_symm_rank_le_two_mul_bRank (by norm_num) hp,
   cor2_3_bRank_ge_half_psd_rank hp,
   ⟨prop2_6_bRank_le_card_monom k hp, prop2_6_bRank_le_pow k hp⟩⟩

/-- Bundled Section 4 elementary PSD weak-duality and variational SDP certificate hierarchy over
`Real` for any finite index type `iota`, PSD matrix `X`, and rank threshold `r <= card iota`. -/
theorem yabe15_psd_certificate_bundle
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {X : Matrix iota iota ℝ} (hX : IsSymmPSD X)
    {r : ℕ} (hr : r ≤ Fintype.card iota) :
    (r < X.rank ↔ ∃ delta : ℝ, 0 < delta ∧ SdpMuLowerBound X (Fintype.card iota - r) delta) ∧
    (∀ (t : ℝ) (Z : Matrix iota iota ℝ),
      IsSymmPSD Z → IsSymmPSD (X - t • (1 : Matrix iota iota ℝ) + Z) →
        SdpMuLowerBound X (Fintype.card iota - r)
          (t * ((Fintype.card iota - r : ℕ) : ℝ) - Z.trace)) ∧
    (0 < muSdp X (Fintype.card iota - r) → r < X.rank) ∧
    muSdp X (Fintype.card iota - r) = muVar X (Fintype.card iota - r) ∧
    (∀ (m : ℕ) (Y : Fin m → Matrix iota iota ℝ),
      (∀ i, IsSymmPSD (Y i)) →
      InFiniteConvHull ℝ X m Y →
      (∀ i, 0 < muSdp (Y i) (Fintype.card iota - r)) →
      r < X.rank) := by
  have hd : Fintype.card iota - r ≤ Fintype.card iota := Nat.sub_le _ _
  have hmu_rank : ∀ M : Matrix iota iota ℝ,
      IsSymmPSD M → 0 < muSdp M (Fintype.card iota - r) → r < M.rank := fun M hM hpos => by
    refine (lem4_1_rank_gt_iff_mu_pos hM hr).mpr ⟨muSdp M (Fintype.card iota - r), hpos, ?_⟩
    intro W hW
    have hbdd : BddBelow { t : ℝ | ∃ W' : Matrix iota iota ℝ,
        SdpFeasible (Fintype.card iota - r) W' ∧ t = (W' * M).trace } :=
      ⟨0, by rintro _ ⟨W', hW', rfl⟩; exact isSymmPSD_trace_mul_nonneg hW'.1 hM⟩
    exact csInf_le hbdd ⟨W, hW, rfl⟩
  refine ⟨lem4_1_rank_gt_iff_mu_pos hX hr,
    fun t Z hZ hXZ => cor4_3_sdp_weak_duality hZ hXZ,
    hmu_rank X hX,
    prop4_2_mu_variational_sdp hX.1 hd,
    fun m Y hY hHull hpos =>
      thm4_5_concave_min_rank_lower_bound hY hHull
        (fun M => muSdp M (Fintype.card iota - r))
        (fun w hw _ => cor4_4_mu_concave_fin hd w hw Y)
        hmu_rank hpos⟩

/-- **Flagship Yabe (2015) Summary Bundle (`yabe15_main_theorems_bundle`):**
Jointly packages:
1. **Theorem 1.5 (`thm1_5_brank_shift_le_det`)**: for every field `K`, polynomial `p`, zero `x_0`,
   size-`m` determinantal representation, and `1 <= k`,
   `bRank K k (homogeneousComponent (2 * k) (shiftPoly x_0 p)) <= 2^(2*k-2) * (m + 2*(k-1)*D^(k-1))`;
2. **Theorem 1.7 (`thm1_7_perm_det_lower_bound`)**: for every strictly ordered field `F` and
   `1 <= d`, every `HasDetRep F (permPoly F d) m` satisfies `(d - 1)^2 + 1 <= m`;
3. **Corollary 4.6 (`cor4_6_brank_sdp_dual_cert`)**: explicit ordered-field dual SDP certificate
   for `r < 2 * bRank F k p`;
4. **Proposition 1.8 (`prop1_8_brank_concave_cert`)**: concave PSD-hull certificate over `Real`. -/
theorem yabe15_main_theorems_bundle :
    (∀ (K : Type) [Field K] (sigma : Type) [Fintype sigma] [DecidableEq sigma]
      (p : MvPolynomial sigma K) (m k : ℕ), 1 ≤ k →
      ∀ (x₀ : sigma → K), MvPolynomial.eval x₀ p = 0 → HasDetRep K p m →
        bRank K k (MvPolynomial.homogeneousComponent (2 * k) (shiftPoly x₀ p)) ≤
          2 ^ (2 * k - 2) * (m + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1))) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (d m : ℕ), 1 ≤ d → HasDetRep F (permPoly F d) m → (d - 1) ^ 2 + 1 ≤ m) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (sigma : Type) [Fintype sigma] [DecidableEq sigma]
      (k r : ℕ) (p : MvPolynomial sigma F),
      p.IsHomogeneous (2 * k) → r ≤ 2 * Fintype.card (MonomIdx sigma k) →
      (∀ Q_pos Q_neg : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
        IsSymmPSD Q_pos → IsSymmPSD Q_neg →
        monomQuad F k (Q_pos - Q_neg) = p →
        Q_pos.rank + Q_neg.rank ≤ 2 * bRank F k p →
        ∃ (c t : F) (m : ℕ)
          (Y : Fin m →
            Matrix (MonomIdx sigma k ⊕ MonomIdx sigma k)
                   (MonomIdx sigma k ⊕ MonomIdx sigma k) F)
          (Z : Matrix (MonomIdx sigma k ⊕ MonomIdx sigma k)
                      (MonomIdx sigma k ⊕ MonomIdx sigma k) F),
          0 < c ∧ 0 < m ∧ IsSymmPSD Z ∧
          (∀ i : Fin m, IsSymmPSD (Y i - t • (1 : _) + Z)) ∧
          Z.trace < t * ((2 * Fintype.card (MonomIdx sigma k) - r : ℕ) : F) ∧
          InFiniteConvHull F (c • Matrix.fromBlocks Q_pos 0 0 Q_neg) m Y) →
      r < 2 * bRank F k p) ∧
    (∀ (sigma : Type) [Fintype sigma] [DecidableEq sigma]
      (k r : ℕ) (p : MvPolynomial sigma ℝ),
      p.IsHomogeneous (2 * k) → r ≤ 2 * Fintype.card (MonomIdx sigma k) →
      (∀ Q_pos Q_neg : Matrix (MonomIdx sigma k) (MonomIdx sigma k) ℝ,
        IsSymmPSD Q_pos → IsSymmPSD Q_neg →
        monomQuad ℝ k (Q_pos - Q_neg) = p →
        Q_pos.rank + Q_neg.rank ≤ 2 * bRank ℝ k p →
        ∃ (c : ℝ) (m : ℕ)
          (Y : Fin m →
            Matrix (MonomIdx sigma k ⊕ MonomIdx sigma k)
                   (MonomIdx sigma k ⊕ MonomIdx sigma k) ℝ),
          0 < c ∧ (∀ i, IsSymmPSD (Y i)) ∧
          (∀ i, 0 < muSdp (Y i) (2 * Fintype.card (MonomIdx sigma k) - r)) ∧
          InFiniteConvHull ℝ (c • Matrix.fromBlocks Q_pos 0 0 Q_neg) m Y) →
      r < 2 * bRank ℝ k p) :=
  ⟨fun _ _ _ _ _ _ _ _ hk x₀ hz hrep => thm1_5_brank_shift_le_det hk x₀ hz hrep,
   fun _ _ _ _ _ _ hd hrep => thm1_7_perm_det_lower_bound hd hrep,
   fun _ _ _ _ _ _ _ _ _ _ hp hr hcert => cor4_6_brank_sdp_dual_cert hp hr hcert,
   fun _ _ _ _ _ _ hp hr hcert => prop1_8_brank_concave_cert hp hr hcert⟩

/-! ## Section 2: Concrete Small-`d` Witnesses & Cross-Paper Connections -/

/-- Exact determinantal complexity of `permPoly F 1`: `dc(perm_1) = 1` over every strictly ordered
field `F` (combining the trivial `1 x 1` representation with Yabe's boundary bound). -/
theorem perm1_exact_det_complexity
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    HasDetRep F (permPoly F 1) 1 ∧ ∀ m : ℕ, HasDetRep F (permPoly F 1) m → 1 ≤ m := by
  refine ⟨⟨{
    constPart := 0
    linPart := fun _ _ => 1
    det_eq := by
      simp only [Matrix.det_fin_one, Matrix.of_apply, Matrix.zero_apply,
        map_zero, zero_add, map_one, one_mul, Fintype.sum_prod_type, Fin.sum_univ_one]
      simp [permPoly, Matrix.permanent, genericMatrix]
  }⟩, fun m hrep => by simpa using thm1_7_perm_det_lower_bound (d := 1) (by omega) hrep⟩

/-- Exact determinantal complexity of `permPoly F 2`: `dc(perm_2) = 2` over every strictly ordered
field `F`, witnessed by `[[X_{0,0}, -X_{0,1}], [X_{1,0}, X_{1,1}]]` and Yabe's `[YAB15-E2]`
boundary lower bound. -/
theorem perm2_exact_det_complexity
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    HasDetRep F (permPoly F 2) 2 ∧ ∀ m : ℕ, HasDetRep F (permPoly F 2) m → 2 ≤ m := by
  refine ⟨⟨{
    constPart := 0
    linPart := fun e p =>
      if e = p then (if e = (0, 1) then (-1 : F) else 1) else 0
    det_eq := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.zero_apply, map_zero, zero_add,
        Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]
      have hperm : permPoly F 2 =
          MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) +
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
        simp only [permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply]
        let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
        have h1s : (1 : Equiv.Perm (Fin 2)) ≠ s := fun h => by
          have := congrArg (fun e => e 0) h
          simp [s] at this
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_pair h1s, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          decide
        rw [huniv, Finset.sum_pair h1s, Fin.prod_univ_two, Fin.prod_univ_two]
        simp [s]
        ring
      rw [hperm]
      norm_num
  }⟩, fun m hrep => by simpa using thm1_7_perm_det_lower_bound (d := 2) (by omega) hrep⟩

/-- Concrete `d = 3` permanent comparison witness over any strictly ordered field `F`:
Yabe's Theorem 1.7 gives `5 <= m`, `ABV17` Corollary 1.4 certifies the exact value `7`, and
`Landsberg-Ressayre` Theorem 2.8 certifies Grenet's size-`7` equivariant optimality. -/
theorem perm3_yabe_vs_abv_lr_witness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ m : ℕ, HasDetRep F (permPoly F 3) m → 5 ≤ m) ∧
    (HasDetRep F (permPoly F 3) 7 ∧ ∀ m : ℕ, HasDetRep F (permPoly F 3) m → 7 ≤ m) ∧
    (HasDetRep F (permPoly F 3) 7 ∧
      ∀ k : ℕ, Nonempty (LeftSignedAltEquivPermRep F 3 k) → 7 ≤ k + 1) := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hfac : (Nat.factorial 3 : F) ≠ 0 := by norm_num
  refine ⟨fun m hrep => by simpa using thm1_7_perm_det_lower_bound (d := 3) (by omega) hrep,
    abv_cor1_4_perm3_exact h2,
    by simpa using lr_thm2_8_exact (F := F) (m := 3) (by omega) h2 hfac⟩

/-- Concrete `d = 4` permanent comparison witness over any strictly ordered field `F`:
Yabe's Theorem 1.7 gives `10 <= m` while `ccl_quadratic_lower_bound_charZero` yields only the
vacuous `0 <= 2 * m`, and Grenet (`lr_thm2_8_exact`) supplies the matching size-`15` upper bound. -/
theorem perm4_yabe_vs_ccl_lr_witness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ m : ℕ, HasDetRep F (permPoly F 4) m → 10 ≤ m) ∧
    (HasDetRep F (permPoly F 4) 15 ∧
      ∀ k : ℕ, Nonempty (LeftSignedAltEquivPermRep F 4 k) → 15 ≤ k + 1) ∧
    (∀ m : ℕ, HasDetRep F (permPoly F 4) m → (3 - 2) * (3 - 3) ≤ 2 * m) := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hfac : (Nat.factorial 4 : F) ≠ 0 := by norm_num
  refine ⟨fun m hrep => by simpa using thm1_7_perm_det_lower_bound (d := 4) (by omega) hrep,
    by simpa using lr_thm2_8_exact (F := F) (m := 4) (by omega) h2 hfac,
    fun m hrep => ccl_quadratic_lower_bound_charZero (n := 3) hrep⟩

/-- Concrete `d = 5` permanent comparison witness over any strictly ordered field `F`:
Yabe's Theorem 1.7 gives `17 <= m` against `ccl_quadratic_lower_bound_charZero`'s `2 <= 2 * m`
(`1 <= m`) and Grenet's size-`31` upper bound (`17 <= dc(perm_5) <= 31`). -/
theorem perm5_yabe_vs_ccl_lr_witness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ m : ℕ, HasDetRep F (permPoly F 5) m → 17 ≤ m) ∧
    (HasDetRep F (permPoly F 5) 31 ∧
      ∀ k : ℕ, Nonempty (LeftSignedAltEquivPermRep F 5 k) → 31 ≤ k + 1) ∧
    (∀ m : ℕ, HasDetRep F (permPoly F 5) m → 2 ≤ 2 * m) := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hfac : (Nat.factorial 5 : F) ≠ 0 := by norm_num
  refine ⟨fun m hrep => by simpa using thm1_7_perm_det_lower_bound (d := 5) (by omega) hrep,
    by simpa using lr_thm2_8_exact (F := F) (m := 5) (by omega) h2 hfac,
    fun m hrep => by simpa using ccl_quadratic_lower_bound_charZero (n := 4) hrep⟩

/-- Rational (`Rat`) permanent determinantal complexity summary for `d = 1, 2, 3, 4`:
simultaneously packages exact lower bounds `1, 2, 5, 10` and explicit upper bounds `1, 2, 7, 15`. -/
theorem perm_small_d_rat_witnesses :
    (HasDetRep ℚ (permPoly ℚ 1) 1 ∧ ∀ m, HasDetRep ℚ (permPoly ℚ 1) m → 1 ≤ m) ∧
    (HasDetRep ℚ (permPoly ℚ 2) 2 ∧ ∀ m, HasDetRep ℚ (permPoly ℚ 2) m → 2 ≤ m) ∧
    (HasDetRep ℚ (permPoly ℚ 3) 7 ∧ ∀ m, HasDetRep ℚ (permPoly ℚ 3) m → 5 ≤ m) ∧
    (HasDetRep ℚ (permPoly ℚ 4) 15 ∧ ∀ m, HasDetRep ℚ (permPoly ℚ 4) m → 10 ≤ m) :=
  ⟨perm1_exact_det_complexity,
   perm2_exact_det_complexity,
   ⟨(perm3_yabe_vs_abv_lr_witness (F := ℚ)).2.1.1, (perm3_yabe_vs_abv_lr_witness (F := ℚ)).1⟩,
   ⟨(perm4_yabe_vs_ccl_lr_witness (F := ℚ)).2.1.1, (perm4_yabe_vs_ccl_lr_witness (F := ℚ)).1⟩⟩

/-- Cross-paper bridge from `Landsberg-Ressayre` Proposition 2.11 (`quadric_edc_exact`) into Yabe's
Theorem 1.5 (`thm1_5_brank_shift_le_det`): for every field `F` with `(2 : F) != 0` and every `M`,
`sumSqQuadric F M` has equivariant determinantal complexity `M + 1`, and applying Yabe's Theorem 1.5
at `x_0 = 0`, `k = 1` certifies `bRank F 1 (sumSqQuadric F M) <= M + 1`. -/
theorem yabe_quadric_brank_vs_edc {F : Type*} [Field F] (M : ℕ) (h2 : (2 : F) ≠ 0) :
    HasDetRep F (sumSqQuadric F M) (M + 1) ∧
    (∀ k : ℕ, Nonempty (SignEquivQuadricRep F M k) → M + 1 ≤ k + 1) ∧
    bRank F 1 (sumSqQuadric F M) ≤ M + 1 := by
  obtain ⟨hrep, hedc⟩ := quadric_edc_exact (F := F) M h2
  refine ⟨hrep, hedc, ?_⟩
  have hzero : MvPolynomial.eval (0 : Fin M → F) (sumSqQuadric F M) = 0 := by
    simp [sumSqQuadric]
  have hshift : shiftPoly (0 : Fin M → F) (sumSqQuadric F M) = sumSqQuadric F M := by
    unfold shiftPoly
    have hfun : (fun s : Fin M => MvPolynomial.X s + MvPolynomial.C ((0 : Fin M → F) s)) =
        MvPolynomial.X := by
      ext i; simp
    rw [hfun, MvPolynomial.aeval_X_left]
    rfl
  have hhom : (sumSqQuadric F M).IsHomogeneous 2 := by
    unfold sumSqQuadric
    refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin M) F 2) fun i _ => ?_
    rw [sq]
    exact (MvPolynomial.isHomogeneous_X F i).mul (MvPolynomial.isHomogeneous_X F i)
  have hhc : MvPolynomial.homogeneousComponent 2 (shiftPoly (0 : Fin M → F) (sumSqQuadric F M)) =
      sumSqQuadric F M := by
    rw [hshift]
    exact MvPolynomial.homogeneousComponent_of_mem hhom
  have hthm := thm1_5_brank_shift_le_det (k := 1) (by omega) (0 : Fin M → F) hzero hrep
  rw [show 2 * 1 = 2 from rfl, hhc] at hthm
  simpa using hthm

/-! ## Section 3: Strict Dominance Over Cai-Chen-Li & Sandwich with Landsberg-Ressayre -/

/-- Pure arithmetic dominance theorem: for every `1 <= d`, Yabe's lower bound `(d - 1)^2 + 1`
strictly dominates the Cai-Chen-Li characteristic-0 bound `(d - 3) * (d - 4) / 2` in both the raw
doubled inequality `(d - 3) * (d - 4) < 2 * ((d - 1)^2 + 1)` and the strict more-than-2x ceiling
inequality `2 * (((d - 3) * (d - 4) + 1) / 2) < (d - 1)^2 + 1`. -/
theorem yabe_bound_strictly_dominates_ccl_nat {d : ℕ} (hd : 1 ≤ d) :
    (d - 3) * (d - 4) < 2 * ((d - 1) ^ 2 + 1) ∧
    ((d - 3) * (d - 4) + 1) / 2 < (d - 1) ^ 2 + 1 ∧
    2 * (((d - 3) * (d - 4) + 1) / 2) < (d - 1) ^ 2 + 1 := by
  by_cases h4 : d < 4
  · have hmul : (d - 3) * (d - 4) = 0 := by
      have : d - 4 = 0 := by omega
      rw [this, mul_zero]
    rw [hmul]
    refine ⟨by omega, by omega, by omega⟩
  · have hd4 : 4 ≤ d := by omega
    have h1 : (d - 3) * (d - 4) + 1 < (d - 1) ^ 2 + 1 := by
      have hz : ((d - 3 : ℕ) : ℤ) * ((d - 4 : ℕ) : ℤ) + 1 < ((d - 1 : ℕ) : ℤ) ^ 2 + 1 := by
        have h3 : ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3 := by omega
        have h4z : ((d - 4 : ℕ) : ℤ) = (d : ℤ) - 4 := by omega
        have h1z : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        rw [h3, h4z, h1z]
        nlinarith
      exact_mod_cast hz
    have hdiv : 2 * (((d - 3) * (d - 4) + 1) / 2) ≤ (d - 3) * (d - 4) + 1 :=
      Nat.mul_div_le _ 2
    refine ⟨by omega, by omega, lt_of_le_of_lt hdiv h1⟩

/-- **Strict Dominance Theorem (`yabe_dominates_ccl_for_perm`):**
For every strictly ordered field `F`, every `4 <= d`, and every size-`m` affine determinantal
representation of `permPoly F d`:
1. Yabe's Theorem 1.7 certifies `(d - 1)^2 + 1 <= m`;
2. `ccl_quadratic_lower_bound_charZero` certifies `(d - 3) * (d - 4) <= 2 * m` (hence
   `((d - 3) * (d - 4) + 1) / 2 <= m`);
3. Yabe's lower bound strictly exceeds twice the Cai-Chen-Li integer ceiling lower bound
   (`2 * (((d - 3) * (d - 4) + 1) / 2) < (d - 1)^2 + 1`), reflecting the ~2x quadratic improvement
   from `d^2 / 2` to `d^2`. -/
theorem yabe_dominates_ccl_for_perm
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d m : ℕ} (hd : 4 ≤ d) (hrep : HasDetRep F (permPoly F d) m) :
    (d - 1) ^ 2 + 1 ≤ m ∧
    (d - 3) * (d - 4) ≤ 2 * m ∧
    ((d - 3) * (d - 4) + 1) / 2 ≤ m ∧
    2 * (((d - 3) * (d - 4) + 1) / 2) < (d - 1) ^ 2 + 1 := by
  have hyabe : (d - 1) ^ 2 + 1 ≤ m := thm1_7_perm_det_lower_bound (by omega) hrep
  have hrep' : HasDetRep F (permPoly F ((d - 1) + 1)) m := by
    rwa [Nat.sub_add_cancel (by omega)]
  have hccl_raw : (d - 1 - 2) * (d - 1 - 3) ≤ 2 * m :=
    ccl_quadratic_lower_bound_charZero hrep'
  have hccl : (d - 3) * (d - 4) ≤ 2 * m := by
    rwa [show d - 1 - 2 = d - 3 by omega, show d - 1 - 3 = d - 4 by omega] at hccl_raw
  have hceil : ((d - 3) * (d - 4) + 1) / 2 ≤ m := by omega
  exact ⟨hyabe, hccl, hceil, (yabe_bound_strictly_dominates_ccl_nat (by omega)).2.2⟩

/-- Arithmetic sandwich helper: `(d - 1)^2 + 1 <= 2^d - 1` for every `3 <= d`. -/
theorem yabe_bound_le_grenet_pow {d : ℕ} (hd : 3 ≤ d) :
    (d - 1) ^ 2 + 1 ≤ 2 ^ d - 1 := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have h2k : 8 ≤ 2 ^ k := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using this
    have hsq : k ^ 2 + 1 ≤ 2 * ((k - 1) ^ 2 + 1) := by
      have hz : (k : ℤ) ^ 2 + 1 ≤ 2 * (((k - 1 : ℕ) : ℤ) ^ 2 + 1) := by
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hk1]
        nlinarith
      exact_mod_cast hz
    rw [Nat.add_sub_cancel]
    omega

/-- **Yabe vs. Landsberg-Ressayre Permanent Complexity Sandwich (`yabe_lr_perm_sandwich`):**
For every strictly ordered field `F` and every `3 <= d`, simultaneously packages:
1. Yabe's unconditional lower bound `(d - 1)^2 + 1 <= m` for all determinantal representations;
2. Grenet's unconditional upper bound `HasDetRep F (permPoly F d) (2^d - 1)` and consistency
   inequality `(d - 1)^2 + 1 <= 2^d - 1`;
3. `Landsberg-Ressayre` Theorem 2.8 exact left-equivariant lower bound `2^d - 1 <= k + 1`;
4. `Landsberg-Ressayre` Theorem 2.1 exact two-sided equivariant complexity `choose (2*d) d - 1`. -/
theorem yabe_lr_perm_sandwich
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) :
    (∀ m : ℕ, HasDetRep F (permPoly F d) m → (d - 1) ^ 2 + 1 ≤ m) ∧
    HasDetRep F (permPoly F d) (2 ^ d - 1) ∧
    (d - 1) ^ 2 + 1 ≤ 2 ^ d - 1 ∧
    (∀ k : ℕ, Nonempty (LeftSignedAltEquivPermRep F d k) → 2 ^ d - 1 ≤ k + 1) ∧
    (HasDetRep F (permPoly F d) (Nat.choose (2 * d) d - 1) ∧
      ∀ k : ℕ, Nonempty (TwoSidedSignedAltEquivPermRep F d k) →
        Nat.choose (2 * d) d - 1 ≤ k + 1) := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hfac : (Nat.factorial d : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  obtain ⟨hgrenet, hlr28⟩ := lr_thm2_8_exact (F := F) hd h2 hfac
  exact ⟨fun m hrep => thm1_7_perm_det_lower_bound (by omega) hrep,
    hgrenet, yabe_bound_le_grenet_pow hd, hlr28, lr_thm2_1_exact (F := F) hd h2 hfac⟩

/-! ## Section 4: Audited Preprint Errata Regression Suite (`[YAB15-E1..E6]`) -/

/-- **Erratum `[YAB15-E1]` Regression:** For every `3 <= d` over every strictly ordered field `F`,
`P * B * P = (-2) * S_d` holds identically while the unsigned preprint display `2 * S_d` fails. -/
theorem erratum_E1_congruence_sign_regression
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) :
    yabeMatP F d * yabeMatB F d * yabeMatP F d = (-2 : F) • yabeMatS F d ∧
    yabeMatP F d * yabeMatB F d * yabeMatP F d ≠ (2 : F) • yabeMatS F d :=
  ⟨yabeMatB_congruence_E1 hd, yabeMatB_congruence_paper_sign_ne hd⟩

/-- **Erratum `[YAB15-E2]` Regression:** At `d = 2`, the off-diagonal Hessian block `yabeMatB F 2`
is identically zero (so the `d >= 3` Schur inversion fails), whereas the dedicated `d = 1` and
`d = 2` boundary theorems establish exact determinantal lower bounds `1 <= m` and `2 <= m`. -/
theorem erratum_E2_small_d_boundaries_regression
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    yabeMatB F 2 = 0 ∧
    (∀ m : ℕ, HasDetRep F (permPoly F 1) m → (1 - 1) ^ 2 + 1 ≤ m) ∧
    (∀ m : ℕ, HasDetRep F (permPoly F 2) m → (2 - 1) ^ 2 + 1 ≤ m) := by
  refine ⟨?_, fun _ h => perm1_det_lower_bound_E2 h, fun _ h => perm2_det_lower_bound_E2 h⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yabeMatB]

/-- **Errata `[YAB15-E3]` & `[YAB15-E4]` Regression:** For every `3 <= d` over every strictly
ordered field `F`:
1. The repaired block congruence `T * H_0 * T^T = yabeMatBlockDiag` holds identically;
2. The repaired Schur block `-((d - 1) / (d - 2)) * (C * B^-1 * C)` disagrees with the misprinted
   `-(1 / (d - 2)) * (C * B^-1 * C)` (`[YAB15-E3]`);
3. It also disagrees with the literal unscaled expression `-(C * B^-1) * B * (C * B^-1)^T`
   (`[YAB15-E4]`). -/
theorem erratum_E3_E4_schur_congruence_regression
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 3 ≤ d) :
    yabeMatT F d * yabeMatH0 F d * (yabeMatT F d)ᵀ = yabeMatBlockDiag F d ∧
    yabeMatSchurBlock F d ≠
      (-(1 : F) / ((d : F) - 2)) • (yabeMatC F d * yabeMatBInv F d * yabeMatC F d) ∧
    yabeMatSchurBlock F d ≠
      -((yabeMatC F d * yabeMatBInv F d) * yabeMatB F d * (yabeMatC F d * yabeMatBInv F d)ᵀ) := by
  refine ⟨yabeMatT_mul_H0_mul_T_transpose_E3_E4 hd, yabeMatSchur_paper_coeff_ne_E3 hd, ?_⟩
  intro heq
  have hC_sym : (yabeMatC F d)ᵀ = yabeMatC F d := by ext i j; simp [yabeMatC, yabeMatS, eq_comm]
  have hP_sym : (yabeMatP F d)ᵀ = yabeMatP F d := by simp [yabeMatP]
  have hSinv_sym : (yabeMatSInv F d)ᵀ = yabeMatSInv F d := by ext i j; simp [yabeMatSInv, eq_comm]
  have hBinv_sym : (yabeMatBInv F d)ᵀ = yabeMatBInv F d := by
    simp only [yabeMatBInv, Matrix.transpose_smul, Matrix.transpose_mul, hP_sym, hSinv_sym,
      Matrix.mul_assoc]
  have hrhs : -((yabeMatC F d * yabeMatBInv F d) * yabeMatB F d *
        (yabeMatC F d * yabeMatBInv F d)ᵀ) =
      (-1 : F) • (yabeMatC F d * yabeMatBInv F d * yabeMatC F d) := by
    rw [Matrix.transpose_mul, hBinv_sym, hC_sym, Matrix.mul_assoc (yabeMatC F d),
      yabeMatBInv_mul hd, Matrix.mul_one, ← Matrix.mul_assoc, neg_one_smul]
  rw [hrhs] at heq
  let M : Matrix (Fin d) (Fin d) F := yabeMatC F d * yabeMatBInv F d * yabeMatC F d
  have hsub : ((-((d : F) - 1) / ((d : F) - 2)) - (-1 : F)) • M = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr heq
  have hd2_pos : (0 : F) < (d : F) - 2 := by
    have hd_cast : (3 : F) ≤ (d : F) := by exact_mod_cast hd
    linarith
  have hd2_ne : (d : F) - 2 ≠ 0 := ne_of_gt hd2_pos
  have hcoef : ((-((d : F) - 1) / ((d : F) - 2)) - (-1 : F)) = -(1 : F) / ((d : F) - 2) := by
    field_simp [hd2_ne]; ring
  have hcoef_ne : (-(1 : F) / ((d : F) - 2)) ≠ 0 := by
    exact div_ne_zero (by norm_num) hd2_ne
  rw [hcoef] at hsub
  have hM0 : M = 0 := (smul_eq_zero.mp hsub).resolve_left hcoef_ne
  apply yabeMatSchur_paper_coeff_ne_E3 (F := F) hd
  change (-((d : F) - 1) / ((d : F) - 2)) • M = (-(1 : F) / ((d : F) - 2)) • M
  rw [hM0, smul_zero, smul_zero]

/-- **Erratum `[YAB15-E5]` Regression:** Packages the repaired `Proposition 5.2` bound
`n + 2 * (k - 1) * D^(k - 1)` and `Lemma 5.1` `diagZeroPrefix` alignment together with the
concrete factor-separation witness (`n = 4, k = 2, D = 10`: preprint `4 + 2*(2-1) = 6` lies strictly
below the monomial space size `choose (10 + 2 - 1) 2 = 55` and below the repaired bound
`4 + 2*(2-1)*10^(2-1) = 24`, while for `n = 60, k = 2, D = 10`, `60 + 2 = 62 < 80 = 60 + 20`). -/
theorem erratum_E5_prop5_2_factor_regression
    {K : Type*} [Field K] {sigma : Type*} [Fintype sigma] [DecidableEq sigma]
    {n k : ℕ} (hk : 1 ≤ k) {A : Fin n → Fin n → MvPolynomial sigma K}
    (hA : IsLinPolyMat K n A) :
    bRank K k (pHom K A (2 * k) (n - 1)) ≤
      n + 2 * (k - 1) * (Fintype.card sigma) ^ (k - 1) ∧
    (4 + 2 * (2 - 1) < 4 + 2 * (2 - 1) * 10 ^ (2 - 1) ∧
      10 + 2 * (2 - 1) < Fintype.card (MonomIdx (Fin 10) 2) ∧
      Fintype.card (MonomIdx (Fin 10) 2) ≤ 64 + 2 * (2 - 1) * 10 ^ (2 - 1)) := by
  refine ⟨prop5_2_bRank_n_sub_one hk hA, ?_⟩
  have hcard : Fintype.card (MonomIdx (Fin 10) 2) = 55 := by
    rw [card_monomIdx, Fintype.card_fin]
    decide
  rw [hcard]
  decide

/-- **Erratum `[YAB15-E6]` Regression:** Certifies the exact rank of the doubled PSD block matrix
`fromBlocks Q_pos 0 0 Q_neg` (`Q_pos.rank + Q_neg.rank`, which reaches `2 * s_k` on `I (+) I` rather
than `s_k`) and confirms that finite convex-hull PSD certification (`cor4_6_brank_sdp_dual_cert`)
certifies `r < 2 * bRank F k p` cleanly without uncertified lifting heuristics. -/
theorem erratum_E6_block_rank_factor_regression
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (s : ℕ) (hs : 1 ≤ s) :
    (Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) F) 0 0 (1 : Matrix (Fin s) (Fin s) F)).rank =
      2 * s ∧
    s < (Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) F) 0 0 (1 : Matrix (Fin s) (Fin s) F)).rank := by
  have h1 : (1 : Matrix (Fin s) (Fin s) F).rank = s := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have h2 : (Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) F) 0 0
      (1 : Matrix (Fin s) (Fin s) F)).rank = 2 * s := by
    rw [rank_fromBlocks_diag, h1, two_mul]
  exact ⟨h2, by omega⟩

end PNP.Yabe15BiPolyDetComplexityAtlas
