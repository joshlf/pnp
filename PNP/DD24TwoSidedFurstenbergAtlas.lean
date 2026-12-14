/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.DD24EvalMatrixRankCore
import PNP.DD24FurstenbergPolyMethodCore

/-!
# Dhar-Dvir Two-Sided Kakeya and Generalized Furstenberg Multiplicity Atlas

This module is the public, zero-direct-Mathlib-import atlas for the Dhar-Dvir generalized
`(k, m, beta)`-Furstenberg and two-sided Kakeya multiplicity-method stack:

* Manik Dhar and Zeev Dvir, *Linear Hashing with l_infty Guarantees and Two-Sided Kakeya Bounds*,
  TheoretiCS, Vol. 3, Article 8 (2024), doi:10.46298/theoretics.24.8;
  preliminary version in FOCS 2022, doi:10.1109/focs54457.2022.00047 (arXiv:2204.01665v3).

## Scope

This atlas covers strictly the polynomial-method multiplicity lower bounds of Section 6
(Sections 6.1-6.3, Definitions 3.1, 3.2, 3.5, 3.6, Lemma 4.1, Theorem 6.14), `GL_n(F)` random
rotation amplification, and `F_2 -> F_{2^ell}` finite-field extension rotation, together with
characteristic-diversity witnesses across `char(F) in {2, 3, 5}` and formal regression checks
for audited errata in the published manuscript. Linear-hashing theorems (Theorems 2.1, 2.2, 2.4,
3.3, 3.4) are intentionally out of scope.

## Contents

1. **Consolidated Theory Bundles** (`Section 6.1`, `Section 6.2`, `Section 6.3`, two-sided
   Kakeya / `Lemma 4.1`, and `GL_n(F)` / `F_2` extension rotation).
2. **Characteristic-Diversity Witnesses & Quantitative Comparisons** (`ZMod 2`, `ZMod 3`, `ZMod 5`,
   `GaloisField 2 2` strict improvement over direct `F_2` Theorem 6.14, and comparison of the
   `k = 1` factor `2^(-n)` against `(2^n * 2 * n)^(-1)`).
3. **Audited Errata Regression Suite** (small-`gamma * q` boundary of Claim 6.13, Claim 6.13
   printed sign typo, p. 24 `W_{d,n}` vs `M_{d,n}` and `n = 0` boundary of Lemma 6.8, and
   Claim 6.11 via Lemma 6.4 multiplicity composition).
4. **Master Atlas Entry Point** (`dd24_two_sided_furstenberg_atlas`).
-/

namespace PNP.DD24TwoSidedFurstenbergAtlas

open PNP.DD24EvalMatrixRankCore
open PNP.DD24FurstenbergPolyMethodCore

/-! ## Section 1: Consolidated Core Bundles -/

/-- Section 6.1 bundle (characteristic-free multivariate Hasse derivatives, iterated Hasse rule
Lemma 6.2, multiplicity under polynomial composition Lemma 6.4, and multiplicity Schwartz-Zippel
Lemma 6.5) over an arbitrary field `F`. -/
theorem dd24_section_6_1_hasse_multiplicity_bundle (F : Type*) [Field F] [DecidableEq F] :
    (∀ {n : ℕ} (i j : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) F),
      mvHasseDeriv j (mvHasseDeriv i f) =
        ((∏ r : Fin n, Nat.choose (i r + j r) (i r) : ℕ) : F) • mvHasseDeriv (i + j) f) ∧
    (∀ {n k m : ℕ} (f : MvPolynomial (Fin n) F) (H : Fin n → MvPolynomial (Fin k) F)
        (a : Fin k → F),
      vanishesToOrder f (fun i => MvPolynomial.eval a (H i)) m →
        vanishesToOrder (MvPolynomial.aeval H f) a m) ∧
    (∀ {n k : ℕ} (f : MvPolynomial (Fin n) F) (H : Fin n → MvPolynomial (Fin k) F) (a : Fin k → F),
      MvPolynomial.aeval H f ≠ 0 →
        polyMult f (fun i => MvPolynomial.eval a (H i)) ≤ polyMult (MvPolynomial.aeval H f) a) ∧
    (∀ (n d : ℕ) (f : MvPolynomial (Fin n) F), f ≠ 0 → f.totalDegree ≤ d →
      ∀ (U : Finset F),
        ∑ a ∈ Fintype.piFinset (fun _ : Fin n => U), polyMult f a ≤ d * U.card ^ (n - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n i j f
    exact lemma_6_2_hasse_iter i j f
  · intro n k m f H a hv
    exact lemma_6_4_vanishesToOrder_comp f H a hv
  · intro n k f H a hne
    exact lemma_6_4_polyMult_comp f H a hne
  · exact lemma_6_5_mult_schwartz_zippel

/-- Section 6.2 bundle (evaluation-matrix `F`-rank over `F[t_1, ..., t_k]`, Lemma 6.8 full rank
on `VSet`, Lemma 6.9 full rank on `VFullSet`, Claim 6.11 `GL_n(F)` rank invariance, Lemma 6.10
proportional rank lower bound in `Nat` and `Real`, and Corollary 6.12 non-vanishing monomial subset)
for all `1 <= k <= n` over any finite field `F`. -/
theorem dd24_section_6_2_eval_matrix_rank_bundle (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (∀ {k n m d : ℕ}, d < m * (Fintype.card F) ^ k →
      fRank F (evalMat m (VSet F k n) (monomSet n d)) = Nat.choose (d + n) n) ∧
    (∀ {k n m d : ℕ}, k ≤ n → d < m * (Fintype.card F) ^ k →
      fRank F (evalMat m (VFullSet F k n) (monomSet n d)) = Nat.choose (d + n) n) ∧
    (∀ {k n m d : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F)
        (S : Finset (Fin n → MvPolynomial (Fin k) F)),
      fRank F (evalMat m (S.image (glActVec M)) (monomSet n d)) =
        fRank F (evalMat m S (monomSet n d))) ∧
    (∀ {k n m d : ℕ}, k ≤ n → d < m * (Fintype.card F) ^ k →
      ∀ S : Finset (Fin n → MvPolynomial (Fin k) F), S ⊆ VFullSet F k n →
        S.card * Nat.choose (d + n) n ≤
          (VFullSet F k n).card * fRank F (evalMat m S (monomSet n d))) ∧
    (∀ {k n r d : ℕ}, k ≤ n → d < r * (Fintype.card F) ^ k →
      ∀ S : Finset (Fin n → MvPolynomial (Fin k) F), S ⊆ VFullSet F k n →
        ∃ P : Finset (Fin n →₀ ℕ),
          P ⊆ monomSet n d ∧
          S.card * Nat.choose (d + n) n ≤ (VFullSet F k n).card * P.card ∧
          ∀ f : MvPolynomial (Fin n) F,
            f.support ⊆ P →
            (∀ x ∈ S, vanishesToOrder (MvPolynomial.map MvPolynomial.C f) x r) →
            f = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k n m d hd
    exact lemma_6_8_evalMat_VSet_fRank hd
  · intro k n m d hkn hd
    exact lemma_6_9_evalMat_VFullSet_fRank hkn hd
  · intro k n m d M S
    exact claim_6_11_evalMat_gl_action_fRank M S
  · intro k n m d hkn hd S hS
    exact lemma_6_10_evalMat_subset_fRank_nat hkn hd S hS
  · intro k n r d hkn hd S hS
    exact corollary_6_12_good_monom_subset hkn hd S hS

/-- Section 6.3 main Furstenberg bundle over any finite field `F`: repaired Claim 6.13, finite-`L`
binomial lower bound, unified `Nat` bound for all `M`, `Theorem 6.14` over `Real` and `Rat`, sharp
intermediate `t`-bound, contrapositive shift-boundedness upper tail, and shift-balanced
monotonicity (`Definition 3.6`). -/
theorem dd24_section_6_3_furstenberg_main_bundle (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    (∀ {k n M L : ℕ}, 1 ≤ k → k ≤ n → (Fintype.card F) ^ (k - 1) ≤ M → 1 ≤ L →
      ∀ K : Finset (Fin n → F),
        (richSubspaces K k M).card * Nat.choose ((Fintype.card F) ^ k * M * L - 1 + n) n ≤
          (subspaceSet F k n).card * K.card *
            Nat.choose (((Fintype.card F) ^ (2 * k - 1) + M - (Fintype.card F) ^ (k - 1)) * L +
              n - 1) n) ∧
    (∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ∀ (M : ℕ) (K : Finset (Fin n → F)),
      (richSubspaces K k M).card * M ^ n ≤
        (subspaceSet F k n).card * K.card * ((Fintype.card F) ^ (k - 1) + 1) ^ n) ∧
    (∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ {K : Finset (Fin n → F)}, IsGammaFurstenbergSet K k γ β →
        β * γ ^ n * (Fintype.card F : ℝ) ^ n *
          (1 + 1 / (Fintype.card F : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ)) ∧
    (∀ {k n M : ℕ}, 1 ≤ k → k ≤ n → ∀ {γ β : ℚ}, 0 ≤ γ →
      γ * (Fintype.card F : ℚ) ^ k ≤ (M : ℚ) →
      ∀ {K : Finset (Fin n → F)},
        β * ((subspaceSet F k n).card : ℚ) ≤ ((richSubspaces K k M).card : ℚ) →
        β * γ ^ n * (Fintype.card F : ℚ) ^ n *
          (1 + 1 / (Fintype.card F : ℚ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℚ)) ∧
    (∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ {K : Finset (Fin n → F)},
        (K.card : ℝ) < β * γ ^ n * (Fintype.card F : ℝ) ^ n *
          (1 + 1 / (Fintype.card F : ℝ) ^ (k - 1))⁻¹ ^ n →
        (1 - β) * ((subspaceSet F k n).card : ℝ) <
          ((unrichSubspaces K k (γ * (Fintype.card F : ℝ) ^ k)).card : ℝ)) ∧
    (∀ {n : ℕ} {S : Finset (Fin n → F)} {A A' : Submodule F (Fin n → F)} {τ : ℝ},
      A ≤ A' → IsTauShiftBalanced S A τ → IsTauShiftBalanced S A' τ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k n M L hk hkn hM hL K
    exact furstenberg_finite_L_choose_bound hk hkn hM hL K
  · intro k n hk hkn M K
    exact furstenberg_nat_bound_all_M hk hkn M K
  · intro k n hk hkn γ β hγ0 hγ1 hβ0 hβ1 K hF
    exact theorem_6_14_furstenberg_size hk hkn hγ0 hγ1 hβ0 hβ1 hF
  · intro k n M hk hkn γ β hγ0 hM K hF
    exact theorem_6_14_furstenberg_size_rat hk hkn hγ0 hM hF
  · intro k n hk hkn γ β hγ0 hγ1 hβ0 hβ1 K hsmall
    exact theorem_6_14_contrapositive_many_unrich hk hkn hγ0 hγ1 hβ0 hβ1 hsmall
  · intro n S A A' τ hle hbal
    exact isTauShiftBalanced_mono hle hbal

/-- Two-sided Kakeya and `Lemma 4.1` specialization bundle over any finite field `F`:
`Lemma 4.1` (`k = 2` Furstenberg), `k = 1` Furstenberg with factor `2^(-n)`, sharp DKSS
1-dimensional Kakeya bound `(q^2 / (2q - 1))^n >= (q / 2)^n`, and `k`-plane Kakeya bound. -/
theorem dd24_two_sided_kakeya_and_lemma_4_1_bundle (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    (∀ {n : ℕ}, 2 ≤ n → ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ {K : Finset (Fin n → F)}, IsGammaFurstenbergSet K 2 γ β →
        β * γ ^ n * (Fintype.card F : ℝ) ^ n *
          (1 + 1 / (Fintype.card F : ℝ))⁻¹ ^ n ≤ (K.card : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ {K : Finset (Fin n → F)}, IsGammaFurstenbergSet K 1 γ β →
        β * γ ^ n * (Fintype.card F : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n ≤ (K.card : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K 1 →
      ((Fintype.card F : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) - 1)) ^ n ≤ (K.card : ℝ) ∧
        ((Fintype.card F : ℝ) / 2) ^ n ≤ (K.card : ℝ)) ∧
    (∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K k →
      (Fintype.card F : ℝ) ^ n *
        (1 + 1 / (Fintype.card F : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn γ β hγ0 hγ1 hβ0 hβ1 K hF
    exact lemma_4_1_furstenberg_k2 hn hγ0 hγ1 hβ0 hβ1 hF
  · intro n hn γ β hγ0 hγ1 hβ0 hβ1 K hF
    exact corollary_k1_furstenberg_bound hn hγ0 hγ1 hβ0 hβ1 hF
  · intro n hn K hK
    exact corollary_kakeya_dkss_bound hn hK
  · intro k n hk hkn K hK
    exact corollary_k_plane_kakeya_bound hk hkn hK

/-- Rotation amplification and `F_2` extension-rotation bundle: `GL_n(F)` random rotation
amplification of `(k, M, beta)`-Furstenberg sets to density `1 - (1 - beta)^w`, together with
`F_2 -> GaloisField 2 ell` extension rotation for `F_2^(n' * ell)`. -/
theorem dd24_rotation_and_f2_extension_bundle :
    (∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
      {k n M w : ℕ}, k ≤ n → ∀ {β : ℝ} {K : Finset (Fin n → F)},
        IsFurstenbergSet K k M β →
        ∃ Ms : Fin w → Matrix.GeneralLinearGroup (Fin n) F,
          let K' : Finset (Fin n → F) :=
            Finset.univ.biUnion (fun t : Fin w => K.image (Ms t).1.mulVec)
          K'.card ≤ w * K.card ∧ IsFurstenbergSet K' k M (1 - (1 - β) ^ w)) ∧
    (∀ {ℓ k n' : ℕ}, 1 ≤ ℓ → 1 ≤ k → k ≤ n' →
      ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
        ∀ {K : Finset (Fin (n' * ℓ) → ZMod 2)},
          IsGammaFurstenbergSet K (k * ℓ) γ β →
          β * γ ^ n' * (2 : ℝ) ^ (n' * ℓ) *
            (1 + 1 / (2 : ℝ) ^ (ℓ * (k - 1)))⁻¹ ^ n' ≤ (K.card : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro F _ _ _ k n M w hkn β K hF
    exact gl_rotation_amplification_furstenberg hkn hF
  · intro ℓ k n' hℓ hk hkn' γ β hγ0 hγ1 hβ0 hβ1 K hF
    exact f2_extension_rotation_furstenberg hℓ hk hkn' hγ0 hγ1 hβ0 hβ1 hF

/-! ## Section 2: Characteristic-Diversity Witnesses & Quantitative Comparisons -/

/-- Characteristic-2 witness (`F = ZMod 2`, `q = 2`): concrete specialization of `Theorem 6.14`
over `F_2^n`. -/
theorem theorem_6_14_witness_char2 {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin n → ZMod 2)} (hF : IsGammaFurstenbergSet K k γ β) :
    β * γ ^ n * (2 : ℝ) ^ n * (1 + 1 / (2 : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ) := by
  have h := theorem_6_14_furstenberg_size (F := ZMod 2) hk hkn hγ0 hγ1 hβ0 hβ1 hF
  have hq : (Fintype.card (ZMod 2) : ℝ) = 2 := by
    rw [ZMod.card]; norm_num
  simpa [hq] using h

/-- Characteristic-3 witness (`F = ZMod 3`, `q = 3`): concrete specialization of `Theorem 6.14`
over `F_3^n`. -/
theorem theorem_6_14_witness_char3 {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin n → ZMod 3)} (hF : IsGammaFurstenbergSet K k γ β) :
    β * γ ^ n * (3 : ℝ) ^ n * (1 + 1 / (3 : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ) := by
  have h := theorem_6_14_furstenberg_size (F := ZMod 3) hk hkn hγ0 hγ1 hβ0 hβ1 hF
  have hq : (Fintype.card (ZMod 3) : ℝ) = 3 := by
    rw [ZMod.card]; norm_num
  simpa [hq] using h

-- Primality fact `Fact (Nat.Prime 5)` providing `Field (ZMod 5)` for characteristic-5 witnesses.
scoped instance fact_prime_five : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m hm1 hm2 ⟨k, hk⟩ => by
    have hm : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm with rfl | rfl | rfl <;> omega⟩⟩

/-- Characteristic-5 witness (`F = ZMod 5`, `q = 5`): concrete specialization of `Theorem 6.14`
over `F_5^n`. -/
theorem theorem_6_14_witness_char5 {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {K : Finset (Fin n → ZMod 5)} (hF : IsGammaFurstenbergSet K k γ β) :
    β * γ ^ n * (5 : ℝ) ^ n * (1 + 1 / (5 : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ) := by
  have h := theorem_6_14_furstenberg_size (F := ZMod 5) hk hkn hγ0 hγ1 hβ0 hβ1 hF
  have hq : (Fintype.card (ZMod 5) : ℝ) = 5 := by
    rw [ZMod.card]; norm_num
  simpa [hq] using h

/-- Concrete `Lemma 4.1` (`k = 2`) witnesses across characteristics `2, 3, 5`, simplifying
`q^n * (1 + 1 / q)^(-n)` to `(4 / 3)^n`, `(9 / 4)^n`, and `(25 / 6)^n` respectively. -/
theorem lemma_4_1_witness_char2_char3_char5 {n : ℕ} (hn : 2 ≤ n) {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ K : Finset (Fin n → ZMod 2), IsGammaFurstenbergSet K 2 γ β →
      β * γ ^ n * ((4 : ℝ) / 3) ^ n ≤ (K.card : ℝ)) ∧
    (∀ K : Finset (Fin n → ZMod 3), IsGammaFurstenbergSet K 2 γ β →
      β * γ ^ n * ((9 : ℝ) / 4) ^ n ≤ (K.card : ℝ)) ∧
    (∀ K : Finset (Fin n → ZMod 5), IsGammaFurstenbergSet K 2 γ β →
      β * γ ^ n * ((25 : ℝ) / 6) ^ n ≤ (K.card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K hF
    have h := lemma_4_1_furstenberg_k2 (F := ZMod 2) hn hγ0 hγ1 hβ0 hβ1 hF
    have hq : (Fintype.card (ZMod 2) : ℝ) = 2 := by rw [ZMod.card]; norm_num
    rw [hq] at h
    have hEq : β * γ ^ n * ((4 : ℝ) / 3) ^ n =
        β * γ ^ n * (2 : ℝ) ^ n * (1 + 1 / (2 : ℝ))⁻¹ ^ n := by
      have hbase : (4 : ℝ) / 3 = (2 : ℝ) * (1 + 1 / (2 : ℝ))⁻¹ := by norm_num
      rw [hbase, mul_pow]; ring
    rwa [hEq]
  · intro K hF
    have h := lemma_4_1_furstenberg_k2 (F := ZMod 3) hn hγ0 hγ1 hβ0 hβ1 hF
    have hq : (Fintype.card (ZMod 3) : ℝ) = 3 := by rw [ZMod.card]; norm_num
    rw [hq] at h
    have hEq : β * γ ^ n * ((9 : ℝ) / 4) ^ n =
        β * γ ^ n * (3 : ℝ) ^ n * (1 + 1 / (3 : ℝ))⁻¹ ^ n := by
      have hbase : (9 : ℝ) / 4 = (3 : ℝ) * (1 + 1 / (3 : ℝ))⁻¹ := by norm_num
      rw [hbase, mul_pow]; ring
    rwa [hEq]
  · intro K hF
    have h := lemma_4_1_furstenberg_k2 (F := ZMod 5) hn hγ0 hγ1 hβ0 hβ1 hF
    have hq : (Fintype.card (ZMod 5) : ℝ) = 5 := by rw [ZMod.card]; norm_num
    rw [hq] at h
    have hEq : β * γ ^ n * ((25 : ℝ) / 6) ^ n =
        β * γ ^ n * (5 : ℝ) ^ n * (1 + 1 / (5 : ℝ))⁻¹ ^ n := by
      have hbase : (25 : ℝ) / 6 = (5 : ℝ) * (1 + 1 / (5 : ℝ))⁻¹ := by norm_num
      rw [hbase, mul_pow]; ring
    rwa [hEq]

/-- Concrete witness showing that `F_2 -> GaloisField 2 2` (`F_4`) extension rotation strictly
improves direct `F_2` `Theorem 6.14`: for any `(4, (1 / 2) * 2^4, 1)`-Furstenberg set
`K <= F_2^4` (`k = 2, ell = 2, n' = 2`), direct `Theorem 6.14` over `F_2` gives
`|K| >= 4096 / 6561` (`< 1`), whereas extension rotation over `F_4` yields `|K| >= 64 / 25`
(`> 2.5`), a more than 4x improvement (`4096 / 6561 < 64 / 25`). -/
theorem f2_extension_rotation_strictly_improves_direct
    (K : Finset (Fin (2 * 2) → ZMod 2))
    (hF : IsGammaFurstenbergSet K (2 * 2) (1 / 2 : ℝ) 1) :
    (4096 : ℝ) / 6561 ≤ (K.card : ℝ) ∧
    (64 : ℝ) / 25 ≤ (K.card : ℝ) ∧
    (4096 : ℝ) / 6561 < (64 : ℝ) / 25 := by
  have hdirect :=
    theorem_6_14_witness_char2 (k := 2 * 2) (n := 2 * 2) (by decide) le_rfl
      (by norm_num) (by norm_num) (by norm_num) le_rfl hF
  have hext :=
    f2_extension_rotation_furstenberg (ℓ := 2) (k := 2) (n' := 2)
      (by decide) (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl hF
  refine ⟨?_, ?_, by norm_num⟩
  · have heq : (4096 : ℝ) / 6561 =
        (1 : ℝ) * (1 / 2 : ℝ) ^ (2 * 2) * (2 : ℝ) ^ (2 * 2) *
          (1 + 1 / (2 : ℝ) ^ (2 * 2 - 1))⁻¹ ^ (2 * 2) := by
      norm_num
    rwa [heq]
  · have heq : (64 : ℝ) / 25 =
        (1 : ℝ) * (1 / 2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * 2) *
          (1 + 1 / (2 : ℝ) ^ (2 * (2 - 1)))⁻¹ ^ 2 := by
      norm_num
    rwa [heq]

/-- Quantitative factor comparisons:
1. For all `n >= 1`, the `k = 1` Furstenberg factor `2^(-n)` from `corollary_k1_furstenberg_bound`
   strictly beats the prior `k = 1` factor `(2^n * 2 * n)^(-1)`.
2. For all `n >= 1`, `k >= 2`, and `q >= 2`, the `k`-flat Furstenberg factor
   `(1 + 1 / q^(k - 1))^(-n)` strictly exceeds the `k = 1` factor `2^(-n)`. -/
theorem theorem_6_14_factor_comparisons {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ n * (2 * (n : ℝ)))⁻¹ < (2 : ℝ)⁻¹ ^ n ∧
    ∀ {k q : ℕ}, 2 ≤ k → 2 ≤ q →
      (2 : ℝ)⁻¹ ^ n < (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ ^ n := by
  constructor
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hgt : (2 : ℝ) ^ n < (2 : ℝ) ^ n * (2 * (n : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    rw [inv_pow]
    exact inv_strictAnti₀ h2n_pos hgt
  · intro k q hk hq
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqk1_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ (k - 1) := by
      have h1 : 1 ≤ k - 1 := by omega
      calc
        (2 : ℝ) ≤ (q : ℝ) := hq_ge2
        _ = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by linarith) h1
    have hdiv_lt : 1 / (q : ℝ) ^ (k - 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hbase : (2 : ℝ)⁻¹ < (1 + 1 / (q : ℝ) ^ (k - 1))⁻¹ := by
      refine inv_strictAnti₀ (by linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (q : ℝ) ^ (k - 1))]) ?_
      linarith
    have hn_ne : n ≠ 0 := by omega
    exact pow_lt_pow_left₀ hbase (by norm_num) hn_ne

/-! ## Section 3: Audited Errata Regression Suite -/

/-- Erratum regression 1 (small-`gamma * q` boundary of Claim 6.13):
1. At `q = 2, k = 2, gamma = 1/4, ell = 4` (`t = 1/2, m = 14, d = 7`), the unguarded inequality
   `d + wt(j) * (t - 1) >= m * t` actually holds at `wt(j) = 0` (`7 >= 7`), showing why the
   manuscript's proof of Claim 6.13 fails when `0 < gamma * q < 1`.
2. In the repaired `M >= q^(k - 1)` regime (`ell = q^(k - 1) * L`), the inequality is refuted for
   every `w < M * L`.
3. `theorem_6_14_furstenberg_size` remains unconditionally true across both `0 <= gamma * q < 1`
   (trivial `|K| >= 1`) and `1 <= gamma * q` (repaired Claim 6.13). -/
theorem erratum_claim_6_13_small_gamma_q_regression :
    (let q : ℚ := 2
      let γ : ℚ := 1 / 4
      let ℓ : ℚ := 4
      let t : ℚ := γ * q
      let m : ℚ := (q ^ 2 + t - 1) * ℓ
      let d : ℚ := q ^ 2 * t * ℓ - 1
      t = 1 / 2 ∧ m = 14 ∧ d = 7 ∧ d + (0 : ℚ) * (t - 1) ≥ m * t) ∧
    (∀ {q k M L w : ℕ}, 1 ≤ q → 1 ≤ k → q ^ (k - 1) ≤ M → 1 ≤ L → w < M * L →
      ¬ (((q ^ (2 * k - 1) + M - q ^ (k - 1)) * L - w) * M ≤
          (q ^ k * M * L - 1 - w) * q ^ (k - 1))) := by
  refine ⟨erratum_small_gamma_q_claim_6_13_counterexample, ?_⟩
  intro q k M L w hq hk hM hL hw
  exact claim_6_13_repaired_ineq hq hk hM hL hw

/-- Erratum regression 2 (published sign typo in Claim 6.13):
the printed inequality `q^2 * t * ell - 1 + (t - 1) * t * ell > q^2 * t * ell + (t - 1) * t * ell`
is identically false (`-1 > 0`), while the repaired `<` inequality holds for all `q, t, ell : Rat`. -/
theorem erratum_claim_6_13_sign_typo_regression (q t ℓ : ℚ) :
    ¬ (q ^ 2 * t * ℓ - 1 + (t - 1) * t * ℓ > q ^ 2 * t * ℓ + (t - 1) * t * ℓ) ∧
      q ^ 2 * t * ℓ - 1 + (t - 1) * t * ℓ < q ^ 2 * t * ℓ + (t - 1) * t * ℓ :=
  erratum_claim_6_13_sign_typo_refuted q t ℓ

/-- Erratum regression 3 (p. 24 `W_{d,n}` vs `M_{d,n}` typo and `n = 0` boundary of Lemma 6.8):
1. The column index set `W_{d,n}` (`monomSet n d`, all monomials of degree `<= d`) has cardinality
   `choose(d + n, n)` (not the homogeneous set `M_{d,n}` printed on p. 24).
2. `lemma_6_8_evalMat_VSet_fRank` holds even at `n = 0` (`fRank = 1 = choose (d + 0) 0`), where
   an unguarded `d * q^(2*(n-1)) >= m * q^(2*n)` expression would underflow `n - 1`. -/
theorem erratum_lemma_6_8_w_dn_and_n_zero_regression
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (∀ n d : ℕ, (monomSet n d).card = Nat.choose (d + n) n) ∧
    (∀ {k m d : ℕ}, d < m * (Fintype.card F) ^ k →
      fRank F (evalMat m (VSet F k 0) (monomSet 0 d)) = 1) := by
  refine ⟨fun n d => card_monomSet n d, ?_⟩
  intro k m d hd
  have h := lemma_6_8_evalMat_VSet_fRank (F := F) (k := k) (n := 0) (m := m) (d := d) hd
  simpa using h

/-- Erratum regression 4 (`Claim 6.11` uses `Lemma 6.4` multiplicity composition, not `Lemma 6.2`):
exports the `GL_n(F)` rank-invariance theorem (`claim_6_11_evalMat_gl_action_fRank`) alongside the
polynomial-composition vanishing lemma (`lemma_6_4_vanishesToOrder_comp`) that proves it. -/
theorem erratum_claim_6_11_lemma_6_4_invariance_regression
    (F : Type*) [Field F] [DecidableEq F] :
    (∀ {n k m : ℕ} (f : MvPolynomial (Fin n) F) (H : Fin n → MvPolynomial (Fin k) F)
        (a : Fin k → F),
      vanishesToOrder f (fun i => MvPolynomial.eval a (H i)) m →
        vanishesToOrder (MvPolynomial.aeval H f) a m) ∧
    (∀ {k n m d : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F)
        (S : Finset (Fin n → MvPolynomial (Fin k) F)),
      fRank F (evalMat m (S.image (glActVec M)) (monomSet n d)) =
        fRank F (evalMat m S (monomSet n d))) := by
  refine ⟨?_, ?_⟩
  · intro n k m f H a hv
    exact lemma_6_4_vanishesToOrder_comp f H a hv
  · intro k n m d M S
    exact claim_6_11_evalMat_gl_action_fRank M S

/-! ## Section 4: Master Atlas Entry Point -/

/-- Master Dhar-Dvir Two-Sided Kakeya & Generalized Furstenberg Atlas entry point:
packages the full Section 6.1-6.3 polynomial-method multiplicity stack over any finite field `F`,
`GL_n(F)` rotation amplification, `F_2 -> GaloisField 2 ell` extension rotation, and all audited
errata regressions behind a single zero-direct-Mathlib-import theorem. -/
theorem dd24_two_sided_furstenberg_atlas (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ {K : Finset (Fin n → F)}, IsGammaFurstenbergSet K k γ β →
        β * γ ^ n * (Fintype.card F : ℝ) ^ n *
          (1 + 1 / (Fintype.card F : ℝ) ^ (k - 1))⁻¹ ^ n ≤ (K.card : ℝ)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ {K : Finset (Fin n → F)}, IsGammaFurstenbergSet K 2 γ β →
        β * γ ^ n * (Fintype.card F : ℝ) ^ n *
          (1 + 1 / (Fintype.card F : ℝ))⁻¹ ^ n ≤ (K.card : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K 1 →
      ((Fintype.card F : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) - 1)) ^ n ≤ (K.card : ℝ) ∧
        ((Fintype.card F : ℝ) / 2) ^ n ≤ (K.card : ℝ)) ∧
    (∀ {ℓ k n' : ℕ}, 1 ≤ ℓ → 1 ≤ k → k ≤ n' →
      ∀ {γ β : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β → β ≤ 1 →
        ∀ {K : Finset (Fin (n' * ℓ) → ZMod 2)},
          IsGammaFurstenbergSet K (k * ℓ) γ β →
          β * γ ^ n' * (2 : ℝ) ^ (n' * ℓ) *
            (1 + 1 / (2 : ℝ) ^ (ℓ * (k - 1)))⁻¹ ^ n' ≤ (K.card : ℝ)) ∧
    (∀ {q k M L w : ℕ}, 1 ≤ q → 1 ≤ k → q ^ (k - 1) ≤ M → 1 ≤ L → w < M * L →
      ¬ (((q ^ (2 * k - 1) + M - q ^ (k - 1)) * L - w) * M ≤
          (q ^ k * M * L - 1 - w) * q ^ (k - 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k n hk hkn γ β hγ0 hγ1 hβ0 hβ1 K hF
    exact theorem_6_14_furstenberg_size hk hkn hγ0 hγ1 hβ0 hβ1 hF
  · intro n hn γ β hγ0 hγ1 hβ0 hβ1 K hF
    exact lemma_4_1_furstenberg_k2 hn hγ0 hγ1 hβ0 hβ1 hF
  · intro n hn K hK
    exact corollary_kakeya_dkss_bound hn hK
  · intro ℓ k n' hℓ hk hkn' γ β hγ0 hγ1 hβ0 hβ1 K hF
    exact f2_extension_rotation_furstenberg hℓ hk hkn' hγ0 hγ1 hβ0 hβ1 hF
  · intro q k M L w hq hk hM hL hw
    exact claim_6_13_repaired_ineq hq hk hM hL hw

end PNP.DD24TwoSidedFurstenbergAtlas
