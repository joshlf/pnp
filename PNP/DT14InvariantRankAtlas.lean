/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Shafiei12ApolarIdealCore
import PNP.Shafiei12ApolarPfaffHaf
import PNP.LandsbergExactMatMulRankCore
import PNP.HK71BilinearTensorRankCore
import PNP.DT14ApolarColonExactCore
import PNP.DT14InvariantWaringCactusTheorem
import PNP.DT14PfaffSymDetCore
import PNP.DT14SymDetBasisCore
import PNP.DT14DetPfaffSymDetBounds
import PNP.DT14DetPfaffSymDetMatMulBounds

/-!
# Derksen–Teitler (2015) Invariant-Form Rank Lower Bound Atlas

This atlas module imports zero Mathlib modules directly and consolidates the complete Lean 4
formalization of Harm Derksen and Zach Teitler, *Lower bound for ranks of invariant forms*
(*Journal of Pure and Applied Algebra* **219**(12):5429–5441, 2015,
`https://doi.org/10.1016/j.jpaa.2015.05.025`, `https://arxiv.org/abs/1409.0061`), anchored to
existing algebraic-complexity foundations in `PNP` (`Shafiei12ApolarIdealCore`,
`Shafiei12ApolarPfaffHaf`, `LandsbergExactMatMulRankCore`, and `HK71BilinearTensorRankCore`).

## Main Contents

1. **Section 1 — Apolarity & Graded Colon Exactness Bundle (`Section 2` of Derksen–Teitler):**
   - Graded colon-ideal short exact sequence (`Lemma 2.3`), apolar ideal of a derivative image
     (`Lemma 2.4`), exact quotient-length drop (`Lemma 2.5`), telescoping linear quotient-length
     bound, Ranestad–Schreyer bound (`Remark 3.2`), Sylvester lower bound, and the rank chain
     `cr ≤ sr ≤ r`.
2. **Section 2 — General & Invariant Rank Lower Bounds (`Sections 1 & 3`):**
   - `Theorem 3.1` (general linear derivative bound), `Theorem 3.3` (invariant linear-series
     rank lower bound via pure-algebra Artinian localization and polynomial avoidance),
     `Remark 3.4` (irreducible representation criterion), `Corollary 3.5` (semi-invariant forms),
     `Theorem 1.1` (introductory single-form bound), and `Corollary 3.6` (leading-term bound).
3. **Section 3 — Section 4 Applications (`Examples 4.1–4.5`):**
   - `Example 4.1`: generic `n × n` determinant `det_n` (`≥ C(2n, n) - C(2n - 2, n - 1)`).
   - `Example 4.2`: generic `2n × 2n` skew-symmetric Pfaffian `pf_n` (`≥ 3 * 2^(2n - 3)` for
     `n ≥ 2`).
   - `Example 4.3`: generic `n × n` symmetric determinant `sdet_n` (`≥ C_{n + 1} - C_n`) with
     complete self-contained Narayana–Catalan apolar Hilbert function `N(n + 1, t + 1)` and
     total dimension `C_{n + 1}`.
   - `Example 4.4`: rectangular `d`-minors `W_d` (`≥ ∑_{t ≤ d} C(m, t) C(n, t) -
     ∑_{t ≤ d - 1} C(m - 1, t) C(n - 1, t)`) and maximal minors (`C(m + n, m) - C(m + n - 2, m - 1)`).
   - `Example 4.5`: matrix multiplication `T_{p,q,r}` (`pq + qr + pr - p - r + 1 ≤ cr ≤ sr ≤ r ≤
     2 * bilinearRank (matMulTensor K p q r)` and square `3 n^2 - 2 n + 1`).
4. **Section 4 — Tables 1–3, Boundary & Counterexample Witnesses, and Packaged Export:**
   - Verified entries of Tables 1–3 (`n = 2..8`), exact degree and asymptotic `3/2` ratio of
     `det_n`, `n = 1` Pfaffian boundary refutation (`pf_1 = 1 < 3/2`), last-pair deletion indices
     `(2n - 2, 2n - 1)`, Narayana index shift `N(n + 1, t + 1)`, apolar quadrics of `sdet_3`,
     characteristic-2 collapse over `ZMod 2` (`dim Diff(sdet_2) = 4 < 5 = C_3`), non-symmetric
     Plücker failure (`dim Diff_1(det_2) = 4 > 3 = N(3, 2)`), and the unified
     `DT14InvariantRankPackage` structure.
-/

namespace PNP.DT14InvariantRankAtlas

open scoped BigOperators
open PNP.CaiChenLiCharNe2HessianCore
open PNP.Shafiei12ApolarIdealCore
open PNP.Shafiei12ApolarPfaffHaf
open PNP.LandsbergExactMatMulRankCore
open PNP.HK71BilinearTensorRankCore
open PNP.DT14ApolarColonExactCore
open PNP.DT14InvariantWaringCactusTheorem
open PNP.DT14PfaffSymDetCore
open PNP.DT14SymDetBasisCore
open PNP.DT14DetPfaffSymDetBounds
open PNP.DT14DetPfaffSymDetMatMulBounds

/-! ## Section 1: Apolarity & Graded Colon Exactness Bundle (Section 2) -/

/-- Bundled Section 2 apolarity and colon-exactness theorems: Lemmas 2.3–2.5, telescoping linear
quotient length, algebraic Ranestad–Schreyer bound (`Remark 3.2`), rank inequality chain
`cr(W) ≤ sr(W) ≤ r(W)`, and Sylvester lower bound. -/
theorem dt14_section2_apolar_colon_bundle :
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K]
      (I : Ideal (MvPolynomial σ K)), IsHomogIdeal I →
      ∀ (e : ℕ) (Θ : MvPolynomial σ K) (hΘ : Θ.IsHomogeneous e) (t : ℕ),
        (∀ het : e ≤ t,
          Function.Injective (colonMulMap K I het hΘ) ∧
          Function.Surjective (addSpanProjMap K I Θ t) ∧
          LinearMap.range (colonMulMap K I het hΘ) = LinearMap.ker (addSpanProjMap K I Θ t) ∧
          Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) +
            Module.finrank K (homogQuot K (colonIdeal I Θ) (t - e)) =
              Module.finrank K (homogQuot K I t)) ∧
        (t < e →
          Function.Bijective (addSpanProjMap K I Θ t) ∧
          Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) =
            Module.finrank K (homogQuot K I t))) ∧
    (∀ (σ K : Type) [Field K] (W : Submodule K (MvPolynomial σ K)) (Θ : MvPolynomial σ K),
      diffApolarIdeal (diffImage K Θ W) = colonIdeal (diffApolarIdeal W) Θ) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d e : ℕ) (W : Submodule K (MvPolynomial σ K)),
      W ≤ MvPolynomial.homogeneousSubmodule σ K d →
      ∀ (Θ : MvPolynomial σ K), Θ.IsHomogeneous e → e ≤ d →
        Module.finrank K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {Θ})) =
          Module.finrank K (diffSpaceTotal K W) -
            Module.finrank K (diffSpaceTotal K (diffImage K Θ W))) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K]
      (I : Ideal (MvPolynomial σ K)), IsHomogIdeal I →
      ∀ (L : MvPolynomial σ K), L.IsHomogeneous 1 → IsNonZeroDivisorOnQuot I L →
      ∀ d : ℕ,
        ∑ t ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {L}) t) =
          Module.finrank K (homogQuot K I d)) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d δ : ℕ) (W : Submodule K (MvPolynomial σ K)),
      W ≤ MvPolynomial.homogeneousSubmodule σ K d →
      ∀ (I : Ideal (MvPolynomial σ K)), IsHomogIdeal I → I ≤ diffApolarIdeal W →
      ∀ (Θ : MvPolynomial σ K), Θ.IsHomogeneous δ → Θ ∈ diffApolarIdeal W →
      IsNonZeroDivisorOnQuot I Θ →
      ∀ r : ℕ, (∀ t : ℕ, Module.finrank K (homogQuot K I t) ≤ r) →
        Module.finrank K (diffSpaceTotal K W) ≤ δ * r) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (W : Submodule K (MvPolynomial σ K))
      (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d),
      cactusRank hd hW ≤ smoothableRank hd hW ∧
      smoothableRank hd hW ≤ waringRank hW ∧
      (∀ t : ℕ, Module.finrank K (diffDegSpace K W t) ≤ cactusRank hd hW)) :=
  ⟨fun _ K _ _ _ _ hI _ _ hΘ t => lemma2_3_graded_colon_ses K hI hΘ t,
   fun _ K _ W Θ => lemma2_4_apolarIdeal_diffImage K W Θ,
   fun _ K _ _ _ _ _ _ _ hW _ hΘ hed => lemma2_5_apolar_length_eq_sub K hW hΘ hed,
   fun _ K _ _ _ _ hI _ hL hnzd d => telescoping_linear_quotient_length K hI hL hnzd d,
   fun _ K _ _ _ _ _ _ _ hW _ hI hIW _ hΘ hΘW hnzd _ hbound =>
     ranestad_schreyer_of_apolar_nzd K hW hI hIW hΘ hΘW hnzd hbound,
   fun _ _ _ _ _ _ _ hd _ hW =>
     ⟨(cactusRank_le_smoothableRank_le_waringRank hd hW).1,
      (cactusRank_le_smoothableRank_le_waringRank hd hW).2,
      fun t => sylvester_cactusRank_lower_bound hd hW t⟩⟩

/-! ## Section 2: General & Invariant Rank Lower Bounds (Sections 1 & 3) -/

/-- Bundled Section 1 and Section 3 core theorems: Theorem 3.1 (general derivative), Theorem 3.3
(invariant linear series), Remark 3.4 (irreducible representations), Corollary 3.5 (semi-invariant
forms), Theorem 1.1 (introductory single-form bound), and Corollary 3.6 (leading-term bound). -/
theorem dt14_section3_invariant_rank_bundle :
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (W : Submodule K (MvPolynomial σ K))
      (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d),
      ∃ P : MvPolynomial σ K, P ≠ 0 ∧
        ∀ t : σ → K, MvPolynomial.eval t P ≠ 0 →
          Module.finrank K (diffSpaceTotal K W) -
              Module.finrank K (diffSpaceTotal K (diffImage K (linForm t) W)) ≤
            cactusRank hd hW ∧
          cactusRank hd hW ≤ smoothableRank hd hW ∧
          smoothableRank hd hW ≤ waringRank hW) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (W : Submodule K (MvPolynomial σ K))
      (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
      (Q : MvPolynomial τ K), Q ≠ 0 →
      ∀ (φ φInv : (τ → K) → Matrix σ σ K),
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
          ∀ f ∈ W, actForm (φ t) f ∈ W ∧ actForm (φInv t) f ∈ W) →
        ∀ (D : MvPolynomial σ K), D.IsHomogeneous 1 →
        ∀ (c : σ → MvPolynomial τ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
            actDual (φInv t) D = linForm (fun i => MvPolynomial.eval t (c i))) →
          Submodule.span K
            { L : MvPolynomial.homogeneousSubmodule σ K 1 |
              ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
          Module.finrank K (diffSpaceTotal K W) -
              Module.finrank K (diffSpaceTotal K (diffImage K D W)) ≤
            cactusRank hd hW ∧
          cactusRank hd hW ≤ smoothableRank hd hW ∧
          smoothableRank hd hW ≤ waringRank hW) ∧
    (∀ (V K : Type) [Field K] [AddCommGroup V] [Module K V]
      (G : Set (V →ₗ[K] V)), LinearMap.id ∈ G →
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁.comp g₂ ∈ G) →
      (∀ U : Submodule K V, (∀ g ∈ G, U.map g ≤ U) → U = ⊥ ∨ U = ⊤) →
      ∀ v : V, v ≠ 0 → Submodule.span K { w : V | ∃ g ∈ G, w = g v } = ⊤) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (F : MvPolynomial σ K) (hF : F.IsHomogeneous d)
      (Q : MvPolynomial τ K), Q ≠ 0 →
      ∀ (φ φInv : (τ → K) → Matrix σ σ K),
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
        IsSemiInvariantUnder Q φ φInv F →
        ∀ (D : MvPolynomial σ K), D.IsHomogeneous 1 →
        ∀ (c : σ → MvPolynomial τ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
            actDual (φInv t) D = linForm (fun i => MvPolynomial.eval t (c i))) →
          Submodule.span K
            { L : MvPolynomial.homogeneousSubmodule σ K 1 |
              ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
          Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) -
              Module.finrank K
                (diffSpaceTotal K
                  (Submodule.span K ({diffAction D F} : Set (MvPolynomial σ K)))) ≤
            cactusRankForm hd hF ∧
          cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
          smoothableRankForm hd hF ≤ waringRankForm hF) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) (i₀ : σ)
      (Q : MvPolynomial τ K), Q ≠ 0 →
      ∀ (φ φInv : (τ → K) → Matrix σ σ K),
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
          actForm (φ t) F = F ∧ actForm (φInv t) F = F) →
        ∀ (c : σ → MvPolynomial τ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
            actDual (φInv t) (MvPolynomial.X i₀) = linForm (fun i => MvPolynomial.eval t (c i))) →
          Submodule.span K
            { L : MvPolynomial.homogeneousSubmodule σ K 1 |
              ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
          Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) -
              Module.finrank K
                (diffSpaceTotal K
                  (Submodule.span K ({MvPolynomial.pderiv i₀ F} : Set (MvPolynomial σ K)))) ≤
            cactusRankForm hd hF ∧
          cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
          smoothableRankForm hd hF ≤ waringRankForm hF) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d k : ℕ) (hd : 1 ≤ d), k ≤ d →
      ∀ (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) (i₀ : σ),
        diffAction (MvPolynomial.X i₀ ^ (k + 1)) F = 0 →
        ∀ (Q : MvPolynomial τ K), Q ≠ 0 →
        ∀ (φ φInv : (τ → K) → Matrix σ σ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
          IsSemiInvariantUnder Q φ φInv F →
          ∀ (c : σ → MvPolynomial τ K),
            (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
              actDual (φInv t) (MvPolynomial.X i₀) =
                linForm (fun i => MvPolynomial.eval t (c i))) →
            Submodule.span K
              { L : MvPolynomial.homogeneousSubmodule σ K 1 |
                ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                  L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
            let Fk : MvPolynomial σ K :=
              ((k.factorial : K))⁻¹ • diffAction (MvPolynomial.X i₀ ^ k) F
            Module.finrank K
                (diffSpaceTotal K (Submodule.span K ({Fk} : Set (MvPolynomial σ K)))) ≤
              cactusRankForm hd hF ∧
            cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
            smoothableRankForm hd hF ≤ waringRankForm hF) :=
  ⟨fun _ _ _ _ _ _ _ hd _ hW => theorem3_1_general_derivative hd hW,
   fun _ _ _ _ _ _ _ _ _ hd _ hW _ hQ φ φInv hInv1 hInv2 hWinv _ hD c hOrbit hSpan =>
     theorem3_3_invariant_rank_bound hd hW hQ φ φInv hInv1 hInv2 hWinv hD c hOrbit hSpan,
   fun _ _ _ _ _ G hId hMul hirred _ hv => remark3_4_irreducible_rep G hId hMul hirred hv,
   fun _ _ _ _ _ _ _ _ _ hd _ hF _ hQ φ φInv hInv1 hInv2 hSemi _ hD c hOrbit hSpan =>
     corollary3_5_semi_invariant hd hF hQ φ φInv hInv1 hInv2 hSemi hD c hOrbit hSpan,
   fun _ _ _ _ _ _ _ _ _ hd _ hF i₀ _ hQ φ φInv hInv1 hInv2 hInv c hOrbit hSpan =>
     theorem1_1_irreducible_single_form hd hF i₀ hQ φ φInv hInv1 hInv2 hInv c hOrbit hSpan,
   fun _ _ _ _ _ _ _ _ _ _ hd hkd _ hF i₀ hdeg _ hQ φ φInv hInv1 hInv2 hSemi c hOrbit hSpan =>
     corollary3_6_leading_term_bound hd hkd hF i₀ hdeg hQ φ φInv hInv1 hInv2 hSemi c hOrbit hSpan⟩

/-! ## Section 3: Section 4 Applications Bundle (Examples 4.1–4.5) -/

/-- Bundled Section 4 applications (Examples 4.1–4.5) over any characteristic-zero field `K`:
1. `det_n` (`1 ≤ n`): `C(2n, n) - C(2n - 2, n - 1) ≤ cr ≤ sr ≤ r`.
2. `pf_n` (`2 ≤ n`): `3 * 2^(2n - 3) ≤ cr ≤ sr ≤ r`.
3. `sdet_n` (`1 ≤ n`): `dim Diff_t = N(n + 1, t + 1)`, `dim Diff = C_{n + 1}`, and
   `C_{n + 1} - C_n ≤ cr ≤ sr ≤ r`.
4. Rectangular `d`-minors (`1 ≤ d ≤ m ≤ n`) and maximal minors (`d = m ≤ n`):
   `∑_{t ≤ d} C(m, t) C(n, t) - ∑_{t ≤ d - 1} C(m - 1, t) C(n - 1, t) ≤ cr ≤ sr ≤ r` and
   `C(m + n, m) - C(m + n - 2, m - 1) ≤ cr ≤ sr ≤ r`.
5. Matrix multiplication (`1 ≤ p, q, r`): `r(W) ≤ 2 * R(T) ≤ 2 * r(W)`,
   `pq + qr + pr - p - r + 1 ≤ cr(W) ≤ sr(W) ≤ r(W) ≤ 2 * R(T_{p,q,r})`, and square
   `3 * n^2 - 2 * n + 1 ≤ 2 * R(T_{n,n,n})`. -/
theorem dt14_section4_examples_bundle (K : Type*) [Field K] [CharZero K] :
    (∀ {n : ℕ} (hn : 1 ≤ n),
      (2 * n).choose n - (2 * n - 2).choose (n - 1) ≤
          cactusRankForm hn (detPoly_isHomogeneous K n) ∧
        cactusRankForm hn (detPoly_isHomogeneous K n) ≤
          smoothableRankForm hn (detPoly_isHomogeneous K n) ∧
        smoothableRankForm hn (detPoly_isHomogeneous K n) ≤
          waringRankForm (detPoly_isHomogeneous K n)) ∧
    (∀ {n : ℕ} (hn : 2 ≤ n),
      3 * 2 ^ (2 * n - 3) ≤
          cactusRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ∧
        cactusRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ≤
          smoothableRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ∧
        smoothableRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n) ≤
          waringRankForm (pfaffianPoly_isHomogeneous K n)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n),
      Module.finrank K (diffSpaceTotal K (Submodule.span K ({sdetPoly K n} : Set _))) =
          catalanNat (n + 1) ∧
        catalanNat (n + 1) - catalanNat n ≤
          cactusRankForm hn (sdetPoly_isHomogeneous K n) ∧
        cactusRankForm hn (sdetPoly_isHomogeneous K n) ≤
          smoothableRankForm hn (sdetPoly_isHomogeneous K n) ∧
        smoothableRankForm hn (sdetPoly_isHomogeneous K n) ≤
          waringRankForm (sdetPoly_isHomogeneous K n)) ∧
    (∀ {m n d : ℕ} (hd : 1 ≤ d), d ≤ m → d ≤ n →
      (∑ t ∈ Finset.range (d + 1), m.choose t * n.choose t) -
          (∑ t ∈ Finset.range d, (m - 1).choose t * (n - 1).choose t) ≤
          cactusRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ∧
        cactusRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ≤
          smoothableRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ∧
        smoothableRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ≤
          waringRank (rectMinorSpace_le_homogeneousSubmodule K m n d)) ∧
    (∀ {m n : ℕ} (hm : 1 ≤ m), m ≤ n →
      (m + n).choose m - (m + n - 2).choose (m - 1) ≤
          cactusRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ∧
        cactusRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ≤
          smoothableRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ∧
        smoothableRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ≤
          waringRank (rectMinorSpace_le_homogeneousSubmodule K m n m)) ∧
    (∀ {p q r : ℕ}, 1 ≤ p → 1 ≤ q → 1 ≤ r →
      (p * q + q * r + p * r + 1 - (p + r) ≤
          cactusRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ∧
        cactusRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ≤
          smoothableRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ∧
        smoothableRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ≤
          waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r)) ∧
      p * q + q * r + p * r + 1 - (p + r) ≤ 2 * bilinearRank (matMulTensor K p q r)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      3 * n ^ 2 - 2 * n + 1 ≤ 2 * bilinearRank (matMulTensor K n n n)) :=
  ⟨fun hn => example4_1_det_lower_bound K hn,
   fun hn => example4_2_pfaffian_lower_bound K hn,
   fun hn => ⟨finrank_diffSpaceTotal_sdetPoly K _,
     (example4_3_sdet_lower_bound K hn).1,
     (example4_3_sdet_lower_bound K hn).2.1,
     (example4_3_sdet_lower_bound K hn).2.2⟩,
   fun hd hdm hdn => example4_4_rectMinors_lower_bound K hd hdm hdn,
   fun hm hmn => example4_4_maximalMinors_lower_bound K hm hmn,
   fun hp hq hr => example4_5_matMul_lower_bound K hp hq hr,
   fun hn => (example4_5_square_matMul_lower_bound K hn).2⟩

/-! ## Section 4: Tables 1–3, Boundary Witnesses, and Cross-Paper Anchors -/

/-- Bundled verification of Tables 1–3, exact degree and asymptotic `3/2` ratio of `det_n`, the
`n = 1` Pfaffian boundary refutation (`pf_1 = 1 < 3/2`) and last-pair differentiation indices, the
Narayana degree-indexing shift and apolar quadrics of `sdet_n`, characteristic-2 collapse over
`ZMod 2` (`dim Diff(sdet_2) = 4 < 5 = C_3`), and non-symmetric Plücker failure
(`dim Diff_1(det_2) = 4 > 3 = N(3, 2)`). -/
theorem dt14_tables_and_boundary_witnesses_bundle (K : Type*) [Field K] [CharZero K] :
    (∀ n : ℕ, (detPoly K n).IsHomogeneous n) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      2 * (2 * n - 1) * ((2 * n).choose n - (2 * n - 2).choose (n - 1)) =
        (3 * n - 2) * (2 * n).choose n) ∧
    (pfaffianPoly K 1 = MvPolynomial.X (pfLastEdge 0) ∧
      waringRankForm (pfaffianPoly_isHomogeneous K 1) = 1 ∧
      cactusRankForm (le_refl 1) (pfaffianPoly_isHomogeneous K 1) = 1 ∧
      (3 : ℚ) / 2 > (1 : ℚ)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (pfLastEdge (n - 1)).1.1.val = 2 * n - 2 ∧
      (pfLastEdge (n - 1)).1.2.val = 2 * n - 1) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      narayanaNat (n + 1) 0 = 0 ∧
      Module.finrank K (diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) 0) = 1 ∧
      Module.finrank K (diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) n) = 1) ∧
    ((sdetPoly K 3).IsHomogeneous 3 ∧
      diffAction ((MvPolynomial.X (⟨(0, 0), le_refl _⟩ : UpperLeIdx 3)) ^ 2) (sdetPoly K 3) = 0) ∧
    (MvPolynomial.pderiv (⟨(0, 1), by decide⟩ : UpperLeIdx 2) (sdetPoly (ZMod 2) 2) = 0 ∧
      Module.finrank (ZMod 2)
        (diffSpaceTotal (ZMod 2)
          (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _))) = 4 ∧
      4 < catalanNat 3) ∧
    (Module.finrank K
        (diffDegSpace K (Submodule.span K ({detPoly K 2} : Set _)) 1) = 4 ∧
      narayanaNat 3 2 < 4) :=
  ⟨fun n => example4_1_det_degree_exact K n,
   fun hn => (example4_1_asymptotic_ratio_identity hn).2,
   example4_2_pf1_boundary_witness K,
   fun hn => ⟨(example4_2_last_edge_index_witness K hn).1,
     (example4_2_last_edge_index_witness K hn).2.1⟩,
   fun hn => ⟨(example4_3_narayana_index_witness K hn).1,
     (example4_3_narayana_index_witness K hn).2.1,
     (example4_3_narayana_index_witness K hn).2.2.1⟩,
   example4_3_apolar_quadrics_witness K,
   example4_3_char2_collapse_witness,
   example4_3_nonsymm_plucker_failure_witness K⟩

/-- Cross-paper anchor verification connecting Derksen–Teitler directly to `Shafiei12ApolarIdealCore`,
`Shafiei12ApolarPfaffHaf`, `HK71BilinearTensorRankCore`, and `LandsbergExactMatMulRankCore`. -/
theorem dt14_cross_paper_anchor_bundle (K : Type*) [Field K] [CharZero K] :
    (∀ n : ℕ,
      Module.finrank K (diffSpaceTotal K (Submodule.span K ({detPoly K n} : Set _))) =
        Module.finrank K (MvPolynomial (Fin n × Fin n) K ⧸ apolarIdeal (detPoly K n))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      Module.finrank K (diffSpaceTotal K (Submodule.span K ({pfaffianPoly K n} : Set _))) =
        2 ^ (2 * n - 1)) ∧
    (∀ p q r : ℕ,
      waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r) ≤
          2 * bilinearRank (matMulTensor K p q r) ∧
        bilinearRank (matMulTensor K p q r) ≤
          waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r)) ∧
    (∀ (σ : Type) [Fintype σ] (F : MvPolynomial σ K),
      F ≠ 0 → ∃ x : σ → K, MvPolynomial.eval x F ≠ 0) :=
  ⟨fun n => finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear
      (detPoly_isHomogeneous K n) (detPoly_isMultilinear K n),
   fun hn => by
     rw [finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear
       (pfaffianPoly_isHomogeneous K _) (pfaffianPoly_isMultilinear K _),
       finrank_quotient_apolarIdeal_pfaffianPoly K hn],
   fun p q r => example4_5_waring_bilinear_rank_comparison K p q r,
   fun _ _ _ hF =>
     have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
     mvPoly_exists_eval_ne_zero_of_ne_zero hF⟩

/-- Unified package structure bundling the complete Derksen–Teitler (2015) formalization:
apolar colon exactness, general and invariant cactus/smoothable/Waring rank bounds, all five
Section 4 examples, Tables 1–3, boundary/collapse witnesses, and cross-paper anchors. -/
structure DT14InvariantRankPackage where
  -- Section 2 apolarity and colon-exactness bundle (`Lemmas 2.3–2.5`, telescoping, `cr ≤ sr ≤ r`).
  section2_apolar_colon :
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K]
      (I : Ideal (MvPolynomial σ K)), IsHomogIdeal I →
      ∀ (e : ℕ) (Θ : MvPolynomial σ K) (hΘ : Θ.IsHomogeneous e) (t : ℕ),
        (∀ het : e ≤ t,
          Function.Injective (colonMulMap K I het hΘ) ∧
          Function.Surjective (addSpanProjMap K I Θ t) ∧
          LinearMap.range (colonMulMap K I het hΘ) = LinearMap.ker (addSpanProjMap K I Θ t) ∧
          Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) +
            Module.finrank K (homogQuot K (colonIdeal I Θ) (t - e)) =
              Module.finrank K (homogQuot K I t)) ∧
        (t < e →
          Function.Bijective (addSpanProjMap K I Θ t) ∧
          Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) =
            Module.finrank K (homogQuot K I t))) ∧
    (∀ (σ K : Type) [Field K] (W : Submodule K (MvPolynomial σ K)) (Θ : MvPolynomial σ K),
      diffApolarIdeal (diffImage K Θ W) = colonIdeal (diffApolarIdeal W) Θ) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d e : ℕ) (W : Submodule K (MvPolynomial σ K)),
      W ≤ MvPolynomial.homogeneousSubmodule σ K d →
      ∀ (Θ : MvPolynomial σ K), Θ.IsHomogeneous e → e ≤ d →
        Module.finrank K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {Θ})) =
          Module.finrank K (diffSpaceTotal K W) -
            Module.finrank K (diffSpaceTotal K (diffImage K Θ W))) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K]
      (I : Ideal (MvPolynomial σ K)), IsHomogIdeal I →
      ∀ (L : MvPolynomial σ K), L.IsHomogeneous 1 → IsNonZeroDivisorOnQuot I L →
      ∀ d : ℕ,
        ∑ t ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {L}) t) =
          Module.finrank K (homogQuot K I d)) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d δ : ℕ) (W : Submodule K (MvPolynomial σ K)),
      W ≤ MvPolynomial.homogeneousSubmodule σ K d →
      ∀ (I : Ideal (MvPolynomial σ K)), IsHomogIdeal I → I ≤ diffApolarIdeal W →
      ∀ (Θ : MvPolynomial σ K), Θ.IsHomogeneous δ → Θ ∈ diffApolarIdeal W →
      IsNonZeroDivisorOnQuot I Θ →
      ∀ r : ℕ, (∀ t : ℕ, Module.finrank K (homogQuot K I t) ≤ r) →
        Module.finrank K (diffSpaceTotal K W) ≤ δ * r) ∧
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (W : Submodule K (MvPolynomial σ K))
      (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d),
      cactusRank hd hW ≤ smoothableRank hd hW ∧
      smoothableRank hd hW ≤ waringRank hW ∧
      (∀ t : ℕ, Module.finrank K (diffDegSpace K W t) ≤ cactusRank hd hW))
  -- Section 1 and Section 3 general/invariant derivative rank lower bounds.
  section3_invariant_bounds :
    (∀ (σ K : Type) [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (W : Submodule K (MvPolynomial σ K))
      (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d),
      ∃ P : MvPolynomial σ K, P ≠ 0 ∧
        ∀ t : σ → K, MvPolynomial.eval t P ≠ 0 →
          Module.finrank K (diffSpaceTotal K W) -
              Module.finrank K (diffSpaceTotal K (diffImage K (linForm t) W)) ≤
            cactusRank hd hW ∧
          cactusRank hd hW ≤ smoothableRank hd hW ∧
          smoothableRank hd hW ≤ waringRank hW) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (W : Submodule K (MvPolynomial σ K))
      (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
      (Q : MvPolynomial τ K), Q ≠ 0 →
      ∀ (φ φInv : (τ → K) → Matrix σ σ K),
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
          ∀ f ∈ W, actForm (φ t) f ∈ W ∧ actForm (φInv t) f ∈ W) →
        ∀ (D : MvPolynomial σ K), D.IsHomogeneous 1 →
        ∀ (c : σ → MvPolynomial τ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
            actDual (φInv t) D = linForm (fun i => MvPolynomial.eval t (c i))) →
          Submodule.span K
            { L : MvPolynomial.homogeneousSubmodule σ K 1 |
              ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
          Module.finrank K (diffSpaceTotal K W) -
              Module.finrank K (diffSpaceTotal K (diffImage K D W)) ≤
            cactusRank hd hW ∧
          cactusRank hd hW ≤ smoothableRank hd hW ∧
          smoothableRank hd hW ≤ waringRank hW) ∧
    (∀ (V K : Type) [Field K] [AddCommGroup V] [Module K V]
      (G : Set (V →ₗ[K] V)), LinearMap.id ∈ G →
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁.comp g₂ ∈ G) →
      (∀ U : Submodule K V, (∀ g ∈ G, U.map g ≤ U) → U = ⊥ ∨ U = ⊤) →
      ∀ v : V, v ≠ 0 → Submodule.span K { w : V | ∃ g ∈ G, w = g v } = ⊤) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (F : MvPolynomial σ K) (hF : F.IsHomogeneous d)
      (Q : MvPolynomial τ K), Q ≠ 0 →
      ∀ (φ φInv : (τ → K) → Matrix σ σ K),
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
        IsSemiInvariantUnder Q φ φInv F →
        ∀ (D : MvPolynomial σ K), D.IsHomogeneous 1 →
        ∀ (c : σ → MvPolynomial τ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
            actDual (φInv t) D = linForm (fun i => MvPolynomial.eval t (c i))) →
          Submodule.span K
            { L : MvPolynomial.homogeneousSubmodule σ K 1 |
              ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
          Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) -
              Module.finrank K
                (diffSpaceTotal K
                  (Submodule.span K ({diffAction D F} : Set (MvPolynomial σ K)))) ≤
            cactusRankForm hd hF ∧
          cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
          smoothableRankForm hd hF ≤ waringRankForm hF) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d : ℕ) (hd : 1 ≤ d) (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) (i₀ : σ)
      (Q : MvPolynomial τ K), Q ≠ 0 →
      ∀ (φ φInv : (τ → K) → Matrix σ σ K),
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
        (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
          actForm (φ t) F = F ∧ actForm (φInv t) F = F) →
        ∀ (c : σ → MvPolynomial τ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
            actDual (φInv t) (MvPolynomial.X i₀) = linForm (fun i => MvPolynomial.eval t (c i))) →
          Submodule.span K
            { L : MvPolynomial.homogeneousSubmodule σ K 1 |
              ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
          Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) -
              Module.finrank K
                (diffSpaceTotal K
                  (Submodule.span K ({MvPolynomial.pderiv i₀ F} : Set (MvPolynomial σ K)))) ≤
            cactusRankForm hd hF ∧
          cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
          smoothableRankForm hd hF ≤ waringRankForm hF) ∧
    (∀ (σ τ K : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [Field K] [CharZero K]
      (d k : ℕ) (hd : 1 ≤ d), k ≤ d →
      ∀ (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) (i₀ : σ),
        diffAction (MvPolynomial.X i₀ ^ (k + 1)) F = 0 →
        ∀ (Q : MvPolynomial τ K), Q ≠ 0 →
        ∀ (φ φInv : (τ → K) → Matrix σ σ K),
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1) →
          (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1) →
          IsSemiInvariantUnder Q φ φInv F →
          ∀ (c : σ → MvPolynomial τ K),
            (∀ t : τ → K, MvPolynomial.eval t Q ≠ 0 →
              actDual (φInv t) (MvPolynomial.X i₀) =
                linForm (fun i => MvPolynomial.eval t (c i))) →
            Submodule.span K
              { L : MvPolynomial.homogeneousSubmodule σ K 1 |
                ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
                  L.1 = linForm (fun i => MvPolynomial.eval t (c i)) } = ⊤ →
            let Fk : MvPolynomial σ K :=
              ((k.factorial : K))⁻¹ • diffAction (MvPolynomial.X i₀ ^ k) F
            Module.finrank K
                (diffSpaceTotal K (Submodule.span K ({Fk} : Set (MvPolynomial σ K)))) ≤
              cactusRankForm hd hF ∧
            cactusRankForm hd hF ≤ smoothableRankForm hd hF ∧
            smoothableRankForm hd hF ≤ waringRankForm hF)
  -- Section 4 Examples 4.1–4.5 (`det_n`, `pf_n`, `sdet_n`, `W_d`, `W_m`, `T_{p,q,r}`).
  section4_examples :
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ {n : ℕ} (hn : 1 ≤ n),
        (2 * n).choose n - (2 * n - 2).choose (n - 1) ≤
            cactusRankForm hn (detPoly_isHomogeneous K n)) ∧
      (∀ {n : ℕ} (hn : 2 ≤ n),
        3 * 2 ^ (2 * n - 3) ≤
            cactusRankForm (by omega : 1 ≤ n) (pfaffianPoly_isHomogeneous K n)) ∧
      (∀ {n : ℕ} (hn : 1 ≤ n),
        catalanNat (n + 1) - catalanNat n ≤
            cactusRankForm hn (sdetPoly_isHomogeneous K n)) ∧
      (∀ {m n d : ℕ} (hd : 1 ≤ d), d ≤ m → d ≤ n →
        (∑ t ∈ Finset.range (d + 1), m.choose t * n.choose t) -
            (∑ t ∈ Finset.range d, (m - 1).choose t * (n - 1).choose t) ≤
            cactusRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d)) ∧
      (∀ {m n : ℕ} (hm : 1 ≤ m), m ≤ n →
        (m + n).choose m - (m + n - 2).choose (m - 1) ≤
            cactusRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m)) ∧
      (∀ {p q r : ℕ}, 1 ≤ p → 1 ≤ q → 1 ≤ r →
        p * q + q * r + p * r + 1 - (p + r) ≤
            cactusRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ∧
        p * q + q * r + p * r + 1 - (p + r) ≤ 2 * bilinearRank (matMulTensor K p q r))
  -- Tables 1, 2, and 3 (`n = 2..8`) exact numerical verifications.
  tables_1_to_3 :
    (((2 : ℕ).choose 1 ^ 2 = 4 ∧ (2 * 2).choose 2 / 2 = 3 ∧
      (2 * 2).choose 2 - (2 * 2 - 2).choose 1 = 4 ∧ (2 * 2).choose 2 - 2 = 4) ∧
     ((3 : ℕ).choose 1 ^ 2 = 9 ∧ (2 * 3).choose 3 / 2 = 10 ∧
      (2 * 3).choose 3 - (2 * 3 - 2).choose 2 = 14 ∧ (2 * 3).choose 3 - 2 = 18) ∧
     ((4 : ℕ).choose 2 ^ 2 = 36 ∧ (2 * 4).choose 4 / 2 = 35 ∧
      (2 * 4).choose 4 - (2 * 4 - 2).choose 3 = 50 ∧ (2 * 4).choose 4 - 2 = 68) ∧
     ((5 : ℕ).choose 2 ^ 2 = 100 ∧ (2 * 5).choose 5 / 2 = 126 ∧
      (2 * 5).choose 5 - (2 * 5 - 2).choose 4 = 182 ∧ (2 * 5).choose 5 - 2 = 250) ∧
     ((6 : ℕ).choose 3 ^ 2 = 400 ∧ (2 * 6).choose 6 / 2 = 462 ∧
      (2 * 6).choose 6 - (2 * 6 - 2).choose 5 = 672 ∧ (2 * 6).choose 6 - 2 = 922) ∧
     ((7 : ℕ).choose 3 ^ 2 = 1225 ∧ (2 * 7).choose 7 / 2 = 1716 ∧
      (2 * 7).choose 7 - (2 * 7 - 2).choose 6 = 2508 ∧ (2 * 7).choose 7 - 2 = 3430) ∧
     ((8 : ℕ).choose 4 ^ 2 = 4900 ∧ (2 * 8).choose 8 / 2 = 6435 ∧
      (2 * 8).choose 8 - (2 * 8 - 2).choose 7 = 9438 ∧ (2 * 8).choose 8 - 2 = 12868)) ∧
    (((4 : ℕ).choose 2 = 6 ∧ 2 ^ 2 = 4 ∧ 3 * 2 ^ (2 * 2 - 3) = 6 ∧ 2 ^ (2 * 2 - 1) = 8) ∧
     ((6 : ℕ).choose 2 = 15 ∧ 2 ^ 4 = 16 ∧ 3 * 2 ^ (2 * 3 - 3) = 24 ∧ 2 ^ (2 * 3 - 1) = 32) ∧
     ((8 : ℕ).choose 4 = 70 ∧ 2 ^ 6 = 64 ∧ 3 * 2 ^ (2 * 4 - 3) = 96 ∧ 2 ^ (2 * 4 - 1) = 128) ∧
     ((10 : ℕ).choose 4 = 210 ∧ 2 ^ 8 = 256 ∧ 3 * 2 ^ (2 * 5 - 3) = 384 ∧ 2 ^ (2 * 5 - 1) = 512) ∧
     ((12 : ℕ).choose 6 = 924 ∧ 2 ^ 10 = 1024 ∧ 3 * 2 ^ (2 * 6 - 3) = 1536 ∧
      2 ^ (2 * 6 - 1) = 2048) ∧
     ((14 : ℕ).choose 6 = 3003 ∧ 2 ^ 12 = 4096 ∧ 3 * 2 ^ (2 * 7 - 3) = 6144 ∧
      2 ^ (2 * 7 - 1) = 8192) ∧
     ((16 : ℕ).choose 8 = 12870 ∧ 2 ^ 14 = 16384 ∧
      3 * 2 ^ (2 * 8 - 3) = 24576 ∧ 2 ^ (2 * 8 - 1) = 32768)) ∧
    ((narayanaNat 3 2 = 3 ∧ catalanNat 3 - catalanNat 2 = 3 ∧ catalanNat 3 = 5) ∧
     (narayanaNat 4 2 = 6 ∧ catalanNat 4 - catalanNat 3 = 9 ∧ catalanNat 4 = 14) ∧
     (narayanaNat 5 3 = 20 ∧ catalanNat 5 - catalanNat 4 = 28 ∧ catalanNat 5 = 42) ∧
     (narayanaNat 6 3 = 50 ∧ catalanNat 6 - catalanNat 5 = 90 ∧ catalanNat 6 = 132) ∧
     (narayanaNat 7 4 = 175 ∧ catalanNat 7 - catalanNat 6 = 297 ∧ catalanNat 7 = 429) ∧
     (narayanaNat 8 4 = 490 ∧ catalanNat 8 - catalanNat 7 = 1001 ∧ catalanNat 8 = 1430) ∧
     (narayanaNat 9 5 = 1764 ∧ catalanNat 9 - catalanNat 8 = 3432 ∧ catalanNat 9 = 4862))
  -- Boundary, characteristic-2 collapse, and non-symmetric Plücker failure witnesses.
  boundary_and_collapse_witnesses :
    (pfaffianPoly ℚ 1 = MvPolynomial.X (pfLastEdge 0) ∧
      waringRankForm (pfaffianPoly_isHomogeneous ℚ 1) = 1 ∧
      cactusRankForm (le_refl 1) (pfaffianPoly_isHomogeneous ℚ 1) = 1 ∧
      (3 : ℚ) / 2 > (1 : ℚ)) ∧
    (MvPolynomial.pderiv (⟨(0, 1), by decide⟩ : UpperLeIdx 2) (sdetPoly (ZMod 2) 2) = 0 ∧
      Module.finrank (ZMod 2)
        (diffSpaceTotal (ZMod 2)
          (Submodule.span (ZMod 2) ({sdetPoly (ZMod 2) 2} : Set _))) = 4 ∧
      4 < catalanNat 3) ∧
    (Module.finrank ℚ
        (diffDegSpace ℚ (Submodule.span ℚ ({detPoly ℚ 2} : Set _)) 1) = 4 ∧
      narayanaNat 3 2 < 4)

/-- Canonical witness populating `DT14InvariantRankPackage`. -/
theorem dt14InvariantRankPackage : DT14InvariantRankPackage where
  section2_apolar_colon := dt14_section2_apolar_colon_bundle
  section3_invariant_bounds := dt14_section3_invariant_rank_bundle
  section4_examples := fun K _ _ =>
    ⟨fun hn => (example4_1_det_lower_bound K hn).1,
     fun hn => (example4_2_pfaffian_lower_bound K hn).1,
     fun hn => (example4_3_sdet_lower_bound K hn).1,
     fun hd hdm hdn => (example4_4_rectMinors_lower_bound K hd hdm hdn).1,
     fun hm hmn => (example4_4_maximalMinors_lower_bound K hm hmn).1,
     fun hp hq hr =>
       ⟨(example4_5_matMul_lower_bound K hp hq hr).1.1,
        (example4_5_matMul_lower_bound K hp hq hr).2⟩⟩
  tables_1_to_3 := ⟨example4_1_table1_values, example4_2_table2_values, example4_3_table3_values⟩
  boundary_and_collapse_witnesses :=
    ⟨example4_2_pf1_boundary_witness ℚ,
     example4_3_char2_collapse_witness,
     example4_3_nonsymm_plucker_failure_witness ℚ⟩

end PNP.DT14InvariantRankAtlas
