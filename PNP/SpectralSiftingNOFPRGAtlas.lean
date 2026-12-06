/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KelleyMekaSiftingDensityCore
import PNP.KelleyMekaRothAndSubspaceTheorem
import PNP.KelleyLovettMekaGridRegularityNOF
import PNP.CFL83BehrendCornerFreeColoringCore
import PNP.CFL83ExactlyNBehrendProtocol
import PNP.ExactlyNRandomizedEqualityCore
import PNP.ExactlyNNonDiscrepancyNOFAtlas
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.Dvir09FiniteFieldKakeyaCore
import PNP.HHLAffineSubspaceFourierCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Spectral Sifting, 3-Progressions, Grid Regularity, and Non-Discrepancy NOF Atlas

This capstone atlas synthesizes the spectral `L^p` sifting density-increment theory of
Kelley–Meka (*FOCS 2023*, `doi:10.1109/FOCS57990.2023.00059`) and Bloom–Sisask (*Essential
Number Theory* 2(1):15–44, 2023, `doi:10.2140/ent.2023.2.15`) with the bipartite `(2, q)` grid
regularity theorem and explicit three-party number-on-the-forehead (NOF) randomized-vs-deterministic
separation of Kelley–Lovett–Meka (*STOC 2024*, `doi:10.1145/3618260.3649721`), alongside live
finite-field polynomial, subspace-Fourier, Behrend–Chandra–Furst–Lipton, discrepancy, and
complexity-barrier anchors:

1. **Bridge 1 — Spectral Positivity, `L^p` Sifting, Characteristic-`2` Guard, & Subspace Fourier
   Duality (Peano-free):**
   - Combines `expG_dconvG_pow_nonneg`, `expG_convG_pow_le_dconvG_pow`,
     `spectral_positivity_lp_unbalance`, `sifting_tuple_existence`, and the mandatory `𝔽_2^n`
     `2`-torsion guard (`f2_no_two_element_threeAPFree`) with `HHLAffineSubspaceFourierCore`
     (`changs_lemma`, `bogolyubov_subspace_2A2A`, `bogolyubov_subspace_chang`).

2. **Bridge 2 — Kelley–Meka `r_3(N) ≤ N exp(-c (log N)^{1/12})`, `AlmostSubspaceInSumset`, &
   Dvir's Finite-Field Polynomial Method (Peano-free):**
   - Combines `uncond_bogolyubov_2A2A_on_f2Vec`, `f2_sumset_lp_sifting_boost`,
     `uncond_f2_sumset_hyperplane_increment`, `kelley_meka_almost_subspace_in_sumset`,
     `roth53_zmod_fourier_coeff_of_threeAPFree`, `kelley_meka_iteration_yields_exp_log_one_twelfth`,
     and `kelley_meka_behrend_roth_sandwich` with `Dvir09FiniteFieldKakeyaCore`
     (`exists_nonzero_poly_vanishing_on`, `dvir09_kakeya_factorial_bound`).

3. **Bridge 3 — `(2, q)` Grid Regularity, `(1, 1)` Ablation, & Explicit 3-Party NOF Separation
   vs. `CFL '83` and `BNS '92` Discrepancy (Peano-free):**
   - Combines unconditional `grid_regular_product_uniform`, unconditional `klm_gf2s_lindsey_bound`,
     `randCC_klmNOF_le_five`, and `klm24_explicit_3party_nof_separation` (`R^{pub}_{1/3} ≤ 5` vs.
     `Ω((log N)^{1/3}) ≤ D`) with `ExactlyNNonDiscrepancyNOFAtlas`
     (`cfl83_exactlyN_separation_bridge`, `discrepancy_contrast_bridge`), `CFL '83` Behrend
     corner-free colorings (`cornerChromatic_le_behrend`, `triCornerChromatic_unbounded`),
     `BPSNOFDiscrepancyAndGIPBounds` (`nof_comm_lb_of_discrepancy`, `gip_nof_comm_lb`), and the
     explicit `k = 3` player NOF scope boundary.

4. **Bridge 4 — Razborov–Rudich Natural Proofs Barrier & Anti-Large Evasion (Peano-free):**
   - Connects `razborov_rudich_natural_proofs_barrier` with `firstHardTable_useful_yet_anti_large`.

5. **Finite `decide` & Strictly Choice-Free Witnesses + Strictly Peano-Isolated Capstone:**
   - Unites `capF3_3`, `nonZeroF2_4`, `capF3_2`, `rothSet5`, `ablation4x4`, `ablation8x8`, and
     the `15×15` positive `(2, 4)` `𝔽_2^4 \ {0}` kernel in `spectral_sifting_nof_decide_witnesses`
     and the `[propext]`-only theorem `spectral_sifting_nof_choice_free_decide`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone `spectral_sifting_nof_grand_barrier_capstone`.

## Scope Boundaries

- All explicit non-discrepancy NOF separations (`Exactly-N` and `klmNOF`) apply strictly to
  **three players** (`k = 3`). Extending explicit randomized-vs-deterministic NOF separations to
  `k ≥ 4` or `ω(log n)` players (the `ACC^0` circuit lower-bound frontier) remains open.
- Characteristic-`2` torsion forces `x + x = 0` over `𝔽_2^n`, so `ThreeAPFree` is vacuous for any
  subset of cardinality `≥ 2`; `AlmostSubspaceInSumset` targets `A + A` over `𝔽_2^n`, reserving
  `r_3(N)` strictly for `ℤ_N` and odd characteristic.
- Unconditional vs. interface-certified components (`SubspaceSiftingCert`, `BohrSiftingCert`,
  `KLMRegularityDecompCert`) are explicitly distinguished.
-/

set_option autoImplicit false

namespace PNP.SpectralSiftingNOFPRGAtlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DegreeKThresholdAndCCProofCore (NOFProtocol)
open PNP.MultipartyNOFAndLSProtocolCore (NOFDomain)
open PNP.SherstovDirectionalDerivNOFDisjCore (RandNOFProtocol)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod fourierCoeff boolZeroOne)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim changs_lemma
    bogolyubov_subspace_2A2A bogolyubov_subspace_chang)
open PNP.Dvir09FiniteFieldKakeyaCore
  (IsKakeyaSet exists_nonzero_poly_vanishing_on dvir09_kakeya_factorial_bound)
open PNP.CFL83BehrendCornerFreeColoringCore
  (cornerChromatic triCornerChromatic cornerChromatic_le_behrend triCornerChromatic_unbounded)
open PNP.CFL83ExactlyNBehrendProtocol
  (detCCExactlyN detCCExactlyN_chromatic_sandwich detCCExactlyN_unbounded)
open PNP.ExactlyNRandomizedEqualityCore
  (exactlyNPlayers randCCExactlyN randCCExactlyN_le_five)
open PNP.ExactlyNNonDiscrepancyNOFAtlas
  (cfl83_exactlyN_separation_bridge discrepancy_contrast_bridge
    exactlyN_natural_proofs_compatibility)
open PNP.BPSNOFDiscrepancyAndGIPBounds
  (HasCylDiscBound gip nof_comm_lb_of_discrepancy gip_nof_comm_lb)
open PNP.NaturalProofsBarrier
  (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty LargeDensity
    UsefulAgainstBitSize isFirstHardProp uniformHits
    razborov_rudich_natural_proofs_barrier firstHardTable_useful_yet_anti_large)
open PNP.KelleyMekaSiftingDensityCore
open PNP.KelleyMekaRothAndSubspaceTheorem
open PNP.KelleyLovettMekaGridRegularityNOF

noncomputable local instance instFintypeGF (s : ℕ) : Fintype (GaloisField 2 s) :=
  Fintype.ofFinite _

/-! ## Bridge 1: Spectral Positivity, `L^p` Sifting, `𝔽_2^n` Torsion Guard, & Subspace Fourier -/

/-- **Bridge 1 (`spectral_sifting_density_bridge`, Peano-free):**
Unites the spectral positivity theorem on finite abelian groups (`expG_dconvG_pow_nonneg`,
`expG_convG_pow_le_dconvG_pow`), `L^p` deficit unbalancing (`spectral_positivity_lp_unbalance`),
translate-tuple sifting extraction (`sifting_tuple_existence`), the characteristic-`2` torsion
guard (`f2_no_two_element_threeAPFree`), and `HHLAffineSubspaceFourierCore` (`changs_lemma`,
`bogolyubov_subspace_2A2A`, `bogolyubov_subspace_chang`). -/
theorem spectral_sifting_density_bridge :
    (∀ {G : Type} [Fintype G] [AddCommGroup G] [Nonempty G] (g : G → ℝ) (m : ℕ),
      0 ≤ expG (fun x => (dconvG g g x) ^ m) ∧
      expG (fun x => (convG g g x) ^ m) ≤ expG (fun x => (dconvG g g x) ^ m)) ∧
    (∀ {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] [Nonempty G]
      (A C : Finset G) {ε : ℝ}, 0 < ε → ε ≤ 1 → 0 < densG A → 0 < densG C →
      ∀ {r : ℕ}, 1 ≤ r → (1 / 2 : ℝ) ≤ (densG C) ^ (1 / ((2 * r : ℕ) : ℝ)) →
      expG (fun x => convG (indG A) (indG A) x * indG C x) ≤
        (1 - ε) * (densG A) ^ 2 * densG C →
      (ε / 2) * (densG A) ^ 2 ≤ lpNorm (dconvG (centeredInd A) (centeredInd A)) (2 * r) ∧
        (1 + (Real.log 2 / 6) * ε) * (densG A) ^ 2 ≤
          lpNorm (dconvG (indG A) (indG A)) (Nat.ceil (4 / ε) * (2 * r))) ∧
    (∀ {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] [Nonempty G]
      (A B : Finset G) {p : ℕ}, 1 ≤ p → ∀ {c : ℝ}, 0 ≤ c → 0 < densG A →
      c * densG A * densG B ≤ lpNorm (dconvG (indG A) (indG B)) p →
      ∃ y : Fin p → G, (∀ j, y j ∈ A) ∧
        c ^ p * (densG B) ^ p ≤
          densG (Finset.univ.filter fun x : G => ∀ j : Fin p, y j + x ∈ B)) ∧
    (∀ {n : ℕ} {A : Set (Fin n → ZMod 2)} {a b : Fin n → ZMod 2},
      a ∈ A → b ∈ A → a ≠ b → ¬ ThreeAPFree A) ∧
    (∀ {n : ℕ} (A : Assignment n → Bool),
      0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) →
      (∃ V : LinearSubspace n,
        (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
          A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
          vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
        (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ^ 2 ≤
          1 - fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) ∧
      (∃ V : LinearSubspace n,
        (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
          A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
          vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
        (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤
          2 * Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)))) :=
  ⟨fun {_ _ _ _} g m => ⟨expG_dconvG_pow_nonneg g m, expG_convG_pow_le_dconvG_pow g m⟩,
   fun {_ _ _ _ _} A C {_} hε0 hε1 hA hC {_} hr hγ hdef =>
     spectral_positivity_lp_unbalance A C hε0 hε1 hA hC hr hγ hdef,
   fun {_ _ _ _ _} A B {_} hp {_} hc hA hlp => sifting_tuple_existence A B hp hc hA hlp,
   fun {_ _ _ _} ha hb hne => f2_no_two_element_threeAPFree ha hb hne,
   fun {_} A hα => ⟨bogolyubov_subspace_2A2A A hα, bogolyubov_subspace_chang A hα⟩⟩

/-! ## Bridge 2: Kelley–Meka `r_3(N)`, `AlmostSubspaceInSumset`, & Polynomial Vanishing -/

/-- **Bridge 2 (`roth_and_subspace_polynomial_bridge`, Peano-free):**
Combines the unconditional `𝔽_2^n` Bogolyubov–Chang and `L^p` / hyperplane sumset increments,
the Kelley–Meka `AlmostSubspaceInSumset` iteration (`kelley_meka_almost_subspace_in_sumset`), the
unconditional Roth '53 discrete Fourier lemma (`roth53_zmod_fourier_coeff_of_threeAPFree`), the
analytic `(log N)^{1/12}` iteration and Behrend–Kelley–Meka sandwich
(`kelley_meka_iteration_yields_exp_log_one_twelfth`, `kelley_meka_behrend_roth_sandwich`), and
Dvir's finite-field polynomial interpolation & Kakeya bounds (`exists_nonzero_poly_vanishing_on`,
`dvir09_kakeya_factorial_bound`). -/
theorem roth_and_subspace_polynomial_bridge :
    (∀ {n : ℕ} (A : Finset (F2Vec n)), A.Nonempty →
      ∃ V : LinearSubspace n,
        (∀ v ∈ V, ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, a₁ + a₂ + a₃ + a₄ = v) ∧
        (subspaceCodim V : ℝ) * densG A ≤ 2 * Real.log (1 / densG A)) ∧
    (∀ {n : ℕ} (A : Finset (F2Vec n)), A.Nonempty → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ((sumsetF2 A A).card : ℝ) ≤ (1 - ε) * (Fintype.card (F2Vec n) : ℝ) →
      ∃ S : Assignment n, S ≠ vecZero n ∧
        ε * (densG A) ^ 3 ≤
          fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (vecZMod u ∈ A))) S ^ 2) ∧
    (∀ {n : ℕ} (A : Finset (F2Vec n)), A.Nonempty → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∀ (cert : SubspaceSiftingCert n A ε) (K : ℕ),
      1 < (1 + ε / 8) ^ K * densG A → AlmostSubspaceInSumsetProp n A ε (K * cert.stepCost)) ∧
    (∀ {C : ℝ}, 1 ≤ C → ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {N : ℕ}, 9 ≤ N →
      (N : ℝ) * Real.exp (-C * (Real.log (2 / α)) ^ (12 : ℕ)) ≤ 3 →
      α ≤ 2 * Real.exp (-(1 / (2 * C)) ^ (1 / 12 : ℝ) * (Real.log N) ^ (1 / 12 : ℝ))) ∧
    (∀ (cert : BohrSiftingCert),
      (∀ N : ℕ, (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ rothNumberNat N) ∧
      (∀ N : ℕ, 3 ≤ N →
        (rothNumberNat N : ℝ) ≤ (N : ℝ) * Real.exp (-cert.cStep * (Real.log N) ^ (1 / 12 : ℝ))) ∧
      Asymptotics.IsLittleO Filter.atTop (fun N => (rothNumberNat N : ℝ)) (fun N => (N : ℝ))) ∧
    (∀ {F : Type} [Field F] {n d : Nat} (K : Finset (Fin n → F)),
      K.card < Nat.choose (n + d) n →
      ∃ P : MvPolynomial (Fin n) F,
        P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ K, MvPolynomial.eval x P = 0) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : Nat}, 0 < n →
      ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K →
        (Fintype.card F) ^ n ≤ n.factorial * K.card) :=
  ⟨fun {_} A hA => uncond_bogolyubov_2A2A_on_f2Vec A hA,
   fun {_} A hA {_} h0 h1 hm => uncond_f2_sumset_hyperplane_increment A hA h0 h1 hm,
   fun {_} A hA {_} h0 h1 cert K hK => kelley_meka_almost_subspace_in_sumset A hA h0 h1 cert K hK,
   fun {_} hC {_} h0 h1 {_} hN hs => kelley_meka_iteration_yields_exp_log_one_twelfth hC h0 h1 hN hs,
   fun cert => kelley_meka_behrend_roth_sandwich cert,
   fun {_ _ _ _} K hK => exists_nonzero_poly_vanishing_on K hK,
   fun {_ _ _ _ _} hn {_} hK => dvir09_kakeya_factorial_bound hn hK⟩

/-! ## Bridge 3: `(2, q)` Grid Regularity, Explicit 3-Party NOF Separation, & Discrepancy -/

/-- **Bridge 3 (`grid_regularity_nof_separation_bridge`, Peano-free):**
Unites unconditional bipartite `(2, q)` grid regularity (`grid_regular_product_uniform`), the
unconditional additive-character Lindsey variance bound over `𝔽_{2^s}^r` (`klm_gf2s_lindsey_bound`),
the explicit 3-party KLM '24 randomized-vs-deterministic NOF separation (`R^{pub}_{1/3} ≤ 5` vs.
`Ω((log N)^{1/3}) ≤ D`), the `CFL '83` `Exactly-N` separation (`R^{pub}_{1/3} ≤ 5` vs. `ω(1) ≤ D ≤
O(√log N)`), and the `BNS '92` discrepancy contrast (`nof_comm_lb_of_discrepancy`,
`gip_nof_comm_lb`), subject to the explicit **three-player** scope boundary. -/
theorem grid_regularity_nof_separation_bridge
    (H : ∀ s : ℕ, 14 ≤ s → KLMRegularityDecompCert s (s ^ 2)) :
    (∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
      (A : X → Y → ℝ) (B : Y → Z → ℝ),
      (∀ x y, 0 ≤ A x y) → (∀ y z, 0 ≤ B y z) → RowMeanOne A → ColMeanOne B →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {k q : ℕ}, 1 ≤ k → 2 * Nat.ceil ((k : ℝ) / ε) ≤ q →
      u2qNorm A q ≤ 1 + ε → u2qNorm (matTranspose B) q ≤ 1 + ε →
      matLp (fun x z => matProd A B x z - 1) k ≤ 20 * ε) ∧
    (∀ {s r : ℕ}, s ≠ 0 → ∀ (φ : GaloisField 2 s →ₗ[ZMod 2] ZMod 2), φ ≠ 0 →
      ∀ (U V : Finset (Fin r → GaloisField 2 s)),
      (∑ u ∈ U, ∑ v ∈ V, (if φ (dotKLM u v) = 0 then (1 : ℝ) else -1)) ^ 2 ≤
        (U.card : ℝ) * (V.card : ℝ) * (2 : ℝ) ^ (s * r)) ∧
    (((∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
        (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N)) ∧
      ((∀ s r : ℕ, s ≠ 0 → ∃ R : RandNOFProtocol 3 (KLMX s r) Bool,
          R.cost ≤ 5 ∧ (∀ x, R.errProb (klmNOF s r) x ≤ 1 / 3) ∧
          (∀ x, klmNOF s r x = true → R.errProb (klmNOF s r) x = 0)) ∧
        (∀ s : ℕ, 14 ≤ s → ∀ π : NOFProtocol 3 (KLMX s (s ^ 2)) Bool,
          (∀ x, π.eval x = klmNOF s (s ^ 2) x) →
          s / 2 - 7 ≤ π.cost ∧ Fintype.card (KLMX s (s ^ 2) 0) = 2 ^ (s ^ 3)))) ∧
    (∀ m, cornerChromatic m ≤ 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8)) ∧
    (∀ C, ∃ N₀, ∀ N ≥ N₀, C < triCornerChromatic N) ∧
    ((∀ {k : ℕ} {X : Fin k → Type} [∀ j, Fintype (X j)] {f : NOFDomain k X → Bool} {D : ℕ},
        HasCylDiscBound f D → ∀ π : NOFProtocol k X Bool, (∀ x, π.eval x = f x) →
          Fintype.card (NOFDomain k X) ≤ 2 ^ π.cost * D) ∧
      (∀ {m : ℕ}, 1 ≤ m → ∀ (n : ℕ) (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool),
        (∀ x, π.eval x = gip (m + 1) n x) → n < 4 ^ m * (π.cost + 1))) ∧
    (exactlyNPlayers = 3) :=
  ⟨fun {_ _ _ _ _ _ _ _ _} A B hAnn hBnn hA hB {_} h0 h1 {_ _} hk hq hAu hBu =>
     grid_regular_product_uniform A B hAnn hBnn hA hB h0 h1 hk hq hAu hBu,
   fun {_ _} hs φ hφ U V => klm_gf2s_lindsey_bound hs φ hφ U V,
   klm24_explicit_3party_nof_separation H,
   cornerChromatic_le_behrend,
   triCornerChromatic_unbounded,
   ⟨fun {_ _ _ _ _} hdisc π hcomp => nof_comm_lb_of_discrepancy hdisc π hcomp,
    fun {_} hm n π hcomp => gip_nof_comm_lb hm n π hcomp⟩,
   exactlyN_natural_proofs_compatibility.2.2.1⟩

/-! ## Bridge 4: Razborov–Rudich Natural Proofs Barrier & Anti-Large Evasion (Peano-Free) -/

/-- **Bridge 4 (`spectral_sifting_natural_proofs_bridge`, Peano-free):**
Packages the Peano-free Razborov–Rudich Natural Proofs barrier alongside the anti-large
`firstHardTable` evasion witness. -/
theorem spectral_sifting_natural_proofs_bridge :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) :=
  ⟨razborov_rudich_natural_proofs_barrier,
   fun S hS =>
     let h := firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩⟩

/-! ## Concrete Kernel `decide` & Strictly Choice-Free Witness Bundles -/

/-- **Complete Rational & Finite Witness Bundle (`spectral_sifting_nof_decide_witnesses`):**
Unites concrete finite witnesses across all three core modules:
1. `capF3_3 ⊆ 𝔽_3^3` (`size = 9`, `sum4F3_3 = 4617 > 27^5 / 6561`) and `nonZeroF2_4 = 𝔽_2^4 \ {0}`;
2. `capF3_2 ⊆ 𝔽_3^2` (`size = 4`, `3`-AP-free) and `rothSet5 = {0, 1, 3, 4} ⊆ {0, …, 4}`;
3. `(1, 1)` ablation witnesses (`ablation4x4` zero product, `ablation8x8` mean-1 yet `U(2, 2)^4 = 2`)
   and the normalized `ℚ` positive `(2, 4)` `15×15` `𝔽_2^4 \ {0}` kernel (`‖D - 1‖_2^2 = 32 / 343`,
   `‖A‖_{U(2, 4)}^8 = 1704375 / 823543 < (11 / 10)^8`). -/
theorem spectral_sifting_nof_decide_witnesses :
    ((capF3_3.card = 9 ∧ sum4F3_3 capF3_3 = 4617 ∧ 27 ^ 5 < 6561 * sum4F3_3 capF3_3) ∧
      (nonZeroF2_4.card = 15 ∧
        (∀ x : Fin 4 → ZMod 2, ∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a + b = x) ∧
        (∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a ≠ b ∧ a + a = b + b))) ∧
    ((capF3_2.card = 4 ∧
        (∀ a ∈ capF3_2, ∀ b ∈ capF3_2, ∀ c ∈ capF3_2, a + c = b + b → a = b)) ∧
      ((∀ x ∈ rothSet5, x < 5) ∧ rothSet5.card = 4 ∧
        (∀ a ∈ rothSet5, ∀ b ∈ rothSet5, ∀ c ∈ rothSet5, a + c = b + b → a = b)) ∧
      (nonZeroF2_4.card = 15 ∧
        (∀ x : Fin 4 → ZMod 2, ∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a + b = x) ∧
        (∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a ≠ b ∧ a + a = b + b))) ∧
    (((∀ x z : Fin 4, (∑ y : Fin 4, (ablation4x4A x y : ℚ) * (ablation4x4B y z : ℚ)) / 4 = 0) ∧
        (∑ x : Fin 4, ∑ y : Fin 4, (ablation4x4A x y : ℚ)) / 16 = 1 ∧
        (∑ y : Fin 4, ∑ z : Fin 4, (ablation4x4B y z : ℚ)) / 16 = 1) ∧
      ((∀ x : Fin 8, (∑ y : Fin 8, (ablation8x8 x y : ℚ)) / 8 = 1) ∧
        (∀ y : Fin 8, (∑ x : Fin 8, (ablation8x8 x y : ℚ)) / 8 = 1) ∧
        (∑ x : Fin 8, ∑ z : Fin 8,
          ((∑ y : Fin 8, (ablation8x8 x y : ℚ) * (ablation8x8 y z : ℚ)) / 8 - 1) ^ 2) / 64 = 1 ∧
        (∑ x₁ : Fin 8, ∑ x₂ : Fin 8,
          ((∑ y : Fin 8, (ablation8x8 x₁ y : ℚ) * (ablation8x8 x₂ y : ℚ)) / 8) ^ 2) / 64 = 2) ∧
      ((∀ x : Fin 15, (∑ y : Fin 15, posF2_4Kernel x y) / 15 = 1) ∧
        (∑ x : Fin 15, ∑ z : Fin 15,
          ((∑ y : Fin 15, posF2_4Kernel x y * posF2_4Kernel y z) / 15 - 1) ^ 2) / 225 = 32 / 343 ∧
        (∑ x₁ : Fin 15, ∑ x₂ : Fin 15,
          ((∑ y : Fin 15, posF2_4Kernel x₁ y * posF2_4Kernel x₂ y) / 15) ^ 4) / 225 =
          1704375 / 823543 ∧
        ((1704375 : ℚ) / 823543 < (11 / 10) ^ 8))) :=
  ⟨sifting_core_decide_witnesses,
   roth_and_subspace_decide_witnesses,
   grid_regularity_ablation_and_positive_decide⟩

/-- **Strictly Choice-Free (`[propext]`-only) Witness Bundle (`spectral_sifting_nof_choice_free_decide`):**
Pure `List.range` / `Nat` / `Int` kernel-checked `decide` witness bundle combining
`capF3_3List`, `capF3_2List`, `rothList5`, `𝔽_2^4 \ {0}` XOR coverage & torsion,
`ablation4x4ProdList`, `ablation8x8Entry`, and `posF2_4Entry` strictly inside `{propext}` with
zero `Classical.choice` and zero `Quot.sound`. -/
theorem spectral_sifting_nof_choice_free_decide :
    (capF3_3List.length = 9 ∧
      (capF3_3List.all fun a => capF3_3List.all fun b => capF3_3List.all fun c =>
        !((a.1 + c.1) % 3 == (2 * b.1) % 3 && (a.2.1 + c.2.1) % 3 == (2 * b.2.1) % 3 &&
          (a.2.2 + c.2.2) % 3 == (2 * b.2.2) % 3) || (a == b)) = true ∧
      sum4F3_3Nat = 4617 ∧
      27 ^ 5 < 6561 * sum4F3_3Nat ∧
      ((List.range 16).all fun x =>
        (List.range 15).any fun i => (List.range 15).any fun j =>
          ((i + 1) ^^^ (j + 1)) == x) = true ∧
      ((1 : ℕ) ^^^ 1 = 2 ^^^ 2)) ∧
    (capF3_2List.length = 4 ∧
      (capF3_2List.all fun a => capF3_2List.all fun b => capF3_2List.all fun c =>
        !((a.1 + c.1) % 3 == (2 * b.1) % 3 && (a.2 + c.2) % 3 == (2 * b.2) % 3) || (a == b)) = true ∧
      (rothList5.all fun x => x < 5) = true ∧
      rothList5.length = 4 ∧
      (rothList5.all fun a => rothList5.all fun b => rothList5.all fun c =>
        !(a + c == b + b) || (a == b)) = true ∧
      ((List.range 16).all fun x =>
        (List.range 15).any fun i => (List.range 15).any fun j =>
          ((i + 1) ^^^ (j + 1)) == x) = true) ∧
    (((List.range 4).all fun x => (List.range 4).all fun z => ablation4x4ProdList x z == 0) = true ∧
      ((List.range 8).all fun x =>
        ((List.range 8).map fun y => ablation8x8Entry x y).foldl (· + ·) 0 == 8) = true ∧
      ((List.range 8).map fun x => ((List.range 8).map fun z =>
        (((List.range 8).map fun y =>
          ablation8x8Entry x y * ablation8x8Entry y z).foldl (· + ·) 0 - 8) ^ 2).foldl
          (· + ·) 0).foldl (· + ·) 0 = 4096 ∧
      ((List.range 8).map fun x₁ => ((List.range 8).map fun x₂ =>
        (((List.range 8).map fun y =>
          ablation8x8Entry x₁ y * ablation8x8Entry x₂ y).foldl (· + ·) 0) ^ 2).foldl
          (· + ·) 0).foldl (· + ·) 0 = 8192 ∧
      ((List.range 15).all fun x =>
        ((List.range 15).map fun y => posF2_4Entry x y).foldl (· + ·) 0 == 7) = true ∧
      ((List.range 15).map fun x => ((List.range 15).map fun z =>
        ((15 : ℤ) * ((((List.range 15).map fun y =>
          posF2_4Entry x y * posF2_4Entry y z).foldl (· + ·) 0 : ℕ) : ℤ) - 49) ^ 2).foldl
          (· + ·) 0).foldl (· + ·) 0 = 50400 ∧
      ((List.range 15).map fun x₁ => ((List.range 15).map fun x₂ =>
        (((List.range 15).map fun y =>
          posF2_4Entry x₁ y * posF2_4Entry x₂ y).foldl (· + ·) 0) ^ 4).foldl
          (· + ·) 0).foldl (· + ·) 0 = 53025) :=
  ⟨sifting_core_choice_free_decide,
   roth_and_subspace_choice_free_decide,
   grid_regularity_choice_free_decide⟩

/-! ## Strictly Peano-Isolated Grand Barrier Capstone -/

section PeanoIsolatedCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- **Strictly Peano-Isolated Grand Barrier Capstone
(`spectral_sifting_nof_grand_barrier_capstone`):**
Unites the Peano-free spectral sifting, `r_3(N)`, `AlmostSubspaceInSumset`, explicit 3-party
NOF separation, `CFL '83` `Exactly-N`, and Peano-free Natural Proofs components with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and Gödelian non-collapse
unprovability (`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`).
The hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly
to this single final theorem. -/
theorem spectral_sifting_nof_grand_barrier_capstone [Entailment.Consistent Peano]
    (H : ∀ s : ℕ, 14 ≤ s → KLMRegularityDecompCert s (s ^ 2)) :
    (∀ {n : ℕ} {A : Set (Fin n → ZMod 2)} {a b : Fin n → ZMod 2},
      a ∈ A → b ∈ A → a ≠ b → ¬ ThreeAPFree A) ∧
    (∀ (cert : BohrSiftingCert) (N : ℕ), 3 ≤ N →
      (rothNumberNat N : ℝ) ≤ (N : ℝ) * Real.exp (-cert.cStep * (Real.log N) ^ (1 / 12 : ℝ))) ∧
    ((∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
      (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N) ∧
      (∀ s r : ℕ, s ≠ 0 → ∃ R : RandNOFProtocol 3 (KLMX s r) Bool,
        R.cost ≤ 5 ∧ (∀ x, R.errProb (klmNOF s r) x ≤ 1 / 3) ∧
        (∀ x, klmNOF s r x = true → R.errProb (klmNOF s r) x = 0)) ∧
      (∀ s : ℕ, 14 ≤ s → ∀ π : NOFProtocol 3 (KLMX s (s ^ 2)) Bool,
        (∀ x, π.eval x = klmNOF s (s ^ 2) x) →
        s / 2 - 7 ≤ π.cost ∧ Fintype.card (KLMX s (s ^ 2) 0) = 2 ^ (s ^ 3))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) :=
  ⟨fun {_ _ _ _} ha hb hne => f2_no_two_element_threeAPFree ha hb hne,
   fun cert N hN => kelley_meka_roth_exp_log_one_twelfth cert N hN,
   ⟨(klm24_explicit_3party_nof_separation H).1.1,
    (klm24_explicit_3party_nof_separation H).1.2,
    (klm24_explicit_3party_nof_separation H).2.1,
    (klm24_explicit_3party_nof_separation H).2.2⟩,
   razborov_rudich_natural_proofs_barrier,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩

end PeanoIsolatedCapstone

end PNP.SpectralSiftingNOFPRGAtlas
