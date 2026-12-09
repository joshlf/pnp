/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Alekseev21ExtPCRadicalCore
import PNP.Alekseev21RationalToIntClearingLB
import PNP.Alekseev21ResLinSimulationCore
import PNP.AGHTPositivstellensatzResLinCore
import PNP.SemiAlgebraicIPSAGHT20Atlas
import PNP.PolynomialCalculusSizeDegreeAtlas
import PNP.FLMNVPCRVsPCSeparation
import PNP.PolynomialCalculusLiftingAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Extended Polynomial Calculus with Radical Rule and `Res(lin)` Binary Value Principle Atlas

Capstone synthesis of Yaroslav Alekseev's *A Lower Bound for Polynomial Calculus with Extension
Rule* (*CCC 2021*, LIPIcs Vol. 200, Art. 21, pp. 21:1–21:18,
`https://doi.org/10.4230/LIPIcs.CCC.2021.21`) across three core modules and surrounding published
algebraic, semi-algebraic, and complexity-theoretic barrier atlases:

1. **Pillar 1 — Integer `Ext-PC_ℤ^sqrt` Semantics, Primorial Lower Bound, and Theorem 9
   (`PNP.Alekseev21ExtPCRadicalCore`):**
   - Formalizes binary bit-size measures (`natBitLen`, `intBitSize`, `ratBitSize`, `intPolyBitSize`,
     `ratPolyBitSize`), the Binary Value Principle `BVP_n` (`1 + ∑_{i < n} 2^i x_i = 0`,
     `x_i^2 - x_i = 0`), acyclic extension calculus `ExtPCDeriv` / `ExtPCRefutation` (parameterized
     by `allowSqrt : Bool`), and `IsSigmaPiSigma` affine extensions.
   - Proves unconditional soundness (`extPCDeriv_sound`, `extPCRefutation_sound`), the radical
     prime-divisibility invariant (`p ∣ M` for every prime `p ≤ 2^n`, via the `0 ≤ k < 2^n` Boolean
     witness `1 + k = p`), the square-root-free full-divisibility invariant (`d ∣ M` for all
     `1 ≤ d ≤ 2^n`), and an explicit `n = 2`, `M = 6` (`4 ∤ 6`) witness separating radical and
     radical-free divisibility (`bvp2_sqrt_vs_noSqrt_prime_power_contrast`).
   - Proves the self-contained elementary Erdős–Chebyshev central-binomial primorial bound
     `2 ^ (2 ^ (n - 1)) ≤ primorial (2 ^ n)` for all `n ≥ 1`, establishing **Alekseev Theorem 9**
     (`alekseev21_thm9_extPCInt_sqrt_bvp_lb`): every `Ext-PC_ℤ^sqrt` refutation of `BVP_n` has
     bit-size at least `2 ^ (n - 1)`.

2. **Pillar 2 — Rational-to-Integer Denominator Clearing, Theorem 11, and Theorem 22
   (`PNP.Alekseev21RationalToIntClearingLB`):**
   - Formalizes unused-extension zeroing (`zeroUnusedExtDeriv`), `2 × 2`-minor Cramer rational
     re-parametrization (`cramer_linComb_reparam`, `cramerReparamDeriv`), and a linear-length
     (`≤ 2s`) per-line denominator-clearing compiler (`ratToInt_extPC_clearing`) supporting
     arbitrary non-square denominators via `scale_sq = D_k * (M')^2`.
   - Proves **Alekseev Theorem 11** (`alekseev21_thm11_extPCRat_sqrt_bvp_lb`) for EVERY `n ≥ 1`
     against BOTH charged full bit-size (`2 ^ (n - 1) ≤ ρ.ratSizeFull`) AND uncharged line-only
     bit-size (`2 ^ (n - 1) ≤ 5 * ρ.ratSizeLines ^ 2` and `2 ^ ((n - 1) / 2) ≤ 3 * ρ.ratSizeLines`).
   - Proves **Alekseev Theorem 22** (`alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb`): without the
     radical rule, deriving `BVP_n` from `(BVP_n)^2` requires `2 ^ Ω(n)` bit-size (`Size_full` and
     `Size_lines`), contrasted against an explicit 2-step `Ext-PC_ℚ^sqrt` derivation
     (`bvpSq_to_bvp_sqrt_two_step_size`).

3. **Pillar 3 — `Res(lin)` Simulations (`Res-Lin_B`, `Res-Lin_U`), Lemma 20, Theorem 17, Theorem 19,
   and Corollary 2 / Theorem 21 (`PNP.Alekseev21ResLinSimulationCore`):**
   - Extends `PNP.AGHTPositivstellensatzResLinCore.ResLinProof` with explicit duplicate-literal
     contraction (`ResLinContractProof`), soundness (`resLinContract_sound`), faithful embedding
     (`resLinProofToContract_spec`), and exact binary/unary bit-size measures accounting for the
     constant term `|a_0|`.
   - Proves **Alekseev Theorem 17** (`alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB`):
     `Ext-PC_ℚ^sqrt` (with affine `IsSigmaPiSigma` extensions) polynomially simulates `Res-Lin_B`
     even against uncharged line-only size `π.binarySizeLines`, via Cramer re-parametrization on
     linear-combination steps.
   - Derives **Alekseev Corollary 2 / Theorem 21** (`alekseev21_cor2_thm21_resLinB_bvp_exp_lb` and
     `alekseev21_aght_resLin_bvp_exp_lb`): exponential `2 ^ Ω(n)` bit-size lower bounds on `BVP_n`
     for both `ResLinContractProof ℤ [bvpLinEq n]` and `AGHTPositivstellensatzResLinCore.ResLinProof
     ℤ [bvpLinEq n]`.
   - Proves **Alekseev Lemma 20** (`alekseev21_lem20_sum_product_dp`) via a self-contained unit-`±1`
     `O(ab)` dynamic-programming grid and **Alekseev Theorem 19**
     (`alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU`): square-root-free `ΣΠΣ-PC_ℚ`
     polynomially simulates unary `Res-Lin_U` against uncharged line-only unary size
     `π.unarySizeLines`.

4. **Cross-Paradigm Contrast and Four-Barrier Synthesis:**
   - Contrasts `Ext-PC_ℚ^sqrt`, `ΣΠΣ-PC_ℚ`, and `Res-Lin_B` on `BVP_n` against AGHT's degree-1
     `Pos_1`, degree-2 `StaticPosProof`, and rank-0 Cutting Planes refutations, restricted
     `IPS_LIN` (`ROABP`, `MultilinearFormula`, `MultilinAC0Circuit`, `k`-sparse) lower bounds, and
     degree/lifting `PC`/`PCR` atlases.
   - Couples the Peano-free master atlas with all four complexity-theoretic barrier fences
     (relativization/algebrization, Razborov–Rudich natural proofs, Pich `VTC⁰`/`VNC¹`
     unprovability, and choice-free constructive separations), isolating the single
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption strictly to the final
     grand capstone.

## Scope

- All theorems in the Peano-free master atlas rely strictly on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero custom axioms and zero Peano consistency hypotheses.
- Only the final theorem `extPC_radical_and_resLin_bvp_grand_capstone` assumes
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in order to pair the Peano-free
  atlas with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References

- Yaroslav Alekseev, *A Lower Bound for Polynomial Calculus with Extension Rule*, *36th
  Computational Complexity Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 21, pp. 21:1–21:18, 2021
  (`https://doi.org/10.4230/LIPIcs.CCC.2021.21`).
- Yaroslav Alekseev, Dima Grigoriev, Edward A. Hirsch, and Iddo Tzameret, *Semialgebraic Proofs,
  IPS Lower Bounds, and the `τ`-Conjecture: Can a Natural Number Be Negative?*, *STOC 2020*,
  pp. 54–67 (`doi:10.1145/3357713.3384245`); *SIAM J. Comput.* 53(3):648–700, 2024
  (`doi:10.1137/20m1374523`).
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall, *Lower bounds for the polynomial calculus and
  the Gröbner basis algorithm*, *Comput. Complex.* 8(2):127–144, 1999.
- Yuval Filmus, Massimo Lauria, Mladen Mikša, Jakob Nordström, and Marc Vinyals, *Towards an
  understanding of polynomial calculus: new separations and lower bounds*, *ICALP 2013*, LNCS
  Vol. 7965, pp. 437–448, 2013.
-/

namespace PNP.ExtPCRadicalAndResLinBVPAtlas

open PNP.Alekseev21ExtPCRadicalCore
open PNP.Alekseev21RationalToIntClearingLB
open PNP.Alekseev21ResLinSimulationCore
open PNP.AGHTPositivstellensatzResLinCore

/-! ## Section 1: Pillar 1 — Integer `Ext-PC_ℤ^sqrt` Radical Core & Theorem 9 -/

/-- **Pillar 1 (`alekseev21_pillar1_extPCInt_radical_core`):**
Bundles unconditional soundness of `Ext-PC` (`allowSqrt ∈ {false, true}`), unsatisfiability of
`BVP_n`, prime-divisibility invariants with and without `.sqrt`, the explicit `n = 2`, `M = 6`
(`4 ∤ 6`) prime-power negative control, the elementary Erdős–Chebyshev central-binomial primorial
lower bound `2 ^ (2 ^ (n - 1)) ≤ primorial (2 ^ n)`, and Alekseev Theorem 9
(`alekseev21_thm9_extPCInt_sqrt_bvp_lb`). -/
theorem alekseev21_pillar1_extPCInt_radical_core :
    (type_of% @bvpAxioms_unsat) ∧
    (type_of% @extPCDeriv_sound) ∧
    (type_of% @extPCRefutation_sound) ∧
    (type_of% @extPCInt_bvp_prime_dvd_finalConst) ∧
    (type_of% @extPCInt_bvp_prime_dvd_natAbs) ∧
    (type_of% @extPCInt_noSqrt_bvp_all_dvd_finalConst) ∧
    (type_of% @extPCInt_noSqrt_bvpSq_dvd_mult) ∧
    (type_of% @bvp2_sqrt_vs_noSqrt_prime_power_contrast) ∧
    (type_of% @centralBinom_le_pow_smallPrimes_mul_primorial) ∧
    (type_of% @two_pow_two_pow_le_primorial_factor) ∧
    (type_of% @two_pow_half_pow_le_primorial) ∧
    (type_of% @alekseev21_thm9_extPCInt_sqrt_bvp_lb) :=
  ⟨@bvpAxioms_unsat,
   @extPCDeriv_sound,
   @extPCRefutation_sound,
   @extPCInt_bvp_prime_dvd_finalConst,
   @extPCInt_bvp_prime_dvd_natAbs,
   @extPCInt_noSqrt_bvp_all_dvd_finalConst,
   @extPCInt_noSqrt_bvpSq_dvd_mult,
   @bvp2_sqrt_vs_noSqrt_prime_power_contrast,
   @centralBinom_le_pow_smallPrimes_mul_primorial,
   @two_pow_two_pow_le_primorial_factor,
   @two_pow_half_pow_le_primorial,
   @alekseev21_thm9_extPCInt_sqrt_bvp_lb⟩

/-! ## Section 2: Pillar 2 — Rational-to-Integer Clearing, Theorem 11, & Theorem 22 -/

/-- **Pillar 2 (`alekseev21_pillar2_rat_to_int_clearing_and_lbs`):**
Bundles unused-extension zeroing (`zeroUnusedExtDeriv`), Cramer `2 × 2`-minor rational
re-parametrization (`cramer_linComb_reparam`, `cramerReparamDeriv`), linear-length (`≤ 2s`)
denominator clearing (`ratToInt_extPC_clearing`), Alekseev Theorem 11 (both `Size_full` and
`Size_lines` exponential lower bounds on `BVP_n` for `Ext-PC_ℚ^sqrt`), and Alekseev Theorem 22
(`Ext-PC_ℚ` without `.sqrt` on `(BVP_n)^2 ⊢ BVP_n`) paired with the explicit 2-step `Ext-PC_ℚ^sqrt`
upper bound (`bvpSq_to_bvp_sqrt_two_step_size`). -/
theorem alekseev21_pillar2_rat_to_int_clearing_and_lbs :
    (type_of% @zeroUnusedExtDefs_acyclic) ∧
    (type_of% @zeroUnusedExtDeriv_lines) ∧
    (type_of% @zeroUnused_extDef_denProd_dvd_lineDenProd) ∧
    (type_of% @cramer_linComb_reparam) ∧
    (type_of% @cramerReparamDeriv_lines) ∧
    (type_of% @cramerReparamDeriv_scalarDenProd_le) ∧
    (type_of% @exists_scaled_intExtDefs) ∧
    (type_of% @ratToInt_extPC_clearing) ∧
    (type_of% @alekseev21_thm11_extPCRat_sqrt_bvp_lb) ∧
    (type_of% @alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb) ∧
    (type_of% @bvpSq_to_bvp_sqrt_two_step_size) :=
  ⟨@zeroUnusedExtDefs_acyclic,
   @zeroUnusedExtDeriv_lines,
   @zeroUnused_extDef_denProd_dvd_lineDenProd,
   @cramer_linComb_reparam,
   @cramerReparamDeriv_lines,
   @cramerReparamDeriv_scalarDenProd_le,
   @exists_scaled_intExtDefs,
   @ratToInt_extPC_clearing,
   @alekseev21_thm11_extPCRat_sqrt_bvp_lb,
   @alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb,
   @bvpSq_to_bvp_sqrt_two_step_size⟩

/-! ## Section 3: Pillar 3 — `Res(lin)` Simulations & Lower Bounds (Thm 17, Cor 2 / Thm 21, Lem 20, Thm 19) -/

/-- **Pillar 3 (`alekseev21_pillar3_resLin_simulations_and_lbs`):**
Bundles contraction-equipped `Res(lin)` soundness, faithful embedding of
`PNP.AGHTPositivstellensatzResLinCore.ResLinProof`, binary/unary size monotonicity, Alekseev
Theorem 17 (`Ext-PC_ℚ^sqrt ≥_p Res-Lin_B`), Corollary 2 / Theorem 21 exponential `BVP_n` lower
bounds for both `ResLinContractProof` and `AGHTPositivstellensatzResLinCore.ResLinProof`,
self-contained unit-`±1` `O(ab)` Lemma 20 DP grid (`alekseev21_lem20_sum_product_dp`), and Alekseev
Theorem 19 (`ΣΠΣ-PC_ℚ ≥_p Res-Lin_U` without `.sqrt`). -/
theorem alekseev21_pillar3_resLin_simulations_and_lbs :
    (type_of% @resLinContract_sound) ∧
    (type_of% @resLinProofToContract_spec) ∧
    (type_of% @resLinContract_size_monotone) ∧
    (type_of% @linEqToPoly_bvpLinEq) ∧
    (type_of% @resLinAxiomsToExtPC_bvp) ∧
    (type_of% @simulate_nonContract_step) ∧
    (type_of% @alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB) ∧
    (type_of% @alekseev21_cor2_thm21_resLinB_bvp_exp_lb) ∧
    (type_of% @alekseev21_aght_resLin_bvp_exp_lb) ∧
    (type_of% @alekseev21_lem20_sum_product_dp) ∧
    (type_of% @alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU) :=
  ⟨@resLinContract_sound,
   @resLinProofToContract_spec,
   @resLinContract_size_monotone,
   @linEqToPoly_bvpLinEq,
   @resLinAxiomsToExtPC_bvp,
   @simulate_nonContract_step,
   @alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB,
   @alekseev21_cor2_thm21_resLinB_bvp_exp_lb,
   @alekseev21_aght_resLin_bvp_exp_lb,
   @alekseev21_lem20_sum_product_dp,
   @alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU⟩

/-! ## Section 4: Flat Flagship Headline & Cross-Paradigm Algebraic Proof-Complexity Bridges -/

/-- **Elementary Flagship Headline (`alekseev21_extPC_radical_resLin_headline`):**
Explicit flat projection of Alekseev's five core results for every `n ≥ 1`:
1. **Theorem 9 (`Ext-PC_ℤ^sqrt` on `BVP_n`):** `2 ^ (n - 1) ≤ ρ.intSizeLines` and
   `2 ^ (n - 1) ≤ ρ.intSizeFull`, together with the `n = 2`, `M = 6` (`4 ∤ 6`) prime-power
   contrast;
2. **Theorem 11 (`Ext-PC_ℚ^sqrt` on `BVP_n`):** `2 ^ (n - 1) ≤ ρ.ratSizeFull` and
   `2 ^ ((n - 1) / 2) ≤ 3 * ρ.ratSizeLines`;
3. **Theorem 22 vs. 2-step `√` (`(BVP_n)^2 ⊢ BVP_n`):** `2 ^ (n - 1) ≤ d.ratSizeFull` and
   `2 ^ ((n - 1) / 2) ≤ 3 * d.ratSizeLines` without `.sqrt`, contrasted against an explicit
   `2`-step `Ext-PC_ℚ^sqrt` derivation of exact bit-size
   `ratPolyBitSize (bvpPoly ℚ n ^ 2) + ratPolyBitSize (bvpPoly ℚ n)`;
4. **Theorem 17 & Corollary 2 / Theorem 21 (`Res-Lin_B` on `BVP_n`):** `Ext-PC_ℚ^sqrt`
   p-simulates `Res-Lin_B`, forcing `2 ^ ((n - 1) / 3) ≤ 11 * (π.binarySizeLines + 1)` for every
   `ResLinContractProof ℤ [bvpLinEq n]` and every `AGHTPositivstellensatzResLinCore.ResLinProof
   ℤ [bvpLinEq n]`;
5. **Theorem 19 (`ΣΠΣ-PC_ℚ ≥_p Res-Lin_U`):** square-root-free `ΣΠΣ-PC_ℚ` p-simulates unary
   `Res-Lin_U` with bit-size `≤ 50000 * (π.unarySizeLines + 1) ^ 5`. -/
theorem alekseev21_extPC_radical_resLin_headline :
    ((∀ {n : Nat}, 1 ≤ n → ∀ ρ : ExtPCRefutation ℤ true (bvpAxioms ℤ n),
        2 ^ (n - 1) ≤ ρ.intSizeLines ∧ 2 ^ (n - 1) ≤ ρ.intSizeFull) ∧
      ((bvp2_sqrt_refutation_six.finalConst = 6 ∧
          ¬ ((4 : ℤ) ∣ bvp2_sqrt_refutation_six.finalConst)) ∧
        ∀ ρ : ExtPCRefutation ℤ false (bvpAxioms ℤ 2), (4 : ℤ) ∣ ρ.finalConst)) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ ρ : ExtPCRefutation ℚ true (bvpAxioms ℚ n),
      2 ^ (n - 1) ≤ ρ.ratSizeFull ∧ 2 ^ (n - 1) ≤ 5 * ρ.ratSizeLines ^ 2 ∧
      2 ^ ((n - 1) / 2) ≤ 3 * ρ.ratSizeLines) ∧
    ((∀ {n : Nat}, 1 ≤ n → ∀ d : ExtPCDeriv ℚ false (bvpSqAxioms ℚ n) (bvpPoly ℚ n),
        2 ^ (n - 1) ≤ d.ratSizeFull ∧ 2 ^ (n - 1) ≤ 5 * d.ratSizeLines ^ 2 ∧
        2 ^ ((n - 1) / 2) ≤ 3 * d.ratSizeLines) ∧
      (∀ n : Nat, (bvpSq_to_bvp_sqrt_two_step_deriv n).steps.length = 2 ∧
        (bvpSq_to_bvp_sqrt_two_step_deriv n).ratSizeFull =
          ratPolyBitSize (bvpPoly ℚ n ^ 2) + ratPolyBitSize (bvpPoly ℚ n))) ∧
    ((∀ {n : Nat} {axioms : List (LinEq ℤ n)} (π : ResLinContractProof ℤ axioms),
        ∃ ρ : ExtPCRefutation ℚ true (resLinAxiomsToExtPC axioms),
          IsSigmaPiSigma ρ.deriv.extDefs ∧ ρ.ratSizeFull ≤ 1200 * (π.binarySizeLines + 1) ^ 3) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ π : ResLinContractProof ℤ [bvpLinEq n],
        2 ^ (n - 1) ≤ 1200 * (π.binarySizeLines + 1) ^ 3 ∧
        2 ^ ((n - 1) / 3) ≤ 11 * (π.binarySizeLines + 1)) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ π : ResLinProof ℤ [bvpLinEq n],
        2 ^ (n - 1) ≤ 1200 * ((resLinProofToContract π).binarySizeLines + 1) ^ 3 ∧
        2 ^ ((n - 1) / 3) ≤ 11 * ((resLinProofToContract π).binarySizeLines + 1))) ∧
    (∀ {n : Nat} {axioms : List (LinEq ℤ n)} (π : ResLinContractProof ℤ axioms),
      ∃ ρ : SigmaPiSigmaRefutation ℚ (resLinAxiomsToExtPC axioms),
        ρ.ref.ratSizeFull ≤ 50000 * (π.unarySizeLines + 1) ^ 5) := by
  refine ⟨⟨fun hn ρ => (alekseev21_thm9_extPCInt_sqrt_bvp_lb hn ρ).2.2.2.2,
      bvp2_sqrt_vs_noSqrt_prime_power_contrast⟩,
    fun hn ρ => alekseev21_thm11_extPCRat_sqrt_bvp_lb hn ρ,
    ⟨fun hn d => alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb hn d,
      bvpSq_to_bvp_sqrt_two_step_size⟩,
    ⟨fun π => alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB π,
      fun hn π => ⟨(alekseev21_cor2_thm21_resLinB_bvp_exp_lb hn π).1,
        (alekseev21_cor2_thm21_resLinB_bvp_exp_lb hn π).2.1⟩,
      fun hn π => ⟨(alekseev21_aght_resLin_bvp_exp_lb hn π).1,
        (alekseev21_aght_resLin_bvp_exp_lb hn π).2.1⟩⟩,
    fun π => alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU π⟩

/-- **Cross-Paradigm `BVP_n` Contrast & Published Algebraic/Semi-Algebraic Atlases
(`bvp_cross_paradigm_and_algebraic_atlases`):**
Places Alekseev's bit-size lower bounds for Extended-Frege-simulating `Ext-PC_ℚ^sqrt` and
`Res-Lin_B` on `BVP_n` directly alongside:
1. AGHT's semialgebraic upper bounds (`Pos_1`, degree-2 `StaticPosProof`, rank-0 Cutting Planes)
   and functional/`ROABP`/`Multilinear`/`Sparse` `IPS_LIN` lower bounds on `binarySubsetSumAxiom`
   (`aght_nat_nonneg_encoding`, `binarySubsetSumAxiom_eq_natNonneg`,
   `semi_algebraic_ips_aght20_grand_atlas`, `aght20_ips_semialgebraic_headline`);
2. Classical degree-based `PC`/`PCR` size-degree tradeoffs (`polynomial_calculus_size_degree_grand_atlas`),
   strict `PC < PCR` and `Res` incomparability (`algebraic_strict_hierarchy_and_res_incomp`), and
   `XOR`-substitution `PCR` size lifting (`flmnv_xorSubst_pcr_size_lb`,
   `polynomial_calculus_lifting_grand_atlas`). -/
theorem bvp_cross_paradigm_and_algebraic_atlases :
    (type_of% @aght_nat_nonneg_encoding) ∧
    (type_of% @binarySubsetSumAxiom_eq_natNonneg) ∧
    (type_of% @PNP.SemiAlgebraicIPSAGHT20Atlas.semi_algebraic_ips_aght20_grand_atlas) ∧
    (type_of% @PNP.SemiAlgebraicIPSAGHT20Atlas.aght20_ips_semialgebraic_headline) ∧
    (type_of% @PNP.PolynomialCalculusSizeDegreeAtlas.polynomial_calculus_size_degree_grand_atlas) ∧
    (type_of% @PNP.FLMNVPCRVsPCSeparation.algebraic_strict_hierarchy_and_res_incomp) ∧
    (type_of% @PNP.FLMNVPCRVsPCSeparation.flmnv_xorSubst_pcr_size_lb) ∧
    (type_of% @PNP.PolynomialCalculusLiftingAtlas.polynomial_calculus_lifting_grand_atlas) :=
  ⟨@aght_nat_nonneg_encoding,
   @binarySubsetSumAxiom_eq_natNonneg,
   @PNP.SemiAlgebraicIPSAGHT20Atlas.semi_algebraic_ips_aght20_grand_atlas,
   @PNP.SemiAlgebraicIPSAGHT20Atlas.aght20_ips_semialgebraic_headline,
   @PNP.PolynomialCalculusSizeDegreeAtlas.polynomial_calculus_size_degree_grand_atlas,
   @PNP.FLMNVPCRVsPCSeparation.algebraic_strict_hierarchy_and_res_incomp,
   @PNP.FLMNVPCRVsPCSeparation.flmnv_xorSubst_pcr_size_lb,
   @PNP.PolynomialCalculusLiftingAtlas.polynomial_calculus_lifting_grand_atlas⟩

/-! ## Section 5: Peano-Free Four-Barrier Fence, Master Atlas, & Isolated Peano Capstone -/

/-- **Peano-Free Four-Barrier Fence (`extPC_radical_resLin_four_barriers_peano_free`):**
Couples the relativization/algebrization synthesis, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumption. -/
theorem extPC_radical_resLin_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **Extended Polynomial Calculus with Radical Rule and `Res(lin)` BVP Atlas** package
uniting Pillars 1–3, the flat headline theorem, cross-paradigm algebraic/semi-algebraic atlases, and
the Peano-free four-barrier fence. -/
structure ExtPCRadicalAndResLinBVPAtlasPackage : Prop where
  -- Pillar 1: Integer `Ext-PC_ℤ^sqrt` soundness, primorial bound, `M = 6` contrast, and Theorem 9.
  pillar1ExtPCIntCore : type_of% @alekseev21_pillar1_extPCInt_radical_core
  -- Pillar 2: Rational-to-integer clearing, Cramer re-parametrization, Theorem 11, and Theorem 22.
  pillar2ClearingAndLBs : type_of% @alekseev21_pillar2_rat_to_int_clearing_and_lbs
  -- Pillar 3: `Res(lin)` contraction soundness, Theorem 17, Corollary 2 / Theorem 21, Lemma 20, Theorem 19.
  pillar3ResLinSimulations : type_of% @alekseev21_pillar3_resLin_simulations_and_lbs
  -- Flat headline projection of Theorems 9, 11, 17, 19, 21, 22, and Corollary 2.
  headline : type_of% @alekseev21_extPC_radical_resLin_headline
  -- Cross-paradigm `BVP_n` contrast and published AGHT / `PC` / `PCR` / lifting atlases.
  crossParadigmAtlases : type_of% @bvp_cross_paradigm_and_algebraic_atlases
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @extPC_radical_resLin_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`extPC_radical_and_resLin_bvp_peano_free_master_atlas`):**
Constructive witness of `ExtPCRadicalAndResLinBVPAtlasPackage` over standard Lean foundations with
zero Peano consistency assumption. -/
theorem extPC_radical_and_resLin_bvp_peano_free_master_atlas :
    ExtPCRadicalAndResLinBVPAtlasPackage where
  pillar1ExtPCIntCore := alekseev21_pillar1_extPCInt_radical_core
  pillar2ClearingAndLBs := alekseev21_pillar2_rat_to_int_clearing_and_lbs
  pillar3ResLinSimulations := alekseev21_pillar3_resLin_simulations_and_lbs
  headline := alekseev21_extPC_radical_resLin_headline
  crossParadigmAtlases := bvp_cross_paradigm_and_algebraic_atlases
  fourBarriersPeanoFree := extPC_radical_resLin_four_barriers_peano_free

/-- **Isolated Peano-Conditional Grand Capstone (`extPC_radical_and_resLin_bvp_grand_capstone`):**
The sole theorem in the Alekseev `Ext-PC^sqrt` / `Res(lin)` suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the full four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem extPC_radical_and_resLin_bvp_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @extPC_radical_and_resLin_bvp_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@extPC_radical_and_resLin_bvp_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ExtPCRadicalAndResLinBVPAtlas
