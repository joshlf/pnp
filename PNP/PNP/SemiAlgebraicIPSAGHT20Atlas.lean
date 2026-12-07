/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AGHTSemiAlgebraicLowerBounds
import PNP.RestrictedVsGeneralIPSSeparations

/-!
# Semialgebraic Proofs, IPS Lower Bounds, and the `τ`-Conjecture Grand Atlas (AGHT 2020 / 2024)

Capstone synthesis uniting Alekseev–Grigoriev–Hirsch–Tzameret's (AGHT) (*STOC 2020*, pp. 54–67,
`doi:10.1145/3357713.3384245`; *SIAM J. Comput.* 53(3):648–700, 2024,
`doi:10.1137/20m1374523`) framework across four pillars and linking directly into the surrounding
published `PNP.*` algebraic, multilinear, semi-algebraic, and nonnegative-rank atlases:

1. **Pillar 1 — Unified Proof Systems, Natural-Number Non-Negativity, & Projective Gadget Lifts
   (`PNP.AGHTPositivstellensatzResLinCore`):**
   - Formalizes `StaticPosProof` (`Pos_C`), `DegreeOnePosProof` (`Pos_1`), `NonnegPosProof`
     (`Pos^+`), and `ResLinProof` (`Res(lin)`), proving unconditional soundness (`staticPos_sound`,
     `staticPos_bool_sound`, `ipsLin_sound`, `degreeOnePos_sound`, `nonnegPos_sound`,
     `resLin_sound`).
   - Proves `aght_nat_nonneg_encoding` ("Can a Natural Number Be Negative?"): for arbitrary
     nonnegative weights `w_i ≥ 0` and positive offset `c > 0`, `∑ w_i x_i + c = 0` has a
     degree-`1` (`Pos_1`) refutation, a degree-`≤ 2` `StaticPosProof`, and (for integer weights)
     a zero-division Cutting Planes refutation (`HasCGRefutation 0`), while `NS`/`PC` require
     linear `Ω(n)` degree on unary `∑ x_i + 1 = 0` and `ROABP-IPS_LIN` requires exponential
     `2 ^ (n / 2)` size on binary `1 + ∑ 2^i x_i = 0`.
   - Proves `restrictCircuitByGadgets_lift_polyEq` and `aght_gadget_lift` for arbitrary
     projective block gadgets `BlockGadget R B` (`andGadget`, `or2Gadget`, `xor2Gadget`),
     projecting `LinearIPSProof`, `ROABPIPSProof`, `Depth3SPSIPSProof`, and `StaticPosProof`
     refutations of `liftCircuitByGadgets f G` down to `f`.

2. **Pillar 2 — Functional Lower-Bound Method, Cauchy Full Rank, & `τ`-Conjecture / Descartes
   Bridges (`PNP.AGHTIPSAndTauConjectureCore`):**
   - Proves `aght_functional_lb_ips_lin` (`g(x) = (f(x))⁻¹` on `{0, 1}^n` with exact
     `evalMatrix` equality against `invBoolPoly f`), `multilinear_eq_of_eq_on_bool`, and
     `aght_functional_lb_pos_c` (strict positivity `1 ≤ (-g(x)) * f(x)` and `-g(x) ≥ (f(x))⁻¹`
     when `f > 0`).
   - Proves Cauchy matrix full rank (`cauchy_matrix_full_rank`), partial-derivative vs. evaluation
     matrix rank coincidence (`partMatrix_rank_eq_evalMatrix_rank`), and exact full rank `2 ^ m`
     plus `HasAllPartitionFullRank` for `invBoolPoly (binarySubsetSumAxiom ℚ (2 * m))`
     (`binary_subset_sum_inv_full_eval_rank`).
   - Formalizes constant-free straight-line programs (`ConstFreeSLP`), `ShubSmaleTauConjecture`,
     and `RealTauBound B C`, proving:
     - **Unconditional** Descartes' sparse real-root bound `P.roots.toFinset.card ≤
       2 * P.support.card - 1` (`descartes_sparse_real_roots_le`), `k`-sparse `IPS_LIN` lower
       bound (`descartes_sparse_ips_lin_lb`), intermediate-value sign-alternation real-root lower
       bound for `StaticPosProof` (`aght_pos_sign_alternation_real_roots`), and `k`-sparse
       `Pos_C` lower bound (`descartes_sparse_pos_lb`);
     - **Explicit conditional** reductions `aght_real_tau_implies_ips_lb` (from `RealTauBound`)
       and `shubSmale_tau_implies_ips_lb` (from `ShubSmaleTauConjecture`).

3. **Pillar 3 — Knapsack `Pos_C` vs. `CP`, Multilinear/`ROABP`/Sparse `IPS_LIN`, & Nonnegative-Rank
   Lifts (`PNP.AGHTSemiAlgebraicLowerBounds`):**
   - Exact multilinearization `algCircuitToQMLPoly` preserving Boolean evaluations and formal
     degree, compiling `StaticPosProof ℚ [knapsackCircuit n k] []` into both
     `KnapsackSoSRefutation` (degree `≤ π.formalDegree`) and `PolySoSRefutation` via quadratic
     polarization (`r * f = (1 / 8) * (r + 1)^2 * (2 * f) + (1 / 8) * (r - 1)^2 * (-2 * f)`).
   - Proves `aght_knapsack_sos_degree_lb` (`2 * min (k + 1) (n - k) ≤ π.formalDegree`),
     `aght_knapsack_gadget_pos_degree_lb` (arbitrary block gadget lifts),
     `aght_knapsack_pos_exp_sparsity_lb` (unconditional `2 ^ (n / 256)` multilinear sparsity
     for unbounded-degree `StaticPosProof`), and `aght_pos_vs_cp_knapsack_contrast` against
     Cutting Planes' `5`-line `1`-division refutation and `CP ⋈_p SoS`.
   - Proves `aght_multilinear_and_roabp_ips_exp_lb`: any-order `2 ^ (n / 2)` `ROABP-IPS_LIN`,
     gadget-lifted `2 ^ m` `ROABP-IPS_LIN`, `(2 * m) ^ (Nat.log 2 (2 * m) / 256)` and
     super-polynomial `MultilinearFormula-IPS_LIN`, `2 ^ r` `MultilinAC0Circuit-IPS_LIN`, and
     unrestricted `2 ^ m` `k`-sparse `IPS_LIN` lower bounds on `binarySubsetSumAxiom ℚ`.
   - Proves `aght_pos_rank_and_nonnegRank_lift` and `aght_pos_to_low_rank_and_sos_lift`:
     strictly positive numerator matrix `posPositiveNumeratorMat ≥ 1`, Hadamard rank transfer
     (`M_pos.rank ≤ r_f * r_g`, `2 * r_g` on `binarySubsetSumAxiom`), square-term rank upper bound,
     reciprocal-rank lower bound `2 ^ m ≤ r_g * r_inv`, Yannakakis LP extension complexity lift,
     and Kaibel–Weltge's exponential `nonnegRank` vs. `rank` separation on `udisjSqMat` /
     `corrPolytope`.

4. **Pillar 4 — Surrounding Published Atlases (`aght20_pillar4_published_atlases`):**
   - Verbatim `type_of%` bridges to `fstw_restricted_ips_hierarchy_atlas`,
     `const_depth_multilinear_ry09_grand_atlas`, `semi_algebraic_incomparability_atlas`, and
     `nonnegative_juntas_glmwz16_grand_atlas`.

## Scope

- All theorems are proved over standard Lean foundations (`propext`, `Quot.sound`,
  `Classical.choice`) with zero custom axioms.
- Conditional reductions from `ShubSmaleTauConjecture` (`shubSmale_tau_implies_ips_lb`) and
  `RealTauBound B C` (`aght_real_tau_implies_ips_lb`) take those conjectures explicitly as
  hypotheses; all remaining lower bounds, separations, and Descartes sparse-root instantiations
  are unconditional.
- `aght_multilinear_formula_ips_n_pow_log_n` and `aght_constDepth_multilin_ips_lb` bound
  any `LinearIPSProof` whose primary multiplier agrees on `{0, 1}^{2 * m}` with a syntactic
  `MultilinearFormula` or `MultilinAC0Circuit`; `aght_sparse_binary_subset_sum_ips_lb` requires
  no multilinearity assumption on the primary multiplier.
- `aght_pos_sign_alternation_real_roots` assumes univariate Boolean-multiplier vanishing on `ℝ`
  and auxiliary axioms vanishing at the `R + 1` sign-alternation nodes so the system remains
  non-vacuous and sound; `aght_pos_to_low_rank_and_sos_lift` proves the reciprocal-rank
  reduction `2 ^ m ≤ r_g * r_inv` alongside Kaibel–Weltge's separation demonstrating why small
  ordinary matrix rank of `1 + ∑ s_k^2` alone does not bound nonnegative rank.

## References

- AGHT, *Semialgebraic Proofs, IPS Lower Bounds, and the `τ`-Conjecture: Can a Natural
  Number Be Negative?*, *STOC 2020*, pp. 54–67 (`doi:10.1145/3357713.3384245`);
  *SIAM J. Comput.* 53(3):648–700, 2024 (`doi:10.1137/20m1374523`).
- Michael A. Forbes, Amir Shpilka, Iddo Tzameret, and Avi Wigderson, *Proof complexity lower bounds
  from algebraic circuit complexity*, *Theory of Computing* 17(10):1–88, 2021.
- Dima Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*,
  *Comput. Complex.* 10(2):139–154, 2001.
- Ran Raz, *Multi-linear formulas for permanent and determinant are of super-polynomial size*,
  *J. ACM* 56(2):8:1–8:17, 2009.
- Ran Raz and Amir Yehudayoff, *Lower bounds and separations for constant depth multilinear
  circuits*, *Comput. Complex.* 18(2):171–207, 2009.
- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman,
  *Rectangles are nonnegative juntas*, *SIAM J. Comput.* 45(5):1835–1869, 2016.
-/

set_option maxHeartbeats 800000

namespace PNP.SemiAlgebraicIPSAGHT20Atlas

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.ROABPAndEvalDimension
open PNP.AlgebraicNaturalProofsCore
open PNP.FunctionalLowerBoundMethodIPS
open PNP.SubsetSumROABPIPSLowerBound
open PNP.MultilinearFormulaAndLogProdCore
open PNP.RazPermanentDeterminantMultilinearLB
open PNP.ConstDepthMultilinearCircuitCore
open PNP.RazYehudayoffProductDecompositionCore
open PNP.ChvatalGomoryRankCore
open PNP.KnapsackSymmetricPseudoExpCore
open PNP.KnapsackCPVsSoSIncomparability
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.GLMWZExtensionComplexityAndLogRankSep
open PNP.AGHTPositivstellensatzResLinCore
open PNP.AGHTIPSAndTauConjectureCore
open PNP.AGHTSemiAlgebraicLowerBounds

/-! ## Section 1: Pillar 1 — Unified Proof Systems, Natural-Number Non-Negativity, & Gadget Lifts -/

/-- **Pillar 1 (`aght20_pillar1_frameworks_and_gadgets`):**
Bundles unconditional soundness for `Pos_C`, `IPS_LIN`, `Pos_1`, `Pos^+`, and `Res(lin)`,
AGHT's natural-number non-negativity encoding contrast (`aght_nat_nonneg_encoding`), and
projective block-gadget substitution lifts (`restrictCircuitByGadgets_lift_polyEq`,
`aght_gadget_lift`). -/
theorem aght20_pillar1_frameworks_and_gadgets :
    type_of% @staticPos_sound ∧
    type_of% @staticPos_bool_sound ∧
    type_of% @ipsLin_sound ∧
    type_of% @degreeOnePos_sound ∧
    type_of% @nonnegPos_sound ∧
    type_of% @resLin_sound ∧
    type_of% @aght_nat_nonneg_encoding ∧
    type_of% @restrictCircuitByGadgets_lift_polyEq ∧
    type_of% @aght_gadget_lift :=
  ⟨@staticPos_sound,
   @staticPos_bool_sound,
   @ipsLin_sound,
   @degreeOnePos_sound,
   @nonnegPos_sound,
   @resLin_sound,
   @aght_nat_nonneg_encoding,
   @restrictCircuitByGadgets_lift_polyEq,
   @aght_gadget_lift⟩

/-! ## Section 2: Pillar 2 — Functional Method, Cauchy Full Rank, & `τ`-Conjecture / Descartes -/

/-- **Pillar 2 (`aght20_pillar2_functional_cauchy_and_tau`):**
Bundles AGHT's functional lower-bound method for `IPS_LIN` and `Pos_C`, Cauchy matrix full rank
and `binary_subset_sum_inv_full_eval_rank`, unconditional Descartes sparse real-root bounds for
`IPS_LIN` and `Pos_C`, and the explicit conditional `RealTauBound` and `ShubSmaleTauConjecture`
reductions. -/
theorem aght20_pillar2_functional_cauchy_and_tau :
    type_of% @aght_functional_lb_ips_lin ∧
    type_of% @aght_functional_lb_pos_c ∧
    type_of% @cauchy_matrix_full_rank ∧
    type_of% @partMatrix_rank_eq_evalMatrix_rank ∧
    type_of% @binary_subset_sum_inv_full_eval_rank ∧
    type_of% @descartes_sparse_real_roots_le ∧
    type_of% @descartes_sparse_ips_lin_lb ∧
    type_of% @aght_real_tau_implies_ips_lb ∧
    type_of% @shubSmale_tau_implies_ips_lb ∧
    type_of% @aght_pos_sign_alternation_real_roots ∧
    type_of% @descartes_sparse_pos_lb :=
  ⟨@aght_functional_lb_ips_lin,
   @aght_functional_lb_pos_c,
   @cauchy_matrix_full_rank,
   @partMatrix_rank_eq_evalMatrix_rank,
   @binary_subset_sum_inv_full_eval_rank,
   @descartes_sparse_real_roots_le,
   @descartes_sparse_ips_lin_lb,
   @aght_real_tau_implies_ips_lb,
   @shubSmale_tau_implies_ips_lb,
   @aght_pos_sign_alternation_real_roots,
   @descartes_sparse_pos_lb⟩

/-! ## Section 3: Pillar 3 — Semialgebraic, Multilinear-`IPS`, & Nonnegative-Rank Lower Bounds -/

/-- **Pillar 3 (`aght20_pillar3_semialgebraic_and_ips_lbs`):**
Bundles Knapsack `StaticPosProof → SoS` degree and exponential sparsity lower bounds vs. Cutting
Planes, unconditional `ROABP`, gadget-lifted `ROABP`, `MultilinearFormula`, `MultilinAC0Circuit`,
and `k`-sparse `IPS_LIN` lower bounds on `binarySubsetSumAxiom`, and AGHT's `Pos_C` Hadamard
rank, nonnegative-rank, Yannakakis LP extension complexity, and `SoS` lifts. -/
theorem aght20_pillar3_semialgebraic_and_ips_lbs :
    type_of% @algCircuitToQMLPoly_evalQ ∧
    type_of% @algCircuitToQMLPoly_maxDeg_le ∧
    type_of% @staticPosKnapsackToSoS_degree_le ∧
    type_of% @aght_knapsack_sos_degree_lb ∧
    type_of% @aght_knapsack_gadget_pos_degree_lb ∧
    type_of% @aght_knapsack_pos_exp_sparsity_lb ∧
    type_of% @aght_pos_vs_cp_knapsack_contrast ∧
    type_of% @evalMatrix_rank_le_support_card ∧
    type_of% @binarySubsetSum_anyOrder_evalMatrix_rank_eq ∧
    type_of% @aght_sparse_binary_subset_sum_ips_lb ∧
    type_of% @aght_multilinear_formula_ips_n_pow_log_n ∧
    type_of% @aght_multilinear_formula_ips_superpoly_lb ∧
    type_of% @aght_constDepth_multilin_ips_lb ∧
    type_of% @aght_gadget_lifted_binary_subset_sum_roabp_ips_lb ∧
    type_of% @aght_multilinear_and_roabp_ips_exp_lb ∧
    type_of% @aght_pos_rank_and_nonnegRank_lift ∧
    type_of% @aght_pos_to_low_rank_and_sos_lift :=
  ⟨@algCircuitToQMLPoly_evalQ,
   @algCircuitToQMLPoly_maxDeg_le,
   @staticPosKnapsackToSoS_degree_le,
   @aght_knapsack_sos_degree_lb,
   @aght_knapsack_gadget_pos_degree_lb,
   @aght_knapsack_pos_exp_sparsity_lb,
   @aght_pos_vs_cp_knapsack_contrast,
   @evalMatrix_rank_le_support_card,
   @binarySubsetSum_anyOrder_evalMatrix_rank_eq,
   @aght_sparse_binary_subset_sum_ips_lb,
   @aght_multilinear_formula_ips_n_pow_log_n,
   @aght_multilinear_formula_ips_superpoly_lb,
   @aght_constDepth_multilin_ips_lb,
   @aght_gadget_lifted_binary_subset_sum_roabp_ips_lb,
   @aght_multilinear_and_roabp_ips_exp_lb,
   @aght_pos_rank_and_nonnegRank_lift,
   @aght_pos_to_low_rank_and_sos_lift⟩

/-! ## Section 4: Pillar 4 — Surrounding Published Algebraic & Semialgebraic Atlases -/

/-- **Pillar 4 (`aght20_pillar4_published_atlases`):**
Verbatim `type_of%` bridges uniting the four surrounding published atlases in `PNP`:
1. `PNP.RestrictedVsGeneralIPSSeparations.fstw_restricted_ips_hierarchy_atlas` (restricted vs.
   general `IPS_LIN` separations over `ℚ`);
2. `PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas` (Raz–Yehudayoff
   constant-depth multilinear hierarchy and surrounding algebraic circuit atlases);
3. `PNP.SemiAlgebraicIncomparabilityAtlas.semi_algebraic_incomparability_atlas` (`CP ⋈_p SoS`,
   `LS ⊊_p LS₊`, `TreeSA ⊊_p SA`, and universal semi-algebraic hardness barriers); and
4. `PNP.NonnegativeJuntasGLMWZAtlas.nonnegative_juntas_glmwz16_grand_atlas` (GLMWZ conical-junta
   lifting, Yannakakis extension complexity, and Kaibel–Weltge `nonnegRank` vs. `rank` gaps). -/
theorem aght20_pillar4_published_atlases :
    type_of% @PNP.RestrictedVsGeneralIPSSeparations.fstw_restricted_ips_hierarchy_atlas ∧
    type_of% @PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas ∧
    type_of% @PNP.SemiAlgebraicIncomparabilityAtlas.semi_algebraic_incomparability_atlas ∧
    type_of% @PNP.NonnegativeJuntasGLMWZAtlas.nonnegative_juntas_glmwz16_grand_atlas :=
  ⟨PNP.RestrictedVsGeneralIPSSeparations.fstw_restricted_ips_hierarchy_atlas,
   PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas,
   PNP.SemiAlgebraicIncomparabilityAtlas.semi_algebraic_incomparability_atlas,
   PNP.NonnegativeJuntasGLMWZAtlas.nonnegative_juntas_glmwz16_grand_atlas⟩

/-! ## Section 5: Master Grand Atlas Package & Flagship Headline -/

/-- Master **AGHT Semialgebraic Proofs, IPS Lower Bounds, and `τ`-Conjecture Grand Atlas**
uniting all four pillars into a single structured theorem package. -/
structure SemiAlgebraicIPSAGHT20AtlasPackage : Prop where
  -- Pillar 1: Unified proof frameworks (`Pos_C`, `Pos_1`, `Pos^+`, `Res(lin)`), non-negativity, gadgets.
  pillar1Frameworks : type_of% @aght20_pillar1_frameworks_and_gadgets
  -- Pillar 2: Functional lower-bound method, Cauchy full rank, Descartes & `τ`-conjecture bridges.
  pillar2FunctionalTau : type_of% @aght20_pillar2_functional_cauchy_and_tau
  -- Pillar 3: Knapsack `Pos_C` vs. `CP`, multilinear/`ROABP`/sparse `IPS_LIN`, nonnegative-rank lifts.
  pillar3LowerBounds : type_of% @aght20_pillar3_semialgebraic_and_ips_lbs
  -- Pillar 4: Published surrounding algebraic, multilinear, semi-algebraic, and GLMWZ atlases.
  pillar4PublishedAtlases : type_of% @aght20_pillar4_published_atlases

/-- **Grand Unified AGHT (2020 / 2024) Semialgebraic & `IPS` Atlas
(`semi_algebraic_ips_aght20_grand_atlas`):**
Constructive witness of `SemiAlgebraicIPSAGHT20AtlasPackage` over standard Lean foundations. -/
theorem semi_algebraic_ips_aght20_grand_atlas : SemiAlgebraicIPSAGHT20AtlasPackage where
  pillar1Frameworks := aght20_pillar1_frameworks_and_gadgets
  pillar2FunctionalTau := aght20_pillar2_functional_cauchy_and_tau
  pillar3LowerBounds := aght20_pillar3_semialgebraic_and_ips_lbs
  pillar4PublishedAtlases := aght20_pillar4_published_atlases

/-- **Elementary Flagship Headline (`aght20_ips_semialgebraic_headline`):**
Flat projection of the core unconditional and explicit conditional consequences:
1. **Knapsack `Pos_C` vs. Cutting Planes:** `5`-line `1`-division `CP` vs. linear formal degree
   `2 * min (k + 1) (n - k)` and exponential unbounded-degree sparsity `2 ^ (n / 256)` for
   `StaticPosProof ℚ [knapsackCircuit] []`, together with `CP ⋈_p SoS`;
2. **Unconditional Restricted-`IPS_LIN` Lower Bounds on `∑ 2^i x_i + 1 = 0`:** any-order and
   gadget-lifted `2 ^ m` `ROABP-IPS_LIN`, `(2 * m) ^ Ω(log (2 * m))` `MultilinearFormula-IPS_LIN`,
   `2 ^ r` `MultilinAC0Circuit-IPS_LIN`, and unrestricted `2 ^ m` `k`-sparse `IPS_LIN`;
3. **Unconditional Descartes Sparse Root Bounds & Conditional Shub–Smale `τ`-Conjecture Bridge:**
   `P.roots.toFinset.card ≤ 2 * P.support.card - 1` (instantiating sparse `IPS_LIN` and `Pos_C`
   lower bounds) and explicit conditional `ShubSmaleTauConjecture → 2 ^ n ≤ (2 * S.size + 5) ^ c`
   on `binarySubsetSumAxiom ℚ n`;
4. **`Pos_C` Hadamard Rank, Reciprocal-Rank, & Yannakakis LP Extension Complexity Lift:**
   `M_pos.rank ≤ 2 * r_g` and `2 ^ m ≤ r_g * r_inv` on `binarySubsetSumAxiom`, Yannakakis
   `M_pos.rank ≤ s + 1`, and Kaibel–Weltge's exponential `nonnegRank` vs. `rank` separation. -/
theorem aght20_ips_semialgebraic_headline :
    ((∀ n k : Nat, (knapsackCPProof n k).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n k)) ∧
      (∀ {n k : Nat}, k < n → ∀ π : StaticPosProof ℚ [knapsackCircuit n k] [],
        2 * min (k + 1) (n - k) ≤ π.formalDegree) ∧
      (∀ {n : Nat}, 256 ≤ n → ∀ π : StaticPosProof ℚ [knapsackCircuit n (n / 2)] [],
        2 ^ (n / 256) ≤ 2 * posMultilinearSparsity π + 2) ∧
      PolyPIncomparable polyCPSystem polySoSSystem) ∧
    ((∀ (m B : Nat) (G : Fin (2 * m) → BlockGadget ℚ B)
        (π : ROABPIPSProof ℚ [liftCircuitByGadgets (binarySubsetSumAxiom ℚ (2 * m)) G]),
        2 ^ m ≤ π.size) ∧
      (∀ {m : Nat}, razThreshold ≤ 2 * m →
        ∀ (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
          (Φ : MultilinearFormula ℚ (2 * m)),
          (∀ a : Fin (2 * m) → Bool,
            MvPolynomial.eval (boolVec a) Φ.toMvPoly =
              (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) →
          (2 * m) ^ (Nat.log 2 (2 * m) / 256) ≤ Φ.size) ∧
      (∀ {m d r : Nat}, ryA m d ≤ r → 3 * (11 * r) ^ (d + 1) ≤ m →
        ∀ (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)])
          (C : MultilinAC0Circuit ℚ (2 * m)), C.prodDepth C.output ≤ d + 1 →
          (∀ a : Fin (2 * m) → Bool,
            MvPolynomial.eval (boolVec a) C.eval =
              (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a)) →
          2 ^ r ≤ C.size + 1) ∧
      (∀ (m : Nat) (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ (2 * m)]),
        2 ^ m ≤ (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly.support.card)) ∧
    ((∀ (P : Polynomial ℝ), P ≠ 0 → P.roots.toFinset.card ≤ 2 * P.support.card - 1) ∧
      (ShubSmaleTauConjecture →
        ∀ {n : Nat} (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ n])
          (S : ConstFreeSLP) (D : ℚ), D ≠ 0 →
          (∀ a : Fin n → Bool,
            (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a) =
              ((S.evalPoly.eval (∑ i : Fin n, (2 : ℤ) ^ i.val * if a i then 1 else 0) : ℤ) : ℚ) /
                D) →
          ∃ c : Nat, 1 ≤ c ∧ 2 ^ n ≤ (2 * S.size + 5) ^ c)) ∧
    ((∀ {m r_g : Nat} (π : StaticPosProof ℚ [binarySubsetSumAxiom ℚ (2 * m)] [])
        (σ : VarOrder (2 * m)),
        HasFactorRank (evalMatrix σ (t := m) (π.axMults[0]'(by rw [π.axLen]; simp)).toMvPoly) r_g →
        (posPositiveNumeratorMat π σ m).rank ≤ 2 * r_g ∧
        ∀ {r_inv : Nat},
          HasFactorRank (Matrix.of fun u v => (posPositiveNumeratorMat π σ m u v)⁻¹) r_inv →
          2 ^ m ≤ r_g * r_inv) ∧
      (∀ n : Nat,
        (udisjSqMat n ℚ).rank ≤ n ^ 2 + 1 ∧
        (∀ r : Nat, HasNonnegRank (udisjSqMat n ℚ) r → 3 ^ n ≤ r * 2 ^ n) ∧
        (∀ s : Nat, LPExtension (corrPolytope n ℚ) s → 3 ^ n ≤ (s + 1) * 2 ^ n))) := by
  refine ⟨⟨aght_pos_vs_cp_knapsack_contrast.1,
      aght_pos_vs_cp_knapsack_contrast.2.1,
      fun hn π => (aght_pos_vs_cp_knapsack_contrast.2.2.1 hn π).2,
      aght_pos_vs_cp_knapsack_contrast.2.2.2.2.1⟩,
    ⟨aght_multilinear_and_roabp_ips_exp_lb.2.1,
      aght_multilinear_and_roabp_ips_exp_lb.2.2.1,
      aght_multilinear_and_roabp_ips_exp_lb.2.2.2.1,
      aght_multilinear_and_roabp_ips_exp_lb.2.2.2.2⟩,
    ⟨fun _ hP => descartes_sparse_real_roots_le hP,
      fun htau {_} π S D hD hS => shubSmale_tau_implies_ips_lb htau π S D hD hS⟩,
    ⟨aght_pos_to_low_rank_and_sos_lift.2.2.1,
      aght_pos_to_low_rank_and_sos_lift.2.2.2.2⟩⟩

end PNP.SemiAlgebraicIPSAGHT20Atlas
