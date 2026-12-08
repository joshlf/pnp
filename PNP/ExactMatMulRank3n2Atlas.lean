/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.AlgebrizationBarrier
import PNP.BorderSubstitutionAndSymmetryNormalForm
import PNP.GrandBarrierSynthesis
import PNP.KoszulFlatteningAnd2NCeilingAtlas
import PNP.LandsbergExactMatMulRankCore
import PNP.LandsbergOttavianiMatMulBorderLB
import PNP.LandsbergThreeNSquaredMatMulLB
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Exact Matrix-Multiplication Tensor Rank `3n² - o(n²)` & Complexity-Barriers Atlas

This zero-direct-Mathlib synthesis atlas integrates the formalization of **J. M. Landsberg's
(2014)** exact bilinear tensor-rank lower bound `R(M_{⟨n,n,n⟩}) ≥ 3n² - o(n²)` over infinite
fields (including `ℂ` and every algebraically closed field of characteristic `0`) across:

1. `PNP.LandsbergExactMatMulRankCore`: multivariate non-vanishing over infinite fields,
   affine-pencil determinant-degree sparsification (`exists_sparse_invertible_affine`,
   `exists_sparse_rank_ge_affine`), mode-1 substitution + Koszul flattening
   (`matMul_exists_dualBasis_of_decomp`, `matMul_subst_plus_koszul_lb`), the exact Schur
   complement identity for `consMatTuple 1 Y` (`rank_koszulBlock_cons_one`), affine linearity of
   the commutator-Koszul operator `Ψ_k` (`commKoszulOp_update_affine`), direct-sum additivity
   (`rank_commKoszulOp_directSum`), and sequential `2p`-step sparsification
   (`exists_sparse_koszulTuple_of_commKoszul_rank`);
2. `PNP.LandsbergThreeNSquaredMatMulLB`: characteristic-free unimodular full-rank
   commutator-Koszul witnesses (`rank_commKoszulOp_hankelCommTuple`,
   `exists_fullRank_commKoszul_of_dvd`, `exists_commKoszul_general_rem`,
   `exists_fullRank_commKoszul_p1` for all `n ≥ 2`, `exists_fullRank_commKoszul_p2` for all
   `n ≥ 3`), Landsberg (2014) Theorem 1.1 (both rectangular and square forms, unconditional for
   all `(p + 1) ∣ n`, all `n ≥ 2` at `p = 1`, all `n ≥ 3` at `p = 2`, plus the general
   no-divisibility `(p, n)` bound), the exact `n ≥ 85` crossover surpassing Bläser (1999)
   `(5/2) n² - 3n` (`landsberg14_p2_beats_blaser99_iff`, `landsberg14_crossover_boundary_84_85`),
   the strict four-tier chain `LO '15 < LM '18 < Bläser '99 < Landsberg '14 (p = 2) ≤ R(M_n)`,
   and Landsberg (2014) Theorem 1.2 in both quantitative (`3n² - 5n² / log₂ n` for `n ≥ 2¹⁶`) and
   asymptotic (`(3 - ε) n²`) forms strictly breaching the `< 2n²` Koszul border-rank ceiling;
3. Live algebraic-complexity and classical-barrier bridges:
   `PNP.LandsbergOttavianiMatMulBorderLB`, `PNP.BorderSubstitutionAndSymmetryNormalForm`,
   `PNP.KoszulFlatteningAnd2NCeilingAtlas`, `PNP.AlgebraicChasmAndVPBarrierAtlas`,
   all four Peano-free classical complexity barriers (`PNP.AlgebrizationBarrier`,
   `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`, and constructive diagonal
   separations from `PNP.WhiteBoxTableauDiagonal` / `PNP.ConstructiveKarpLipton`), and a single
   strictly isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Primary Peer-Reviewed Literature

- **J. M. Landsberg**, *"New Lower Bounds for the Rank of Matrix Multiplication"*,
  *SIAM Journal on Computing* 43(1):144–149 (2014), `doi:10.1137/120880276`.
- **Markus Bläser**, *"A `5/2 n²`-Lower Bound for the Rank of `n × n`-Matrix Multiplication over
  Arbitrary Fields"*, *40th Annual Symposium on Foundations of Computer Science (FOCS 1999)*,
  pp. 45–50, `doi:10.1109/SFFCS.1999.814576`.
- **J. M. Landsberg & Giorgio Ottaviani**, *"New lower bounds for the border rank of matrix
  multiplication"*, *Theory of Computing* 11:285–298 (2015), `doi:10.4086/toc.2015.v011a011`.
- **J. M. Landsberg & Mateusz Michałek**, *"A `2n² - log₂(n) - 1` lower bound for the border rank
  of matrix multiplication"*, *International Mathematics Research Notices* 2018(15):4722–4733
  (2018), `doi:10.1093/imrn/rnx025`.
- **John E. Hopcroft & Leslie R. Kerr**, *"On Minimizing the Number of Multiplications Necessary
  for Matrix Multiplication"*, *SIAM Journal on Applied Mathematics* 20(1):30–36 (1971),
  `doi:10.1137/0120004`.
- **Volker Strassen**, *"Gaussian Elimination is not Optimal"*, *Numerische Mathematik*
  13(4):354–356 (1969), `doi:10.1007/BF02165411`.

## Honest Open-Problem Scope

This formalization establishes exact matrix-multiplication tensor-rank lower bounds up to
`3n² - o(n²)` over infinite fields alongside the `< 2n²` Koszul border-rank ceiling and
`2n² - ⌈log₂ n⌉ - 1` Borel-fixed border-rank bounds. The matrix-multiplication exponent `ω = 2`,
super-`3n²` exact or border-rank lower bounds, `VP` versus `VNP`, and unrelativized `P` versus
`NP` remain explicitly open.
-/

namespace PNP.ExactMatMulRank3n2Atlas

open PNP.LandsbergExactMatMulRankCore
open PNP.LandsbergThreeNSquaredMatMulLB
open PNP.LandsbergOttavianiMatMulBorderLB
open PNP.BorderSubstitutionAndSymmetryNormalForm
open PNP.KoszulFlatteningAnd2NCeilingAtlas
open PNP.AlgebraicChasmAndVPBarrierAtlas

/-! ## Section 1: Substitution & Commutator-Koszul Sparsification Core (Peano-Free) -/

/-- **Substitution & Commutator-Koszul Sparsification Atlas
(`exact_matmul_subst_comm_koszul_core_atlas`, Peano-Free):**
Packages the algebraic and linear-algebraic engine of `PNP.LandsbergExactMatMulRankCore`:
1. Multivariate non-vanishing over infinite fields and sparse affine-pencil rank preservation;
2. Dual-basis extraction and the combined mode-1 substitution + Koszul flattening inequality;
3. The exact Schur complement identity `rank Φ_{k+1}(1, Y) = n · C(m, k + 1) + rank Ψ_k(Y)`,
   single-slot affine linearity of `Ψ_k`, left-unit/permutation invariance, and direct-sum
   additivity;
4. Sequential `m`-step sparsification (`exists_sparse_koszulTuple_of_commKoszul_rank`). -/
theorem exact_matmul_subst_comm_koszul_core_atlas :
    (type_of% @mvPoly_exists_eval_ne_zero_of_ne_zero) ∧
    (type_of% @exists_sparse_invertible_affine) ∧
    (type_of% @exists_sparse_rank_ge_affine) ∧
    (type_of% @exists_sparse_invertible_in_basis) ∧
    (type_of% @hasBilinearDecomp_compressMode1_drop) ∧
    (type_of% @matMul_exists_dualBasis_of_decomp) ∧
    (type_of% @matMul_subst_plus_koszul_lb) ∧
    (type_of% @rank_koszulBlock_cons_one) ∧
    (type_of% @commKoszulOp_update_affine) ∧
    (type_of% @rank_koszulBlock_leftMul_unit) ∧
    (type_of% @rank_koszulBlock_reindex) ∧
    (type_of% @rank_commKoszulOp_directSum) ∧
    (type_of% @exists_sparse_koszulTuple_of_commKoszul_rank) :=
  ⟨@mvPoly_exists_eval_ne_zero_of_ne_zero,
   @exists_sparse_invertible_affine,
   @exists_sparse_rank_ge_affine,
   @exists_sparse_invertible_in_basis,
   @hasBilinearDecomp_compressMode1_drop,
   @matMul_exists_dualBasis_of_decomp,
   @matMul_subst_plus_koszul_lb,
   @rank_koszulBlock_cons_one,
   @commKoszulOp_update_affine,
   @rank_koszulBlock_leftMul_unit,
   @rank_koszulBlock_reindex,
   @rank_commKoszulOp_directSum,
   @exists_sparse_koszulTuple_of_commKoszul_rank⟩

/-! ## Section 2: Landsberg (2014) `3n² - o(n²)` & `n ≥ 85` Crossover Atlas (Peano-Free) -/

/-- **Landsberg (2014) `3n² - o(n²)` Exact-Rank & Crossover Atlas
(`landsberg14_3n2_exact_rank_and_crossover_atlas`, Peano-Free):**
Packages every characteristic-free unimodular commutator-Koszul witness and exact bilinear-rank
lower bound from `PNP.LandsbergThreeNSquaredMatMulLB`:
1. Full-rank `Ψ_{p-1}` witnesses for all `n = p + 1`, all `(p + 1) ∣ n`, all `n ≥ 2` at `p = 1`,
   all `n ≥ 3` at `p = 2`, plus unconditional general-`(p, n)` remainder witnesses;
2. Landsberg (2014) Theorem 1.1 in rectangular, square, divisibility, `p = 1` Bläser
   (`(5/2) n² - 3n`), `p = 2` (`(8/3) n² - 17n`), and unconditional general-`(p, n)` forms;
3. Exact `n ≥ 85` crossover over Bläser (1999) (tie `17388` at `n = 84`, `17822 ≤ R(M₈₅)` at
   `n = 85`) and strict four-tier chain `LO '15 < LM '18 < Bläser '99 < Landsberg '14 ≤ R(M_n)`;
4. Landsberg (2014) Theorem 1.2 in quantitative (`3n² - 5n² / log₂ n` for `n ≥ 2¹⁶`),
   asymptotic (`(3 - ε) n²`), characteristic-`0` algebraically closed (`ℂ`), and Koszul-ceiling
   breach (`> 2n²` for all `n ≥ 26`) forms. -/
theorem landsberg14_3n2_exact_rank_and_crossover_atlas :
    (type_of% @rank_commKoszulOp_hankelCommTuple) ∧
    (type_of% @exists_fullRank_commKoszul_of_dvd) ∧
    (type_of% @exists_commKoszul_general_rem) ∧
    (type_of% @exists_fullRank_commKoszul_p1) ∧
    (type_of% @exists_fullRank_commKoszul_p2) ∧
    (type_of% @landsberg14_rect_exact_rank_of_commKoszul) ∧
    (type_of% @landsberg14_exact_rank_lb_of_fullRank) ∧
    (type_of% @landsberg14_square_exact_rank_lb_of_fullRank) ∧
    (type_of% @landsberg14_exact_rank_lb_of_dvd) ∧
    (type_of% @landsberg14_p1_blaser_lb) ∧
    (type_of% @landsberg14_p2_eight_thirds_lb) ∧
    (type_of% @landsberg14_general_unconditional_lb) ∧
    (type_of% @landsberg14_p2_beats_blaser99_iff) ∧
    (type_of% @landsberg14_crossover_boundary_84_85) ∧
    (type_of% @landsberg14_beats_blaser_lo15_lm18) ∧
    (type_of% @landsberg14_quantitative_3n2_minus_log_lb) ∧
    (type_of% @landsberg14_asymptotic_3n2_minus_little_o) ∧
    (type_of% @landsberg14_algClosed_charZero_package) ∧
    (type_of% @landsberg14_exceeds_border_koszul_2n2_ceiling) :=
  ⟨@rank_commKoszulOp_hankelCommTuple,
   @exists_fullRank_commKoszul_of_dvd,
   @exists_commKoszul_general_rem,
   @exists_fullRank_commKoszul_p1,
   @exists_fullRank_commKoszul_p2,
   @landsberg14_rect_exact_rank_of_commKoszul,
   @landsberg14_exact_rank_lb_of_fullRank,
   @landsberg14_square_exact_rank_lb_of_fullRank,
   @landsberg14_exact_rank_lb_of_dvd,
   @landsberg14_p1_blaser_lb,
   @landsberg14_p2_eight_thirds_lb,
   @landsberg14_general_unconditional_lb,
   @landsberg14_p2_beats_blaser99_iff,
   @landsberg14_crossover_boundary_84_85,
   @landsberg14_beats_blaser_lo15_lm18,
   @landsberg14_quantitative_3n2_minus_log_lb,
   @landsberg14_asymptotic_3n2_minus_little_o,
   @landsberg14_algClosed_charZero_package,
   @landsberg14_exceeds_border_koszul_2n2_ceiling⟩

/-! ## Section 3: Border-Rank, Koszul Ceiling, `VP` vs. `VNP`, & Classical Barriers (Peano-Free) -/

/-- **Border-Rank, Algebraic Chasm, & Peano-Free Classical Barrier Bridge
(`exact_matmul_border_vp_and_four_barriers_bridge`):**
Connects the exact `3n² - o(n²)` matrix-multiplication rank lower bound to:
1. `LO '15` (`2n² - n`), `LM '18` (`2n² - ⌈log₂ n⌉ - 1`), `< 2N` Koszul ceiling, `EGOW` rank
   barriers, `HK71` (`R(M₂) = 7`), Strassen `7^k`, and `Raz '03` `Ω(n² log n)`;
2. The algebraic depth-reduction chasm and `VP` vs. `VNP` barrier atlas
   (`AlgebraicChasmAndVPBarrierAtlas`);
3. All four Peano-free classical complexity barriers (`AlgebrizationBarrier`,
   `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability` for `VTC⁰` and `VNC¹`), paired with
   active-variable SAT equivalence and constructive `diagonalHardLang ∉ P/poly`. -/
theorem exact_matmul_border_vp_and_four_barriers_bridge :
    (type_of% @landsberg_ottaviani_matmul_border_rank_lb) ∧
    (type_of% @lm18_square_borel_border_rank_lb) ∧
    (type_of% @matMul_open_frontiers_scope) ∧
    (type_of% @koszul_egow_2N_ceiling_and_rank_barriers_bridge) ∧
    (type_of% @matmul_koszul_lo15_lm18_strassen_raz03_bridge) ∧
    (type_of% @vp_ne_vnp_conditional_chasm_suite) ∧
    (type_of% @algebraic_chasm_and_vp_vnp_horizon_atlas) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.WhiteBoxTableauDiagonal.satActiveVars_eq_sat) ∧
    (type_of% @PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly) :=
  ⟨@landsberg_ottaviani_matmul_border_rank_lb,
   @lm18_square_borel_border_rank_lb,
   @matMul_open_frontiers_scope,
   koszul_egow_2N_ceiling_and_rank_barriers_bridge,
   matmul_koszul_lo15_lm18_strassen_raz03_bridge,
   vp_ne_vnp_conditional_chasm_suite,
   algebraic_chasm_and_vp_vnp_horizon_atlas,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.WhiteBoxTableauDiagonal.satActiveVars_eq_sat,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Section 4: Master Peano-Free Atlas & Single Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Exact Matrix-Multiplication Rank `3n² - o(n²)` Atlas
(`exact_matmul_rank_3n2_peano_free_atlas`):**
Combines the substitution/commutator-Koszul sparsification core, Landsberg's (2014) exact
`3n² - o(n²)` and `n ≥ 85` crossover bounds, and the border-rank / `VP` vs. `VNP` / four-barrier
bridge without assuming Peano arithmetic consistency. -/
theorem exact_matmul_rank_3n2_peano_free_atlas :
    (type_of% @exact_matmul_subst_comm_koszul_core_atlas) ∧
    (type_of% @landsberg14_3n2_exact_rank_and_crossover_atlas) ∧
    (type_of% @exact_matmul_border_vp_and_four_barriers_bridge) :=
  ⟨exact_matmul_subst_comm_koszul_core_atlas,
   landsberg14_3n2_exact_rank_and_crossover_atlas,
   exact_matmul_border_vp_and_four_barriers_bridge⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone
(`exact_matmul_rank_3n2_grand_capstone`):**
The **sole** declaration across this three-module development assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
`exact_matmul_rank_3n2_peano_free_atlas` with
`PNP.KoszulFlatteningAnd2NCeilingAtlas.koszul_flattening_grand_synthesis_capstone` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, while keeping `ω = 2`,
super-`3n²` matrix-multiplication rank bounds, `VP` versus `VNP`, and unrelativized `P` versus
`NP` explicitly open. -/
theorem exact_matmul_rank_3n2_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @exact_matmul_rank_3n2_peano_free_atlas) ∧
    (type_of% @koszul_flattening_grand_synthesis_capstone) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨exact_matmul_rank_3n2_peano_free_atlas,
   koszul_flattening_grand_synthesis_capstone,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ExactMatMulRank3n2Atlas
