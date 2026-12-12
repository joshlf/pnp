/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGS18ConeSizeExtractionCore
import PNP.FGS18LogVariatePartialDerivPITCore
import PNP.FGS18ConeClosedTransferMatrixTheorem
import PNP.NW97PartialDerivativeDimCore
import PNP.SaxenaDiagonalDualityPITCore
import PNP.StructuredPITJacobianAndDiagonalAtlas
import PNP.PITBootstrappingAndAlgebraicHardnessAtlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Black-Box `PIT` for Log-Variate Circuits, Low-Rank Diagonal Circuits, & Cone-Closed Bases (`FGS18`)

This synthesis atlas unifies the complete zero-black-box Lean 4 formalization of
Michael A. Forbes, Sumanta Ghosh, and Nitin Saxena,
*"Towards Blackbox Identity Testing of Log-Variate Circuits"*,
*ICALP 2018* (LIPIcs 107:54:1–16, `doi:10.4230/LIPIcs.ICALP.2018.54`; ECCC `TR18-036`),
imports **zero** `Mathlib` modules directly (`PNP.*` only), keeps every algebraic `PIT`,
cone-extraction, rank-concentration, `Type 0` clocked `BinaryMachine`, and four-barrier bridge
theorem strictly Peano-free, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
exclusively to the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Computable `decide` Witnesses & Formalized Errata Sharpness (`[FGS18-E1..E4]`):**
   - Verifies concrete finite arithmetic witnesses by `decide`:
     - `[FGS18-E1]` (`Lemma 5`): base case `T(1, 0) = 1` and exact counterexamples at
       `(n = 1, k = 16)` (`2 · 256 > 81`) and `(n = 2, k = 128)` (`346 > 192`) refuting the
       strong induction claim `T(k, ℓ) ≤ (k/2)^2` and uncapped `m = ⌊log₂ k⌋` support bound,
       alongside the repaired weak invariant `T(k, ℓ) ≤ k^2` and capped support `min n (log₂ k)`;
     - `[FGS18-E2c]` (`Lemma 16`): `2 × 2` binomial matrix on `B = {0, 2}` has determinant
       `0 (mod 2)` (`ringChar = 2 ≤ max a_i`) yet `2 ≠ 0 (mod 3)`;
     - `[FGS18-E3b]` (`Lemma 18`): `Nat.choose 2 1 = 0 (mod 2)` vs. `2 ≠ 0 (mod 3)` and
       `GF4` arithmetic (`α^2 + α + 1 = 0`), witnessing failure of cone-closed bases in char `2`;
     - `[FGS18-E4a]` (`Lemma 4`): `|GF8| = 8 > 3` (char `2`, extraction succeeds) vs. `|ZMod 3| = 3`
       (vanishing cubic `x^3 - x`, extraction impossible);
     - Concrete `2 × 2` bivariate transfer-matrix witness (`B = {(0,2), (2,0)}`,
       `A = {(0,0), (1,0)}`, `det T_{A,B} = 2 ≠ 0 (mod 5)`).
   - Bundles all seven formal sharpness and counterexample theorems from Cores 1–3
     (`fgs18_all_sharpness_and_errata_witnesses`).
2. **Section 2 — Master Theorem Package (`FGS18LogVariatePITPackage` & `fgs18_log_variate_pit_grand_atlas`):**
   - Packages every theorem across `PNP.FGS18ConeSizeExtractionCore`,
     `PNP.FGS18LogVariatePartialDerivPITCore`, and `PNP.FGS18ConeClosedTransferMatrixTheorem`:
     char-free `Lemma 4` black-box coefficient extraction, repaired `Lemma 5` low-cone counting,
     inlined `[For14]` leading-monomial & diagonal partial-derivative dimension bounds
     (`NW97PartialDerivativeDimCore`, `doi:10.1109/sfcs.1995.492458`), `Theorem 1` & `Corollary 6`
     log-variate black-box `PIT`, char-free right-echelon `Lemma 8` variable-reduction family
     (`n r^2 + 1` points), `Theorem 9` log-rank diagonal black-box `PIT` (contrasted with
     Saxena's white-box duality, `doi:10.1007/978-3-540-70575-8_6`), `Lemma 11` cone/support
     concentration, `Lemma 13` unique least basis, repaired `Algorithm 1` (`findConeClosed`) &
     `Lemmas 14–15`, Newton falling-factorial `Lemma 16`, inductive `Lemma 17` transfer matrix,
     inlined Cauchy–Binet & `Theorem 2` shift to cone-closed basis over `RatFunc F`, and
     characteristic-guarded `Lemma 18` for diagonal power circuits.
3. **Section 3 — `Type 0` Clocked `BinaryMachine` Witnesses, Algebraic `PIT` Bridges, & Peano-Free Barriers:**
   - Constructs explicit `Type 0` clocked `BinaryMachine` deciders (`coneDivBitWord` for
     bivariate cone divisibility `a ≤ b` on `{0, 1}^2` and `binomDetMod2BitWord` for `2 × 2`
     mod-2 binomial nonsingularity) proved in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn`
     via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`.
   - Synthesizes `FGS18LogVariatePITPackage` with `NW97PartialDerivativeDimCore`,
     `SaxenaDiagonalDualityPITCore`, `StructuredPITJacobianAndDiagonalAtlas`,
     `PITBootstrappingAndAlgebraicHardnessAtlas`, `HeytingFPBinaryBridge`,
     `NaturalProofsBarrier`, `AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (all Peano-free).
4. **Section 4 — Isolated Peano-Consistent Capstone (`fgs18_log_variate_pit_grand_capstone`):**
   - Sole theorem in the `FGS18` suite assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.FGS18LogVariateBlackboxPITAtlas

open PNP.FGS18ConeSizeExtractionCore
open PNP.FGS18LogVariatePartialDerivPITCore
open PNP.FGS18ConeClosedTransferMatrixTheorem

/-! ## Section 1: Computable `decide` Witnesses & Formalized Errata Sharpness (`[FGS18-E1..E4]`) -/

section ConcreteWitnesses

/-- Computable cone size `(e₀ + 1) * (e₁ + 1)` for a 2-variable exponent pair `(e₀, e₁)`. -/
def coneSize2 (e₀ e₁ : Nat) : Nat :=
  (e₀ + 1) * (e₁ + 1)

/-- Computable bivariate binomial transfer entry `choose b₀ a₀ * choose b₁ a₁`. -/
def transferEntry2 (a₀ a₁ b₀ b₁ : Nat) : Nat :=
  Nat.choose b₀ a₀ * Nat.choose b₁ a₁

/-- Computable `2 × 2` binomial determinant `(choose b 1 - choose a 1) mod p` (shifted by `p`
to avoid `Nat` subtraction underflow when `a > b`). -/
def binomDet2Mod (p a b : Nat) : Nat :=
  (b + p - a % p) % p

/-- Computable `2 × 2` determinant of the bivariate transfer matrix on row pair
`((a0, a1), (a2, a3))` and column pair `((b0, b1), (b2, b3))` reduced modulo `p`. -/
def transferDet2Mod (p a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Nat :=
  let t00 := transferEntry2 a0 a1 b0 b1
  let t01 := transferEntry2 a0 a1 b2 b3
  let t10 := transferEntry2 a2 a3 b0 b1
  let t11 := transferEntry2 a2 a3 b2 b3
  (t00 * t11 + p - (t01 * t10) % p) % p

/-- **Computable `decide` Sharpness & Errata Verification (`fgs18_combinatorial_sharpness_decide`):**
Kernel-checked finite arithmetic witnesses for all four errata `[FGS18-E1..E4]` and a concrete
bivariate transfer matrix:
1. `[FGS18-E1]`: `n = 1, k = 16` gives `2 * 256 > 81` (refuting `(3/16)^2` upper bound on `2`
   monomials) and `n = 2, k = 128` gives `346 > 192`, while `2 ≤ 16^2` and `346 ≤ 128^2`;
2. `[FGS18-E2c]`: on `B = {0, 2}`, `binomDet2Mod 2 0 2 = 0` whereas `binomDet2Mod 3 0 2 = 2 ≠ 0`;
3. `[FGS18-E3b]`: `Nat.choose 2 1 % 2 = 0`, `Nat.choose 2 1 % 3 = 2`, and in `GF4`,
   `α^2 + α + 1 = 0`;
4. `[FGS18-E4a]`: `|GF8| = 8 > 3` while `|ZMod 3| = 3 ≤ 3`, and `coneSize2 2 1 = 6`;
5. Bivariate transfer matrix on `B = {(0,2), (2,0)}` and `A = {(0,0), (1,0)}` has
   `transferDet2Mod 5 0 0 1 0 0 2 2 0 = 2 ≠ 0` (and `0` modulo `2`). -/
theorem fgs18_combinatorial_sharpness_decide :
    (2 * 256 > 81 ∧ 2 ≤ 16 ^ 2 ∧ 346 > 192 ∧ 346 ≤ 128 ^ 2) ∧
    (binomDet2Mod 2 0 2 = 0 ∧ binomDet2Mod 3 0 2 = 2 ∧ binomDet2Mod 3 0 2 ≠ 0) ∧
    (Nat.choose 2 1 % 2 = 0 ∧ Nat.choose 2 1 % 3 = 2 ∧
      GF4.add (GF4.add (GF4.mul GF4.alpha GF4.alpha) GF4.alpha) GF4.one = GF4.zero) ∧
    (8 > 3 ∧ ¬ (3 > 3) ∧ coneSize2 2 1 = 6) ∧
    (transferDet2Mod 5 0 0 1 0 0 2 2 0 = 2 ∧ transferDet2Mod 2 0 0 1 0 0 2 2 0 = 0) := by
  decide

/-- **Bundled Proof-Level Errata & Sharpness Witnesses (`fgs18_all_sharpness_and_errata_witnesses`):**
Combines all seven kernel-checked counterexamples and characteristic-threshold sharpness witnesses
across Cores 1–3 (`[FGS18-E1..E4]` and `Lemma 7` char-`2` sharpness). -/
theorem fgs18_all_sharpness_and_errata_witnesses :
    type_of% @lemma4_gf8_char2_witness ∧
    type_of% @lemma4_gf3_sharpness ∧
    type_of% @lemma5_e1_counterexamples ∧
    type_of% @pdDim_coneSize_char2_sharpness ∧
    type_of% @lemma8_single_map_counterexample ∧
    type_of% @lemma16_zmod2_sharpness ∧
    type_of% @lemma18_gf4_char2_sharpness :=
  ⟨@lemma4_gf8_char2_witness,
   @lemma4_gf3_sharpness,
   @lemma5_e1_counterexamples,
   @pdDim_coneSize_char2_sharpness,
   @lemma8_single_map_counterexample,
   @lemma16_zmod2_sharpness,
   @lemma18_gf4_char2_sharpness⟩

end ConcreteWitnesses

/-! ## Section 2: Master Theorem Package (`FGS18LogVariatePITPackage` & Grand Atlas) -/

section MasterAtlas

/-- **Master `FGS18` Theorem Package (`FGS18LogVariatePITPackage`):**
Bundles every core theorem across all three zero-black-box modules
(`FGS18ConeSizeExtractionCore`, `FGS18LogVariatePartialDerivPITCore`, and
`FGS18ConeClosedTransferMatrixTheorem`) together with all formalized `[FGS18-E1..E4]` errata
repairs and finite-field sharpness witnesses. -/
structure FGS18LogVariatePITPackage : Prop where
  -- Core 1: Cone size, degree, and support inequalities (`2^{|supp(e)|} ≤ coneSize e`).
  cone_support_pow : type_of% @two_pow_support_card_le_coneSize
  -- Core 1: Capped support bound `|supp(e)| ≤ min n (log₂ k)` (`[FGS18-E1]`).
  cone_support_cap : type_of% @support_card_le_min_n_log2
  -- Core 1: Exact monomial cone cardinality `|monomialCone e| = coneSize e`.
  cone_card : type_of% @card_monomialCone_eq_coneSize
  -- Core 1: `Lemma 4` query-set cardinality bound `≤ (d + 1) · coneSize e`.
  lem4_query_card : type_of% @card_coneExtractionQuerySet_le.{0}
  -- Core 1: `Lemma 4` char-free black-box coefficient extraction (`HasFieldSizeGt F d`).
  lem4_extract : type_of% @lemma4_extractCoeffBlackbox_eq_coeff.{0}
  -- Core 1: `Lemma 4` hitting-point corollary for any nonzero coefficient `coeff e f ≠ 0`.
  lem4_hitting : type_of% @exists_query_eval_ne_zero_of_coeff_ne_zero.{0}
  -- Core 1: Exact recurrence `T(k, ℓ + 1) = ∑_{j=1}^{k/2} T(⌊k/(j+1)⌋, ℓ)` for fixed support.
  lem5_recurrence : type_of% @card_fixedSupportLowCone_insert
  -- Core 1: Repaired weak invariant `T(k, ℓ) ≤ k^2` (`[FGS18-E1]`).
  lem5_weak_sq : type_of% @card_fixedSupportLowCone_le_sq
  -- Core 1: Strict invariant `T(k, ℓ) < k^2` for `k ≥ 2` (`[FGS18-E1]`).
  lem5_strict_sq : type_of% @card_fixedSupportLowCone_lt_sq
  -- Core 1: `Lemma 5` total low-cone monomial count bound (`≤ k^2 · supportCountBound n k`).
  lem5_total_bound : type_of% @lemma5_card_allLowConeMonomials_le
  -- Core 1: Log-variate `n ≤ c log₂ k` polynomial specialization `≤ 3 · (c + 1)^n · k^2`.
  lem5_log_variate : type_of% @card_allLowConeMonomials_logVariate_le
  -- Core 2: Inlined `[For14]` Theorem 1 (`ncard (LM V) = finrank F V`).
  for14_lm_dim : type_of% @leadingMonomialSet_finite_and_ncard_eq_finrank.{0}
  -- Core 2: `Lemma 7` cone size of `LM(f)` bounded by `pdDimAll F f` (`char = 0 ∨ d < char`).
  lem7_cone_le_pddim : type_of% @coneSize_leadingMonomial_le_pdDimAll
  -- Core 2: `Theorem 1` black-box hitting set for low-partial-derivative-dimension polynomials.
  thm1_low_cone_pit : type_of% @theorem1_lowCone_blackbox_pit
  -- Core 2: `Corollary 6` polynomial-size black-box `PIT` for `O(log k)`-variate polynomials.
  cor6_log_variate_pit : type_of% @corollary6_logVariate_poly_blackbox_pit
  -- Core 2: Strict rearrangement inequality on `Fin r` powering char-free `Lemma 8`.
  rearrangement_fin : type_of% @strict_rearrangement_fin
  -- Core 2: Right-echelon row reduction isolating strictly increasing pivot indices.
  right_echelon : type_of% @exists_rightEchelon_reduction.{0}
  -- Core 2: Nonvanishing degree-`≤ n r^2` determinant `det(B' · M(t))` over every field.
  vandermonde_det_deg : type_of% @det_mul_vandermondeCurveMat_ne_zero_and_deg_le.{0}
  -- Core 2: Rank-preserving specialization point over any `n r^2 + 1` distinct field points.
  vandermonde_rank_pt : type_of% @exists_vandermonde_rank_preserving_point.{0}
  -- Core 2: `Lemma 8` (`[SS12]` repaired) variable-reduction family `{Ψ_t}` for rank-`r` diagonals.
  lem8_var_reduce_family : type_of% @lemma8_diag_variable_reduction_family
  -- Core 2: Inlined `[For14]` Theorem 9 single linear-power partial-derivative bound `≤ d + 1`.
  for14_lin_pow_pddim : type_of% @pdDimAll_linearForm_pow_le
  -- Core 2: Pure diagonal circuit partial-derivative dimension bound `≤ s · (d + 1)`.
  pure_diag_pddim : type_of% @pdDimAll_pureDiagCircuit_le
  -- Core 2: `Theorem 9` polynomial-size black-box `PIT` for `O(log(sd))`-rank diagonal circuits.
  thm9_log_rank_diag_pit : type_of% @theorem9_logRank_diag_blackbox_pit
  -- Core 3: `Lemma 11` (`[FGS18-E3c]` guarded) cone-closed basis implies cone & support conc.
  lem11_concentrations : type_of% @lemma11_coneClosed_implies_concentrations.{0}
  -- Core 3: `Lemma 13` basis-isolating weights strictly minimize total weight at unique basis `B`.
  lem13_unique_least : type_of% @lemma13_unique_least_basis.{0}
  -- Core 3: `[FGS18-E2a]` empty-set base case `findConeClosed ∅ = ∅`.
  alg1_empty : type_of% @findConeClosed_empty
  -- Core 3: `Algorithm 1` univariate agreement `findConeClosed B = {0, …, |B| - 1}`.
  alg1_one_var : type_of% @findConeClosed_one
  -- Core 3: `Lemma 14` monotonicity `B ⊆ B' → findConeClosed B ⊆ findConeClosed B'`.
  lem14_mono : type_of% @lemma14_findConeClosed_mono
  -- Core 3: `Lemma 14` exact cardinality preservation `|findConeClosed B| = |B|`.
  lem14_card : type_of% @lemma14_findConeClosed_card
  -- Core 3: `Lemma 15` cone-closure of `findConeClosed B`.
  lem15_cone_closed : type_of% @lemma15_findConeClosed_isConeClosed
  -- Core 3: `[FGS18-E2b]` total-degree preservation `findConeClosed B ⊆ M_{n, d}`.
  alg1_deg_le : type_of% @findConeClosed_totalDegree_le
  -- Core 3: Newton falling-factorial polynomial evaluation identity `a^(i↓) = i! · choose a i`.
  falling_poly_eval : type_of% @eval_fallingPoly_eq_factorial_mul_choose.{0}
  -- Core 3: Inlined `Lemma 16` (`[GKS17]` Claim 3.3, `[FGS18-E2c]` guarded) binomial full rank.
  lem16_binom_full_rank : type_of% @lemma16_binom_matrix_full_rank.{0}
  -- Core 3: `Lemma 17` right-kernel triviality of square binomial transfer matrix `T_{A, B}`.
  lem17_transfer_ker : type_of% @lemma17_transferMat_mulVec_eq_zero.{0}
  -- Core 3: `Lemma 17` nonvanishing determinant of `T_{A, B}`.
  lem17_transfer_det : type_of% @lemma17_transferMat_det_ne_zero.{0}
  -- Core 3: Inlined Cauchy–Binet formula over an arbitrary commutative ring.
  cauchy_binet_thm : type_of% @cauchy_binet.{0}
  -- Core 3: Exact monomial shift identity `t^{w(a)} coeff_a((x + t^w)^b) = T_{a, b} t^{w(b)}`.
  shift_mono_eq : type_of% @coeff_shift_monomial_mul_pow.{0}
  -- Core 3: Vector polynomial shift matrix equation `D_A · F'_A = T_A · D · F`.
  shift_vec_eq : type_of% @shiftPolyVec_transfer_eq.{0}
  -- Core 3: `Theorem 2` (`[FGS18-E3a]` unified rank `k'`) shift yields cone-closed basis over `F(t)`.
  thm2_shift_cone_closed : type_of% @theorem2_shift_has_coneClosed_basis.{0}
  -- Core 3: Exact multinomial coefficient expansion of `(1 + ∑ c_i x_i)^d`.
  diag_pow_coeff : type_of% @coeff_one_add_linear_pow.{0}
  -- Core 3: `Lemma 18` (`[FGS18-E3b]` guarded) diagonal power circuits admit a cone-closed basis.
  lem18_diag_cone_closed : type_of% @lemma18_diagPower_has_coneClosed_basis.{0}
  -- All seven proof-level errata & sharpness witnesses (`[FGS18-E1..E4]` + `Lemma 7`).
  errata_and_sharpness : type_of% @fgs18_all_sharpness_and_errata_witnesses

/-- **Grand Unconditional `FGS18` Atlas (`fgs18_log_variate_pit_grand_atlas`):**
Zero-black-box, Peano-free witness of `FGS18LogVariatePITPackage` across all three core modules. -/
theorem fgs18_log_variate_pit_grand_atlas : FGS18LogVariatePITPackage where
  cone_support_pow := @two_pow_support_card_le_coneSize
  cone_support_cap := @support_card_le_min_n_log2
  cone_card := @card_monomialCone_eq_coneSize
  lem4_query_card := @card_coneExtractionQuerySet_le.{0}
  lem4_extract := @lemma4_extractCoeffBlackbox_eq_coeff.{0}
  lem4_hitting := @exists_query_eval_ne_zero_of_coeff_ne_zero.{0}
  lem5_recurrence := @card_fixedSupportLowCone_insert
  lem5_weak_sq := @card_fixedSupportLowCone_le_sq
  lem5_strict_sq := @card_fixedSupportLowCone_lt_sq
  lem5_total_bound := @lemma5_card_allLowConeMonomials_le
  lem5_log_variate := @card_allLowConeMonomials_logVariate_le
  for14_lm_dim := @leadingMonomialSet_finite_and_ncard_eq_finrank.{0}
  lem7_cone_le_pddim := @coneSize_leadingMonomial_le_pdDimAll
  thm1_low_cone_pit := @theorem1_lowCone_blackbox_pit
  cor6_log_variate_pit := @corollary6_logVariate_poly_blackbox_pit
  rearrangement_fin := @strict_rearrangement_fin
  right_echelon := @exists_rightEchelon_reduction.{0}
  vandermonde_det_deg := @det_mul_vandermondeCurveMat_ne_zero_and_deg_le.{0}
  vandermonde_rank_pt := @exists_vandermonde_rank_preserving_point.{0}
  lem8_var_reduce_family := @lemma8_diag_variable_reduction_family
  for14_lin_pow_pddim := @pdDimAll_linearForm_pow_le
  pure_diag_pddim := @pdDimAll_pureDiagCircuit_le
  thm9_log_rank_diag_pit := @theorem9_logRank_diag_blackbox_pit
  lem11_concentrations := @lemma11_coneClosed_implies_concentrations.{0}
  lem13_unique_least := @lemma13_unique_least_basis.{0}
  alg1_empty := @findConeClosed_empty
  alg1_one_var := @findConeClosed_one
  lem14_mono := @lemma14_findConeClosed_mono
  lem14_card := @lemma14_findConeClosed_card
  lem15_cone_closed := @lemma15_findConeClosed_isConeClosed
  alg1_deg_le := @findConeClosed_totalDegree_le
  falling_poly_eval := @eval_fallingPoly_eq_factorial_mul_choose.{0}
  lem16_binom_full_rank := @lemma16_binom_matrix_full_rank.{0}
  lem17_transfer_ker := @lemma17_transferMat_mulVec_eq_zero.{0}
  lem17_transfer_det := @lemma17_transferMat_det_ne_zero.{0}
  cauchy_binet_thm := @cauchy_binet.{0}
  shift_mono_eq := @coeff_shift_monomial_mul_pow.{0}
  shift_vec_eq := @shiftPolyVec_transfer_eq.{0}
  thm2_shift_cone_closed := @theorem2_shift_has_coneClosed_basis.{0}
  diag_pow_coeff := @coeff_one_add_linear_pow.{0}
  lem18_diag_cone_closed := @lemma18_diagPower_has_coneClosed_basis.{0}
  errata_and_sharpness := fgs18_all_sharpness_and_errata_witnesses

end MasterAtlas

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witnesses, Algebraic `PIT` Bridges, & Peano-Free Barriers -/

section Type0AndBarriers

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then fourBitTree leaf (idx + 1) r (2 * acc + 1) w
      else fourBitTree leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitTree leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitTree]
          cases wordBitBool idx w <;> rfl

-- Decides coordinatewise cone divisibility `(a₀, a₁) ≤ (b₀, b₁)` on `{0, 1}^2`.
private def coneDivLeafBool (acc : Nat) : Bool :=
  let a0 : Nat := (acc / 8) % 2
  let a1 : Nat := (acc / 4) % 2
  let b0 : Nat := (acc / 2) % 2
  let b1 : Nat := acc % 2
  decide (a0 ≤ b0 ∧ a1 ≤ b1)

-- Decides nonsingularity of the `2 × 2` mod-2 binomial matrix `[[1, 1], [a mod 2, b mod 2]]`
-- for 2-bit exponents `a = 2 e₀ + e₁`, `b = 2 f₀ + f₁`.
private def binomDetMod2LeafBool (acc : Nat) : Bool :=
  let a : Nat := (acc / 4) % 4
  let b : Nat := acc % 4
  decide (binomDet2Mod 2 a b ≠ 0)

/-- Constructive `Type 0` Boolean decider on `Word` deciding bivariate monomial cone inclusion
`(a₀, a₁) ≤ (b₀, b₁)` on 4-bit words `[a₀, a₁, b₀, b₁]`. -/
def coneDivBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree coneDivLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` deciding whether the `2 × 2` mod-`2`
binomial matrix for two 2-bit exponents `[e₀, e₁, f₀, f₁]` is nonsingular over `ZMod 2`. -/
def binomDetMod2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree binomDetMod2LeafBool 0 4 0 w

/-- Exact kernel-checked agreement of `coneDivBitWord` with bivariate cone divisibility and
`binomDetMod2BitWord` with `2 × 2` mod-`2` binomial nonsingularity across all `16` four-bit
inputs, including the `[FGS18-E2c]` singular witness `(a = 0, b = 2)` (`[false, false, true, false]`). -/
theorem fgs18_type0_words_exact (b₀ b₁ b₂ b₃ : Bool) :
    coneDivBitWord [b₀, b₁, b₂, b₃] =
      decide ((if b₀ then 1 else 0) ≤ (if b₂ then 1 else 0) ∧
        (if b₁ then 1 else 0) ≤ (if b₃ then 1 else 0)) ∧
    binomDetMod2BitWord [b₀, b₁, b₂, b₃] =
      decide (binomDet2Mod 2
        ((if b₀ then 2 else 0) + (if b₁ then 1 else 0))
        ((if b₂ then 2 else 0) + (if b₃ then 1 else 0)) ≠ 0) ∧
    binomDetMod2BitWord [false, false, true, false] = false ∧
    binomDetMod2BitWord [false, false, false, true] = true := by
  revert b₀ b₁ b₂ b₃
  decide

/-- Both `coneDivBitWord` and `binomDetMod2BitWord` belong constructively to `CorePolyTimeFn`,
`BMPolyTimeFn`, and `PolyTimeFn` via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`. -/
theorem fgs18_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [coneDivBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [coneDivBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [coneDivBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [binomDetMod2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [binomDetMod2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [binomDetMod2BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [coneDivBitWord w]) :=
    core_fourBitTree coneDivLeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [binomDetMod2BitWord w]) :=
    core_fourBitTree binomDetMod2LeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `FGS18` + `NW97` + `Saxena` + Structured/Bootstrapping `PIT` + Peano-Free
Four-Barrier Synthesis (`fgs18_algebraic_pit_and_peano_free_barriers_bridge`):**
Unites `FGS18LogVariatePITPackage`, `fgs18_combinatorial_sharpness_decide`, clocked `Type 0`
`BinaryMachine` witnesses, `NW97PartialDerivativeDimCore` affine monotonicity & product ceilings,
`SaxenaDiagonalDualityPITCore` white-box diagonal `PIT`, `StructuredPITJacobianAndDiagonalAtlas`,
`PITBootstrappingAndAlgebraicHardnessAtlas`, `HeytingFPBinaryBridge`, `NaturalProofsBarrier`,
`AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem fgs18_algebraic_pit_and_peano_free_barriers_bridge :
    FGS18LogVariatePITPackage ∧
    type_of% @fgs18_combinatorial_sharpness_decide ∧
    type_of% @fgs18_type0_words_exact ∧
    type_of% @fgs18_type0_words_clocked_polytime ∧
    type_of% @PNP.NW97PartialDerivativeDimCore.pdDimAll_substLinearForm_le ∧
    type_of% @PNP.NW97PartialDerivativeDimCore.homogSigmaPiSigma_pdDimAll_le ∧
    type_of% @PNP.SaxenaDiagonalDualityPITCore.saxena_pureDiag_whitebox_pit ∧
    type_of% @PNP.StructuredPITJacobianAndDiagonalAtlas.structured_pit_jacobian_diagonal_unconditional_atlas ∧
    type_of% @PNP.PITBootstrappingAndAlgebraicHardnessAtlas.pit_bootstrapping_unconditional_atlas ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨fgs18_log_variate_pit_grand_atlas,
   fgs18_combinatorial_sharpness_decide,
   @fgs18_type0_words_exact,
   fgs18_type0_words_clocked_polytime,
   @PNP.NW97PartialDerivativeDimCore.pdDimAll_substLinearForm_le,
   @PNP.NW97PartialDerivativeDimCore.homogSigmaPiSigma_pdDimAll_le,
   @PNP.SaxenaDiagonalDualityPITCore.saxena_pureDiag_whitebox_pit,
   @PNP.StructuredPITJacobianAndDiagonalAtlas.structured_pit_jacobian_diagonal_unconditional_atlas,
   @PNP.PITBootstrappingAndAlgebraicHardnessAtlas.pit_bootstrapping_unconditional_atlas,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`fgs18_log_variate_pit_grand_capstone`):**
The sole theorem in the four-module `FGS18` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`FGS18` black-box log-variate & diagonal `PIT` atlas, `Type 0` clocked witnesses, and
Peano-free algebraic/four-barrier synthesis with
`StructuredPITJacobianAndDiagonalAtlas.structured_pit_jacobian_diagonal_grand_capstone`,
`PITBootstrappingAndAlgebraicHardnessAtlas.pit_bootstrapping_grand_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem fgs18_log_variate_pit_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    FGS18LogVariatePITPackage ∧
    type_of% @fgs18_algebraic_pit_and_peano_free_barriers_bridge ∧
    type_of% @PNP.StructuredPITJacobianAndDiagonalAtlas.structured_pit_jacobian_diagonal_grand_capstone ∧
    type_of% @PNP.PITBootstrappingAndAlgebraicHardnessAtlas.pit_bootstrapping_grand_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨fgs18_log_variate_pit_grand_atlas,
   fgs18_algebraic_pit_and_peano_free_barriers_bridge,
   @PNP.StructuredPITJacobianAndDiagonalAtlas.structured_pit_jacobian_diagonal_grand_capstone,
   @PNP.PITBootstrappingAndAlgebraicHardnessAtlas.pit_bootstrapping_grand_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.FGS18LogVariateBlackboxPITAtlas
