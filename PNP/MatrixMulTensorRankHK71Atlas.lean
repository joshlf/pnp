/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.HK71BilinearTensorRankCore
import PNP.HK71StrassenRank7UpperCore
import PNP.HK71TwoByTwoRankSevenTheorem
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.IdealProofSystemAndValiant
import PNP.VSBRMainTheorem
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.SchwartzZippelAndPITCore
import PNP.GrandBarrierSynthesis

/-!
# Hopcroft–Kerr (1971) & Strassen (1969) Matrix-Multiplication Tensor-Rank Atlas

This capstone atlas synthesizes the complete 4-module formalization of:
- **Volker Strassen**, *"Gaussian elimination is not optimal"*, *Numerische Mathematik*
  13(4):354–356 (1969), `doi:10.1007/bf02165411`, and
- **J. E. Hopcroft & L. R. Kerr**, *"On Minimizing the Number of Multiplications Necessary
  for Matrix Multiplication"*, *SIAM Journal on Applied Mathematics* 20(1):30–36 (1971),
  `doi:10.1137/0120004`,

establishing the exact bilinear tensor rank `R(⟨2, 2, 2⟩) = 7` over every field `F`, and
bridges it to six algebraic-complexity and barrier modules in this repository:

1. **Bilinear Tensor Rank, Symmetry, & Substitution Core
   (`PNP.HK71BilinearTensorRankCore`):**
   - 3-tensors `Tensor3 F a b c`, rank-1 tensors `rankOneTensor3 u v w`, exact bilinear
     rank `bilinearRank T`, and the matrix-multiplication tensor `matMulTensor F m k n`
     (`⟨m, k, n⟩`).
   - Exact equivalence between `HasBilinearDecomp`, bilinear evaluation, and trilinear
     trace pairing `Tr(A B C)` (`evalTrilinear_matMulTensor_eq_trace`).
   - Kronecker submultiplicativity (`matMulTensor_kron_rank_le`), cyclic and transpose
     invariance (`matMulTensor_cyclic_triple`, `matMulTensor_transpose_rank`), `GL` basis
     invariance (`matMulTensor_gl_invariance`), and Winograd / Hopcroft–Kerr /
     Alder–Strassen slice substitution (`substitution_drop_lemma`,
     `matrixFamily_substitution_step`, `row_substitution_drop`, `col_substitution_drop`).
2. **Strassen (1969) Rank-7 Upper Bound, Block Recursion, & Schur-Complement Reduction
   (`PNP.HK71StrassenRank7UpperCore`):**
   - Characteristic-free exact 7-product identity `strassen2x2_eq_mul` over every
     (possibly non-commutative) ring `[Ring R]`, yielding `bilinearRank (matMulTensor R 2 2 2) ≤ 7`
     over every `[CommRing R]` (`strassen69_two_by_two_rank_le_seven`).
   - Recursive block Strassen multiplication `strassenPow2` for `2^k × 2^k` matrices with
     exact multiplication count `7^k` (`strassenPow2_eq_mul`, `strassenPow2MulCount_eq`),
     strictly beating `8^k` for every `k ≥ 1`, exact real exponent `2 ^ (log₂ 7) = 7`
     (`strassen69_pow2_real_exponent`), and general `n`-padding upper bound
     (`strassen69_general_n_rank_le`).
   - Block Schur-complement matrix inversion (`blockInv2x2_mul_right`, `blockInv2x2_mul_left`)
     and determinant factorization (`blockDet_schur_complement`) reducing `2^k × 2^k`
     inversion and determinant to `O(7^k)` multiplications (`strassenInvMulCost_le`).
3. **Hopcroft–Kerr (1971) Exact Rank-7 Lower Bound Over Every Field
   (`PNP.HK71TwoByTwoRankSevenTheorem`):**
   - Completely characteristic-free, field-size-unrestricted proof that 6 bilinear products
     never compute `⟨2, 2, 2⟩` (`hk71_no_rank_six_decomp`), yielding
     `bilinearRank (matMulTensor F 2 2 2) = 7` over every `[Field F]`
     (`hk71_strassen69_two_by_two_exact_rank`), with concrete `ZMod 2` and `ℚ` witnesses
     (`hk71_zmod2_exact_rank_seven`, `hk71_rat_exact_rank_seven`).
   - Iterated row substitution (`matMulTensor_step_right`), Brockett–Dobkin lower bounds
     (`matMulTensor_brockett_dobkin_lb`, `matMulTensor_square_2n2_minus_n`), exact
     `R(⟨2, 2, 1⟩) = 4`, sharp `2 n + 3 ≤ R(⟨2, 2, n⟩)` for `n ≥ 2`, and the
     `9 ≤ R(⟨2, 2, 3⟩) ≤ 11` sandwich.
4. **Repository Bridges Across Algebraic Complexity & Barriers:**
   - **EGOW Subadditive Rank-Measure Barrier (`PNP.EGOWSubadditiveRankMeasureCore`):**
     Exact equivalence between `Tensor3 F n n n` (`HasBilinearDecomp`) and
     `TensorSpace F 3 n` (`HasTensorRankAtMost`), contrasting the exact nonlinear
     substitution lower bound `R(⟨2, 2, 2⟩) = 7` against the EGOW ceiling
     `M.rank (tensor3ToEGOW (matMulTensor F n n n)) ≤ (6 n² + 2) r` for every linear
     matrix-rank measure `M`.
   - **Valiant `VP`/`VNP`, Permanent, & `IPS` (`PNP.IdealProofSystemAndValiant`):**
     Connects Strassen's Schur-complement determinant reduction and `O(n^{log₂ 7})`
     multiplication to Valiant's `VP ⊆ VNP`, `permanentFamily R ∈ VNP`, and Grochow–Pitassi
     conditional `VP ≠ VNP` triggers.
   - **VSBR Depth Reduction & Algebraic Chasms (`PNP.VSBRMainTheorem`,
     `PNP.AlgebraicChasmAndVPBarrierAtlas`):** Connects bilinear multiplication complexity to
     VSBR logarithmic-depth compilation and the depth-4 / depth-3 algebraic chasms.
   - **Schwartz–Zippel PIT & Unconditional Separations (`PNP.SchwartzZippelAndPITCore`,
     `PNP.GrandBarrierSynthesis`):** Places exact bilinear tensor-rank lower bounds alongside
     polynomial hitting sets for unit-constant algebraic circuits and constructive Boolean
     lower bounds.

## Scope & Open-Problem Boundaries

- **Proved unconditionally over every field `F`:** Exact bilinear tensor rank
  `R(⟨2, 2, 2⟩) = 7`, exact `R(⟨2, 2, 1⟩) = 4`, sharp `2 n + 3 ≤ R(⟨2, 2, n⟩)` (`n ≥ 2`),
  `9 ≤ R(⟨2, 2, 3⟩) ≤ 11`, `2 n² - n ≤ R(⟨n, n, n⟩)` (`n ≥ 1`), and Strassen's
  `R(⟨2^k, 2^k, 2^k⟩) ≤ 7^k` upper bound and Schur-complement inversion/determinant
  reduction.
- **Major open problems not resolved here:**
  - The exact bilinear tensor rank `R(⟨3, 3, 3⟩)` of `3 × 3` matrix multiplication remains
    open between `19` (Bläser 2003) and `23` (Laderman 1976; `23` over every ring, with
    non-commutative schemes over `𝔽₂` also at `23`).
  - The exact asymptotic matrix-multiplication exponent `ω = inf {τ : R(⟨n, n, n⟩) = O(n^τ)}`
    remains open between `2` and `≈ 2.371339` (Alman–Duan–Vassilevska Williams–Xu–Xu–Zhou
    2024); Strassen (1969) establishes `ω ≤ log₂ 7 ≈ 2.807355`.
-/

namespace PNP.MatrixMulTensorRankHK71Atlas

open PNP.HK71BilinearTensorRankCore
open PNP.HK71StrassenRank7UpperCore
open PNP.HK71TwoByTwoRankSevenTheorem
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.VSBRMainTheorem
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.SchwartzZippelPIT
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Exact `Tensor3 ↔ EGOW TensorSpace F 3 n` Isomorphism & Barrier Bridge -/

/-- Convert a cubic 3-tensor `T : Tensor3 F n n n` into an `EGOWSubadditiveRankMeasureCore`
3-tensor in `TensorSpace F 3 n`. -/
def tensor3ToEGOW {F : Type*} {n : Nat} (T : Tensor3 F n n n) : TensorSpace F 3 n :=
  fun idx => T (idx 0) (idx 1) (idx 2)

/-- Convert an `EGOWSubadditiveRankMeasureCore` 3-tensor in `TensorSpace F 3 n` back into
a cubic 3-tensor `Tensor3 F n n n`. -/
def egowToTensor3 {F : Type*} {n : Nat} (T : TensorSpace F 3 n) : Tensor3 F n n n :=
  fun i j k => T ![i, j, k]

/-- `egowToTensor3` is a left inverse of `tensor3ToEGOW`. -/
theorem egowToTensor3_tensor3ToEGOW {F : Type*} {n : Nat} (T : Tensor3 F n n n) :
    egowToTensor3 (tensor3ToEGOW T) = T := by
  funext i j k
  simp [egowToTensor3, tensor3ToEGOW]

/-- `tensor3ToEGOW` is a left inverse of `egowToTensor3`. -/
theorem tensor3ToEGOW_egowToTensor3 {F : Type*} {n : Nat} (T : TensorSpace F 3 n) :
    tensor3ToEGOW (egowToTensor3 T) = T := by
  funext idx
  simp only [tensor3ToEGOW, egowToTensor3]
  congr 1
  funext m
  fin_cases m <;> simp

/-- A rank-1 `Tensor3` maps under `tensor3ToEGOW` to an `EGOWSubadditiveRankMeasureCore`
`rankOneTensor` of order `3`. -/
theorem tensor3ToEGOW_rankOneTensor3 {F : Type*} [CommSemiring F] {n : Nat}
    (u v w : Fin n → F) :
    tensor3ToEGOW (rankOneTensor3 u v w) = rankOneTensor ![u, v, w] := by
  funext idx
  simp only [tensor3ToEGOW, rankOneTensor3, rankOneTensor, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_assoc]

/-- **Exact Tensor-Rank Equivalence (`hasBilinearDecomp_iff_egowHasTensorRankAtMost`):**
Over every commutative semiring `F`, a cubic 3-tensor `T : Tensor3 F n n n` admits a
rank-`r` bilinear decomposition (`HasBilinearDecomp T r`) if and only if its image
`tensor3ToEGOW T : TensorSpace F 3 n` has `EGOWSubadditiveRankMeasureCore` tensor rank
at most `r` (`HasTensorRankAtMost (tensor3ToEGOW T) r`). -/
theorem hasBilinearDecomp_iff_egowHasTensorRankAtMost {F : Type*} [CommSemiring F]
    {n r : Nat} (T : Tensor3 F n n n) :
    HasBilinearDecomp T r ↔ HasTensorRankAtMost (tensor3ToEGOW T) r := by
  constructor
  · rintro ⟨d⟩
    refine ⟨fun t => ![d.left t, d.mid t, d.right t], ?_⟩
    funext idx
    rw [tensor3ToEGOW, d.decomp (idx 0) (idx 1) (idx 2)]
    simp only [Finset.sum_apply, rankOneTensor, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_assoc]
  · rintro ⟨vs, hT⟩
    refine ⟨⟨fun t => vs t 0, fun t => vs t 1, fun t => vs t 2, ?_⟩⟩
    intro i j k
    have h := congrFun hT ![i, j, k]
    simp only [tensor3ToEGOW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Finset.sum_apply, rankOneTensor,
      Fin.prod_univ_three] at h
    exact h

/-- **Exact `EGOW` Tensor-Space Rank of `⟨2, 2, 2⟩` (`hk71_matMul_two_by_two_egow_exact_rank`):**
Viewing `matMulTensor F 2 2 2` as an order-3 tensor in `TensorSpace F 3 4` (`2 * 2 = 4`),
over every field `F` its exact `EGOWSubadditiveRankMeasureCore` tensor rank is `7`: it
satisfies `HasTensorRankAtMost ... 7` and `¬ HasTensorRankAtMost ... 6`. -/
theorem hk71_matMul_two_by_two_egow_exact_rank (F : Type*) [Field F] :
    HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 7 ∧
    ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 6 := by
  constructor
  · exact (hasBilinearDecomp_iff_egowHasTensorRankAtMost _).mp (strassen69_rank7_decomp F)
  · intro h6
    exact hk71_no_rank_six_decomp F
      ((hasBilinearDecomp_iff_egowHasTensorRankAtMost _).mpr h6)

/-- **Hopcroft–Kerr Exact Rank vs. EGOW Linear Rank-Measure Ceiling
(`hk71_vs_egow_3tensor_rank_ceiling`):**
Contrasts our exact substitution-method tensor-rank bounds for matrix multiplication with
the EGOW (2018) barrier on linear matrix-rank measures (`egow_3tensor_rank_ceiling`):
1. On `⟨2, 2, 2⟩` (`n = 4` in `TensorSpace F 3 4`), exact tensor rank is unconditionally `7`
   over every field `F` (`HasTensorRankAtMost ... 7` and `¬ HasTensorRankAtMost ... 6`).
2. For every `n ≥ 1`, `2 n² - n ≤ bilinearRank (matMulTensor F n n n)`, while for `n = 2^k`,
   `bilinearRank (matMulTensor F (2^k) (2^k) (2^k)) ≤ 7^k`.
3. Yet for EVERY linear matrix-rank measure `M : LinearRankMeasure F (TensorSpace F 3 (n * n)) I J`
   whose rank on rank-1 tensors is at most `r` (over any field `F` that is infinite or has
   `|F| ≥ r + 2`), `M.rank (tensor3ToEGOW (matMulTensor F n n n)) ≤ (6 * (n * n) + 2) * r` —
   quantifying the `O(n²)` ceiling on linear matrix-rank lower-bound methods for `⟨n, n, n⟩`
   in `TensorSpace F 3 (n * n)`. -/
theorem hk71_vs_egow_3tensor_rank_ceiling (F : Type*) [Field F] :
    (bilinearRank (matMulTensor F 2 2 2) = 7 ∧
      HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 7 ∧
      ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 6) ∧
    (∀ {n : Nat}, 1 ≤ n → 2 * n * n - n ≤ bilinearRank (matMulTensor F n n n)) ∧
    (∀ k : Nat, bilinearRank (matMulTensor F (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k) ∧
    (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n r : Nat}
      (M : LinearRankMeasure F (TensorSpace F 3 (n * n)) I J),
      (∀ v : Fin 3 → (Fin (n * n) → F), M.rank (rankOneTensor v) ≤ r) →
      (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
      M.rank (tensor3ToEGOW (matMulTensor F n n n)) ≤ (6 * (n * n) + 2) * r) := by
  refine ⟨⟨hk71_strassen69_two_by_two_exact_rank F,
      (hk71_matMul_two_by_two_egow_exact_rank F).1,
      (hk71_matMul_two_by_two_egow_exact_rank F).2⟩,
    fun hn => matMulTensor_square_2n2_minus_n F hn,
    fun k => strassen69_pow2_rank_le F k,
    fun M hrank hF => egow_3tensor_rank_ceiling M hrank hF
      (tensor3ToEGOW (matMulTensor F _ _ _))⟩

/-! ## Section 2: Strassen Determinant/Inversion Reduction & Valiant `VP`/`VNP` Bridge -/

/-- **Strassen Matrix-Multiplication / Determinant Reduction & Valiant `VP`/`VNP` Bridge
(`strassen_valiant_vp_vnp_determinant_bridge`):**
Places Strassen's sub-cubic `O(7^k)` matrix multiplication and Schur-complement block
inversion/determinant reduction alongside Valiant's algebraic complexity classes (`VP ⊆ VNP`,
`permanentFamily R ∈ VNP`, and Grochow–Pitassi `IPS → VP ≠ VNP`):
1. Block Schur-complement determinant factorization `det (fromBlocks A B C D) = det A * det S`
   and exact block inverse `blockInv2x2` over every commutative ring `[CommRing R]` when `A`
   and its Schur complement `S = D - C A⁻¹ B` are invertible, with recursive inversion cost
   bounded by `6 * 7^k` (`strassenInvMulCost_le`).
2. Recursive `2^k × 2^k` Strassen multiplication achieves `7^k` multiplications with exact
   real exponent `2 ^ (log₂ 7) = 7`.
3. Valiant's `InVP R P → InVNP R P`, `permanentFamily R ∈ InVNP R`, and Grochow–Pitassi's
   `RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R` over every `CommRing R`. -/
theorem strassen_valiant_vp_vnp_determinant_bridge :
    (∀ (R : Type) [CommRing R] {m n : Nat}
      (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
      (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R)
      (Ainv : Matrix (Fin m) (Fin m) R),
      Ainv * A = 1 →
      (Matrix.fromBlocks A B C D).det = A.det * (schurComplement B C D Ainv).det) ∧
    (∀ k : Nat, strassenInvMulCost k ≤ 2 * 7 ^ k ∧ strassenInvDivCount k = 2 ^ k) ∧
    (∀ k : Nat, ((strassenPow2MulCount k : Nat) : ℝ) = ((2 ^ k : Nat) : ℝ) ^ (Real.logb 2 7)) ∧
    (∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
      PNP.IdealProofSystem.InVP R P → PNP.IdealProofSystem.InVNP R P) ∧
    (∀ (R : Type) [CommRing R], PNP.IdealProofSystem.InVNP R (permanentFamily R)) ∧
    (∀ (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily),
      RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R) :=
  ⟨fun _ _ {_ _} A B C D Ainv hA => blockDet_schur_complement A B C D Ainv hA,
   fun k => ⟨(strassenInvMulCost_le k).2, strassenInvDivCount_eq k⟩,
   strassen69_pow2_real_exponent,
   fun _ _ _ h => inVP_subset_inVNP h,
   fun R _ => permanent_in_vnp R,
   fun R _ F hlb => grochow_pitassi_ips_lb_implies_vp_ne_vnp R F hlb⟩

/-! ## Section 3: VSBR Depth Reduction, Algebraic Chasms, PIT, & Barrier Synthesis Bridges -/

/-- **Strassen–Hopcroft–Kerr & VSBR / Algebraic-Chasm Bridge
(`hk71_vsbr_algebraic_chasm_bridge`):**
Connects bilinear matrix-multiplication complexity (`R(⟨2, 2, 2⟩) = 7`, `R(⟨2^k, 2^k, 2^k⟩) ≤ 7^k`,
and the general `n`-padding bound) to VSBR (1983) logarithmic-depth compilation and the
end-to-end depth-reduction cascade (`AlgCircuit → VSBR → Depth4SPSP → Depth3SPS`) over `ℚ`:
1. Exact `2 × 2` rank `7` over every field `F` and `2^k × 2^k` upper bound `≤ 7^k` over
   every commutative ring `R`.
2. VSBR logarithmic-depth compilation (`vsbr_alg_circuit_log_depth_reduction`) reducing
   every homogeneous degree-`d` `AlgCircuit F n` to multiplicative depth `≤ 3 * ceilLog2 d + 1`
   and polynomial size.
3. End-to-end depth-reduction cascade over `ℚ` (`algCircuit_depth_reduction_cascade`) and the
   five-trigger conditional `VP ≠ VNP` chasm suite (`vp_ne_vnp_conditional_chasm_suite`). -/
theorem hk71_vsbr_algebraic_chasm_bridge :
    (∀ (F : Type) [Field F], bilinearRank (matMulTensor F 2 2 2) = 7) ∧
    (∀ (R : Type) [CommRing R] (k : Nat),
      bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k) ∧
    (∀ {F : Type} [CommRing F] {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit F n),
      C.WellFormed = true → ∀ d : Nat, C.toMvPoly.IsHomogeneous d →
      let H := strassenHomogenizeAt (algCircuitToArithDAG C) d d
      let D := balancedHomogToArithDAG (vsbrCompile H)
      D.WellFormed ∧
      H.size ≤ C.numGates * (d + 1) ^ 2 + 1 ∧
      arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
      D.toMvPoly = C.toMvPoly) ∧
    (∀ {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit ℚ n),
      C.WellFormed = true → ∀ d : Nat, C.toMvPoly.IsHomogeneous d →
      ∃ C3 : Depth3SPS ℚ n,
        C3.toMvPoly = C.toMvPoly ∧
        C3.size ≤ (C.numGates + d + 2) ^ (600 * (Nat.sqrt d + 1))) := by
  refine ⟨fun F _ => hk71_strassen69_two_by_two_exact_rank F,
    fun R _ k => strassen69_pow2_rank_le R k,
    fun C hWF d hhom => ?_,
    fun C hWF d hhom => ?_⟩
  · have h := vsbr_alg_circuit_log_depth_reduction C hWF d hhom
    dsimp only at h
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · have h := algCircuit_depth_reduction_cascade C hWF d hhom
    dsimp only at h
    obtain ⟨C3, hpol, _, hsz⟩ := h.2.2
    exact ⟨C3, hpol, hsz⟩

/-- **Exact Bilinear Tensor Rank, Schwartz–Zippel PIT, & Constructive Separation Bridge
(`hk71_pit_and_unconditional_separations_bridge`):**
Combines concrete `ZMod 2` and `ℚ` exact rank-7 witnesses (`hk71_zmod2_exact_rank_seven`,
`hk71_rat_exact_rank_seven`) with polynomial hitting-set generators for unit-constant
algebraic circuits (`unitConstCircuits_has_poly_hsg`, `inBitBoundedVP_iff_inUnitConstVP`)
and the choice-free constructive Boolean lower-bound suite
(`unconditional_constructive_separations_choice_free`). -/
theorem hk71_pit_and_unconditional_separations_bridge :
    (bilinearRank (matMulTensor (ZMod 2) 2 2 2) = 7 ∧
      ¬ HasBilinearDecomp (matMulTensor (ZMod 2) 2 2 2) 6) ∧
    (bilinearRank (matMulTensor ℚ 2 2 2) = 7 ∧
      ¬ HasBilinearDecomp (matMulTensor ℚ 2 2 2) 6) ∧
    (∀ P : PNP.IdealProofSystem.PolyFamily ℤ, InBitBoundedVP P ↔ InUnitConstVP P) ∧
    (∀ n s d : Nat,
      let K := (s + 1) * (3 + n + 2 * s ^ 2) + 2 * (s + 1)
      ∃ H : Finset (Fin n → ℤ), H ⊆ gridPoints n (intGrid (2 * d)) ∧ H.card ≤ K ∧
        IsHittingSetFor ℤ H (fun C =>
          C.WellFormed = true ∧ HasUnitConstGates C ∧ C.numGates ≤ s ∧ C.formalDegree ≤ d)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨⟨hk71_zmod2_exact_rank_seven.1, hk71_zmod2_exact_rank_seven.2.2⟩,
   ⟨hk71_rat_exact_rank_seven.1, hk71_rat_exact_rank_seven.2.2⟩,
   fun P => inBitBoundedVP_iff_inUnitConstVP P,
   fun n s d => unitConstCircuits_has_poly_hsg n s d,
   ⟨unconditional_constructive_separations_choice_free.2.1,
    unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-! ## Section 4: Master Synthesis Atlas Theorem -/

/-- **Master Matrix-Multiplication Tensor-Rank Atlas
(`hk71_strassen69_matmul_tensor_rank_grand_atlas`):**
Single capstone theorem synthesizing all four pillars of the Hopcroft–Kerr (1971) &
Strassen (1969) matrix-multiplication tensor-rank formalization and its bridges to the
surrounding algebraic-complexity hierarchy:
1. **Pillar I (Exact Tensor Rank & Symmetry Over Every Field):**
   - `R(⟨2, 2, 2⟩) = 7` unconditionally over every `[Field F]` (`¬ HasBilinearDecomp ... 6`),
     with explicit `ZMod 2` and `ℚ` witnesses.
   - Exact `R(⟨2, 2, 1⟩) = 4`, sharp `2 n + 3 ≤ R(⟨2, 2, n⟩)` (`n ≥ 2`),
     `9 ≤ R(⟨2, 2, 3⟩) ≤ 11`, and `2 n² - n ≤ R(⟨n, n, n⟩)` (`n ≥ 1`).
   - Cyclic symmetry `R(⟨m, k, n⟩) = R(⟨k, n, m⟩) = R(⟨n, m, k⟩)` and Kronecker
     submultiplicativity `R(⟨m₁ m₂, k₁ k₂, n₁ n₂⟩) ≤ R(⟨m₁, k₁, n₁⟩) * R(⟨m₂, k₂, n₂⟩)`.
2. **Pillar II (Strassen Upper Bound, Block Recursion, & Schur-Complement Reduction):**
   - Exact 7-product identity `strassen2x2 A B = A * B` over every `[Ring R]`.
   - Recursive `2^k × 2^k` algorithm `strassenPow2` with exact count `7^k` (`< 8^k` for
     `k ≥ 1`), real exponent `2^{log₂ 7} = 7`, and general `n`-padding upper bound.
   - Block Schur-complement matrix inversion & determinant reduction in `≤ 6 * 7^k`
     multiplications and `2^k` scalar divisions.
3. **Pillar III (Exact `EGOW` 3-Tensor Bridge & Linear Rank-Measure Ceiling):**
   - Exact equivalence `HasBilinearDecomp T r ↔ HasTensorRankAtMost (tensor3ToEGOW T) r`.
   - `tensor3ToEGOW (matMulTensor F 2 2 2)` has exact `EGOW` tensor rank `7` over every
     field `F`, contrasted with the `(6 n² + 2) r` EGOW ceiling on linear matrix-rank
     measures for `⟨n, n, n⟩`.
4. **Pillar IV (Valiant `VP`/`VNP`, VSBR Depth Reduction, Depth-3 Chasm, & PIT Bridges):**
   - `VP ⊆ VNP`, `permanentFamily R ∈ VNP`, Grochow–Pitassi `IPS → VP ≠ VNP`,
     VSBR log-depth compilation, GKKS characteristic-`0` depth-3 chasm, and polynomial
     hitting sets for unit-constant algebraic circuits. -/
theorem hk71_strassen69_matmul_tensor_rank_grand_atlas :
    -- Pillar I: Exact bilinear tensor rank, lower bounds, & structural invariants
    ((∀ (F : Type) [Field F],
        bilinearRank (matMulTensor F 2 2 2) = 7 ∧
        ¬ HasBilinearDecomp (matMulTensor F 2 2 2) 6 ∧
        bilinearRank (matMulTensor F 2 2 1) = 4 ∧
        (9 ≤ bilinearRank (matMulTensor F 2 2 3) ∧ bilinearRank (matMulTensor F 2 2 3) ≤ 11) ∧
        (∀ {n : Nat}, 2 ≤ n → 2 * n + 3 ≤ bilinearRank (matMulTensor F 2 2 n)) ∧
        (∀ {n : Nat}, 1 ≤ n → 2 * n * n - n ≤ bilinearRank (matMulTensor F n n n)) ∧
        (∀ m k n : Nat,
          bilinearRank (matMulTensor F m k n) = bilinearRank (matMulTensor F k n m) ∧
          bilinearRank (matMulTensor F m k n) = bilinearRank (matMulTensor F n m k)) ∧
        (∀ m₁ k₁ n₁ m₂ k₂ n₂ : Nat,
          bilinearRank (matMulTensor F (m₁ * m₂) (k₁ * k₂) (n₁ * n₂)) ≤
            bilinearRank (matMulTensor F m₁ k₁ n₁) * bilinearRank (matMulTensor F m₂ k₂ n₂))) ∧
      (bilinearRank (matMulTensor (ZMod 2) 2 2 2) = 7 ∧
        bilinearRank (matMulTensor ℚ 2 2 2) = 7)) ∧
    -- Pillar II: Strassen (1969) rank-7 upper bound, block recursion, & Schur-complement reduction
    ((∀ (R : Type) [Ring R] (A B : Matrix (Fin 2) (Fin 2) R), strassen2x2 A B = A * B) ∧
      (∀ (R : Type) [Ring R] (k : Nat) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
        strassenPow2 k A B = A * B) ∧
      (∀ k : Nat, strassenPow2MulCount k = 7 ^ k ∧
        (1 ≤ k → strassenPow2MulCount k < 8 ^ k)) ∧
      (∀ k : Nat, ((strassenPow2MulCount k : Nat) : ℝ) = ((2 ^ k : Nat) : ℝ) ^ (Real.logb 2 7)) ∧
      (∀ (R : Type) [CommRing R] (k : Nat),
        bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k) ∧
      (∀ k : Nat, strassenInvMulCost k ≤ 2 * 7 ^ k ∧ strassenInvDivCount k = 2 ^ k)) ∧
    -- Pillar III: Exact `EGOW` 3-tensor isomorphism & linear rank-measure ceiling contrast
    ((∀ (F : Type) [CommSemiring F] {n r : Nat} (T : Tensor3 F n n n),
        HasBilinearDecomp T r ↔ HasTensorRankAtMost (tensor3ToEGOW T) r) ∧
      (∀ (F : Type) [Field F],
        HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 7 ∧
        ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 6) ∧
      (∀ (F I J : Type) [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        {n r : Nat} (M : LinearRankMeasure F (TensorSpace F 3 (n * n)) I J),
        (∀ v : Fin 3 → (Fin (n * n) → F), M.rank (rankOneTensor v) ≤ r) →
        (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
        M.rank (tensor3ToEGOW (matMulTensor F n n n)) ≤ (6 * (n * n) + 2) * r)) ∧
    -- Pillar IV: Valiant `VP`/`VNP`, VSBR log-depth, GKKS depth-3 chasm, & PIT hitting sets
    ((∀ (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
        PNP.IdealProofSystem.InVP R P → PNP.IdealProofSystem.InVNP R P) ∧
      (∀ (R : Type) [CommRing R], PNP.IdealProofSystem.InVNP R (permanentFamily R)) ∧
      (∀ (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily),
        RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R) ∧
      (∀ {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit ℚ n),
        C.WellFormed = true → ∀ d : Nat, C.toMvPoly.IsHomogeneous d →
        ∃ C3 : Depth3SPS ℚ n,
          C3.toMvPoly = C.toMvPoly ∧
          C3.size ≤ (C.numGates + d + 2) ^ (600 * (Nat.sqrt d + 1))) ∧
      (∀ n s d : Nat,
        let K := (s + 1) * (3 + n + 2 * s ^ 2) + 2 * (s + 1)
        ∃ H : Finset (Fin n → ℤ), H ⊆ gridPoints n (intGrid (2 * d)) ∧ H.card ≤ K ∧
          IsHittingSetFor ℤ H (fun C =>
            C.WellFormed = true ∧ HasUnitConstGates C ∧
            C.numGates ≤ s ∧ C.formalDegree ≤ d))) :=
  ⟨⟨fun F _ => ⟨hk71_strassen69_two_by_two_exact_rank F,
      hk71_no_rank_six_decomp F,
      hk71_two_by_two_by_one_exact_rank F,
      hk71_two_by_two_by_three_sandwich F,
      fun hn => hk71_two_by_two_by_n_ge F hn,
      fun hn => matMulTensor_square_2n2_minus_n F hn,
      fun m k n => matMulTensor_cyclic_triple (F := F) m k n,
      fun m₁ k₁ n₁ m₂ k₂ n₂ => matMulTensor_kron_rank_le (F := F) m₁ k₁ n₁ m₂ k₂ n₂⟩,
    ⟨hk71_zmod2_exact_rank_seven.1, hk71_rat_exact_rank_seven.1⟩⟩,
   ⟨fun _ _ A B => strassen2x2_eq_mul A B,
    fun _ _ k A B => strassenPow2_eq_mul k A B,
    fun k => ⟨strassenPow2MulCount_eq k, fun hk => strassenPow2MulCount_lt_naive hk⟩,
    strassen69_pow2_real_exponent,
    fun R _ k => strassen69_pow2_rank_le R k,
    fun k => ⟨(strassenInvMulCost_le k).2, strassenInvDivCount_eq k⟩⟩,
   ⟨fun _ _ {_ _} T => hasBilinearDecomp_iff_egowHasTensorRankAtMost T,
    fun F _ => hk71_matMul_two_by_two_egow_exact_rank F,
    fun F _ _ _ _ _ _ _ {_ _} M hrank hF =>
      egow_3tensor_rank_ceiling M hrank hF (tensor3ToEGOW (matMulTensor F _ _ _))⟩,
   ⟨fun _ _ _ h => inVP_subset_inVNP h,
    fun R _ => permanent_in_vnp R,
    fun R _ F hlb => grochow_pitassi_ips_lb_implies_vp_ne_vnp R F hlb,
    hk71_vsbr_algebraic_chasm_bridge.2.2.2,
    fun n s d => unitConstCircuits_has_poly_hsg n s d⟩⟩

end PNP.MatrixMulTensorRankHK71Atlas
