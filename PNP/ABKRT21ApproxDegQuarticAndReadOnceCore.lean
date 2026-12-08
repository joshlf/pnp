/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.CoordinatedErrorCancellationCore
import PNP.BBCMWQuantumVsDetQueryTheorem

/-!
# Quartic Approximate-Degree Separations, Tensor-Power Washout, Read-Once Formulas, and One-Sided Sensitivity

This module formalizes Sections 4.2, 6, and Appendix A.3 (`Lemmas 13–16`, `Theorem 17`,
`Theorem 4`, `Lemma 27`, `Theorem 6`, and `Proposition 33`) of Scott Aaronson, Shalev Ben-David,
Robin Kothari, Shravas Rao, and Avishay Tal, *"Degree vs. Approximate Degree and Quantum
Implications of Huang's Sensitivity Theorem"*, *STOC 2021*, pp. 1330–1342,
`doi:10.1145/3406325.3451047` (preprint `arXiv:2010.12629`).

It builds directly atop:
- `PNP.SpectralSensitivityAdv1EquivCore` (spectral sensitivity `λ(f)`, `Theorem 28`, and exact
  multiplicativity `Theorem 29`),
- `PNP.HadamardSchurGamma2ApproxDegCore` (Hadamard conjugation `Lemmas 11–12` and optimal
  `Theorem 18`: `λ(f) ≤ deg̃_ε(f) / (1 - 2ε)`),
- `PNP.CoordinatedErrorCancellationCore` (Sherstov's noise-robust polynomial composition,
  *Theory of Computing* 9(18):593–615, 2013, `doi:10.4086/toc.2013.v009a018`, resolving the
  Buhrman–Newman–Röhrig–de Wolf problem, *Theory Comput. Syst.* 40(4):379–395, 2007,
  `doi:10.1007/s00224-006-1313-z`), and
- `PNP.BBCMWQuantumVsDetQueryTheorem` (Beals–Buhrman–Cleve–Mosca–de Wolf, *J. ACM*
  48(4):778–797, 2001, `doi:10.1145/502090.502097`).

## Main Results

1. **Supporting Foundations (`Section 1`):**
   - `abkrt21_lem14_band_quadForm_le`: Hamming-weight tail inequality (`ABKRT` Lemmas 13–14)
     `vᵀ (R X R - X) v ≤ d` for symmetric contractions `‖R‖ ≤ 1` banded at distance `d`.
   - `huang_exactDeg_le_spectralSens_sq`: Huang's sensitivity-degree bound
     `deg(f) ≤ λ(f)²` (*Ann. Math.* 190(3):949–955, 2019, `doi:10.4007/annals.2019.190.3.6`;
     `ABKRT` Theorem 1).
   - `midrijanis_hasDTDepth_bs_mul_exactDeg`: Midrijānis's deterministic decision-tree bound
     `D(f) ≤ bs(f) · deg(f)`.
2. **Dual Proof of `Theorem 17` via Sherstov Composition and Tensor Powers (`Section 2`):**
   - Derives `O(deg̃(f) · log(1/η))` error amplification directly from Sherstov's general
     composition bound (`approxDeg_compBlock_general_le`), proves `abkrt21_lem16_noisy_hadamard`
     and `abkrt21_lem15_lambda_le_approxDeg_log_n`, and washes out the logarithmic factor via
     iterated block composition (`iterBlockPow`) and `Theorem 29` to prove
     `abkrt21_thm17_s13r_tensor` (`λ(f) ≤ 102000 · deg̃_{1/3}^{±1}(f)`).
3. **`Theorem 4` & Quartic Deterministic-vs.-Approximate-Degree Bounds (`Section 3`):**
   - `abkrt21_thm4_deg_le_9_approxDeg_sq`: `deg(f) ≤ 9 · deg̃_{1/3}(f)²` (optimal via `OR_n`),
     together with `BunThaler` (`≤ 4 · deg̃²`) and `BBCMW` (`≤ 25 · deg̃²`) counterparts.
   - `abkrt21_quartic_det_vs_approxDeg` & `abkrt21_quartic_det_vs_q2`: lowers `BBCMW`'s
     `D(f) ≤ 125 · deg̃(f)⁶` and `D(f) ≤ 8000 · Q₂(f)⁶` to **`D(f) ≤ 45 · deg̃_{1/3}(f)⁴ ≤
     54 · deg̃_{1/3}(f)⁴`** and **`D(f) ≤ 720 · Q₂(f)⁴`**.
4. **Read-Once Formulas (`Lemma 27`, `Theorem 6`), Exact-Degree Composition (`Tal 2013`), &
   Black-Box One-Sided Sensitivity (`Proposition 33`) (`Section 4`):**
   - `abkrt21_lem27_ro_deg_eq_n` (`deg(f) = n`) and `abkrt21_thm6_ro_approxDeg_lower`
     (`deg̃_{1/3}(f) ≥ √n / 3`, complementing Reichardt's *SODA 2011* `O(√n)` upper bound,
     `doi:10.1137/1.9781611973082.44`, and Barnum–Saks *JCSS* 2004,
     `doi:10.1016/j.jcss.2004.02.002`).
   - `tal13_exactDeg_compBlock`: `deg(f ◦ g) = deg(f) · deg(g)` (Tal, *ITCS 2013*,
     `doi:10.1145/2422436.2422485`).
   - `abkrt21_prop33_deg_le_s0_s1`: black-box derivation of `deg(f) ≤ s₀(f) · s₁(f)` from
     `deg ≤ s²` via `AND_k ◦ OR_l ◦ f`, plus the unconditional corollary `abkrt21_deg_le_s0_s1`.

## Scope and Attribution Notes

- To keep this module completely self-contained and axiom-free, Section 1 includes elementary
  proofs of `abkrt21_lem14_band_quadForm_le` (`ABKRT` Lemmas 13–14), Huang's `deg(f) ≤ λ(f)²`
  (`ABKRT` Theorem 1), and Midrijānis's `D(f) ≤ bs(f) · deg(f)`. Independent Lean mechanizations
  of those supporting results exist in prior public corpora (`Qatlib/ApproxDegree20` for
  Theorems 1–3 and Lemmas 9, 13–14, 26; `cslib-frontier` for Huang, Midrijānis, and Reichardt's
  read-once upper bound); they are reproduced here strictly as unconditional prerequisites for the
  new results in Sections 2–4.
- Randomized zero-error vs. bounded-error trade-offs (`R₀ = O(R₂² log N)`) follow Kulkarni and
  Tal (*Chicago J. Theor. Comput. Sci.* 2016(8), `doi:10.4086/cjtcs.2016.008`) and are not
  claimed as `Theorem 4`.
-/

set_option autoImplicit false

namespace PNP.ABKRT21ApproxDegQuarticAndReadOnceCore

open scoped BigOperators Matrix
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BunThalerDualCompositionCore (boolPM boolPM_true boolPM_false fourierChar HasDegreeLe
  compBlock ApproxDegLe)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe degLe_const degLe_bit degLe_zero_fun
  ExactDegLe exactDeg exactDegLe_exactDeg exactDeg_le exactDeg_le_n Q2Le)
open PNP.BBCMWBlockSensitivityDegreeCore (chi overwrite overwrite_univ altSum altSum_congr
  altSum_rep altSum_eq_zero_of_degLe altSum_eq_of_rep altSum_mono_self_ne_zero
  exists_ne_on_subcube_of_rep card_le_exactDeg_of_altSum_ne_zero prod_chi_eq weight
  orFn andFn parityFn andOrFn exactDeg_or exactDeg_and bs bs_le_five_approxDeg_sq
  bs_le_twenty_mul_sq_of_q2Le)
open PNP.CriticalBlockSensitivityCore (flipBlock HasSensitiveBlocks)
open PNP.DeterministicQueryLiftingCore (HasDTDepth)
open PNP.BBCMWQuantumVsDetQueryTheorem (hasDTDepth_congr hasDTDepth_mono hasDTDepth_const
  hasDTDepth_querySet detDepth detDepth_le hasSensitiveBlocks_of_restrict blocks_le_bs
  eq_flipBlock_diff blocksDisjoint_cons const_of_exactDegLe_zero degLe_restrict_mono
  diff_overwrite_subset)
open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq vecNorm vecNormSq_nonneg vecNorm_nonneg
  vecNorm_sq vecNormSq_eq_dotProduct matOpNorm matOpNorm_nonneg dotProduct_mulVec_le_matOpNorm
  abs_dotProduct_mulVec_le matOpNorm_diagonal_le matOpNorm_conj_of_symm_invol
  flipBit flipBit_self flipBit_ne_coord flipBit_flipBit flipBit_injective_coord
  hammingDist hammingDist_comm hammingDist_self hammingDist_flipBit hammingDist_eq_one_iff
  sensMatrix sensMatrix_nonneg sensMatrix_mulVec_apply spectralSens spectralSens_nonneg
  spectralSens_pos_iff_nonconst exists_sensitive_edge_of_ne abkrt21_thm29_adv1_composition
  sensAt sens0 sens1 maxSens sensAt_le_sens0 sensAt_le_sens1 abkrt21_lem32_spectralSens_le_sqrt_s0_s1
  spectralSens_le_maxSens)
open PNP.HadamardSchurGamma2ApproxDegCore (hasDegreeLe_iff_degLe BoundedApproxDegLe
  SignedBoundedApproxDegLe boundedApproxDegLe_iff_signed boundedApproxDeg boundedApproxDegLe_self
  boundedApproxDeg_le bbcmw_approxDeg_le_boundedApproxDeg boundedApproxDeg_le_bunThaler_approxDeg
  boundedApproxDeg_le_two_mul_of_q2Le hadamardMat hadamardMat_symm hadamardMat_mul_self
  hypercubeAdj weightDiag hadamardDiag hadamardDiag_symm matOpNorm_hadamardDiag_le_one
  abkrt21_lem11_hadamard_sensMatrix abkrt21_lem12_hadamardDiag_band abs_weight_sub_le_hammingDist
  abkrt21_thm18_optimal_lambda_le_approxDeg abkrt21_thm18_one_third
  abkrt21_thm18_bunThaler_one_third abkrt21_thm18_bbcmw_one_third)

/-! ## Section 1: Self-Contained Supporting Lemmas (`ABKRT Lemmas 13–14`, Huang, Midrijānis) -/

section SupportingFoundations

/-- Squared Euclidean norm bound from operator norm: `vecNormSq (A *ᵥ v) ≤ (matOpNorm A)² * vecNormSq v`. -/
theorem vecNormSq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    vecNormSq (A *ᵥ v) ≤ matOpNorm A ^ 2 * vecNormSq v := by
  by_cases h0 : vecNormSq (A *ᵥ v) = 0
  · rw [h0]; exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg v)
  · have hpos : 0 < vecNormSq (A *ᵥ v) := lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm h0)
    have hvn_pos : 0 < vecNorm (A *ᵥ v) := Real.sqrt_pos.mpr hpos
    have hdot : vecNormSq (A *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := vecNormSq_eq_dotProduct _
    have hle := abs_dotProduct_mulVec_le A (A *ᵥ v) v
    have h1 : vecNormSq (A *ᵥ v) ≤ matOpNorm A * vecNorm (A *ᵥ v) * vecNorm v := by
      calc vecNormSq (A *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := hdot
        _ ≤ |(A *ᵥ v) ⬝ᵥ (A *ᵥ v)| := le_abs_self _
        _ ≤ matOpNorm A * vecNorm (A *ᵥ v) * vecNorm v := hle
    have h2 : vecNorm (A *ᵥ v) ≤ matOpNorm A * vecNorm v := by
      have hsq : vecNorm (A *ᵥ v) * vecNorm (A *ᵥ v) = vecNormSq (A *ᵥ v) := by
        rw [← sq, vecNorm_sq]
      nlinarith
    have h3 := mul_self_le_mul_self (vecNorm_nonneg _) h2
    rw [← sq, ← sq, vecNorm_sq, mul_pow, vecNorm_sq] at h3
    exact h3

/-- Tail-sum telescoping identity for Hamming weight:
`∑_{r=1}^n ∑_{|x| ≥ r} a(x) = ∑_x |x| * a(x)`. -/
private theorem sum_Icc_weight_tail {n : ℕ} (a : Assignment n → ℝ) :
    ∑ r ∈ Finset.Icc 1 n, (∑ x ∈ Finset.univ.filter (fun x : Assignment n => r ≤ weight x), a x) =
      ∑ x : Assignment n, (weight x : ℝ) * a x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hwx : weight x ≤ n := by
    unfold weight
    exact (Finset.card_le_univ _).trans (by simp)
  have hfilt : (Finset.Icc 1 n).filter (fun r => r ≤ weight x) = Finset.Icc 1 (weight x) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt, Nat.card_Icc]
  have : weight x + 1 - 1 = weight x := by omega
  exact_mod_cast this

/-- **ABKRT '21 Lemmas 13–14 (`abkrt21_lem14_band_quadForm_le`):**
For any symmetric contraction `R` (`Rᵀ = R`, `‖R‖ ≤ 1`) banded at Hamming distance `d`
(`R x y = 0` whenever `hammingDist x y > d`), every unit vector `v` satisfies
`vᵀ (R X R - X) v ≤ d`. -/
theorem abkrt21_lem14_band_quadForm_le {n d : ℕ} {R : Matrix (Assignment n) (Assignment n) ℝ}
    (hR_symm : Rᵀ = R) (hR_norm : matOpNorm R ≤ 1)
    (hR_band : ∀ x y : Assignment n, d < hammingDist x y → R x y = 0)
    {v : Assignment n → ℝ} (hv : vecNormSq v = 1) :
    v ⬝ᵥ ((R * weightDiag n * R - weightDiag n) *ᵥ v) ≤ (d : ℝ) := by
  have hquad : v ⬝ᵥ ((R * weightDiag n * R - weightDiag n) *ᵥ v) =
      (∑ x : Assignment n, (weight x : ℝ) * (R *ᵥ v) x ^ 2) -
        (∑ x : Assignment n, (weight x : ℝ) * v x ^ 2) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hvr : v ᵥ* R = R *ᵥ v := by rw [← hR_symm, Matrix.vecMul_transpose, hR_symm]
      rw [hvr]
      simp only [dotProduct, weightDiag, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [dotProduct, weightDiag, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun x _ => by ring
  rw [hquad, ← sum_Icc_weight_tail (fun x => (R *ᵥ v) x ^ 2),
    ← sum_Icc_weight_tail (fun x => v x ^ 2)]
  let tailC : ℕ → ℝ := fun r =>
    ∑ x ∈ Finset.univ.filter (fun x : Assignment n => r ≤ weight x), (R *ᵥ v) x ^ 2
  let tailB : ℕ → ℝ := fun r =>
    ∑ x ∈ Finset.univ.filter (fun x : Assignment n => r ≤ weight x), v x ^ 2
  change (∑ r ∈ Finset.Icc 1 n, tailC r) - (∑ r ∈ Finset.Icc 1 n, tailB r) ≤ (d : ℝ)
  have htailC_le1 : ∀ r : ℕ, tailC r ≤ 1 := by
    intro r
    calc tailC r ≤ ∑ x : Assignment n, (R *ᵥ v) x ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
      _ = vecNormSq (R *ᵥ v) := rfl
      _ ≤ matOpNorm R ^ 2 * vecNormSq v := vecNormSq_mulVec_le R v
      _ ≤ 1 ^ 2 * 1 := by
          rw [hv, mul_one]
          nlinarith [matOpNorm_nonneg R]
      _ = 1 := by norm_num
  have hlem13 : ∀ r : ℕ, d < r → tailC r ≤ tailB (r - d) := by
    intro r hr
    let u : Assignment n → ℝ := fun x => if r - d ≤ weight x then v x else 0
    have hagree : ∀ y : Assignment n, r ≤ weight y → (R *ᵥ v) y = (R *ᵥ u) y := by
      intro y hy
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : r - d ≤ weight x
      · dsimp only [u]; rw [ite_eq_left hx]
      · have hdist : d < hammingDist y x := by
          have habs := abs_weight_sub_le_hammingDist y x
          have h1 := (abs_le.mp habs).2
          omega
        rw [hR_band y x hdist, zero_mul, zero_mul]
    calc tailC r = ∑ y ∈ Finset.univ.filter (fun y : Assignment n => r ≤ weight y), (R *ᵥ u) y ^ 2 :=
          Finset.sum_congr rfl fun y hy => by rw [hagree y (Finset.mem_filter.mp hy).2]
      _ ≤ ∑ y : Assignment n, (R *ᵥ u) y ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg _
      _ = vecNormSq (R *ᵥ u) := rfl
      _ ≤ matOpNorm R ^ 2 * vecNormSq u := vecNormSq_mulVec_le R u
      _ ≤ 1 * vecNormSq u := by
          have h1 : matOpNorm R ^ 2 ≤ 1 := by nlinarith [matOpNorm_nonneg R]
          exact mul_le_mul_of_nonneg_right h1 (vecNormSq_nonneg u)
      _ = tailB (r - d) := by
          dsimp only [tailB]
          rw [one_mul, vecNormSq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by dsimp only [u]; split_ifs <;> ring
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (min d n) ∪ Finset.Icc (d + 1) n := by
    ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min d n)) (Finset.Icc (d + 1) n) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_low : ∑ r ∈ Finset.Icc 1 (min d n), tailC r ≤ (d : ℝ) := by
    calc ∑ r ∈ Finset.Icc 1 (min d n), tailC r
        ≤ ∑ _r ∈ Finset.Icc 1 (min d n), (1 : ℝ) := Finset.sum_le_sum fun r _ => htailC_le1 r
      _ = ((Finset.Icc 1 (min d n)).card : ℝ) := by simp
      _ ≤ (d : ℝ) := by
          rw [Nat.card_Icc]
          have : min d n + 1 - 1 ≤ d := by omega
          exact_mod_cast this
  have hsum_high : ∑ r ∈ Finset.Icc (d + 1) n, tailC r ≤ ∑ j ∈ Finset.Icc 1 n, tailB j := by
    calc ∑ r ∈ Finset.Icc (d + 1) n, tailC r
        ≤ ∑ r ∈ Finset.Icc (d + 1) n, tailB (r - d) :=
            Finset.sum_le_sum fun r hr => hlem13 r (by have := (Finset.mem_Icc.mp hr).1; omega)
      _ = ∑ j ∈ (Finset.Icc (d + 1) n).image (fun r => r - d), tailB j := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            dsimp only at hab
            have ha' := (Finset.mem_Icc.mp ha).1
            have hb' := (Finset.mem_Icc.mp hb).1
            omega
      _ ≤ ∑ j ∈ Finset.Icc 1 n, tailB j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ =>
              Finset.sum_nonneg fun x _ => sq_nonneg _)
            intro j hj
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
            simp only [Finset.mem_Icc] at hr ⊢
            omega
  have hC : ∑ r ∈ Finset.Icc 1 n, tailC r =
      (∑ r ∈ Finset.Icc 1 (min d n), tailC r) + (∑ r ∈ Finset.Icc (d + 1) n, tailC r) := by
    rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- Explicit symmetric signed hypercube adjacency matrix `B_d` of Huang (2019):
`(B_d)_{y, z} = ∏_{j > i} (-1)^{y_j}` when `z = flipBit y i`, and `0` otherwise. -/
def huangMat (d : ℕ) : Matrix (Assignment d) (Assignment d) ℝ :=
  fun y z => ∑ i : Fin d, if z = flipBit y i then
    ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), chi (y j) else 0

/-- `huangMat d` is symmetric. -/
private theorem huangMat_symm (d : ℕ) : (huangMat d)ᵀ = huangMat d := by
  ext y z
  rw [Matrix.transpose_apply]
  unfold huangMat
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y = flipBit z i
  · have h' : z = flipBit y i := by rw [h, flipBit_flipBit]
    rw [ite_eq_left h, ite_eq_left h']
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := ne_of_gt (Finset.mem_filter.mp hj).2
    rw [h, flipBit_ne_coord z hne]
  · have h' : z ≠ flipBit y i := fun hz => h (by rw [hz, flipBit_flipBit])
    rw [ite_eq_right h, ite_eq_right h']

/-- Entrywise absolute value of `huangMat d` equals `hypercubeAdj d`. -/
private theorem abs_huangMat_eq_hypercubeAdj (d : ℕ) (y z : Assignment d) :
    |huangMat d y z| = hypercubeAdj d y z := by
  unfold huangMat hypercubeAdj
  by_cases h1 : hammingDist y z = 1
  · rw [ite_eq_left h1]
    obtain ⟨i₀, hi₀⟩ := hammingDist_eq_one_iff.mp h1
    rw [Finset.sum_eq_single i₀]
    · simp only [hi₀, ↓reduceIte, Finset.abs_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      cases y j <;> simp [chi]
    · intro i _ hne
      have hnz : z ≠ flipBit y i := fun h => hne (flipBit_injective_coord y (h.symm.trans hi₀))
      simp [hnz]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · rw [ite_eq_right h1]
    have h0 : ∀ i : Fin d, z ≠ flipBit y i := fun i h =>
      h1 (hammingDist_eq_one_iff.mpr ⟨i, h⟩)
    simp [h0]

/-- `huangMat d * huangMat d = d • 1` (Huang's anticommuting square identity). -/
private theorem huangMat_mul_self (d : ℕ) :
    huangMat d * huangMat d = (d : ℝ) • (1 : Matrix (Assignment d) (Assignment d) ℝ) := by
  ext x z
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let sgn : Assignment d → Fin d → ℝ := fun u i =>
    ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), chi (u j)
  have hexpand : ∑ y : Assignment d, huangMat d x y * huangMat d y z =
      ∑ i : Fin d, ∑ k : Fin d,
        if z = flipBit (flipBit x i) k then sgn x i * sgn (flipBit x i) k else 0 := by
    have hinner : ∀ y : Assignment d,
        huangMat d x y * huangMat d y z =
          ∑ i : Fin d, ∑ k : Fin d,
            if y = flipBit x i ∧ z = flipBit y k then sgn x i * sgn y k else 0 := by
      intro y
      unfold huangMat
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : y = flipBit x i <;> by_cases h2 : z = flipBit y k <;> simp [sgn, h1, h2]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (flipBit x i)]
    · simp
    · intro y _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hexpand]
  have hswap_flip : ∀ i k : Fin d, flipBit (flipBit x i) k = flipBit (flipBit x k) i := by
    intro i k; funext j
    by_cases hji : j = i <;> by_cases hjk : j = k
    · subst hji; subst hjk; rfl
    · subst hji; simp [flipBit, hjk]
    · subst hjk; simp [flipBit, hji]
    · simp [flipBit, hji, hjk]
  have hanti : ∀ i k : Fin d, i ≠ k →
      sgn x i * sgn (flipBit x i) k + sgn x k * sgn (flipBit x k) i = 0 := by
    have hlt_case : ∀ {a b : Fin d}, a < b →
        sgn x a * sgn (flipBit x a) b + sgn x b * sgn (flipBit x b) a = 0 := by
      intro a b hab
      have h1 : sgn (flipBit x a) b = sgn x b :=
        Finset.prod_congr rfl fun j hj => by
          have : j ≠ a := ne_of_gt (hab.trans (Finset.mem_filter.mp hj).2)
          rw [flipBit_ne_coord x this]
      have h2 : sgn (flipBit x b) a = -sgn x a := by
        have hb_mem : b ∈ Finset.univ.filter (fun j : Fin d => a < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
        dsimp only [sgn]
        rw [← Finset.mul_prod_erase _ _ hb_mem, ← Finset.mul_prod_erase _ (fun j => chi (x j)) hb_mem]
        have hrest : ∏ j ∈ (Finset.univ.filter fun j : Fin d => a < j).erase b, chi (flipBit x b j) =
            ∏ j ∈ (Finset.univ.filter fun j : Fin d => a < j).erase b, chi (x j) :=
          Finset.prod_congr rfl fun j hj => by rw [flipBit_ne_coord x (Finset.mem_erase.mp hj).1]
        rw [hrest, flipBit_self]
        have hchi : chi (!x b) = -chi (x b) := by cases x b <;> simp [chi]
        rw [hchi]; ring
      rw [h1, h2]; ring
    intro i k hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact hlt_case hlt
    · rw [add_comm]; exact hlt_case hgt
  let F : Fin d → Fin d → ℝ := fun i k =>
    if z = flipBit (flipBit x i) k then sgn x i * sgn (flipBit x i) k else 0
  have hdiag : ∑ i : Fin d, F i i = if x = z then (d : ℝ) else 0 := by
    have hterm : ∀ i : Fin d, F i i = if x = z then (1 : ℝ) else 0 := fun i => by
      dsimp only [F]
      rw [flipBit_flipBit]
      by_cases hxz : x = z
      · subst hxz
        simp only [↓reduceIte, sgn]
        have hsq : ∀ u : Assignment d, ∀ S : Finset (Fin d),
            (∏ j ∈ S, chi (u j)) * (∏ j ∈ S, chi (u j)) = 1 := fun u S => by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun j _ => ?_
          cases u j <;> simp [chi]
        have hsame : ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), chi (flipBit x i j) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), chi (x j) :=
          Finset.prod_congr rfl fun j hj => by
            rw [flipBit_ne_coord x (ne_of_gt (Finset.mem_filter.mp hj).2)]
        rw [hsame]
        exact hsq x _
      · have hne : z ≠ x := Ne.symm hxz
        simp [hxz, hne]
    simp_rw [hterm]
    by_cases hxz : x = z
    · simp [hxz]
    · simp [hxz]
  have hoff : ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, F i k = 0 := by
    have hsym : ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, F i k =
        ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, F k i := by
      have h1 : ∀ g : Fin d → Fin d → ℝ,
          ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, g i k =
            ∑ i : Fin d, ∑ k : Fin d, if k ≠ i then g i k else 0 := fun g =>
        Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter]
          congr 1; ext k; simp [Finset.mem_erase]
      rw [h1 F, h1 (fun i k => F k i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        by_cases hki : k = i <;> simp [hki, Ne.symm]
    have hadd : (∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, F i k) +
        (∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, F k i) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      dsimp only [F]
      rw [hswap_flip k i]
      split_ifs
      · exact hanti i k (Ne.symm hki)
      · ring
    linarith
  have hsplit_sum : ∑ i : Fin d, ∑ k : Fin d, F i k =
      (∑ i : Fin d, F i i) + (∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, F i k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  change ∑ i : Fin d, ∑ k : Fin d, F i k = (d : ℝ) * if x = z then 1 else 0
  rw [hsplit_sum, hdiag, hoff, add_zero]
  split_ifs <;> ring

/-- Signed parity diagonal matrix `D_par = diag((-1)^{|x|})` anticommutes with `huangMat d`. -/
private theorem parityDiag_mul_huangMat_mul_parityDiag (d : ℕ) :
    let D : Matrix (Assignment d) (Assignment d) ℝ :=
      Matrix.diagonal fun y : Assignment d => ∏ i : Fin d, chi (y i)
    D * huangMat d * D = -huangMat d := by
  intro D
  ext y z
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  by_cases h1 : hammingDist y z = 1
  · obtain ⟨i₀, hi₀⟩ := hammingDist_eq_one_iff.mp h1
    have hflip : (∏ i : Fin d, chi (y i)) * (∏ i : Fin d, chi (z i)) = -1 := by
      rw [hi₀, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : ∏ j ∈ Finset.univ.erase i₀, (chi (y j) * chi (flipBit y i₀ j)) = 1 :=
        Finset.prod_eq_one fun j hj => by
          rw [flipBit_ne_coord y (Finset.mem_erase.mp hj).1]
          cases y j <;> simp [chi]
      rw [hrest, mul_one, flipBit_self]
      cases y i₀ <;> simp [chi]
    calc (∏ i : Fin d, chi (y i)) * huangMat d y z * (∏ i : Fin d, chi (z i))
        = ((∏ i : Fin d, chi (y i)) * (∏ i : Fin d, chi (z i))) * huangMat d y z := by ring
      _ = -huangMat d y z := by rw [hflip]; ring
  · have h0 : huangMat d y z = 0 := by
      have ha := abs_huangMat_eq_hypercubeAdj d y z
      simp only [hypercubeAdj, h1, ↓reduceIte] at ha
      exact abs_eq_zero.mp ha
    simp [h0]

/-- A full-degree Boolean function on `{0, 1}^d` induces a subset `Sbig` of size `> 2^(d-1)`
on which every hypercube edge is sensitive (`g y ≠ g z`). -/
private theorem huang_subcube_unbalanced {d : ℕ} (hd : 0 < d) {g : Assignment d → Bool}
    (halt_g : altSum Finset.univ (fun _ => false) (fun y => bitVal ℝ (g y)) ≠ 0) :
    ∃ (Sbig : Finset (Assignment d)),
      2 ^ (d - 1) < Sbig.card ∧
      ∀ y ∈ Sbig, ∀ z ∈ Sbig, hammingDist y z = 1 → g y ≠ g z := by
  classical
  let hpar : Assignment d → Bool := fun y => xor (g y) (parityFn d y)
  let A : Finset (Assignment d) := Finset.univ.filter fun y => hpar y = false
  let B : Finset (Assignment d) := Finset.univ.filter fun y => hpar y = true
  have hAB_diff : (B.card : ℝ) - (A.card : ℝ) ≠ 0 := by
    have h1 : (B.card : ℝ) - (A.card : ℝ) =
        ∑ y : Assignment d, (∏ i : Fin d, chi (y i)) * (2 * bitVal ℝ (g y) - 1) := by
      have hterm : ∀ y : Assignment d,
          (∏ i : Fin d, chi (y i)) * (2 * bitVal ℝ (g y) - 1) =
            (if hpar y = true then (1 : ℝ) else 0) - (if hpar y = false then (1 : ℝ) else 0) := by
        intro y
        rw [prod_chi_eq]
        rcases Nat.even_or_odd (Finset.univ.filter fun i : Fin d => y i = true).card with he | ho
        · have hp : parityFn d y = false := by
            simp [parityFn, weight, Nat.even_iff.mp he]
          rw [he.neg_one_pow]
          cases hgy : g y <;> simp [hpar, hp, hgy, bitVal]; norm_num
        · have hp : parityFn d y = true := by
            simp [parityFn, weight, Nat.odd_iff.mp ho]
          rw [ho.neg_one_pow]
          cases hgy : g y <;> simp [hpar, hp, hgy, bitVal]; norm_num
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      rfl
    have h2 : ∑ y : Assignment d, (∏ i : Fin d, chi (y i)) * (2 * bitVal ℝ (g y) - 1) =
        2 * altSum Finset.univ (fun _ => false) (fun y => bitVal ℝ (g y)) := by
      have h0 : altSum Finset.univ (fun _ => false) (fun _ => (1 : ℝ)) = 0 :=
        altSum_eq_zero_of_degLe _ (degLe_const 1) (by simpa using hd)
      unfold altSum at h0 ⊢
      simp only [overwrite_univ, mul_one] at h0 ⊢
      have hsplit : ∑ y : Assignment d, (∏ i : Fin d, chi (y i)) * (2 * bitVal ℝ (g y) - 1) =
          2 * (∑ y : Assignment d, (∏ i : Fin d, chi (y i)) * bitVal ℝ (g y)) -
            ∑ y : Assignment d, (∏ i : Fin d, chi (y i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsplit, h0, sub_zero]
    rw [h1, h2]
    exact mul_ne_zero two_ne_zero halt_g
  have hAB_sum : A.card + B.card = 2 ^ d := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Assignment d)))
      (fun y => hpar y = false)
    have hB : (Finset.univ.filter fun y : Assignment d => ¬ hpar y = false) = B := by
      ext y; simp [B]
    rw [hB, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
    exact htot
  have hsame_g : ∀ (b : Bool) (y z : Assignment d),
      hpar y = b → hpar z = b → hammingDist y z = 1 → g y ≠ g z := by
    intro b y z hy hz h1
    obtain ⟨j, rfl⟩ := hammingDist_eq_one_iff.mp h1
    have hpar_flip : parityFn d (flipBit y j) = !parityFn d y := by
      have hw : weight (flipBit y j) = if y j = true then weight y - 1 else weight y + 1 := by
        have hfb : flipBit y j = flipBlock y {j} := by
          funext i; by_cases hij : i = j <;> simp [flipBit, flipBlock, hij]
        rw [hfb]
        cases hyj : y j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact PNP.BBCMWBlockSensitivityDegreeCore.weight_flip_of_false hyj
        · simp only [↓reduceIte]
          have h := PNP.BBCMWBlockSensitivityDegreeCore.weight_flip_of_true hyj
          omega
      have hmod : weight (flipBit y j) % 2 ≠ weight y % 2 := by
        rw [hw]
        cases hyj : y j
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          have hw1 : 1 ≤ weight y := Finset.card_pos.mpr ⟨j, by simp [hyj]⟩
          omega
      unfold parityFn
      rcases Nat.mod_two_eq_zero_or_one (weight y) with h0 | h1'
      · have h1'' : weight (flipBit y j) % 2 = 1 := by
          have : weight (flipBit y j) % 2 < 2 := Nat.mod_lt _ (by decide)
          omega
        simp [h0, h1'']
      · have h0'' : weight (flipBit y j) % 2 = 0 := by
          have : weight (flipBit y j) % 2 < 2 := Nat.mod_lt _ (by decide)
          omega
        simp [h0'', h1']
    intro hgeq
    have hsame : hpar (flipBit y j) = hpar y := hz.trans hy.symm
    dsimp only [hpar] at hsame
    rw [← hgeq, hpar_flip] at hsame
    cases g y <;> cases parityFn d y <;> simp at hsame
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hne_card : A.card ≠ B.card := fun h => hAB_diff (by rw [h, sub_self])
  rcases lt_or_gt_of_ne hne_card with hlt | hgt
  · refine ⟨B, by omega, fun y hy z hz h1 =>
      hsame_g true y z (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 h1⟩
  · refine ⟨A, by omega, fun y hy z hz h1 =>
      hsame_g false y z (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 h1⟩

/-- Every subset `Sbig ⊆ {0, 1}^d` of size `> 2^(d-1)` supports a nonzero `√d`-eigenvector of
`huangMat d`. -/
private theorem huang_exists_eigenvector_supported {d : ℕ} (hd : 0 < d)
    (Sbig : Finset (Assignment d)) (hSbig_card : 2 ^ (d - 1) < Sbig.card) :
    ∃ v : Assignment d → ℝ,
      v ≠ 0 ∧ huangMat d *ᵥ v = Real.sqrt (d : ℝ) • v ∧ ∀ y, y ∉ Sbig → v y = 0 := by
  classical
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdr_pos
  let P : Matrix (Assignment d) (Assignment d) ℝ :=
    (1 / 2 : ℝ) • ((1 : Matrix (Assignment d) (Assignment d) ℝ) +
      (1 / Real.sqrt (d : ℝ)) • huangMat d)
  let Q : Matrix (Assignment d) (Assignment d) ℝ :=
    (1 / 2 : ℝ) • ((1 : Matrix (Assignment d) (Assignment d) ℝ) -
      (1 / Real.sqrt (d : ℝ)) • huangMat d)
  have hP_add_Q : P + Q = 1 := by
    ext y z
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP_mul_Q : P * Q = 0 := by
    have hB2 := huangMat_mul_self d
    have hsq : (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ)) * (d : ℝ) = 1 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hdr_pos.le]
      field_simp [hdr_pos.ne']
    calc P * Q = (1 / 4 : ℝ) •
          ((1 : Matrix (Assignment d) (Assignment d) ℝ) -
            ((1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ))) • (huangMat d * huangMat d)) := by
          dsimp only [P, Q]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, smul_smul]
          ext y z
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
      _ = 0 := by
          rw [hB2, smul_smul, hsq, one_smul, sub_self, smul_zero]
  have hP_idem : P * P = P := by
    calc P * P = P * (1 - Q) := by rw [← hP_add_Q]; simp
      _ = P - P * Q := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = P := by rw [hP_mul_Q, sub_zero]
  have hBP : huangMat d * P = Real.sqrt (d : ℝ) • P := by
    have hB2 := huangMat_mul_self d
    have hdiv : (1 / Real.sqrt (d : ℝ)) * (d : ℝ) = Real.sqrt (d : ℝ) := by
      calc (1 / Real.sqrt (d : ℝ)) * (d : ℝ)
          = (1 / Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
              rw [Real.mul_self_sqrt hdr_pos.le]
        _ = Real.sqrt (d : ℝ) := by field_simp [hsqd_pos.ne']
    dsimp only [P]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hB2, smul_smul, hdiv]
    ext y z
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [hsqd_pos.ne']
    ring
  let Dpar : Matrix (Assignment d) (Assignment d) ℝ :=
    Matrix.diagonal fun y : Assignment d => ∏ i : Fin d, chi (y i)
  have hDpar_sq : Dpar * Dpar = 1 := by
    ext y z
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => by cases y i <;> simp [chi]
    · simp [hyz]
  have hDpar_P : Dpar * P * Dpar = Q := by
    have hanti := parityDiag_mul_huangMat_mul_parityDiag d
    dsimp only [P, Q]
    calc Dpar * ((1 / 2 : ℝ) • (1 + (1 / Real.sqrt (d : ℝ)) • huangMat d)) * Dpar
        = (1 / 2 : ℝ) • (Dpar * Dpar + (1 / Real.sqrt (d : ℝ)) • (Dpar * huangMat d * Dpar)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_one]
      _ = (1 / 2 : ℝ) • (1 - (1 / Real.sqrt (d : ℝ)) • huangMat d) := by
            rw [hDpar_sq, hanti, smul_neg, sub_eq_add_neg]
  let W : Submodule ℝ (Assignment d → ℝ) := LinearMap.range (Matrix.toLin' P)
  let W' : Submodule ℝ (Assignment d → ℝ) := LinearMap.range (Matrix.toLin' Q)
  have hsup : W ⊔ W' = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = P *ᵥ v + Q *ᵥ v := by
      rw [← Matrix.add_mulVec, hP_add_Q, Matrix.one_mulVec]
    rw [hv]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hinf : W ⊓ W' = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    change P *ᵥ a = 0
    have hPb : P *ᵥ (P *ᵥ a) = 0 := by
      have hb' : Q *ᵥ b = P *ᵥ a := hb
      rw [← hb', Matrix.mulVec_mulVec, hP_mul_Q, Matrix.zero_mulVec]
    rw [Matrix.mulVec_mulVec, hP_idem] at hPb
    exact hPb
  have hfin_eq : Module.finrank ℝ W = Module.finrank ℝ W' := by
    have hDpar_Q : Dpar * Q * Dpar = P := by
      rw [← hDpar_P]
      calc Dpar * (Dpar * P * Dpar) * Dpar
          = (Dpar * Dpar) * P * (Dpar * Dpar) := by simp [Matrix.mul_assoc]
        _ = P := by rw [hDpar_sq, Matrix.one_mul, Matrix.mul_one]
    let eD : W ≃ₗ[ℝ] W' :=
      { toFun := fun x => ⟨Dpar *ᵥ x.1, by
          obtain ⟨a, ha⟩ := x.2
          refine ⟨Dpar *ᵥ a, ?_⟩
          change Q *ᵥ (Dpar *ᵥ a) = Dpar *ᵥ x.1
          rw [← ha, Matrix.toLin'_apply, ← hDpar_P, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            hDpar_sq, Matrix.mul_one, ← Matrix.mulVec_mulVec]⟩
        invFun := fun x => ⟨Dpar *ᵥ x.1, by
          obtain ⟨b, hb⟩ := x.2
          refine ⟨Dpar *ᵥ b, ?_⟩
          change P *ᵥ (Dpar *ᵥ b) = Dpar *ᵥ x.1
          rw [← hb, Matrix.toLin'_apply, ← hDpar_Q, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            hDpar_sq, Matrix.mul_one, ← Matrix.mulVec_mulVec]⟩
        map_add' := fun x y => Subtype.ext (Matrix.mulVec_add Dpar x.1 y.1)
        map_smul' := fun r x => Subtype.ext (Matrix.mulVec_smul Dpar r x.1)
        left_inv := fun x => Subtype.ext (by
          show Dpar *ᵥ (Dpar *ᵥ x.1) = x.1
          rw [Matrix.mulVec_mulVec, hDpar_sq, Matrix.one_mulVec])
        right_inv := fun x => Subtype.ext (by
          show Dpar *ᵥ (Dpar *ᵥ x.1) = x.1
          rw [Matrix.mulVec_mulVec, hDpar_sq, Matrix.one_mulVec]) }
    exact eD.finrank_eq
  have hfin_W : Module.finrank ℝ W = 2 ^ (d - 1) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hfin_eq, Module.finrank_pi_fintype] at hadd
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hadd
    have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    omega
  let res : W →ₗ[ℝ] ({ y : Assignment d // y ∉ Sbig } → ℝ) :=
    { toFun := fun v y => v.1 y.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnot_inj : ¬ Function.Injective res := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hfin_W, Module.finrank_pi_fintype] at hle
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle
    have hcard_c : Fintype.card { y : Assignment d // y ∉ Sbig } = 2 ^ d - Sbig.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp
    rw [hcard_c] at hle
    have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpos : 0 < 2 ^ (d - 1) := by positivity
    omega
  have hex_v : ∃ v : Assignment d → ℝ, v ≠ 0 ∧ P *ᵥ v = v ∧ ∀ y, y ∉ Sbig → v y = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro ⟨v, a, ha⟩ hres
    apply Subtype.ext
    by_contra hv0
    have hPv : P *ᵥ v = v := by
      rw [← ha, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP_idem]
    obtain ⟨y, hy, hvy⟩ := hnone v hv0 hPv
    exact hvy (congrFun hres ⟨y, hy⟩)
  obtain ⟨v, hv_ne, hPv, hv_supp⟩ := hex_v
  refine ⟨v, hv_ne, ?_, hv_supp⟩
  calc huangMat d *ᵥ v = huangMat d *ᵥ (P *ᵥ v) := by rw [hPv]
    _ = (huangMat d * P) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = (Real.sqrt (d : ℝ) • P) *ᵥ v := by rw [hBP]
    _ = Real.sqrt (d : ℝ) • (P *ᵥ v) := Matrix.smul_mulVec _ _ _
    _ = Real.sqrt (d : ℝ) • v := by rw [hPv]

/-- **Huang's Sensitivity–Degree Theorem (`huang_exactDeg_le_spectralSens_sq`, ABKRT Theorem 1):**
For every total Boolean function `f : Assignment n → Bool`, `(exactDeg f : ℝ) ≤ spectralSens f ^ 2`.
Included here as a self-contained prerequisite (see module docstring for prior corpus attribution). -/
theorem huang_exactDeg_le_spectralSens_sq {n : ℕ} (f : Assignment n → Bool) :
    (exactDeg f : ℝ) ≤ spectralSens f ^ 2 := by
  classical
  set d := exactDeg f with hd_def
  by_cases hd0 : d = 0
  · rw [hd0]; simp [sq_nonneg]
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    obtain ⟨c, hc, hrep⟩ := exactDegLe_exactDeg f
    dsimp only at hrep
    have hexS : ∃ S : Finset (Fin n), S.card = d ∧ c S ≠ 0 := by
      by_contra hall
      push Not at hall
      have hlt : ExactDegLe f (d - 1) := by
        refine ⟨c, fun S hS => ?_, hrep⟩
        by_cases heq : S.card = d
        · exact hall S heq
        · exact hc S (by omega)
      have hle := exactDeg_le hlt
      omega
    obtain ⟨S, hScard, hcS⟩ := hexS
    let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let embed : Assignment d → Assignment n := fun y i =>
      if h : i ∈ S then y (e.symm ⟨i, h⟩) else false
    let g : Assignment d → Bool := fun y => f (embed y)
    have hembed_flip : ∀ (y : Assignment d) (j : Fin d),
        embed (flipBit y j) = flipBit (embed y) (e j).val := by
      intro y j
      funext i
      by_cases hi : i ∈ S
      · by_cases hij : i = (e j).val
        · subst hij
          simp [embed, (e j).property, flipBit]
        · have hne : e.symm ⟨i, hi⟩ ≠ j := fun h => hij (by
            have := congrArg (fun k => (e k).val) h
            simpa using this)
          simp only [embed, hi, ↓reduceDIte, flipBit, hne, hij, ↓reduceIte]
      · have hij : i ≠ (e j).val := fun h => hi (h ▸ (e j).property)
        simp [embed, hi, flipBit, hij]
    have hembed_inj : Function.Injective embed := by
      intro y₁ y₂ h
      funext j
      have hj := congrFun h (e j).val
      simp only [embed, (e j).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at hj
      exact hj
    have halt_g : altSum Finset.univ (fun _ => false) (fun y => bitVal ℝ (g y)) ≠ 0 := by
      have hrep_g : ∀ y : Assignment d,
          bitVal ℝ (g y) = ∑ T ∈ S.powerset,
            c T * mono ℝ (Finset.univ.filter fun j : Fin d => (e j).val ∈ T) y := by
        intro y
        dsimp only [g]
        rw [hrep (embed y)]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ S.powerset)]
        · refine Finset.sum_congr rfl fun T hT => ?_
          congr 1
          have hTS : T ⊆ S := Finset.mem_powerset.mp hT
          unfold mono
          refine Finset.prod_bij (fun j _ => (e j).val) ?_ ?_ ?_ ?_
          · intro j hj; exact (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
          · intro i hiT
            refine ⟨e.symm ⟨i, hTS hiT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hiT]⟩,
              by simp⟩
          · intro j _
            simp only [embed, (e j).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · intro T _ hnot
          have hns : ¬ T ⊆ S := fun h => hnot (Finset.mem_powerset.mpr h)
          obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp hns
          have hm0 : mono ℝ T (embed y) = 0 := by
            unfold mono
            refine Finset.prod_eq_zero hi₀T ?_
            simp [embed, hi₀S]
          rw [hm0, mul_zero]
      have hlin : altSum Finset.univ (fun _ => false) (fun y => bitVal ℝ (g y)) =
          ∑ T ∈ S.powerset, c T * altSum Finset.univ (fun _ => false)
            (mono ℝ (Finset.univ.filter fun j : Fin d => (e j).val ∈ T)) := by
        unfold altSum
        simp_rw [overwrite_univ, hrep_g, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hlin, Finset.sum_eq_single S]
      · have hall : (Finset.univ.filter fun j : Fin d => (e j).val ∈ S) = Finset.univ := by
          ext j; simp
        rw [hall]
        exact mul_ne_zero hcS (altSum_mono_self_ne_zero _ _)
      · intro T hT hne
        have hsub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hT, hne⟩
        obtain ⟨i₀, hi₀S, hi₀T⟩ := Finset.exists_of_ssubset hsub
        let U : Finset (Fin d) := Finset.univ.filter fun j : Fin d => (e j).val ∈ T
        have hlt : U.card < (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
          intro heq
          have hm : e.symm ⟨i₀, hi₀S⟩ ∈ U := by rw [heq]; exact Finset.mem_univ _
          have := (Finset.mem_filter.mp hm).2
          simp at this
          exact hi₀T this
        have hdegU : DegLe ℝ (mono ℝ U) U.card :=
          ⟨fun V => if V = U then 1 else 0, fun V hV => by
              simp [show V ≠ U by intro h; subst h; omega],
            fun y => by simp⟩
        rw [altSum_eq_zero_of_degLe _ hdegU hlt, mul_zero]
      · intro h; exact (h (Finset.mem_powerset_self S)).elim
    obtain ⟨Sbig, hSbig_card, hSbig_sens⟩ := huang_subcube_unbalanced hd halt_g
    obtain ⟨v, hv_ne, hBv, hv_supp⟩ := huang_exists_eigenvector_supported hd Sbig hSbig_card
    have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hsqd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdr_pos
    have hv_norm_pos : 0 < vecNormSq v := by
      have hex : ∃ y, v y ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨y₀, hy₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hy₀)
        (Finset.single_le_sum (fun y _ => sq_nonneg (v y)) (Finset.mem_univ y₀))
    let u : Assignment d → ℝ := fun y => |v y| / Real.sqrt (vecNormSq v)
    have hu_norm : vecNormSq u = 1 := by
      unfold vecNormSq
      have hsq : Real.sqrt (vecNormSq v) ^ 2 = vecNormSq v := Real.sq_sqrt hv_norm_pos.le
      have hterm : ∀ y : Assignment d, u y ^ 2 = v y ^ 2 / vecNormSq v := fun y => by
        dsimp only [u]; rw [div_pow, sq_abs, hsq]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hv_norm_pos.ne'
    have hsqd_le_g : Real.sqrt (d : ℝ) ≤ u ⬝ᵥ (sensMatrix g *ᵥ u) := by
      have hpw : ∀ y : Assignment d,
          Real.sqrt (d : ℝ) * |v y| ≤ (sensMatrix g *ᵥ fun z => |v z|) y := by
        intro y
        by_cases hy : y ∈ Sbig
        · have heq : Real.sqrt (d : ℝ) * |v y| = |(huangMat d *ᵥ v) y| := by
            rw [hBv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hsqd_pos]
          rw [heq]
          calc |(huangMat d *ᵥ v) y|
              = |∑ z : Assignment d, huangMat d y z * v z| := rfl
            _ ≤ ∑ z : Assignment d, |huangMat d y z * v z| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ z : Assignment d, hypercubeAdj d y z * |v z| :=
                Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_huangMat_eq_hypercubeAdj]
            _ = ∑ z : Assignment d, sensMatrix g y z * |v z| := by
                refine Finset.sum_congr rfl fun z _ => ?_
                by_cases hz : z ∈ Sbig
                · by_cases h1 : hammingDist y z = 1
                  · have hne := hSbig_sens y hy z hz h1
                    simp [hypercubeAdj, sensMatrix, h1, hne]
                  · simp [hypercubeAdj, sensMatrix, h1]
                · rw [hv_supp z hz, abs_zero, mul_zero, mul_zero]
            _ = (sensMatrix g *ᵥ fun z => |v z|) y := rfl
        · rw [hv_supp y hy, abs_zero, mul_zero]
          exact Finset.sum_nonneg fun z _ => mul_nonneg (sensMatrix_nonneg g y z) (abs_nonneg _)
      have hmul : Real.sqrt (d : ℝ) * vecNormSq v ≤ (fun y => |v y|) ⬝ᵥ (sensMatrix g *ᵥ fun z => |v z|) := by
        calc Real.sqrt (d : ℝ) * vecNormSq v
            = ∑ y : Assignment d, |v y| * (Real.sqrt (d : ℝ) * |v y|) := by
                rw [vecNormSq, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by rw [← sq_abs]; ring
          _ ≤ ∑ y : Assignment d, |v y| * (sensMatrix g *ᵥ fun z => |v z|) y :=
                Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpw y) (abs_nonneg _)
          _ = (fun y => |v y|) ⬝ᵥ (sensMatrix g *ᵥ fun z => |v z|) := rfl
      have hscale : u ⬝ᵥ (sensMatrix g *ᵥ u) =
          ((fun y => |v y|) ⬝ᵥ (sensMatrix g *ᵥ fun z => |v z|)) / vecNormSq v := by
        simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        have hsr : Real.sqrt (vecNormSq v) ≠ 0 := (Real.sqrt_pos.mpr hv_norm_pos).ne'
        field_simp [hsr, hv_norm_pos.ne']
        rw [Real.sq_sqrt hv_norm_pos.le]
        ring
      rw [hscale, le_div_iff₀ hv_norm_pos]
      exact hmul
    let U : Assignment n → ℝ := fun x =>
      if h : ∃ y : Assignment d, embed y = x then u (Classical.choose h) else 0
    have hU_embed : ∀ y : Assignment d, U (embed y) = u y := fun y => by
      have hex : ∃ y' : Assignment d, embed y' = embed y := ⟨y, rfl⟩
      dsimp only [U]
      rw [dite_eq_left hex]
      exact congrArg u (hembed_inj (Classical.choose_spec hex))
    have hU_norm : vecNormSq U = 1 := by
      unfold vecNormSq
      rw [← Finset.sum_subset (s₁ := Finset.univ.image embed) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h => hembed_inj h)]
        simp_rw [hU_embed]
        exact hu_norm
      · intro x _ hx
        have hnex : ¬ ∃ y : Assignment d, embed y = x := by
          rintro ⟨y, rfl⟩
          exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ y))
        simp [U, hnex]
    have hU_dot : u ⬝ᵥ (sensMatrix g *ᵥ u) ≤ U ⬝ᵥ (sensMatrix f *ᵥ U) := by
      simp only [dotProduct, sensMatrix_mulVec_apply]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image embed) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h => hembed_inj h)]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [hU_embed y]
        have hu_nn : 0 ≤ u y := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ hu_nn
        have hsub : ∑ j : Fin d, (if g y ≠ g (flipBit y j) then u (flipBit y j) else 0) =
            ∑ i ∈ Finset.univ.image (fun j : Fin d => (e j).val),
              if f (embed y) ≠ f (flipBit (embed y) i) then U (flipBit (embed y) i) else 0 := by
          rw [Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hembed_flip y j, hU_embed (flipBit y j)]
        rw [hsub]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
        split_ifs
        · dsimp only [U]; split_ifs
          · exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
          · exact le_rfl
        · exact le_rfl
      · intro x _ hx
        have hnex : ¬ ∃ y : Assignment d, embed y = x := by
          rintro ⟨y, rfl⟩
          exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ y))
        simp [U, hnex]
    have hsqd_le_lam : Real.sqrt (d : ℝ) ≤ spectralSens f :=
      hsqd_le_g.trans (hU_dot.trans (dotProduct_mulVec_le_matOpNorm (sensMatrix f) hU_norm hU_norm))
    have hsq := mul_self_le_mul_self hsqd_pos.le hsqd_le_lam
    rw [Real.mul_self_sqrt hdr_pos.le, ← sq] at hsq
    exact hsq

/-- **Midrijānis (2004) Recursive Decision-Tree Bound (`hasDTDepth_bs_mul_deg`):**
If `ExactDegLe g d` and every input has at most `b` disjoint sensitive blocks, then
`HasDTDepth g (b * d)`. Querying a single maxonomial `M` (`|M| ≤ d`) decreases the block
sensitivity by at least `1` on every branch. -/
private theorem hasDTDepth_bs_mul_deg {n d : ℕ} :
    ∀ (b : ℕ) (g : Assignment n → Bool), ExactDegLe g d →
      (∀ x m, HasSensitiveBlocks g x m → m ≤ b) → HasDTDepth g (b * d) := by
  intro b
  induction b with
  | zero =>
      intro g _ hb
      refine hasDTDepth_mono (hasDTDepth_const fun x y => ?_) (Nat.zero_le _)
      by_contra hne
      let D : Finset (Fin n) := Finset.univ.filter fun i => y i ≠ x i
      have h1 : HasSensitiveBlocks g x 1 := by
        refine ⟨fun _ => D, fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => ?_⟩
        rw [← eq_flipBlock_diff x y]
        exact Ne.symm hne
      have := hb x 1 h1
      omega
  | succ b ih =>
      intro g hg hb
      classical
      set k := exactDeg g with hk_def
      have hk_le : k ≤ d := exactDeg_le hg
      by_cases hk0 : k = 0
      · exact hasDTDepth_mono
          (hasDTDepth_const (const_of_exactDegLe_zero (hk0 ▸ exactDegLe_exactDeg g)))
          (Nat.zero_le _)
      · obtain ⟨c, hc, hrep⟩ := exactDegLe_exactDeg g
        have hexM : ∃ M : Finset (Fin n), M.card = k ∧ c M ≠ 0 := by
          by_contra hall
          push Not at hall
          have hlt : ExactDegLe g (k - 1) := by
            refine ⟨c, fun S hS => ?_, hrep⟩
            by_cases heq : S.card = k
            · exact hall S heq
            · exact hc S (by omega)
          have hle := exactDeg_le hlt
          omega
        obtain ⟨M, hMcard, hcM⟩ := hexM
        have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
        have hstep := hasDTDepth_querySet M (f := g) (d := b * d) fun a => by
          refine ih (fun x => g (overwrite x M a)) ?_ ?_
          · obtain ⟨cd, hcd, hrepd⟩ := hg
            have hterm : ∀ S : Finset (Fin n),
                DegLe ℝ (fun x => cd S * mono ℝ S (overwrite x M a)) d := by
              intro S
              by_cases hS : d < S.card
              · exact (degLe_zero_fun d).congr fun x => by simp [hcd S hS]
              · exact ((degLe_restrict_mono S M a).const_mul (cd S)).mono_deg
                  ((Finset.card_filter_le _ _).trans (by omega))
            exact (DegLe.sum Finset.univ fun S _ => hterm S).congr fun x => hrepd _
          · intro x m hm
            obtain ⟨B, hBdisj, hBdisjM, hBsens⟩ := hasSensitiveBlocks_of_restrict hm
            let z : Assignment n := overwrite x M a
            obtain ⟨y, hy⟩ := exists_ne_on_subcube_of_rep (p := fun w => bitVal ℝ (g w))
              hc hrep hMcard hcM hMne z
            let D : Finset (Fin n) := Finset.univ.filter fun j => overwrite z M y j ≠ z j
            have hDsub : D ⊆ M := diff_overwrite_subset z y M
            have hDdisj : ∀ i : Fin m, Disjoint D (B i) := fun i =>
              Finset.disjoint_of_subset_left hDsub (hBdisjM i).symm
            have hDsens : g (flipBlock z D) ≠ g z := by
              rw [← eq_flipBlock_diff z (overwrite z M y)]
              intro heq
              exact hy (congrArg (bitVal ℝ) heq)
            have hm1 : HasSensitiveBlocks g z (m + 1) := by
              refine ⟨Fin.cons D B, blocksDisjoint_cons hBdisj hDdisj, fun i => ?_⟩
              induction i using Fin.cases with
              | zero => exact hDsens
              | succ i => exact hBsens i
            have := hb z (m + 1) hm1
            omega
        refine hasDTDepth_mono hstep ?_
        have hcalc : (b + 1) * d = d + b * d := by ring
        omega

/-- **Midrijānis (2004) Deterministic Query Bound (`midrijanis_hasDTDepth_bs_mul_exactDeg`):**
For every total Boolean function `f : Assignment n → Bool`, `D(f) ≤ bs(f) · deg(f)`. -/
theorem midrijanis_hasDTDepth_bs_mul_exactDeg {n : ℕ} (f : Assignment n → Bool) :
    HasDTDepth f (bs f * exactDeg f) :=
  hasDTDepth_bs_mul_deg (bs f) f (exactDegLe_exactDeg f) (blocks_le_bs f)

/-- Least decision-tree depth form of Midrijānis (2004): `detDepth f ≤ bs(f) · deg(f)`. -/
theorem midrijanis_detDepth_le_bs_mul_exactDeg {n : ℕ} (f : Assignment n → Bool) :
    detDepth f ≤ bs f * exactDeg f :=
  detDepth_le (midrijanis_hasDTDepth_bs_mul_exactDeg f)

end SupportingFoundations

/-! ## Section 2: Dual Proof of `Theorem 17` via Sherstov Composition and Tensor Powers -/

section Theorem17TensorPower

/-- Fourier degree `HasDegreeLe ℝ d` is preserved under reindexing coordinates by any bijection. -/
theorem hasDegreeLe_comp_equiv {n m d : ℕ} (e : Fin n ≃ Fin m) {p : Assignment m → ℝ}
    (hp : HasDegreeLe ℝ d p) :
    HasDegreeLe ℝ d (fun x : Assignment n => p (fun k => x (e.symm k))) := by
  classical
  obtain ⟨c, hc⟩ := hp
  refine ⟨fun S => c (S.map e.toEmbedding), fun x => ?_⟩
  dsimp only
  rw [hc (fun k => x (e.symm k))]
  symm
  refine Finset.sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hS).2⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro T hT
    refine ⟨T.map e.symm.toEmbedding,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hT).2⟩, ?_⟩
    ext k
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨j, ⟨k', hk', rfl⟩, rfl⟩
      simpa using hk'
    · intro hk
      exact ⟨e.symm k, ⟨k, hk, rfl⟩, e.apply_symm_apply k⟩
  · intro S _
    congr 1
    unfold fourierChar
    rw [Finset.prod_map]
    simp

/-- A Boolean function with `BunThaler` `1/3`-approximate degree `0` is constant. -/
private theorem const_of_bunThaler_approxDegLe_zero {n : ℕ} {f : Assignment n → Bool}
    (hf : ApproxDegLe ℝ f (1 / 3) 0) : ∀ x y : Assignment n, f x = f y := by
  obtain ⟨p, hp, hbp⟩ := hf
  obtain ⟨c, hc, hrep⟩ := (hasDegreeLe_iff_degLe p).mp hp
  have hconst : ∀ x : Assignment n, p x = c ∅ := fun x => by
    rw [hrep x, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hne
      rw [hc S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  intro x y
  have hx := abs_le.mp (hbp x)
  have hy := abs_le.mp (hbp y)
  rw [hconst x] at hx
  rw [hconst y] at hy
  cases hfx : f x <;> cases hfy : f y
  · rfl
  · rw [hfx, boolPM_false] at hx; rw [hfy, boolPM_true] at hy; linarith
  · rw [hfx, boolPM_true] at hx; rw [hfy, boolPM_false] at hy; linarith
  · rfl

/-- **Error Amplification (`BNRdW 2007`) Derived Directly from Sherstov's General Composition Bound:**
Applying `CoordinatedErrorCancellationCore.approxDeg_compBlock_general_le` to the 1-bit identity
function yields `deg̃_η^{±1}(f) ≤ 78 * (23 + 2 * max 0 (log₂(2 / η))) * deg̃_{1/3}^{±1}(f)` for
every `η > 0`. -/
theorem bunThaler_error_amp_from_s13r {n : ℕ} (f : Assignment n → Bool) {η : ℝ} (hη : 0 < η) :
    (PNP.BunThalerDualCompositionCore.approxDeg ℝ f η : ℝ) ≤
      78 * (23 + 2 * max 0 (Real.logb 2 (2 / η))) *
        (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) := by
  let id1 : Assignment 1 → Bool := fun x => x ⟨0, Nat.zero_lt_one⟩
  have hid1 : PNP.BunThalerDualCompositionCore.approxDeg ℝ id1 (η / 4) ≤ 1 := by
    refine Nat.sInf_le ⟨fourierChar ℝ ({⟨0, Nat.zero_lt_one⟩} : Finset (Fin 1)),
      PNP.BunThalerDualCompositionCore.hasDegreeLe_fourierChar (by simp), fun x => ?_⟩
    simp only [fourierChar, Finset.prod_singleton, id1, sub_self, abs_zero]
    linarith
  have hle_comp : PNP.BunThalerDualCompositionCore.approxDeg ℝ f η ≤
      PNP.BunThalerDualCompositionCore.approxDeg ℝ (compBlock id1 f) η := by
    set d := PNP.BunThalerDualCompositionCore.approxDeg ℝ (compBlock id1 f) η
    have hd_mem : ApproxDegLe ℝ (compBlock id1 f) η d :=
      Nat.sInf_mem (s := { k | ApproxDegLe ℝ (compBlock id1 f) η k })
        ⟨1 * n, PNP.BunThalerDualCompositionCore.approxDegLe_n _ hη.le⟩
    obtain ⟨p, hp, hbp⟩ := hd_mem
    let e : Fin n ≃ Fin (1 * n) :=
      { toFun := fun j => finProdFinEquiv (⟨0, Nat.zero_lt_one⟩, j)
        invFun := fun k => (finProdFinEquiv.symm k).2
        left_inv := fun j => by simp
        right_inv := fun k => by
          have h0 : (finProdFinEquiv.symm k).1 = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
          conv_rhs => rw [← finProdFinEquiv.apply_symm_apply k]
          exact congrArg finProdFinEquiv (Prod.ext h0.symm rfl) }
    refine Nat.sInf_le ⟨fun x => p (fun k => x (e.symm k)), hasDegreeLe_comp_equiv e hp, fun x => ?_⟩
    have heq : compBlock id1 f (fun k => x (e.symm k)) = f x := by
      dsimp only [compBlock, id1, PNP.BunThalerDualCompositionCore.blockEquiv]
      congr 1
      funext j
      exact congrArg x (e.left_inv j)
    simpa only [heq] using hbp (fun k => x (e.symm k))
  have hgen := PNP.CoordinatedErrorCancellationCore.approxDeg_compBlock_general_le id1 f
    (ε := 1 / 3) (by norm_num) (by norm_num) hη
  have h1 : (PNP.BunThalerDualCompositionCore.approxDeg ℝ f η : ℝ) ≤
      (PNP.BunThalerDualCompositionCore.approxDeg ℝ (compBlock id1 f) η : ℝ) := by
    exact_mod_cast hle_comp
  have hid1_r : (PNP.BunThalerDualCompositionCore.approxDeg ℝ id1 (η / 4) : ℝ) ≤ 1 := by
    exact_mod_cast hid1
  have h52 : (52 : ℝ) / (1 - 1 / 3) = 78 := by norm_num
  rw [h52] at hgen
  have hfac : (17 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ id1 (η / 4) : ℝ) +
      2 * max 0 (Real.logb 2 (2 / η)) + 6) * 78 ≤
      78 * (23 + 2 * max 0 (Real.logb 2 (2 / η))) := by linarith
  exact h1.trans (hgen.trans (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)))

/-- **ABKRT '21 Lemma 16 (`abkrt21_lem16_noisy_hadamard`):**
Replacing `g = boolPM ∘ f` by a bounded `δ`-approximation `q` (`|q x| ≤ 1`, `|q x - g x| ≤ δ`)
perturbs the Hadamard quadratic form `vᵀ (R X R - X) v` by at most `3 * δ * n` for every unit
vector `v`; if `HasDegreeLe ℝ d q`, then `λ(f) ≤ d + 3 * δ * n`. -/
theorem abkrt21_lem16_noisy_hadamard {n : ℕ} (f : Assignment n → Bool) {q : Assignment n → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hq_bnd : ∀ x : Assignment n, |q x| ≤ 1)
    (hq_err : ∀ x : Assignment n, |q x - boolPM ℝ (f x)| ≤ δ) :
    (∀ v : Assignment n → ℝ, vecNormSq v = 1 →
      v ⬝ᵥ ((hadamardDiag (fun x => boolPM ℝ (f x)) * weightDiag n *
          hadamardDiag (fun x => boolPM ℝ (f x)) - weightDiag n) *ᵥ v) ≤
        v ⬝ᵥ ((hadamardDiag q * weightDiag n * hadamardDiag q - weightDiag n) *ᵥ v) +
          3 * δ * (n : ℝ)) ∧
    (∀ d : ℕ, HasDegreeLe ℝ d q → spectralSens f ≤ (d : ℝ) + 3 * δ * (n : ℝ)) := by
  let g : Assignment n → ℝ := fun x => boolPM ℝ (f x)
  let R := hadamardDiag g
  let R' := hadamardDiag q
  let E : Matrix (Assignment n) (Assignment n) ℝ := hadamardDiag (fun x => g x - q x)
  have hE_eq : E = R - R' := by
    dsimp only [E, R, R', hadamardDiag]
    have hdiag : Matrix.diagonal (fun x => g x - q x) = Matrix.diagonal g - Matrix.diagonal q := by
      ext x y; by_cases hxy : x = y <;> simp [hxy]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
  have hE_norm : matOpNorm E ≤ δ := by
    dsimp only [E, hadamardDiag]
    rw [matOpNorm_conj_of_symm_invol (hadamardMat_symm n) (hadamardMat_mul_self n)]
    refine matOpNorm_diagonal_le hδ fun x => ?_
    rw [abs_sub_comm]
    exact hq_err x
  have hR_norm : matOpNorm R ≤ 1 :=
    matOpNorm_hadamardDiag_le_one fun x => by cases f x <;> simp [g]
  have hR'_norm : matOpNorm R' ≤ 1 := matOpNorm_hadamardDiag_le_one hq_bnd
  have hX_norm : matOpNorm (weightDiag n) ≤ (n : ℝ) := by
    refine matOpNorm_diagonal_le (Nat.cast_nonneg n) fun x => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hwx : weight x ≤ n := by unfold weight; exact (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast hwx
  have hdiff_quad : ∀ v : Assignment n → ℝ, vecNormSq v = 1 →
      v ⬝ᵥ ((R * weightDiag n * R - weightDiag n) *ᵥ v) ≤
        v ⬝ᵥ ((R' * weightDiag n * R' - weightDiag n) *ᵥ v) + 3 * δ * (n : ℝ) := by
    intro v hv
    have hmat : (R * weightDiag n * R - weightDiag n) - (R' * weightDiag n * R' - weightDiag n) =
        E * weightDiag n * R + R' * weightDiag n * E := by
      rw [hE_eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      ext x y; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
    have hsub_eq : v ⬝ᵥ ((R * weightDiag n * R - weightDiag n) *ᵥ v) -
        v ⬝ᵥ ((R' * weightDiag n * R' - weightDiag n) *ᵥ v) =
        (E *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (R *ᵥ v)) + (R' *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (E *ᵥ v)) := by
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, hmat, Matrix.add_mulVec, dotProduct_add]
      congr 1
      · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        have hsym : Eᵀ = E := hadamardDiag_symm _
        have hve : v ᵥ* E = E *ᵥ v := by rw [← hsym, Matrix.vecMul_transpose, hsym]
        rw [hve]
      · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        have hsym : R'ᵀ = R' := hadamardDiag_symm _
        have hvr : v ᵥ* R' = R' *ᵥ v := by rw [← hsym, Matrix.vecMul_transpose, hsym]
        rw [hvr]
    have hvn_v : vecNorm v = 1 := by rw [vecNorm, hv, Real.sqrt_one]
    have hEv : vecNorm (E *ᵥ v) ≤ δ := by
      have h1 := PNP.SpectralSensitivityAdv1EquivCore.vecNorm_mulVec_le E v
      rw [hvn_v, mul_one] at h1
      exact h1.trans hE_norm
    have hRv : vecNorm (R *ᵥ v) ≤ 1 := by
      have h1 := PNP.SpectralSensitivityAdv1EquivCore.vecNorm_mulVec_le R v
      rw [hvn_v, mul_one] at h1
      exact h1.trans hR_norm
    have hR'v : vecNorm (R' *ᵥ v) ≤ 1 := by
      have h1 := PNP.SpectralSensitivityAdv1EquivCore.vecNorm_mulVec_le R' v
      rw [hvn_v, mul_one] at h1
      exact h1.trans hR'_norm
    have ht1 : (E *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (R *ᵥ v)) ≤ (n : ℝ) * δ := by
      calc (E *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (R *ᵥ v))
          ≤ |(E *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (R *ᵥ v))| := le_abs_self _
        _ ≤ matOpNorm (weightDiag n) * vecNorm (E *ᵥ v) * vecNorm (R *ᵥ v) :=
            abs_dotProduct_mulVec_le _ _ _
        _ ≤ (n : ℝ) * δ * 1 := by
            have h1 : matOpNorm (weightDiag n) * vecNorm (E *ᵥ v) ≤ (n : ℝ) * δ :=
              mul_le_mul hX_norm hEv (vecNorm_nonneg _) (Nat.cast_nonneg n)
            exact mul_le_mul h1 hRv (vecNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) hδ)
        _ = (n : ℝ) * δ := mul_one _
    have ht2 : (R' *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (E *ᵥ v)) ≤ (n : ℝ) * δ := by
      calc (R' *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (E *ᵥ v))
          ≤ |(R' *ᵥ v) ⬝ᵥ (weightDiag n *ᵥ (E *ᵥ v))| := le_abs_self _
        _ ≤ matOpNorm (weightDiag n) * vecNorm (R' *ᵥ v) * vecNorm (E *ᵥ v) :=
            abs_dotProduct_mulVec_le _ _ _
        _ ≤ (n : ℝ) * 1 * δ := by
            have h1 : matOpNorm (weightDiag n) * vecNorm (R' *ᵥ v) ≤ (n : ℝ) * 1 :=
              mul_le_mul hX_norm hR'v (vecNorm_nonneg _) (Nat.cast_nonneg n)
            exact mul_le_mul h1 hEv (vecNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) zero_le_one)
        _ = (n : ℝ) * δ := by ring
    have hnn : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ (Nat.cast_nonneg n)
    linarith
  refine ⟨hdiff_quad, fun d hq_deg => ?_⟩
  by_cases hpos : 0 < spectralSens f
  · obtain ⟨u, -, hu_norm, hu_eig, -, -, -, -, -, -⟩ :=
      PNP.SpectralSensitivityAdv1EquivCore.spectralSens_bipartite_eigenvector hpos
    let v : Assignment n → ℝ := hadamardMat n *ᵥ u
    have hv_norm : vecNormSq v = 1 := by
      have hortho := PNP.SpectralSensitivityAdv1EquivCore.vecNormSq_mulVec_of_ortho
        (H := hadamardMat n) (by rw [hadamardMat_symm, hadamardMat_mul_self]) u
      rw [hortho, hu_norm]
    have hlam_eq : spectralSens f = v ⬝ᵥ ((R * weightDiag n * R - weightDiag n) *ᵥ v) := by
      have hlem11 := (abkrt21_lem11_hadamard_sensMatrix f).2
      rw [← hlem11]
      have hHv : hadamardMat n *ᵥ v = u := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, hadamardMat_mul_self, Matrix.one_mulVec]
      have hvH : v ᵥ* hadamardMat n = u := by
        rw [← hadamardMat_symm n, Matrix.vecMul_transpose, hHv]
      calc spectralSens f = u ⬝ᵥ (sensMatrix f *ᵥ u) := by
            rw [hu_eig, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hu_norm, mul_one]
        _ = (v ᵥ* hadamardMat n) ⬝ᵥ (sensMatrix f *ᵥ (hadamardMat n *ᵥ v)) := by rw [hvH, hHv]
        _ = v ⬝ᵥ (hadamardMat n *ᵥ (sensMatrix f *ᵥ (hadamardMat n *ᵥ v))) :=
            (Matrix.dotProduct_mulVec v (hadamardMat n) _).symm
        _ = v ⬝ᵥ ((hadamardMat n * sensMatrix f * hadamardMat n) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hlem14 := abkrt21_lem14_band_quadForm_le (hadamardDiag_symm q) hR'_norm
      (fun x y hgt => abkrt21_lem12_hadamardDiag_band hq_deg hgt) hv_norm
    linarith [hdiff_quad v hv_norm]
  · have h0 : spectralSens f = 0 := le_antisymm (not_lt.mp hpos) (spectralSens_nonneg f)
    rw [h0]
    exact add_nonneg (Nat.cast_nonneg d) (mul_nonneg (mul_nonneg (by norm_num) hδ) (Nat.cast_nonneg n))

/-- **ABKRT '21 Lemma 15 (`abkrt21_lem15_lambda_le_approxDeg_log_n`):**
Combining `BNRdW` error amplification (derived from Sherstov's general composition theorem),
`Lemma 16`, and `Lemma 14` gives `λ(f) ≤ 3000 * deg̃_{1/3}^{±1}(f) * (log₂(n + 2) + 1)`. -/
theorem abkrt21_lem15_lambda_le_approxDeg_log_n {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤
      3000 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) *
        (Real.logb 2 ((n : ℝ) + 2) + 1) := by
  set d₁ := PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) with hd₁_def
  by_cases hd₁0 : d₁ = 0
  · have hmem : ApproxDegLe ℝ f (1 / 3) 0 := by
      rw [← hd₁0]
      exact Nat.sInf_mem (s := { k | ApproxDegLe ℝ f (1 / 3) k })
        ⟨n, PNP.BunThalerDualCompositionCore.approxDegLe_n f (by norm_num)⟩
    have hconst := const_of_bunThaler_approxDegLe_zero hmem
    have h0 : spectralSens f = 0 :=
      PNP.SpectralSensitivityAdv1EquivCore.spectralSens_eq_zero_of_const hconst
    rw [h0, hd₁0]; simp
  · have hd₁_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd₁0
    let η : ℝ := 1 / (6 * ((n : ℝ) + 1))
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    set d := PNP.BunThalerDualCompositionCore.approxDeg ℝ f η with hd_def
    have hd_mem : ApproxDegLe ℝ f η d :=
      Nat.sInf_mem (s := { k | ApproxDegLe ℝ f η k })
        ⟨n, PNP.BunThalerDualCompositionCore.approxDegLe_n f hη_pos.le⟩
    obtain ⟨p, hp, hbp⟩ := hd_mem
    have hden_pos : 0 < 1 + η := by linarith
    let q : Assignment n → ℝ := (1 / (1 + η)) • p
    have hq_deg : HasDegreeLe ℝ d q :=
      PNP.BunThalerDualCompositionCore.hasDegreeLe_smul (1 / (1 + η)) hp
    have hq_bnd : ∀ x : Assignment n, |q x| ≤ 1 := fun x => by
      have hx := hbp x
      have habs_f : |boolPM ℝ (f x)| = 1 := by cases f x <;> simp
      have hpx : |p x| ≤ 1 + η := by
        have h1 : |p x| - |boolPM ℝ (f x)| ≤ |p x - boolPM ℝ (f x)| := abs_sub_abs_le_abs_sub _ _
        linarith
      dsimp only [q]
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + η)),
        one_div_mul_eq_div, div_le_one hden_pos]
      exact hpx
    have hq_err : ∀ x : Assignment n, |q x - boolPM ℝ (f x)| ≤ 2 * η := fun x => by
      have hx := hbp x
      have habs_f : |boolPM ℝ (f x)| = 1 := by cases f x <;> simp
      have hsub : q x - boolPM ℝ (f x) = ((p x - boolPM ℝ (f x)) - η * boolPM ℝ (f x)) / (1 + η) := by
        dsimp only [q]
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp [hden_pos.ne']
        ring
      rw [hsub, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have hnum : |(p x - boolPM ℝ (f x)) - η * boolPM ℝ (f x)| ≤ 2 * η := by
        calc |(p x - boolPM ℝ (f x)) - η * boolPM ℝ (f x)|
            ≤ |p x - boolPM ℝ (f x)| + |η * boolPM ℝ (f x)| := abs_sub _ _
          _ = |p x - boolPM ℝ (f x)| + η := by
              rw [abs_mul, abs_of_pos hη_pos, habs_f, mul_one]
          _ ≤ η + η := by linarith
          _ = 2 * η := by ring
      nlinarith
    have hlem16 := (abkrt21_lem16_noisy_hadamard f (by linarith) hq_bnd hq_err).2 d hq_deg
    have h3δn : 3 * (2 * η) * (n : ℝ) ≤ 1 := by
      dsimp only [η]
      have heq : 3 * (2 * (1 / (6 * ((n : ℝ) + 1)))) * (n : ℝ) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp [hn1_pos.ne']; ring
      rw [heq, div_le_one hn1_pos]
      linarith
    have hamp := bunThaler_error_amp_from_s13r f hη_pos
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog_bnd : max 0 (Real.logb 2 (2 / η)) ≤ 4 + Real.logb 2 ((n : ℝ) + 2) := by
      refine max_le (by linarith) ?_
      have h2eta : 2 / η = 12 * ((n : ℝ) + 1) := by
        dsimp only [η]; field_simp [hn1_pos.ne']; ring
      rw [h2eta]
      have hle16 : 12 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (4 : ℕ) * ((n : ℝ) + 2) := by
        norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : Real.logb 2 (12 * ((n : ℝ) + 1)) ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ) * ((n : ℝ) + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle16
      have h2 : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ) * ((n : ℝ) + 2)) = 4 + Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.logb_mul (by positivity) (by positivity), ← Real.rpow_natCast 2 4,
          Real.logb_rpow (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hamp' : (d : ℝ) ≤ 78 * (31 + 2 * Real.logb 2 ((n : ℝ) + 2)) * (d₁ : ℝ) := by
      have hmul : 78 * (23 + 2 * max 0 (Real.logb 2 (2 / η))) ≤
          78 * (31 + 2 * Real.logb 2 ((n : ℝ) + 2)) := by linarith
      exact hamp.trans (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _))
    nlinarith

/-- Input dimension `n^(k + 1)` of `(k + 1)`-fold iterated block composition (definitional recursion
`iterPowDim n (k + 1) = n * iterPowDim n k`). -/
def iterPowDim (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => n * iterPowDim n k

/-- `iterPowDim n k = n ^ (k + 1)`. -/
theorem iterPowDim_eq (n k : ℕ) : iterPowDim n k = n ^ (k + 1) := by
  induction k with
  | zero => simp [iterPowDim]
  | succ k ih => rw [iterPowDim, ih, ← pow_succ']

/-- `(k + 1)`-fold iterated block composition `f^(◦ (k + 1)) : Assignment (iterPowDim n k) → Bool`. -/
def iterBlockPow {n : ℕ} (f : Assignment n → Bool) :
    (k : ℕ) → Assignment (iterPowDim n k) → Bool
  | 0 => f
  | k + 1 => compBlock f (iterBlockPow f k)

/-- Spectral sensitivity powers exactly under `iterBlockPow` (from `Theorem 29`). -/
theorem spectralSens_iterBlockPow {n : ℕ} (f : Assignment n → Bool) (k : ℕ) :
    spectralSens (iterBlockPow f k) = spectralSens f ^ (k + 1) := by
  induction k with
  | zero => exact (pow_one (spectralSens f)).symm
  | succ k ih =>
      change spectralSens (compBlock f (iterBlockPow f k)) = spectralSens f ^ (k + 2)
      rw [abkrt21_thm29_adv1_composition, ih, ← pow_succ']

/-- `BunThaler` `1/3`-approximate degree grows at most as `102000^k * deg̃(f)^(k + 1)` under
`iterBlockPow` (from Sherstov's composition theorem). -/
theorem approxDeg_iterBlockPow_le {n : ℕ} (f : Assignment n → Bool) (k : ℕ) :
    PNP.BunThalerDualCompositionCore.approxDeg ℝ (iterBlockPow f k) (1 / 3) ≤
      102000 ^ k * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ (k + 1) := by
  induction k with
  | zero =>
      change PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ≤
        102000 ^ 0 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 1
      simp
  | succ k ih =>
      have hstep := PNP.CoordinatedErrorCancellationCore.approxDeg_compBlock_one_third_le
        f (iterBlockPow f k)
      calc PNP.BunThalerDualCompositionCore.approxDeg ℝ (iterBlockPow f (k + 1)) (1 / 3)
          ≤ 102000 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) *
              PNP.BunThalerDualCompositionCore.approxDeg ℝ (iterBlockPow f k) (1 / 3) := hstep
        _ ≤ 102000 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) *
              (102000 ^ k * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ (k + 1)) :=
              Nat.mul_le_mul_left _ ih
        _ = 102000 ^ (k + 1) *
              PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ (k + 2) := by ring

/-- Elementary quadratic Bernoulli lower bound: for `δ ≥ 0` and all `k : ℕ`,
`1 + (k + 1) * δ + ((k + 1) * k / 2) * δ² ≤ (1 + δ)^(k + 1)`. -/
private theorem bernoulli_quad_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + ((k + 1 : ℕ) : ℝ) * δ + (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * δ ^ 2 ≤
      (1 + δ) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + δ)
      have hpow : (1 + δ) ^ (k + 1) * (1 + δ) = (1 + δ) ^ (k + 2) := (pow_succ (1 + δ) (k + 1)).symm
      rw [hpow] at hmul
      have hcube : 0 ≤ (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * δ ^ 3 := by positivity
      have hexp :
          (1 + ((k + 1 : ℕ) : ℝ) * δ + (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * δ ^ 2) * (1 + δ) =
          1 + ((k + 2 : ℕ) : ℝ) * δ + (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2) * δ ^ 2 +
            (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * δ ^ 3 := by
        push_cast; ring
      linarith

/-- **ABKRT '21 Theorem 17 (`abkrt21_thm17_s13r_tensor`):**
Dual tensor-power proof of `λ(f) = O(deg̃(f))` atop Sherstov's robust approximate-degree
composition (`102000`): combining `Lemma 15`, `Theorem 29`, and `approxDeg_compBlock_one_third_le`
on `iterBlockPow f k` washes out the logarithmic factor completely, yielding
`λ(f) ≤ 102000 * deg̃_{1/3}^{±1}(f)`. -/
theorem abkrt21_thm17_s13r_tensor {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ 102000 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) := by
  set d := PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) with hd_def
  by_cases hd0 : d = 0
  · have hmem : ApproxDegLe ℝ f (1 / 3) 0 := by
      rw [← hd0]
      exact Nat.sInf_mem (s := { k | ApproxDegLe ℝ f (1 / 3) k })
        ⟨n, PNP.BunThalerDualCompositionCore.approxDegLe_n f (by norm_num)⟩
    have h0 : spectralSens f = 0 :=
      PNP.SpectralSensitivityAdv1EquivCore.spectralSens_eq_zero_of_const
        (const_of_bunThaler_approxDegLe_zero hmem)
    rw [h0, hd0]; simp
  · by_contra hgt
    push Not at hgt
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hcd_pos : (0 : ℝ) < 102000 * (d : ℝ) := by positivity
    let δ : ℝ := spectralSens f / (102000 * (d : ℝ)) - 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [sub_pos, one_lt_div hcd_pos]
      exact hgt
    have hlam_eq : spectralSens f = (1 + δ) * (102000 * (d : ℝ)) := by
      dsimp only [δ]; field_simp [hcd_pos.ne']; ring
    let A : ℝ := 3000 * (Real.logb 2 ((n : ℝ) + 2) + 1)
    have hA_nn : 0 ≤ A := by
      have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [A]; positivity
    have hbound : ∀ k : ℕ, (k : ℝ) / 2 * δ ^ 2 ≤ A := by
      intro k
      have h15 := abkrt21_lem15_lambda_le_approxDeg_log_n (iterBlockPow f k)
      have hdim_cast : ((iterPowDim n k : ℕ) : ℝ) = ((n ^ (k + 1) : ℕ) : ℝ) := by
        rw [iterPowDim_eq]
      rw [spectralSens_iterBlockPow, hdim_cast] at h15
      have had : (PNP.BunThalerDualCompositionCore.approxDeg ℝ (iterBlockPow f k) (1 / 3) : ℝ) ≤
          (102000 : ℝ) ^ k * (d : ℝ) ^ (k + 1) := by
        exact_mod_cast approxDeg_iterBlockPow_le f k
      have hlog_pow : Real.logb 2 (((n ^ (k + 1) : ℕ) : ℝ) + 2) ≤
          ((k + 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + 2) := by
        have hle_nat : n ^ (k + 1) + 2 ≤ (n + 2) ^ (k + 1) := by
          clear h15 had hdim_cast
          induction k with
          | zero => simp
          | succ k ih =>
              have h1 : (n + 2) ^ (k + 2) = (n + 2) * (n + 2) ^ (k + 1) := pow_succ' _ _
              have h2 : n ^ (k + 2) = n * n ^ (k + 1) := pow_succ' _ _
              rw [h1, h2]
              nlinarith [Nat.zero_le (n ^ (k + 1))]
        have hle_r : (((n ^ (k + 1) : ℕ) : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ (k + 1) := by
          exact_mod_cast hle_nat
        calc Real.logb 2 (((n ^ (k + 1) : ℕ) : ℝ) + 2)
            ≤ Real.logb 2 (((n : ℝ) + 2) ^ (k + 1)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hle_r
          _ = ((k + 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + 2) := by
              rw [← Real.rpow_natCast ((n : ℝ) + 2) (k + 1), Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      have hlog_pos : 0 ≤ Real.logb 2 (((n ^ (k + 1) : ℕ) : ℝ) + 2) + 1 := by
        have := Real.logb_nonneg (b := 2) (x := ((n ^ (k + 1) : ℕ) : ℝ) + 2) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) (n ^ (k + 1))])
        linarith
      have hstep : spectralSens f ^ (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) * A * (102000 * (d : ℝ)) ^ (k + 1) := by
        have h1 : 3000 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ (iterBlockPow f k) (1 / 3) : ℝ) *
            (Real.logb 2 (((n ^ (k + 1) : ℕ) : ℝ) + 2) + 1) ≤
            3000 * ((102000 : ℝ) ^ k * (d : ℝ) ^ (k + 1)) *
              (((k + 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + 2) + ((k + 1 : ℕ) : ℝ)) := by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hlog1 : Real.logb 2 (((n ^ (k + 1) : ℕ) : ℝ) + 2) + 1 ≤
              ((k + 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + 2) + ((k + 1 : ℕ) : ℝ) := by linarith
          have hleft : 3000 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ (iterBlockPow f k) (1 / 3) : ℝ) ≤
              3000 * ((102000 : ℝ) ^ k * (d : ℝ) ^ (k + 1)) := by linarith
          exact mul_le_mul hleft hlog1 hlog_pos (by positivity)
        have h2 : 3000 * ((102000 : ℝ) ^ k * (d : ℝ) ^ (k + 1)) *
            (((k + 1 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + 2) + ((k + 1 : ℕ) : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) * A * (102000 * (d : ℝ)) ^ (k + 1) := by
          dsimp only [A]
          rw [mul_pow, pow_succ (102000 : ℝ) k]
          have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (3000 * (Real.logb 2 ((n : ℝ) + 2) + 1)) *
              ((102000 : ℝ) ^ k * (d : ℝ) ^ (k + 1)) := by
            have := hA_nn; dsimp only [A] at this; positivity
          nlinarith
        exact h15.trans (h1.trans h2)
      rw [hlam_eq, mul_pow] at hstep
      have hpow_pos : 0 < (102000 * (d : ℝ)) ^ (k + 1) := pow_pos hcd_pos _
      have hdiv : (1 + δ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * A :=
        le_of_mul_le_mul_right hstep hpow_pos
      have hbern := bernoulli_quad_le hδ_pos.le k
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hquad : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / 2 * δ ^ 2) ≤ ((k + 1 : ℕ) : ℝ) * A := by
        have h1 : (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * δ ^ 2 ≤ (1 + δ) ^ (k + 1) := by
          have : 0 ≤ 1 + ((k + 1 : ℕ) : ℝ) * δ := by positivity
          linarith
        have h2 : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / 2 * δ ^ 2) =
            (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * δ ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_left hquad hk1_pos
    let k₀ : ℕ := Nat.ceil (2 * A / δ ^ 2) + 1
    have hk₀ := hbound k₀
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hgt_k : 2 * A / δ ^ 2 < (k₀ : ℝ) := by
      dsimp only [k₀]
      have hc : 2 * A / δ ^ 2 ≤ (Nat.ceil (2 * A / δ ^ 2) : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have hlt_A : A < (k₀ : ℝ) / 2 * δ ^ 2 := by
      have hmul := (div_lt_iff₀ hδ2_pos).mp hgt_k
      linarith
    linarith

end Theorem17TensorPower

/-! ## Section 3: `Theorem 4` (`deg ≤ 9 deg̃²`) & Quartic `D(f) ≤ 45 deg̃⁴ ≤ 54 deg̃⁴` -/

section Theorem4AndQuartic

/-- **ABKRT '21 Theorem 4 (`abkrt21_thm4_deg_le_9_approxDeg_sq`):**
For every total Boolean function `f : Assignment n → Bool`,
`exactDeg f ≤ 9 * boundedApproxDeg f (1 / 3) ^ 2` (optimal constant `9`, quadratic exponent tight
via `OR_n`). -/
theorem abkrt21_thm4_deg_le_9_approxDeg_sq {n : ℕ} (f : Assignment n → Bool) :
    exactDeg f ≤ 9 * boundedApproxDeg f (1 / 3) ^ 2 := by
  have h1 := huang_exactDeg_le_spectralSens_sq f
  have h2 := abkrt21_thm18_one_third f
  have hsq : spectralSens f ^ 2 ≤ (3 * (boundedApproxDeg f (1 / 3) : ℝ)) ^ 2 := by
    have := mul_self_le_mul_self (spectralSens_nonneg f) h2
    rwa [← sq, ← sq] at this
  have hreal : (exactDeg f : ℝ) ≤ ((9 * boundedApproxDeg f (1 / 3) ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith [h1.trans hsq]
  exact_mod_cast hreal

/-- **`BunThaler` `±1`-Error Form of `Theorem 4`:**
`exactDeg f ≤ 4 * BunThaler.approxDeg ℝ f (1 / 3) ^ 2 ≤ 9 * BunThaler.approxDeg ℝ f (1 / 3) ^ 2`. -/
theorem abkrt21_thm4_bunThaler {n : ℕ} (f : Assignment n → Bool) :
    exactDeg f ≤ 4 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2 ∧
    exactDeg f ≤ 9 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2 := by
  have h1 := huang_exactDeg_le_spectralSens_sq f
  have h2 := (abkrt21_thm18_bunThaler_one_third f).1
  have hsq : spectralSens f ^ 2 ≤
      (2 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ)) ^ 2 := by
    have := mul_self_le_mul_self (spectralSens_nonneg f) h2
    rwa [← sq, ← sq] at this
  have h4_real : (exactDeg f : ℝ) ≤
      ((4 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith [h1.trans hsq]
  have h4 : exactDeg f ≤ 4 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2 := by
    exact_mod_cast h4_real
  exact ⟨h4, h4.trans (Nat.mul_le_mul_right _ (by decide))⟩

/-- **`BBCMW` Unrestricted `{0, 1}`-Error Form of `Theorem 4`:**
`exactDeg f ≤ 25 * BBCMW.approxDeg f ^ 2`. -/
theorem abkrt21_thm4_bbcmw {n : ℕ} (f : Assignment n → Bool) :
    exactDeg f ≤ 25 * PNP.BBCMWQuantumQueryPolyCore.approxDeg f ^ 2 := by
  have h1 := huang_exactDeg_le_spectralSens_sq f
  have h2 := abkrt21_thm18_bbcmw_one_third f
  have hsq : spectralSens f ^ 2 ≤ (5 * (PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℝ)) ^ 2 := by
    have := mul_self_le_mul_self (spectralSens_nonneg f) h2
    rwa [← sq, ← sq] at this
  have hreal : (exactDeg f : ℝ) ≤ ((25 * PNP.BBCMWQuantumQueryPolyCore.approxDeg f ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith [h1.trans hsq]
  exact_mod_cast hreal

/-- **`OR_n` Quadratic Tightness Witness for `Theorem 4`:**
For every `n ≥ 1`, `exactDeg (orFn n) = n`, matching the quadratic lower bound
`n ≤ 9 * boundedApproxDeg (orFn n) (1 / 3) ^ 2` and `n ≤ 5 * BBCMW.approxDeg (orFn n) ^ 2`. -/
theorem abkrt21_thm4_or_tightness {n : ℕ} (hn : 0 < n) :
    exactDeg (orFn n) = n ∧
    n ≤ 9 * boundedApproxDeg (orFn n) (1 / 3) ^ 2 ∧
    n ≤ 5 * PNP.BBCMWQuantumQueryPolyCore.approxDeg (orFn n) ^ 2 := by
  have hor := exactDeg_or hn
  refine ⟨hor, ?_, PNP.BBCMWBlockSensitivityDegreeCore.n_le_five_approxDeg_or_sq⟩
  have h := abkrt21_thm4_deg_le_9_approxDeg_sq (orFn n)
  rwa [hor] at h

/-- **ABKRT '21 Quartic Deterministic vs. Approximate-Degree Bound (`abkrt21_quartic_det_vs_approxDeg`):**
Combining Midrijānis (`D ≤ bs · deg`), BBCMW (`bs ≤ 5 · deg̃²`), and ABKRT Theorem 4
(`deg ≤ 9 · deg̃²`) lowers the BBCMW sextic `D = O(deg̃⁶)` bound to **`D(f) ≤ 45 · deg̃_{1/3}(f)⁴
≤ 54 · deg̃_{1/3}(f)⁴`** for every total Boolean function `f`. -/
theorem abkrt21_quartic_det_vs_approxDeg {n : ℕ} (f : Assignment n → Bool) :
    HasDTDepth f (45 * boundedApproxDeg f (1 / 3) ^ 4) ∧
    HasDTDepth f (54 * boundedApproxDeg f (1 / 3) ^ 4) ∧
    detDepth f ≤ 45 * boundedApproxDeg f (1 / 3) ^ 4 ∧
    detDepth f ≤ 54 * boundedApproxDeg f (1 / 3) ^ 4 := by
  have hbs : bs f ≤ 5 * boundedApproxDeg f (1 / 3) ^ 2 :=
    (bs_le_five_approxDeg_sq f).trans
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (bbcmw_approxDeg_le_boundedApproxDeg f) 2))
  have hdeg := abkrt21_thm4_deg_le_9_approxDeg_sq f
  have h45 : HasDTDepth f (45 * boundedApproxDeg f (1 / 3) ^ 4) := by
    refine hasDTDepth_mono (midrijanis_hasDTDepth_bs_mul_exactDeg f) ?_
    calc bs f * exactDeg f
        ≤ (5 * boundedApproxDeg f (1 / 3) ^ 2) * (9 * boundedApproxDeg f (1 / 3) ^ 2) :=
          Nat.mul_le_mul hbs hdeg
      _ = 45 * boundedApproxDeg f (1 / 3) ^ 4 := by ring
  have h54 : HasDTDepth f (54 * boundedApproxDeg f (1 / 3) ^ 4) :=
    hasDTDepth_mono h45 (Nat.mul_le_mul_right _ (by decide))
  exact ⟨h45, h54, detDepth_le h45, detDepth_le h54⟩

/-- **`BunThaler` `±1`-Error Quartic Deterministic Query Bound:**
`D(f) ≤ 20 · deg̃_{1/3}^{±1}(f)⁴ ≤ 54 · deg̃_{1/3}^{±1}(f)⁴`. -/
theorem abkrt21_quartic_det_vs_bunThaler {n : ℕ} (f : Assignment n → Bool) :
    HasDTDepth f (20 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 4) ∧
    HasDTDepth f (54 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 4) := by
  have hle : PNP.BBCMWQuantumQueryPolyCore.approxDeg f ≤
      PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) :=
    (bbcmw_approxDeg_le_boundedApproxDeg f).trans (boundedApproxDeg_le_bunThaler_approxDeg f)
  have hbs : bs f ≤ 5 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2 :=
    (bs_le_five_approxDeg_sq f).trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hle 2))
  have hdeg := (abkrt21_thm4_bunThaler f).1
  have h20 : HasDTDepth f (20 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 4) := by
    refine hasDTDepth_mono (midrijanis_hasDTDepth_bs_mul_exactDeg f) ?_
    calc bs f * exactDeg f
        ≤ (5 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2) *
            (4 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2) :=
          Nat.mul_le_mul hbs hdeg
      _ = 20 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 4 := by ring
  exact ⟨h20, hasDTDepth_mono h20 (Nat.mul_le_mul_right _ (by decide))⟩

/-- **`BBCMW` Unrestricted `{0, 1}`-Error Quartic Deterministic Query Bound:**
Strictly lowers `BBCMWQuantumVsDetQueryTheorem.hasDTDepth_approxDeg_six` (`125 · approxDeg⁶`)
to **`125 · approxDeg⁴`**. -/
theorem abkrt21_quartic_det_vs_bbcmw {n : ℕ} (f : Assignment n → Bool) :
    HasDTDepth f (125 * PNP.BBCMWQuantumQueryPolyCore.approxDeg f ^ 4) := by
  refine hasDTDepth_mono (midrijanis_hasDTDepth_bs_mul_exactDeg f) ?_
  calc bs f * exactDeg f
      ≤ (5 * PNP.BBCMWQuantumQueryPolyCore.approxDeg f ^ 2) *
          (25 * PNP.BBCMWQuantumQueryPolyCore.approxDeg f ^ 2) :=
        Nat.mul_le_mul (bs_le_five_approxDeg_sq f) (abkrt21_thm4_bbcmw f)
    _ = 125 * PNP.BBCMWQuantumQueryPolyCore.approxDeg f ^ 4 := by ring

/-- **Quartic Deterministic vs. Bounded-Error Quantum Query Bound (`abkrt21_quartic_det_vs_q2`):**
Strictly lowers `BBCMWQuantumVsDetQueryTheorem.hasDTDepth_of_q2Le` (`8000 · T⁶`) down to
**`D(f) ≤ 720 · T⁴`** for every total Boolean function `f` and `T`-query bounded-error quantum
algorithm (`Q2Le f T`). -/
theorem abkrt21_quartic_det_vs_q2 {n T : ℕ} {f : Assignment n → Bool} (h : Q2Le f T) :
    HasDTDepth f (720 * T ^ 4) ∧ detDepth f ≤ 720 * T ^ 4 := by
  have hbs : bs f ≤ 20 * T ^ 2 := bs_le_twenty_mul_sq_of_q2Le h
  have hdeg : exactDeg f ≤ 36 * T ^ 2 := by
    calc exactDeg f ≤ 9 * boundedApproxDeg f (1 / 3) ^ 2 := abkrt21_thm4_deg_le_9_approxDeg_sq f
      _ ≤ 9 * (2 * T) ^ 2 :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (boundedApproxDeg_le_two_mul_of_q2Le h) 2)
      _ = 36 * T ^ 2 := by ring
  have hdt : HasDTDepth f (720 * T ^ 4) := by
    refine hasDTDepth_mono (midrijanis_hasDTDepth_bs_mul_exactDeg f) ?_
    calc bs f * exactDeg f ≤ (20 * T ^ 2) * (36 * T ^ 2) := Nat.mul_le_mul hbs hdeg
      _ = 720 * T ^ 4 := by ring
  exact ⟨hdt, detDepth_le hdt⟩

end Theorem4AndQuartic

/-! ## Section 4: Read-Once Formulas (`Lemma 27`, `Theorem 6`), Exact-Degree Composition (`Tal 2013`),
& Black-Box One-Sided Sensitivity (`Proposition 33`) -/

section ReadOnceAndOneSided

/-- Coordinate-reindexing invariance of exact degree `exactDeg`. -/
theorem exactDeg_comp_equiv {n m : ℕ} (e : Fin n ≃ Fin m) (f : Assignment m → Bool) :
    exactDeg (fun x : Assignment n => f (fun k => x (e.symm k))) = exactDeg f := by
  apply le_antisymm
  · refine exactDeg_le ((hasDegreeLe_iff_degLe _).mp ?_)
    exact hasDegreeLe_comp_equiv e ((hasDegreeLe_iff_degLe _).mpr (exactDegLe_exactDeg f))
  · refine exactDeg_le ((hasDegreeLe_iff_degLe _).mp ?_)
    have h := hasDegreeLe_comp_equiv e.symm
      ((hasDegreeLe_iff_degLe _).mpr (exactDegLe_exactDeg (fun x => f (fun k => x (e.symm k)))))
    have heq : (fun y : Assignment m =>
        bitVal ℝ (f (fun k => y (e.symm.symm (e.symm k))))) =
        (fun y : Assignment m => bitVal ℝ (f y)) := by
      funext y; simp
    simpa only [heq] using h

/-- A read-once De Morgan Boolean formula over `n` distinct input coordinates (no variable reuse). -/
inductive ReadOnceFormula : ℕ → Type
  | var : ReadOnceFormula 1
  | not {n : ℕ} : ReadOnceFormula n → ReadOnceFormula n
  | and {n m : ℕ} : ReadOnceFormula n → ReadOnceFormula m → ReadOnceFormula (n + m)
  | or {n m : ℕ} : ReadOnceFormula n → ReadOnceFormula m → ReadOnceFormula (n + m)

/-- Semantics of a `ReadOnceFormula n` on `Assignment n`. -/
def ReadOnceFormula.eval : {n : ℕ} → ReadOnceFormula n → Assignment n → Bool
  | _, .var, x => x ⟨0, Nat.zero_lt_one⟩
  | _, .not φ, x => !(φ.eval x)
  | _, .and φ ψ, x =>
      φ.eval (fun i => x (Fin.castAdd _ i)) && ψ.eval (fun j => x (Fin.natAdd _ j))
  | _, .or φ ψ, x =>
      φ.eval (fun i => x (Fin.castAdd _ i)) || ψ.eval (fun j => x (Fin.natAdd _ j))

/-- Every read-once De Morgan formula depends on at least one variable (`0 < n`). -/
theorem ReadOnceFormula.pos : ∀ {n : ℕ}, ReadOnceFormula n → 0 < n
  | _, .var => Nat.zero_lt_one
  | _, .not φ => φ.pos
  | _, .and φ _ => Nat.add_pos_left φ.pos _
  | _, .or φ _ => Nat.add_pos_left φ.pos _

/-- Splitting `Assignment (n + m)` into left and right disjoint blocks. -/
private def splitAssignEquiv (n m : ℕ) : Assignment (n + m) ≃ Assignment n × Assignment m where
  toFun x := (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd n j))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext k
    refine Fin.addCases (fun i => by simp) (fun j => by simp) k
  right_inv p := by
    ext i <;> simp

/-- Full-cube signed sum factorizes multiplicatively across disjoint variable blocks. -/
private theorem altSum_univ_prod_disjoint {n m : ℕ} (p : Assignment n → ℝ) (q : Assignment m → ℝ) :
    altSum Finset.univ (fun _ => false)
        (fun x : Assignment (n + m) =>
          p (fun i => x (Fin.castAdd m i)) * q (fun j => x (Fin.natAdd n j))) =
      altSum Finset.univ (fun _ => false) p * altSum Finset.univ (fun _ => false) q := by
  unfold altSum
  simp only [overwrite_univ]
  rw [← Equiv.sum_comp (splitAssignEquiv n m).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  have hchi : ∏ k : Fin (n + m), chi ((splitAssignEquiv n m).symm (y₁, y₂) k) =
      (∏ i : Fin n, chi (y₁ i)) * (∏ j : Fin m, chi (y₂ j)) := by
    dsimp only [splitAssignEquiv]
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by simp
    · refine Finset.prod_congr rfl fun j _ => by simp
  have h1 : (fun i => (splitAssignEquiv n m).symm (y₁, y₂) (Fin.castAdd m i)) = y₁ := by
    funext i; simp [splitAssignEquiv]
  have h2 : (fun j => (splitAssignEquiv n m).symm (y₁, y₂) (Fin.natAdd n j)) = y₂ := by
    funext j; simp [splitAssignEquiv]
  rw [hchi, h1, h2]
  ring

/-- Every `ReadOnceFormula n` has full-cube signed sum of absolute value exactly `1`. -/
theorem abs_altSum_readOnceFormula_eq_one :
    ∀ {n : ℕ} (φ : ReadOnceFormula n),
      |altSum Finset.univ (fun _ => false) (fun x => bitVal ℝ (φ.eval x))| = 1
  | _, .var => by
      have heq : altSum Finset.univ (fun _ => false)
          (fun x : Assignment 1 => bitVal ℝ (ReadOnceFormula.var.eval x)) = -1 := by
        unfold altSum
        simp only [overwrite_univ, ReadOnceFormula.eval]
        let e1 : Bool ≃ Assignment 1 :=
          { toFun := fun b _ => b
            invFun := fun x => x ⟨0, Nat.zero_lt_one⟩
            left_inv := fun _ => rfl
            right_inv := fun x => funext fun i => by
              have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
              rw [hi] }
        rw [← Equiv.sum_comp e1, Fintype.sum_bool]
        simp [e1, chi, bitVal]
      rw [heq]; norm_num
  | n, .not φ => by
      have h0 : altSum Finset.univ (fun _ => false) (fun _ : Assignment n => (1 : ℝ)) = 0 :=
        altSum_eq_zero_of_degLe _ (degLe_const 1) (by simpa using φ.pos)
      have hsub : altSum Finset.univ (fun _ => false)
          (fun x => bitVal ℝ ((ReadOnceFormula.not φ).eval x)) =
          -altSum Finset.univ (fun _ => false) (fun x => bitVal ℝ (φ.eval x)) := by
        unfold altSum at h0 ⊢
        simp only [overwrite_univ, ReadOnceFormula.eval, mul_one] at h0 ⊢
        have hbit : ∀ x : Assignment n, bitVal ℝ (!φ.eval x) = 1 - bitVal ℝ (φ.eval x) := fun x => by
          cases φ.eval x <;> simp [bitVal]
        simp_rw [hbit, mul_sub, mul_one, Finset.sum_sub_distrib, h0, zero_sub]
      rw [hsub, abs_neg]
      exact abs_altSum_readOnceFormula_eq_one φ
  | _, .and φ ψ => by
      have hbit : ∀ x : Assignment _,
          bitVal ℝ ((ReadOnceFormula.and φ ψ).eval x) =
            bitVal ℝ (φ.eval fun i => x (Fin.castAdd _ i)) *
              bitVal ℝ (ψ.eval fun j => x (Fin.natAdd _ j)) := fun x => by
        simp only [ReadOnceFormula.eval]
        cases φ.eval _ <;> cases ψ.eval _ <;> simp [bitVal]
      have hmul := altSum_univ_prod_disjoint
        (p := fun y => bitVal ℝ (φ.eval y)) (q := fun z => bitVal ℝ (ψ.eval z))
      rw [altSum_congr (q := fun x =>
            bitVal ℝ (φ.eval fun i => x (Fin.castAdd _ i)) *
              bitVal ℝ (ψ.eval fun j => x (Fin.natAdd _ j))) (fun y => hbit _),
        hmul, abs_mul,
        abs_altSum_readOnceFormula_eq_one φ, abs_altSum_readOnceFormula_eq_one ψ, mul_one]
  | _, @ReadOnceFormula.or n m φ ψ => by
      have hbit : ∀ x : Assignment (n + m),
          bitVal ℝ ((ReadOnceFormula.or φ ψ).eval x) =
            bitVal ℝ (φ.eval fun i => x (Fin.castAdd m i)) * (1 : ℝ) +
            (1 : ℝ) * bitVal ℝ (ψ.eval fun j => x (Fin.natAdd n j)) -
            bitVal ℝ (φ.eval fun i => x (Fin.castAdd m i)) *
              bitVal ℝ (ψ.eval fun j => x (Fin.natAdd n j)) := fun x => by
        simp only [ReadOnceFormula.eval]
        cases φ.eval _ <;> cases ψ.eval _ <;> simp [bitVal]
      have h0L : altSum Finset.univ (fun _ => false) (fun _ : Assignment n => (1 : ℝ)) = 0 :=
        altSum_eq_zero_of_degLe _ (degLe_const 1) (by simpa using φ.pos)
      have h0R : altSum Finset.univ (fun _ => false) (fun _ : Assignment m => (1 : ℝ)) = 0 :=
        altSum_eq_zero_of_degLe _ (degLe_const 1) (by simpa using ψ.pos)
      have hsplit : altSum Finset.univ (fun _ => false)
            (fun x : Assignment (n + m) => bitVal ℝ ((ReadOnceFormula.or φ ψ).eval x)) =
          altSum Finset.univ (fun _ => false)
            (fun x : Assignment (n + m) => bitVal ℝ (φ.eval fun i => x (Fin.castAdd m i)) * (1 : ℝ)) +
          altSum Finset.univ (fun _ => false)
            (fun x : Assignment (n + m) => (1 : ℝ) * bitVal ℝ (ψ.eval fun j => x (Fin.natAdd n j))) -
          altSum Finset.univ (fun _ => false)
            (fun x : Assignment (n + m) => bitVal ℝ (φ.eval fun i => x (Fin.castAdd m i)) *
              bitVal ℝ (ψ.eval fun j => x (Fin.natAdd n j))) := by
        unfold altSum
        simp only [overwrite_univ]
        simp_rw [hbit, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hL0 : altSum Finset.univ (fun _ => false)
          (fun x : Assignment (n + m) => bitVal ℝ (φ.eval fun i => x (Fin.castAdd m i)) * (1 : ℝ)) = 0 := by
        rw [altSum_univ_prod_disjoint (p := fun y => bitVal ℝ (φ.eval y)) (q := fun _ : Assignment m => (1 : ℝ)),
          h0R, mul_zero]
      have hR0 : altSum Finset.univ (fun _ => false)
          (fun x : Assignment (n + m) => (1 : ℝ) * bitVal ℝ (ψ.eval fun j => x (Fin.natAdd n j))) = 0 := by
        rw [altSum_univ_prod_disjoint (p := fun _ : Assignment n => (1 : ℝ)) (q := fun y => bitVal ℝ (ψ.eval y)),
          h0L, zero_mul]
      have hmul := altSum_univ_prod_disjoint
        (p := fun y => bitVal ℝ (φ.eval y)) (q := fun z => bitVal ℝ (ψ.eval z))
      rw [hsplit, hL0, hR0, add_zero, zero_sub, hmul, abs_neg, abs_mul,
        abs_altSum_readOnceFormula_eq_one φ, abs_altSum_readOnceFormula_eq_one ψ, mul_one]

/-- A Boolean function `f : Assignment n → Bool` is a read-once De Morgan formula if it agrees with
some `ReadOnceFormula n` up to a permutation of input variables. -/
def IsReadOnceDeMorgan {n : ℕ} (f : Assignment n → Bool) : Prop :=
  ∃ (φ : ReadOnceFormula n) (σ : Equiv.Perm (Fin n)), ∀ x : Assignment n, f x = φ.eval (fun i => x (σ i))

/-- **ABKRT '21 Lemma 27 (`abkrt21_lem27_ro_deg_eq_n`):**
Every read-once De Morgan formula on `n` variables has full exact degree `exactDeg f = n`. -/
theorem abkrt21_lem27_ro_deg_eq_n {n : ℕ} {f : Assignment n → Bool} (h : IsReadOnceDeMorgan f) :
    exactDeg f = n := by
  obtain ⟨φ, σ, hφ⟩ := h
  have hfun : f = fun x => φ.eval (fun i => x (σ.symm.symm i)) := funext fun x => by
    simpa using hφ x
  rw [hfun, exactDeg_comp_equiv σ.symm φ.eval]
  apply le_antisymm (exactDeg_le_n _)
  have hne : altSum Finset.univ (fun _ => false) (fun x => bitVal ℝ (φ.eval x)) ≠ 0 := by
    intro h0
    have h1 := abs_altSum_readOnceFormula_eq_one φ
    rw [h0, abs_zero] at h1
    norm_num at h1
  simpa using card_le_exactDeg_of_altSum_ne_zero hne

/-- **ABKRT '21 Theorem 6 Lower Bound (`abkrt21_thm6_ro_approxDeg_lower`):**
Every read-once De Morgan formula `f` on `n` variables satisfies
`√n / 3 ≤ boundedApproxDeg f (1 / 3)` (matching Reichardt's `O(√n)` upper bound for `Θ(√n)`),
together with `BunThaler` (`√n / 2`), `BBCMW` (`√n / 5`), and quantum query (`√n / 6 ≤ Q₂(f)`)
lower bounds. -/
theorem abkrt21_thm6_ro_approxDeg_lower {n : ℕ} {f : Assignment n → Bool} (h : IsReadOnceDeMorgan f) :
    Real.sqrt (n : ℝ) / 3 ≤ (boundedApproxDeg f (1 / 3) : ℝ) ∧
    Real.sqrt (n : ℝ) / 2 ≤ (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) ∧
    Real.sqrt (n : ℝ) / 5 ≤ (PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℝ) ∧
    (∀ T : ℕ, Q2Le f T → Real.sqrt (n : ℝ) / 6 ≤ (T : ℝ)) := by
  have hdeg := abkrt21_lem27_ro_deg_eq_n h
  have h1 : Real.sqrt (n : ℝ) / 3 ≤ (boundedApproxDeg f (1 / 3) : ℝ) := by
    have h4 := abkrt21_thm4_deg_le_9_approxDeg_sq f
    rw [hdeg] at h4
    have hreal : (n : ℝ) ≤ (3 * (boundedApproxDeg f (1 / 3) : ℝ)) ^ 2 := by
      have : (n : ℝ) ≤ ((9 * boundedApproxDeg f (1 / 3) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at this; linarith
    have hsq := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  have h2 : Real.sqrt (n : ℝ) / 2 ≤ (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) := by
    have h4 := (abkrt21_thm4_bunThaler f).1
    rw [hdeg] at h4
    have hreal : (n : ℝ) ≤ (2 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ)) ^ 2 := by
      have : (n : ℝ) ≤ ((4 * PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h4
      push_cast at this; linarith
    have hsq := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  have h3 : Real.sqrt (n : ℝ) / 5 ≤ (PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℝ) := by
    have h4 := abkrt21_thm4_bbcmw f
    rw [hdeg] at h4
    have hreal : (n : ℝ) ≤ (5 * (PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℝ)) ^ 2 := by
      have : (n : ℝ) ≤ ((25 * PNP.BBCMWQuantumQueryPolyCore.approxDeg f ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h4
      push_cast at this; linarith
    have hsq := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  refine ⟨h1, h2, h3, fun T hT => ?_⟩
  have hle : (boundedApproxDeg f (1 / 3) : ℝ) ≤ 2 * (T : ℝ) := by
    exact_mod_cast boundedApproxDeg_le_two_mul_of_q2Le hT
  linarith

/-- **ABKRT '21 Theorem 6 `Θ(√n)` Sandwich (`abkrt21_thm6_ro_tight_sandwich`):**
Combines `abkrt21_thm6_ro_approxDeg_lower` with any Reichardt-style `O(√n)` quantum or polynomial
upper bound (`Q2Le f T` with `T ≤ C √n + B`) to give an explicit two-sided `Θ(√n)` sandwich. -/
theorem abkrt21_thm6_ro_tight_sandwich {n T : ℕ} {f : Assignment n → Bool}
    (hro : IsReadOnceDeMorgan f) (hQ : Q2Le f T) {C B : ℝ}
    (hUB : (T : ℝ) ≤ C * Real.sqrt (n : ℝ) + B) :
    Real.sqrt (n : ℝ) / 3 ≤ (boundedApproxDeg f (1 / 3) : ℝ) ∧
    (boundedApproxDeg f (1 / 3) : ℝ) ≤ 2 * C * Real.sqrt (n : ℝ) + 2 * B := by
  refine ⟨(abkrt21_thm6_ro_approxDeg_lower hro).1, ?_⟩
  have hle : (boundedApproxDeg f (1 / 3) : ℝ) ≤ 2 * (T : ℝ) := by
    exact_mod_cast boundedApproxDeg_le_two_mul_of_q2Le hQ
  linarith

/-- Explicit read-once `OR_k` formula (`k ≥ 1`). -/
def orReadOnceFormula : (k : ℕ) → 0 < k → ReadOnceFormula k
  | 0, hk => (Nat.lt_irrefl 0 hk).elim
  | 1, _ => .var
  | k + 2, _ => @ReadOnceFormula.or (k + 1) 1 (orReadOnceFormula (k + 1) (Nat.succ_pos k)) .var

/-- `orReadOnceFormula k hk` computes `orFn k` on every input. -/
theorem orReadOnceFormula_eval :
    ∀ (k : ℕ) (hk : 0 < k) (x : Assignment k), (orReadOnceFormula k hk).eval x = orFn k x
  | 0, hk, _ => (Nat.lt_irrefl 0 hk).elim
  | 1, _, x => by
      simp only [orReadOnceFormula, ReadOnceFormula.eval, orFn]
      cases hx : x ⟨0, Nat.zero_lt_one⟩
      · symm; refine decide_eq_false fun ⟨i, hi⟩ => ?_
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
        rw [hi0, hx] at hi; exact Bool.noConfusion hi
      · symm; exact decide_eq_true ⟨⟨0, Nat.zero_lt_one⟩, hx⟩
  | k + 2, _, x => by
      simp only [orReadOnceFormula, ReadOnceFormula.eval]
      rw [orReadOnceFormula_eval (k + 1) (Nat.succ_pos k)]
      unfold orFn
      by_cases hex : ∃ i : Fin (k + 2), x i = true
      · rw [decide_eq_true hex]
        obtain ⟨i, hi⟩ := hex
        by_cases hil : i.val < k + 1
        · have hL : decide (∃ j : Fin (k + 1), x (Fin.castAdd 1 j) = true) = true :=
            decide_eq_true ⟨⟨i.val, hil⟩, by simpa [Fin.castAdd] using hi⟩
          simp [hL]
        · have hi_eq : i = Fin.natAdd (k + 1) (0 : Fin 1) := by
            apply Fin.ext; simp; omega
          have hR : x (Fin.natAdd (k + 1) (0 : Fin 1)) = true := hi_eq ▸ hi
          simp [hR]
      · rw [decide_eq_false hex]
        have hL : decide (∃ j : Fin (k + 1), x (Fin.castAdd 1 j) = true) = false :=
          decide_eq_false fun ⟨j, hj⟩ => hex ⟨Fin.castAdd 1 j, hj⟩
        have hR : x (Fin.natAdd (k + 1) (0 : Fin 1)) = false := by
          cases h : x (Fin.natAdd (k + 1) (0 : Fin 1))
          · rfl
          · exact (hex ⟨Fin.natAdd (k + 1) (0 : Fin 1), h⟩).elim
        simp [hL, hR]

/-- Explicit read-once `AND_m ∘ OR_k` formula (`m, k ≥ 1`). -/
def andOrReadOnceFormula : (m k : ℕ) → 0 < m → 0 < k → ReadOnceFormula (m * k)
  | 0, _, hm, _ => (Nat.lt_irrefl 0 hm).elim
  | 1, k, _, hk => by
      simpa only [one_mul] using orReadOnceFormula k hk
  | m + 2, k, _, hk => by
      have hdim : (m + 1) * k + k = (m + 2) * k := by ring
      exact hdim ▸ ReadOnceFormula.and (andOrReadOnceFormula (m + 1) k (Nat.succ_pos m) hk)
        (orReadOnceFormula k hk)

/-- Every `OR_k` (`k ≥ 1`) is a read-once De Morgan formula, hence satisfies `deg = k` and
`deg̃(OR_k) ≥ √k / 3`. -/
theorem isReadOnceDeMorgan_orFn {k : ℕ} (hk : 0 < k) : IsReadOnceDeMorgan (orFn k) :=
  ⟨orReadOnceFormula k hk, Equiv.refl (Fin k), fun x => (orReadOnceFormula_eval k hk x).symm⟩

/-- **Non-Read-Once Cancellation Counterexample:**
Reusing a single variable (`x₀ ∧ ¬x₀`) collapses the exact degree from `1` to `0`, demonstrating
that the read-once hypothesis in `Lemma 27` is strictly necessary. -/
theorem nonReadOnce_cancellation_counterexample :
    let f : Assignment 1 → Bool := fun x => x ⟨0, Nat.zero_lt_one⟩ && !x ⟨0, Nat.zero_lt_one⟩
    exactDeg f = 0 ∧ exactDeg f ≠ 1 := by
  intro f
  have hf0 : ∀ x : Assignment 1, f x = false := fun x => by
    dsimp only [f]; cases x ⟨0, Nat.zero_lt_one⟩ <;> rfl
  have hdeg0 : exactDeg f = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine exactDeg_le ((degLe_const 0).congr fun x => ?_)
    simp [hf0 x]
  exact ⟨hdeg0, by omega⟩

/-- **Tal (2013) Exact-Degree Composition (`tal13_exactDeg_compBlock`):**
Exact polynomial degree composes multiplicatively under block composition:
`exactDeg (compBlock f g) = exactDeg f * exactDeg g` for all total Boolean functions `f, g`
(Tal, *ITCS 2013*, `doi:10.1145/2422436.2422485`). -/
theorem tal13_exactDeg_compBlock {m n : ℕ}
    (f : Assignment m → Bool) (g : Assignment n → Bool) :
    exactDeg (compBlock f g) = exactDeg f * exactDeg g := by
  classical
  set df := exactDeg f with hdf_def
  set dg := exactDeg g with hdg_def
  obtain ⟨cf, hcf, hrepf⟩ := exactDegLe_exactDeg f
  obtain ⟨cg, hcg, hrepg⟩ := exactDegLe_exactDeg g
  dsimp only at hrepf hrepg
  have hle : exactDeg (compBlock f g) ≤ df * dg := by
    refine exactDeg_le ?_
    have hgi : ∀ i : Fin m,
        DegLe ℝ (fun x : Assignment (m * n) => bitVal ℝ (g (fun j => x (finProdFinEquiv (i, j))))) dg :=
      fun i => (exactDegLe_exactDeg g).comp (fun x j => x (finProdFinEquiv (i, j)))
        (fun j => degLe_bit _)
    have hterm : ∀ S : Finset (Fin m),
        DegLe ℝ (fun x : Assignment (m * n) =>
          cf S * ∏ i ∈ S, bitVal ℝ (g (fun j => x (finProdFinEquiv (i, j))))) (df * dg) := by
      intro S
      by_cases hS : df < S.card
      · exact (degLe_zero_fun (df * dg)).congr fun x => by simp [hcf S hS]
      · have hprod := DegLe.prod S (fun i _ => hgi i)
        have hcard : (∑ _i ∈ S, dg) = S.card * dg := by simp
        rw [hcard] at hprod
        exact (hprod.const_mul (cf S)).mono_deg (Nat.mul_le_mul_right dg (by omega))
    refine (DegLe.sum Finset.univ fun S _ => hterm S).congr fun x => ?_
    have heq : bitVal ℝ (compBlock f g x) =
        ∑ S : Finset (Fin m), cf S * ∏ i ∈ S, bitVal ℝ (g (fun j => x (finProdFinEquiv (i, j)))) := by
      dsimp only [compBlock, PNP.BunThalerDualCompositionCore.blockEquiv]
      rw [hrepf]
      refine Finset.sum_congr rfl fun S _ => by rfl
    exact heq
  apply le_antisymm hle
  by_cases hdf0 : df = 0
  · rw [hdf0, zero_mul]; exact Nat.zero_le _
  by_cases hdg0 : dg = 0
  · rw [hdg0, mul_zero]; exact Nat.zero_le _
  have hexS : ∃ S : Finset (Fin m), S.card = df ∧ cf S ≠ 0 := by
    by_contra hall; push Not at hall
    have hlt : ExactDegLe f (df - 1) := ⟨cf, fun S hS => by
      by_cases heq : S.card = df
      · exact hall S heq
      · exact hcf S (by omega), hrepf⟩
    have := exactDeg_le hlt; omega
  have hexT : ∃ T : Finset (Fin n), T.card = dg ∧ cg T ≠ 0 := by
    by_contra hall; push Not at hall
    have hlt : ExactDegLe g (dg - 1) := ⟨cg, fun T hT => by
      by_cases heq : T.card = dg
      · exact hall T heq
      · exact hcg T (by omega), hrepg⟩
    have := exactDeg_le hlt; omega
  obtain ⟨S, hScard, hcfS⟩ := hexS
  obtain ⟨T, hTcard, hcgT⟩ := hexT
  let U : Finset (Fin (m * n)) := (S ×ˢ T).image finProdFinEquiv
  have hUcard : U.card = df * dg := by
    dsimp only [U]
    rw [Finset.card_image_of_injective _ finProdFinEquiv.injective, Finset.card_product,
      hScard, hTcard]
  have hU_mem : ∀ (i : Fin m) (j : Fin n), finProdFinEquiv (i, j) ∈ U ↔ i ∈ S ∧ j ∈ T := by
    intro i j
    simp only [U, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨i', j'⟩, ⟨hi', hj'⟩, heq⟩
      have hpair := finProdFinEquiv.injective heq
      cases hpair; exact ⟨hi', hj'⟩
    · rintro ⟨hi, hj⟩
      exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  have hmono_alt : ∀ A : Finset (Fin m),
      altSum U (fun _ => false)
          (fun x => ∏ i ∈ A, bitVal ℝ (g (fun j => x (finProdFinEquiv (i, j))))) =
        ∏ i : Fin m,
          ∑ y : Assignment n,
            (if i ∈ S then ∏ j ∈ T, chi (y j) else 1) *
            (if i ∈ A then bitVal ℝ (g (if i ∈ S then overwrite (fun _ => false) T y else fun _ => false))
              else 1) := by
    intro A
    unfold altSum
    rw [← Equiv.sum_comp (PNP.BunThalerDualCompositionCore.blockEquiv m n)]
    rw [Fintype.prod_sum]
    have hbe : ∀ (Y : Fin m → Assignment n) (i : Fin m) (j : Fin n),
        PNP.BunThalerDualCompositionCore.blockEquiv m n Y (finProdFinEquiv (i, j)) = Y i j := by
      intro Y i j
      change Y (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = Y i j
      rw [Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hchi_prod : ∏ k ∈ U, chi (PNP.BunThalerDualCompositionCore.blockEquiv m n Y k) =
        ∏ i : Fin m, if i ∈ S then ∏ j ∈ T, chi (Y i j) else 1 := by
      dsimp only [U]
      rw [Finset.prod_image (fun _ _ _ _ h => finProdFinEquiv.injective h), Finset.prod_product]
      rw [Finset.prod_ite_mem, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [hbe Y i j]
    have hval_prod :
        (∏ i ∈ A, bitVal ℝ (g (fun j =>
            overwrite (fun _ => false) U
              (PNP.BunThalerDualCompositionCore.blockEquiv m n Y)
              (finProdFinEquiv (i, j))))) =
        ∏ i : Fin m,
          if i ∈ A then
            bitVal ℝ (g (if i ∈ S then overwrite (fun _ => false) T (Y i) else fun _ => false))
          else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      funext j
      by_cases hiS : i ∈ S <;> by_cases hjT : j ∈ T
      · simp only [overwrite, hU_mem, hiS, hjT, and_self, ↓reduceIte, hbe Y i j]
      · simp [overwrite, hU_mem, hiS, hjT]
      · simp [overwrite, hU_mem, hiS, hjT]
      · simp [overwrite, hU_mem, hiS, hjT]
    dsimp only
    rw [hchi_prod, hval_prod, ← Finset.prod_mul_distrib]
  have hlin : altSum U (fun _ => false) (fun x => bitVal ℝ (compBlock f g x)) =
      ∑ A : Finset (Fin m), cf A *
        altSum U (fun _ => false)
          (fun x => ∏ i ∈ A, bitVal ℝ (g (fun j => x (finProdFinEquiv (i, j))))) := by
    unfold altSum
    have hexp : ∀ y : Assignment (m * n),
        bitVal ℝ (compBlock f g (overwrite (fun _ => false) U y)) =
          ∑ A : Finset (Fin m), cf A *
            ∏ i ∈ A, bitVal ℝ (g (fun j => overwrite (fun _ => false) U y (finProdFinEquiv (i, j)))) := by
      intro y
      dsimp only [compBlock, PNP.BunThalerDualCompositionCore.blockEquiv]
      rw [hrepf]
      rfl
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun y _ => by ring
  have hT_pos : 0 < T.card := by omega
  have halt_T_one : ∑ y : Assignment n, ∏ j ∈ T, chi (y j) = 0 := by
    have h0 := altSum_eq_zero_of_degLe (M := T) (fun _ => false) (degLe_const (1 : ℝ)) hT_pos
    simpa [altSum] using h0
  have halt_T_g : altSum T (fun _ => false) (fun z => bitVal ℝ (g z)) ≠ 0 := by
    rw [altSum_eq_of_rep hcg hrepg hTcard]
    exact mul_ne_zero hcgT (altSum_mono_self_ne_zero T (fun _ => false))
  have hsum_single : altSum U (fun _ => false) (fun x => bitVal ℝ (compBlock f g x)) =
      cf S * altSum U (fun _ => false)
        (fun x => ∏ i ∈ S, bitVal ℝ (g (fun j => x (finProdFinEquiv (i, j))))) := by
    rw [hlin, Finset.sum_eq_single S]
    · intro A _ hAS
      by_cases hsub : S ⊆ A
      · have hlt : df < A.card := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hAS h.symm⟩)
          omega
        rw [hcf A hlt, zero_mul]
      · obtain ⟨i₀, hi₀S, hi₀A⟩ := Finset.not_subset.mp hsub
        rw [hmono_alt A]
        have hp0 : (∏ i : Fin m, ∑ y : Assignment n,
            (if i ∈ S then ∏ j ∈ T, chi (y j) else 1) *
            (if i ∈ A then bitVal ℝ (g (if i ∈ S then overwrite (fun _ => false) T y else fun _ => false))
              else 1)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp only [hi₀S, hi₀A, ↓reduceIte, mul_one]
          exact halt_T_one
        rw [hp0, mul_zero]
    · intro h; exact (h (Finset.mem_univ S)).elim
  have hU_ne : altSum U (fun _ => false) (fun x => bitVal ℝ (compBlock f g x)) ≠ 0 := by
    rw [hsum_single, hmono_alt S]
    refine mul_ne_zero hcfS (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      exact halt_T_g
    · simp only [hiS, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      positivity
  have hge := card_le_exactDeg_of_altSum_ne_zero hU_ne
  omega

/-- Pointwise agreement between `BBCMWBlockSensitivityDegreeCore.andOrFn k l` and
`compBlock (andFn k) (orFn l)`. -/
theorem andOrFn_eq_compBlock (k l : ℕ) (x : Assignment (k * l)) :
    andOrFn k l x = compBlock (andFn k) (orFn l) x := by
  simp only [andOrFn, compBlock, andFn, orFn, PNP.BunThalerDualCompositionCore.blockEquiv]
  congr 1
  simp

/-- Exact degree of `AND_k ◦ OR_l` equals `k * l` for `k ≥ 1, l ≥ 1`. -/
theorem exactDeg_andOrFn {k l : ℕ} (hl : 0 < l) : exactDeg (andOrFn k l) = k * l := by
  have heq : andOrFn k l = compBlock (andFn k) (orFn l) := funext (andOrFn_eq_compBlock k l)
  rw [heq, tal13_exactDeg_compBlock, exactDeg_and, exactDeg_or hl]

/-- Sensitivity upper bound for `AND_k ◦ OR_l ◦ f` (`k = s₀(f)`, `l = s₁(f)`):
`maxSens (compBlock (andOrFn k l) f) ≤ k * l` (`ABKRT` Eq. 67). -/
private theorem maxSens_compBlock_andOr_le {n : ℕ} (f : Assignment n → Bool) :
    maxSens (compBlock (andOrFn (sens0 f) (sens1 f)) f) ≤ sens0 f * sens1 f := by
  classical
  let k := sens0 f
  let l := sens1 f
  let h := compBlock (andOrFn k l) f
  refine Finset.sup'_le _ _ fun x _ => ?_
  let blk : Fin k → Fin l → Assignment n := fun a b j =>
    x (finProdFinEquiv (finProdFinEquiv (a, b), j))
  have hval_x : h x = decide (∀ a : Fin k, ∃ b : Fin l, f (blk a b) = true) := by
    simp only [h, compBlock, andOrFn, PNP.BunThalerDualCompositionCore.blockEquiv, blk]
    rfl
  let e3 : (Fin k × Fin l) × Fin n ≃ Fin ((k * l) * n) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin n))).trans finProdFinEquiv
  have hcard_eq : sensAt h x =
      (Finset.univ.filter fun p : (Fin k × Fin l) × Fin n =>
        h (flipBit x (e3 p)) ≠ h x).card := by
    unfold sensAt
    refine Finset.card_bij (fun idx _ => e3.symm idx) ?_ ?_ ?_
    · intro idx hidx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [e3.apply_symm_apply] using (Finset.mem_filter.mp hidx).2⟩
    · intro i₁ _ i₂ _ heq; exact e3.symm.injective heq
    · intro p hp
      exact ⟨e3 p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
        e3.symm_apply_apply p⟩
  have hflip_blk : ∀ (a a' : Fin k) (b b' : Fin l) (j : Fin n),
      (fun j' => flipBit x (e3 ((a, b), j)) (finProdFinEquiv (finProdFinEquiv (a', b'), j'))) =
        if a' = a ∧ b' = b then flipBit (blk a' b') j else blk a' b' := by
    intro a a' b b' j
    funext j'
    have hkey : finProdFinEquiv (finProdFinEquiv (a', b'), j') = e3 ((a, b), j) ↔
        (a' = a ∧ b' = b) ∧ j' = j := by
      dsimp only [e3]
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
      constructor
      · intro heq
        have h1 := finProdFinEquiv.injective heq
        have h2 := finProdFinEquiv.injective (congrArg Prod.fst h1)
        exact ⟨⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩, congrArg Prod.snd h1⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    by_cases hab : a' = a ∧ b' = b
    · rw [ite_eq_left hab]
      by_cases hjj : j' = j
      · subst hjj
        have he : finProdFinEquiv (finProdFinEquiv (a', b'), j') = e3 ((a, b), j') :=
          hkey.mpr ⟨hab, rfl⟩
        simp [flipBit, blk, he]
      · have hne : finProdFinEquiv (finProdFinEquiv (a', b'), j') ≠ e3 ((a, b), j) := fun he =>
          hjj (hkey.mp he).2
        simp [flipBit, blk, hne, hjj]
    · rw [ite_eq_right hab]
      have hne : finProdFinEquiv (finProdFinEquiv (a', b'), j') ≠ e3 ((a, b), j) := fun he =>
        hab (hkey.mp he).1
      simp [flipBit, blk, hne]
  rw [hcard_eq]
  cases hfx : h x
  · -- `h x = false`: some outer block `a₀` is all-`false`; only flips inside `a₀` can flip `h x`.
    have hall_false : ∃ a₀ : Fin k, ∀ b : Fin l, f (blk a₀ b) = false := by
      rw [hval_x, decide_eq_false_iff_not] at hfx
      push Not at hfx
      obtain ⟨a₀, ha₀⟩ := hfx
      exact ⟨a₀, fun b => by cases hb : f (blk a₀ b) <;> simp_all⟩
    obtain ⟨a₀, ha₀⟩ := hall_false
    let T : Finset ((Fin k × Fin l) × Fin n) :=
      Finset.univ.biUnion fun b : Fin l =>
        (Finset.univ.filter fun j : Fin n => f (flipBit (blk a₀ b) j) ≠ f (blk a₀ b)).image
          fun j => ((a₀, b), j)
    have hsub : (Finset.univ.filter fun p : (Fin k × Fin l) × Fin n => h (flipBit x (e3 p)) ≠ false) ⊆ T := by
      intro ⟨⟨a, b⟩, j⟩ hp
      have hne : h (flipBit x (e3 ((a, b), j))) = true := by
        have := (Finset.mem_filter.mp hp).2
        cases h1 : h (flipBit x (e3 ((a, b), j))) <;> simp_all
      have ha_eq : a = a₀ := by
        by_contra hane
        have htrue : ∀ a' : Fin k, ∃ b' : Fin l,
            f (fun j' => flipBit x (e3 ((a, b), j)) (finProdFinEquiv (finProdFinEquiv (a', b'), j'))) = true := by
          simpa [h, compBlock, andOrFn, PNP.BunThalerDualCompositionCore.blockEquiv] using hne
        obtain ⟨b', hb'⟩ := htrue a₀
        rw [hflip_blk a a₀ b b' j, ite_eq_right (fun hc => hane hc.1.symm), ha₀ b'] at hb'
        exact Bool.noConfusion hb'
      subst ha_eq
      have hfl : f (flipBit (blk a b) j) ≠ f (blk a b) := by
        have htrue : ∀ a' : Fin k, ∃ b' : Fin l,
            f (fun j' => flipBit x (e3 ((a, b), j)) (finProdFinEquiv (finProdFinEquiv (a', b'), j'))) = true := by
          simpa [h, compBlock, andOrFn, PNP.BunThalerDualCompositionCore.blockEquiv] using hne
        obtain ⟨b', hb'⟩ := htrue a
        rw [hflip_blk a a b b' j] at hb'
        by_cases hbb : b' = b
        · subst hbb
          simp only [and_self, ↓reduceIte] at hb'
          rw [hb', ha₀ b']; decide
        · simp only [hbb, and_false, ↓reduceIte, ha₀ b'] at hb'
          exact Bool.noConfusion hb'
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfl⟩, rfl⟩⟩
    calc (Finset.univ.filter fun p : (Fin k × Fin l) × Fin n => h (flipBit x (e3 p)) ≠ false).card
        ≤ T.card := Finset.card_le_card hsub
      _ ≤ ∑ b : Fin l, ((Finset.univ.filter fun j : Fin n =>
            f (flipBit (blk a₀ b) j) ≠ f (blk a₀ b)).image fun j => ((a₀, b), j)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ b : Fin l, sensAt f (blk a₀ b) :=
            Finset.sum_le_sum fun b _ => Finset.card_image_le
      _ ≤ ∑ _b : Fin l, k := Finset.sum_le_sum fun b _ => sensAt_le_sens0 (ha₀ b)
      _ = k * l := by simp [mul_comm]
  · -- `h x = true`: each outer block `a` has at most one unique `true` inner block `b_a`.
    have hex_true : ∀ a : Fin k, ∃ b : Fin l, f (blk a b) = true := by
      rw [hval_x] at hfx
      exact of_decide_eq_true hfx
    choose b₀ hb₀ using hex_true
    let T : Finset ((Fin k × Fin l) × Fin n) :=
      Finset.univ.biUnion fun a : Fin k =>
        (Finset.univ.filter fun j : Fin n => f (flipBit (blk a (b₀ a)) j) ≠ f (blk a (b₀ a))).image
          fun j => ((a, b₀ a), j)
    have hsub : (Finset.univ.filter fun p : (Fin k × Fin l) × Fin n => h (flipBit x (e3 p)) ≠ true) ⊆ T := by
      intro ⟨⟨a, b⟩, j⟩ hp
      have hne : h (flipBit x (e3 ((a, b), j))) = false := by
        have := (Finset.mem_filter.mp hp).2
        cases h1 : h (flipBit x (e3 ((a, b), j))) <;> simp_all
      have hnot_all : ¬ ∀ a' : Fin k, ∃ b' : Fin l,
          f (fun j' => flipBit x (e3 ((a, b), j)) (finProdFinEquiv (finProdFinEquiv (a', b'), j'))) = true := by
        simpa [h, compBlock, andOrFn, PNP.BunThalerDualCompositionCore.blockEquiv] using hne
      have hb_eq : b = b₀ a := by
        by_contra hbne
        apply hnot_all
        intro a'
        refine ⟨b₀ a', ?_⟩
        rw [hflip_blk a a' b (b₀ a') j, ite_eq_right (fun hc => hbne (hc.1 ▸ hc.2).symm)]
        exact hb₀ a'
      subst hb_eq
      have hfl : f (flipBit (blk a (b₀ a)) j) ≠ f (blk a (b₀ a)) := by
        intro heq
        apply hnot_all
        intro a'
        refine ⟨b₀ a', ?_⟩
        rw [hflip_blk a a' (b₀ a) (b₀ a') j]
        split_ifs with hc
        · obtain ⟨rfl, -⟩ := hc
          rw [heq, hb₀ a']
        · exact hb₀ a'
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfl⟩, rfl⟩⟩
    calc (Finset.univ.filter fun p : (Fin k × Fin l) × Fin n => h (flipBit x (e3 p)) ≠ true).card
        ≤ T.card := Finset.card_le_card hsub
      _ ≤ ∑ a : Fin k, ((Finset.univ.filter fun j : Fin n =>
            f (flipBit (blk a (b₀ a)) j) ≠ f (blk a (b₀ a))).image fun j => ((a, b₀ a), j)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ a : Fin k, sensAt f (blk a (b₀ a)) :=
            Finset.sum_le_sum fun a _ => Finset.card_image_le
      _ ≤ ∑ _a : Fin k, l := Finset.sum_le_sum fun a _ => sensAt_le_sens1 (hb₀ a)
      _ = k * l := by simp

/-- **ABKRT '21 Proposition 33 (`abkrt21_prop33_deg_le_s0_s1`):**
Black-box derivation of `deg(f) ≤ s₀(f) · s₁(f)` from `deg ≤ s²` via `AND_{s₀} ◦ OR_{s₁} ◦ f`
and `Tal '13` exact-degree multiplicativity. -/
theorem abkrt21_prop33_deg_le_s0_s1
    (hHuang : ∀ {m : ℕ} (g : Assignment m → Bool), exactDeg g ≤ maxSens g ^ 2)
    {n : ℕ} (f : Assignment n → Bool) :
    exactDeg f ≤ sens0 f * sens1 f := by
  by_cases hconst : ∀ x y : Assignment n, f x = f y
  · have h0 : exactDeg f = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine exactDeg_le ((degLe_const (bitVal ℝ (f (fun _ => false)))).congr fun x => ?_)
      rw [hconst x (fun _ => false)]
    rw [h0]; exact Nat.zero_le _
  · push Not at hconst
    obtain ⟨x₀, y₀, hxy₀⟩ := hconst
    obtain ⟨z₀, i₀, hzi₀⟩ := exists_sensitive_edge_of_ne hxy₀
    have hs0_pos : 0 < sens0 f := by
      cases hfz : f z₀
      · have h1 : 1 ≤ sensAt f z₀ := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hzi₀.symm⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens0 hfz))
      · have hff : f (flipBit z₀ i₀) = false := by
          cases h2 : f (flipBit z₀ i₀) <;> simp_all
        have h1 : 1 ≤ sensAt f (flipBit z₀ i₀) := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simpa using hzi₀⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens0 hff))
    have hs1_pos : 0 < sens1 f := by
      cases hfz : f z₀
      · have hft : f (flipBit z₀ i₀) = true := by
          cases h2 : f (flipBit z₀ i₀) <;> simp_all
        have h1 : 1 ≤ sensAt f (flipBit z₀ i₀) := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simpa using hzi₀⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens1 hft))
      · have h1 : 1 ≤ sensAt f z₀ := Finset.card_pos.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hzi₀.symm⟩⟩
        exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (sensAt_le_sens1 hfz))
    let k := sens0 f
    let l := sens1 f
    have hkl_pos : 0 < k * l := Nat.mul_pos hs0_pos hs1_pos
    have hcomp_deg : exactDeg (compBlock (andOrFn k l) f) = (k * l) * exactDeg f := by
      rw [tal13_exactDeg_compBlock, exactDeg_andOrFn hs1_pos]
    have hcomp_sens : maxSens (compBlock (andOrFn k l) f) ≤ k * l := maxSens_compBlock_andOr_le f
    have hbound : (k * l) * exactDeg f ≤ (k * l) * (k * l) := by
      calc (k * l) * exactDeg f = exactDeg (compBlock (andOrFn k l) f) := hcomp_deg.symm
        _ ≤ maxSens (compBlock (andOrFn k l) f) ^ 2 := hHuang _
        _ ≤ (k * l) ^ 2 := Nat.pow_le_pow_left hcomp_sens 2
        _ = (k * l) * (k * l) := by ring
    exact Nat.le_of_mul_le_mul_left hbound hkl_pos

/-- **Unconditional One-Sided Sensitivity Degree Bound (`abkrt21_deg_le_s0_s1`):**
Discharging the black-box hypothesis of `Proposition 33` via Huang's `deg ≤ λ²` and `λ ≤ s`
(equivalently via `Lemma 32`: `λ ≤ √(s₀ s₁)`) yields `exactDeg f ≤ sens0 f * sens1 f`. -/
theorem abkrt21_deg_le_s0_s1 {n : ℕ} (f : Assignment n → Bool) :
    exactDeg f ≤ sens0 f * sens1 f := by
  refine abkrt21_prop33_deg_le_s0_s1 (fun {m} g => ?_) f
  have h1 := huang_exactDeg_le_spectralSens_sq g
  have h2 := spectralSens_le_maxSens g
  have hsq : spectralSens g ^ 2 ≤ (maxSens g : ℝ) ^ 2 := by
    have := mul_self_le_mul_self (spectralSens_nonneg g) h2
    rwa [← sq, ← sq] at this
  have hreal : (exactDeg g : ℝ) ≤ ((maxSens g ^ 2 : ℕ) : ℝ) := by
    push_cast; exact h1.trans hsq
  exact_mod_cast hreal

end ReadOnceAndOneSided

end PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
