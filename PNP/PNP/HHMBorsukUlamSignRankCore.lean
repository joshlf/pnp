/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Z2TopologicalSignRankCore
import PNP.GHISLowerHammingSignRankCore
import PNP.RS10ForsterSignRankCore
import PNP.Depth3ThresholdCircuitCore
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# HHM Borsuk–Ulam Sign-Rank, Forster Collapse, Hadamard Poset Height, & Threshold Circuits

This module formalizes the topological sign-rank lower bounds of Hatami–Hosseini–Meng,
*A Borsuk–Ulam Lower Bound for Sign-Rank and Its Applications*
(*STOC '23*, `doi:10.1145/3564246.3585210`, `ECCC TR22-130`), together with the sparse-regime
Chernoff analysis, VC-dimension collapse, and Hadamard intersection-poset height obstruction of
Frick–Hosseini–Vasileuski (`arXiv:2604.01510`) and direct threshold-circuit bridges to
`PNP.RS10ForsterSignRankCore`, `PNP.ThresholdAndNaturalProofsFrontier`, and
`PNP.Depth3ThresholdCircuitCore`.

We credit the public Lean 4 communication-complexity developments in
`https://github.com/cslib-community/cslib-frontier`
(`Communication/{SignRank,Forster,QuadFormSignRank,PaturiSimon}.lean`) and
`https://github.com/open-goat/pequalnp-proofs` (`SignRank.lean`).

## Main Results

1. **FHV Sparse-Regime Chernoff Bounds & Partial VC-Dimension Collapse (`Section 1`):**
   - `chernoff_upper_binomial_tail`, `fhv_claim23_alpha_bound`, `fhv_maximal_t_asymp`:
     explicit exponential binomial tail showing the Bendersky–Grbić connectivity threshold reaches
     `t = (1 - o_k(1)) * 2k` (`arXiv:2604.01510`, Claim 23 / Eq. 8).
   - `HasPartialVCGe`, `vc_le_partialSignRank` (`arXiv:2604.01510`, Theorem 26),
     `ghd_3_1_partialSignRank_eq_three`, and `ghd_vc_le_one_of_four_k_lt_n` (`VC ≤ 1` vs
     `partialSignRank ≥ k + 1` whenever `4 * k < n`).
2. **HHM Large-Margin Halfspaces Exact Sign-Rank (`Section 2`, `doi:10.1145/3564246.3585210`):**
   - `marginHalfspaceMatrix d N γ`: discretized large-margin halfspace partial sign matrix on the
     grid boundary `CubePt d N` with margin `0 < γ < 1`.
   - `hhm_large_margin_halfspaces_exact_signRank`: for every `d ≥ 1`, `0 < γ < 1`, and
     `2 * d / (1 - γ) < N`, `partialSignRank (marginHalfspaceMatrix d N γ) = d` (proved via
     antipodal multilinear hat-function interpolation and `borsuk_ulam_cube_boundary`).
3. **Forster Spectral Collapse vs. Borsuk–Ulam Padding Immunity (`Section 3`):**
   - `paddedSignMatrix M L`: pads a sign matrix with an `L × L` all-`+1` block.
   - `forster_padded_collapse_vs_borsuk_ulam`: for `L > max |X| |Y|`, Forster's spectral lower
     bound collapses strictly below `2`, whereas `signRank (paddedSignMatrix M L) ≥ signRank M`
     preserves the full topological lower bound.
4. **Hadamard Intersection-Poset Height Obstruction (`Section 4`, `arXiv:2604.01510` Thm 32):**
   - `hadamard_poset_height_le`: every strict inclusion chain of nonempty intersections of row-sign
     fibers of `hadamardMatrix n` has at most `n + 1` elements (via affine-subspace doubling in
     `𝔽₂^n`), exponentially weaker than Forster's `2 ^ (n / 2)` lower bound.
5. **`UPP^{cc}`, `THR ∘ Rect_s`, & Depth-2 `MAJ ∘ LTF` Lower Bounds (`Section 5`):**
   - `CompletesPartial`, `completion_signRank_ge_partialSignRank`.
   - `ghd_completion_upp_lb`, `marginHalfspace_completion_upp_lb`, `ghd_completion_thrOfRects_lb`,
     `marginHalfspace_completion_thrOfRects_lb`.
   - `depth2MAJLTF_signRank_le` & `ghd_completion_depth2MAJLTF_lb`: prefix-sum slicing embeds any
     `Depth2MAJLTFCircuit (2 * n)` of `s` gates and max weight `≤ W` into a `ThrOfRects` of size
     `s * (2 * W + 1)`, giving `signRank ≤ s * (2 * W + 1) + 1`.
-/

namespace PNP.HHMBorsukUlamSignRankCore

open scoped BigOperators Matrix
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP HasSignRankLe)
open PNP.RS10ForsterSignRankCore (IsSignMatrix sgnMatrix isSignMatrix_sgnMatrix signRank
  signRank_spec signRank_le_iff signRank_submatrix_le ThrOfRects thrOfRects_signRank_le
  paturi_simon_signRank_le_two_pow_upp HasOpNormLe forster_spectral_signRank_lb ipBool
  hadamardMatrix hadamard_ip_signRank_lb)
open PNP.Z2TopologicalSignRankCore (PartialSign PartialSignMatrix HasPartialSignRankLe
  partialSignRank partialSignRank_le_iff partialSignRank_spec SignedCol rowSimplexPos
  mem_rowSimplexPos signComplex signComplexEval IsConvexWeightsOn
  hasPartialSignRankLe_iff_linearZ2OriginAvoidance CubeBdry CubePt negPt OnCubeBdry cubePtToReal
  borsuk_ulam_cube_boundary hammingDist hammingDist_comm hammingDist_triangle GHD
  ghd_partialSignRank_le ghd_partialSignRank_two_sided)
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate Depth2MAJLTFCircuit intSum natSum)

/-! ## Section 1: FHV Sparse-Regime Chernoff Bounds & Partial VC-Dimension Collapse -/

/-- **Chernoff Upper Binomial Tail Bound (`chernoff_upper_binomial_tail`):**
For `0 < m` and `m ≤ 2 * k`,
`∑_{i = k + 1}^m C(m, i) ≤ 2^m * exp(-(2k - m)^2 / (2m))`. -/
theorem chernoff_upper_binomial_tail {m k : ℕ} (hm : 0 < m) (hmk : m ≤ 2 * k) :
    (∑ i ∈ Finset.Icc (k + 1) m, (m.choose i : ℝ)) ≤
      (2 : ℝ) ^ m * Real.exp (-((2 * (k : ℝ) - (m : ℝ)) ^ 2 / (2 * (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let lam : ℝ := (2 * (k : ℝ) - (m : ℝ)) / (m : ℝ)
  have hlam_nn : 0 ≤ lam := by
    refine div_nonneg ?_ (le_of_lt hm_pos)
    have : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hmk
    linarith
  have hcosh : Real.exp lam + Real.exp (-lam) ≤ 2 * Real.exp (lam ^ 2 / 2) := by
    let g : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
    have hexp_neg : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := fun t => by
      have h : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at h; exact h
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := fun t => by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp u + Real.exp (-u))
          (Real.exp t - Real.exp (-t)) t := by
        have h := HasDerivAt.fun_add (Real.hasDerivAt_exp t) (hexp_neg t)
        rw [← sub_eq_add_neg] at h; exact h
      have h2 : HasDerivAt (fun u : ℝ => Real.exp u - Real.exp (-u))
          (Real.exp t + Real.exp (-t)) t := by
        have h := HasDerivAt.fun_sub (Real.hasDerivAt_exp t) (hexp_neg t)
        rw [sub_neg_eq_add] at h; exact h
      have h3 := HasDerivAt.fun_sub (HasDerivAt.fun_mul (hasDerivAt_id t) h1) h2
      dsimp only [id] at h3
      have hval : 1 * (Real.exp t + Real.exp (-t)) + t * (Real.exp t - Real.exp (-t)) -
          (Real.exp t + Real.exp (-t)) = t * (Real.exp t - Real.exp (-t)) := by ring
      rw [hval] at h3; exact h3
    have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht => by
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hg_deriv u).hasDerivWithinAt)
          (fun u hu => mul_nonneg (le_of_lt (by simpa [interior_Ici] using hu))
            (sub_nonneg.mpr (Real.exp_le_exp.mpr (by
              have : 0 < u := by simpa [interior_Ici] using hu
              linarith))))
      have h0 : g 0 = 0 := by simp [g]
      exact h0 ▸ hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
    let f : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) * Real.exp (-(t ^ 2 / 2))
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (-g t * Real.exp (-(t ^ 2 / 2))) t := fun t => by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp u + Real.exp (-u))
          (Real.exp t - Real.exp (-t)) t := by
        have h := HasDerivAt.fun_add (Real.hasDerivAt_exp t) (hexp_neg t)
        rw [← sub_eq_add_neg] at h; exact h
      have hq : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-t) t := by
        have h := HasDerivAt.fun_neg ((hasDerivAt_pow 2 t).div_const 2)
        have hv : -(((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = -t := by push_cast; ring
        rw [hv] at h; exact h
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2)))
          (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
        show HasDerivAt (Real.exp ∘ fun u : ℝ => -(u ^ 2 / 2))
            (Real.exp (-(t ^ 2 / 2)) * (-t)) t from
          (Real.hasDerivAt_exp (-(t ^ 2 / 2))).comp t hq
      have h3 := HasDerivAt.fun_mul h1 h2
      have hv : (Real.exp t - Real.exp (-t)) * Real.exp (-(t ^ 2 / 2)) +
          (Real.exp t + Real.exp (-t)) * (Real.exp (-(t ^ 2 / 2)) * -t) =
          -g t * Real.exp (-(t ^ 2 / 2)) := by dsimp only [g]; ring
      rw [hv] at h3; exact h3
    have hf_anti : AntitoneOn f (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hf_deriv u).hasDerivWithinAt)
        (fun u hu => mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hg_nonneg u (le_of_lt (by simpa [interior_Ici] using hu))))
          (le_of_lt (Real.exp_pos _)))
    have hflam : f lam ≤ f 0 :=
      hf_anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hlam_nn) hlam_nn
    have hf0 : f 0 = 2 := by norm_num [f]
    rw [hf0] at hflam
    have hmul := mul_le_mul_of_nonneg_right hflam (le_of_lt (Real.exp_pos (lam ^ 2 / 2)))
    dsimp only [f] at hmul
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hbinom :
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Real.exp (lam * (2 * (i : ℝ) - (m : ℝ)))) ≤
      (2 : ℝ) ^ m * Real.exp ((m : ℝ) * (lam ^ 2 / 2)) := by
    have hpow : (Real.exp lam + Real.exp (-lam)) ^ m =
        ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * Real.exp (lam * (2 * (i : ℝ) - (m : ℝ))) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_comm (m.choose i : ℝ)]
      congr 2; rw [Nat.cast_sub him]; ring
    rw [← hpow]
    calc (Real.exp lam + Real.exp (-lam)) ^ m
        ≤ (2 * Real.exp (lam ^ 2 / 2)) ^ m := pow_le_pow_left₀ (by positivity) hcosh m
      _ = (2 : ℝ) ^ m * Real.exp ((m : ℝ) * (lam ^ 2 / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
  have hsub : Finset.Icc (k + 1) m ⊆ Finset.range (m + 1) := fun i hi =>
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
  have hlow : Real.exp (lam * (2 * (k : ℝ) - (m : ℝ))) *
      (∑ i ∈ Finset.Icc (k + 1) m, (m.choose i : ℝ)) ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Real.exp (lam * (2 * (i : ℝ) - (m : ℝ))) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc (k + 1) m,
            Real.exp (lam * (2 * (k : ℝ) - (m : ℝ))) * (m.choose i : ℝ)
        ≤ ∑ i ∈ Finset.Icc (k + 1) m,
            (m.choose i : ℝ) * Real.exp (lam * (2 * (i : ℝ) - (m : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          have hki : (k : ℝ) ≤ (i : ℝ) := by
            have := (Finset.mem_Icc.mp hi).1; exact_mod_cast (by omega : k ≤ i)
          nlinarith
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * Real.exp (lam * (2 * (i : ℝ) - (m : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hcomb := le_trans hlow hbinom
  have hexp_pos : 0 < Real.exp (lam * (2 * (k : ℝ) - (m : ℝ))) := Real.exp_pos _
  rw [← le_div_iff₀' hexp_pos] at hcomb
  refine le_trans hcomb (le_of_eq ?_)
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2; dsimp only [lam]; field_simp [ne_of_gt hm_pos]; ring

/-- **Sparse-Regime `VR(Q_{t'}, k)` Connectivity Ratio (`arXiv:2604.01510`, Claim 23):**
When `t ≥ 2`, `k < t' ≤ t`, and `(t : ℝ) / 2 + 2 * √(t * log t) < k`, the Bendersky–Grbić
connectivity parameter `α_{t', k}` satisfies `t + 1 ≤ α_{t', k}`. -/
theorem fhv_claim23_alpha_bound {t t' k : ℕ} (ht : 2 ≤ t) (hkt' : k < t') (ht't : t' ≤ t)
    (hgap : (t : ℝ) / 2 + 2 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) < (k : ℝ)) :
    (∑ i ∈ Finset.Icc (k + 1) t', (t'.choose i : ℝ)) * ((t + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (t' - 1) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht'_pos : 0 < t' := by omega
  have ht'_rpos : (0 : ℝ) < (t' : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hsqrt_nn : 0 ≤ Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := Real.sqrt_nonneg _
  have h2kt : (t' : ℝ) ≤ 2 * (k : ℝ) := by
    have : (t' : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht't
    linarith
  have htail := chernoff_upper_binomial_tail ht'_pos (by exact_mod_cast h2kt)
  have hdiff : 4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) < 2 * (k : ℝ) - (t' : ℝ) := by
    have : (t' : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht't
    linarith
  have hexp_ge : 8 * Real.log (t : ℝ) ≤ (2 * (k : ℝ) - (t' : ℝ)) ^ 2 / (2 * (t' : ℝ)) := by
    have hsq : 16 * ((t : ℝ) * Real.log (t : ℝ)) ≤ (2 * (k : ℝ) - (t' : ℝ)) ^ 2 := by
      have h1 : (4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) ^ 2 ≤ (2 * (k : ℝ) - (t' : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith) (le_of_lt hdiff)
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt ht_pos) hlog_nn)] at h1; linarith
    have ht'le : (t' : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht't
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hexp_le : Real.exp (-((2 * (k : ℝ) - (t' : ℝ)) ^ 2 / (2 * (t' : ℝ)))) ≤
      ((t : ℝ) ^ (8 : ℕ))⁻¹ := by
    calc Real.exp (-((2 * (k : ℝ) - (t' : ℝ)) ^ 2 / (2 * (t' : ℝ))))
        ≤ Real.exp (-(8 * Real.log (t : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (8 * Real.log (t : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((t : ℝ) ^ (8 : ℕ))⁻¹ := by
          congr 1
          rw [show (8 : ℝ) * Real.log (t : ℝ) = ((8 : ℕ) : ℝ) * Real.log (t : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log ht_pos]
  have hpoly : 2 * ((t + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ (8 : ℕ) := by
    have h2t : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hpow2 : (2 : ℝ) ^ 7 * (t : ℝ) ≤ (t : ℝ) ^ 8 := by
      rw [show (t : ℝ) ^ 8 = (t : ℝ) ^ 7 * (t : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2t 7) (le_of_lt ht_pos)
    push_cast; nlinarith
  have h2pow : (2 : ℝ) ^ t' = 2 * (2 : ℝ) ^ (t' - 1) := by
    conv_lhs => rw [show t' = (t' - 1) + 1 by omega, pow_succ, mul_comm]
  calc (∑ i ∈ Finset.Icc (k + 1) t', (t'.choose i : ℝ)) * ((t + 1 : ℕ) : ℝ)
      ≤ ((2 : ℝ) ^ t' * ((t : ℝ) ^ (8 : ℕ))⁻¹) * ((t + 1 : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_right (le_trans htail ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (2 : ℝ) ^ (t' - 1) * ((2 * ((t + 1 : ℕ) : ℝ)) / (t : ℝ) ^ (8 : ℕ)) := by
        rw [h2pow]; ring
    _ ≤ (2 : ℝ) ^ (t' - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]; exact hpoly
    _ = (2 : ℝ) ^ (t' - 1) := mul_one _

/-- **Maximal `t` Asymptotic (`arXiv:2604.01510`, Eq. 8):**
If `t + 1 ≤ 2 * k` and `k ≤ (t + 1) / 2 + 2 * √((t + 1) * log (t + 1))`, then
`2 * k - 1 - 4 * √(2 * k * log (2 * k)) ≤ t` (i.e. `t = (1 - o_k(1)) * 2k`). -/
theorem fhv_maximal_t_asymp {t k : ℕ} (hk : 1 ≤ k) (htk : t + 1 ≤ 2 * k)
    (hmax : (k : ℝ) ≤ ((t + 1 : ℕ) : ℝ) / 2 +
      2 * Real.sqrt (((t + 1 : ℕ) : ℝ) * Real.log ((t + 1 : ℕ) : ℝ))) :
    2 * (k : ℝ) - 1 - 4 * Real.sqrt ((2 * (k : ℝ)) * Real.log (2 * (k : ℝ))) ≤ (t : ℝ) := by
  have hle : ((t + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast htk
  have h1le : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos t)
  have hlog_le : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_le_log (by linarith) hle
  have hprod_le : ((t + 1 : ℕ) : ℝ) * Real.log ((t + 1 : ℕ) : ℝ) ≤
      (2 * (k : ℝ)) * Real.log (2 * (k : ℝ)) :=
    mul_le_mul hle hlog_le (Real.log_nonneg h1le) (by positivity)
  have hsqrt_le := Real.sqrt_le_sqrt hprod_le
  push_cast at hsqrt_le hmax; linarith

/-- Partial VC-dimension lower bound `VC(A) ≥ d`: there exists a `d`-element column set `S`
shattered by the rows of `A` with strictly specified `{+1, -1}` entries. -/
def HasPartialVCGe {X Y : Type} (A : PartialSignMatrix X Y) (d : ℕ) : Prop :=
  ∃ S : Finset Y, S.card = d ∧
    ∀ pat : S → Bool, ∃ x : X, ∀ y : S, A x y.1 = PartialSign.ofBool (pat y)

/-- **VC-Dimension Lower Bound on Partial Sign-Rank (`arXiv:2604.01510`, Theorem 26):**
Every partial sign matrix `A` with `HasPartialVCGe A d` satisfies `d ≤ partialSignRank A`. -/
theorem vc_le_partialSignRank {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {A : PartialSignMatrix X Y} {d : ℕ} (hvc : HasPartialVCGe A d) :
    d ≤ partialSignRank A := by
  cases d with
  | zero => exact Nat.zero_le _
  | succ m =>
    by_contra hlt
    have hle : partialSignRank A ≤ m := by omega
    obtain ⟨v, hv⟩ := (hasPartialSignRankLe_iff_linearZ2OriginAvoidance A m).mp
      ((partialSignRank_le_iff A m).mp hle)
    obtain ⟨S, hSc, hshat⟩ := hvc
    let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hSc])).symm
    let g : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun x i =>
      ∑ j : Fin (m + 1), x j * v (e j).1 i
    have hg_cont : ContinuousOn g (CubeBdry (m + 1)) := by
      rw [continuousOn_pi]; intro i
      exact (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).mul continuous_const).continuousOn
    have hg_ant : ∀ x ∈ CubeBdry (m + 1), g (-x) = -g x := fun x _ => by
      funext i; simp [g, Finset.sum_neg_distrib]
    obtain ⟨x, hx, hgx0⟩ := borsuk_ulam_cube_boundary hg_cont hg_ant
    let L : ℝ := ∑ j : Fin (m + 1), |x j|
    have hL_pos : 0 < L := by
      obtain ⟨j₀, hj₀⟩ := hx.2
      exact lt_of_lt_of_le (by linarith : (0 : ℝ) < |x j₀|)
        (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ j₀))
    classical
    let pat : S → Bool := fun y => decide (x (e.symm y) < 0)
    obtain ⟨r, hr⟩ := hshat pat
    let w : SignedCol Y → ℝ := fun p =>
      if h : p.1 ∈ S then
        if p.2 = !(pat ⟨p.1, h⟩) then |x (e.symm ⟨p.1, h⟩)| / L else 0
      else 0
    have hw_cov : IsConvexWeightsOn (rowSimplexPos A r) w := by
      refine ⟨fun p => by dsimp only [w]; split_ifs <;> positivity, fun p hnot => ?_, ?_⟩
      · dsimp only [w]; split_ifs with h1 h2
        · exfalso; apply hnot; rw [mem_rowSimplexPos]
          have hAr := hr ⟨p.1, h1⟩
          cases hpat : pat ⟨p.1, h1⟩
          · rw [hpat] at hAr; exact Or.inl ⟨by simp [h2, hpat], hAr⟩
          · rw [hpat] at hAr; exact Or.inr ⟨by simp [h2, hpat], hAr⟩
        · rfl
        · rfl
      · let img : Finset (SignedCol Y) :=
          Finset.univ.image fun j : Fin (m + 1) => ((e j).1, !(pat (e j)))
        have himg_sub : img ⊆ rowSimplexPos A r := by
          intro p hp; rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
          rw [mem_rowSimplexPos]; have hAr := hr (e j)
          cases hpat : pat (e j)
          · rw [hpat] at hAr; exact Or.inl ⟨by simp, hAr⟩
          · rw [hpat] at hAr; exact Or.inr ⟨by simp, hAr⟩
        rw [← Finset.sum_subset himg_sub (fun p _ hnot => by
          dsimp only [w]; split_ifs with h1 h2
          · exfalso; apply hnot
            exact Finset.mem_image.mpr ⟨e.symm ⟨p.1, h1⟩, Finset.mem_univ _,
              Prod.ext (by simp) (by simp [h2])⟩
          · rfl
          · rfl)]
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => e.injective (Subtype.ext (Prod.mk.inj h).1))]
        have hpt : ∀ j : Fin (m + 1), w ((e j).1, !(pat (e j))) = |x j| / L := fun j => by
          dsimp only [w]
          simp only [(e j).2, ↓reduceDIte, Subtype.eta, ↓reduceIte, Equiv.symm_apply_apply]
        simp_rw [hpt, ← Finset.sum_div]; exact div_self (ne_of_gt hL_pos)
    have hne : (rowSimplexPos A r).Nonempty := by
      refine ⟨((e 0).1, !(pat (e 0))), (mem_rowSimplexPos _ _ _).mpr ?_⟩
      have hAr := hr (e 0); cases hpat : pat (e 0)
      · rw [hpat] at hAr; exact Or.inl ⟨by simp, hAr⟩
      · rw [hpat] at hAr; exact Or.inr ⟨by simp, hAr⟩
    have heval0 : signComplexEval v w = 0 := by
      funext i; dsimp only [signComplexEval, Pi.zero_apply]
      let img : Finset (SignedCol Y) :=
        Finset.univ.image fun j : Fin (m + 1) => ((e j).1, !(pat (e j)))
      rw [← Finset.sum_subset (Finset.subset_univ img) (fun p _ hnot => by
        have hw0 : w p = 0 := by
          dsimp only [w]; split_ifs with h1 h2
          · exfalso; apply hnot
            exact Finset.mem_image.mpr ⟨e.symm ⟨p.1, h1⟩, Finset.mem_univ _,
              Prod.ext (by simp) (by simp [h2])⟩
          · rfl
          · rfl
        rw [hw0, zero_mul])]
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => e.injective (Subtype.ext (Prod.mk.inj h).1))]
      have hpt : ∀ j : Fin (m + 1),
          w ((e j).1, !(pat (e j))) * (if !(pat (e j)) then v (e j).1 i else -v (e j).1 i) =
            (x j * v (e j).1 i) / L := fun j => by
        have hwj : w ((e j).1, !(pat (e j))) = |x j| / L := by
          dsimp only [w]
          simp only [(e j).2, ↓reduceDIte, Subtype.eta, ↓reduceIte, Equiv.symm_apply_apply]
        rw [hwj]
        by_cases hneg : x j < 0
        · have hp : pat (e j) = true := by simp [pat, hneg]
          rw [hp, Bool.not_true, abs_of_neg hneg]; simp; ring
        · have hp : pat (e j) = false := by simp [pat, hneg]
          rw [hp, Bool.not_false, abs_of_nonneg (not_lt.mp hneg)]; simp; ring
      simp_rw [hpt, ← Finset.sum_div]
      have h0 : ∑ j : Fin (m + 1), x j * v (e j).1 i = 0 := congrFun hgx0 i
      rw [h0, zero_div]
    exact hv (rowSimplexPos A r) ⟨r, Or.inl (Finset.Subset.refl _)⟩ hne w hw_cov heval0

/-- **Exact Sharpness Witness (`ghd_3_1_partialSignRank_eq_three`):**
`partialSignRank (GHD 3 1) = 3`, matching the upper bound `2 * 1 + 1 = 3` via the 3
standard-basis columns shattered by `{0, 1}^3`. -/
theorem ghd_3_1_partialSignRank_eq_three : partialSignRank (GHD 3 1) = 3 := by
  apply le_antisymm (ghd_partialSignRank_le (by omega))
  refine vc_le_partialSignRank ?_
  let e0 : Fin 3 → Bool := fun i => decide (i.val = 0)
  let e1 : Fin 3 → Bool := fun i => decide (i.val = 1)
  let e2 : Fin 3 → Bool := fun i => decide (i.val = 2)
  let S : Finset (Fin 3 → Bool) := {e0, e1, e2}
  have hcard : S.card = 3 := by decide
  refine ⟨S, hcard, fun pat => ?_⟩
  let b0 : Bool := pat ⟨e0, by decide⟩
  let b1 : Bool := pat ⟨e1, by decide⟩
  let b2 : Bool := pat ⟨e2, by decide⟩
  let mkX : Bool → Bool → Bool → (Fin 3 → Bool) := fun c0 c1 c2 i =>
    if c0 == c1 && c1 == c2 then c0
    else if i.val = 0 then !c0 else if i.val = 1 then !c1 else !c2
  have hcheck : ∀ (c0 c1 c2 : Bool),
      GHD 3 1 (mkX c0 c1 c2) e0 = PartialSign.ofBool c0 ∧
      GHD 3 1 (mkX c0 c1 c2) e1 = PartialSign.ofBool c1 ∧
      GHD 3 1 (mkX c0 c1 c2) e2 = PartialSign.ofBool c2 := by decide
  refine ⟨mkX b0 b1 b2, fun ⟨y, hy⟩ => ?_⟩
  have hy_cases : y = e0 ∨ y = e1 ∨ y = e2 := by simpa [S] using hy
  rcases hy_cases with rfl | rfl | rfl
  · exact (hcheck b0 b1 b2).1
  · exact (hcheck b0 b1 b2).2.1
  · exact (hcheck b0 b1 b2).2.2

/-- **`1`-vs-`(k + 1)` VC Collapse on `GHD^n_k` (`arXiv:2604.01510`, Section 1):**
Whenever `4 * k < n`, no two columns of `GHD n k` are shattered (`¬HasPartialVCGe (GHD n k) 2`),
even though `partialSignRank (GHD n k) ≥ k + 1`. -/
theorem ghd_vc_le_one_of_four_k_lt_n {n k : ℕ} (h4k : 4 * k < n) :
    ¬HasPartialVCGe (GHD n k) 2 := by
  rintro ⟨S, hSc, hshat⟩
  obtain ⟨y₁, y₂, hyne, rfl⟩ := Finset.card_eq_two.mp hSc
  obtain ⟨xpp, hxpp⟩ := hshat (fun _ => false)
  obtain ⟨xpm, hxpm⟩ := hshat (fun y => decide (y.1 = y₂))
  have h1 := hxpp ⟨y₁, by simp⟩
  have h2 := hxpp ⟨y₂, by simp⟩
  have h3 := hxpm ⟨y₁, by simp⟩
  have h4 := hxpm ⟨y₂, by simp⟩
  have hd1 : hammingDist xpp y₁ ≤ k := by
    simp only [PartialSign.ofBool, Bool.false_eq_true, ↓reduceIte, GHD] at h1
    split_ifs at h1 with ha; exact ha
  have hd2 : hammingDist xpp y₂ ≤ k := by
    simp only [PartialSign.ofBool, Bool.false_eq_true, ↓reduceIte, GHD] at h2
    split_ifs at h2 with ha; exact ha
  have hd3 : hammingDist xpm y₁ ≤ k := by
    simp only [hyne, decide_false, PartialSign.ofBool, Bool.false_eq_true, ↓reduceIte, GHD] at h3
    split_ifs at h3 with ha; exact ha
  have hd4 : n - k ≤ hammingDist xpm y₂ := by
    simp only [decide_true, PartialSign.ofBool, ↓reduceIte, GHD] at h4
    split_ifs at h4 with ha hb; exact hb
  have htri1 : hammingDist y₁ y₂ ≤ hammingDist y₁ xpp + hammingDist xpp y₂ :=
    hammingDist_triangle y₁ xpp y₂
  have htri2 : hammingDist xpm y₂ ≤ hammingDist xpm y₁ + hammingDist y₁ y₂ :=
    hammingDist_triangle xpm y₁ y₂
  rw [hammingDist_comm y₁ xpp] at htri1
  omega

/-! ## Section 2: HHM Large-Margin Halfspaces Exact Sign-Rank (`doi:10.1145/3564246.3585210`) -/

/-- **Large-Margin Halfspace Partial Sign Matrix (`doi:10.1145/3564246.3585210`, Theorem 1.1):**
Discretized halfspaces on the boundary of `[-1, 1]^d` (mesh size `1/N`) with margin `γ > 0`:
outputs `.pos` when `⟨x, y⟩ ≥ γ`, `.neg` when `⟨x, y⟩ ≤ -γ`, and `.star` otherwise. -/
noncomputable def marginHalfspaceMatrix (d N : ℕ) (γ : ℝ) :
    PartialSignMatrix (CubePt d N) (CubePt d N) := by
  classical
  exact fun x y =>
    if OnCubeBdry x ∧ OnCubeBdry y then
      if γ ≤ dotProduct (cubePtToReal x) (cubePtToReal y) then .pos
      else if dotProduct (cubePtToReal x) (cubePtToReal y) ≤ -γ then .neg
      else .star
    else .star

/-- 1D piecewise-linear hat function centered at grid index `k : Fin (2 * N + 1)`. -/
private def gridHat (N : ℕ) (t : ℝ) (k : Fin (2 * N + 1)) : ℝ :=
  max (0 : ℝ) (1 - |(N : ℝ) * (t + 1) - (k.val : ℝ)|)

/-- `gridHat N t k` is continuous in `t`. -/
private theorem continuous_gridHat (N : ℕ) (k : Fin (2 * N + 1)) :
    Continuous (fun t : ℝ => gridHat N t k) := by
  dsimp only [gridHat]
  refine Continuous.sup continuous_const (continuous_const.sub (continuous_abs.comp ?_))
  exact (continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const

/-- Antipodal symmetry of the 1D hat basis: `gridHat N (-t) (2N - k) = gridHat N t k`. -/
private theorem gridHat_antipodal (N : ℕ) (t : ℝ) (k : Fin (2 * N + 1)) :
    gridHat N (-t) ⟨2 * N - k.val, by omega⟩ = gridHat N t k := by
  dsimp only [gridHat]
  have hle : k.val ≤ 2 * N := by omega
  rw [Nat.cast_sub hle]
  have heq : (N : ℝ) * (-t + 1) - (↑(2 * N) - (k.val : ℝ)) =
      -((N : ℝ) * (t + 1) - (k.val : ℝ)) := by push_cast; ring
  rw [heq, abs_neg]

/-- Partition-of-unity property of the 1D hat basis on `[-1, 1]` for `N ≥ 1`. -/
private theorem sum_gridHat_eq_one {N : ℕ} (_hN : 1 ≤ N) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ k : Fin (2 * N + 1), gridHat N t k = 1 := by
  have hlo : -1 ≤ t := (abs_le.mp ht).1
  have hhi : t ≤ 1 := (abs_le.mp ht).2
  set s : ℝ := (N : ℝ) * (t + 1)
  have hs_nn : 0 ≤ s := mul_nonneg (Nat.cast_nonneg N) (by linarith)
  have hs_le : s ≤ (2 * N : ℝ) := by
    have : t + 1 ≤ 2 := by linarith
    dsimp only [s]; nlinarith
  by_cases htop : s = (2 * N : ℝ)
  · rw [Finset.sum_eq_single ⟨2 * N, by omega⟩]
    · dsimp only [gridHat]; rw [show (N : ℝ) * (t + 1) = s from rfl, htop]; push_cast; norm_num
    · intro k _ hne
      have hk_lt : k.val < 2 * N := by
        have h1 : k.val ≤ 2 * N := by omega
        have h2 : k.val ≠ 2 * N := fun hv => hne (Fin.ext hv)
        omega
      have hk_le : (k.val : ℝ) + 1 ≤ (2 * N : ℝ) := by exact_mod_cast hk_lt
      dsimp only [gridHat]; rw [show (N : ℝ) * (t + 1) = s from rfl, htop]
      have hge : 1 ≤ |(2 * (N : ℝ)) - (k.val : ℝ)| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact max_eq_left (by linarith)
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hs_lt : s < (2 * N : ℝ) := lt_of_le_of_ne hs_le htop
    let m : ℕ := Nat.floor s
    have hm_lt : m < 2 * N := (Nat.floor_lt hs_nn).mpr (by exact_mod_cast hs_lt)
    have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs_nn
    have hs_lt_m1 : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
    let k0 : Fin (2 * N + 1) := ⟨m, by omega⟩
    let k1 : Fin (2 * N + 1) := ⟨m + 1, by omega⟩
    have hkne : k0 ≠ k1 := fun h => by
      have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
    have hzero : ∀ k : Fin (2 * N + 1), k ∉ ({k0, k1} : Finset (Fin (2 * N + 1))) →
        gridHat N t k = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hkn0 : k.val ≠ m := fun h => hk.1 (Fin.ext h)
      have hkn1 : k.val ≠ m + 1 := fun h => hk.2 (Fin.ext h)
      dsimp only [gridHat]
      have hge : 1 ≤ |s - (k.val : ℝ)| := by
        rcases lt_or_gt_of_ne hkn0 with hlt | hgt
        · have : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : m + 2 ≤ k.val := by omega
          have : (m : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast this
          rw [abs_of_neg (by linarith)]; linarith
      exact max_eq_left (by linarith)
    rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset (Fin (2 * N + 1))))
      (fun k _ hk => hzero k hk)]
    rw [Finset.sum_pair hkne]
    have hval0 : gridHat N t k0 = 1 - (s - (m : ℝ)) := by
      dsimp only [gridHat, k0]
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    have hval1 : gridHat N t k1 = s - (m : ℝ) := by
      dsimp only [gridHat, k1]; push_cast
      rw [abs_of_neg (by linarith)]
      have : 1 - -((s - ((m : ℝ) + 1))) = s - (m : ℝ) := by ring
      rw [this]; exact max_eq_right (by linarith)
    rw [hval0, hval1]; ring

/-- **HHM Large-Margin Halfspaces Exact Sign-Rank (`doi:10.1145/3564246.3585210`, Theorem 1.1):**
For every dimension `d ≥ 1`, margin `0 < γ < 1`, and grid resolution `N` satisfying
`2 * d / (1 - γ) < N`, the discretized large-margin halfspace partial matrix has exact partial
sign-rank equal to `d`: it cannot be sign-represented in `ℝ^{d - 1}`. -/
theorem hhm_large_margin_halfspaces_exact_signRank {d N : ℕ} {γ : ℝ}
    (hd : 1 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hN : 2 * (d : ℝ) / (1 - γ) < (N : ℝ)) :
    partialSignRank (marginHalfspaceMatrix d N γ) = d := by
  classical
  have hN_pos : 1 ≤ N := by
    have h1 : (0 : ℝ) < 2 * (d : ℝ) / (1 - γ) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have : 0 < 1 - γ := by linarith
      positivity
    have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans h1 hN
    exact_mod_cast (show 0 < N by exact_mod_cast hN0)
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hup : partialSignRank (marginHalfspaceMatrix d N γ) ≤ d := by
    refine (partialSignRank_le_iff _ d).mpr ⟨cubePtToReal, cubePtToReal, fun x y => ?_⟩
    constructor
    · intro hp
      dsimp only [marginHalfspaceMatrix] at hp
      split_ifs at hp with hbd hge
      exact lt_of_lt_of_le hγ0 hge
    · intro hn
      dsimp only [marginHalfspaceMatrix] at hn
      split_ifs at hn with hbd hge hle
      linarith
  apply le_antisymm hup
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  by_contra hlt
  have hle : partialSignRank (marginHalfspaceMatrix (m + 1) N γ) ≤ m := by omega
  obtain ⟨U, V, hUV⟩ := (partialSignRank_le_iff _ m).mp hle
  let w : (Fin (m + 1) → ℝ) → CubePt (m + 1) N → ℝ := fun z y =>
    ∏ i : Fin (m + 1), gridHat N (z i) (y i)
  let g : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun z j =>
    ∑ y : CubePt (m + 1) N, w z y * (V y j - V (negPt y) j)
  have hw_cont : ∀ y : CubePt (m + 1) N, Continuous (fun z => w z y) := fun y =>
    continuous_finsetProd Finset.univ fun i _ =>
      (continuous_gridHat N (y i)).comp (continuous_apply i)
  have hg_cont : ContinuousOn g (CubeBdry (m + 1)) := by
    rw [continuousOn_pi]; intro j
    exact (continuous_finsetSum Finset.univ fun y _ =>
      (hw_cont y).mul continuous_const).continuousOn
  have hw_ant : ∀ z y, w (-z) (negPt y) = w z y := fun z y => by
    dsimp only [w, negPt, Pi.neg_apply]
    refine Finset.prod_congr rfl fun i _ => gridHat_antipodal N (z i) (y i)
  have hneg_inv : ∀ y : CubePt (m + 1) N, negPt (negPt y) = y := fun y => by
    funext i; apply Fin.ext; dsimp only [negPt]; omega
  have hg_ant : ∀ z ∈ CubeBdry (m + 1), g (-z) = -g z := fun z _ => by
    funext j; dsimp only [g, Pi.neg_apply]
    have hbij : (∑ y : CubePt (m + 1) N, w (-z) y * (V y j - V (negPt y) j)) =
        ∑ y : CubePt (m + 1) N,
          w (-z) (negPt y) * (V (negPt y) j - V (negPt (negPt y)) j) :=
      (Equiv.sum_comp ⟨negPt, negPt, hneg_inv, hneg_inv⟩ _).symm
    rw [hbij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hw_ant, hneg_inv]; ring
  obtain ⟨z, hz, hgz0⟩ := borsuk_ulam_cube_boundary hg_cont hg_ant
  have hw_nn : ∀ y, 0 ≤ w z y := fun y =>
    Finset.prod_nonneg fun i _ => le_max_left _ _
  have hw_sum : ∑ y : CubePt (m + 1) N, w z y = 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum (fun (i : Fin (m + 1)) (k : Fin (2 * N + 1)) => gridHat N (z i) k)]
    exact Finset.prod_eq_one fun i _ => sum_gridHat_eq_one hN_pos (hz.1 i)
  have hex_pos : ∃ x₀ : CubePt (m + 1) N, 0 < w z x₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ y : CubePt (m + 1) N, w z y = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (hall y) (hw_nn y)
    linarith
  obtain ⟨x₀, hx₀_pos⟩ := hex_pos
  have hclose : ∀ y : CubePt (m + 1) N, 0 < w z y →
      ∀ i : Fin (m + 1), |z i - cubePtToReal y i| < 1 / (N : ℝ) := by
    intro y hy i
    have hhi : 0 < gridHat N (z i) (y i) := by
      by_contra hle0
      have hz0 : gridHat N (z i) (y i) = 0 := le_antisymm (not_lt.mp hle0) (le_max_left _ _)
      have : w z y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz0
      linarith
    have hlt1 : |(N : ℝ) * (z i + 1) - ((y i).val : ℝ)| < 1 := by
      dsimp only [gridHat] at hhi
      by_contra hge1
      have : max (0 : ℝ) (1 - |(N : ℝ) * (z i + 1) - ((y i).val : ℝ)|) = 0 :=
        max_eq_left (by linarith [not_lt.mp hge1])
      linarith
    have heq : (N : ℝ) * (z i - cubePtToReal y i) = (N : ℝ) * (z i + 1) - ((y i).val : ℝ) := by
      dsimp only [cubePtToReal]; field_simp [ne_of_gt hNr_pos]; ring
    rw [← heq, abs_mul, abs_of_pos hNr_pos] at hlt1
    exact (lt_div_iff₀' hNr_pos).mpr hlt1
  obtain ⟨i₀, hi₀⟩ := hz.2
  have hbdry_coord : ∀ y : CubePt (m + 1) N, 0 < w z y →
      cubePtToReal y i₀ = z i₀ ∧ ((y i₀).val = 0 ∨ (y i₀).val = 2 * N) := by
    intro y hy
    have hhi : 0 < gridHat N (z i₀) (y i₀) := by
      by_contra hle0
      have hz0 : gridHat N (z i₀) (y i₀) = 0 := le_antisymm (not_lt.mp hle0) (le_max_left _ _)
      have : w z y = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hz0
      linarith
    have hlt1 : |(N : ℝ) * (z i₀ + 1) - ((y i₀).val : ℝ)| < 1 := by
      dsimp only [gridHat] at hhi
      by_contra hge1
      have : max (0 : ℝ) (1 - |(N : ℝ) * (z i₀ + 1) - ((y i₀).val : ℝ)|) = 0 :=
        max_eq_left (by linarith [not_lt.mp hge1])
      linarith
    rcases eq_or_eq_neg_of_abs_eq hi₀ with hpos | hneg
    · rw [hpos] at hlt1
      have h2N : (N : ℝ) * (1 + 1) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
      rw [h2N] at hlt1
      have hval : (y i₀).val = 2 * N := by
        have hle2 : (y i₀).val ≤ 2 * N := by omega
        by_contra hne
        have hlt2 : (y i₀).val + 1 ≤ 2 * N := by omega
        have hltR : ((y i₀).val : ℝ) + 1 ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hlt2
        rw [abs_of_nonneg (by linarith)] at hlt1; linarith
      refine ⟨?_, Or.inr hval⟩
      dsimp only [cubePtToReal]; rw [hval, hpos]; push_cast
      rw [mul_div_cancel_right₀ _ (ne_of_gt hNr_pos)]; norm_num
    · rw [hneg] at hlt1
      have hval : (y i₀).val = 0 := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ ((y i₀).val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
        have : (N : ℝ) * (-1 + 1) - ((y i₀).val : ℝ) = -((y i₀).val : ℝ) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)] at hlt1; linarith
      refine ⟨?_, Or.inl hval⟩
      dsimp only [cubePtToReal]; rw [hval, hneg]; simp
  have hx₀_bd : OnCubeBdry x₀ := ⟨i₀, (hbdry_coord x₀ hx₀_pos).2⟩
  have hcube_bd : ∀ y : CubePt (m + 1) N, ∀ i : Fin (m + 1), |cubePtToReal y i| ≤ 1 := fun y i => by
    dsimp only [cubePtToReal]
    have hle : ((y i).val : ℝ) ≤ 2 * (N : ℝ) := by
      have := (y i).isLt; exact_mod_cast (show (y i).val ≤ 2 * N by omega)
    rw [abs_le]; constructor
    · have : 0 ≤ ((y i).val : ℝ) / (N : ℝ) := by positivity
      linarith
    · have : ((y i).val : ℝ) / (N : ℝ) ≤ 2 := (div_le_iff₀ hNr_pos).mpr (by linarith)
      linarith
  have hneg_real : ∀ y : CubePt (m + 1) N, cubePtToReal (negPt y) = -cubePtToReal y := fun y => by
    funext i; dsimp only [cubePtToReal, negPt, Pi.neg_apply]
    have hle : (y i).val ≤ 2 * N := by have := (y i).isLt; omega
    rw [Nat.cast_sub hle]; push_cast; field_simp [ne_of_gt hNr_pos]; ring
  have hterm_pos : ∀ y : CubePt (m + 1) N, 0 < w z y →
      0 < dotProduct (U x₀) (V y) - dotProduct (U x₀) (V (negPt y)) := by
    intro y hy
    have hy_bd : OnCubeBdry y := ⟨i₀, (hbdry_coord y hy).2⟩
    have hny_bd : OnCubeBdry (negPt y) := ⟨i₀, by
      dsimp only [negPt]
      rcases (hbdry_coord y hy).2 with h0 | h2
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)⟩
    have hdot_ge : γ ≤ dotProduct (cubePtToReal x₀) (cubePtToReal y) := by
      have hpt_ge : ∀ i : Fin (m + 1),
          cubePtToReal x₀ i * cubePtToReal y i ≥
            (cubePtToReal x₀ i) ^ 2 - 2 / (N : ℝ) := fun i => by
        have hdiff : |cubePtToReal y i - cubePtToReal x₀ i| ≤ 2 / (N : ℝ) := by
          have h1 := hclose x₀ hx₀_pos i
          have h2 := hclose y hy i
          have htri : |cubePtToReal y i - cubePtToReal x₀ i| ≤
              |z i - cubePtToReal x₀ i| + |z i - cubePtToReal y i| := by
            have : cubePtToReal y i - cubePtToReal x₀ i =
                (z i - cubePtToReal x₀ i) - (z i - cubePtToReal y i) := by ring
            rw [this]; exact abs_sub _ _
          have h2N : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
          linarith
        have hax : |cubePtToReal x₀ i| ≤ 1 := hcube_bd x₀ i
        have hprod : |cubePtToReal x₀ i * (cubePtToReal y i - cubePtToReal x₀ i)| ≤ 2 / (N : ℝ) := by
          rw [abs_mul]
          calc |cubePtToReal x₀ i| * |cubePtToReal y i - cubePtToReal x₀ i|
              ≤ 1 * (2 / (N : ℝ)) := mul_le_mul hax hdiff (abs_nonneg _) zero_le_one
            _ = 2 / (N : ℝ) := one_mul _
        have hlo := (abs_le.mp hprod).1
        linarith [show cubePtToReal x₀ i * cubePtToReal y i =
          (cubePtToReal x₀ i) ^ 2 + cubePtToReal x₀ i * (cubePtToReal y i - cubePtToReal x₀ i) by ring]
      have hsq_ge : 1 ≤ ∑ i : Fin (m + 1), (cubePtToReal x₀ i) ^ 2 := by
        have hi0_sq : (cubePtToReal x₀ i₀) ^ 2 = 1 := by
          rw [(hbdry_coord x₀ hx₀_pos).1, ← sq_abs, hi₀]; norm_num
        calc (1 : ℝ) = (cubePtToReal x₀ i₀) ^ 2 := hi0_sq.symm
          _ ≤ ∑ i : Fin (m + 1), (cubePtToReal x₀ i) ^ 2 :=
              Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      have hsum_ge : (∑ i : Fin (m + 1), (cubePtToReal x₀ i) ^ 2) -
          2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤
          dotProduct (cubePtToReal x₀) (cubePtToReal y) := by
        dsimp only [dotProduct]
        calc (∑ i : Fin (m + 1), (cubePtToReal x₀ i) ^ 2) - 2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ)
            = ∑ i : Fin (m + 1), ((cubePtToReal x₀ i) ^ 2 - 2 / (N : ℝ)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]; ring
          _ ≤ ∑ i : Fin (m + 1), cubePtToReal x₀ i * cubePtToReal y i :=
              Finset.sum_le_sum fun i _ => hpt_ge i
      have hgap : 2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ) < 1 - γ := by
        have h1 : 2 * ((m + 1 : ℕ) : ℝ) < (N : ℝ) * (1 - γ) :=
          (div_lt_iff₀ (by linarith : 0 < 1 - γ)).mp hN
        exact (div_lt_iff₀ hNr_pos).mpr (by linarith)
      linarith
    have hpos_m : marginHalfspaceMatrix (m + 1) N γ x₀ y = .pos := by
      simp only [marginHalfspaceMatrix, hx₀_bd, hy_bd, and_self, ↓reduceIte, hdot_ge]
    have hneg_m : marginHalfspaceMatrix (m + 1) N γ x₀ (negPt y) = .neg := by
      have hdot_le : dotProduct (cubePtToReal x₀) (cubePtToReal (negPt y)) ≤ -γ := by
        rw [hneg_real, dotProduct_neg]; linarith
      have hnot_ge : ¬ (γ ≤ dotProduct (cubePtToReal x₀) (cubePtToReal (negPt y))) := by linarith
      simp only [marginHalfspaceMatrix, hx₀_bd, hny_bd, and_self, ↓reduceIte, hnot_ge, hdot_le]
    have h1 : 0 < dotProduct (U x₀) (V y) := (hUV x₀ y).1 hpos_m
    have h2 : dotProduct (U x₀) (V (negPt y)) < 0 := (hUV x₀ (negPt y)).2 hneg_m
    linarith
  have hzero_dot : dotProduct (U x₀) (g z) = 0 := by rw [hgz0, dotProduct_zero]
  have hdot_expand : dotProduct (U x₀) (g z) =
      ∑ y : CubePt (m + 1) N, w z y * (dotProduct (U x₀) (V y) - dotProduct (U x₀) (V (negPt y))) := by
    dsimp only [dotProduct, g]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hpos_sum : 0 < ∑ y : CubePt (m + 1) N,
      w z y * (dotProduct (U x₀) (V y) - dotProduct (U x₀) (V (negPt y))) := by
    refine Finset.sum_pos' (fun y _ => ?_) ⟨x₀, Finset.mem_univ x₀,
      mul_pos hx₀_pos (hterm_pos x₀ hx₀_pos)⟩
    rcases lt_or_eq_of_le (hw_nn y) with hy_pos | hy_zero
    · exact le_of_lt (mul_pos hy_pos (hterm_pos y hy_pos))
    · rw [← hy_zero, zero_mul]
  linarith

/-! ## Section 3: Forster Spectral Collapse vs. Borsuk–Ulam Padding Immunity -/

/-- All-`+1` `L × L` padded block extension of a sign matrix `M : Matrix X Y ℝ`. -/
def paddedSignMatrix {X Y : Type} (M : Matrix X Y ℝ) (L : ℕ) :
    Matrix (X ⊕ Fin L) (Y ⊕ Fin L) ℝ
  | .inl x, .inl y => M x y
  | _, _ => 1

/-- Padding a sign matrix with `+1`s preserves `IsSignMatrix`. -/
theorem isSignMatrix_paddedSignMatrix {X Y : Type} {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (L : ℕ) : IsSignMatrix (paddedSignMatrix M L) := by
  rintro (x | i) (y | j)
  · exact hM x y
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Any spectral operator-norm upper bound `S_op` for `paddedSignMatrix M L` satisfies
`L ≤ S_op` (witnessed by the indicator vectors on the `L × L` all-`+1` block). -/
theorem paddedSignMatrix_opNorm_ge {X Y : Type} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {L : ℕ} (hL : 0 < L) {S_op : ℝ}
    (hop : HasOpNormLe (paddedSignMatrix M L) S_op) :
    (L : ℝ) ≤ S_op := by
  let u : X ⊕ Fin L → ℝ := fun a => match a with | .inl _ => 0 | .inr _ => 1
  let v : Y ⊕ Fin L → ℝ := fun b => match b with | .inl _ => 0 | .inr _ => 1
  have h1 := hop u v
  have hquad : dotProduct u (paddedSignMatrix M L *ᵥ v) = (L : ℝ) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, u, v, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, paddedSignMatrix, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
    ring
  have hu : dotProduct u u = (L : ℝ) := by
    simp [dotProduct, Fintype.sum_sum_type, u]
  have hv : dotProduct v v = (L : ℝ) := by
    simp [dotProduct, Fintype.sum_sum_type, v]
  rw [hquad, hu, hv, abs_of_nonneg (sq_nonneg _), mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg L)] at h1
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  nlinarith

/-- **Forster Spectral Collapse vs. Padding Immunity (`forster_padded_collapse_vs_borsuk_ulam`):**
For any sign matrix `M` on finite `X × Y` and padding block size `L > max |X| |Y|`:
1. Every valid operator-norm bound `S_op` for `paddedSignMatrix M L` makes Forster's ratio
   `√(|X ⊕ Fin L| · |Y ⊕ Fin L|) / S_op < 2` (completely trivial!).
2. Simultaneously, `signRank M ≤ signRank (paddedSignMatrix M L)`, so topological/Borsuk–Ulam
   lower bounds on `M` are 100% immune to all-`+1` padding. -/
theorem forster_padded_collapse_vs_borsuk_ulam {X Y : Type} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) {L : ℕ}
    (hLX : Fintype.card X < L) (hLY : Fintype.card Y < L)
    {S_op : ℝ} (hop : HasOpNormLe (paddedSignMatrix M L) S_op) :
    Real.sqrt ((Fintype.card (X ⊕ Fin L) : ℝ) * (Fintype.card (Y ⊕ Fin L) : ℝ)) / S_op < 2 ∧
      signRank M ≤ signRank (paddedSignMatrix M L) := by
  have hL : 0 < L := by omega
  have hS_ge : (L : ℝ) ≤ S_op := paddedSignMatrix_opNorm_ge hL hop
  have hS_pos : 0 < S_op := lt_of_lt_of_le (by exact_mod_cast hL) hS_ge
  have hforster :
      Real.sqrt ((Fintype.card (X ⊕ Fin L) : ℝ) * (Fintype.card (Y ⊕ Fin L) : ℝ)) / S_op < 2 := by
    rw [div_lt_iff₀ hS_pos]
    have hX : (Fintype.card (X ⊕ Fin L) : ℝ) < 2 * (L : ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; push_cast
      have : (Fintype.card X : ℝ) < (L : ℝ) := by exact_mod_cast hLX
      linarith
    have hY : (Fintype.card (Y ⊕ Fin L) : ℝ) < 2 * (L : ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; push_cast
      have : (Fintype.card Y : ℝ) < (L : ℝ) := by exact_mod_cast hLY
      linarith
    have hprod : (Fintype.card (X ⊕ Fin L) : ℝ) * (Fintype.card (Y ⊕ Fin L) : ℝ) <
        (2 * (L : ℝ)) ^ 2 := by
      have hX_nn : (0 : ℝ) ≤ (Fintype.card (X ⊕ Fin L) : ℝ) := Nat.cast_nonneg _
      have hY_nn : (0 : ℝ) ≤ (Fintype.card (Y ⊕ Fin L) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsq : Real.sqrt ((Fintype.card (X ⊕ Fin L) : ℝ) * (Fintype.card (Y ⊕ Fin L) : ℝ)) <
        2 * (L : ℝ) := by
      calc Real.sqrt ((Fintype.card (X ⊕ Fin L) : ℝ) * (Fintype.card (Y ⊕ Fin L) : ℝ))
          < Real.sqrt ((2 * (L : ℝ)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hprod
        _ = 2 * (L : ℝ) := Real.sqrt_sq (by positivity)
    linarith
  have hsr : signRank M ≤ signRank (paddedSignMatrix M L) := by
    have hsub := signRank_submatrix_le (M := paddedSignMatrix M L)
      (isSignMatrix_paddedSignMatrix hM L) (Sum.inl : X → X ⊕ Fin L) (Sum.inl : Y → Y ⊕ Fin L)
    have hsub_eq : (paddedSignMatrix M L).submatrix Sum.inl Sum.inl = M := by ext x y; rfl
    rwa [hsub_eq] at hsub
  exact ⟨hforster, hsr⟩

/-! ## Section 4: Hadamard Intersection-Poset Height Obstruction (`arXiv:2604.01510`, Thm 32) -/

/-- Bitwise XOR on `{0, 1}^n`. -/
def xorVec {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool := fun i => xor (a i) (b i)

/-- Bitwise XOR is self-inverse on the left. -/
theorem xorVec_left_involutive {n : ℕ} (g a : Fin n → Bool) : xorVec g (xorVec g a) = a := by
  funext i; dsimp only [xorVec]; cases g i <;> cases a i <;> rfl

/-- Bitwise XOR is associative. -/
theorem xorVec_assoc {n : ℕ} (a b c : Fin n → Bool) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext i; dsimp only [xorVec]; cases a i <;> cases b i <;> cases c i <;> rfl

/-- Bitwise XOR is commutative. -/
theorem xorVec_comm {n : ℕ} (a b : Fin n → Bool) : xorVec a b = xorVec b a := by
  funext i; dsimp only [xorVec]; cases a i <;> cases b i <;> rfl

/-- `ipBool n` vanishes when its first argument is the all-`false` vector. -/
theorem ipBool_zero_left {n : ℕ} (y : Fin n → Bool) :
    ipBool n (fun _ => false) y = false := by
  dsimp only [ipBool]
  suffices h : ∀ l : List (Fin n),
      l.foldl (fun acc i => xor acc (false && y i)) false = false from h (List.finRange n)
  intro l; induction l with
  | nil => rfl
  | cons i t ih => simp

/-- `ipBool n` is `𝔽₂`-linear in its first argument. -/
theorem ipBool_xorVec_left {n : ℕ} (a b y : Fin n → Bool) :
    ipBool n (xorVec a b) y = xor (ipBool n a y) (ipBool n b y) := by
  dsimp only [ipBool, xorVec]
  suffices h : ∀ (l : List (Fin n)) (c1 c2 : Bool),
      l.foldl (fun acc i => xor acc (xor (a i) (b i) && y i)) (xor c1 c2) =
        xor (l.foldl (fun acc i => xor acc (a i && y i)) c1)
            (l.foldl (fun acc i => xor acc (b i && y i)) c2) by
    exact h (List.finRange n) false false
  intro l
  induction l with
  | nil => intro c1 c2; rfl
  | cons i t ih =>
    intro c1 c2; simp only [List.foldl_cons]
    rw [show xor (xor c1 c2) (xor (a i) (b i) && y i) =
          xor (xor c1 (a i && y i)) (xor c2 (b i && y i)) by
            cases c1 <;> cases c2 <;> cases a i <;> cases b i <;> cases y i <;> rfl]
    exact ih _ _

/-- An `𝔽₂`-linear subspace of `{0, 1}^n` (nonempty subset containing `0` and closed under XOR). -/
def IsXorSubspace {n : ℕ} (V : Finset (Fin n → Bool)) : Prop :=
  (fun _ => false) ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, xorVec a b ∈ V

/-- Proper inclusion of `𝔽₂`-subspaces strictly doubles cardinality (`2 * |V₁| ≤ |V₂|`). -/
theorem xorSubspace_card_double {n : ℕ} {V₁ V₂ : Finset (Fin n → Bool)}
    (h1 : IsXorSubspace V₁) (h2 : IsXorSubspace V₂) (hss : V₁ ⊂ V₂) :
    2 * V₁.card ≤ V₂.card := by
  obtain ⟨g, hg2, hg1⟩ := Finset.exists_of_ssubset hss
  let coset : Finset (Fin n → Bool) := V₁.image (xorVec g)
  have hsub : coset ⊆ V₂ := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact h2.2 g hg2 a (hss.1 ha)
  have hdisj : Disjoint V₁ coset := by
    rw [Finset.disjoint_left]; intro x hx1 hxc
    rcases Finset.mem_image.mp hxc with ⟨a, ha, rfl⟩
    have hg_eq : g = xorVec (xorVec g a) a := by
      rw [xorVec_assoc, show xorVec a a = fun _ => false from by
        funext i; dsimp only [xorVec]; cases a i <;> rfl]
      funext i; dsimp only [xorVec]; cases g i <;> rfl
    exact hg1 (hg_eq ▸ h1.2 _ hx1 a ha)
  have hcard_coset : coset.card = V₁.card :=
    Finset.card_image_of_injective V₁ fun a b hab => by
      have := congrArg (xorVec g) hab; simpa [xorVec_left_involutive] using this
  have hunion := Finset.card_le_card (Finset.union_subset hss.1 hsub)
  rw [Finset.card_union_of_disjoint hdisj, hcard_coset] at hunion
  omega

/-- Row-sign fiber of `hadamardMatrix n` at signed column `(y, b)`: rows where
`hadamardMatrix n x y = if b then -1 else 1` (i.e. `ipBool n x y = b`). -/
def hadamardFiber (n : ℕ) (p : (Fin n → Bool) × Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ipBool n x p.1 = p.2

/-- Intersection of a finite family of Hadamard row-sign fibers (an affine subspace of `𝔽₂^n`). -/
def hadamardFiberInter (n : ℕ) (F : Finset ((Fin n → Bool) × Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ p ∈ F, x ∈ hadamardFiber n p

/-- **Hadamard Intersection-Poset Height Obstruction (`arXiv:2604.01510`, Lemma 31 / Thm 32):**
Every strict inclusion chain `I_0 ⊊ I_1 ⊊ ... ⊊ I_m` of nonempty intersections of Hadamard
row-sign fibers has `m ≤ n` (chain length `≤ n + 1`), exponentially below Forster's lower bound
`2 ^ (n / 2) ≤ signRank (hadamardMatrix n)`. -/
theorem hadamard_poset_height_le {n m : ℕ}
    (F : Fin (m + 1) → Finset ((Fin n → Bool) × Bool))
    (hne : (hadamardFiberInter n (F 0)).Nonempty)
    (hchain : ∀ j : Fin m,
      hadamardFiberInter n (F j.castSucc) ⊂ hadamardFiberInter n (F j.succ)) :
    m ≤ n ∧ 2 ^ (n / 2) ≤ signRank (hadamardMatrix n) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hmono : ∀ j₁ j₂ : Fin (m + 1), j₁ ≤ j₂ →
      hadamardFiberInter n (F j₁) ⊆ hadamardFiberInter n (F j₂) := by
    intro j₁ j₂ hle
    obtain ⟨d, hd⟩ : ∃ d, j₂.val = j₁.val + d := ⟨j₂.val - j₁.val, by omega⟩
    induction d generalizing j₂ with
    | zero =>
      have : j₁ = j₂ := Fin.ext (by omega)
      subst this; exact Finset.Subset.refl _
    | succ d ih =>
      let jprev : Fin (m + 1) := ⟨j₁.val + d, by omega⟩
      have hjprev_val : jprev.val = j₁.val + d := rfl
      have h1 : hadamardFiberInter n (F j₁) ⊆ hadamardFiberInter n (F jprev) :=
        ih jprev (Fin.le_def.mpr (by omega)) hjprev_val
      have hstep : hadamardFiberInter n (F jprev) ⊂ hadamardFiberInter n (F j₂) := by
        have hlt : jprev.val < m := by omega
        have h := hchain ⟨jprev.val, hlt⟩
        have heq1 : (⟨jprev.val, hlt⟩ : Fin m).castSucc = jprev := Fin.ext rfl
        have heq2 : (⟨jprev.val, hlt⟩ : Fin m).succ = j₂ :=
          Fin.ext (by simp only [Fin.val_succ, hjprev_val]; omega)
        rwa [heq1, heq2] at h
      exact Finset.Subset.trans h1 hstep.1
  let V : Fin (m + 1) → Finset (Fin n → Bool) := fun j =>
    (hadamardFiberInter n (F j)).image (xorVec x₀)
  have hV_sub : ∀ j : Fin (m + 1), IsXorSubspace (V j) := by
    intro j
    have hx₀_j : x₀ ∈ hadamardFiberInter n (F j) := hmono 0 j (Fin.zero_le j) hx₀
    have hx₀_f : ∀ p ∈ F j, ipBool n x₀ p.1 = p.2 := fun p hp =>
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hx₀_j).2 p hp)).2
    have hV_iff : ∀ v : Fin n → Bool, v ∈ V j ↔ ∀ p ∈ F j, ipBool n v p.1 = false := fun v => by
      dsimp only [V]
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩ p hp
        have hxp : ipBool n x p.1 = p.2 :=
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).2 p hp)).2
        rw [ipBool_xorVec_left, hx₀_f p hp, hxp]; cases p.2 <;> rfl
      · intro hv
        refine ⟨xorVec x₀ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, xorVec_left_involutive x₀ v⟩
        rw [ipBool_xorVec_left, hx₀_f p hp, hv p hp]; cases p.2 <;> rfl
    refine ⟨(hV_iff _).mpr (fun p _ => ipBool_zero_left p.1),
      fun a ha b hb => (hV_iff _).mpr fun p hp => ?_⟩
    rw [ipBool_xorVec_left, (hV_iff a).mp ha p hp, (hV_iff b).mp hb p hp]; rfl
  have hV_chain : ∀ j : Fin m, V j.castSucc ⊂ V j.succ := fun j => by
    have hinj : Function.Injective (xorVec x₀) := fun a b h => by
      have := congrArg (xorVec x₀) h; simpa [xorVec_left_involutive] using this
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.image_subset_image (hchain j).1, fun heq => (hchain j).2 ?_⟩
    intro x hx
    have hmem : xorVec x₀ x ∈ V j.castSucc := heq ▸ Finset.mem_image_of_mem _ hx
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    exact hinj hyx ▸ hy
  have hpow : ∀ k : ℕ, (hk : k ≤ m) → 2 ^ k ≤ (V ⟨k, by omega⟩).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0mem : (fun _ => false) ∈ V ⟨0, by omega⟩ := (hV_sub ⟨0, by omega⟩).1
      exact Finset.one_le_card.mpr ⟨_, h0mem⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hss := hV_chain ⟨k, by omega⟩
      have hstep := xorSubspace_card_double (hV_sub ⟨k, by omega⟩) (hV_sub ⟨k + 1, by omega⟩) hss
      rw [pow_succ']; omega
  have hbound : 2 ^ m ≤ 2 ^ n := by
    calc 2 ^ m ≤ (V ⟨m, by omega⟩).card := hpow m (le_refl m)
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_bool]
  have hm_le : m ≤ n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hbound
  exact ⟨hm_le, (hadamard_ip_signRank_lb n).2⟩

/-! ## Section 5: `UPP^{cc}`, `THR ∘ Rect_s`, & Depth-2 `MAJ ∘ LTF` Lower Bounds -/

/-- A total Boolean function `F : X → Y → Bool` completes a partial sign matrix `A` if every
specified entry `.pos` (resp. `.neg`) of `A` maps to `false` (`sgn = +1`) (resp. `true`,
`sgn = -1`). -/
def CompletesPartial {X Y : Type} (A : PartialSignMatrix X Y) (F : X → Y → Bool) : Prop :=
  ∀ x y, (A x y = .pos → F x y = false) ∧ (A x y = .neg → F x y = true)

/-- Any total completion `F` of a partial sign matrix `A` has `signRank (sgnMatrix F) ≥ partialSignRank A`. -/
theorem completion_signRank_ge_partialSignRank {X Y : Type} [Fintype X] [Fintype Y]
    {A : PartialSignMatrix X Y} {F : X → Y → Bool} (hF : CompletesPartial A F) :
    partialSignRank A ≤ signRank (sgnMatrix F) := by
  refine (partialSignRank_le_iff A (signRank (sgnMatrix F))).mpr ?_
  obtain ⟨u, v, huv⟩ := signRank_spec (isSignMatrix_sgnMatrix F)
  refine ⟨u, v, fun x y => ⟨fun hp => ?_, fun hn => ?_⟩⟩
  · have h1 := huv x y
    rw [sgnMatrix, (hF x y).1 hp] at h1
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul] at h1
    exact h1
  · have h1 := huv x y
    rw [sgnMatrix, (hF x y).2 hn] at h1
    simp only [sgn, ↓reduceIte] at h1
    linarith

/-- **`UPP^{cc}` Lower Bound for `GHD^n_k` Completions (`ghd_completion_upp_lb`):**
For `2 * k < n`, any private-coin `UPP^{cc}` protocol computing any total completion of `GHD n k`
satisfies `k + 1 ≤ 2 ^ P.cost`. -/
theorem ghd_completion_upp_lb {n k : ℕ} (hkn : 2 * k < n)
    {F : (Fin n → Bool) → (Fin n → Bool) → Bool} (hF : CompletesPartial (GHD n k) F)
    (P : PrivRandProtocol (Fin n → Bool) (Fin n → Bool) Bool) (hP : PrivComputesPP P F) :
    k + 1 ≤ 2 ^ P.cost := by
  calc k + 1 ≤ partialSignRank (GHD n k) := (ghd_partialSignRank_two_sided hkn).2.1
    _ ≤ signRank (sgnMatrix F) := completion_signRank_ge_partialSignRank hF
    _ ≤ 2 ^ P.cost := paturi_simon_signRank_le_two_pow_upp F P hP

/-- **`UPP^{cc}` Lower Bound for HHM Large-Margin Halfspace Completions:**
For `d ≥ 1`, `0 < γ < 1`, and `2 * d / (1 - γ) < N`, any `UPP^{cc}` protocol computing any total
completion of `marginHalfspaceMatrix d N γ` satisfies `d ≤ 2 ^ P.cost`. -/
theorem marginHalfspace_completion_upp_lb {d N : ℕ} {γ : ℝ}
    (hd : 1 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hN : 2 * (d : ℝ) / (1 - γ) < (N : ℝ))
    {F : CubePt d N → CubePt d N → Bool}
    (hF : CompletesPartial (marginHalfspaceMatrix d N γ) F)
    (P : PrivRandProtocol (CubePt d N) (CubePt d N) Bool) (hP : PrivComputesPP P F) :
    d ≤ 2 ^ P.cost := by
  calc d = partialSignRank (marginHalfspaceMatrix d N γ) :=
        (hhm_large_margin_halfspaces_exact_signRank hd hγ0 hγ1 hN).symm
    _ ≤ signRank (sgnMatrix F) := completion_signRank_ge_partialSignRank hF
    _ ≤ 2 ^ P.cost := paturi_simon_signRank_le_two_pow_upp F P hP

/-- **Unbounded-Weight `THR ∘ Rect_s` Lower Bound for `GHD^n_k` Completions:**
Any `ThrOfRects` of `s` rectangles computing any total completion of `GHD n k` satisfies `k ≤ s`. -/
theorem ghd_completion_thrOfRects_lb {n k s : ℕ} (hkn : 2 * k < n)
    {F : (Fin n → Bool) → (Fin n → Bool) → Bool} (hF : CompletesPartial (GHD n k) F)
    (C : ThrOfRects (Fin n → Bool) (Fin n → Bool) s) (hC : C.Computes F) :
    k ≤ s := by
  have h1 := (ghd_partialSignRank_two_sided hkn).2.1
  have h2 := completion_signRank_ge_partialSignRank hF
  have h3 := thrOfRects_signRank_le C F hC
  omega

/-- **Unbounded-Weight `THR ∘ Rect_s` Lower Bound for HHM Large-Margin Halfspaces:**
Any `ThrOfRects` of `s` rectangles computing any total completion of `marginHalfspaceMatrix d N γ`
satisfies `d ≤ s + 1`. -/
theorem marginHalfspace_completion_thrOfRects_lb {d N s : ℕ} {γ : ℝ}
    (hd : 1 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hN : 2 * (d : ℝ) / (1 - γ) < (N : ℝ))
    {F : CubePt d N → CubePt d N → Bool}
    (hF : CompletesPartial (marginHalfspaceMatrix d N γ) F)
    (C : ThrOfRects (CubePt d N) (CubePt d N) s) (hC : C.Computes F) :
    d ≤ s + 1 := by
  have h1 := hhm_large_margin_halfspaces_exact_signRank hd hγ0 hγ1 hN
  have h2 := completion_signRank_ge_partialSignRank hF
  have h3 := thrOfRects_signRank_le C F hC
  omega

/-- Left-half weighted sum of an `LTFGate (2 * n)` on `x : Fin n → Bool`. -/
private def ltfLeftSum {n : ℕ} (g : LTFGate (2 * n)) (x : Fin n → Bool) : Int :=
  intSum (List.finRange n) (fun i => if x i then g.weights ⟨i.val, by omega⟩ else 0)

/-- Right-half weighted sum of an `LTFGate (2 * n)` on `y : Fin n → Bool`. -/
private def ltfRightSum {n : ℕ} (g : LTFGate (2 * n)) (y : Fin n → Bool) : Int :=
  intSum (List.finRange n) (fun j => if y j then g.weights ⟨n + j.val, by omega⟩ else 0)

/-- Concatenation of two `Fin n → Bool` vectors as a `2 * n`-bit `Word`. -/
def pairWord {n : ℕ} (x y : Fin n → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y

/-- Helper bounding `|intSum l f| ≤ natSum l (fun a => (f a).natAbs)`. -/
private theorem intSum_abs_le_natSum {α : Type} (l : List α) (f : α → Int) :
    -(natSum l (fun a => (f a).natAbs) : Int) ≤ intSum l f ∧
      intSum l f ≤ (natSum l (fun a => (f a).natAbs) : Int) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons,
      PNP.ThresholdAndNaturalProofsFrontier.natSum_cons, Int.natCast_add]
    have h1 : -((f a).natAbs : Int) ≤ f a := by cases f a <;> omega
    have h2 : f a ≤ ((f a).natAbs : Int) := Int.le_natAbs
    omega

/-- Left-half weighted sum of an `LTFGate (2 * n)` lies in `[-g.weightSum, g.weightSum]`. -/
private theorem ltfLeftSum_bounds {n : ℕ} (g : LTFGate (2 * n)) (x : Fin n → Bool) :
    -(g.weightSum : Int) ≤ ltfLeftSum g x ∧ ltfLeftSum g x ≤ (g.weightSum : Int) := by
  have h1 := intSum_abs_le_natSum (List.finRange n)
    (fun i => if x i then g.weights ⟨i.val, by omega⟩ else 0)
  have hle : natSum (List.finRange n)
      (fun i => (if x i then g.weights ⟨i.val, by omega⟩ else 0).natAbs) ≤ g.weightSum := by
    dsimp only [LTFGate.weightSum]
    have hsplit : natSum (List.finRange (2 * n)) (fun i => (g.weights i).natAbs) =
        natSum (List.finRange n) (fun i => (g.weights ⟨i.val, by omega⟩).natAbs) +
          natSum (List.finRange n) (fun j => (g.weights ⟨n + j.val, by omega⟩).natAbs) := by
      have hcast := PNP.ThresholdAndNaturalProofsFrontier.finRange_add_intSum n n
        (fun i : Fin (n + n) => ((g.weights ⟨i.val, by omega⟩).natAbs : Int))
      have hL : intSum (List.finRange (2 * n)) (fun i => ((g.weights i).natAbs : Int)) =
          intSum (List.finRange (n + n))
            (fun i => ((g.weights ⟨i.val, by omega⟩).natAbs : Int)) := by
        rw [PNP.ThresholdAndNaturalProofsFrontier.finRange_intSum_eq_range,
          PNP.ThresholdAndNaturalProofsFrontier.finRange_intSum_eq_range,
          congrArg List.range (show 2 * n = n + n by omega)]
        exact PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun k _ => by
          by_cases hk : k < n + n
          · have hk2 : k < 2 * n := by omega
            simp only [hk, hk2, ↓reduceDIte]
          · have hk2 : ¬ k < 2 * n := by omega
            simp only [hk, hk2, ↓reduceDIte]
      have hsum_eq := hL.trans hcast
      rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_natCast,
        PNP.ThresholdAndNaturalProofsFrontier.intSum_natCast,
        PNP.ThresholdAndNaturalProofsFrontier.intSum_natCast] at hsum_eq
      exact Int.ofNat.inj (by simpa [Int.natCast_add] using hsum_eq)
    have hmono := PNP.ThresholdAndNaturalProofsFrontier.natSum_le_natSum
      (l := List.finRange n) (f := fun i => (if x i then g.weights ⟨i.val, by omega⟩ else 0).natAbs)
      (g := fun i => (g.weights ⟨i.val, by omega⟩).natAbs)
      (fun i _ => by cases x i <;> simp)
    omega
  dsimp only [ltfLeftSum]
  omega

/-- `g.weightedSum (wordAssignment (pairWord x y))` splits additively into `ltfLeftSum + ltfRightSum`. -/
private theorem ltfWeightedSum_pairWord {n : ℕ} (g : LTFGate (2 * n)) (x y : Fin n → Bool) :
    g.weightedSum (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y)) =
      ltfLeftSum g x + ltfRightSum g y := by
  dsimp only [LTFGate.weightedSum, ltfLeftSum, ltfRightSum]
  have hL : intSum (List.finRange (2 * n))
      (fun i => if PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y) i
        then g.weights i else 0) =
      intSum (List.finRange (n + n))
        (fun i => if PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y)
          ⟨i.val, by omega⟩ then g.weights ⟨i.val, by omega⟩ else 0) := by
    rw [PNP.ThresholdAndNaturalProofsFrontier.finRange_intSum_eq_range,
      PNP.ThresholdAndNaturalProofsFrontier.finRange_intSum_eq_range,
      congrArg List.range (show 2 * n = n + n by omega)]
    exact PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun k _ => by
      by_cases hk : k < n + n
      · have hk2 : k < 2 * n := by omega
        simp only [hk, hk2, ↓reduceDIte]
      · have hk2 : ¬ k < 2 * n := by omega
        simp only [hk, hk2, ↓reduceDIte]
  rw [hL, PNP.ThresholdAndNaturalProofsFrontier.finRange_add_intSum]
  have hlook : ∀ (k : ℕ) (hk : k < 2 * n),
      PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y) ⟨k, hk⟩ =
        if hkn : k < n then x ⟨k, hkn⟩ else y ⟨k - n, by omega⟩ := fun k hk => by
    dsimp only [PNP.ConstructiveKarpLipton.wordAssignment, pairWord, PNP.OracleCircuit.lookup]
    have htot : k < (List.ofFn x ++ List.ofFn y).length := by simp; omega
    rw [List.getElem?_eq_getElem htot, Option.getD_some]
    by_cases hkn : k < n
    · have hlen : k < (List.ofFn x).length := by simp [hkn]
      simp only [hkn, ↓reduceDIte]
      rw [List.getElem_append_left hlen, List.getElem_ofFn]
    · have hlen : (List.ofFn x).length ≤ k := by simp; omega
      simp only [hkn, ↓reduceDIte]
      rw [List.getElem_append_right hlen]
      simp only [List.length_ofFn, List.getElem_ofFn]
  congr 1
  · refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun i _ => ?_
    rw [hlook i.val (by omega)]; simp [i.isLt]
  · refine PNP.ThresholdAndNaturalProofsFrontier.intSum_congr fun j _ => ?_
    rw [hlook (n + j.val) (by omega)]
    have hnot : ¬ (n + j.val < n) := by omega
    simp [hnot]

/-- **Depth-2 `MAJ ∘ LTF` Sign-Rank Upper Bound (`depth2MAJLTF_signRank_le`):**
Any `Depth2MAJLTFCircuit (2 * n)` (`PNP.ThresholdAndNaturalProofsFrontier`) of `s = C.gates.length`
gates and max weight sum `≤ W` computing `F : (Fin n → Bool) → (Fin n → Bool) → Bool` on
`pairWord x y` compiles via prefix-sum slicing into a `ThrOfRects` of `s * (2 * W + 1)` rectangles,
yielding `signRank (sgnMatrix F) ≤ s * (2 * W + 1) + 1`. -/
theorem depth2MAJLTF_signRank_le {n W : ℕ} (C : Depth2MAJLTFCircuit (2 * n))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    {F : (Fin n → Bool) → (Fin n → Bool) → Bool}
    (hcomp : ∀ x y : Fin n → Bool, C.eval (pairWord x y) = F x y) :
    signRank (sgnMatrix F) ≤ C.gates.length * (2 * W + 1) + 1 := by
  let s := C.gates.length
  let e : Fin s × Fin (2 * W + 1) ≃ Fin (s * (2 * W + 1)) := finProdFinEquiv
  let gAt : Fin s → LTFGate (2 * n) := fun j => C.gates[j.val]'j.isLt
  let R : ThrOfRects (Fin n → Bool) (Fin n → Bool) (s * (2 * W + 1)) :=
    { A := fun idx x =>
        let p := e.symm idx
        decide (ltfLeftSum (gAt p.1) x = (p.2.val : Int) - (W : Int))
      B := fun idx y =>
        let p := e.symm idx
        decide ((gAt p.1).threshold ≤ ((p.2.val : Int) - (W : Int)) + ltfRightSum (gAt p.1) y)
      w := fun _ => 1
      θ := ((s + 1 : ℕ) : ℝ) / 2 }
  refine thrOfRects_signRank_le R F fun x y => ?_
  have hlin : R.linForm x y =
      ((C.gates.filter fun g =>
        g.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))).length : ℝ) := by
    dsimp only [ThrOfRects.linForm, R]
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, one_mul]
    rw [Fintype.sum_prod_type]
    have hgate : ∀ j : Fin s,
        (∑ t : Fin (2 * W + 1),
          if (decide (ltfLeftSum (gAt j) x = (t.val : Int) - (W : Int)) &&
              decide ((gAt j).threshold ≤ ((t.val : Int) - (W : Int)) + ltfRightSum (gAt j) y))
          then (1 : ℝ) else 0) =
        if (gAt j).eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))
        then (1 : ℝ) else 0 := fun j => by
      have hgW : (gAt j).weightSum ≤ W := hW (gAt j) (List.getElem_mem j.isLt)
      have hbd := ltfLeftSum_bounds (gAt j) x
      let t₀Val : ℕ := (ltfLeftSum (gAt j) x + (W : Int)).toNat
      have ht₀_lt : t₀Val < 2 * W + 1 := by dsimp only [t₀Val]; omega
      let t₀ : Fin (2 * W + 1) := ⟨t₀Val, ht₀_lt⟩
      have ht₀_eq : (t₀.val : Int) - (W : Int) = ltfLeftSum (gAt j) x := by
        dsimp only [t₀, t₀Val]; omega
      rw [Finset.sum_eq_single t₀]
      · simp only [ht₀_eq, decide_true, Bool.true_and, LTFGate.eval, ltfWeightedSum_pairWord]
      · intro t _ hne
        have hne_int : ltfLeftSum (gAt j) x ≠ (t.val : Int) - (W : Int) := fun heq => by
          apply hne; apply Fin.ext; dsimp only [t₀, t₀Val]; omega
        simp [hne_int]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    simp_rw [hgate]
    -- Relate the Fin-indexed indicator sum to `(C.gates.filter ...).length`.
    suffices hlist : ∀ (l : List (LTFGate (2 * n))),
        (∑ j : Fin l.length,
          if (l[j.val]'j.isLt).eval
              (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))
          then (1 : ℝ) else 0) =
        ((l.filter fun g =>
          g.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))).length : ℝ) by
      exact hlist C.gates
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      have hsucc : (∑ j : Fin (tl.length + 1),
          if ((hd :: tl).get j).eval
              (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))
          then (1 : ℝ) else 0) =
          (if hd.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))
            then (1 : ℝ) else 0) +
          ∑ j : Fin tl.length,
            if (tl[j.val]'j.isLt).eval
                (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))
            then (1 : ℝ) else 0 :=
        Fin.sum_univ_succ (n := tl.length) (fun j : Fin (tl.length + 1) =>
          if ((hd :: tl).get j).eval
              (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))
          then (1 : ℝ) else 0)
      change (∑ j : Fin (tl.length + 1),
          if ((hd :: tl).get j).eval
              (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))
          then (1 : ℝ) else 0) = _
      rw [hsucc, ih, List.filter_cons]
      cases hd.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y)) <;>
        simp [add_comm]
  rw [← hcomp x y]
  dsimp only [ThrOfRects.eval, Depth2MAJLTFCircuit.eval]
  rw [hlin]
  have hiff : R.θ ≤
      ((C.gates.filter fun g =>
        g.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))).length : ℝ) ↔
      C.gates.length + 1 ≤ 2 * (C.gates.filter fun g =>
        g.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))).length := by
    dsimp only [R, s]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      exact_mod_cast (by push_cast at h ⊢; linarith : ((C.gates.length + 1 : ℕ) : ℝ) ≤
        ((2 * (C.gates.filter fun g =>
          g.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))).length : ℕ) : ℝ))
    · intro h
      have hr : ((C.gates.length + 1 : ℕ) : ℝ) ≤
          ((2 * (C.gates.filter fun g =>
            g.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := 2 * n) (pairWord x y))).length : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hr ⊢; linarith
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hiff)

/-- **Depth-2 `MAJ ∘ LTF` Lower Bound for `GHD^n_k` Completions:**
Every `Depth2MAJLTFCircuit (2 * n)` with max weight `≤ W` computing any total completion of
`GHD n k` (`2 * k < n`) requires `k ≤ C.gates.length * (2 * W + 1)`. -/
theorem ghd_completion_depth2MAJLTF_lb {n k W : ℕ} (hkn : 2 * k < n)
    (C : Depth2MAJLTFCircuit (2 * n)) (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    {F : (Fin n → Bool) → (Fin n → Bool) → Bool} (hF : CompletesPartial (GHD n k) F)
    (hcomp : ∀ x y : Fin n → Bool, C.eval (pairWord x y) = F x y) :
    k ≤ C.gates.length * (2 * W + 1) := by
  have h1 := (ghd_partialSignRank_two_sided hkn).2.1
  have h2 := completion_signRank_ge_partialSignRank hF
  have h3 := depth2MAJLTF_signRank_le C hW hcomp
  omega

end PNP.HHMBorsukUlamSignRankCore
