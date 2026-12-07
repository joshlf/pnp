/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLNRSLDPtoSQEquivalenceCore
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local, Two-Party, and Shuffled Differential Privacy Separations

This module formalizes the quantitative separations across Local, Shuffled, and Central differential
privacy:

1. **Product Distributions, Sub-Gaussian Hoeffding, & Discrete Pinsker (`Section 1`):**
   - Defines independent non-identical finite products `prodSeqProbDist`, proves the symmetric
     exponential inequality `(exp(t) + exp(-t)) / 2 ≤ exp(t^2 / 2)` (`exp_cosh_le`), sub-Gaussian
     Hoeffding concentration for independent bounded sums (`hoeffding_prodSeq_le`), and full
     discrete Pinsker inequality `2 * TV(P, Q)^2 ≤ KL(P ‖ Q)` (`pinsker_tv_sq_le_realKL`) via
     the log-sum inequality reducing to `IK10MomentMethodChernoffCore.pinsker_two_sq_le_klDiv`.
2. **Bassily–Smith '15 1-Bit Random-Projection Frequency Oracle vs. Central `O(1)` (`Section 2`):**
   - Formalizes Bassily and Smith (*STOC '15*, `doi:10.1145/2746539.2746632`): 1-bit pure `ε`-LDP
     Rademacher random projection `bs15Randomizer`, exact unbiasedness `bs15_unbiased`, simultaneous
     `O(√(n log d) / ε)` count concentration (`bs15_simultaneous_concentration`), and contrast
     with central Exponential Mechanism frequency estimation achieving `O(1 / ε)` count error
     independent of `n` (`centralFreqExpMech_error_le`).
3. **Duchi–Jordan–Wainwright '13/'18 Minimax `ε`-LDP Lower Bound (`Section 3`):**
   - Formalizes Duchi, Jordan, and Wainwright (*FOCS '13*, `doi:10.1109/FOCS.2013.53`; *JASA*
     113(521):182–201, 2018, `doi:10.1080/01621459.2017.1389735`): symmetric KL contraction
     `symKL(Q₀, Q₁) ≤ 4 (e^ε - 1)^2 TV(P₀, P₁)^2` (`djw_symKL_contraction`), adaptive KL chain
     rule (`djw_adaptive_kl_chain_rule`), and Le Cam minimax lower bound `Ω(√n / (e^ε - 1))`
     for count estimation (`djw_le_cam_minimax_lower_bound`).
4. **McGregor–Mironov–Pitassi–Reingold–Talwar–Vadhan '10 Two-Party DP (`Section 4`):**
   - Formalizes `MMPRTV '10` (*FOCS '10*, `doi:10.1109/FOCS.2010.14`): alternating two-party
     pure `ε`-DP protocols, rectangle conditional factorization (`twoParty_rect_factorization`),
     Santha–Vazirani coordinate conditioning (`twoParty_posterior_sv`), `IP_2` discrepancy lower
     bound via Walsh orthogonality (`mmprtv_ip2_discrepancy_lb`), and arbitrary-`ε > 0` integer
     inner-product `Ω(√(n / log n))` lower bound via modular Fourier peeling and Jordan's
     inequality (`mmprtv_int_ip_arbitrary_eps_lb`).
5. **CSUZZ '19 & BBGN '19 Shuffle Amplification & `Local ⊊ Shuffle ⊆ Central` (`Section 5`):**
   - Formalizes Cheu, Smith, Ullman, Zeber, and Zhilyaev (*EUROCRYPT '19*,
     `doi:10.1007/978-3-030-17653-2_13`) and Balle, Bell, Gascón, and Nissim (*CRYPTO '19*,
     `doi:10.1007/978-3-030-26951-7_22`): anonymized `ShuffleMech` inclusion in Central DP
     (`shuffle_subset_central`), the BBGN privacy blanket decomposition (`bbgn_privacy_blanket`),
     `(1, δ)`-central DP amplification and `O(log(1/δ))` utility for binary summation
     (`shuffle_binary_amplification`, `shuffle_binary_utility`), separating
     `Local ⊊ Shuffle ⊆ Central` (`local_strictly_sub_shuffle_sub_central`).

## Attribution & Prior Art

- Complements (without duplicating) the Lean 4 libraries in:
  - `https://github.com/cslib-community/cslib-frontier` (`MachineLearning/StatisticalQuery/*`,
    `Privacy/DifferentialPrivacy/RandomizedResponse`, `Probability/SDPI/*`)
  - `https://github.com/google-deepmind/formal-papers` (`LocalContraction`, `LocalPrivacy`,
    `LocalDifferentialPrivacy/*`)
  - `https://github.com/facebookresearch/atlas-lean` (`RandomizedResponseDominance`)
  - `https://github.com/nikhgarg/EconCSLib` (`Privacy/*`)
  - `https://github.com/lividgreen/lean-classical-upstream`
    (`Learning/{SQObjects,SQOracle,SQBounds,SQEnvelope}.lean`)
-/

set_option autoImplicit false

namespace PNP.BassilySmithShuffleSeparationCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.ResXorLinearAlgebraCore
open PNP.PrivacyLearningRamseyAvoidAtlas

/-! ## Section 1: Independent Products, Sub-Gaussian Hoeffding, & Discrete Pinsker -/

section SubGaussianAndPinsker

-- Point-mass distribution on `Fin 0 → α`.
private noncomputable def seqZeroProbDist (α : Type*) [Fintype α] : ProbDist (Fin 0 → α) where
  p _ := 1
  nonneg _ := zero_le_one
  sum_one := by
    let e : (Fin 0 → α) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => Fin.elim0
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun i => Fin.ext (by omega) }
    rw [Fintype.sum_equiv e (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => rfl)]
    simp

/-- Independent finite product distribution `∏_{i < n} Ds i` over `Fin n → α`. -/
noncomputable def prodSeqProbDist (α : Type*) [Fintype α] :
    (n : Nat) → (Fin n → ProbDist α) → ProbDist (Fin n → α)
  | 0, _ => seqZeroProbDist α
  | n + 1, Ds =>
      { p := fun f => (Ds 0).p (f 0) * (prodSeqProbDist α n (fun i => Ds i.succ)).p (fun i => f i.succ)
        nonneg := fun f => mul_nonneg ((Ds 0).nonneg _)
          ((prodSeqProbDist α n (fun i => Ds i.succ)).nonneg _)
        sum_one := by
          let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
            { toFun := fun f => (f 0, fun i => f i.succ)
              invFun := fun p => Fin.cases p.1 p.2
              left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.sum_equiv e
            (fun ω => (Ds 0).p (ω 0) *
              (prodSeqProbDist α n (fun i => Ds i.succ)).p (fun i => ω i.succ))
            (fun p => (Ds 0).p p.1 * (prodSeqProbDist α n (fun i => Ds i.succ)).p p.2)
            (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          calc
            ∑ a : α, ∑ g : Fin n → α,
                (Ds 0).p a * (prodSeqProbDist α n (fun i => Ds i.succ)).p g
                = ∑ a : α, (Ds 0).p a *
                    ∑ g : Fin n → α, (prodSeqProbDist α n (fun i => Ds i.succ)).p g := by
                  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ a : α, (Ds 0).p a := by
                  refine Finset.sum_congr rfl fun a _ => by
                    rw [(prodSeqProbDist α n (fun i => Ds i.succ)).sum_one, mul_one]
            _ = 1 := (Ds 0).sum_one }

/-- Coordinate-product expectation factorization under `prodSeqProbDist`. -/
theorem expect_prodSeqProbDist_prod {α : Type*} [Fintype α] :
    ∀ (n : Nat) (Ds : Fin n → ProbDist α) (g : Fin n → α → ℝ),
      expect (prodSeqProbDist α n Ds) (fun f => ∏ i : Fin n, g i (f i)) =
        ∏ i : Fin n, expect (Ds i) (g i)
  | 0, _, _ => by
      let e : (Fin 0 → α) ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => Fin.elim0
          left_inv := fun f => funext fun i => Fin.elim0 i
          right_inv := fun i => Fin.ext (by omega) }
      unfold expect prodSeqProbDist seqZeroProbDist
      dsimp only
      rw [Fintype.sum_equiv e (fun _ => (1 : ℝ) * ∏ i : Fin 0, _) (fun _ => (1 : ℝ))
        (fun _ => by simp)]
      simp
  | n + 1, Ds, g => by
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      unfold expect
      rw [Fintype.sum_equiv e
        (fun ω => (prodSeqProbDist α (n + 1) Ds).p ω * ∏ i : Fin (n + 1), g i (ω i))
        (fun p => (Ds 0).p p.1 * (prodSeqProbDist α n (fun i => Ds i.succ)).p p.2 *
          (g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)))
        (fun f => by
          dsimp only [e, prodSeqProbDist]
          rw [Fin.prod_univ_succ]
          rfl)]
      rw [Fintype.sum_prod_type]
      have ih := expect_prodSeqProbDist_prod n (fun i => Ds i.succ) (fun i => g i.succ)
      unfold expect at ih
      calc
        ∑ a : α, ∑ h : Fin n → α,
            (Ds 0).p a * (prodSeqProbDist α n (fun i => Ds i.succ)).p h *
              (g 0 a * ∏ i : Fin n, g i.succ (h i))
            = ∑ a : α, ((Ds 0).p a * g 0 a) *
                (∑ h : Fin n → α,
                  (prodSeqProbDist α n (fun i => Ds i.succ)).p h * ∏ i : Fin n, g i.succ (h i)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => by ring
        _ = (∑ a : α, (Ds 0).p a * g 0 a) * ∏ i : Fin n, expect (Ds i.succ) (g i.succ) := by
              rw [ih, ← Finset.sum_mul]
              rfl
        _ = ∏ i : Fin (n + 1), expect (Ds i) (g i) := by
              rw [Fin.prod_univ_succ]; rfl

/-- Symmetric exponential sub-Gaussian inequality: `(exp(t) + exp(-t)) / 2 ≤ exp(t^2 / 2)`
for every `t : ℝ`. -/
theorem exp_cosh_le (t : ℝ) : (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := fun x hx => by
    let ψ : ℝ → ℝ := fun u => u * (Real.exp u + Real.exp (-u)) / 2 - (Real.exp u - Real.exp (-u)) / 2
    let ψ' : ℝ → ℝ := fun u => u * (Real.exp u - Real.exp (-u)) / 2
    have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := fun u => by
      have hn : HasDerivAt (fun y : ℝ => Real.exp (-y)) ((-1) * Real.exp (-u)) u := by
        simpa [Function.comp_def, mul_comm] using (hasDerivAt_neg u).exp
      have h1 := (hasDerivAt_id u).mul ((Real.hasDerivAt_exp u).add hn)
      have h2 := (Real.hasDerivAt_exp u).sub hn
      convert ((h1.div_const 2).sub (h2.div_const 2)) using 1
      · funext y; dsimp [ψ]
      · dsimp [ψ']; simp; ring
    have hψ_mono : MonotoneOn ψ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hψ_deriv u).differentiableAt.differentiableWithinAt) fun u hu => by
          have hu' : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
          rw [(hψ_deriv u).deriv]; dsimp only [ψ']
          exact div_nonneg (mul_nonneg hu' (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))) (by norm_num)
    have hψ_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ ψ u := fun u hu => by
      have h0 : ψ 0 = 0 := by simp [ψ]
      rw [← h0]; exact hψ_mono (le_refl (0 : ℝ)) hu hu
    let φ : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * ((Real.exp u + Real.exp (-u)) / 2)
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (-Real.exp (-(u ^ 2 / 2)) * ψ u) u := fun u => by
      have hquad : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-u) u := by
        convert ((hasDerivAt_pow 2 u).div_const 2).neg using 1; ring
      have he : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) ((-u) * Real.exp (-(u ^ 2 / 2))) u := by
        simpa [Function.comp_def, mul_comm] using hquad.exp
      have hn : HasDerivAt (fun y : ℝ => Real.exp (-y)) ((-1) * Real.exp (-u)) u := by
        simpa [Function.comp_def, mul_comm] using (hasDerivAt_neg u).exp
      have hc : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
          ((Real.exp u - Real.exp (-u)) / 2) u := by
        convert ((Real.hasDerivAt_exp u).add hn).div_const 2 using 1; ring
      convert he.mul hc using 1
      simp [ψ]; ring
    have hφ_anti : AntitoneOn φ (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u _ => (hφ_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hφ_deriv u).differentiableAt.differentiableWithinAt) fun u hu => by
          have hu' : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
          rw [(hφ_deriv u).deriv]
          nlinarith [hψ_nn u hu', Real.exp_pos (-(u ^ 2 / 2))]
    have hφ_le : φ x ≤ 1 := by simpa [φ] using hφ_anti (le_refl (0 : ℝ)) hx hx
    calc (Real.exp x + Real.exp (-x)) / 2
        = Real.exp (x ^ 2 / 2) * φ x := by dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos _).le
      _ = Real.exp (x ^ 2 / 2) := mul_one _
  by_cases ht : 0 ≤ t
  · exact hnonneg t ht
  · simpa [add_comm] using hnonneg (-t) (by linarith)

/-- Sub-Gaussian moment generating function bound for any zero-mean bounded random variable
`|f a| ≤ B`: `𝔼_D[exp(t * f)] ≤ exp(t^2 * B^2 / 2)`. -/
theorem mgf_bounded_zero_mean_le {α : Type*} [Fintype α] (D : ProbDist α)
    (f : α → ℝ) {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ a : α, |f a| ≤ B)
    (hmean : expect D f = 0) (t : ℝ) :
    expect D (fun a => Real.exp (t * f a)) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hf0 : ∀ a : α, f a = 0 := fun a => by simpa using hbd a
    simp only [hf0, mul_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]
    exact le_of_eq (expect_const D 1)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hconv : ∀ a : α, Real.exp (t * f a) ≤
      ((B - f a) / (2 * B)) * Real.exp (-(t * B)) + ((B + f a) / (2 * B)) * Real.exp (t * B) := fun a => by
    rcases abs_le.mp (hbd a) with ⟨_, _⟩
    let w₁ := (B - f a) / (2 * B); let w₂ := (B + f a) / (2 * B)
    have hw1 : 0 ≤ w₁ := div_nonneg (by linarith) (by positivity)
    have hw2 : 0 ≤ w₂ := div_nonneg (by linarith) (by positivity)
    have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [ne_of_gt hBpos]; ring
    have hcv := convexOn_exp.2 (Set.mem_univ (-(t * B))) (Set.mem_univ (t * B)) hw1 hw2 hw
    have hcomb : w₁ * (-(t * B)) + w₂ * (t * B) = t * f a := by
      dsimp only [w₁, w₂]; field_simp [ne_of_gt hBpos]; ring
    rw [smul_eq_mul, smul_eq_mul, hcomb] at hcv
    exact hcv
  have hlin : expect D (fun a =>
      ((B - f a) / (2 * B)) * Real.exp (-(t * B)) + ((B + f a) / (2 * B)) * Real.exp (t * B)) =
      (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := by
    unfold expect at hmean ⊢
    have hsum_comb : ∀ (s c : ℝ),
        (∑ a : α, D.p a * (((B + s * f a) / (2 * B)) * c)) = (1 / 2) * c := fun s c => by
      calc (∑ a : α, D.p a * (((B + s * f a) / (2 * B)) * c))
          = (c / (2 * B)) * ∑ a : α, (D.p a * B + s * (D.p a * f a)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = (c / (2 * B)) * ((∑ a : α, D.p a) * B + s * ∑ a : α, D.p a * f a) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ = (c / (2 * B)) * B := by rw [D.sum_one, hmean, one_mul, mul_zero, add_zero]
        _ = (1 / 2) * c := by field_simp [ne_of_gt hBpos]
    calc (∑ a : α, D.p a * (((B - f a) / (2 * B)) * Real.exp (-(t * B)) +
          ((B + f a) / (2 * B)) * Real.exp (t * B)))
        = (∑ a : α, D.p a * (((B + (-1) * f a) / (2 * B)) * Real.exp (-(t * B)))) +
          (∑ a : α, D.p a * (((B + 1 * f a) / (2 * B)) * Real.exp (t * B))) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = (1 / 2) * Real.exp (-(t * B)) + (1 / 2) * Real.exp (t * B) := by
          rw [hsum_comb (-1) (Real.exp (-(t * B))), hsum_comb 1 (Real.exp (t * B))]
      _ = (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := by ring
  calc expect D (fun a => Real.exp (t * f a))
      ≤ expect D (fun a => ((B - f a) / (2 * B)) * Real.exp (-(t * B)) +
          ((B + f a) / (2 * B)) * Real.exp (t * B)) := expect_le_expect D hconv
    _ = (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := hlin
    _ ≤ Real.exp ((t * B) ^ 2 / 2) := exp_cosh_le (t * B)
    _ = Real.exp (t ^ 2 * B ^ 2 / 2) := by ring_nf

/-- **Hoeffding Concentration for Independent Non-Identical Bounded Sums (`hoeffding_prodSeq_le`):**
For any `n ≥ 1`, product distribution `prodSeqProbDist α n Ds`, and coordinate observables `X i`
with `|X i a - 𝔼[X i]| ≤ B` (`0 < B`), `Pr[|∑ (X i (f i) - 𝔼[X i])| ≥ η] ≤ 2 exp(-η^2 / (2 n B^2))`. -/
theorem hoeffding_prodSeq_le {α : Type*} [Fintype α] {n : Nat} (hn : 1 ≤ n)
    (Ds : Fin n → ProbDist α) (X : Fin n → α → ℝ) {B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η)
    (hbd : ∀ i : Fin n, ∀ a : α, |X i a - expect (Ds i) (X i)| ≤ B) :
    probEvent (prodSeqProbDist α n Ds)
      (fun f => η ≤ |∑ i : Fin n, (X i (f i) - expect (Ds i) (X i))|) ≤
      2 * Real.exp (-η ^ 2 / (2 * (n : ℝ) * B ^ 2)) := by
  let P := prodSeqProbDist α n Ds
  let Z : Fin n → α → ℝ := fun i a => X i a - expect (Ds i) (X i)
  have hZmean : ∀ i : Fin n, expect (Ds i) (Z i) = 0 := fun i => by
    unfold expect Z
    calc (∑ a : α, (Ds i).p a * (X i a - ∑ ω, (Ds i).p ω * X i ω))
        = ∑ a : α, ((Ds i).p a * X i a - (Ds i).p a * ∑ ω, (Ds i).p ω * X i ω) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ a, (Ds i).p a * X i a) - (∑ a, (Ds i).p a) * ∑ ω, (Ds i).p ω * X i ω := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by rw [(Ds i).sum_one, one_mul, sub_self]
  have hZneg_mean : ∀ i : Fin n, expect (Ds i) (fun a => -Z i a) = 0 := fun i => by
    have hm := hZmean i; unfold expect at hm ⊢
    rw [show (∑ a : α, (Ds i).p a * -Z i a) = -(∑ a : α, (Ds i).p a * Z i a) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring, hm, neg_zero]
  have hOneSide : ∀ (W : Fin n → α → ℝ), (∀ i, expect (Ds i) (W i) = 0) →
      (∀ i a, |W i a| ≤ B) →
      probEvent P (fun f => η ≤ ∑ i : Fin n, W i (f i)) ≤
        Real.exp (-η ^ 2 / (2 * (n : ℝ) * B ^ 2)) := fun W hWmean hWbd => by
    let lam : ℝ := η / ((n : ℝ) * B ^ 2)
    have hlam : 0 ≤ lam := div_nonneg hη (by positivity)
    have hmarkov : Real.exp (lam * η) * probEvent P (fun f => η ≤ ∑ i : Fin n, W i (f i)) ≤
        expect P (fun f => Real.exp (lam * ∑ i : Fin n, W i (f i))) := by
      unfold probEvent expect; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun f _ => ?_
      by_cases hf : η ≤ ∑ i : Fin n, W i (f i)
      · simp only [hf, ↓reduceIte]; rw [mul_comm (Real.exp (lam * η)) (P.p f)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf hlam)) (P.nonneg f)
      · simp only [hf, ↓reduceIte, mul_zero]; exact mul_nonneg (P.nonneg f) (Real.exp_pos _).le
    have hprod_eq : expect P (fun f => Real.exp (lam * ∑ i : Fin n, W i (f i))) =
        ∏ i : Fin n, expect (Ds i) (fun a => Real.exp (lam * W i a)) := by
      have hc : expect P (fun f => Real.exp (lam * ∑ i : Fin n, W i (f i))) =
          expect P (fun f => ∏ i : Fin n, Real.exp (lam * W i (f i))) := by
        unfold expect; exact Finset.sum_congr rfl fun f _ => by dsimp only; rw [Finset.mul_sum, Real.exp_sum]
      rw [hc]; exact expect_prodSeqProbDist_prod n Ds (fun i a => Real.exp (lam * W i a))
    have hmgf : ∏ i : Fin n, expect (Ds i) (fun a => Real.exp (lam * W i a)) ≤
        Real.exp ((n : ℝ) * (lam ^ 2 * B ^ 2 / 2)) := by
      calc ∏ i : Fin n, expect (Ds i) (fun a => Real.exp (lam * W i a))
          ≤ ∏ _i : Fin n, Real.exp (lam ^ 2 * B ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun j _ => by
              unfold expect; exact Finset.sum_nonneg fun a _ => mul_nonneg ((Ds j).nonneg a) (Real.exp_pos _).le)
              fun i _ => mgf_bounded_zero_mean_le (Ds i) (W i) hB.le (hWbd i) (hWmean i) lam
        _ = Real.exp ((n : ℝ) * (lam ^ 2 * B ^ 2 / 2)) := by simp [Finset.prod_const, ← Real.exp_nat_mul]
    have hdiv : probEvent P (fun f => η ≤ ∑ i : Fin n, W i (f i)) ≤
        Real.exp ((n : ℝ) * (lam ^ 2 * B ^ 2 / 2) - lam * η) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact le_trans hmarkov (hprod_eq ▸ hmgf)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rwa [show (n : ℝ) * (lam ^ 2 * B ^ 2 / 2) - lam * η = -η ^ 2 / (2 * (n : ℝ) * B ^ 2) by
      dsimp only [lam]; field_simp [ne_of_gt hn_pos, ne_of_gt hB]; ring] at hdiv
  have hUp := hOneSide Z hZmean hbd
  have hLo := hOneSide (fun i a => -Z i a) hZneg_mean (fun i a => by simpa using hbd i a)
  have hmono : probEvent P (fun f => η ≤ |∑ i : Fin n, Z i (f i)|) ≤
      probEvent P (fun f => η ≤ ∑ i : Fin n, Z i (f i) ∨ η ≤ ∑ i : Fin n, (-Z i (f i))) :=
    probEvent_mono P fun f hf => by
      rcases le_or_gt 0 (∑ i : Fin n, Z i (f i)) with hnn | hneg
      · left; rwa [abs_of_nonneg hnn] at hf
      · right; rw [abs_of_neg hneg] at hf; rwa [Finset.sum_neg_distrib]
  linarith [probEvent_or_le P (fun f => η ≤ ∑ i : Fin n, Z i (f i))
    (fun f => η ≤ ∑ i : Fin n, (-Z i (f i)))]

/-- Discrete Kullback–Leibler divergence `KL(P ‖ Q)` on a finite distribution `P, Q : ProbDist Ω`. -/
noncomputable def realKL {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0

/-- Symmetric KL divergence (Jeffreys divergence) `symKL P Q = KL(P ‖ Q) + KL(Q ‖ P)`. -/
noncomputable def symKL {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  realKL P Q + realKL Q P

-- Elementary log-sum inequality on any subset `S : Finset Ω` assuming positive support on `Q`.
private theorem subset_log_sum_ineq {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) (S : Finset Ω)
    (hsupp : ∀ ω ∈ S, 0 < P.p ω → 0 < Q.p ω)
    (hp_pos : 0 < ∑ ω ∈ S, P.p ω) (hq_pos : 0 < ∑ ω ∈ S, Q.p ω) :
    (∑ ω ∈ S, P.p ω) * Real.log ((∑ ω ∈ S, P.p ω) / (∑ ω ∈ S, Q.p ω)) ≤
      ∑ ω ∈ S, if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0 := by
  let γ : ℝ := ∑ ω ∈ S, P.p ω
  let δ : ℝ := ∑ ω ∈ S, Q.p ω
  have hterm : ∀ ω ∈ S,
      (if 0 < P.p ω then P.p ω * (Real.log (P.p ω / Q.p ω) - Real.log (γ / δ)) else 0) ≥
        (if 0 < P.p ω then P.p ω - (γ / δ) * Q.p ω else -((γ / δ) * Q.p ω)) := fun ω hω => by
    by_cases hp : 0 < P.p ω
    · have hq : 0 < Q.p ω := hsupp ω hω hp
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (Q.p ω * γ) / (P.p ω * δ))
      have hid : -Real.log ((Q.p ω * γ) / (P.p ω * δ)) =
          Real.log (P.p ω / Q.p ω) - Real.log (γ / δ) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_div (ne_of_gt hp) (ne_of_gt hq),
          Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos),
          Real.log_mul (ne_of_gt hq) (ne_of_gt hp_pos), Real.log_mul (ne_of_gt hp) (ne_of_gt hq_pos)]
        ring
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (Q.p ω * γ) / (P.p ω * δ) ≤
        Real.log (P.p ω / Q.p ω) - Real.log (γ / δ)) hp.le
      have hsimp : P.p ω * (1 - (Q.p ω * γ) / (P.p ω * δ)) = P.p ω - (γ / δ) * Q.p ω := by
        field_simp [ne_of_gt hp, ne_of_gt hq_pos]
      simp only [hp, ↓reduceIte]; linarith
    · simp only [hp, ↓reduceIte]; linarith [mul_nonneg (div_nonneg hp_pos.le hq_pos.le) (Q.nonneg ω)]
  have hP_pos_eq : (∑ ω ∈ S, if 0 < P.p ω then P.p ω else 0) = γ :=
    Finset.sum_congr rfl fun ω _ => by
      by_cases hp : 0 < P.p ω
      · simp [hp]
      · simp [le_antisymm (le_of_not_gt hp) (P.nonneg ω)]
  have hQ_eq : (∑ ω ∈ S, (γ / δ) * Q.p ω) = γ := by
    rw [← Finset.mul_sum]; exact div_mul_cancel₀ γ (ne_of_gt hq_pos)
  have hsum : 0 ≤ (∑ ω ∈ S, if 0 < P.p ω then
      P.p ω * (Real.log (P.p ω / Q.p ω) - Real.log (γ / δ)) else 0) := by
    calc (0 : ℝ) = (∑ ω ∈ S, if 0 < P.p ω then P.p ω else 0) - ∑ ω ∈ S, (γ / δ) * Q.p ω := by
          rw [hP_pos_eq, hQ_eq, sub_self]
      _ = ∑ ω ∈ S, (if 0 < P.p ω then P.p ω - (γ / δ) * Q.p ω else -((γ / δ) * Q.p ω)) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hsplit : (∑ ω ∈ S, if 0 < P.p ω then P.p ω * (Real.log (P.p ω / Q.p ω) - Real.log (γ / δ)) else 0) =
      (∑ ω ∈ S, if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0) - γ * Real.log (γ / δ) := by
    calc _ = ∑ ω ∈ S, ((if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0) -
              (if 0 < P.p ω then P.p ω else 0) * Real.log (γ / δ)) :=
            Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = (∑ ω ∈ S, if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0) - γ * Real.log (γ / δ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP_pos_eq]
  linarith

/-- Gibbs' inequality: discrete KL divergence `realKL P Q ≥ 0` whenever `supp(P) ⊆ supp(Q)`. -/
theorem realKL_nonneg {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω)
    (hsupp : ∀ ω : Ω, 0 < P.p ω → 0 < Q.p ω) :
    0 ≤ realKL P Q := by
  have h := subset_log_sum_ineq P Q Finset.univ (fun ω _ => hsupp ω)
    (by rw [P.sum_one]; exact zero_lt_one) (by rw [Q.sum_one]; exact zero_lt_one)
  rw [P.sum_one, Q.sum_one, div_one, Real.log_one, mul_zero] at h; exact h

private theorem neg_log_ge_two_one_sub_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * (1 - δ) ^ 2 ≤ -Real.log δ := by
  let f : ℝ → ℝ := fun x => -Real.log x - 2 * (1 - x) ^ 2
  have hf_deriv : ∀ x ∈ Set.Icc δ 1, HasDerivAt f (-1 / x + 4 * (1 - x)) x := fun x hx => by
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ0 hx.1)
    have h2 : HasDerivAt (fun y : ℝ => 2 * (1 - y) ^ 2) (-4 * (1 - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert ((hsub.pow 2).const_mul (2 : ℝ)) using 1; ring
    convert (Real.hasDerivAt_log hx0).neg.sub h2 using 1; ring
  have hf_anti : AntitoneOn f (Set.Icc δ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc δ 1)
      (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
        have hmem : x ∈ Set.Icc δ 1 := interior_subset hx
        have hx_pos : 0 < x := lt_of_lt_of_le hδ0 hmem.1
        rw [(hf_deriv x hmem).deriv, show -1 / x + 4 * (1 - x) = -((2 * x - 1) ^ 2 / x) by
          field_simp [ne_of_gt hx_pos]; ring]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hx_pos.le)
  have h1 : f 1 ≤ f δ := hf_anti ⟨le_rfl, hδ1⟩ ⟨hδ1, le_rfl⟩ hδ1
  dsimp only [f] at h1; norm_num at h1; linarith

/-- **General Finite Pinsker Inequality (`pinsker_tv_sq_le_realKL`):**
For arbitrary finite probability distributions `P, Q : ProbDist Ω` with `supp(P) ⊆ supp(Q)`,
`2 * (tvDist P Q) ^ 2 ≤ realKL P Q`. Proved via two-bucket log-sum data processing onto
`E = {ω | Q.p ω < P.p ω}` and `IK10MomentMethodChernoffCore.pinsker_two_sq_le_klDiv`. -/
theorem pinsker_tv_sq_le_realKL {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω)
    (hsupp : ∀ ω : Ω, 0 < P.p ω → 0 < Q.p ω) :
    2 * (tvDist P Q) ^ 2 ≤ realKL P Q := by
  classical
  let E : Finset Ω := Finset.univ.filter fun ω : Ω => Q.p ω < P.p ω
  let Ec : Finset Ω := Finset.univ.filter fun ω : Ω => ¬ (Q.p ω < P.p ω)
  have hdisj : Disjoint E Ec := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hun : E ∪ Ec = Finset.univ := by
    ext ω; simp only [E, Ec, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  let γ : ℝ := ∑ ω ∈ E, P.p ω
  let δ : ℝ := ∑ ω ∈ E, Q.p ω
  have hγ_compl : ∑ ω ∈ Ec, P.p ω = 1 - γ := by
    have hadd := Finset.sum_union hdisj (f := P.p); rw [hun, P.sum_one] at hadd; dsimp only [γ]; linarith
  have hδ_compl : ∑ ω ∈ Ec, Q.p ω = 1 - δ := by
    have hadd := Finset.sum_union hdisj (f := Q.p); rw [hun, Q.sum_one] at hadd; dsimp only [δ]; linarith
  have htv_eq : tvDist P Q = γ - δ := by
    have hsum_abs : ∑ ω : Ω, |P.p ω - Q.p ω| = (∑ ω ∈ E, (P.p ω - Q.p ω)) + ∑ ω ∈ Ec, (Q.p ω - P.p ω) := by
      rw [← hun, Finset.sum_union hdisj]; congr 1
      · exact Finset.sum_congr rfl fun ω hω => abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hω).2)
      · exact Finset.sum_congr rfl fun ω hω => by
          rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt (Finset.mem_filter.mp hω).2))]; ring
    unfold tvDist
    rw [hsum_abs, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hδ_compl, hγ_compl]; ring
  have hδ_le_γ : δ ≤ γ := Finset.sum_le_sum fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2
  by_cases hγ_zero : γ = 0
  · have hδ_zero : δ = 0 := le_antisymm (hγ_zero ▸ hδ_le_γ) (Finset.sum_nonneg fun ω _ => Q.nonneg ω)
    rw [htv_eq, hγ_zero, hδ_zero]; norm_num; exact realKL_nonneg P Q hsupp
  have hγ_pos : 0 < γ := lt_of_le_of_ne (Finset.sum_nonneg fun ω _ => P.nonneg ω) (Ne.symm hγ_zero)
  have hδ_pos : 0 < δ := by
    have hex : ∃ ω ∈ E, 0 < P.p ω := by
      by_contra hno; push Not at hno
      exact hγ_zero (Finset.sum_eq_zero fun ω hω => le_antisymm (hno ω hω) (P.nonneg ω))
    rcases hex with ⟨ω0, hω0, hp0⟩
    exact lt_of_lt_of_le (hsupp ω0 hp0) (Finset.single_le_sum (fun ω _ => Q.nonneg ω) hω0)
  have hsplit : realKL P Q =
      (∑ ω ∈ E, if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0) +
      (∑ ω ∈ Ec, if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0) := by
    unfold realKL; rw [← hun, Finset.sum_union hdisj]
  have h1 := subset_log_sum_ineq P Q E (fun ω _ => hsupp ω) hγ_pos hδ_pos
  have hδ_le1 : δ ≤ 1 := by
    calc δ ≤ ∑ ω : Ω, Q.p ω := Finset.sum_le_univ_sum_of_nonneg fun ω => Q.nonneg ω
      _ = 1 := Q.sum_one
  by_cases hγ_one : γ = 1
  · have hEc0 : (∑ ω ∈ Ec, if 0 < P.p ω then P.p ω * Real.log (P.p ω / Q.p ω) else 0) = 0 :=
      Finset.sum_eq_zero fun ω hω => by
        have hp0 : P.p ω = 0 := by
          by_contra hne
          have hge := Finset.single_le_sum (fun x _ => P.nonneg x) hω
          linarith [lt_of_le_of_ne (P.nonneg ω) (Ne.symm hne), hγ_compl, hγ_one]
        simp [hp0]
    change γ * Real.log (γ / δ) ≤ _ at h1
    rw [hγ_one, one_mul, one_div, Real.log_inv] at h1
    rw [htv_eq, hγ_one, hsplit, hEc0, add_zero]
    exact le_trans (neg_log_ge_two_one_sub_sq hδ_pos hδ_le1) h1
  have hγ_lt1 : γ < 1 := lt_of_le_of_ne (by
    calc γ ≤ ∑ ω : Ω, P.p ω := Finset.sum_le_univ_sum_of_nonneg fun ω => P.nonneg ω
      _ = 1 := P.sum_one) hγ_one
  by_cases hgd_eq : γ = δ
  · rw [htv_eq, hgd_eq]; norm_num; exact realKL_nonneg P Q hsupp
  have hδ_lt_γ : δ < γ := lt_of_le_of_ne hδ_le_γ (Ne.symm hgd_eq)
  have h2 := subset_log_sum_ineq P Q Ec (fun ω _ => hsupp ω)
    (by rw [hγ_compl]; linarith) (by rw [hδ_compl]; linarith)
  rw [hγ_compl, hδ_compl] at h2
  have hpinsk := pinsker_two_sq_le_klDiv (γ := γ) (δ := δ) hδ_pos (lt_trans hδ_lt_γ hγ_lt1) hγ_pos hγ_lt1
  unfold klDiv at hpinsk; rw [htv_eq, hsplit]; linarith

end SubGaussianAndPinsker

/-! ## Section 2: `Bassily–Smith '15` 1-Bit Random-Projection Frequency Oracle vs. Central `O(1)` -/

section BassilySmithFrequencyOracle

/-- User-count frequency of domain element `v : V` inside dataset `x : Fin n → V`. -/
def freqCount {V : Type*} [DecidableEq V] {n : Nat} (x : Fin n → V) (v : V) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = v).card

/-- Bassily–Smith (*STOC '15*) 1-bit Rademacher random-projection local randomizer:
given public sign vector `z : V → Bool`, a user holding `v : V` outputs bit `z v` with
probability `e^ε / (e^ε + 1)` and `!z v` with probability `1 / (e^ε + 1)`. -/
noncomputable def bs15Randomizer {V : Type*} (z : V → Bool) (ε : ℝ) (v : V) : ProbDist Bool where
  p b := if b = z v then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1)
  nonneg b := by
    have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
    split_ifs <;> positivity
  sum_one := by
    have hden : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
    rw [Fintype.sum_bool]
    cases z v <;> (simp; field_simp [hden]; try ring)

/-- Every `bs15Randomizer z ε` is pure `ε`-LDP (`0 ≤ ε`) and uses a `1`-bit (`Bool`) channel. -/
theorem bs15Randomizer_isPureLDP {V : Type*} (z : V → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureLDP (bs15Randomizer z ε) ε := by
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  refine ⟨hε, fun v₁ v₂ b => ?_⟩
  unfold bs15Randomizer; dsimp only; split_ifs
  · simpa using mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Real.exp ε / (Real.exp ε + 1))
  · exact le_of_eq (by ring)
  · calc 1 / (Real.exp ε + 1) ≤ Real.exp ε / (Real.exp ε + 1) := by gcongr
      _ ≤ Real.exp ε * (Real.exp ε / (Real.exp ε + 1)) := by
            simpa using mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Real.exp ε / (Real.exp ε + 1))
  · simpa using mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 / (Real.exp ε + 1))

/-- Rademacher sign `rad b = +1` (`true`) or `-1` (`false`). -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Joint per-user coordinate distribution of `(z_i, y_i) ∈ (V → Bool) × Bool` under uniform
public signs `z_i : V → Bool` and `bs15Randomizer z_i ε v_i`. -/
noncomputable def bs15CoordDist (V : Type*) [Fintype V] [DecidableEq V] (v_i : V) (ε : ℝ) :
    ProbDist ((V → Bool) × Bool) where
  p zy := ((Fintype.card (V → Bool) : ℝ)⁻¹) * (bs15Randomizer zy.1 ε v_i).p zy.2
  nonneg zy := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ((bs15Randomizer zy.1 ε v_i).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hcard : (Fintype.card (V → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ z : V → Bool, ∑ y : Bool, ((Fintype.card (V → Bool) : ℝ)⁻¹) * (bs15Randomizer z ε v_i).p y
        = ∑ z : V → Bool, ((Fintype.card (V → Bool) : ℝ)⁻¹) * ∑ y : Bool, (bs15Randomizer z ε v_i).p y :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ _z : V → Bool, ((Fintype.card (V → Bool) : ℝ)⁻¹) :=
          Finset.sum_congr rfl fun z _ => by rw [(bs15Randomizer z ε v_i).sum_one, mul_one]
      _ = 1 := by simp [Finset.sum_const]

/-- Single-user unbiased Bassily–Smith '15 estimator term `c_ε * radSign(y_i) * radSign(z_i v)`. -/
noncomputable def bs15Term {V : Type*} (ε : ℝ) (v : V) (zy : (V → Bool) × Bool) : ℝ :=
  ((Real.exp ε + 1) / (Real.exp ε - 1)) * radSign zy.2 * radSign (zy.1 v)

/-- Full `n`-user Bassily–Smith '15 frequency estimator for element `v : V`. -/
noncomputable def bs15Est {V : Type*} {n : Nat} (ε : ℝ) (v : V)
    (zys : Fin n → (V → Bool) × Bool) : ℝ :=
  ∑ i : Fin n, bs15Term ε v (zys i)

-- Single-coordinate exact expectation `expect (bs15CoordDist V v_i ε) (bs15Term ε v) = 1_{v_i = v}`.
private theorem bs15CoordDist_expect_eq (V : Type*) [Fintype V] [DecidableEq V]
    (v_i v : V) {ε : ℝ} (hε : 0 < ε) :
    expect (bs15CoordDist V v_i ε) (bs15Term ε v) = if v_i = v then 1 else 0 := by
  have he : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden1 : Real.exp ε + 1 ≠ 0 := by linarith
  have hden2 : Real.exp ε - 1 ≠ 0 := by linarith
  have hcard : (Fintype.card (V → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold expect bs15CoordDist bs15Term; dsimp only; rw [Fintype.sum_prod_type]
  have hinner : ∀ z : V → Bool,
      ∑ y : Bool, ((Fintype.card (V → Bool) : ℝ)⁻¹) * (bs15Randomizer z ε v_i).p y *
        (((Real.exp ε + 1) / (Real.exp ε - 1)) * radSign y * radSign (z v)) =
      ((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (z v_i) * radSign (z v) := fun z => by
    have hrand : ∀ y : Bool, (bs15Randomizer z ε v_i).p y =
        if y = z v_i then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1) := fun _ => rfl
    have hpow : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
    have hdiff : Real.exp ε * (2 : ℝ) ^ Fintype.card V - (2 : ℝ) ^ Fintype.card V ≠ 0 := by
      rw [show Real.exp ε * (2 : ℝ) ^ Fintype.card V - (2 : ℝ) ^ Fintype.card V =
        (Real.exp ε - 1) * (2 : ℝ) ^ Fintype.card V by ring]
      exact mul_ne_zero hden2 hpow
    rw [Fintype.sum_bool]; simp_rw [hrand]; unfold radSign
    cases z v_i <;> cases z v <;> simp <;> field_simp [hden1, hden2, hpow, hdiff] <;> ring
  simp_rw [hinner]
  by_cases hv : v_i = v
  · subst hv; simp only [↓reduceIte]
    simp_rw [show ∀ z : V → Bool,
      ((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (z v_i) * radSign (z v_i) =
        (Fintype.card (V → Bool) : ℝ)⁻¹ from fun z => by unfold radSign; cases z v_i <;> simp]
    simp [Finset.sum_const]
  · simp only [hv, ↓reduceIte]
    let flipV : (V → Bool) ≃ (V → Bool) :=
      { toFun := fun z w => if w = v then !z v else z w
        invFun := fun z w => if w = v then !z v else z w
        left_inv := fun z => funext fun w => by by_cases hw : w = v <;> simp [hw]
        right_inv := fun z => funext fun w => by by_cases hw : w = v <;> simp [hw] }
    have hneg : ∀ z : V → Bool,
        ((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (flipV z v_i) * radSign (flipV z v) =
        -(((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (z v_i) * radSign (z v)) := fun z => by
      rw [show flipV z v_i = z v_i by simp [flipV, hv], show flipV z v = !(z v) by simp [flipV]]
      unfold radSign; cases z v <;> simp
    have hsum_neg : (∑ z : V → Bool,
        ((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (z v_i) * radSign (z v)) =
        -(∑ z : V → Bool, ((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (z v_i) * radSign (z v)) := by
      conv_lhs =>
        rw [← (Fintype.sum_equiv flipV
          (fun z => ((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (flipV z v_i) * radSign (flipV z v))
          (fun z => ((Fintype.card (V → Bool) : ℝ)⁻¹) * radSign (z v_i) * radSign (z v)) (fun _ => rfl))]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ => hneg z
    linarith

-- Single-coordinate marginal expectation for an arbitrary function `f : Fin n → α → ℝ` under `prodSeqProbDist`.
private theorem expect_prodSeqProbDist_sum {α : Type*} [Fintype α] {n : Nat}
    (Ds : Fin n → ProbDist α) (X : Fin n → α → ℝ) :
    expect (prodSeqProbDist α n Ds) (fun f => ∑ i : Fin n, X i (f i)) =
      ∑ i : Fin n, expect (Ds i) (X i) := by
  have hsingle : ∀ i : Fin n, expect (prodSeqProbDist α n Ds) (fun f => X i (f i)) = expect (Ds i) (X i) := fun i => by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
        let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
          { toFun := fun f => (f 0, fun j => f j.succ), invFun := fun p => Fin.cases p.1 p.2
            left_inv := fun f => by funext j; cases j using Fin.cases <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        unfold expect
        rw [Fintype.sum_equiv e (fun ω => (prodSeqProbDist α (n + 1) Ds).p ω * X i (ω i))
          (fun p => (Ds 0).p p.1 * (prodSeqProbDist α n (fun j => Ds j.succ)).p p.2 * X i (Fin.cases p.1 p.2 i))
          (fun f => by
            have he1 : (e f).1 = f 0 := rfl; have he2 : (e f).2 = fun j => f j.succ := rfl
            have hfc : Fin.cases (f 0) (fun j => f j.succ) i = f i := by cases i using Fin.cases <;> rfl
            change ((Ds 0).p (f 0) * (prodSeqProbDist α n (fun j => Ds j.succ)).p (fun j => f j.succ)) *
              X i (f i) = _; rw [he1, he2, hfc]), Fintype.sum_prod_type]
        cases i using Fin.cases with
        | zero =>
            calc (∑ a : α, ∑ g : Fin n → α, (Ds 0).p a * (prodSeqProbDist α n (fun j => Ds j.succ)).p g * X 0 a)
                = ∑ a : α, ((Ds 0).p a * X 0 a) * ∑ g, (prodSeqProbDist α n (fun j => Ds j.succ)).p g :=
                  Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = ∑ a : α, (Ds 0).p a * X 0 a :=
                  Finset.sum_congr rfl fun _ _ => by rw [(prodSeqProbDist α n (fun j => Ds j.succ)).sum_one, mul_one]
        | succ i' =>
            have ih' := ih (fun j => Ds j.succ) (fun j => X j.succ) i'
            unfold expect at ih'
            calc (∑ a : α, ∑ g : Fin n → α,
                  (Ds 0).p a * (prodSeqProbDist α n (fun j => Ds j.succ)).p g * X i'.succ (g i'))
                = ∑ a : α, (Ds 0).p a * ∑ g, (prodSeqProbDist α n (fun j => Ds j.succ)).p g * X i'.succ (g i') :=
                  Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = (∑ a : α, (Ds 0).p a) * expect (Ds i'.succ) (X i'.succ) := by
                  simp_rw [ih']; rw [← Finset.sum_mul]; rfl
              _ = expect (Ds i'.succ) (X i'.succ) := by rw [(Ds 0).sum_one, one_mul]
  unfold expect
  calc (∑ f : Fin n → α, (prodSeqProbDist α n Ds).p f * ∑ i : Fin n, X i (f i))
      = ∑ f : Fin n → α, ∑ i : Fin n, (prodSeqProbDist α n Ds).p f * X i (f i) :=
        Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ i : Fin n, ∑ f : Fin n → α, (prodSeqProbDist α n Ds).p f * X i (f i) := Finset.sum_comm
    _ = ∑ i : Fin n, expect (Ds i) (X i) := Finset.sum_congr rfl fun _ _ => hsingle _

-- Finite union bound over an arbitrary `[Fintype ι]` index type.
private theorem probEvent_exists_fintype_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (D : ProbDist Ω) (P : ι → Ω → Prop) [∀ k, DecidablePred (P k)] :
    probEvent D (fun ω => ∃ k : ι, P k ω) ≤ ∑ k : ι, probEvent D (P k) := by
  classical
  unfold probEvent
  calc
    (∑ ω : Ω, if (∃ k : ι, P k ω) then D.p ω else 0)
        ≤ ∑ ω : Ω, ∑ k : ι, (if P k ω then D.p ω else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hex : ∃ k : ι, P k ω
          · rcases hex with ⟨k0, hk0⟩
            have hite : ∃ k : ι, P k ω := ⟨k0, hk0⟩
            simp only [hite, ↓reduceIte]
            calc
              D.p ω = if P k0 ω then D.p ω else 0 := by simp [hk0]
              _ ≤ ∑ k : ι, if P k ω then D.p ω else 0 :=
                    Finset.single_le_sum (f := fun k : ι => if P k ω then D.p ω else 0)
                      (fun k _ => by split_ifs; exact D.nonneg ω; exact le_rfl)
                      (Finset.mem_univ k0)
          · simp only [hex, ↓reduceIte]
            exact Finset.sum_nonneg fun k _ => by split_ifs; exact D.nonneg ω; exact le_rfl
    _ = ∑ k : ι, ∑ ω : Ω, if P k ω then D.p ω else 0 := Finset.sum_comm

/-- **Bassily–Smith '15 Exact Unbiasedness (`bs15_unbiased`):**
Under `prodSeqProbDist` across `n` users with independent public Rademacher signs and `1`-bit
pure `ε`-LDP randomized responses, `bs15Est ε v` has expectation equal to `freqCount x v`. -/
theorem bs15_unbiased {V : Type*} [Fintype V] [DecidableEq V] {n : Nat}
    (x : Fin n → V) (v : V) {ε : ℝ} (hε : 0 < ε) :
    expect (prodSeqProbDist ((V → Bool) × Bool) n (fun i => bs15CoordDist V (x i) ε))
      (bs15Est ε v) = (freqCount x v : ℝ) := by
  unfold bs15Est
  rw [expect_prodSeqProbDist_sum]
  calc
    (∑ i : Fin n, expect (bs15CoordDist V (x i) ε) (bs15Term ε v))
        = ∑ i : Fin n, (if x i = v then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => bs15CoordDist_expect_eq V (x i) v hε
    _ = (freqCount x v : ℝ) := by
          unfold freqCount
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Bassily–Smith '15 Simultaneous Frequency Concentration (`bs15_simultaneous_concentration`):**
With `1` bit per user under pure `ε`-LDP (`0 < ε`), the `bs15Est` histogram estimates ALL
`|V|` frequencies simultaneously within additive count error `η` (`O(√(n log |V|) / ε)`) with
failure probability at most `2 * |V| * exp(-η^2 / (2 * n * ((e^ε + 1)/(e^ε - 1) + 1)^2))`. -/
theorem bs15_simultaneous_concentration {V : Type*} [Fintype V] [DecidableEq V] {n : Nat}
    (hn : 1 ≤ n) (x : Fin n → V) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    let joint := prodSeqProbDist ((V → Bool) × Bool) n (fun i => bs15CoordDist V (x i) ε)
    let B : ℝ := (Real.exp ε + 1) / (Real.exp ε - 1) + 1
    probEvent joint (fun zys => ∃ v : V, η ≤ |bs15Est ε v zys - (freqCount x v : ℝ)|) ≤
      2 * (Fintype.card V : ℝ) * Real.exp (-η ^ 2 / (2 * (n : ℝ) * B ^ 2)) := by
  classical
  intro joint B
  have he : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden2 : 0 < Real.exp ε - 1 := by linarith
  have hden1 : 0 < Real.exp ε + 1 := by linarith
  have hc_pos : 0 < (Real.exp ε + 1) / (Real.exp ε - 1) := div_pos hden1 hden2
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hv_le : ∀ v : V,
      probEvent joint (fun zys => η ≤ |bs15Est ε v zys - (freqCount x v : ℝ)|) ≤
        2 * Real.exp (-η ^ 2 / (2 * (n : ℝ) * B ^ 2)) := by
    intro v
    have hbd : ∀ i : Fin n, ∀ zy : (V → Bool) × Bool,
        |bs15Term ε v zy - expect (bs15CoordDist V (x i) ε) (bs15Term ε v)| ≤ B := by
      intro i zy
      rw [bs15CoordDist_expect_eq V (x i) v hε]
      have hterm : |bs15Term ε v zy| ≤ (Real.exp ε + 1) / (Real.exp ε - 1) := by
        unfold bs15Term radSign
        cases zy.2 <;> cases zy.1 v <;> simp [abs_of_pos hc_pos]
      have hind : |(if x i = v then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have htri := abs_sub (bs15Term ε v zy) (if x i = v then (1 : ℝ) else 0)
      dsimp only [B]
      linarith
    have hhoef := hoeffding_prodSeq_le hn (fun i => bs15CoordDist V (x i) ε)
      (fun _ => bs15Term ε v) hB_pos hη hbd
    refine le_trans (probEvent_mono joint fun zys hzys => ?_) hhoef
    have heq_sum : (∑ i : Fin n, (bs15Term ε v (zys i) -
        expect (bs15CoordDist V (x i) ε) (bs15Term ε v))) =
        bs15Est ε v zys - (freqCount x v : ℝ) := by
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin n, bs15Term ε v (zys i)) = bs15Est ε v zys := rfl
      have h2 : (∑ i : Fin n, expect (bs15CoordDist V (x i) ε) (bs15Term ε v)) =
          (freqCount x v : ℝ) := by
        calc
          (∑ i : Fin n, expect (bs15CoordDist V (x i) ε) (bs15Term ε v))
              = ∑ i : Fin n, (if x i = v then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun i _ => bs15CoordDist_expect_eq V (x i) v hε
          _ = (freqCount x v : ℝ) := by
                unfold freqCount
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, h2]
    rwa [heq_sum]
  calc
    probEvent joint (fun zys => ∃ v : V, η ≤ |bs15Est ε v zys - (freqCount x v : ℝ)|)
        ≤ ∑ v : V, probEvent joint (fun zys => η ≤ |bs15Est ε v zys - (freqCount x v : ℝ)|) :=
          probEvent_exists_fintype_le joint _
    _ ≤ ∑ _v : V, (2 * Real.exp (-η ^ 2 / (2 * (n : ℝ) * B ^ 2))) :=
          Finset.sum_le_sum fun v _ => hv_le v
    _ = 2 * (Fintype.card V : ℝ) * Real.exp (-η ^ 2 / (2 * (n : ℝ) * B ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Dataset adjacency for `n`-user central mechanisms (`DatasetAdj x x'`): `x` and `x'` agree on
all coordinates except at most one user `i₀ : Fin n`. -/
def DatasetAdj {V : Type*} {n : Nat} (x x' : Fin n → V) : Prop :=
  ∃ i₀ : Fin n, ∀ i : Fin n, i ≠ i₀ → x i = x' i

-- Sensitivity 1 of `freqCount x v` under single-user dataset adjacency.
private theorem freqCount_adj_diff_le_one {V : Type*} [DecidableEq V] {n : Nat}
    {x x' : Fin n → V} (hadj : DatasetAdj x x') (v : V) :
    freqCount x v ≤ freqCount x' v + 1 ∧ freqCount x' v ≤ freqCount x v + 1 := by
  rcases hadj with ⟨i₀, hi₀⟩
  let f : (Fin n → V) → Fin n → Nat := fun d i => if d i = v then 1 else 0
  have hsum : ∀ d : Fin n → V, freqCount d v = ∑ i : Fin n, f d i := fun d => by
    unfold freqCount f
    rw [Finset.card_filter]
  have hsplit : ∀ d : Fin n → V, ∑ i : Fin n, f d i =
      f d i₀ + ∑ i ∈ Finset.univ.erase i₀, f d i := fun d =>
    (Finset.add_sum_erase Finset.univ (f d) (Finset.mem_univ i₀)).symm
  have herase : (∑ i ∈ Finset.univ.erase i₀, f x i) =
      ∑ i ∈ Finset.univ.erase i₀, f x' i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    dsimp only [f]
    rw [hi₀ i hne]
  have hf_le1 : ∀ d i, f d i ≤ 1 := fun d i => by dsimp only [f]; split_ifs <;> omega
  have h1 := hf_le1 x i₀
  have h2 := hf_le1 x' i₀
  rw [hsum x, hsum x', hsplit x, hsplit x', herase]
  omega

/-- Central pure `ε`-DP Exponential Mechanism frequency estimator `centralFreqExpMech` on
counts `Fin (n + 1)`: outputs `k` with probability proportional to
`exp(-(ε / 2) * |k - freqCount x v|)`. -/
noncomputable def centralFreqExpMech {V : Type*} [DecidableEq V] {n : Nat}
    (ε : ℝ) (v : V) (x : Fin n → V) : ProbDist (Fin (n + 1)) :=
  let Z : ℝ := ∑ k : Fin (n + 1), Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x v : ℝ)|)
  { p := fun k => Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x v : ℝ)|) / Z
    nonneg := fun k => by
      have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) (Finset.univ_nonempty)
      exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ)
    sum_one := by
      have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) (Finset.univ_nonempty)
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hZ) }

/-- `centralFreqExpMech ε v` satisfies pure `ε`-central DP (`0 ≤ ε`). -/
theorem centralFreqExpMech_isPureDP {V : Type*} [DecidableEq V] {n : Nat}
    {ε : ℝ} (hε : 0 ≤ ε) (v : V) :
    ∀ x x' : Fin n → V, DatasetAdj x x' →
      ∀ k : Fin (n + 1), (centralFreqExpMech ε v x).p k ≤
        Real.exp ε * (centralFreqExpMech ε v x').p k := by
  intro x x' hadj k
  have hdiff := freqCount_adj_diff_le_one hadj v
  have habs : ∀ j : Fin (n + 1),
      |(j : ℝ) - (freqCount x' v : ℝ)| - |(j : ℝ) - (freqCount x v : ℝ)| ≤ 1 ∧
      |(j : ℝ) - (freqCount x v : ℝ)| - |(j : ℝ) - (freqCount x' v : ℝ)| ≤ 1 := fun j => by
    have h1 : (freqCount x v : ℝ) ≤ (freqCount x' v : ℝ) + 1 := by exact_mod_cast hdiff.1
    have h2 : (freqCount x' v : ℝ) ≤ (freqCount x v : ℝ) + 1 := by exact_mod_cast hdiff.2
    have hcd : |(freqCount x v : ℝ) - (freqCount x' v : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha1 := abs_sub_abs_le_abs_sub ((j : ℝ) - (freqCount x' v : ℝ)) ((j : ℝ) - (freqCount x v : ℝ))
    have ha2 := abs_sub_abs_le_abs_sub ((j : ℝ) - (freqCount x v : ℝ)) ((j : ℝ) - (freqCount x' v : ℝ))
    have hd1 : |(j : ℝ) - (freqCount x' v : ℝ) - ((j : ℝ) - (freqCount x v : ℝ))| =
        |(freqCount x v : ℝ) - (freqCount x' v : ℝ)| := by congr 1; ring
    have hd2 : |(j : ℝ) - (freqCount x v : ℝ) - ((j : ℝ) - (freqCount x' v : ℝ))| =
        |(freqCount x v : ℝ) - (freqCount x' v : ℝ)| := by
      rw [show (j : ℝ) - (freqCount x v : ℝ) - ((j : ℝ) - (freqCount x' v : ℝ)) =
        -((freqCount x v : ℝ) - (freqCount x' v : ℝ)) by ring, abs_neg]
    rw [hd1] at ha1; rw [hd2] at ha2; exact ⟨by linarith, by linarith⟩
  let Z : (Fin n → V) → ℝ := fun d =>
    ∑ j : Fin (n + 1), Real.exp (-(ε / 2) * |(j : ℝ) - (freqCount d v : ℝ)|)
  have hZpos : ∀ d, 0 < Z d := fun d => Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hnum : ∀ j : Fin (n + 1),
      Real.exp (-(ε / 2) * |(j : ℝ) - (freqCount x v : ℝ)|) ≤
      Real.exp (ε / 2) * Real.exp (-(ε / 2) * |(j : ℝ) - (freqCount x' v : ℝ)|) := fun j => by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul : (ε / 2) * (|(j : ℝ) - (freqCount x' v : ℝ)| - |(j : ℝ) - (freqCount x v : ℝ)|) ≤ ε / 2 := by
      nlinarith [(habs j).1]
    linarith
  have hnum' : ∀ j : Fin (n + 1),
      Real.exp (-(ε / 2) * |(j : ℝ) - (freqCount x' v : ℝ)|) ≤
      Real.exp (ε / 2) * Real.exp (-(ε / 2) * |(j : ℝ) - (freqCount x v : ℝ)|) := fun j => by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul : (ε / 2) * (|(j : ℝ) - (freqCount x v : ℝ)| - |(j : ℝ) - (freqCount x' v : ℝ)|) ≤ ε / 2 := by
      nlinarith [(habs j).2]
    linarith
  have hZ_le : Z x' ≤ Real.exp (ε / 2) * Z x := by
    dsimp only [Z]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hnum' j
  have hexp_eq : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
    rw [← Real.exp_add]; ring_nf
  unfold centralFreqExpMech
  dsimp only
  change Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x v : ℝ)|) / Z x ≤
      Real.exp ε * (Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x' v : ℝ)|) / Z x')
  rw [div_le_iff₀ (hZpos x)]
  calc
    Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x v : ℝ)|)
        ≤ Real.exp (ε / 2) * Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x' v : ℝ)|) := hnum k
    _ = Real.exp (ε / 2) * ((Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x' v : ℝ)|) / Z x') * Z x') := by
          field_simp [ne_of_gt (hZpos x')]
    _ ≤ Real.exp (ε / 2) *
          ((Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x' v : ℝ)|) / Z x') * (Real.exp (ε / 2) * Z x)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_le ?_) (le_of_lt (Real.exp_pos _))
          exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hZpos x'))
    _ = (Real.exp ε * (Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x' v : ℝ)|) / Z x')) * Z x := by
          rw [hexp_eq]; ring

private theorem expFreq_tail_inj {n c t : Nat} {ε : ℝ} (P : Fin (n + 1) → Prop) [DecidablePred P]
    (g : Fin (n + 1) → Nat) (hg_inj : Set.InjOn g (Finset.univ.filter P))
    (hg_sub : (Finset.univ.filter P).image g ⊆ Finset.range (n + 1))
    (habs : ∀ k, P k → |(k : ℝ) - (c : ℝ)| = ((t + g k : Nat) : ℝ)) :
    (∑ k : Fin (n + 1), if P k then Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) else 0) ≤
      ∑ j ∈ Finset.range (n + 1), (Real.exp (-(ε / 2))) ^ (t + j) := by
  let S := Finset.univ.filter P
  have h1 : (∑ k : Fin (n + 1), if P k then Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) else 0) =
      ∑ k ∈ S, (Real.exp (-(ε / 2))) ^ (t + g k) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [habs k (Finset.mem_filter.mp hk).2, ← Real.exp_nat_mul]; ring_nf
  rw [h1, ← Finset.sum_image (f := fun j => (Real.exp (-(ε / 2))) ^ (t + j)) hg_inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun _ _ _ => pow_nonneg (Real.exp_pos _).le _

/-- **Central DP Achieves `O(1 / ε)` Additive Count Error (`centralFreqExpMech_error_le`):**
For every `0 < ε`, integer radius `t : Nat`, and dataset `x`, the central Exponential Mechanism
has tail probability at most `2 / (1 - exp(-ε/2)) * exp(-(ε/2) * t)` — completely independent of
`n` (`O(1)` count error vs. Local DP `Ω(√n)`). -/
theorem centralFreqExpMech_error_le {V : Type*} [DecidableEq V] {n : Nat}
    {ε : ℝ} (hε : 0 < ε) (v : V) (x : Fin n → V) (t : Nat) :
    probEvent (centralFreqExpMech ε v x) (fun k => (t : ℝ) ≤ |(k : ℝ) - (freqCount x v : ℝ)|) ≤
      (2 / (1 - Real.exp (-(ε / 2)))) * Real.exp (-(ε / 2) * (t : ℝ)) := by
  let c : Nat := freqCount x v
  have hc_le : c ≤ n := by unfold c freqCount; exact (Finset.card_filter_le _ _).trans (by simp)
  let r : ℝ := Real.exp (-(ε / 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : ∀ M : Nat, ∑ j ∈ Finset.range M, r ^ j ≤ 1 / (1 - r) := fun M => by
    have hmul : (1 - r) * ∑ j ∈ Finset.range M, r ^ j = 1 - r ^ M := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [le_div_iff₀ h1r, mul_comm, hmul]; linarith [pow_nonneg hr0.le M]
  have hZ_ge : 1 ≤ ∑ k : Fin (n + 1), Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) := by
    let kc : Fin (n + 1) := ⟨c, Nat.lt_succ_of_le hc_le⟩
    calc (1 : ℝ) = Real.exp (-(ε / 2) * |(kc : ℝ) - (c : ℝ)|) := by simp [kc]
      _ ≤ ∑ k : Fin (n + 1), Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) :=
          Finset.single_le_sum (f := fun k : Fin (n + 1) => Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|))
            (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ kc)
  have hup := expFreq_tail_inj (n := n) (c := c) (t := t) (ε := ε) (fun k => c + t ≤ k.val)
    (fun k => k.val - c - t)
    (fun a ha b hb heq => by
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by dsimp only at heq; omega))
    (fun j hj => by rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩; rw [Finset.mem_range]; omega)
    (fun k hk => by
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : c ≤ k.val)))]
      have hsub : ((k.val - c : ℕ) : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast Nat.cast_sub (by omega : c ≤ k.val)
      have hnat : k.val - c = t + (k.val - c - t) := by omega
      rw [hnat, Nat.cast_add] at hsub; push_cast; linarith)
  have hlo := expFreq_tail_inj (n := n) (c := c) (t := t) (ε := ε) (fun k => k.val + t ≤ c)
    (fun k => c - k.val - t)
    (fun a ha b hb heq => by
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by dsimp only at heq; omega))
    (fun j hj => by rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩; rw [Finset.mem_range]; omega)
    (fun k hk => by
      have hkc : (k : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : k.val ≤ c)
      rw [abs_of_nonpos (sub_nonpos.mpr hkc)]
      have hsub : ((c - k.val : ℕ) : ℝ) = (c : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub (by omega : k.val ≤ c)
      have hnat : c - k.val = t + (c - k.val - t) := by omega
      rw [hnat, Nat.cast_add] at hsub; push_cast; linarith)
  have hcomb : (∑ k : Fin (n + 1), if (t : ℝ) ≤ |(k : ℝ) - (c : ℝ)| then
        Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) else 0) ≤
      (∑ k : Fin (n + 1), if c + t ≤ k.val then Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) else 0) +
      (∑ k : Fin (n + 1), if k.val + t ≤ c then Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ => ?_
    by_cases ht : (t : ℝ) ≤ |(k : ℝ) - (c : ℝ)|
    · have hsp : c + t ≤ k.val ∨ k.val + t ≤ c := by
        rcases le_or_gt c k.val with hck | hkc
        · left; rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hck))] at ht
          exact_mod_cast (by linarith : (c + t : ℝ) ≤ (k : ℝ))
        · right; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hkc.le))] at ht
          exact_mod_cast (by linarith : (k + t : ℝ) ≤ (c : ℝ))
      simp only [ht, ↓reduceIte]; rcases hsp with h1 | h2 <;>
        [simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]] <;>
        split_ifs <;> linarith [Real.exp_pos (-(ε / 2) * |(k : ℝ) - (c : ℝ)|)]
    · simp only [ht, ↓reduceIte]; split_ifs <;> positivity
  have hgeom_t : ∑ j ∈ Finset.range (n + 1), r ^ (t + j) ≤ (1 / (1 - r)) * Real.exp (-(ε / 2) * (t : ℝ)) := by
    calc ∑ j ∈ Finset.range (n + 1), r ^ (t + j)
        = r ^ t * ∑ j ∈ Finset.range (n + 1), r ^ j := by rw [Finset.mul_sum]; simp_rw [pow_add]
      _ ≤ r ^ t * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (hgeom (n + 1)) (pow_nonneg hr0.le t)
      _ = (1 / (1 - r)) * Real.exp (-(ε / 2) * (t : ℝ)) := by dsimp only [r]; rw [← Real.exp_nat_mul]; ring_nf
  have hsplit_sum : (∑ k : Fin (n + 1), if (t : ℝ) ≤ |(k : ℝ) - (c : ℝ)| then
      Real.exp (-(ε / 2) * |(k : ℝ) - (c : ℝ)|) else 0) ≤ (2 / (1 - r)) * Real.exp (-(ε / 2) * (t : ℝ)) := by
    have h2e : 2 * ((1 / (1 - Real.exp (-(ε / 2)))) * Real.exp (-(ε / 2) * (t : ℝ))) =
        (2 / (1 - Real.exp (-(ε / 2)))) * Real.exp (-(ε / 2) * (t : ℝ)) := by ring
    dsimp only [r] at hup hlo hgeom_t ⊢; linarith [hup, hlo, hcomb, hgeom_t, h2e]
  unfold probEvent centralFreqExpMech; dsimp only [c] at hZ_ge hsplit_sum
  calc (∑ k : Fin (n + 1), if (t : ℝ) ≤ |(k : ℝ) - (freqCount x v : ℝ)| then
          Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x v : ℝ)|) /
            (∑ j : Fin (n + 1), Real.exp (-(ε / 2) * |(j : ℝ) - (freqCount x v : ℝ)|)) else 0)
      = (∑ k : Fin (n + 1), if (t : ℝ) ≤ |(k : ℝ) - (freqCount x v : ℝ)| then
            Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x v : ℝ)|) else 0) /
          (∑ j : Fin (n + 1), Real.exp (-(ε / 2) * |(j : ℝ) - (freqCount x v : ℝ)|)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    _ ≤ ∑ k : Fin (n + 1), if (t : ℝ) ≤ |(k : ℝ) - (freqCount x v : ℝ)| then
          Real.exp (-(ε / 2) * |(k : ℝ) - (freqCount x v : ℝ)|) else 0 :=
        div_le_self (Finset.sum_nonneg fun _ _ => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl) hZ_ge
    _ ≤ (2 / (1 - Real.exp (-(ε / 2)))) * Real.exp (-(ε / 2) * (t : ℝ)) := hsplit_sum

end BassilySmithFrequencyOracle

/-! ## Section 3: `Duchi–Jordan–Wainwright '13/'18` Minimax `ε`-LDP Lower Bound -/

section DuchiJordanWainwrightMinimax

-- Pointwise symmetric KL inequality `(a - b) log(a / b) ≤ (a - b)^2 / min a b`.
private theorem mul_log_div_le_sq_div {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    (a - b) * Real.log (a / b) ≤ (a - b) ^ 2 / c := by
  have hap : 0 < a := lt_of_lt_of_le hc ha
  have hbp : 0 < b := lt_of_lt_of_le hc hb
  rcases le_or_gt b a with hba | hab
  · have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos hap hbp)
    have hsub : a / b - 1 = (a - b) / b := by field_simp [ne_of_gt hbp]
    rw [hsub] at hlog
    calc
      (a - b) * Real.log (a / b) ≤ (a - b) * ((a - b) / b) :=
            mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hba)
      _ = (a - b) ^ 2 / b := by ring
      _ ≤ (a - b) ^ 2 / c := div_le_div_of_nonneg_left (sq_nonneg _) hc hb
  · have hswap : (a - b) * Real.log (a / b) = (b - a) * Real.log (b / a) := by
      rw [Real.log_div (ne_of_gt hap) (ne_of_gt hbp), Real.log_div (ne_of_gt hbp) (ne_of_gt hap)]
      ring
    rw [hswap]
    have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hbp hap)
    have hsub : b / a - 1 = (b - a) / a := by field_simp [ne_of_gt hap]
    rw [hsub] at hlog
    calc
      (b - a) * Real.log (b / a) ≤ (b - a) * ((b - a) / a) :=
            mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr (le_of_lt hab))
      _ = (a - b) ^ 2 / a := by ring
      _ ≤ (a - b) ^ 2 / c := div_le_div_of_nonneg_left (sq_nonneg _) hc ha

/-- **Duchi–Jordan–Wainwright '13/'18 Symmetric KL Contraction (`djw_symKL_contraction`):**
For any pure `ε`-LDP local randomizer `R : Z → ProbDist M` (`[Nonempty Z]`, `0 ≤ ε`) and any
two input distributions `P₀, P₁ : ProbDist Z`, the output marginals `Q₀ = bindProbDist P₀ R` and
`Q₁ = bindProbDist P₁ R` satisfy `symKL Q₀ Q₁ ≤ 4 * (exp ε - 1)^2 * TV(P₀, P₁)^2`,
and hence `TV(Q₀, Q₁) ≤ (exp ε - 1) * TV(P₀, P₁)`. -/
theorem djw_symKL_contraction {Z M : Type*} [Fintype Z] [Fintype M] [Nonempty Z]
    (R : Z → ProbDist M) {ε : ℝ} (hLDP : IsPureLDP R ε) (P₀ P₁ : ProbDist Z) :
    let Q₀ := bindProbDist P₀ R
    let Q₁ := bindProbDist P₁ R
    (∀ m, 0 < Q₀.p m → 0 < Q₁.p m) ∧
    (∀ m, 0 < Q₁.p m → 0 < Q₀.p m) ∧
    symKL Q₀ Q₁ ≤ 4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2 ∧
    tvDist Q₀ Q₁ ≤ (Real.exp ε - 1) * tvDist P₀ P₁ := by
  intro Q₀ Q₁
  let z₀ : Z := Classical.arbitrary Z
  let c : M → ℝ := fun m => Finset.univ.inf' Finset.univ_nonempty (fun z => (R z).p m)
  have hc_le : ∀ z m, c m ≤ (R z).p m := fun z m =>
    Finset.inf'_le (fun z => (R z).p m) (Finset.mem_univ z)
  have hc_nn : ∀ m, 0 ≤ c m := fun m => by
    rw [Finset.le_inf'_iff]
    intro z _
    exact (R z).nonneg m
  have hle_exp_c : ∀ z m, (R z).p m ≤ Real.exp ε * c m := fun z m => by
    have hdiv : Real.exp (-ε) * (R z).p m ≤ c m := by
      rw [Finset.le_inf'_iff]
      intro z' _
      have hldp := hLDP.2 z z' m
      rw [Real.exp_neg]
      have hexp : 0 < Real.exp ε := Real.exp_pos ε
      calc
        (Real.exp ε)⁻¹ * (R z).p m ≤ (Real.exp ε)⁻¹ * (Real.exp ε * (R z').p m) :=
              mul_le_mul_of_nonneg_left hldp (inv_nonneg.mpr (le_of_lt hexp))
        _ = (R z').p m := by field_simp [ne_of_gt hexp]
    have hexp : 0 < Real.exp ε := Real.exp_pos ε
    rw [Real.exp_neg] at hdiv
    calc
      (R z).p m = Real.exp ε * ((Real.exp ε)⁻¹ * (R z).p m) := by field_simp [ne_of_gt hexp]
      _ ≤ Real.exp ε * c m := mul_le_mul_of_nonneg_left hdiv (le_of_lt hexp)
  have hQ_ge_c : ∀ (P : ProbDist Z) m, c m ≤ (bindProbDist P R).p m := fun P m => by
    unfold bindProbDist; dsimp only
    calc
      c m = ∑ z : Z, P.p z * c m := by rw [← Finset.sum_mul, P.sum_one, one_mul]
      _ ≤ ∑ z : Z, P.p z * (R z).p m :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hc_le z m) (P.nonneg z)
  have hsupp_zero : ∀ m, c m = 0 → ∀ (P : ProbDist Z), (bindProbDist P R).p m = 0 := by
    intro m hm P
    unfold bindProbDist; dsimp only
    refine Finset.sum_eq_zero fun z _ => ?_
    have hz : (R z).p m = 0 := le_antisymm (by simpa [hm] using hle_exp_c z m) ((R z).nonneg m)
    simp [hz]
  have hsupp01 : ∀ m, 0 < Q₀.p m → 0 < Q₁.p m := fun m hm => by
    by_cases hcm : c m = 0
    · exfalso; linarith [hsupp_zero m hcm P₀]
    · exact lt_of_lt_of_le (lt_of_le_of_ne (hc_nn m) (Ne.symm hcm)) (hQ_ge_c P₁ m)
  have hsupp10 : ∀ m, 0 < Q₁.p m → 0 < Q₀.p m := fun m hm => by
    by_cases hcm : c m = 0
    · exfalso; linarith [hsupp_zero m hcm P₁]
    · exact lt_of_lt_of_le (lt_of_le_of_ne (hc_nn m) (Ne.symm hcm)) (hQ_ge_c P₀ m)
  have hsym_eq : symKL Q₀ Q₁ =
      ∑ m : M, if 0 < c m then (Q₀.p m - Q₁.p m) * Real.log (Q₀.p m / Q₁.p m) else 0 := by
    unfold symKL realKL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hcm : 0 < c m
    · have h0 : 0 < Q₀.p m := lt_of_lt_of_le hcm (hQ_ge_c P₀ m)
      have h1 : 0 < Q₁.p m := lt_of_lt_of_le hcm (hQ_ge_c P₁ m)
      simp only [hcm, h0, h1, ↓reduceIte]
      rw [Real.log_div (ne_of_gt h0) (ne_of_gt h1), Real.log_div (ne_of_gt h1) (ne_of_gt h0)]
      ring
    · have hc0 : c m = 0 := le_antisymm (le_of_not_gt hcm) (hc_nn m)
      have hq0 : Q₀.p m = 0 := hsupp_zero m hc0 P₀
      have hq1 : Q₁.p m = 0 := hsupp_zero m hc0 P₁
      simp [hcm, hq0, hq1]
  have hdiff_pt : ∀ m : M,
      |Q₀.p m - Q₁.p m| ≤ (Real.exp ε - 1) * c m * (2 * tvDist P₀ P₁) := fun m => by
    have hshift : Q₀.p m - Q₁.p m = ∑ z : Z, (P₀.p z - P₁.p z) * ((R z).p m - c m) := by
      unfold Q₀ Q₁ bindProbDist; dsimp only
      calc
        (∑ z : Z, P₀.p z * (R z).p m) - (∑ z : Z, P₁.p z * (R z).p m)
            = ∑ z : Z, (P₀.p z - P₁.p z) * (R z).p m := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = (∑ z : Z, (P₀.p z - P₁.p z) * ((R z).p m - c m)) +
              c m * ∑ z : Z, (P₀.p z - P₁.p z) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ z : Z, (P₀.p z - P₁.p z) * ((R z).p m - c m) := by
              rw [Finset.sum_sub_distrib, P₀.sum_one, P₁.sum_one, sub_self, mul_zero, add_zero]
    rw [hshift]
    calc
      |∑ z : Z, (P₀.p z - P₁.p z) * ((R z).p m - c m)|
          ≤ ∑ z : Z, |(P₀.p z - P₁.p z) * ((R z).p m - c m)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : Z, |P₀.p z - P₁.p z| * ((R z).p m - c m) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hc_le z m))]
      _ ≤ ∑ z : Z, |P₀.p z - P₁.p z| * ((Real.exp ε - 1) * c m) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            linarith [hle_exp_c z m]
      _ = (Real.exp ε - 1) * c m * (2 * tvDist P₀ P₁) := by
            rw [← Finset.sum_mul]
            unfold tvDist
            ring
  have hsym_le : symKL Q₀ Q₁ ≤ 4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2 := by
    rw [hsym_eq]
    calc
      (∑ m : M, if 0 < c m then (Q₀.p m - Q₁.p m) * Real.log (Q₀.p m / Q₁.p m) else 0)
          ≤ ∑ m : M, (4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2) * c m := by
            refine Finset.sum_le_sum fun m _ => ?_
            by_cases hcm : 0 < c m
            · simp only [hcm, ↓reduceIte]
              have h1 := mul_log_div_le_sq_div hcm (hQ_ge_c P₀ m) (hQ_ge_c P₁ m)
              have h2 : (Q₀.p m - Q₁.p m) ^ 2 ≤ ((Real.exp ε - 1) * c m * (2 * tvDist P₀ P₁)) ^ 2 := by
                rw [← sq_abs (Q₀.p m - Q₁.p m)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_pt m) 2
              have h3 : (Q₀.p m - Q₁.p m) ^ 2 / c m ≤
                  ((Real.exp ε - 1) * c m * (2 * tvDist P₀ P₁)) ^ 2 / c m :=
                div_le_div_of_nonneg_right h2 (le_of_lt hcm)
              have hid : ((Real.exp ε - 1) * c m * (2 * tvDist P₀ P₁)) ^ 2 / c m =
                  (4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2) * c m := by
                field_simp [ne_of_gt hcm]
                ring
              linarith
            · simp only [hcm, ↓reduceIte]
              exact mul_nonneg (by positivity) (hc_nn m)
      _ = (4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2) * ∑ m : M, c m :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc
              ∑ m : M, c m ≤ ∑ m : M, Q₀.p m := Finset.sum_le_sum fun m _ => hQ_ge_c P₀ m
              _ = 1 := Q₀.sum_one
      _ = 4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2 := mul_one _
  have hpinsk1 := pinsker_tv_sq_le_realKL Q₀ Q₁ hsupp01
  have hpinsk2 := pinsker_tv_sq_le_realKL Q₁ Q₀ hsupp10
  rw [tvDist_symm Q₁ Q₀] at hpinsk2
  have htv_sq : 4 * (tvDist Q₀ Q₁) ^ 2 ≤ 4 * (Real.exp ε - 1) ^ 2 * (tvDist P₀ P₁) ^ 2 := by
    unfold symKL at hsym_le
    linarith
  have htv_le : tvDist Q₀ Q₁ ≤ (Real.exp ε - 1) * tvDist P₀ P₁ := by
    have hsq : (tvDist Q₀ Q₁) ^ 2 ≤ ((Real.exp ε - 1) * tvDist P₀ P₁) ^ 2 := by nlinarith
    have hrhs_nn : 0 ≤ (Real.exp ε - 1) * tvDist P₀ P₁ :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hLDP.1)) (tvDist_nonneg P₀ P₁)
    nlinarith [tvDist_nonneg Q₀ Q₁, sq_nonneg (tvDist Q₀ Q₁ - (Real.exp ε - 1) * tvDist P₀ P₁)]
  exact ⟨hsupp01, hsupp10, hsym_le, htv_le⟩

-- One-round KL chain rule for `Fin (r + 1) → M` prefix extension.
private theorem realKL_extendPrefix {M : Type*} [Fintype M] (r : Nat)
    (P₀ P₁ : ProbDist (Fin r → M)) (K₀ K₁ : (Fin r → M) → ProbDist M)
    (hsuppP : ∀ h, 0 < P₀.p h → 0 < P₁.p h)
    (hsuppK : ∀ h m, 0 < (K₀ h).p m → 0 < (K₁ h).p m) :
    let e : (Fin (r + 1) → M) ≃ (Fin r → M) × M :=
      { toFun := fun f => (fun i => f i.castSucc, f ⟨r, Nat.lt_succ_self r⟩)
        invFun := fun p i => if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2
        left_inv := fun f => funext fun i => by
          by_cases hi : i.val < r
          · simp [hi]
          · have heq : i = ⟨r, Nat.lt_succ_self r⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
            subst heq; simp
        right_inv := fun ⟨g, m⟩ => by ext i <;> simp }
    let Q₀ : ProbDist (Fin (r + 1) → M) :=
      { p := fun f => P₀.p (e f).1 * (K₀ (e f).1).p (e f).2
        nonneg := fun f => mul_nonneg (P₀.nonneg _) ((K₀ _).nonneg _)
        sum_one := by
          rw [Fintype.sum_equiv e (fun f => P₀.p (e f).1 * (K₀ (e f).1).p (e f).2)
            (fun p => P₀.p p.1 * (K₀ p.1).p p.2) (fun _ => rfl), Fintype.sum_prod_type]
          calc
            (∑ h : Fin r → M, ∑ m : M, P₀.p h * (K₀ h).p m)
                = ∑ h : Fin r → M, P₀.p h * ∑ m : M, (K₀ h).p m := by
                  refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ h : Fin r → M, P₀.p h := by
                  refine Finset.sum_congr rfl fun h _ => by rw [(K₀ h).sum_one, mul_one]
            _ = 1 := P₀.sum_one }
    let Q₁ : ProbDist (Fin (r + 1) → M) :=
      { p := fun f => P₁.p (e f).1 * (K₁ (e f).1).p (e f).2
        nonneg := fun f => mul_nonneg (P₁.nonneg _) ((K₁ _).nonneg _)
        sum_one := by
          rw [Fintype.sum_equiv e (fun f => P₁.p (e f).1 * (K₁ (e f).1).p (e f).2)
            (fun p => P₁.p p.1 * (K₁ p.1).p p.2) (fun _ => rfl), Fintype.sum_prod_type]
          calc
            (∑ h : Fin r → M, ∑ m : M, P₁.p h * (K₁ h).p m)
                = ∑ h : Fin r → M, P₁.p h * ∑ m : M, (K₁ h).p m := by
                  refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ h : Fin r → M, P₁.p h := by
                  refine Finset.sum_congr rfl fun h _ => by rw [(K₁ h).sum_one, mul_one]
            _ = 1 := P₁.sum_one }
    (∀ f, 0 < Q₀.p f → 0 < Q₁.p f) ∧
    realKL Q₀ Q₁ = realKL P₀ P₁ + expect P₀ (fun h => realKL (K₀ h) (K₁ h)) := by
  intro e Q₀ Q₁
  have hsuppQ : ∀ f, 0 < Q₀.p f → 0 < Q₁.p f := fun f hf => by
    dsimp only [Q₀, Q₁] at hf ⊢
    rcases mul_pos_iff.mp hf with ⟨hp0, hk0⟩ | ⟨hp_neg, _⟩
    · exact mul_pos (hsuppP _ hp0) (hsuppK _ _ hk0)
    · exfalso; linarith [P₀.nonneg (e f).1]
  refine ⟨hsuppQ, ?_⟩
  unfold realKL expect
  rw [Fintype.sum_equiv e
    (fun f => if 0 < Q₀.p f then Q₀.p f * Real.log (Q₀.p f / Q₁.p f) else 0)
    (fun p => if 0 < P₀.p p.1 * (K₀ p.1).p p.2 then
      (P₀.p p.1 * (K₀ p.1).p p.2) * Real.log ((P₀.p p.1 * (K₀ p.1).p p.2) /
        (P₁.p p.1 * (K₁ p.1).p p.2)) else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  calc
    (∑ h : Fin r → M, ∑ m : M, if 0 < P₀.p h * (K₀ h).p m then
        (P₀.p h * (K₀ h).p m) * Real.log ((P₀.p h * (K₀ h).p m) / (P₁.p h * (K₁ h).p m)) else 0)
        = ∑ h : Fin r → M,
            ((if 0 < P₀.p h then P₀.p h * Real.log (P₀.p h / P₁.p h) else 0) +
              P₀.p h * ∑ m : M, if 0 < (K₀ h).p m then
                (K₀ h).p m * Real.log ((K₀ h).p m / (K₁ h).p m) else 0) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hp : 0 < P₀.p h
          · have hp1 : 0 < P₁.p h := hsuppP h hp
            have hterm : ∀ m : M,
                (if 0 < P₀.p h * (K₀ h).p m then
                  (P₀.p h * (K₀ h).p m) * Real.log ((P₀.p h * (K₀ h).p m) /
                    (P₁.p h * (K₁ h).p m)) else 0) =
                (K₀ h).p m * (P₀.p h * Real.log (P₀.p h / P₁.p h)) +
                  P₀.p h * (if 0 < (K₀ h).p m then
                    (K₀ h).p m * Real.log ((K₀ h).p m / (K₁ h).p m) else 0) := fun m => by
              by_cases hm : 0 < (K₀ h).p m
              · have hm1 : 0 < (K₁ h).p m := hsuppK h m hm
                have hmul : 0 < P₀.p h * (K₀ h).p m := mul_pos hp hm
                simp only [hm, hmul, ↓reduceIte]
                have hdiv : (P₀.p h * (K₀ h).p m) / (P₁.p h * (K₁ h).p m) =
                    (P₀.p h / P₁.p h) * ((K₀ h).p m / (K₁ h).p m) := by
                  field_simp [ne_of_gt hp1, ne_of_gt hm1]
                rw [hdiv, Real.log_mul (ne_of_gt (div_pos hp hp1)) (ne_of_gt (div_pos hm hm1))]
                ring
              · have hm0 : (K₀ h).p m = 0 := le_antisymm (le_of_not_gt hm) ((K₀ h).nonneg m)
                simp [hm0]
            rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_add_distrib, ← Finset.sum_mul,
              (K₀ h).sum_one, one_mul, ← Finset.mul_sum]
            simp only [hp, ↓reduceIte]
          · have hp0 : P₀.p h = 0 := le_antisymm (le_of_not_gt hp) (P₀.nonneg h)
            simp [hp0]
    _ = (∑ h : Fin r → M, if 0 < P₀.p h then P₀.p h * Real.log (P₀.p h / P₁.p h) else 0) +
          ∑ h : Fin r → M, P₀.p h * ∑ m : M, if 0 < (K₀ h).p m then
            (K₀ h).p m * Real.log ((K₀ h).p m / (K₁ h).p m) else 0 := Finset.sum_add_distrib.trans rfl

/-- **Adaptive KL Chain Rule for `AdaptiveLDPProtocol` (`djw_adaptive_kl_chain_rule`):**
Under any `n`-round adaptive pure `ε`-LDP protocol `P` (`[Nonempty Z]`, `IsPureLDPProtocol P ε`),
`KL(P(D₀) ‖ P(D₁)) ≤ 4 * n * (e^ε - 1)^2 * TV(D₀, D₁)^2`, so
`TV(P(D₀), P(D₁)) ≤ √(2 n) * (e^ε - 1) * TV(D₀, D₁)`. -/
theorem djw_adaptive_kl_chain_rule {Z M H : Type*} [Fintype Z] [Fintype M] [Nonempty Z]
    (P : AdaptiveLDPProtocol Z M H) {ε : ℝ} (hPure : IsPureLDPProtocol P ε)
    (D₀ D₁ : ProbDist Z) :
    let Q₀ := runProtocolDist P D₀
    let Q₁ := runProtocolDist P D₁
    realKL Q₀ Q₁ ≤ 4 * (P.rounds : ℝ) * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2 ∧
    tvDist Q₀ Q₁ ≤ Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) * tvDist D₀ D₁ := by
  have hpref : ∀ (r : Nat) (hr : r ≤ P.rounds),
      (∀ hist, 0 < (runProtocolPrefix P D₀ r hr).p hist → 0 < (runProtocolPrefix P D₁ r hr).p hist) ∧
      realKL (runProtocolPrefix P D₀ r hr) (runProtocolPrefix P D₁ r hr) ≤
        4 * (r : ℝ) * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2 := by
    intro r
    induction r with
    | zero =>
        intro hr
        have hsupp0 : ∀ hist : Fin 0 → M, 0 < (runProtocolPrefix P D₀ 0 hr).p hist →
            0 < (runProtocolPrefix P D₁ 0 hr).p hist := fun hist _ => by
          rw [runProtocolPrefix_zero_p]; exact zero_lt_one
        have hkl0 : realKL (runProtocolPrefix P D₀ 0 hr) (runProtocolPrefix P D₁ 0 hr) = 0 := by
          unfold realKL
          refine Finset.sum_eq_zero fun hist _ => ?_
          rw [runProtocolPrefix_zero_p, runProtocolPrefix_zero_p, div_one, Real.log_one, mul_zero]
          simp
        refine ⟨hsupp0, ?_⟩
        rw [hkl0]
        positivity
    | succ r ih =>
        intro hr
        obtain ⟨hsupp_prev, hkl_prev⟩ := ih (Nat.le_of_succ_le hr)
        let jr : Fin P.rounds := ⟨r, hr⟩
        let K₀ : (Fin r → M) → ProbDist M := fun hist => bindProbDist D₀ (P.randomizer jr hist)
        let K₁ : (Fin r → M) → ProbDist M := fun hist => bindProbDist D₁ (P.randomizer jr hist)
        have hstep : ∀ hist : Fin r → M,
            (∀ m, 0 < (K₀ hist).p m → 0 < (K₁ hist).p m) ∧
            realKL (K₀ hist) (K₁ hist) ≤ 4 * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2 := fun hist => by
          have hd := djw_symKL_contraction (P.randomizer jr hist) (hPure.2 jr hist) D₀ D₁
          have hnn : 0 ≤ realKL (K₁ hist) (K₀ hist) := realKL_nonneg (K₁ hist) (K₀ hist) hd.2.1
          have hsym := hd.2.2.1
          unfold symKL at hsym
          exact ⟨hd.1, by linarith⟩
        have hchain := realKL_extendPrefix r
          (runProtocolPrefix P D₀ r (Nat.le_of_succ_le hr))
          (runProtocolPrefix P D₁ r (Nat.le_of_succ_le hr)) K₀ K₁ hsupp_prev (fun h => (hstep h).1)
        have hp0 : ∀ f, (runProtocolPrefix P D₀ (r + 1) hr).p f =
            (runProtocolPrefix P D₀ r (Nat.le_of_succ_le hr)).p (fun i => f i.castSucc) *
              (K₀ (fun i => f i.castSucc)).p (f ⟨r, Nat.lt_succ_self r⟩) := fun f =>
          runProtocolPrefix_succ_p P D₀ r hr f
        have hp1 : ∀ f, (runProtocolPrefix P D₁ (r + 1) hr).p f =
            (runProtocolPrefix P D₁ r (Nat.le_of_succ_le hr)).p (fun i => f i.castSucc) *
              (K₁ (fun i => f i.castSucc)).p (f ⟨r, Nat.lt_succ_self r⟩) := fun f =>
          runProtocolPrefix_succ_p P D₁ r hr f
        have hsupp_next : ∀ f, 0 < (runProtocolPrefix P D₀ (r + 1) hr).p f →
            0 < (runProtocolPrefix P D₁ (r + 1) hr).p f := fun f hf => by
          rw [hp0 f] at hf
          rw [hp1 f]
          exact hchain.1 f hf
        have hkl_eq : realKL (runProtocolPrefix P D₀ (r + 1) hr)
            (runProtocolPrefix P D₁ (r + 1) hr) =
            realKL (runProtocolPrefix P D₀ r (Nat.le_of_succ_le hr))
              (runProtocolPrefix P D₁ r (Nat.le_of_succ_le hr)) +
            expect (runProtocolPrefix P D₀ r (Nat.le_of_succ_le hr))
              (fun h => realKL (K₀ h) (K₁ h)) := by
          rw [← hchain.2]
          unfold realKL
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hp0 f, hp1 f]
          rfl
        have hexp_le : expect (runProtocolPrefix P D₀ r (Nat.le_of_succ_le hr))
            (fun h => realKL (K₀ h) (K₁ h)) ≤
            4 * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2 := by
          unfold expect
          calc
            (∑ h : Fin r → M, (runProtocolPrefix P D₀ r (Nat.le_of_succ_le hr)).p h *
                realKL (K₀ h) (K₁ h))
                ≤ ∑ h : Fin r → M, (runProtocolPrefix P D₀ r (Nat.le_of_succ_le hr)).p h *
                    (4 * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2) :=
                  Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hstep h).2
                    ((runProtocolPrefix P D₀ r _).nonneg h)
            _ = 4 * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2 := by
                  rw [← Finset.sum_mul, (runProtocolPrefix P D₀ r _).sum_one, one_mul]
        refine ⟨hsupp_next, ?_⟩
        rw [hkl_eq]
        have hcast : ((r + 1 : Nat) : ℝ) = (r : ℝ) + 1 := by exact_mod_cast rfl
        rw [hcast]
        linarith
  obtain ⟨hsupp, hkl⟩ := hpref P.rounds le_rfl
  change realKL (runProtocolDist P D₀) (runProtocolDist P D₁) ≤ _ at hkl
  have hpinsk := pinsker_tv_sq_le_realKL (runProtocolDist P D₀) (runProtocolDist P D₁) hsupp
  have hsq : (tvDist (runProtocolDist P D₀) (runProtocolDist P D₁)) ^ 2 ≤
      (Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) * tvDist D₀ D₁) ^ 2 := by
    have hnn : 0 ≤ 2 * (P.rounds : ℝ) := by positivity
    calc
      (tvDist (runProtocolDist P D₀) (runProtocolDist P D₁)) ^ 2
          ≤ 2 * (P.rounds : ℝ) * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2 := by linarith
      _ = (Real.sqrt (2 * (P.rounds : ℝ))) ^ 2 * (Real.exp ε - 1) ^ 2 * (tvDist D₀ D₁) ^ 2 := by
            rw [Real.sq_sqrt hnn]
      _ = (Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) * tvDist D₀ D₁) ^ 2 := by ring
  have htv_nn : 0 ≤ tvDist (runProtocolDist P D₀) (runProtocolDist P D₁) := tvDist_nonneg _ _
  have hrhs_nn : 0 ≤ Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) * tvDist D₀ D₁ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.one_le_exp hPure.1)))
      (tvDist_nonneg _ _)
  exact ⟨hkl, (sq_le_sq₀ htv_nn hrhs_nn).mp hsq⟩

/-- Bernoulli probability distribution `bernProbDist p` on `Bool` (`p ∈ [0, 1]`). -/
noncomputable def bernProbDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bool where
  p b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by rw [Fintype.sum_bool]; simp

/-- **Duchi–Jordan–Wainwright '13/'18 Le Cam Minimax Lower Bound (`djw_le_cam_minimax_lower_bound`):**
For any `n`-round adaptive pure `ε`-LDP protocol `P` (`0 < ε`, `1 ≤ n`), any transcript estimator
`est : (Fin P.rounds → M) → ℝ`, and any bias `Δ ∈ [0, 1/4]` satisfying
`2 * Δ * √(2 n) * (e^ε - 1) ≤ 1 / 4`, there exists a pair `D₀ = Bern(1/2 + Δ)`,
`D₁ = Bern(1/2 - Δ)` such that at least one suffers `≥ Δ` estimation error with probability at
least `3 / 8` (`> 1 / 3`). Taking `Δ = min(1/4, 1 / (8 √(2n) (e^ε - 1)))` forces
`Ω(1 / (√n (e^ε - 1)))` frequency error and `Ω(√n / (e^ε - 1))` additive count error. -/
theorem djw_le_cam_minimax_lower_bound {M H : Type*} [Fintype M]
    (P : AdaptiveLDPProtocol Bool M H) {ε Δ : ℝ} (hPure : IsPureLDPProtocol P ε)
    (hΔ0 : 0 ≤ Δ) (hΔ4 : Δ ≤ 1 / 4)
    (hRate : 2 * Δ * Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) ≤ 1 / 4)
    (est : (Fin P.rounds → M) → ℝ) :
    let D₀ := bernProbDist (1 / 2 + Δ) (by linarith) (by linarith)
    let D₁ := bernProbDist (1 / 2 - Δ) (by linarith) (by linarith)
    (3 / 8 : ℝ) ≤ probEvent (runProtocolDist P D₀) (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|) ∨
    (3 / 8 : ℝ) ≤ probEvent (runProtocolDist P D₁) (fun τ => Δ ≤ |est τ - (1 / 2 - Δ)|) := by
  intro D₀ D₁
  have htv_base : tvDist D₀ D₁ = 2 * Δ := by
    unfold tvDist D₀ D₁ bernProbDist
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (1 / 2 + Δ - (1 / 2 - Δ)) = 2 * Δ by ring,
      show (1 - (1 / 2 + Δ) - (1 - (1 / 2 - Δ))) = -(2 * Δ) by ring,
      abs_neg, abs_of_nonneg (by linarith)]
    ring
  have hchain := (djw_adaptive_kl_chain_rule P hPure D₀ D₁).2
  rw [htv_base] at hchain
  have htv_out : tvDist (runProtocolDist P D₀) (runProtocolDist P D₁) ≤ 1 / 4 := by
    have heq : Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) * (2 * Δ) =
        2 * Δ * Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) := by ring
    linarith
  have hdisj : ∀ τ : Fin P.rounds → M,
      ¬ (|est τ - (1 / 2 + Δ)| < Δ) ∨ ¬ (|est τ - (1 / 2 - Δ)| < Δ) := fun τ => by
    by_contra hboth
    push Not at hboth
    rcases abs_lt.mp hboth.1 with ⟨h1, _⟩
    rcases abs_lt.mp hboth.2 with ⟨_, h2⟩
    linarith
  have hmono : probEvent (runProtocolDist P D₁) (fun τ => |est τ - (1 / 2 + Δ)| < Δ) ≤
      probEvent (runProtocolDist P D₁) (fun τ => Δ ≤ |est τ - (1 / 2 - Δ)|) := by
    refine probEvent_mono _ fun τ hτ => ?_
    rcases hdisj τ with h1 | h2
    · exact absurd hτ h1
    · exact le_of_not_gt h2
  have htv_ev := tvDist_probEvent_le (runProtocolDist P D₀) (runProtocolDist P D₁)
    (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|)
  have hnot0 := probEvent_not (runProtocolDist P D₀) (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|)
  have hlt0 : probEvent (runProtocolDist P D₀) (fun τ => |est τ - (1 / 2 + Δ)| < Δ) =
      1 - probEvent (runProtocolDist P D₀) (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|) := by
    have heq : probEvent (runProtocolDist P D₀) (fun τ => |est τ - (1 / 2 + Δ)| < Δ) =
        probEvent (runProtocolDist P D₀) (fun τ => ¬ (Δ ≤ |est τ - (1 / 2 + Δ)|)) := by
      unfold probEvent; refine Finset.sum_congr rfl fun τ _ => by simp only [not_le]
    rw [heq, hnot0]
  have hnot1 := probEvent_not (runProtocolDist P D₁) (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|)
  have hlt1 : probEvent (runProtocolDist P D₁) (fun τ => |est τ - (1 / 2 + Δ)| < Δ) =
      1 - probEvent (runProtocolDist P D₁) (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|) := by
    have heq : probEvent (runProtocolDist P D₁) (fun τ => |est τ - (1 / 2 + Δ)| < Δ) =
        probEvent (runProtocolDist P D₁) (fun τ => ¬ (Δ ≤ |est τ - (1 / 2 + Δ)|)) := by
      unfold probEvent; refine Finset.sum_congr rfl fun τ _ => by simp only [not_le]
    rw [heq, hnot1]
  have htv_diff := abs_le.mp htv_ev
  have hsum_ge : 3 / 4 ≤
      probEvent (runProtocolDist P D₀) (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|) +
      probEvent (runProtocolDist P D₁) (fun τ => Δ ≤ |est τ - (1 / 2 - Δ)|) := by
    linarith [hmono, hlt1]
  by_contra hboth_lt
  push Not at hboth_lt
  linarith

end DuchiJordanWainwrightMinimax

/-! ## Section 4: `MMPRTV '10` Two-Party Pure-`ε`-DP Lower Bounds -/

section MMPRTVTwoPartyDP

/-- Interactive `rounds`-round two-party protocol over `F2Vec n`: in round `r`, if `isAlice r`
is `true`, Alice samples from `aliceStep r x hist`, otherwise Bob samples from `bobStep r y hist`. -/
structure TwoPartyProtocol (n : Nat) (M : Type*) [Fintype M] where
  -- Total number of communication rounds.
  rounds : Nat
  -- Speaker schedule (`true` = Alice, `false` = Bob).
  isAlice : Fin rounds → Bool
  -- Alice's randomized next-message kernel given her input `x` and transcript prefix.
  aliceStep : (r : Fin rounds) → F2Vec n → (Fin r → M) → ProbDist M
  -- Bob's randomized next-message kernel given his input `y` and transcript prefix.
  bobStep : (r : Fin rounds) → F2Vec n → (Fin r → M) → ProbDist M

-- Single-round step distribution of `P` on fixed inputs `(x, y)`.
private noncomputable def twoPartyKernel {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (r : Fin P.rounds) (x y : F2Vec n) (hist : Fin r → M) :
    ProbDist M :=
  if P.isAlice r then P.aliceStep r x hist else P.bobStep r y hist

-- Extend transcript prefix `hist : Fin r → M` by one message drawn from `marg : ProbDist M`.
private noncomputable def extendTwoPartyHist {M : Type*} [Fintype M] (r : Nat)
    (hist : Fin r → M) (marg : ProbDist M) : ProbDist (Fin (r + 1) → M) :=
  letI : DecidableEq (Fin r → M) := Classical.decEq _
  { p := fun f => if (fun i : Fin r => f i.castSucc) = hist then
        marg.p (f ⟨r, Nat.lt_succ_self r⟩) else 0
    nonneg := fun f => by split_ifs; exact marg.nonneg _; exact le_rfl
    sum_one := by
      let e : (Fin (r + 1) → M) ≃ (Fin r → M) × M :=
        { toFun := fun f => (fun i => f i.castSucc, f ⟨r, Nat.lt_succ_self r⟩)
          invFun := fun p i => if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2
          left_inv := fun f => funext fun i => by
            by_cases hi : i.val < r
            · simp [hi]
            · have heq : i = ⟨r, Nat.lt_succ_self r⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
              subst heq; simp
          right_inv := fun ⟨g, m⟩ => by ext i <;> simp }
      rw [Fintype.sum_equiv e
        (fun f => if (fun i : Fin r => f i.castSucc) = hist then
          marg.p (f ⟨r, Nat.lt_succ_self r⟩) else 0)
        (fun p => if p.1 = hist then marg.p p.2 else 0) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp [marg.sum_one] }

/-- Prefix transcript distribution after `r ≤ P.rounds` rounds on inputs `(x, y)`. -/
noncomputable def runTwoPartyPrefix {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (x y : F2Vec n) :
    (r : Nat) → r ≤ P.rounds → ProbDist (Fin r → M)
  | 0, _ => seqZeroProbDist M
  | r + 1, hr =>
      let prev := runTwoPartyPrefix P x y r (Nat.le_of_succ_le hr)
      let jr : Fin P.rounds := ⟨r, hr⟩
      bindProbDist prev fun hist => extendTwoPartyHist r hist (twoPartyKernel P jr x y hist)

/-- Full transcript distribution `runTwoParty P x y` of two-party protocol `P`. -/
noncomputable def runTwoParty {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (x y : F2Vec n) : ProbDist (Fin P.rounds → M) :=
  runTwoPartyPrefix P x y P.rounds le_rfl

/-- Alice's product likelihood factor `aliceLik P x τ` over Alice-owned rounds in `P`. -/
noncomputable def aliceLik {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (x : F2Vec n) (τ : Fin P.rounds → M) : ℝ :=
  ∏ r : Fin P.rounds,
    if P.isAlice r then (P.aliceStep r x (fun i => τ ⟨i.val, lt_trans i.isLt r.isLt⟩)).p (τ r)
    else 1

/-- Bob's product likelihood factor `bobLik P y τ` over Bob-owned rounds in `P`. -/
noncomputable def bobLik {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (y : F2Vec n) (τ : Fin P.rounds → M) : ℝ :=
  ∏ r : Fin P.rounds,
    if P.isAlice r then 1
    else (P.bobStep r y (fun i => τ ⟨i.val, lt_trans i.isLt r.isLt⟩)).p (τ r)

-- Alice's prefix likelihood factor up to `r ≤ P.rounds`.
private noncomputable def alicePrefixLik {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (x : F2Vec n) :
    (r : Nat) → r ≤ P.rounds → (Fin r → M) → ℝ
  | 0, _, _ => 1
  | r + 1, hr, τ =>
      alicePrefixLik P x r (Nat.le_of_succ_le hr) (fun i => τ i.castSucc) *
      if P.isAlice ⟨r, hr⟩ then
        (P.aliceStep ⟨r, hr⟩ x (fun i => τ ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self r)⟩)).p
          (τ ⟨r, Nat.lt_succ_self r⟩)
      else 1

-- Bob's prefix likelihood factor up to `r ≤ P.rounds`.
private noncomputable def bobPrefixLik {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (y : F2Vec n) :
    (r : Nat) → r ≤ P.rounds → (Fin r → M) → ℝ
  | 0, _, _ => 1
  | r + 1, hr, τ =>
      bobPrefixLik P y r (Nat.le_of_succ_le hr) (fun i => τ i.castSucc) *
      if P.isAlice ⟨r, hr⟩ then 1
      else (P.bobStep ⟨r, hr⟩ y (fun i => τ ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self r)⟩)).p
        (τ ⟨r, Nat.lt_succ_self r⟩)

private theorem runTwoPartyPrefix_succ_p {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (x y : F2Vec n) (r : Nat) (hr : r + 1 ≤ P.rounds)
    (τ : Fin (r + 1) → M) :
    (runTwoPartyPrefix P x y (r + 1) hr).p τ =
      (runTwoPartyPrefix P x y r (Nat.le_of_succ_le hr)).p (fun i => τ i.castSucc) *
        (twoPartyKernel P ⟨r, hr⟩ x y (fun i => τ i.castSucc)).p (τ ⟨r, Nat.lt_succ_self r⟩) := by
  unfold runTwoPartyPrefix bindProbDist extendTwoPartyHist; dsimp only
  rw [Finset.sum_eq_single (fun i : Fin r => τ i.castSucc)]
  · split_ifs with heq
    · cases r <;> rfl
    · exact absurd rfl heq
  · intro _ _ hne; split_ifs with heq <;> [exact absurd heq.symm hne; simp]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem alicePrefixLik_full {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (x : F2Vec n) :
    ∀ (r : Nat) (hr : r ≤ P.rounds) (τ : Fin r → M),
      alicePrefixLik P x r hr τ =
        ∏ j : Fin r,
          if P.isAlice ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ then
            (P.aliceStep ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ x
              (fun i => τ ⟨i.val, lt_trans i.isLt j.isLt⟩)).p (τ j)
          else 1
  | 0, _, _ => by simp [alicePrefixLik]
  | r + 1, hr, τ => by
      have ih := alicePrefixLik_full P x r (Nat.le_of_succ_le hr) (fun i => τ i.castSucc)
      dsimp only [alicePrefixLik]; rw [ih, Fin.prod_univ_castSucc]; rfl

private theorem bobPrefixLik_full {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (y : F2Vec n) :
    ∀ (r : Nat) (hr : r ≤ P.rounds) (τ : Fin r → M),
      bobPrefixLik P y r hr τ =
        ∏ j : Fin r,
          if P.isAlice ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ then 1
          else
            (P.bobStep ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ y
              (fun i => τ ⟨i.val, lt_trans i.isLt j.isLt⟩)).p (τ j)
  | 0, _, _ => by simp [bobPrefixLik]
  | r + 1, hr, τ => by
      have ih := bobPrefixLik_full P y r (Nat.le_of_succ_le hr) (fun i => τ i.castSucc)
      dsimp only [bobPrefixLik]; rw [ih, Fin.prod_univ_castSucc]; rfl

/-- **MMPRTV '10 Rectangle Conditional Factorization (`twoParty_rect_factorization`):**
For every two-party interactive protocol `P`, transcript probability factors identically as a
product rectangle `(runTwoParty P x y).p τ = aliceLik P x τ * bobLik P y τ`. -/
theorem twoParty_rect_factorization {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (x y : F2Vec n) (τ : Fin P.rounds → M) :
    (runTwoParty P x y).p τ = aliceLik P x τ * bobLik P y τ := by
  have hpref : ∀ (r : Nat) (hr : r ≤ P.rounds) (σ : Fin r → M),
      (runTwoPartyPrefix P x y r hr).p σ = alicePrefixLik P x r hr σ * bobPrefixLik P y r hr σ := by
    intro r; induction r with
    | zero => intro hr σ; simp [runTwoPartyPrefix, seqZeroProbDist, alicePrefixLik, bobPrefixLik]
    | succ r ih =>
        intro hr σ; rw [runTwoPartyPrefix_succ_p, ih (Nat.le_of_succ_le hr)]
        dsimp only [alicePrefixLik, bobPrefixLik, twoPartyKernel]
        by_cases ha : P.isAlice ⟨r, hr⟩
        · simp only [ha, ↓reduceIte]
          have hsub : (fun i : Fin r => σ ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self r)⟩) =
              fun i : Fin r => σ i.castSucc := rfl
          rw [hsub]; ring
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          have hsub : (fun i : Fin r => σ ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self r)⟩) =
              fun i : Fin r => σ i.castSucc := rfl
          rw [hsub]; ring
  have h0 := hpref P.rounds le_rfl τ; rw [alicePrefixLik_full, bobPrefixLik_full] at h0; exact h0

/-- Pure `ε`-DP property for an interactive two-party protocol (`IsTwoPartyPureDP P ε`):
flipping a single coordinate of Alice's input `x` changes `aliceLik P x τ` by at most `e^ε`,
and flipping a single coordinate of Bob's input `y` changes `bobLik P y τ` by at most `e^ε`. -/
def IsTwoPartyPureDP {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
  (∀ (i : Fin n) (x : F2Vec n) (τ : Fin P.rounds → M),
    aliceLik P x τ ≤ Real.exp ε * aliceLik P (f2Add x (f2Unit n i)) τ) ∧
  (∀ (i : Fin n) (y : F2Vec n) (τ : Fin P.rounds → M),
    bobLik P y τ ≤ Real.exp ε * bobLik P (f2Add y (f2Unit n i)) τ)

/-- `q`-Santha–Vazirani (SV) source on `F2Vec n`: every coordinate conditioned on the remaining
`n - 1` coordinates has probability bounded in `[q, 1 - q]` (`0 < q ≤ 1 / 2`). -/
def IsSVSource {n : Nat} (P : ProbDist (F2Vec n)) (q : ℝ) : Prop :=
  0 < q ∧ q ≤ 1 / 2 ∧
  ∀ (i : Fin n) (x : F2Vec n), q * (P.p x + P.p (f2Add x (f2Unit n i))) ≤ P.p x

/-- Upper conditional bound `(1 - q) * (P(x) + P(x ⊕ e_i)) ≥ P(x)` for any `q`-SV source. -/
theorem isSVSource_upper {n : Nat} {P : ProbDist (F2Vec n)} {q : ℝ} (hSV : IsSVSource P q)
    (i : Fin n) (x : F2Vec n) :
    P.p x ≤ (1 - q) * (P.p x + P.p (f2Add x (f2Unit n i))) := by
  have h1 := hSV.2.2 i (f2Add x (f2Unit n i))
  rw [f2Add_assoc, f2Add_self, f2Add_zero_right] at h1
  linarith

/-- Compositional criterion for `IsTwoPartyPureDP`: round-wise `(εA r)` / `(εB r)` pure DP
with `∑ εA r ≤ ε` and `∑ εB r ≤ ε` implies `IsTwoPartyPureDP P ε`. -/
theorem isTwoPartyPureDP_of_roundDP {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) {ε : ℝ} (hε : 0 ≤ ε)
    (εA εB : Fin P.rounds → ℝ)
    (_hA_nn : ∀ r, 0 ≤ εA r) (_hB_nn : ∀ r, 0 ≤ εB r)
    (hA_sum : (∑ r : Fin P.rounds, if P.isAlice r then εA r else 0) ≤ ε)
    (hB_sum : (∑ r : Fin P.rounds, if P.isAlice r then 0 else εB r) ≤ ε)
    (hA_step : ∀ r x x' hist m,
      (P.aliceStep r x hist).p m ≤ Real.exp (εA r) * (P.aliceStep r x' hist).p m)
    (hB_step : ∀ r y y' hist m,
      (P.bobStep r y hist).p m ≤ Real.exp (εB r) * (P.bobStep r y' hist).p m) :
    IsTwoPartyPureDP P ε := by
  refine ⟨hε, fun i x τ => ?_, fun i y τ => ?_⟩
  · have hterm : ∀ r : Fin P.rounds,
        (if P.isAlice r then
            (P.aliceStep r x (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)
          else 1) ≤
        Real.exp (if P.isAlice r then εA r else 0) *
          (if P.isAlice r then
            (P.aliceStep r (f2Add x (f2Unit n i))
              (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)
          else 1) := fun r => by
      by_cases ha : P.isAlice r
      · simp only [ha, ↓reduceIte]; exact hA_step r x (f2Add x (f2Unit n i)) _ (τ r)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Real.exp_zero, mul_one, le_refl]
    unfold aliceLik
    have hprod_le : (∏ r : Fin P.rounds,
        if P.isAlice r then
          (P.aliceStep r x (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)
        else 1) ≤
        ∏ r : Fin P.rounds,
          (Real.exp (if P.isAlice r then εA r else 0) *
            if P.isAlice r then
              (P.aliceStep r (f2Add x (f2Unit n i))
                (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)
            else 1) :=
      Finset.prod_le_prod₀ (fun r _ => by
        split_ifs; exact (P.aliceStep r _ _).nonneg _; exact zero_le_one) fun r _ => hterm r
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod_le
    have hexp_le : Real.exp (∑ r : Fin P.rounds, if P.isAlice r then εA r else 0) ≤ Real.exp ε :=
      Real.exp_le_exp.mpr hA_sum
    have hnn_rhs : 0 ≤ ∏ r : Fin P.rounds,
        if P.isAlice r then
          (P.aliceStep r (f2Add x (f2Unit n i))
            (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)
        else 1 :=
      Finset.prod_nonneg fun r _ => by split_ifs; exact (P.aliceStep r _ _).nonneg _; exact zero_le_one
    exact le_trans hprod_le (mul_le_mul_of_nonneg_right hexp_le hnn_rhs)
  · have hterm : ∀ r : Fin P.rounds,
        (if P.isAlice r then 1 else
          (P.bobStep r y (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)) ≤
        Real.exp (if P.isAlice r then 0 else εB r) *
          (if P.isAlice r then 1 else
            (P.bobStep r (f2Add y (f2Unit n i))
              (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)) := fun r => by
      by_cases ha : P.isAlice r
      · simp only [ha, ↓reduceIte, Real.exp_zero, mul_one, le_refl]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact hB_step r y (f2Add y (f2Unit n i)) _ (τ r)
    unfold bobLik
    have hprod_le : (∏ r : Fin P.rounds,
        if P.isAlice r then 1 else
          (P.bobStep r y (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)) ≤
        ∏ r : Fin P.rounds,
          (Real.exp (if P.isAlice r then 0 else εB r) *
            if P.isAlice r then 1 else
              (P.bobStep r (f2Add y (f2Unit n i))
                (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r)) :=
      Finset.prod_le_prod₀ (fun r _ => by
        split_ifs; exact zero_le_one; exact (P.bobStep r _ _).nonneg _) fun r _ => hterm r
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod_le
    have hexp_le : Real.exp (∑ r : Fin P.rounds, if P.isAlice r then 0 else εB r) ≤ Real.exp ε :=
      Real.exp_le_exp.mpr hB_sum
    have hnn_rhs : 0 ≤ ∏ r : Fin P.rounds,
        if P.isAlice r then 1 else
          (P.bobStep r (f2Add y (f2Unit n i))
            (fun k => τ ⟨k.val, lt_trans k.isLt r.isLt⟩)).p (τ r) :=
      Finset.prod_nonneg fun r _ => by split_ifs; exact zero_le_one; exact (P.bobStep r _ _).nonneg _
    exact le_trans hprod_le (mul_le_mul_of_nonneg_right hexp_le hnn_rhs)

/-- **MMPRTV '10 Posterior Independence & `q`-Santha–Vazirani Conditioning (`twoParty_posterior_sv`):**
Conditioned on any transcript `τ` with positive total weight `Z = ∑_{x, y} (runTwoParty P x y).p τ > 0`
under uniform inputs, `(X, Y | T = τ)` factors as independent `postA × postB`, where both `postA`
and `postB` are `1 / (exp ε + 1)`-Santha–Vazirani sources. -/
theorem twoParty_posterior_sv {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) {ε : ℝ} (hDP : IsTwoPartyPureDP P ε)
    (τ : Fin P.rounds → M) (hpos : 0 < ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ) :
    let ZA : ℝ := ∑ x : F2Vec n, aliceLik P x τ
    let ZB : ℝ := ∑ y : F2Vec n, bobLik P y τ
    ∃ (postA postB : ProbDist (F2Vec n)),
      (∀ x y, (runTwoParty P x y).p τ = (ZA * ZB) * (postA.p x * postB.p y)) ∧
      IsSVSource postA (1 / (Real.exp ε + 1)) ∧
      IsSVSource postB (1 / (Real.exp ε + 1)) := by
  intro ZA ZB
  have hAnn : ∀ x, 0 ≤ aliceLik P x τ := fun x => Finset.prod_nonneg fun r _ => by
    split_ifs; exact (P.aliceStep r x _).nonneg _; exact zero_le_one
  have hBnn : ∀ y, 0 ≤ bobLik P y τ := fun y => Finset.prod_nonneg fun r _ => by
    split_ifs; exact zero_le_one; exact (P.bobStep r y _).nonneg _
  have hZeq : ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ = ZA * ZB := by
    calc
      (∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ)
          = ∑ x : F2Vec n, ∑ y : F2Vec n, aliceLik P x τ * bobLik P y τ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              twoParty_rect_factorization P x y τ
      _ = ∑ x : F2Vec n, aliceLik P x τ * ZB := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ZA * ZB := (Finset.sum_mul _ _ _).symm
  have hZA_pos : 0 < ZA := by
    have hZAnn : 0 ≤ ZA := Finset.sum_nonneg fun x _ => hAnn x
    have hZBnn : 0 ≤ ZB := Finset.sum_nonneg fun y _ => hBnn y
    rw [hZeq] at hpos
    by_contra hle
    have hz : ZA = 0 := le_antisymm (le_of_not_gt hle) hZAnn
    rw [hz, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hZB_pos : 0 < ZB := by
    have hZAnn : 0 ≤ ZA := Finset.sum_nonneg fun x _ => hAnn x
    have hZBnn : 0 ≤ ZB := Finset.sum_nonneg fun y _ => hBnn y
    rw [hZeq] at hpos
    by_contra hle
    have hz : ZB = 0 := le_antisymm (le_of_not_gt hle) hZBnn
    rw [hz, mul_zero] at hpos
    exact lt_irrefl _ hpos
  let postA : ProbDist (F2Vec n) :=
    { p := fun x => aliceLik P x τ / ZA
      nonneg := fun x => div_nonneg (hAnn x) (le_of_lt hZA_pos)
      sum_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hZA_pos) }
  let postB : ProbDist (F2Vec n) :=
    { p := fun y => bobLik P y τ / ZB
      nonneg := fun y => div_nonneg (hBnn y) (le_of_lt hZB_pos)
      sum_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hZB_pos) }
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hDP.1
  have hden : 0 < Real.exp ε + 1 := by linarith
  have hq0 : 0 < 1 / (Real.exp ε + 1) := div_pos zero_lt_one hden
  have hqhalf : 1 / (Real.exp ε + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨postA, postB, ?_, ⟨hq0, hqhalf, ?_⟩, ⟨hq0, hqhalf, ?_⟩⟩
  · intro x y
    rw [twoParty_rect_factorization P x y τ]
    dsimp only [postA, postB]
    field_simp [ne_of_gt hZA_pos, ne_of_gt hZB_pos]
  · intro i x
    have hdp := hDP.2.1 i (f2Add x (f2Unit n i)) τ
    rw [f2Add_assoc, f2Add_self, f2Add_zero_right] at hdp
    have hratio : postA.p (f2Add x (f2Unit n i)) ≤ Real.exp ε * postA.p x := by
      dsimp only [postA]
      rw [div_le_iff₀ hZA_pos]
      calc
        aliceLik P (f2Add x (f2Unit n i)) τ ≤ Real.exp ε * aliceLik P x τ := hdp
        _ = Real.exp ε * (aliceLik P x τ / ZA) * ZA := by field_simp [ne_of_gt hZA_pos]
    have hmul : (Real.exp ε + 1) * postA.p x ≥ postA.p x + postA.p (f2Add x (f2Unit n i)) := by
      linarith
    rw [one_div, inv_mul_le_iff₀ hden]
    linarith
  · intro i y
    have hdp := hDP.2.2 i (f2Add y (f2Unit n i)) τ
    rw [f2Add_assoc, f2Add_self, f2Add_zero_right] at hdp
    have hratio : postB.p (f2Add y (f2Unit n i)) ≤ Real.exp ε * postB.p y := by
      dsimp only [postB]
      rw [div_le_iff₀ hZB_pos]
      calc
        bobLik P (f2Add y (f2Unit n i)) τ ≤ Real.exp ε * bobLik P y τ := hdp
        _ = Real.exp ε * (bobLik P y τ / ZB) * ZB := by field_simp [ne_of_gt hZB_pos]
    have hmul : (Real.exp ε + 1) * postB.p y ≥ postB.p y + postB.p (f2Add y (f2Unit n i)) := by
      linarith
    rw [one_div, inv_mul_le_iff₀ hden]
    linarith

private def f2HeadTailEquiv (n : Nat) : F2Vec (n + 1) ≃ Bool × F2Vec n where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv x := funext fun i => by cases i using Fin.cases <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl

private theorem sum_f2Vec0 (f : F2Vec 0 → ℝ) : (∑ x : F2Vec 0, f x) = f Fin.elim0 := by
  let e : F2Vec 0 ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => Fin.elim0
      left_inv := fun g => funext fun i => Fin.elim0 i, right_inv := fun i => Fin.ext (by omega) }
  rw [Fintype.sum_equiv e f (fun _ => f Fin.elim0) fun g => by
    have hg : g = Fin.elim0 := funext fun i => Fin.elim0 i; subst hg; rfl]; simp

private theorem f2Vec0_prob_one (P : ProbDist (F2Vec 0)) : P.p Fin.elim0 = 1 := by
  have h := P.sum_one
  rw [sum_f2Vec0] at h
  exact h

private theorem sum_f2Vec_succ {n : Nat} (f : F2Vec (n + 1) → ℝ) :
    (∑ x : F2Vec (n + 1), f x) = ∑ t : F2Vec n, (f (Fin.cases false t) + f (Fin.cases true t)) := by
  rw [Fintype.sum_equiv (f2HeadTailEquiv n) f (fun p => f (Fin.cases p.1 p.2)) (fun x => by
    have hx : Fin.cases (x 0) (fun i => x i.succ) = x :=
      funext fun i => by cases i using Fin.cases <;> rfl
    dsimp only [f2HeadTailEquiv]; exact congrArg f hx.symm), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => by rw [Fintype.sum_bool, add_comm]

private noncomputable def svTail {n : Nat} (P : ProbDist (F2Vec (n + 1))) {q : ℝ} (hSV : IsSVSource P q) :
    { Ptail : ProbDist (F2Vec n) //
      IsSVSource Ptail q ∧ ∀ t, Ptail.p t = P.p (Fin.cases false t) + P.p (Fin.cases true t) } :=
  let Ptail : ProbDist (F2Vec n) :=
    { p := fun t => P.p (Fin.cases false t) + P.p (Fin.cases true t)
      nonneg := fun t => add_nonneg (P.nonneg _) (P.nonneg _)
      sum_one := by simpa [sum_f2Vec_succ] using P.sum_one }
  ⟨Ptail, ⟨⟨hSV.1, hSV.2.1, fun i t => by
    have hf0 : f2Add (Fin.cases false t) (f2Unit (n + 1) i.succ) = Fin.cases false (f2Add t (f2Unit n i)) :=
      funext fun j => by
        cases j using Fin.cases with
        | zero => simp [f2Add, f2Unit]; exact (Fin.succ_ne_zero _).symm
        | succ k => simp [f2Add, f2Unit, Fin.succ_inj]
    have hf1 : f2Add (Fin.cases true t) (f2Unit (n + 1) i.succ) = Fin.cases true (f2Add t (f2Unit n i)) :=
      funext fun j => by
        cases j using Fin.cases with
        | zero => simp [f2Add, f2Unit]; exact (Fin.succ_ne_zero _).symm
        | succ k => simp [f2Add, f2Unit, Fin.succ_inj]
    have h0 := hSV.2.2 i.succ (Fin.cases false t); have h1 := hSV.2.2 i.succ (Fin.cases true t)
    rw [hf0] at h0; rw [hf1] at h1; dsimp only [Ptail]; linarith⟩, fun _ => rfl⟩⟩

-- `L₂²` upper bound `(q² + (1 - q)²)^n` for any `q`-Santha–Vazirani distribution over `F2Vec n`.
private theorem sv_l2_sq_le :
    ∀ (n : Nat) (P : ProbDist (F2Vec n)) {q : ℝ}, IsSVSource P q →
      ∑ x : F2Vec n, (P.p x) ^ 2 ≤ (q ^ 2 + (1 - q) ^ 2) ^ n
  | 0, P, _, _ => by rw [sum_f2Vec0, f2Vec0_prob_one P]; norm_num
  | n + 1, P, q, hSV => by
      obtain ⟨Ptail, hSVtail, hp_eq⟩ := svTail P hSV
      have hstep : ∀ t : F2Vec n,
          (P.p (Fin.cases false t)) ^ 2 + (P.p (Fin.cases true t)) ^ 2 ≤
            (q ^ 2 + (1 - q) ^ 2) * (Ptail.p t) ^ 2 := fun t => by
        have hflip0 : f2Add (Fin.cases false t) (f2Unit (n + 1) 0) = Fin.cases true t :=
          funext fun j => by cases j using Fin.cases <;> simp [f2Add, f2Unit]
        have hflip1 : f2Add (Fin.cases true t) (f2Unit (n + 1) 0) = Fin.cases false t :=
          funext fun j => by cases j using Fin.cases <;> simp [f2Add, f2Unit]
        have h0 := hSV.2.2 0 (Fin.cases false t); have h1 := hSV.2.2 0 (Fin.cases true t)
        rw [hflip0] at h0; rw [hflip1] at h1
        have h0' : q * Ptail.p t ≤ P.p (Fin.cases false t) := by rw [hp_eq t]; exact h0
        have h1' : q * Ptail.p t ≤ P.p (Fin.cases true t) := by
          rw [hp_eq t, add_comm (P.p (Fin.cases false t))]; exact h1
        have hp_sum : Ptail.p t = P.p (Fin.cases false t) + P.p (Fin.cases true t) := hp_eq t
        have hprod : 0 ≤ (P.p (Fin.cases false t) - q * Ptail.p t) *
            ((1 - q) * Ptail.p t - P.p (Fin.cases false t)) :=
          mul_nonneg (sub_nonneg.mpr h0') (sub_nonneg.mpr (by linarith))
        have hid : (q ^ 2 + (1 - q) ^ 2) * (Ptail.p t) ^ 2 -
            ((P.p (Fin.cases false t)) ^ 2 + (P.p (Fin.cases true t)) ^ 2) =
            2 * ((P.p (Fin.cases false t) - q * Ptail.p t) * ((1 - q) * Ptail.p t - P.p (Fin.cases false t))) := by
          rw [hp_sum]; ring
        linarith [hid, hprod]
      calc ∑ x : F2Vec (n + 1), (P.p x) ^ 2
          = ∑ t : F2Vec n, ((P.p (Fin.cases false t)) ^ 2 + (P.p (Fin.cases true t)) ^ 2) := sum_f2Vec_succ _
        _ ≤ ∑ t : F2Vec n, (q ^ 2 + (1 - q) ^ 2) * (Ptail.p t) ^ 2 :=
            Finset.sum_le_sum fun t _ => hstep t
        _ = (q ^ 2 + (1 - q) ^ 2) * ∑ t : F2Vec n, (Ptail.p t) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (q ^ 2 + (1 - q) ^ 2) * (q ^ 2 + (1 - q) ^ 2) ^ n :=
            mul_le_mul_of_nonneg_left (sv_l2_sq_le n Ptail hSVtail) (by positivity)
        _ = (q ^ 2 + (1 - q) ^ 2) ^ (n + 1) := by ring

-- Equivalence between `Finset.univ : Finset (F2Vec n)` sum and `allF2Vecs n` `ratSum` for `walshChar`.
private theorem sum_f2Vec_eq_ratSum_cast {n : Nat} (f : F2Vec n → ℚ) :
    (∑ x : F2Vec n, (f x : ℝ)) = (TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n) f : ℝ) := by
  have hsq := sqdim_parity_lower_bound_walsh n
  have hnd : (allF2Vecs n).Nodup := hsq.1.1
  have hlen : (allF2Vecs n).length = 2 ^ n := hsq.1.2.1
  have hrat : TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n) f = ∑ x : F2Vec n, f x := by
    have hto : (allF2Vecs n).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hlist : ∀ (l : List (F2Vec n)), l.Nodup →
        TardosBUVDPFingerprintingCore.ratSum l f = ∑ x ∈ l.toFinset, f x := fun l hnd' => by
      induction l with
      | nil => simp [TardosBUVDPFingerprintingCore.ratSum]
      | cons a l ih =>
          rw [List.nodup_cons] at hnd'
          simp only [TardosBUVDPFingerprintingCore.ratSum_cons, List.toFinset_cons,
            Finset.sum_insert (List.mem_toFinset.not.mpr hnd'.1), ih hnd'.2]
    calc
      TardosBUVDPFingerprintingCore.ratSum (allF2Vecs n) f
          = ∑ x ∈ (allF2Vecs n).toFinset, f x := hlist (allF2Vecs n) hnd
      _ = ∑ x : F2Vec n, f x := by rw [hto]
  rw [hrat]
  exact_mod_cast (Rat.cast_sum (Finset.univ : Finset (F2Vec n)) f).symm

/-- **MMPRTV '10 Low-`ε` `IP₂` Discrepancy Lower Bound (`mmprtv_ip2_discrepancy_lb`):**
For any `q`-SV distributions `P_A, P_B` over `F2Vec n`, Lindsey's inequality + Walsh
orthogonality bounds `|𝔼[(-1)^{⟨X, Y⟩_2}]| ≤ √(2 * (q² + (1-q)²))^n` — exponentially decaying
whenever `ε < ln(√2 + 1)`. -/
theorem mmprtv_ip2_discrepancy_lb {n : Nat} (P_A P_B : ProbDist (F2Vec n))
    {q : ℝ} (hA : IsSVSource P_A q) (hB : IsSVSource P_B q) :
    |∑ x : F2Vec n, ∑ y : F2Vec n, P_A.p x * P_B.p y * (walshChar x y : ℝ)| ≤
      (Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ n := by
  have hsq_lindsey :
      (∑ x : F2Vec n, ∑ y : F2Vec n, P_A.p x * P_B.p y * (walshChar x y : ℝ)) ^ 2 ≤
        (2 : ℝ) ^ n * (∑ x : F2Vec n, P_A.p x ^ 2) * (∑ y : F2Vec n, P_B.p y ^ 2) := by
    let g : F2Vec n → ℝ := fun x => ∑ y : F2Vec n, P_B.p y * (walshChar x y : ℝ)
    have hrewrite : (∑ x : F2Vec n, ∑ y : F2Vec n, P_A.p x * P_B.p y * (walshChar x y : ℝ)) =
        ∑ x : F2Vec n, P_A.p x * g x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (F2Vec n)) P_A.p g
    have hg_sq : ∑ x : F2Vec n, g x ^ 2 = (2 : ℝ) ^ n * ∑ y : F2Vec n, P_B.p y ^ 2 := by
      have hexp : ∀ x : F2Vec n, g x ^ 2 =
          ∑ y : F2Vec n, ∑ y' : F2Vec n,
            (P_B.p y * P_B.p y') * ((walshChar x y * walshChar x y' : ℚ) : ℝ) := fun x => by
        dsimp only [g]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => by push_cast; ring
      have hcomm : ∀ x y : F2Vec n, walshChar x y = walshChar y x := fun x y => by
        unfold walshChar
        have hdot : f2Dot x y = f2Dot y x := f2Dot_comm x y
        rw [hdot]
      calc
        ∑ x : F2Vec n, g x ^ 2
            = ∑ x : F2Vec n, ∑ y : F2Vec n, ∑ y' : F2Vec n,
                (P_B.p y * P_B.p y') * ((walshChar y x * walshChar y' x : ℚ) : ℝ) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hexp x]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
                rw [hcomm x y, hcomm x y']
        _ = ∑ y : F2Vec n, ∑ y' : F2Vec n,
              (P_B.p y * P_B.p y') * ∑ x : F2Vec n, ((walshChar y x * walshChar y' x : ℚ) : ℝ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y' _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ y : F2Vec n, ∑ y' : F2Vec n,
              (P_B.p y * P_B.p y') * (if y = y' then (2 : ℝ) ^ n else 0) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
              congr 1
              rw [sum_f2Vec_eq_ratSum_cast, walsh_orthogonality n y y']
              by_cases hy : y = y'
              · simp [hy]
              · simp [hy]
        _ = (2 : ℝ) ^ n * ∑ y : F2Vec n, P_B.p y ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp [sq]; ring
    rw [hrewrite]
    rw [hg_sq] at hcs
    linarith
  have hA2 := sv_l2_sq_le n P_A hA
  have hB2 := sv_l2_sq_le n P_B hB
  have hbound_sq : (∑ x : F2Vec n, ∑ y : F2Vec n, P_A.p x * P_B.p y * (walshChar x y : ℝ)) ^ 2 ≤
      ((Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ n) ^ 2 := by
    have hnn : 0 ≤ 2 * (q ^ 2 + (1 - q) ^ 2) := by positivity
    calc
      (∑ x : F2Vec n, ∑ y : F2Vec n, P_A.p x * P_B.p y * (walshChar x y : ℝ)) ^ 2
          ≤ (2 : ℝ) ^ n * (q ^ 2 + (1 - q) ^ 2) ^ n * (q ^ 2 + (1 - q) ^ 2) ^ n := by
            have h1 := hsq_lindsey
            have hA0 : 0 ≤ ∑ x : F2Vec n, P_A.p x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
            have hB0 : 0 ≤ ∑ y : F2Vec n, P_B.p y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
            nlinarith [mul_le_mul hA2 hB2 hB0 (by positivity), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
      _ = ((2 * (q ^ 2 + (1 - q) ^ 2)) ^ n) * (q ^ 2 + (1 - q) ^ 2) ^ n := by
            rw [mul_pow]
      _ ≤ (2 * (q ^ 2 + (1 - q) ^ 2)) ^ n * 1 := by
            have hq_le1 : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by
              have hq0 := hA.1; have hq1 := hA.2.1; nlinarith
            have hpow1 : (q ^ 2 + (1 - q) ^ 2) ^ n ≤ 1 :=
              pow_le_one₀ (by positivity) hq_le1
            exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = ((Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ 2) ^ n := by
            rw [mul_one, Real.sq_sqrt hnn]
      _ = ((Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ n) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ n :=
    pow_nonneg (Real.sqrt_nonneg _) n
  exact abs_le.mpr (abs_le_of_sq_le_sq' hbound_sq hrhs_nn)

/-- Integer inner product `ipInt x y = ∑_i 1[x_i ∧ y_i]` over `F2Vec n`. -/
def ipInt {n : Nat} (x y : F2Vec n) : Nat :=
  ∑ i : Fin n, if x i && y i then 1 else 0

/-- Hamming weight `hammingWeight y = ∑_i 1[y_i]` over `F2Vec n`. -/
def hammingWeight {n : Nat} (y : F2Vec n) : Nat :=
  ∑ i : Fin n, if y i then 1 else 0

-- 2D planar exponential vector `(cos(θ k), sin(θ k))`.
private noncomputable def planExp (θ : ℝ) (k : Int) : ℝ × ℝ :=
  (Real.cos (θ * (k : ℝ)), Real.sin (θ * (k : ℝ)))

private def planMul (a b : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def planNormSq (a : ℝ × ℝ) : ℝ :=
  a.1 ^ 2 + a.2 ^ 2

private noncomputable def expectPlan {α : Type*} [Fintype α] (D : ProbDist α)
    (f : α → ℝ × ℝ) : ℝ × ℝ :=
  (∑ a : α, D.p a * (f a).1, ∑ a : α, D.p a * (f a).2)

private theorem planExp_add (θ : ℝ) (k₁ k₂ : Int) :
    planExp θ (k₁ + k₂) = planMul (planExp θ k₁) (planExp θ k₂) := by
  unfold planExp planMul; push_cast; rw [mul_add, Real.cos_add, Real.sin_add]; ext <;> ring

private theorem planMul_normSq (a b : ℝ × ℝ) :
    planNormSq (planMul a b) = planNormSq a * planNormSq b := by
  unfold planNormSq planMul; ring

private theorem expectPlan_prod {n : Nat} (Ps : Fin (n + 1) → ProbDist Bool)
    (f₁ : Bool → ℝ × ℝ) (f₂ : F2Vec n → ℝ × ℝ) :
    expectPlan (prodSeqProbDist Bool (n + 1) Ps)
        (fun x => planMul (f₁ (x 0)) (f₂ (fun i => x i.succ))) =
      planMul (expectPlan (Ps 0) f₁)
        (expectPlan (prodSeqProbDist Bool n (fun i => Ps i.succ)) f₂) := by
  let Ptail := prodSeqProbDist Bool n (fun i => Ps i.succ)
  unfold expectPlan planMul; apply Prod.ext <;> dsimp only
  · rw [Fintype.sum_equiv (f2HeadTailEquiv n) _ (fun p => ((Ps 0).p p.1 * Ptail.p p.2) *
        ((f₁ p.1).1 * (f₂ p.2).1 - (f₁ p.1).2 * (f₂ p.2).2)) (fun x => by
      dsimp only [f2HeadTailEquiv]
      change ((Ps 0).p (x 0) * Ptail.p (fun i => x i.succ)) * _ = _
      rfl), Fintype.sum_prod_type]
    have h1 : (∑ b : Bool, ∑ t : F2Vec n, ((Ps 0).p b * Ptail.p t) *
        ((f₁ b).1 * (f₂ t).1 - (f₁ b).2 * (f₂ t).2)) =
        (∑ b, ∑ t, ((Ps 0).p b * (f₁ b).1) * (Ptail.p t * (f₂ t).1)) -
        (∑ b, ∑ t, ((Ps 0).p b * (f₁ b).2) * (Ptail.p t * (f₂ t).2)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [h1]; congr 1 <;> (rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm)
  · rw [Fintype.sum_equiv (f2HeadTailEquiv n) _ (fun p => ((Ps 0).p p.1 * Ptail.p p.2) *
        ((f₁ p.1).1 * (f₂ p.2).2 + (f₁ p.1).2 * (f₂ p.2).1)) (fun x => by
      dsimp only [f2HeadTailEquiv]
      change ((Ps 0).p (x 0) * Ptail.p (fun i => x i.succ)) * _ = _
      rfl), Fintype.sum_prod_type]
    have h2 : (∑ b : Bool, ∑ t : F2Vec n, ((Ps 0).p b * Ptail.p t) *
        ((f₁ b).1 * (f₂ t).2 + (f₁ b).2 * (f₂ t).1)) =
        (∑ b, ∑ t, ((Ps 0).p b * (f₁ b).1) * (Ptail.p t * (f₂ t).2)) +
        (∑ b, ∑ t, ((Ps 0).p b * (f₁ b).2) * (Ptail.p t * (f₂ t).1)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [h2]; congr 1 <;> (rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm)

private theorem prod_sv_fourier_peel :
    ∀ (n : Nat) (Ps : Fin n → ProbDist Bool) {q : ℝ}, 0 ≤ q → q ≤ 1 / 2 →
      (∀ (i : Fin n) (b : Bool), q ≤ (Ps i).p b) → ∀ (y : F2Vec n) (θ : ℝ),
        Real.sqrt (planNormSq (expectPlan (prodSeqProbDist Bool n Ps)
            (fun x => planExp θ (ipInt x y : ℤ)))) ≤
          (Real.sqrt (1 - 2 * q * (1 - q) * (1 - Real.cos θ))) ^ (hammingWeight y)
  | 0, Ps, q, _, _, _, y, θ => by
      rw [show hammingWeight y = 0 by simp [hammingWeight], pow_zero]
      have hexp : expectPlan (prodSeqProbDist Bool 0 Ps) (fun x => planExp θ (ipInt x y : ℤ)) = (1, 0) := by
        unfold expectPlan; apply Prod.ext <;> dsimp only <;>
          rw [sum_f2Vec0] <;> simp [prodSeqProbDist, seqZeroProbDist, ipInt, planExp]
      rw [hexp]; norm_num [planNormSq]
  | n + 1, Ps, q, hq0, hq1, hSV, y, θ => by
      let y' : F2Vec n := fun i => y i.succ
      have hip : ∀ x : F2Vec (n + 1), planExp θ (ipInt x y : ℤ) =
          planMul (planExp θ (if x 0 && y 0 then (1 : ℤ) else 0))
            (planExp θ (ipInt (fun i => x i.succ) y' : ℤ)) := fun x => by
        rw [← planExp_add]; congr 1; unfold ipInt y'; rw [Fin.sum_univ_succ]; push_cast; split_ifs <;> ring
      have hexp_eq : expectPlan (prodSeqProbDist Bool (n + 1) Ps) (fun x => planExp θ (ipInt x y : ℤ)) =
          planMul (expectPlan (Ps 0) (fun b => planExp θ (if b && y 0 then (1 : ℤ) else 0)))
            (expectPlan (prodSeqProbDist Bool n (fun i => Ps i.succ)) (fun t => planExp θ (ipInt t y' : ℤ))) := by
        have hc : expectPlan (prodSeqProbDist Bool (n + 1) Ps) (fun x => planExp θ (ipInt x y : ℤ)) =
            expectPlan (prodSeqProbDist Bool (n + 1) Ps) (fun x =>
              planMul (planExp θ (if x 0 && y 0 then (1 : ℤ) else 0))
                (planExp θ (ipInt (fun i => x i.succ) y' : ℤ))) := by
          unfold expectPlan; apply Prod.ext <;> dsimp only <;>
            exact Finset.sum_congr rfl fun x _ => by rw [hip x]
        rw [hc]
        exact expectPlan_prod Ps
          (fun b => planExp θ (if b && y 0 then (1 : ℤ) else 0))
          (fun t => planExp θ (ipInt t y' : ℤ))
      rw [hexp_eq, planMul_normSq, Real.sqrt_mul (by unfold planNormSq; positivity)]
      have ih := prod_sv_fourier_peel n (fun i => Ps i.succ) hq0 hq1 (fun i b => hSV i.succ b) y' θ
      by_cases hy0 : y 0 = true
      · have hhw : hammingWeight y = hammingWeight y' + 1 := by
          unfold hammingWeight y'; rw [Fin.sum_univ_succ, hy0]; simp [add_comm]
        let p : ℝ := (Ps 0).p true
        have hp_f : (Ps 0).p false = 1 - p := by
          have hs := (Ps 0).sum_one; rw [Fintype.sum_bool] at hs; linarith
        have hu : expectPlan (Ps 0) (fun b => planExp θ (if b && y 0 then (1 : ℤ) else 0)) =
            ((1 - p) + p * Real.cos θ, p * Real.sin θ) := by
          unfold expectPlan planExp; apply Prod.ext <;> dsimp only
          · rw [Fintype.sum_bool, hy0]; simp [show (Ps 0).p true = p from rfl, hp_f]; ring
          · rw [Fintype.sum_bool, hy0]; simp [show (Ps 0).p true = p from rfl]
        have hnorm_le : planNormSq (expectPlan (Ps 0) (fun b => planExp θ (if b && y 0 then (1 : ℤ) else 0))) ≤
            1 - 2 * q * (1 - q) * (1 - Real.cos θ) := by
          rw [hu, show planNormSq ((1 - p) + p * Real.cos θ, p * Real.sin θ) =
            1 - 2 * p * (1 - p) * (1 - Real.cos θ) by
              unfold planNormSq; dsimp only
              calc (1 - p + p * Real.cos θ) ^ 2 + (p * Real.sin θ) ^ 2
                  = 1 - 2 * p * (1 - p) * (1 - Real.cos θ) + p ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1) := by ring
                _ = 1 - 2 * p * (1 - p) * (1 - Real.cos θ) := by rw [Real.cos_sq_add_sin_sq θ]; ring]
          have hp0 : q ≤ p := hSV 0 true
          have hp1 : q ≤ 1 - p := by rw [← hp_f]; exact hSV 0 false
          have hc : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
          have hqq : 0 ≤ p * (1 - p) - q * (1 - q) := by nlinarith
          nlinarith
        rw [hhw, pow_succ']
        exact mul_le_mul (Real.sqrt_le_sqrt hnorm_le) ih (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · have hy0f : y 0 = false := Bool.eq_false_iff.mpr hy0
        have hhw : hammingWeight y = hammingWeight y' := by
          unfold hammingWeight y'; rw [Fin.sum_univ_succ, hy0f]; simp
        have hu : expectPlan (Ps 0) (fun b => planExp θ (if b && y 0 then (1 : ℤ) else 0)) = (1, 0) := by
          have hs := (Ps 0).sum_one; rw [Fintype.sum_bool] at hs
          unfold expectPlan planExp; apply Prod.ext <;> dsimp only
          · simp [hy0f]; linarith
          · simp [hy0f]
        rw [hu, show Real.sqrt (planNormSq (1, 0)) = 1 by norm_num [planNormSq], one_mul, hhw]; exact ih

/-- Uniform probability distribution on `F2Vec n` constructed as `n` i.i.d. fair coin flips. -/
noncomputable def unifF2ProbDist (n : Nat) : ProbDist (F2Vec n) :=
  prodSeqProbDist Bool n (fun _ => bernProbDist (1 / 2) (by norm_num) (by norm_num))

/-- Pointwise probability mass `(unifF2ProbDist n).p x = (2^n)⁻¹`. -/
theorem unifF2ProbDist_p : ∀ (n : Nat) (x : F2Vec n), (unifF2ProbDist n).p x = ((2 : ℝ) ^ n)⁻¹
  | 0, _ => by unfold unifF2ProbDist prodSeqProbDist seqZeroProbDist; norm_num
  | n + 1, x => by
      have ih := unifF2ProbDist_p n (fun i => x i.succ)
      unfold unifF2ProbDist at ih ⊢
      change (bernProbDist (1 / 2) _ _).p (x 0) *
          (prodSeqProbDist Bool n (fun _ => bernProbDist (1 / 2) _ _)).p (fun i => x i.succ) =
        ((2 : ℝ) ^ (n + 1))⁻¹
      rw [ih, show (bernProbDist (1 / 2) (by norm_num) (by norm_num)).p (x 0) = (1 / 2 : ℝ) by
        unfold bernProbDist; cases x 0 <;> norm_num, pow_succ']; ring

/-- Exponential planar Fourier decay on uniform `X ~ unifF2ProbDist n`:
`|𝔼_X[e^{i θ ipInt(X, y)}]| ≤ exp(-(1/4) (1 - cos θ) HW(y))`. -/
theorem unif_fourier_peel (n : Nat) (y : F2Vec n) (θ : ℝ) :
    Real.sqrt (planNormSq (expectPlan (unifF2ProbDist n) (fun x => planExp θ (ipInt x y : ℤ)))) ≤
      Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos θ) * (hammingWeight y : ℝ)) := by
  have hpeel := prod_sv_fourier_peel n (fun _ => bernProbDist (1 / 2) (by norm_num) (by norm_num))
    (q := 1 / 2) (by norm_num) (le_refl _) (fun _ b => by unfold bernProbDist; cases b <;> norm_num) y θ
  have hstep : Real.sqrt (1 - 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - Real.cos θ)) ≤
      Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos θ)) := by
    have hexp_le := Real.add_one_le_exp (-(1 / 2 : ℝ) * (1 - Real.cos θ))
    have hsq : Real.exp (-(1 / 2 : ℝ) * (1 - Real.cos θ)) =
        (Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos θ))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [show 1 - 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - Real.cos θ) =
      1 + (-(1 / 2 : ℝ) * (1 - Real.cos θ)) by ring]
    calc Real.sqrt (1 + (-(1 / 2 : ℝ) * (1 - Real.cos θ)))
        ≤ Real.sqrt ((Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos θ))) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos θ)) := Real.sqrt_sq (Real.exp_pos _).le
  calc Real.sqrt (planNormSq (expectPlan (unifF2ProbDist n) (fun x => planExp θ (ipInt x y : ℤ))))
      ≤ (Real.sqrt (1 - 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - Real.cos θ))) ^ (hammingWeight y) := hpeel
    _ ≤ (Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos θ))) ^ (hammingWeight y) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep (hammingWeight y)
    _ = Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos θ) * (hammingWeight y : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring

private theorem sv_hw_mgf_le :
    ∀ (n : Nat) (P : ProbDist (F2Vec n)) {q : ℝ}, IsSVSource P q →
      expect P (fun y => Real.exp (-Real.log 2 * (hammingWeight y : ℝ))) ≤ (1 - q / 2) ^ n
  | 0, P, _, _ => by unfold expect; rw [sum_f2Vec0]; simp [f2Vec0_prob_one P, hammingWeight]
  | n + 1, P, q, hSV => by
      obtain ⟨Ptail, hSVtail, hp_eq⟩ := svTail P hSV
      have hexp_hw : ∀ (b : Bool) (t : F2Vec n),
          Real.exp (-Real.log 2 * (hammingWeight (Fin.cases b t) : ℝ)) =
            (if b then (1 / 2 : ℝ) else 1) * Real.exp (-Real.log 2 * (hammingWeight t : ℝ)) := fun b t => by
        have hhw : hammingWeight (Fin.cases b t) = (if b then 1 else 0) + hammingWeight t := by
          unfold hammingWeight; rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ]; rfl
        rw [hhw]; push_cast; rw [mul_add, Real.exp_add]
        cases b <;> simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hstep : ∀ t : F2Vec n,
          P.p (Fin.cases false t) + (1 / 2 : ℝ) * P.p (Fin.cases true t) ≤ (1 - q / 2) * Ptail.p t := fun t => by
        have hflip : f2Add (Fin.cases true t) (f2Unit (n + 1) 0) = Fin.cases false t :=
          funext fun j => by cases j using Fin.cases <;> simp [f2Add, f2Unit]
        have h1 := hSV.2.2 0 (Fin.cases true t)
        rw [hflip] at h1
        have h1' : q * Ptail.p t ≤ P.p (Fin.cases true t) := by rw [hp_eq t]; linarith
        have hp_sum : Ptail.p t = P.p (Fin.cases false t) + P.p (Fin.cases true t) := hp_eq t
        linarith
      have hsum_split : expect P (fun y => Real.exp (-Real.log 2 * (hammingWeight y : ℝ))) =
          ∑ t : F2Vec n, (P.p (Fin.cases false t) + (1 / 2 : ℝ) * P.p (Fin.cases true t)) *
            Real.exp (-Real.log 2 * (hammingWeight t : ℝ)) := by
        unfold expect; rw [sum_f2Vec_succ]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only
        rw [hexp_hw false t, hexp_hw true t]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; ring
      calc expect P (fun y => Real.exp (-Real.log 2 * (hammingWeight y : ℝ)))
          ≤ ∑ t, (1 - q / 2) * Ptail.p t * Real.exp (-Real.log 2 * (hammingWeight t : ℝ)) := by
            rw [hsum_split]; exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hstep t) (Real.exp_pos _).le
        _ = (1 - q / 2) * expect Ptail (fun t => Real.exp (-Real.log 2 * (hammingWeight t : ℝ))) := by
            unfold expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        _ ≤ (1 - q / 2) * (1 - q / 2) ^ n :=
            mul_le_mul_of_nonneg_left (sv_hw_mgf_le n Ptail hSVtail) (by linarith [hSV.1, hSV.2.1])
        _ = (1 - q / 2) ^ (n + 1) := (pow_succ' (1 - q / 2) n).symm

/-- **Linear Hamming-Weight Lower Tail for Arbitrary `q`-SV Sources (`sv_hw_lower_tail`):**
For every correlated `q`-Santha–Vazirani source `P` over `F2Vec n` (`0 < q ≤ 1/2`),
`Pr[HW(Y) ≤ (q / 4) n] ≤ exp(-(q n / 4))`. -/
theorem sv_hw_lower_tail {n : Nat} (P : ProbDist (F2Vec n)) {q : ℝ} (hSV : IsSVSource P q) :
    probEvent P (fun y => (hammingWeight y : ℝ) ≤ (q / 4) * (n : ℝ)) ≤ Real.exp (-(q * (n : ℝ) / 4)) := by
  have hlog2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hmarkov : Real.exp (-(q * (n : ℝ) / 4)) *
      probEvent P (fun y => (hammingWeight y : ℝ) ≤ (q / 4) * (n : ℝ)) ≤
      expect P (fun y => Real.exp (-Real.log 2 * (hammingWeight y : ℝ))) := by
    unfold probEvent expect; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : (hammingWeight y : ℝ) ≤ (q / 4) * (n : ℝ)
    · simp only [hy, ↓reduceIte]; rw [mul_comm (Real.exp (-(q * (n : ℝ) / 4))) (P.p y)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (P.nonneg y)
      have hm1 := mul_le_mul_of_nonneg_left hy (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      have hm2 := mul_le_mul_of_nonneg_right hlog2 (mul_nonneg (by linarith [hSV.1]) (Nat.cast_nonneg n))
      linarith
    · simp only [hy, ↓reduceIte, mul_zero]; exact mul_nonneg (P.nonneg y) (Real.exp_pos _).le
  have hexp_pow : (1 - q / 2) ^ n ≤ Real.exp (-(q * (n : ℝ) / 2)) := by
    calc (1 - q / 2) ^ n ≤ (Real.exp (-(q / 2))) ^ n :=
          pow_le_pow_left₀ (by linarith [hSV.1, hSV.2.1]) (by linarith [Real.add_one_le_exp (-(q / 2))]) n
      _ = Real.exp (-(q * (n : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiv : probEvent P (fun y => (hammingWeight y : ℝ) ≤ (q / 4) * (n : ℝ)) ≤
      Real.exp (-(q * (n : ℝ) / 2)) / Real.exp (-(q * (n : ℝ) / 4)) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact le_trans hmarkov (le_trans (sv_hw_mgf_le n P hSV) hexp_pow)
  rw [← Real.exp_sub] at hdiv
  rwa [show -(q * (n : ℝ) / 2) - -(q * (n : ℝ) / 4) = -(q * (n : ℝ) / 4) by ring] at hdiv

private theorem sin_add_int_two_pi (x : ℝ) (z : ℤ) : Real.sin (x + (z : ℝ) * (2 * Real.pi)) = Real.sin x := by
  have hnat : ∀ k : ℕ, Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_two_pi, ih]
  have hneg : ∀ k : ℕ, Real.sin (x - (k : ℝ) * (2 * Real.pi)) = Real.sin x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub, Real.sin_sub_two_pi, ih]
  cases z with
  | ofNat k => simp [hnat k]
  | negSucc k =>
      rw [show x + ((Int.negSucc k : ℤ) : ℝ) * (2 * Real.pi) =
        x - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact hneg (k + 1)

private theorem cos_int_two_pi (z : ℤ) : Real.cos ((z : ℝ) * (2 * Real.pi)) = 1 := by
  have hnat : ∀ k : ℕ, Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add_two_pi, ih]
  cases z with
  | ofNat k => simp [hnat k]
  | negSucc k =>
      rw [show ((Int.negSucc k : ℤ) : ℝ) * (2 * Real.pi) =
        -(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) by push_cast; ring, Real.cos_neg]
      exact hnat (k + 1)

private theorem mod_fourier_avg {m : Nat} (hm : 1 ≤ m) (d r : Nat) :
    (if d % m = r % m then (1 : ℝ) else 0) - 1 / (m : ℝ) =
      (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m,
        Real.cos (2 * Real.pi * (k : ℝ) * (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let φ : ℝ := 2 * Real.pi * (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) / (m : ℝ)
  have hsum : ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * φ) = if d % m = r % m then (m : ℝ) else 0 := by
    by_cases hmod : d % m = r % m
    · simp only [hmod, ↓reduceIte]
      have hdiv : ((d : ℤ) - (r : ℤ)) = ((d : ℤ) / (m : ℤ) - (r : ℤ) / (m : ℤ)) * (m : ℤ) := by
        have hdm := Int.mul_ediv_add_emod (d : ℤ) (m : ℤ)
        have hrm := Int.mul_ediv_add_emod (r : ℤ) (m : ℤ)
        have hmr : (d : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by exact_mod_cast hmod
        linarith
      have hterm : ∀ k : ℕ, Real.cos ((k : ℝ) * φ) = 1 := fun k => by
        rw [show (k : ℝ) * φ =
            (((k : ℤ) * ((d : ℤ) / (m : ℤ) - (r : ℤ) / (m : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) by
          dsimp only [φ]; rw [hdiv]; push_cast; field_simp [ne_of_gt hm_pos], cos_int_two_pi]
      simp [hterm]
    · simp only [hmod, ↓reduceIte]
      have hsin_ne : Real.sin (φ / 2) ≠ 0 := fun hsz => by
        obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hsz
        have hz_eq : (z : ℝ) * Real.pi = Real.pi * (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
          rw [hz]; dsimp only [φ]; ring
        have hz2 : ((z : ℝ) * (m : ℝ)) * Real.pi = (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) * Real.pi := by
          calc ((z : ℝ) * (m : ℝ)) * Real.pi
              = ((z : ℝ) * Real.pi) * (m : ℝ) := by ring
            _ = (Real.pi * (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) / (m : ℝ)) * (m : ℝ) := by rw [hz_eq]
            _ = (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) * Real.pi := by field_simp [ne_of_gt hm_pos]
        have heq_r : ((z : ℝ) * (m : ℝ)) = (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) :=
          mul_right_cancel₀ Real.pi_ne_zero hz2
        have heq_z : z * (m : ℤ) = (d : ℤ) - (r : ℤ) := by exact_mod_cast heq_r
        have heq_m : (d : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by
          rw [show (d : ℤ) = (r : ℤ) + z * (m : ℤ) by linarith, Int.add_mul_emod_self_right]
        exact hmod (by exact_mod_cast heq_m)
      let g : ℕ → ℝ := fun k => Real.sin (((k : ℝ) - 1 / 2) * φ)
      have hprod : (2 * Real.sin (φ / 2)) * ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * φ) = g m - g 0 := by
        calc (2 * Real.sin (φ / 2)) * ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * φ)
            = ∑ k ∈ Finset.range m, (g (k + 1) - g k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
                dsimp only [g]
                rw [show (((k + 1 : ℕ) : ℝ) - 1 / 2) * φ = (k : ℝ) * φ + φ / 2 by push_cast; ring,
                  show ((k : ℝ) - 1 / 2) * φ = (k : ℝ) * φ - φ / 2 by ring, Real.sin_add, Real.sin_sub]
                ring
          _ = g m - g 0 := Finset.sum_range_sub g m
      have hper : g m = g 0 := by
        dsimp only [g]
        rw [show ((m : ℝ) - 1 / 2) * φ =
            ((0 : ℕ) - 1 / 2 : ℝ) * φ + (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by
          dsimp only [φ]; field_simp [ne_of_gt hm_pos]; ring, sin_add_int_two_pi]
      rw [hper, sub_self] at hprod
      rcases mul_eq_zero.mp hprod with h2s | hs
      · exact absurd (by linarith : Real.sin (φ / 2) = 0) hsin_ne
      · exact hs
  have hsplit : ∑ k ∈ Finset.range m, Real.cos ((k : ℝ) * φ) =
      1 + ∑ k ∈ Finset.Ico 1 m, Real.cos ((k : ℝ) * φ) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm]; simp
  simp_rw [show ∀ k : ℕ, Real.cos ((k : ℝ) * φ) =
    Real.cos (2 * Real.pi * (k : ℝ) * (((d : ℤ) - (r : ℤ) : ℤ) : ℝ) / (m : ℝ)) from fun k => by
      dsimp only [φ]; congr 1; ring] at hsplit hsum
  by_cases hmod : d % m = r % m <;> simp only [hmod, ↓reduceIte] at hsum ⊢ <;>
    rw [hsplit] at hsum <;> field_simp [ne_of_gt hm_pos] <;> linarith

private theorem one_sub_cos_two_pi_ge {m k : Nat} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    8 / (m : ℝ) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let a : ℝ := Real.pi * (k : ℝ) / (m : ℝ)
  have hid : 1 - Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) = 2 * (Real.sin a) ^ 2 := by
    rw [show 2 * Real.pi * (k : ℝ) / (m : ℝ) = a + a by dsimp only [a]; ring, Real.cos_add]
    nlinarith [Real.cos_sq_add_sin_sq a]
  have hsin_lb : 2 / (m : ℝ) ≤ Real.sin a := by
    have hmul_div : ∀ x : ℝ, Real.pi / (m : ℝ) ≤ x → 0 ≤ x → x ≤ Real.pi / 2 → 2 / (m : ℝ) ≤ Real.sin x :=
      fun x hx_lb hx0 hx_half => le_trans (by
        calc 2 / (m : ℝ) = (2 / Real.pi) * (Real.pi / (m : ℝ)) := by field_simp [Real.pi_ne_zero, ne_of_gt hm_pos]
          _ ≤ (2 / Real.pi) * x := mul_le_mul_of_nonneg_left hx_lb (div_nonneg (by norm_num) Real.pi_pos.le))
        (Real.mul_le_sin hx0 hx_half)
    by_cases hhalf : 2 * k ≤ m
    · refine hmul_div a
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hk1)) hm_pos.le)
        (div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg k)) hm_pos.le) ?_
      dsimp only [a]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have hk2 : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhalf
      nlinarith [Real.pi_pos]
    · let u : ℝ := Real.pi - a; have hk_gt : m < 2 * k := Nat.lt_of_not_ge hhalf
      rw [← Real.sin_pi_sub a]; refine hmul_div u ?_ ?_ ?_
      · have hmk : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
          have hsub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hkm.le
          rw [← hsub]; exact_mod_cast (by omega : 1 ≤ m - k)
        rw [show u = Real.pi * ((m : ℝ) - (k : ℝ)) / (m : ℝ) by dsimp only [u, a]; field_simp [ne_of_gt hm_pos]]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le hmk) hm_pos.le
      · dsimp only [u, a]; have hkmr : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm.le
        rw [sub_nonneg, div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      · dsimp only [u, a]; have hgtr : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk_gt.le
        have ha_ge : Real.pi / 2 ≤ Real.pi * (k : ℝ) / (m : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hm_pos]; nlinarith [Real.pi_pos]
        linarith
  rw [hid]
  have hsq : (2 / (m : ℝ)) ^ 2 ≤ (Real.sin a) ^ 2 := pow_le_pow_left₀ (div_nonneg (by norm_num) hm_pos.le) hsin_lb 2
  rw [show (2 / (m : ℝ)) ^ 2 = 4 / (m : ℝ) ^ 2 by ring] at hsq
  have h8 : 2 * (4 / (m : ℝ) ^ 2) = 8 / (m : ℝ) ^ 2 := by ring
  linarith

private theorem f2Vec_card_two_pow (n : Nat) : (Fintype.card (F2Vec n) : ℝ) = (2 : ℝ) ^ n := by
  simp

private def f2Sign (b : Bool) : ℝ := if b then -1 else 1

private theorem walshChar_eq_f2Sign {n : Nat} (x y : F2Vec n) :
    (walshChar x y : ℝ) = f2Sign (f2Dot x y) := by
  unfold walshChar f2Sign; cases f2Dot x y <;> norm_num

-- Uniform `(X, Y)` expectation averaging lemma conditioned on two-party transcripts `τ`.
private theorem twoParty_uniform_avg_le {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (f : (Fin P.rounds → M) → F2Vec n → F2Vec n → ℝ)
    (c B : ℝ) (_hB : 0 ≤ B)
    (hbound : ∀ τ : Fin P.rounds → M,
      let Z : ℝ := ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ
      0 < Z → |∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ * (f τ x y - c)| ≤ Z * B) :
    |((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n,
        expect (runTwoParty P x y) (fun τ => f τ x y) - c| ≤ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hcard : (∑ _x : F2Vec n, ∑ _y : F2Vec n, (1 : ℝ)) = (2 : ℝ) ^ (2 * n) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, f2Vec_card_two_pow]
    rw [← pow_add, two_mul]
  let Z : (Fin P.rounds → M) → ℝ := fun τ => ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ
  have hZnn : ∀ τ, 0 ≤ Z τ := fun τ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => (runTwoParty P x y).nonneg τ
  have hdiff : ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n,
        expect (runTwoParty P x y) (fun τ => f τ x y) - c =
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ τ : Fin P.rounds → M, ∑ x : F2Vec n, ∑ y : F2Vec n,
        (runTwoParty P x y).p τ * (f τ x y - c) := by
    have hc : c = ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ _x : F2Vec n, ∑ _y : F2Vec n, c := by
      have hsumc : (∑ _x : F2Vec n, ∑ _y : F2Vec n, c) = c * (2 : ℝ) ^ (2 * n) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, f2Vec_card_two_pow]
        rw [← mul_assoc, ← pow_add, two_mul]; ring
      rw [hsumc]; field_simp [ne_of_gt h2pos]
    calc
      ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n,
          expect (runTwoParty P x y) (fun τ => f τ x y) - c
          = ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n,
              (expect (runTwoParty P x y) (fun τ => f τ x y) - c) := by
            nth_rw 1 [hc]; rw [← mul_sub]; congr 1; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_sub_distrib]
      _ = ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n, ∑ τ : Fin P.rounds → M,
            (runTwoParty P x y).p τ * (f τ x y - c) := by
            congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            unfold expect
            have hce : c = ∑ τ : Fin P.rounds → M, (runTwoParty P x y).p τ * c := by
              rw [← Finset.sum_mul, (runTwoParty P x y).sum_one, one_mul]
            nth_rw 1 [hce]; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ τ : Fin P.rounds → M, ∑ x : F2Vec n, ∑ y : F2Vec n,
            (runTwoParty P x y).p τ * (f τ x y - c) := by
            congr 1
            calc ∑ x : F2Vec n, ∑ y : F2Vec n, ∑ τ : Fin P.rounds → M, (runTwoParty P x y).p τ * (f τ x y - c)
                = ∑ x : F2Vec n, ∑ τ : Fin P.rounds → M, ∑ y : F2Vec n, (runTwoParty P x y).p τ * (f τ x y - c) :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = ∑ τ : Fin P.rounds → M, ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ * (f τ x y - c) :=
                  Finset.sum_comm
  have hτ_all : ∀ τ : Fin P.rounds → M,
      |∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ * (f τ x y - c)| ≤ Z τ * B := fun τ => by
    by_cases hpos : 0 < Z τ
    · exact hbound τ hpos
    · have hz : Z τ = 0 := le_antisymm (le_of_not_gt hpos) (hZnn τ)
      have hxy0 : ∀ x y : F2Vec n, (runTwoParty P x y).p τ = 0 := fun x y =>
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => (runTwoParty P x y).nonneg τ).mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ =>
            (runTwoParty P x y).nonneg τ)).mp hz x (Finset.mem_univ x)) y (Finset.mem_univ y)
      simp [hxy0, hz]
  have hsumZ : ∑ τ : Fin P.rounds → M, Z τ = (2 : ℝ) ^ (2 * n) := by
    dsimp only [Z]
    calc ∑ τ : Fin P.rounds → M, ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ
        = ∑ x : F2Vec n, ∑ τ : Fin P.rounds → M, ∑ y : F2Vec n, (runTwoParty P x y).p τ := Finset.sum_comm
      _ = ∑ x : F2Vec n, ∑ y : F2Vec n, ∑ τ : Fin P.rounds → M, (runTwoParty P x y).p τ :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = (2 : ℝ) ^ (2 * n) := by simp_rw [(runTwoParty P _ _).sum_one]; exact hcard
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr h2pos.le)]
  calc ((2 : ℝ) ^ (2 * n))⁻¹ * |∑ τ : Fin P.rounds → M, ∑ x : F2Vec n, ∑ y : F2Vec n,
        (runTwoParty P x y).p τ * (f τ x y - c)|
      ≤ ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ τ : Fin P.rounds → M,
          |∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ * (f τ x y - c)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr h2pos.le)
    _ ≤ ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ τ : Fin P.rounds → M, (Z τ * B) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hτ_all τ) (inv_nonneg.mpr h2pos.le)
    _ = B := by rw [← Finset.sum_mul, hsumZ]; field_simp [ne_of_gt h2pos]

/-- **MMPRTV '10 Low-`ε` Interactive Two-Party `IP₂` Impossibility
(`mmprtv_ip2_protocol_impossible`):**
For any `r`-round alternating two-party `ε`-DP protocol `P` over uniform `(X, Y) ∈ 𝔽₂^n × 𝔽₂^n`
and any transcript predictor `est`, its advantage over `1 / 2` in computing `⟨X, Y⟩_2` is at most
`(1 / 2) * (√(2 * (q^2 + (1 - q)^2)))^n` (`q = 1 / (e^ε + 1)`), decaying exponentially whenever
`ε < ln(√2 + 1)`. -/
theorem mmprtv_ip2_protocol_impossible {n : Nat} {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) {ε : ℝ} (hDP : IsTwoPartyPureDP P ε)
    (est : (Fin P.rounds → M) → Bool) :
    let q : ℝ := 1 / (Real.exp ε + 1)
    |((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n,
        probEvent (runTwoParty P x y) (fun τ => est τ = f2Dot x y) - 1 / 2| ≤
      (1 / 2 : ℝ) * (Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ n := by
  intro q
  have hprob_eq : ∀ x y : F2Vec n, probEvent (runTwoParty P x y) (fun τ => est τ = f2Dot x y) =
      expect (runTwoParty P x y) (fun τ => if est τ = f2Dot x y then (1 : ℝ) else 0) := fun x y => by
    unfold probEvent expect
    refine Finset.sum_congr rfl fun τ _ => by by_cases h : est τ = f2Dot x y <;> simp [h]
  simp_rw [hprob_eq]
  let B : ℝ := (1 / 2 : ℝ) * (Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ n
  refine twoParty_uniform_avg_le P (fun τ x y => if est τ = f2Dot x y then (1 : ℝ) else 0)
    (1 / 2) B (mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) n)) fun τ hpos => ?_
  obtain ⟨postA, postB, hfac, hA, hB⟩ := twoParty_posterior_sv P hDP τ hpos
  let Z : ℝ := ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ
  have hZnn : 0 ≤ Z := hpos.le
  have hZ_eq : (∑ x : F2Vec n, aliceLik P x τ) * (∑ y : F2Vec n, bobLik P y τ) = Z := by
    calc (∑ x, aliceLik P x τ) * (∑ y, bobLik P y τ)
        = ∑ x : F2Vec n, ∑ y : F2Vec n, aliceLik P x τ * bobLik P y τ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = Z := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            (twoParty_rect_factorization P x y τ).symm
  have hsum_eq : (∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ *
        ((if est τ = f2Dot x y then (1 : ℝ) else 0) - 1 / 2)) =
      ((1 / 2 : ℝ) * f2Sign (est τ) * Z) *
        (∑ x : F2Vec n, ∑ y : F2Vec n, postA.p x * postB.p y * (walshChar x y : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [hfac x y, hZ_eq, walshChar_eq_f2Sign]; unfold f2Sign
    cases est τ <;> cases f2Dot x y <;> simp <;> ring
  have hsgn : |f2Sign (est τ)| = 1 := by unfold f2Sign; cases est τ <;> norm_num
  rw [hsum_eq, abs_mul, abs_mul, abs_mul, hsgn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_one, abs_of_nonneg hZnn]
  calc ((1 / 2 : ℝ) * Z) * |∑ x : F2Vec n, ∑ y : F2Vec n, postA.p x * postB.p y * (walshChar x y : ℝ)|
      ≤ ((1 / 2 : ℝ) * Z) * (Real.sqrt (2 * (q ^ 2 + (1 - q) ^ 2))) ^ n :=
        mul_le_mul_of_nonneg_left (mmprtv_ip2_discrepancy_lb postA postB hA hB) (mul_nonneg (by norm_num) hZnn)
    _ = Z * B := by dsimp only [B]; ring

/-- **MMPRTV '10 Arbitrary-`ε` Modular Integer Inner-Product Lower Bound
(`mmprtv_int_ip_arbitrary_eps_lb`):**
For **every** `ε ≥ 0` (removing the `ε < ln(√2 + 1)` threshold), every `m ≥ 1`, and every
one-way Bob→Alice pure `ε`-DP protocol `P` on uniform `(X, Y) ∈ 𝔽₂^n × 𝔽₂^n`, Bob's transcript
leaves `ipInt X Y mod m` within total variation distance `((m - 1)/m) * (exp(-q n / (2 m^2)) +
exp(-q n / 4))` of uniform (`q = 1 / (e^ε + 1)`), forcing `Ω(√(q n / log n))` additive error on
`ipInt X Y`. -/
theorem mmprtv_int_ip_arbitrary_eps_lb {n m : Nat} (hm : 1 ≤ m) {M : Type*} [Fintype M]
    (P : TwoPartyProtocol n M) (h1way : ∀ r : Fin P.rounds, P.isAlice r = false)
    {ε : ℝ} (hDP : IsTwoPartyPureDP P ε) (est : (Fin P.rounds → M) → Nat) :
    let q : ℝ := 1 / (Real.exp ε + 1)
    |((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : F2Vec n, ∑ y : F2Vec n,
        probEvent (runTwoParty P x y) (fun τ => ipInt x y % m = est τ % m) - 1 / (m : ℝ)| ≤
      ((m - 1 : ℝ) / (m : ℝ)) *
        (Real.exp (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2))) + Real.exp (-(q * (n : ℝ) / 4))) := by
  intro q
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_nn : 0 ≤ (m - 1 : ℝ) / (m : ℝ) := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) hm_pos.le
  simp_rw [show ∀ x y : F2Vec n, probEvent (runTwoParty P x y) (fun τ => ipInt x y % m = est τ % m) =
      expect (runTwoParty P x y) (fun τ => if ipInt x y % m = est τ % m then (1 : ℝ) else 0) from
    fun x y => by unfold probEvent expect; exact Finset.sum_congr rfl fun τ _ => by dsimp only; split_ifs <;> simp]
  let B_int : ℝ := ((m - 1 : ℝ) / (m : ℝ)) *
    (Real.exp (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2))) + Real.exp (-(q * (n : ℝ) / 4)))
  refine twoParty_uniform_avg_le P
    (fun τ x y => if ipInt x y % m = est τ % m then (1 : ℝ) else 0) (1 / (m : ℝ)) B_int
    (by positivity) fun τ hpos => ?_
  obtain ⟨postA, postB, hfac, _, hB⟩ := twoParty_posterior_sv P hDP τ hpos
  let Z : ℝ := ∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ
  have hAlice1 : ∀ x : F2Vec n, aliceLik P x τ = 1 := fun x =>
    Finset.prod_eq_one fun r _ => by simp [h1way r]
  let ZB : ℝ := ∑ y : F2Vec n, bobLik P y τ
  have hZA : ∑ x : F2Vec n, aliceLik P x τ = (2 : ℝ) ^ n := by
    simp_rw [hAlice1]; simp [Finset.sum_const, nsmul_eq_mul]
  have hZ_eq : (2 : ℝ) ^ n * ZB = Z := by
    rw [← hZA, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => (twoParty_rect_factorization P x y τ).symm
  have hZB_pos : 0 < ZB := by
    by_contra hle
    have hZBnn : 0 ≤ ZB := Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun r _ => by
      split_ifs; exact zero_le_one; exact (P.bobStep r y _).nonneg _
    rw [le_antisymm (le_of_not_gt hle) hZBnn, mul_zero] at hZ_eq; linarith
  have hpostA : ∀ x : F2Vec n, postA.p x = (unifF2ProbDist n).p x := fun x => by
    rw [unifF2ProbDist_p]
    have hs : ∑ y : F2Vec n, (runTwoParty P x y).p τ =
        ∑ y : F2Vec n, ((2 : ℝ) ^ n * ZB) * (postA.p x * postB.p y) :=
      Finset.sum_congr rfl fun y _ => by rw [hfac x y, hZA]
    have lhs_eq : ∑ y : F2Vec n, (runTwoParty P x y).p τ = ZB := by
      simp_rw [fun y => twoParty_rect_factorization P x y τ, hAlice1 x, one_mul]; dsimp only [ZB]
    have rhs_eq : ∑ y : F2Vec n, ((2 : ℝ) ^ n * ZB) * (postA.p x * postB.p y) =
        ZB * ((2 : ℝ) ^ n * postA.p x) := by
      calc ∑ y : F2Vec n, ((2 : ℝ) ^ n * ZB) * (postA.p x * postB.p y)
          = ∑ y : F2Vec n, (((2 : ℝ) ^ n * ZB) * postA.p x) * postB.p y :=
            Finset.sum_congr rfl fun y _ => by ring
        _ = (((2 : ℝ) ^ n * ZB) * postA.p x) * ∑ y : F2Vec n, postB.p y := (Finset.mul_sum _ _ _).symm
        _ = ZB * ((2 : ℝ) ^ n * postA.p x) := by rw [postB.sum_one]; ring
    rw [lhs_eq, rhs_eq] at hs
    exact eq_inv_of_mul_eq_one_right (mul_left_cancel₀ (ne_of_gt hZB_pos) (by linarith)).symm
  let r₀ : Nat := est τ
  let ct : ℕ → F2Vec n → F2Vec n → ℝ := fun k x y =>
    Real.cos (2 * Real.pi * (k : ℝ) * (((ipInt x y : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) / (m : ℝ))
  have havg_eq : (∑ x : F2Vec n, ∑ y : F2Vec n, (runTwoParty P x y).p τ *
      ((if ipInt x y % m = r₀ % m then (1 : ℝ) else 0) - 1 / (m : ℝ))) =
      Z * ∑ y : F2Vec n, postB.p y * ((1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m,
        ∑ x : F2Vec n, (unifF2ProbDist n).p x * ct k x y) := by
    calc ∑ x, ∑ y, (runTwoParty P x y).p τ * ((if ipInt x y % m = r₀ % m then (1 : ℝ) else 0) - 1 / (m : ℝ))
        = ∑ x, ∑ y, (Z * ((unifF2ProbDist n).p x * postB.p y)) *
            ((1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m, ct k x y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [hfac x y, hZA, hZ_eq, hpostA x, mod_fourier_avg hm (ipInt x y) r₀]
      _ = Z * ∑ y, postB.p y * ((1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m,
            ∑ x, (unifF2ProbDist n).p x * ct k x y) := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          calc ∑ x, Z * ((unifF2ProbDist n).p x * postB.p y) * ((1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m, ct k x y)
              = ∑ x, ∑ k ∈ Finset.Ico 1 m, Z * postB.p y * (1 / (m : ℝ)) * (unifF2ProbDist n).p x * ct k x y :=
                Finset.sum_congr rfl fun x _ => by
                  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k ∈ Finset.Ico 1 m, ∑ x, Z * postB.p y * (1 / (m : ℝ)) * (unifF2ProbDist n).p x * ct k x y :=
                Finset.sum_comm
            _ = Z * (postB.p y * ((1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m,
                  ∑ x, (unifF2ProbDist n).p x * ct k x y)) := by
                have hk : ∀ k, (∑ x, Z * postB.p y * (1 / (m : ℝ)) * (unifF2ProbDist n).p x * ct k x y) =
                    (Z * postB.p y * (1 / (m : ℝ))) * ∑ x, (unifF2ProbDist n).p x * ct k x y := fun k => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
                simp_rw [hk, ← Finset.mul_sum]; ring
  have hcos_peel : ∀ (y : F2Vec n) (k : ℕ),
      |∑ x : F2Vec n, (unifF2ProbDist n).p x * ct k x y| ≤
      Real.exp (-(1 / 4 : ℝ) * (1 - Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) *
        (hammingWeight y : ℝ)) := fun y k => by
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
    let E : ℝ × ℝ := expectPlan (unifF2ProbDist n) (fun x => planExp θ (ipInt x y : ℤ))
    have hexp_eq : (∑ x, (unifF2ProbDist n).p x * ct k x y) =
        Real.cos (θ * (r₀ : ℝ)) * E.1 + Real.sin (θ * (r₀ : ℝ)) * E.2 := by
      have hpt : ∀ x : F2Vec n, ct k x y = Real.cos (θ * (r₀ : ℝ)) * Real.cos (θ * ((ipInt x y : ℤ) : ℝ)) +
          Real.sin (θ * (r₀ : ℝ)) * Real.sin (θ * ((ipInt x y : ℤ) : ℝ)) := fun x => by
        dsimp only [ct]; rw [show 2 * Real.pi * (k : ℝ) * (((ipInt x y : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) / (m : ℝ) =
          θ * ((ipInt x y : ℤ) : ℝ) - θ * (r₀ : ℝ) by dsimp only [θ]; push_cast; ring, Real.cos_sub]; ring
      dsimp only [E, expectPlan, planExp]
      simp_rw [hpt, mul_add, Finset.sum_add_distrib]; refine congrArg₂ (· + ·) ?_ ?_ <;>
        (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    have hcs : |Real.cos (θ * (r₀ : ℝ)) * E.1 + Real.sin (θ * (r₀ : ℝ)) * E.2| ≤ Real.sqrt (planNormSq E) := by
      have hsq : (Real.cos (θ * (r₀ : ℝ)) * E.1 + Real.sin (θ * (r₀ : ℝ)) * E.2) ^ 2 ≤ planNormSq E := by
        unfold planNormSq; nlinarith [sq_nonneg (Real.cos (θ * (r₀ : ℝ)) * E.2 - Real.sin (θ * (r₀ : ℝ)) * E.1),
          Real.cos_sq_add_sin_sq (θ * (r₀ : ℝ))]
      exact abs_le.mpr (abs_le_of_sq_le_sq'
        (by rw [Real.sq_sqrt (by unfold planNormSq; positivity)]; exact hsq)
        (Real.sqrt_nonneg _))
    rw [hexp_eq]; exact le_trans hcs (unif_fourier_peel n y θ)
  have hico_mul : ∀ B : ℝ, ∀ (g : ℕ → ℝ), (∀ k ∈ Finset.Ico 1 m, |g k| ≤ B) →
      |(1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m, g k| ≤ ((m - 1 : ℝ) / (m : ℝ)) * B := fun B g hg => by
    rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hm_pos.le)]
    calc (1 / (m : ℝ)) * |∑ k ∈ Finset.Ico 1 m, g k|
        ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m, |g k| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ _k ∈ Finset.Ico 1 m, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hg) (by positivity)
      _ = ((m - 1 : ℝ) / (m : ℝ)) * B := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          rw [Nat.cast_sub hm, Nat.cast_one]; ring
  have hgood_y : ∀ y : F2Vec n, (q / 4) * (n : ℝ) < (hammingWeight y : ℝ) →
      |(1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m, ∑ x : F2Vec n, (unifF2ProbDist n).p x * ct k x y| ≤
        ((m - 1 : ℝ) / (m : ℝ)) * Real.exp (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2))) := fun y hy =>
    hico_mul _ _ fun k hk => by
      rw [Finset.mem_Ico] at hk; refine le_trans (hcos_peel y k) (Real.exp_le_exp.mpr ?_)
      have h1 := one_sub_cos_two_pi_ge hm hk.1 hk.2
      have h2 := mul_le_mul h1 hy.le (mul_nonneg (div_nonneg hB.1.le (by norm_num)) (Nat.cast_nonneg n))
        (sub_nonneg.mpr (Real.cos_le_one _))
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h4 : (1 / 4 : ℝ) * (8 / (m : ℝ) ^ 2 * (q / 4 * (n : ℝ))) = q * (n : ℝ) / (2 * (m : ℝ) ^ 2) := by ring
      linarith
  have hbad_y : ∀ y : F2Vec n, |(1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m,
      ∑ x : F2Vec n, (unifF2ProbDist n).p x * ct k x y| ≤ (m - 1 : ℝ) / (m : ℝ) := fun y => by
    simpa using hico_mul 1 _ fun k _ => by
      calc |∑ x, (unifF2ProbDist n).p x * ct k x y| ≤ ∑ x, |(unifF2ProbDist n).p x * ct k x y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, (unifF2ProbDist n).p x * 1 := Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg ((unifF2ProbDist n).nonneg x)]
            exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) ((unifF2ProbDist n).nonneg x)
        _ = 1 := by simp [(unifF2ProbDist n).sum_one]
  rw [havg_eq, abs_mul, abs_of_nonneg hpos.le]; refine mul_le_mul_of_nonneg_left ?_ hpos.le
  let phiY : F2Vec n → ℝ := fun y => (1 / (m : ℝ)) *
    ∑ k ∈ Finset.Ico 1 m, ∑ x : F2Vec n, (unifF2ProbDist n).p x * ct k x y
  calc |∑ y : F2Vec n, postB.p y * phiY y| ≤ ∑ y : F2Vec n, postB.p y * |phiY y| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun y _ => by rw [abs_mul, abs_of_nonneg (postB.nonneg y)])
    _ ≤ ∑ y, postB.p y * (((m - 1 : ℝ) / (m : ℝ)) * Real.exp (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2))) +
            if (hammingWeight y : ℝ) ≤ (q / 4) * (n : ℝ) then (m - 1 : ℝ) / (m : ℝ) else 0) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
          by_cases hy : (hammingWeight y : ℝ) ≤ (q / 4) * (n : ℝ)
          · simp only [hy, ↓reduceIte]
            linarith [hbad_y y, mul_nonneg hm1_nn (Real.exp_pos (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2)))).le]
          · simp only [hy, ↓reduceIte, add_zero]; exact hgood_y y (lt_of_not_ge hy)) (postB.nonneg y)
    _ = ((m - 1 : ℝ) / (m : ℝ)) * Real.exp (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2))) +
          ((m - 1 : ℝ) / (m : ℝ)) * probEvent postB (fun y => (hammingWeight y : ℝ) ≤ (q / 4) * (n : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, postB.sum_one, one_mul]
        congr 1; unfold probEvent; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    _ ≤ ((m - 1 : ℝ) / (m : ℝ)) * (Real.exp (-(q * (n : ℝ) / (2 * (m : ℝ) ^ 2))) +
          Real.exp (-(q * (n : ℝ) / 4))) := by
        linarith [mul_le_mul_of_nonneg_left (sv_hw_lower_tail postB hB) hm1_nn]

end MMPRTVTwoPartyDP

/-! ## Section 5: `CSUZZ '19` & `BBGN '19` Shuffle Amplification (`Local ⊊ Shuffle ⊆ Central`) -/

section ShuffleAmplificationAndHierarchy

/-- Central pure `ε`-differential privacy (`IsCentralPureDP`). -/
def IsCentralPureDP {V Out : Type*} [Fintype Out] {n : Nat}
    (A : (Fin n → V) → ProbDist Out) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x x' : Fin n → V, DatasetAdj x x' → ∀ o : Out, (A x).p o ≤ Real.exp ε * (A x').p o

/-- Central approximate `(ε, δ)`-differential privacy (`IsCentralApproxDP`). -/
def IsCentralApproxDP {V Out : Type*} [Fintype Out] {n : Nat}
    (A : (Fin n → V) → ProbDist Out) (ε δ : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ δ ∧
    ∀ (x x' : Fin n → V), DatasetAdj x x' → ∀ (E : Out → Prop) [DecidablePred E],
      probEvent (A x) E ≤ Real.exp ε * probEvent (A x') E + δ

/-- Anonymized multiset histogram representation `histVec ms m : Fin (n + 1)`. -/
def histVec {n : Nat} {M : Type*} [Fintype M] [DecidableEq M]
    (ms : Fin n → M) (m : M) : Fin (n + 1) :=
  ⟨freqCount ms m, Nat.lt_succ_of_le (by
    unfold freqCount; exact (Finset.card_filter_le _ _).trans (by simp))⟩

/-- `CSUZZ '19` Shuffled Local Randomizer + Analyzer mechanism `ShuffleMech`. -/
noncomputable def ShuffleMech {V M Out : Type*} [Fintype M] [DecidableEq M] [Fintype Out]
    {n : Nat} (R : V → ProbDist M) (post : (M → Fin (n + 1)) → ProbDist Out)
    (x : Fin n → V) : ProbDist Out :=
  bindProbDist (mapProbDist histVec (prodSeqProbDist M n (fun i => R (x i)))) post

/-- **`Shuffle ⊆ Central` Inclusion (`shuffle_subset_central`):**
For every pure `ε`-LDP local randomizer `R` and analyzer `post`, `ShuffleMech R post` satisfies
pure `ε`-central DP and `(ε, 0)`-approximate central DP. -/
theorem shuffle_subset_central {V M Out : Type*} [Fintype M] [DecidableEq M] [Fintype Out]
    {n : Nat} (R : V → ProbDist M) (post : (M → Fin (n + 1)) → ProbDist Out)
    {ε : ℝ} (hLDP : IsPureLDP R ε) :
    IsCentralPureDP (ShuffleMech R post) ε ∧ IsCentralApproxDP (ShuffleMech R post) ε 0 := by
  have hprod_le : ∀ (m : Nat) (f g : Fin m → ProbDist M) (i₀ : Fin m),
      (∀ i ≠ i₀, f i = g i) → (∀ o, (f i₀).p o ≤ Real.exp ε * (g i₀).p o) →
      ∀ y : Fin m → M, (prodSeqProbDist M m f).p y ≤ Real.exp ε * (prodSeqProbDist M m g).p y :=
    fun m => by
      induction m with
      | zero => intro _ _ i₀; exact Fin.elim0 i₀
      | succ m ih =>
          intro f g i₀ hneq hi0 y
          change (f 0).p (y 0) * (prodSeqProbDist M m (fun i => f i.succ)).p (fun i => y i.succ) ≤
            Real.exp ε * ((g 0).p (y 0) *
              (prodSeqProbDist M m (fun i => g i.succ)).p (fun i => y i.succ))
          cases i₀ using Fin.cases with
          | zero =>
              have htail : (fun i : Fin m => f i.succ) = (fun i : Fin m => g i.succ) :=
                funext fun i => hneq i.succ (Fin.succ_ne_zero i)
              rw [htail]
              have hnn := (prodSeqProbDist M m (fun i => g i.succ)).nonneg (fun i => y i.succ)
              nlinarith [hi0 (y 0)]
          | succ j =>
              have h0 : f 0 = g 0 := hneq 0 (Fin.succ_ne_zero j).symm
              have ih' := ih (fun i => f i.succ) (fun i => g i.succ) j
                (fun i hi => hneq i.succ fun h => hi (Fin.succ_inj.mp h)) hi0 (fun i => y i.succ)
              rw [h0]; nlinarith [(g 0).nonneg (y 0)]
  have hdp : IsCentralPureDP (ShuffleMech R post) ε := by
    refine ⟨hLDP.1, fun x x' hadj o => ?_⟩
    rcases hadj with ⟨i₀, hi₀⟩
    have hpt : ∀ ms : Fin n → M, (prodSeqProbDist M n (fun i => R (x i))).p ms ≤
        Real.exp ε * (prodSeqProbDist M n (fun i => R (x' i))).p ms := fun ms =>
      hprod_le n (fun i => R (x i)) (fun i => R (x' i)) i₀
        (fun i hi => by rw [hi₀ i hi]) (fun m => hLDP.2 (x i₀) (x' i₀) m) ms
    unfold ShuffleMech bindProbDist mapProbDist; dsimp only
    calc ∑ h : M → Fin (n + 1),
          (∑ ms : Fin n → M, if histVec ms = h then (prodSeqProbDist M n _).p ms else 0) * (post h).p o
          ≤ ∑ h : M → Fin (n + 1), (∑ ms : Fin n → M, if histVec ms = h then
                Real.exp ε * (prodSeqProbDist M n (fun i => R (x' i))).p ms else 0) * (post h).p o :=
            Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum fun ms _ => by split_ifs; exact hpt ms; exact le_rfl) ((post h).nonneg o)
      _ = Real.exp ε * ∑ h : M → Fin (n + 1), (∑ ms : Fin n → M, if histVec ms = h then
              (prodSeqProbDist M n (fun i => R (x' i))).p ms else 0) * (post h).p o := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
            have hfactor : (∑ ms : Fin n → M, if histVec ms = h then
                Real.exp ε * (prodSeqProbDist M n (fun i => R (x' i))).p ms else 0) =
                Real.exp ε * ∑ ms : Fin n → M, if histVec ms = h then
                  (prodSeqProbDist M n (fun i => R (x' i))).p ms else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ms _ => by split_ifs <;> ring
            rw [hfactor]; ring
  refine ⟨hdp, hdp.1, le_rfl, fun x x' hadj E _ => ?_⟩
  unfold probEvent
  calc ∑ o : Out, (if E o then (ShuffleMech R post x).p o else 0)
        ≤ ∑ o : Out, (if E o then Real.exp ε * (ShuffleMech R post x').p o else 0) :=
          Finset.sum_le_sum fun o _ => by split_ifs; exact hdp.2 x x' hadj o; exact le_rfl
    _ = Real.exp ε * ∑ o : Out, (if E o then (ShuffleMech R post x').p o else 0) + 0 := by
          rw [add_zero, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring

/-- 1-bit BBGN local randomizer outputting `!x` with probability `γ / 2`. -/
noncomputable def shufflerBitRandomizer (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (x : Bool) :
    ProbDist Bool :=
  bernProbDist (if x then 1 - γ / 2 else γ / 2)
    (by split_ifs <;> linarith) (by split_ifs <;> linarith)

/-- `shufflerBitRandomizer γ` satisfies pure `log(2/γ - 1)`-LDP (`0 < γ ≤ 1`). -/
theorem shufflerBitRandomizer_isPureLDP {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    IsPureLDP (shufflerBitRandomizer γ h0.le h1) (Real.log (2 / γ - 1)) := by
  have hge1 : 1 ≤ 2 / γ - 1 := by
    have : 2 ≤ 2 / γ := by rw [le_div_iff₀ h0]; linarith
    linarith
  refine ⟨Real.log_nonneg hge1, fun x x' b => ?_⟩
  rw [Real.exp_log (by linarith)]
  have hid : (2 / γ - 1) * (γ / 2) = 1 - γ / 2 := by field_simp [ne_of_gt h0]
  have hid2 : 1 - γ / 2 ≤ (2 / γ - 1) * (1 - γ / 2) := le_mul_of_one_le_left (by linarith) hge1
  have hid3 : γ / 2 ≤ (2 / γ - 1) * (1 - γ / 2) := le_trans (by linarith) hid2
  unfold shufflerBitRandomizer bernProbDist
  cases x <;> cases x' <;> cases b <;> simp <;> try nlinarith [hid, hid2, hid3]

/-- BBGN '19 privacy blanket coin distribution `(B, U) ~ Bern(γ) × Unif(Bool)`. -/
noncomputable def blanketDist (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : ProbDist (Bool × Bool) :=
  prodProbDist (bernProbDist γ h0 h1) (bernProbDist (1 / 2) (by norm_num) (by norm_num))

/-- BBGN '19 privacy blanket channel: emits uniform blanket bit `U` when `B = true`, else `x`. -/
def blanketChan (x : Bool) (bu : Bool × Bool) : Bool :=
  if bu.1 then bu.2 else x

/-- **BBGN '19 Privacy Blanket Decomposition (`bbgn_privacy_blanket`):**
Drawing `(B, U) ~ Bern(γ) × Unif(Bool)` and emitting `if B then U else x` has the exact same
marginal law as `shufflerBitRandomizer γ x`. -/
theorem bbgn_privacy_blanket (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (x b : Bool) :
    (mapProbDist (blanketChan x) (blanketDist γ h0 h1)).p b =
      (shufflerBitRandomizer γ h0 h1 x).p b := by
  unfold mapProbDist blanketDist prodProbDist bernProbDist shufflerBitRandomizer blanketChan
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases x <;> cases b <;> simp [bernProbDist] <;> ring

private def hitSumFin {n : Nat} (y : Fin n → Bool) : Fin (n + 1) :=
  ⟨hitCount (fun i f => f i) y, Nat.lt_succ_of_le (by
    unfold hitCount; exact (Finset.card_filter_le _ _).trans (by simp))⟩

/-- Anonymized shuffled binary summation mechanism `shuffleBinarySum`. -/
noncomputable def shuffleBinarySum (n : Nat) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (x : Fin n → Bool) : ProbDist (Fin (n + 1)) :=
  mapProbDist hitSumFin (prodSeqProbDist Bool n (fun i => shufflerBitRandomizer γ h0 h1 (x i)))

private theorem iidProbDist_p_eq_prod {α : Type*} [Fintype α] :
    ∀ (n : Nat) (D : ProbDist α) (ω : Fin n → α),
      (iidProbDist α n D).p ω = ∏ i : Fin n, D.p (ω i)
  | 0, _, _ => by change (1 : ℝ) = _; simp
  | n + 1, D, ω => by
      change D.p (ω 0) * (iidProbDist α n D).p (fun i => ω i.succ) = ∏ i : Fin (n + 1), D.p (ω i)
      rw [iidProbDist_p_eq_prod n D, Fin.prod_univ_succ]

private theorem map_prodSeqProbDist_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] :
    ∀ (n : Nat) (f : Fin n → α → β) (Ds : Fin n → ProbDist α) (y : Fin n → β),
      (prodSeqProbDist β n (fun i => mapProbDist (f i) (Ds i))).p y =
        ∑ ω : Fin n → α, if (fun i => f i (ω i)) = y then (prodSeqProbDist α n Ds).p ω else 0
  | 0, f, Ds, y => by
      let e : (Fin 0 → α) ≃ Fin 1 :=
        { toFun := fun _ => 0, invFun := fun _ => Fin.elim0
          left_inv := fun g => funext fun i => Fin.elim0 i, right_inv := fun i => Fin.ext (by omega) }
      unfold prodSeqProbDist seqZeroProbDist; dsimp only
      rw [Fintype.sum_equiv e _ (fun _ => (1 : ℝ)) (fun g => by
        have h : (fun i : Fin 0 => f i (g i)) = y := funext fun i => Fin.elim0 i; simp [h])]
      simp
  | n + 1, f, Ds, y => by
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun g => (g 0, fun i => g i.succ), invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun g => funext fun i => by cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have ih := map_prodSeqProbDist_eq n (fun i => f i.succ) (fun i => Ds i.succ) (fun i => y i.succ)
      have heq_f : ∀ a : α, ∀ g : Fin n → α,
          ((fun i : Fin (n + 1) => f i (Fin.cases a g i)) = y) ↔
            (f 0 a = y 0 ∧ (fun i : Fin n => f i.succ (g i)) = (fun i => y i.succ)) := fun a g =>
        ⟨fun h => ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩,
         fun ⟨h0, ht⟩ => funext fun i => by
           cases i using Fin.cases with | zero => exact h0 | succ j => exact congrFun ht j⟩
      change (mapProbDist (f 0) (Ds 0)).p (y 0) *
          (prodSeqProbDist β n (fun i => mapProbDist (f i.succ) (Ds i.succ))).p (fun i => y i.succ) = _
      conv_rhs =>
        rw [Fintype.sum_equiv e
          (fun ω => if (fun i => f i (ω i)) = y then (prodSeqProbDist α (n + 1) Ds).p ω else 0)
          (fun p => if f 0 p.1 = y 0 ∧ (fun i => f i.succ (p.2 i)) = (fun i => y i.succ) then
            (Ds 0).p p.1 * (prodSeqProbDist α n (fun i => Ds i.succ)).p p.2 else 0)
          (fun g => by
            dsimp only [e]
            have h1 : (fun i : Fin (n + 1) => f i (g i)) =
                (fun i => f i (Fin.cases (g 0) (fun j => g j.succ) i)) :=
              funext fun i => congrArg (f i) (by cases i using Fin.cases <;> rfl)
            change (if (fun i => f i (g i)) = y then
                (Ds 0).p (g 0) * (prodSeqProbDist α n (fun i => Ds i.succ)).p (fun j => g j.succ)
              else 0) = _
            by_cases hc : (fun i : Fin (n + 1) => f i (g i)) = y
            · have hc' := (heq_f (g 0) (fun j => g j.succ)).mp (by rwa [← h1])
              simp [hc, hc']
            · have hc' : ¬(f 0 (g 0) = y 0 ∧ (fun i : Fin n => f i.succ (g i.succ)) = fun i => y i.succ) :=
                fun h => hc (h1.trans ((heq_f (g 0) (fun j => g j.succ)).mpr h))
              simp [hc, hc']),
          Fintype.sum_prod_type]
      rw [ih]; unfold mapProbDist; dsimp only; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by
        by_cases hc1 : f 0 a = y 0 <;> by_cases hc2 : (fun i => f i.succ (g i)) = fun i => y i.succ <;>
          simp [hc1, hc2]

private theorem iid_eq_prodSeqProbDist {α : Type*} [Fintype α] :
    ∀ (n : Nat) (D : ProbDist α) (ω : Fin n → α),
      (iidProbDist α n D).p ω = (prodSeqProbDist α n (fun _ => D)).p ω
  | 0, _, _ => rfl
  | n + 1, D, ω => by
      change D.p (ω 0) * (iidProbDist α n D).p (fun i => ω i.succ) =
        D.p (ω 0) * (prodSeqProbDist α n (fun _ => D)).p (fun i => ω i.succ)
      rw [iid_eq_prodSeqProbDist n D]

private theorem shuffleBinarySum_probEvent_blanket {n : Nat} (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (x : Fin n → Bool) (E : Fin (n + 1) → Prop) [DecidablePred E] :
    probEvent (shuffleBinarySum n γ h0 h1 x) E =
      probEvent (iidProbDist (Bool × Bool) n (blanketDist γ h0 h1))
        (fun bus => E (hitSumFin fun i => blanketChan (x i) (bus i))) := by
  have h1way : ∀ i : Fin n, mapProbDist (blanketChan (x i)) (blanketDist γ h0 h1) =
      shufflerBitRandomizer γ h0 h1 (x i) := fun i => by
    have hp := fun b => bbgn_privacy_blanket γ h0 h1 (x i) b
    cases hm : mapProbDist (blanketChan (x i)) (blanketDist γ h0 h1)
    cases hs : shufflerBitRandomizer γ h0 h1 (x i)
    congr 1; funext b; have := hp b; rw [hm, hs] at this; exact this
  have hprob : ∀ ms : Fin n → Bool,
      (prodSeqProbDist Bool n (fun i => shufflerBitRandomizer γ h0 h1 (x i))).p ms =
        ∑ bus : Fin n → Bool × Bool,
          if (fun i => blanketChan (x i) (bus i)) = ms then
            (iidProbDist (Bool × Bool) n (blanketDist γ h0 h1)).p bus else 0 := fun ms => by
    have hprod : prodSeqProbDist Bool n (fun i => shufflerBitRandomizer γ h0 h1 (x i)) =
        prodSeqProbDist Bool n (fun i => mapProbDist (blanketChan (x i)) (blanketDist γ h0 h1)) := by
      congr 1; funext i; exact (h1way i).symm
    rw [hprod, map_prodSeqProbDist_eq]
    refine Finset.sum_congr rfl fun bus _ => ?_; rw [iid_eq_prodSeqProbDist]
    by_cases hc : (fun i => blanketChan (x i) (bus i)) = ms <;> simp [hc]
  unfold probEvent shuffleBinarySum mapProbDist; dsimp only
  calc
    ∑ s : Fin (n + 1), (if E s then ∑ ms : Fin n → Bool,
        if hitSumFin ms = s then
          (prodSeqProbDist Bool n (fun i => shufflerBitRandomizer γ h0 h1 (x i))).p ms else 0 else 0)
        = ∑ s : Fin (n + 1), ∑ ms : Fin n → Bool,
            if E s ∧ hitSumFin ms = s then
              (prodSeqProbDist Bool n (fun i => shufflerBitRandomizer γ h0 h1 (x i))).p ms
            else 0 := Finset.sum_congr rfl fun s _ => by by_cases hE : E s <;> simp [hE]
    _ = ∑ ms : Fin n → Bool, ∑ s : Fin (n + 1),
            if E s ∧ hitSumFin ms = s then
              (prodSeqProbDist Bool n (fun i => shufflerBitRandomizer γ h0 h1 (x i))).p ms
            else 0 := Finset.sum_comm
    _ = ∑ ms, (prodSeqProbDist Bool n (fun i => shufflerBitRandomizer γ h0 h1 (x i))).p ms *
            (if E (hitSumFin ms) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun ms _ => ?_; rw [Finset.sum_eq_single (hitSumFin ms)]
          · by_cases hE : E (hitSumFin ms) <;> simp [hE]
          · intro s _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ ms, ∑ bus, (if (fun i => blanketChan (x i) (bus i)) = ms then
            (iidProbDist (Bool × Bool) n (blanketDist γ h0 h1)).p bus else 0) *
            (if E (hitSumFin ms) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun ms _ => by rw [hprob ms, Finset.sum_mul]
    _ = ∑ bus, if E (hitSumFin fun i => blanketChan (x i) (bus i)) then
            (iidProbDist (Bool × Bool) n (blanketDist γ h0 h1)).p bus else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun bus _ => ?_
          rw [Finset.sum_eq_single (fun i => blanketChan (x i) (bus i))]
          · simp only [↓reduceIte]; by_cases hE : E (hitSumFin fun i => blanketChan (x i) (bus i)) <;> simp [hE]
          · intro ms _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- **BBGN '19 Shuffled Binary Summation Utility (`shuffle_binary_utility`):**
Using `shufflerBitRandomizer γ`, the deviation `|S - ∑ x_i|` is bounded by the total number of
blanket users `B ~ Bin(n, γ)`, giving `Pr[|S - ∑ x_i| ≥ 2 γ n] ≤ exp(-γ n / 3)` (`O(log(1/δ))`
additive error independent of `n` when `γ n = Θ(log(1/δ))`). -/
theorem shuffle_binary_utility {n : Nat} (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (x : Fin n → Bool) :
    probEvent (shuffleBinarySum n γ h0 h1 x)
        (fun s => 2 * γ * (n : ℝ) ≤ |(s.val : ℝ) - (hitCount (fun i f => f i) x : ℝ)|) ≤
      Real.exp (-(γ * (n : ℝ)) / 3) := by
  rw [shuffleBinarySum_probEvent_blanket]
  let Dblank := blanketDist γ h0 h1
  let Xb : Fin n → (Fin n → Bool × Bool) → Bool := fun i bus => (bus i).1
  have hAll : HasAllSubsetProdBound (iidProbDist (Bool × Bool) n Dblank) Xb γ := by
    have hAll' : HasAllSubsetProdBound (iidProbDist (Bool × Bool) n Dblank)
        (fun i bus => decide ((bus i).1 = true)) γ := by
      refine iid_hasAllSubsetProdBound (n := n) Dblank (fun _ bu => bu.1 = true) h0 fun _ => ?_
      unfold probEvent Dblank blanketDist prodProbDist bernProbDist; dsimp only
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp; linarith
    simpa [Xb] using hAll'
  have hmono : probEvent (iidProbDist (Bool × Bool) n Dblank)
        (fun bus => 2 * γ * (n : ℝ) ≤ |((hitSumFin fun i => blanketChan (x i) (bus i)).val : ℝ) -
            (hitCount (fun i f => f i) x : ℝ)|) ≤
      probEvent (iidProbDist (Bool × Bool) n Dblank)
        (fun bus => (1 + 1 : ℝ) * γ * (n : ℝ) ≤ (hitCount Xb bus : ℝ)) := by
    refine probEvent_mono _ fun bus hbus => ?_
    have hdiff_le : |((hitSumFin fun i => blanketChan (x i) (bus i)).val : ℝ) -
        (hitCount (fun i f => f i) x : ℝ)| ≤ (hitCount Xb bus : ℝ) := by
      have hid : ((hitSumFin fun i => blanketChan (x i) (bus i)).val : ℝ) -
          (hitCount (fun i f => f i) x : ℝ) = ∑ i : Fin n,
            ((if blanketChan (x i) (bus i) then (1 : ℝ) else 0) - (if x i then 1 else 0)) := by
        unfold hitSumFin hitCount hitSet; simp_rw [Finset.card_filter]; push_cast
        rw [← Finset.sum_sub_distrib]
      have htri : |∑ i : Fin n, ((if blanketChan (x i) (bus i) then (1 : ℝ) else 0) -
            (if x i then 1 else 0))| ≤ ∑ i : Fin n, (if (bus i).1 then (1 : ℝ) else 0) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        unfold blanketChan; cases (bus i).1 <;> cases (bus i).2 <;> cases x i <;> norm_num
      have hxb : (hitCount Xb bus : ℝ) = ∑ i : Fin n, (if (bus i).1 then (1 : ℝ) else 0) := by
        unfold hitCount hitSet; dsimp only [Xb]; rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases (bus i).1 <;> simp
      rw [hid, hxb]; exact htri
    linarith
  have hch := ik10_chernoff_mult_upper (iidProbDist (Bool × Bool) n Dblank) Xb h0 (by norm_num) le_rfl hAll
  rw [show -((1 : ℝ) ^ 2 * γ * (n : ℝ)) / 3 = -(γ * (n : ℝ)) / 3 by ring] at hch
  exact le_trans hmono hch

private theorem bern_lower_tail_chernoff {m : Nat} (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    probEvent (iidProbDist Bool m (bernProbDist γ h0 h1))
        (fun B => (hitCount (fun i f => f i) B : ℝ) ≤ (γ / 4) * (m : ℝ)) ≤
      Real.exp (-(γ * (m : ℝ) / 4)) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  let D := iidProbDist Bool m (bernProbDist γ h0 h1)
  have hmarkov : Real.exp (-(γ * (m : ℝ) / 4)) *
      probEvent D (fun B => (hitCount (fun i f => f i) B : ℝ) ≤ (γ / 4) * (m : ℝ)) ≤
      expect D (fun B => Real.exp (-Real.log 2 * (hitCount (fun i f => f i) B : ℝ))) := by
    unfold probEvent expect; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases hb : (hitCount (fun i f => f i) B : ℝ) ≤ (γ / 4) * (m : ℝ)
    · simp only [hb, ↓reduceIte]; rw [mul_comm (Real.exp (-(γ * (m : ℝ) / 4))) (D.p B)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (D.nonneg B)
      have hm1 := mul_le_mul_of_nonneg_left hb (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      have hm2 := mul_le_mul_of_nonneg_right hlog2
        (mul_nonneg (div_nonneg h0 (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg m))
      linarith
    · simp only [hb, ↓reduceIte, mul_zero]; exact mul_nonneg (D.nonneg B) (Real.exp_pos _).le
  have hprod : expect D (fun B => Real.exp (-Real.log 2 * (hitCount (fun i f => f i) B : ℝ))) =
      ∏ _i : Fin m, expect (bernProbDist γ h0 h1)
        (fun b => Real.exp (-Real.log 2 * (if b then 1 else 0))) := by
    have hc : expect D (fun B => Real.exp (-Real.log 2 * (hitCount (fun i f => f i) B : ℝ))) =
        expect D (fun B => ∏ i : Fin m, Real.exp (-Real.log 2 * (if B i then 1 else 0))) := by
      unfold expect; refine Finset.sum_congr rfl fun B _ => ?_; dsimp only; congr 1
      have hcnt : (hitCount (fun i f => f i) B : ℝ) = ∑ i : Fin m, (if B i then (1 : ℝ) else 0) := by
        unfold hitCount hitSet; rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases B i <;> simp
      rw [hcnt, Finset.mul_sum, Real.exp_sum]
    rw [hc]
    exact expect_iidProbDist_prod (bernProbDist γ h0 h1) m
      (fun _ b => Real.exp (-Real.log 2 * (if b then 1 else 0)))
  have hmgf : expect D (fun B => Real.exp (-Real.log 2 * (hitCount (fun i f => f i) B : ℝ))) ≤
      Real.exp (-(γ * (m : ℝ) / 2)) := by
    rw [hprod]
    calc ∏ _i : Fin m, expect (bernProbDist γ h0 h1) (fun b => Real.exp (-Real.log 2 * (if b then 1 else 0)))
        ≤ ∏ _i : Fin m, Real.exp (-(γ / 2)) :=
          Finset.prod_le_prod₀ (fun _ _ => by
            unfold expect
            exact Finset.sum_nonneg fun _ _ => mul_nonneg ((bernProbDist γ h0 h1).nonneg _) (Real.exp_pos _).le)
            fun _ _ => by
              have hpoint : ∀ b : Bool,
                  Real.exp (-Real.log 2 * if b = true then (1 : ℝ) else 0) =
                    if b = true then (1 / 2 : ℝ) else 1 := fun b => by
                cases b <;> simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              unfold expect bernProbDist; rw [Fintype.sum_bool]
              dsimp only; rw [hpoint true, hpoint false]
              simp only [↓reduceIte, Bool.false_eq_true, mul_one]
              linarith [Real.add_one_le_exp (-(γ / 2))]
      _ = Real.exp (-(γ * (m : ℝ) / 2)) := by
            rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]; congr 1; ring
  have hdiv : probEvent D (fun B => (hitCount (fun i f => f i) B : ℝ) ≤ (γ / 4) * (m : ℝ)) ≤
      Real.exp (-(γ * (m : ℝ) / 2)) / Real.exp (-(γ * (m : ℝ) / 4)) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact le_trans hmarkov hmgf
  rw [← Real.exp_sub] at hdiv
  rwa [show -(γ * (m : ℝ) / 2) - -(γ * (m : ℝ) / 4) = -(γ * (m : ℝ) / 4) by ring] at hdiv

private theorem blanket_slice_card_rec {m : Nat} (S : Finset (Fin m)) (s : Nat) :
    let A : Nat → Finset (Fin m → Bool) := fun k =>
      Finset.univ.filter fun u : Fin m → Bool => (S.filter fun i => u i = true).card = k
    (A s).card * (S.card - s) = (A (s + 1)).card * (s + 1) := by
  intro A
  let L := Finset.univ.filter fun p : (Fin m → Bool) × Fin m => p.1 ∈ A s ∧ p.2 ∈ S ∧ p.1 p.2 = false
  let R := Finset.univ.filter fun q : (Fin m → Bool) × Fin m => q.1 ∈ A (s + 1) ∧ q.2 ∈ S ∧ q.1 q.2 = true
  have hL : L.card = (A s).card * (S.card - s) := by
    have hprod : L = ((A s).sigma (fun u => S.filter fun i => u i = false)).map
        ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩ := by
      ext ⟨u, i⟩; dsimp only [L]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun ⟨hu, hi, huf⟩ => ⟨⟨u, i⟩, ⟨hu, hi, huf⟩, rfl⟩,
        fun ⟨⟨_, _⟩, ⟨hu, hi, huf⟩, heq⟩ => by cases heq; exact ⟨hu, hi, huf⟩⟩
    rw [hprod, Finset.card_map, Finset.card_sigma]
    have hsum : ∑ u ∈ A s, (S.filter fun i => u i = false).card = ∑ _u ∈ A s, (S.card - s) :=
      Finset.sum_congr rfl fun u hu => by
        have hc : (S.filter fun i => u i = true).card = s := by simpa [A] using (Finset.mem_filter.mp hu).2
        have hdisj : Disjoint (S.filter fun i => u i = true) (S.filter fun i => u i = false) :=
          Finset.disjoint_filter.mpr fun i _ h1 h2 => by simp [h1] at h2
        have hun := Finset.card_union_of_disjoint hdisj
        have hun_eq : (S.filter fun i => u i = true) ∪ (S.filter fun i => u i = false) = S := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi, fun hi => by cases u i <;> simp [hi]⟩
        rw [hun_eq, hc] at hun; omega
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have hR : R.card = (A (s + 1)).card * (s + 1) := by
    have hprod : R = ((A (s + 1)).sigma (fun v => S.filter fun i => v i = true)).map
        ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩ := by
      ext ⟨v, i⟩; dsimp only [R]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun ⟨hv, hi, hvt⟩ => ⟨⟨v, i⟩, ⟨hv, hi, hvt⟩, rfl⟩,
        fun ⟨⟨_, _⟩, ⟨hv, hi, hvt⟩, heq⟩ => by cases heq; exact ⟨hv, hi, hvt⟩⟩
    rw [hprod, Finset.card_map, Finset.card_sigma]
    have hsum : ∑ v ∈ A (s + 1), (S.filter fun i => v i = true).card = ∑ _v ∈ A (s + 1), (s + 1) :=
      Finset.sum_congr rfl fun v hv => by simpa [A] using (Finset.mem_filter.mp hv).2
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have hbij : L.card = R.card := by
    refine Finset.card_bij (fun p _ => (fun j => if j = p.2 then true else p.1 j, p.2)) ?_ ?_ ?_
    · rintro ⟨u, i⟩ hp
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp; rcases hp with ⟨hu, hi, huf⟩
      have hu_card : (S.filter fun j => u j = true).card = s := by simpa [A] using (Finset.mem_filter.mp hu).2
      have hins : (S.filter fun j => (if j = i then true else u j) = true) =
          insert i (S.filter fun j => u j = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]; by_cases hj : j = i <;> simp [hj, hi]
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi, by simp⟩
      dsimp only; rw [hins, Finset.card_insert_of_notMem (by simp [Finset.mem_filter, huf]), hu_card]
    · rintro ⟨u1, i1⟩ hp1 ⟨u2, i2⟩ hp2 heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hu_eq, rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      refine Prod.ext (funext fun j => ?_) rfl
      by_cases hj : j = i1
      · subst hj; exact hp1.2.2.trans hp2.2.2.symm
      · exact by simpa [hj] using congrFun hu_eq j
    · rintro ⟨v, i⟩ hq
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hq; rcases hq with ⟨hv, hi, hvt⟩
      have hv_card : (S.filter fun j => v j = true).card = s + 1 := by simpa [A] using (Finset.mem_filter.mp hv).2
      let u : Fin m → Bool := fun j => if j = i then false else v j
      refine ⟨(u, i), ?_, ?_⟩
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi, by simp [u]⟩
        have her : (S.filter fun j => u j = true) = (S.filter fun j => v j = true).erase i := by
          ext j; by_cases hj : j = i <;> simp [u, hj]
        rw [her, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi, hvt⟩), hv_card, Nat.add_sub_cancel]
      · refine Prod.ext (funext fun j => ?_) rfl
        by_cases hj : j = i <;> simp [u, hj, hvt]
  rw [← hL, ← hR, hbij]

private theorem hitSumFin_comp_equiv {n : Nat} (σ : Fin n ≃ Fin n) (f : Fin n → Bool) :
    hitSumFin (fun j => f (σ j)) = hitSumFin f := by
  apply Fin.ext
  change (Finset.univ.filter fun j => f (σ j) = true).card = (Finset.univ.filter fun i => f i = true).card
  refine Finset.card_bij (fun j _ => σ j) (fun _ hj => by
      rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩)
    (fun _ _ _ _ h => σ.injective h) fun i hi => by
      rw [Finset.mem_filter] at hi
      exact ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi.2⟩, by simp⟩

private theorem hoeffding_blanket_subset {m : Nat} (S : Finset (Fin m)) {δ : ℝ} (hδ0 : 0 < δ)
    (hb64 : 64 * Real.log (4 / δ) ≤ (S.card : ℝ)) :
    probEvent (unifF2ProbDist m) (fun u => (S.card : ℝ) / 8 ≤
      |(((S.filter fun i => u i = true).card : Nat) : ℝ) - (S.card : ℝ) / 2|) ≤ δ / 2 := by
  let b := S.card
  let eS : S ≃ Fin b := Fintype.equivFinOfCardEq (by simp [b])
  let Xs : Fin b → (Fin m → Bool) → Bool := fun k u => u (eS.symm k).val
  have hSub : ∀ (f : Bool → Bool),
      expect (bernProbDist (1 / 2) (by norm_num) (by norm_num))
        (fun y => if f y = true then 1 else 0) ≤ 1 / 2 →
      HasAllSubsetProdBound (unifF2ProbDist m) (fun k u => f (Xs k u)) (1 / 2) := fun f hf T => by
    let T' : Finset (Fin m) := T.image fun k => (eS.symm k).val
    have hinj : Function.Injective (fun k : Fin b => (eS.symm k).val) :=
      Subtype.val_injective.comp eS.symm.injective
    let g : Fin m → Bool → ℝ := fun i y => if i ∈ T' then (if f y then 1 else 0) else 1
    have hprod : ∀ u : Fin m → Bool, subsetProd (fun k u => f (Xs k u)) T u = ∏ i : Fin m, g i (u i) := fun u => by
      unfold subsetProd boolInd Xs
      calc ∏ k ∈ T, (if f (u (eS.symm k).val) = true then (1 : ℝ) else 0)
          = ∏ i ∈ T', (if f (u i) = true then 1 else 0) :=
            (Finset.prod_image (f := fun i => if f (u i) = true then (1 : ℝ) else 0)
              fun _ _ _ _ h => hinj h).symm
        _ = ∏ i : Fin m, g i (u i) := by rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hexp : expect (unifF2ProbDist m) (subsetProd (fun k u => f (Xs k u)) T) =
        ∏ i : Fin m, expect (bernProbDist (1 / 2) (by norm_num) (by norm_num)) (g i) := by
      have hc : expect (unifF2ProbDist m) (subsetProd (fun k u => f (Xs k u)) T) =
          expect (unifF2ProbDist m) (fun u => ∏ i : Fin m, g i (u i)) := by
        unfold expect; exact Finset.sum_congr rfl fun u _ => by rw [hprod u]
      rw [hc]; exact expect_prodSeqProbDist_prod m _ g
    rw [hexp]
    calc ∏ i : Fin m, expect (bernProbDist (1 / 2) (by norm_num) (by norm_num)) (g i)
        ≤ ∏ i : Fin m, (if i ∈ T' then (1 / 2 : ℝ) else 1) :=
          Finset.prod_le_prod₀ (fun i _ => by
            unfold expect bernProbDist; rw [Fintype.sum_bool]
            dsimp only [g]; split_ifs <;> norm_num) fun i _ => by
            dsimp only [g]
            split_ifs
            · exact hf
            · exact (expect_const _ 1).le
      _ = (1 / 2 : ℝ) ^ T.card := by
            rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
            dsimp only [T']; rw [Finset.card_image_of_injective T hinj]
  have hUp := hSub id (by unfold expect bernProbDist; rw [Fintype.sum_bool]; norm_num)
  have hLo := hSub not (by unfold expect bernProbDist; rw [Fintype.sum_bool]; norm_num)
  rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num] at hLo
  have hcnt : ∀ u : Fin m → Bool, hitCount Xs u = (S.filter fun i => u i = true).card := fun u => by
    unfold hitCount hitSet Xs; refine Finset.card_bij (fun k _ => (eS.symm k).val)
      (fun k hk => by
        rw [Finset.mem_filter] at hk
        exact Finset.mem_filter.mpr ⟨(eS.symm k).2, hk.2⟩)
      (fun _ _ _ _ h => eS.symm.injective (Subtype.ext h)) fun i hi => by
        rw [Finset.mem_filter] at hi
        exact ⟨eS ⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [eS.symm_apply_apply, hi.2]⟩,
          by simp⟩
  have hhoef := ik10_hoeffding_two_sided (unifF2ProbDist m) Xs (δ := 1 / 2) (η := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) hUp hLo
  simp_rw [hcnt, show (1 / 8 : ℝ) * (b : ℝ) = (b : ℝ) / 8 by ring,
    show (1 / 2 : ℝ) * (b : ℝ) = (b : ℝ) / 2 by ring,
    show -2 * (1 / 8 : ℝ) ^ 2 * (b : ℝ) = -(b : ℝ) / 32 by ring] at hhoef
  have hexp_b : Real.exp (-(b : ℝ) / 32) ≤ δ / 4 := by
    have h2 := Real.exp_le_exp.mpr (by dsimp only [b] at *; linarith : -(b : ℝ) / 32 ≤ -Real.log (4 / δ))
    rwa [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div] at h2
  linarith

/-- **BBGN '19 Privacy Amplification by Shuffling (`shuffle_binary_amplification`):**
For `n ≥ 2`, `0 < δ ≤ 1`, `0 < γ ≤ 1`, and blanket rate `γ * n ≥ 512 * log(4 / δ)`, the
anonymized shuffled binary sum `shuffleBinarySum n γ` satisfies **`(1, δ)`-central differential
privacy** (`IsCentralApproxDP (shuffleBinarySum n γ h0 h1) 1 δ`), amplifying local privacy
`ε₀ = log(2/γ - 1) = Θ(log n)` down to `O(1)`. -/
theorem shuffle_binary_amplification {n : Nat} (hn : 2 ≤ n) (γ δ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hRate : 512 * Real.log (4 / δ) ≤ γ * (n : ℝ)) :
    IsCentralApproxDP (shuffleBinarySum n γ hγ0.le hγ1) 1 δ := by
  classical
  refine ⟨by norm_num, hδ0.le, fun x x' hadj E _ => ?_⟩
  rcases hadj with ⟨i₀, hi₀⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
  let Dbu := blanketDist γ hγ0.le hγ1
  let DB := iidProbDist Bool m (bernProbDist γ hγ0.le hγ1)
  let DU := unifF2ProbDist m
  let eSplit : (Fin (m + 1) → Bool × Bool) ≃ (Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool)) :=
    { toFun := fun bus => (bus 0, (fun i => (bus i.succ).1, fun i => (bus i.succ).2))
      invFun := fun p => Fin.cases p.1 (fun i => (p.2.1 i, p.2.2 i))
      left_inv := fun bus => funext fun j => by cases j using Fin.cases <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let S : (Fin m → Bool) → Finset (Fin m) := fun B => Finset.univ.filter fun i => B i = true
  let aCnt : (Fin m → Bool) → Nat := fun B =>
    (Finset.univ.filter fun i : Fin m => B i = false ∧ x (σ i.succ) = true).card
  let sCnt : (Fin m → Bool) → (Fin m → Bool) → Nat := fun B u => ((S B).filter fun i => u i = true).card
  have ha_add_s : ∀ (c0 : Nat), c0 ≤ 1 → ∀ B u, c0 + aCnt B + sCnt B u ≤ m + 1 := fun c0 hc0 B u => by
    have hd : Disjoint (Finset.univ.filter fun i : Fin m => B i = false ∧ x (σ i.succ) = true) (S B) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by simp [h2] at h1
    have hun := Finset.card_union_of_disjoint hd
    have hle := Finset.card_le_card
      (Finset.subset_univ ((Finset.univ.filter fun i : Fin m => B i = false ∧ x (σ i.succ) = true) ∪ S B))
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    have hs : sCnt B u ≤ (S B).card := Finset.card_filter_le _ _; dsimp only [aCnt] at *; omega
  let E_nat : Nat → ℝ := fun k =>
    if hk : k ≤ m + 1 then (if E ⟨k, Nat.lt_succ_of_le hk⟩ then (1 : ℝ) else 0) else 0
  have hEnn : ∀ k, 0 ≤ E_nat k := fun k => by dsimp only [E_nat]; split_ifs <;> norm_num
  have hE1 : ∀ k, E_nat k ≤ 1 := fun k => by dsimp only [E_nat]; split_ifs <;> norm_num
  let avgU : Nat → (Fin m → Bool) → ℝ := fun c B => ∑ u : Fin m → Bool, DU.p u * E_nat (c + aCnt B + sCnt B u)
  have havgU_1 : ∀ c B, avgU c B ≤ 1 := fun c B => by
    calc avgU c B ≤ ∑ u, DU.p u * 1 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hE1 _) (DU.nonneg u)
      _ = 1 := by simp [DU.sum_one]
  have hswap : ∀ z : Fin (m + 1) → Bool, (∀ i : Fin m, z (σ i.succ) = x (σ i.succ)) →
      probEvent (shuffleBinarySum (m + 1) γ hγ0.le hγ1 z) E =
        ∑ bu0 : Bool × Bool, Dbu.p bu0 * ∑ B : Fin m → Bool, DB.p B *
          avgU (if blanketChan (z (σ 0)) bu0 then 1 else 0) B := fun z hz => by
    rw [shuffleBinarySum_probEvent_blanket]; unfold probEvent
    let ePerm : (Fin (m + 1) → Bool × Bool) ≃ (Fin (m + 1) → Bool × Bool) :=
      { toFun := fun bus j => bus (σ j), invFun := fun bus j => bus (σ j)
        left_inv := fun bus => funext fun j => by simp [σ]
        right_inv := fun bus => funext fun j => by simp [σ] }
    have hs1 : (∑ bus : Fin (m + 1) → Bool × Bool, if E (hitSumFin fun i => blanketChan (z i) (bus i))
          then (iidProbDist (Bool × Bool) (m + 1) Dbu).p bus else 0) =
        ∑ bus : Fin (m + 1) → Bool × Bool, if E (hitSumFin fun j => blanketChan (z (σ j)) (bus j))
          then (iidProbDist (Bool × Bool) (m + 1) Dbu).p bus else 0 :=
      Fintype.sum_equiv ePerm _ _ fun bus => by
        change (if E (hitSumFin fun i => blanketChan (z i) (bus i)) then
            (iidProbDist (Bool × Bool) (m + 1) Dbu).p bus else 0) =
          if E (hitSumFin fun j => blanketChan (z (σ j)) (bus (σ j))) then
            (iidProbDist (Bool × Bool) (m + 1) Dbu).p (fun j => bus (σ j)) else 0
        rw [iidProbDist_p_eq_prod, iidProbDist_p_eq_prod, (Equiv.prod_comp σ fun j => Dbu.p (bus j)).symm,
          hitSumFin_comp_equiv σ (fun i => blanketChan (z i) (bus i))]
    have hp_split : ∀ bu0 B u, (iidProbDist (Bool × Bool) (m + 1) Dbu).p (Fin.cases bu0 fun i => (B i, u i)) =
        Dbu.p bu0 * (DB.p B * DU.p u) := fun bu0 B u => by
      rw [iidProbDist_p_eq_prod, Fin.prod_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]; congr 1
      have hsub : (∏ i : Fin m, Dbu.p (B i, u i)) = (∏ i, (bernProbDist γ hγ0.le hγ1).p (B i)) *
          (∏ i, (bernProbDist (1 / 2) (by norm_num) (by norm_num)).p (u i)) := by
        rw [← Finset.prod_mul_distrib]; rfl
      rw [hsub, ← iidProbDist_p_eq_prod m (bernProbDist γ hγ0.le hγ1) B]; congr 1
      dsimp only [DU, unifF2ProbDist]; rw [← iid_eq_prodSeqProbDist, iidProbDist_p_eq_prod]
    rw [hs1, Fintype.sum_equiv eSplit _ (fun p =>
      if E (hitSumFin fun j => blanketChan (z (σ j)) (Fin.cases p.1 (fun i => (p.2.1 i, p.2.2 i)) j))
      then Dbu.p p.1 * (DB.p p.2.1 * DU.p p.2.2) else 0) (fun bus => by
        have hinv : (fun j => Fin.cases (eSplit bus).1 (fun i => ((eSplit bus).2.1 i, (eSplit bus).2.2 i)) j) =
            bus := funext fun j => by cases j using Fin.cases <;> rfl
        have hpe := hp_split (eSplit bus).1 (eSplit bus).2.1 (eSplit bus).2.2
        change (if E (hitSumFin fun j => blanketChan (z (σ j)) (bus j)) then _ else 0) = _
        rw [hinv] at hpe; simp only [hinv, hpe]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bu0 _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
    dsimp only [avgU]; rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    have hcnt : (hitSumFin fun j => blanketChan (z (σ j)) (Fin.cases bu0 (fun i => (B i, u i)) j)).val =
        (if blanketChan (z (σ 0)) bu0 then 1 else 0) + aCnt B + sCnt B u := by
      change (Finset.univ.filter fun j =>
          blanketChan (z (σ j)) (Fin.cases bu0 (fun i => (B i, u i)) j) = true).card =
        (if blanketChan (z (σ 0)) bu0 = true then 1 else 0) + aCnt B + sCnt B u
      rw [Finset.card_filter, Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
      have hm_eq : (∑ i : Fin m, if blanketChan (z (σ i.succ)) (B i, u i) = true then 1 else 0) =
          aCnt B + sCnt B u := by
        dsimp only [aCnt, sCnt, S]
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hz i]; unfold blanketChan; cases B i <;> cases u i <;> cases x (σ i.succ) <;> simp
      rw [add_assoc]; exact congrArg₂ (· + ·) (by by_cases h : blanketChan (z (σ 0)) bu0 = true <;> simp [h]) hm_eq
    have hbd := ha_add_s (if blanketChan (z (σ 0)) bu0 then 1 else 0) (by split_ifs <;> omega) B u
    have hfin_eq : (hitSumFin fun j => blanketChan (z (σ j)) (Fin.cases bu0 (fun i => (B i, u i)) j)) =
        ⟨(if blanketChan (z (σ 0)) bu0 then 1 else 0) + aCnt B + sCnt B u, Nat.lt_succ_of_le hbd⟩ := Fin.ext hcnt
    rw [hfin_eq]; simp only [E_nat, hbd, ↓reduceDIte]
    by_cases hc : blanketChan (z (σ 0)) bu0 = true
    · simp only [hc, ↓reduceIte]
      have hbd1 : 1 + aCnt B + sCnt B u ≤ m + 1 := by simp [hc] at hbd; exact hbd
      by_cases hE : E ⟨1 + aCnt B + sCnt B u, Nat.lt_succ_of_le hbd1⟩
      · simp [hE]; ring
      · simp [hE]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hbd0 : aCnt B + sCnt B u ≤ m + 1 := by simp [hc] at hbd; exact hbd
      by_cases hE : E ⟨aCnt B + sCnt B u, Nat.lt_succ_of_le hbd0⟩
      · simp [hE]; ring
      · simp [hE]
  have hlog_gt1 : 1 < Real.log (4 / δ) := (Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ0)).mpr
    (by have := Real.exp_one_lt_d9; have h4d : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith); linarith)
  have hm_half : γ * ((m + 1 : Nat) : ℝ) ≤ 2 * (γ * (m : ℝ)) := by
    have hn_le : ((m + 1 : Nat) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
    linarith [mul_le_mul_of_nonneg_left hn_le hγ0.le]
  have hbadB_le : probEvent DB (fun B => ((S B).card : ℝ) ≤ (γ / 4) * (m : ℝ)) ≤ δ / 4 := by
    calc probEvent DB (fun B => ((S B).card : ℝ) ≤ (γ / 4) * (m : ℝ))
        ≤ Real.exp (-(γ * (m : ℝ) / 4)) := bern_lower_tail_chernoff (m := m) γ hγ0.le hγ1
      _ ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
  let swap0 : Bool × Bool → Bool × Bool := fun bu => if x (σ 0) = x' (σ 0) then bu else (bu.1, !bu.2)
  have hDbu_swap : ∀ bu0, Dbu.p (swap0 bu0) = Dbu.p bu0 := fun ⟨b, u⟩ => by
    by_cases heq : x (σ 0) = x' (σ 0) <;>
      [simp [swap0, heq]; (cases u <;> simp [swap0, heq, Dbu, blanketDist, prodProbDist, bernProbDist] <;> ring)]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hgoodB : ∀ B : Fin m → Bool, (γ / 4) * (m : ℝ) < ((S B).card : ℝ) → ∀ c0 c1 : Nat,
      c0 ≤ 1 → c1 ≤ 1 → avgU c0 B ≤ Real.exp 1 * avgU c1 B + δ / 2 := fun B hB_gt c0 c1 hc0 hc1 => by
    let b : Nat := (S B).card
    have hb_log : 64 * Real.log (4 / δ) ≤ (b : ℝ) := by dsimp only [b]; linarith
    have hb64 : 64 ≤ b := by
      have : (64 : ℝ) < (b : ℝ) := by nlinarith
      by_contra hlt; exact absurd (by exact_mod_cast (by omega : b ≤ 63) : (b : ℝ) ≤ 63) (by linarith)
    have hbadU_le := hoeffding_blanket_subset (S B) hδ0 hb_log
    let A : Nat → Finset (Fin m → Bool) := fun k => Finset.univ.filter fun u => sCnt B u = k
    let goodK : Finset Nat := (Finset.range (b + 1)).filter fun k => |(k : ℝ) - (b : ℝ) / 2| < (b : ℝ) / 8
    have hsCnt_le : ∀ u, sCnt B u ≤ b := fun u => Finset.card_filter_le _ _
    have hfib : ∀ c Kset, (∑ u : Fin m → Bool, if sCnt B u ∈ Kset then DU.p u * E_nat (c + aCnt B + sCnt B u)
        else 0) = ∑ k ∈ Kset, ((A k).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c + aCnt B + k) := fun c Kset => by
      rw [← Finset.sum_filter]
      simp_rw [show ∀ u : Fin m → Bool, DU.p u * E_nat (c + aCnt B + sCnt B u) =
        ((2 : ℝ) ^ m)⁻¹ * E_nat (c + aCnt B + sCnt B u) from fun u => by rw [unifF2ProbDist_p]]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun u => sCnt B u ∈ Kset)
        (t := Kset) (g := sCnt B) (fun _ hu => (Finset.mem_filter.mp hu).2)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hfilt : (Finset.univ.filter fun u => sCnt B u ∈ Kset).filter (fun u => sCnt B u = k) = A k := by
        ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
      rw [hfilt, Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
        Finset.sum_const, nsmul_eq_mul]; ring
    have hsplit_u : avgU c0 B ≤ probEvent DU (fun u => (b : ℝ) / 8 ≤ |(sCnt B u : ℝ) - (b : ℝ) / 2|) +
        ∑ k ∈ goodK, ((A k).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c0 + aCnt B + k) := by
      rw [← hfib c0 goodK]; dsimp only [avgU]; unfold probEvent; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : (b : ℝ) / 8 ≤ |(sCnt B u : ℝ) - (b : ℝ) / 2|
      · simp only [hu, ↓reduceIte]
        have hle := mul_le_mul_of_nonneg_left (hE1 (c0 + aCnt B + sCnt B u)) (DU.nonneg u)
        have hnn : 0 ≤ (if sCnt B u ∈ goodK then DU.p u * E_nat (c0 + aCnt B + sCnt B u) else 0) := by
          split_ifs; exact mul_nonneg (DU.nonneg u) (hEnn _); exact le_rfl
        linarith
      · have hmem : sCnt B u ∈ goodK :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hsCnt_le u)), lt_of_not_ge hu⟩
        simp only [hu, ↓reduceIte, hmem, zero_add, le_refl]
    let φ : Nat → Nat := fun k => k + c0 - c1
    have hgb : ∀ k ∈ goodK, 25 ≤ k ∧ k + 1 ≤ b ∧ 3 * b < 8 * k ∧ 8 * k < 5 * b := fun k hk => by
      rcases abs_lt.mp (Finset.mem_filter.mp hk).2 with ⟨hlo, hhi⟩
      have h3n : 3 * b < 8 * k := by exact_mod_cast (by linarith : (3 : ℝ) * b < 8 * k)
      have h5n : 8 * k < 5 * b := by exact_mod_cast (by linarith : 8 * (k : ℝ) < 5 * b)
      exact ⟨by omega, by omega, h3n, h5n⟩
    have hφ_term : ∀ k ∈ goodK, ((A k).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c0 + aCnt B + k) ≤
        Real.exp 1 * (((A (φ k)).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + φ k)) := fun k hk => by
      obtain ⟨_, _, _, _⟩ := hgb k hk
      have hsum_eq : c0 + aCnt B + k = c1 + aCnt B + φ k := by dsimp only [φ]; omega
      have hcard_le : ((A k).card : ℝ) ≤ Real.exp 1 * ((A (φ k)).card : ℝ) := by
        by_cases heq : φ k = k
        · rw [heq]; nlinarith [(Nat.cast_nonneg (A k).card : 0 ≤ ((A k).card : ℝ))]
        · by_cases hsucc : φ k = k + 1
          · rw [hsucc]
            have hrec_r : ((A k).card : ℝ) * ((b - k : Nat) : ℝ) = ((A (k + 1)).card : ℝ) * ((k + 1 : Nat) : ℝ) := by
              exact_mod_cast blanket_slice_card_rec (S B) k
            have h2r : ((k + 1 : Nat) : ℝ) ≤ 2 * ((b - k : Nat) : ℝ) := by
              exact_mod_cast (by omega : k + 1 ≤ 2 * (b - k))
            have hpos : (0 : ℝ) < ((b - k : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < b - k)
            have h2c : ((A k).card : ℝ) ≤ 2 * ((A (k + 1)).card : ℝ) :=
              le_of_mul_le_mul_right (by
                calc ((A k).card : ℝ) * ((b - k : Nat) : ℝ)
                    = ((A (k + 1)).card : ℝ) * ((k + 1 : Nat) : ℝ) := hrec_r
                  _ ≤ ((A (k + 1)).card : ℝ) * (2 * ((b - k : Nat) : ℝ)) :=
                      mul_le_mul_of_nonneg_left h2r (Nat.cast_nonneg _)
                  _ = (2 * ((A (k + 1)).card : ℝ)) * ((b - k : Nat) : ℝ) := by ring) hpos
            exact le_trans h2c (mul_le_mul_of_nonneg_right hexp1 (Nat.cast_nonneg _))
          · have hpred : φ k = k - 1 := by dsimp only [φ] at heq hsucc ⊢; omega
            rw [hpred]
            have hrec := blanket_slice_card_rec (S B) (k - 1)
            dsimp only at hrec
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hrec
            have hrec_r : ((A (k - 1)).card : ℝ) * ((b - (k - 1) : Nat) : ℝ) = ((A k).card : ℝ) * (k : ℝ) := by
              exact_mod_cast hrec
            have h2r : ((b - (k - 1) : Nat) : ℝ) ≤ 2 * (k : ℝ) := by
              exact_mod_cast (by omega : b - (k - 1) ≤ 2 * k)
            have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have h2c : ((A k).card : ℝ) ≤ 2 * ((A (k - 1)).card : ℝ) :=
              le_of_mul_le_mul_right (by
                calc ((A k).card : ℝ) * (k : ℝ)
                    = ((A (k - 1)).card : ℝ) * ((b - (k - 1) : Nat) : ℝ) := hrec_r.symm
                  _ ≤ ((A (k - 1)).card : ℝ) * (2 * (k : ℝ)) :=
                      mul_le_mul_of_nonneg_left h2r (Nat.cast_nonneg _)
                  _ = (2 * ((A (k - 1)).card : ℝ)) * (k : ℝ) := by ring) hpos
            exact le_trans h2c (mul_le_mul_of_nonneg_right hexp1 (Nat.cast_nonneg _))
      calc ((A k).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c0 + aCnt B + k)
          = ((A k).card : ℝ) * (((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + φ k)) := by rw [hsum_eq]; ring
        _ ≤ (Real.exp 1 * ((A (φ k)).card : ℝ)) * (((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + φ k)) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by positivity) (hEnn _))
        _ = Real.exp 1 * (((A (φ k)).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + φ k)) := by ring
    have hgood_sum : (∑ k ∈ goodK, ((A k).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c0 + aCnt B + k)) ≤
        Real.exp 1 * avgU c1 B := by
      have hall_u : avgU c1 B = ∑ k' ∈ Finset.range (b + 1),
          ((A k').card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + k') := by
        rw [← hfib c1 (Finset.range (b + 1))]; dsimp only [avgU]
        exact Finset.sum_congr rfl fun u _ => by
          simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le (hsCnt_le u)), ↓reduceIte]
      rw [hall_u]
      calc (∑ k ∈ goodK, ((A k).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c0 + aCnt B + k))
          ≤ ∑ k ∈ goodK, Real.exp 1 * (((A (φ k)).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + φ k)) :=
            Finset.sum_le_sum hφ_term
        _ = Real.exp 1 * ∑ k' ∈ goodK.image φ, ((A k').card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + k') := by
            rw [← Finset.mul_sum, Finset.sum_image fun k1 hk1 k2 hk2 heq => by
              have h1 := hgb k1 hk1; have h2 := hgb k2 hk2; dsimp only [φ] at heq; omega]
        _ ≤ Real.exp 1 * ∑ k' ∈ Finset.range (b + 1),
              ((A k').card : ℝ) * ((2 : ℝ) ^ m)⁻¹ * E_nat (c1 + aCnt B + k') :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun k' hk' => by
              rcases Finset.mem_image.mp hk' with ⟨k, hk, rfl⟩
              have h := hgb k hk; rw [Finset.mem_range]; dsimp only [φ]; omega)
              fun _ _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hEnn _)) (Real.exp_pos 1).le
    linarith
  have hB_sum : ∀ bu0 : Bool × Bool,
      ∑ B : Fin m → Bool, DB.p B * avgU (if blanketChan (x (σ 0)) bu0 then 1 else 0) B ≤
      Real.exp 1 * ∑ B : Fin m → Bool, DB.p B *
        avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B + δ := fun bu0 => by
    have hterm : ∀ B : Fin m → Bool,
        DB.p B * avgU (if blanketChan (x (σ 0)) bu0 then 1 else 0) B ≤
        (if ((S B).card : ℝ) ≤ (γ / 4) * (m : ℝ) then DB.p B else 0) +
        DB.p B * (Real.exp 1 * avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B + δ / 2) := fun B => by
      by_cases hB : ((S B).card : ℝ) ≤ (γ / 4) * (m : ℝ)
      · simp only [hB, ↓reduceIte]
        have hm1 : DB.p B * avgU (if blanketChan (x (σ 0)) bu0 then 1 else 0) B ≤ DB.p B := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left (havgU_1 _ B) (DB.nonneg B)
        have hnn : 0 ≤ DB.p B * (Real.exp 1 *
            avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B + δ / 2) :=
          mul_nonneg (DB.nonneg B) (add_nonneg (mul_nonneg (Real.exp_pos 1).le
            (Finset.sum_nonneg fun _ _ => mul_nonneg (DU.nonneg _) (hEnn _))) (by linarith))
        linarith
      · simp only [hB, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_left
          (hgoodB B (lt_of_not_ge hB) _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)) (DB.nonneg B)
    have hsum1 : ∑ B : Fin m → Bool, DB.p B * avgU (if blanketChan (x (σ 0)) bu0 then 1 else 0) B ≤
        (∑ B : Fin m → Bool, if ((S B).card : ℝ) ≤ (γ / 4) * (m : ℝ) then DB.p B else 0) +
        (∑ B : Fin m → Bool, DB.p B * (Real.exp 1 *
          avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B + δ / 2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun B _ => hterm B
    have hbadB' : (∑ B : Fin m → Bool, if ((S B).card : ℝ) ≤ (γ / 4) * (m : ℝ) then DB.p B else 0) ≤ δ / 4 := hbadB_le
    have hrhs_eq : (∑ B : Fin m → Bool, DB.p B * (Real.exp 1 *
          avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B + δ / 2)) =
        Real.exp 1 * (∑ B : Fin m → Bool, DB.p B *
          avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B) + δ / 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, DB.sum_one, one_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun B _ => by ring
    rw [hrhs_eq] at hsum1
    have hstep2 : (∑ B : Fin m → Bool, if ((S B).card : ℝ) ≤ (γ / 4) * (m : ℝ) then DB.p B else 0) +
        (Real.exp 1 * (∑ B : Fin m → Bool, DB.p B * avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B) +
          δ / 2) ≤ δ / 4 + (Real.exp 1 * (∑ B : Fin m → Bool, DB.p B *
          avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B) + δ / 2) := add_le_add hbadB' le_rfl
    have hstep3 : δ / 4 + (Real.exp 1 * (∑ B : Fin m → Bool, DB.p B *
          avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B) + δ / 2) ≤ Real.exp 1 *
        ∑ B : Fin m → Bool, DB.p B * avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B + δ := by
      rw [add_comm (δ / 4), add_assoc]; exact add_le_add le_rfl (by linarith)
    exact le_trans hsum1 (le_trans hstep2 hstep3)
  have hx_tail : ∀ i : Fin m, x' (σ i.succ) = x (σ i.succ) := fun i =>
    (hi₀ (σ i.succ) fun h => Fin.succ_ne_zero i (σ.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))).symm
  rw [hswap x (fun _ => rfl), hswap x' hx_tail]
  let eSwap0 : Bool × Bool ≃ Bool × Bool :=
    { toFun := swap0, invFun := swap0, left_inv := fun ⟨_, _⟩ => by dsimp only [swap0]; split_ifs <;> simp
      right_inv := fun ⟨_, _⟩ => by dsimp only [swap0]; split_ifs <;> simp }
  have hS1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Bool × Bool))) fun bu0 _ =>
    mul_le_mul_of_nonneg_left (hB_sum bu0) (Dbu.nonneg bu0)
  have hS2 : ∑ bu0 : Bool × Bool, Dbu.p bu0 * (Real.exp 1 * (∑ B, DB.p B *
        avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B) + δ) = Real.exp 1 * (∑ bu0 : Bool × Bool,
      Dbu.p bu0 * ∑ B, DB.p B * avgU (if blanketChan (x' (σ 0)) bu0 then 1 else 0) B) + δ := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Dbu.sum_one, one_mul]; congr 1
    calc ∑ bu0, Dbu.p bu0 * (Real.exp 1 * ∑ B, DB.p B * avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B)
        = Real.exp 1 * ∑ bu0, Dbu.p (swap0 bu0) * ∑ B, DB.p B *
            avgU (if blanketChan (x' (σ 0)) (swap0 bu0) then 1 else 0) B := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun bu0 _ => by rw [hDbu_swap bu0]; ring
      _ = Real.exp 1 * ∑ bu0, Dbu.p bu0 * ∑ B, DB.p B * avgU (if blanketChan (x' (σ 0)) bu0 then 1 else 0) B := by
          congr 1; exact Fintype.sum_equiv eSwap0 _ _ fun _ => rfl
  exact hS2 ▸ hS1

/-- **Global Privacy Hierarchy Separation (`local_strictly_sub_shuffle_sub_central`):**
Synthesizes `Local ⊊ Shuffle ⊆ Central`:
1. **`Shuffle ⊆ Central` (`CSUZZ '19`):** Any pure `ε`-LDP randomizer composed through `ShuffleMech`
   satisfies pure `ε`-central DP.
2. **`Local ⊊ Shuffle` Positive Side (`BBGN '19`):** On `n ≥ 2` binary inputs, shuffled randomizers
   achieve `(1, δ)`-central DP and `O(log(1/δ))` binary summation error (`≤ 1024 * log(4/δ)`)
   completely independent of `n`.
3. **`Local ⊊ Shuffle` Negative Side (`DJW '13/'18`):** Any `n`-round adaptive pure `ε`-LDP
   protocol incurs `Ω(1 / (√n (e^ε - 1)))` Bernoulli frequency error (`Ω(√n)` additive count
   error at constant `ε`). -/
theorem local_strictly_sub_shuffle_sub_central :
    (∀ {V M Out : Type*} [Fintype M] [DecidableEq M] [Fintype Out] {n : Nat}
      (R : V → ProbDist M) (post : (M → Fin (n + 1)) → ProbDist Out) {ε : ℝ},
      IsPureLDP R ε → IsCentralPureDP (ShuffleMech R post) ε) ∧
    (∀ {n : Nat} (hn : 2 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hRate : 512 * Real.log (4 / δ) ≤ (n : ℝ)),
      let γ : ℝ := 512 * Real.log (4 / δ) / (n : ℝ)
      have hγ0 : 0 < γ := by
        have : 1 < Real.log (4 / δ) := (Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ0)).mpr
          (by have := Real.exp_one_lt_d9; have h4 : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith); linarith)
        exact div_pos (mul_pos (by norm_num) (by linarith)) (by exact_mod_cast (by omega : 0 < n))
      have hγ1 : γ ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mpr hRate
      IsCentralApproxDP (shuffleBinarySum n γ hγ0.le hγ1) 1 δ ∧
      ∀ x : Fin n → Bool, probEvent (shuffleBinarySum n γ hγ0.le hγ1 x)
        (fun s => 1024 * Real.log (4 / δ) ≤ |(s.val : ℝ) - (hitCount (fun i f => f i) x : ℝ)|) ≤ δ / 4) ∧
    (∀ {M H : Type*} [Fintype M] (P : AdaptiveLDPProtocol Bool M H) {ε Δ : ℝ},
      IsPureLDPProtocol P ε → (hΔ0 : 0 ≤ Δ) → (hΔ4 : Δ ≤ 1 / 4) →
      2 * Δ * Real.sqrt (2 * (P.rounds : ℝ)) * (Real.exp ε - 1) ≤ 1 / 4 → ∀ est : (Fin P.rounds → M) → ℝ,
        (3 / 8 : ℝ) ≤ probEvent (runProtocolDist P (bernProbDist (1 / 2 + Δ) (by linarith) (by linarith)))
          (fun τ => Δ ≤ |est τ - (1 / 2 + Δ)|) ∨
        (3 / 8 : ℝ) ≤ probEvent (runProtocolDist P (bernProbDist (1 / 2 - Δ) (by linarith) (by linarith)))
          (fun τ => Δ ≤ |est τ - (1 / 2 - Δ)|)) := by
  refine ⟨fun R post ε h => (shuffle_subset_central R post h).1, fun {n} hn δ hδ0 hδ1 hRate => ?_,
    fun P _ _ hPure hΔ0 hΔ4 hR est => djw_le_cam_minimax_lower_bound P hPure hΔ0 hΔ4 hR est⟩
  intro γ hγ0 hγ1
  have hgn : γ * (n : ℝ) = 512 * Real.log (4 / δ) := by
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : 0 < n)); dsimp only [γ]; field_simp [hn0]
  refine ⟨shuffle_binary_amplification hn γ δ hγ0 hγ1 hδ0 hδ1 hgn.symm.le, fun x => ?_⟩
  have hu := shuffle_binary_utility γ hγ0.le hγ1 x
  rw [show 2 * γ * (n : ℝ) = 1024 * Real.log (4 / δ) by linarith] at hu
  have hexp : Real.exp (-(γ * (n : ℝ)) / 3) ≤ δ / 4 := by
    have hlog0 : 0 < Real.log (4 / δ) := Real.log_pos
      (by have h4 : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith); linarith)
    calc Real.exp (-(γ * (n : ℝ)) / 3) ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
  exact le_trans hu hexp

/-- Concrete `decide` finite witness verifying permutation invariance of anonymized `histVec`
across all `16` Boolean 4-tuples `(b₀, b₁, b₂, b₃)` under swapping users `0` and `1`. -/
theorem shuffle_swap_histVec_n4_decide : ∀ b0 b1 b2 b3 m : Bool,
    let ms : Fin 4 → Bool := fun i => if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
    let ms' : Fin 4 → Bool := fun i => ms (if i = 0 then 1 else if i = 1 then 0 else i)
    histVec ms' m = histVec ms m := by decide

end ShuffleAmplificationAndHierarchy
end PNP.BassilySmithShuffleSeparationCore
