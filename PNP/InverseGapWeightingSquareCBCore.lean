/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# SquareCB Inverse-Gap Weighting, FastCB Triangular Discrimination, & Fixed-K Separation

This module formalizes online regression-oracle reductions for adversarial contextual bandits
without confidence intervals or elliptical potentials, proving the exact quadratic sum-of-squares
duality of `Foster–Rakhlin '20` (`SquareCB`), the sharp rational separation between `SquareCB`
`μ`-normalized inverse-gap weighting and closed-form Fixed-`K` inverse-gap weighting, and the
first-order triangular-discrimination / `KL` small-loss reduction of `Foster–Krishnamurthy '21`
(`FastCB`):

1. **Exact Quadratic Sum-of-Squares (`SOS`) Duality for Action Allocations (`Section 1`):**
   - For *every* action distribution `p : ProbDist K`, predicted scores `yHat : Fin K → Real`,
     true scores `fStar : Fin K → Real` (**unconstrained over all of `ℝ^K`!**), reference action
     `b : Fin K`, comparator action `aStar : Fin K` (`p(aStar) > 0`), and quadratic penalty `λ > 0`,
     proves the exact completing-the-square identity (`igw_exact_sos_identity`):
     `∑_a p(a)(f*(a*) - f*(a)) - λ ∑_a p(a)(ŷ_a - f*(a))^2` equals
     `-(ŷ_b - ŷ_{a*}) + ∑_a p(a)(ŷ_b - ŷ_a) + (1 - p(a*)) / (4 λ p(a*))` minus two explicit
     non-negative squared residuals, attaining its exact supremum on `ℝ^K` (`igw_sup_attained`).

2. **`SquareCB` `μ`-Normalized Inverse-Gap Weighting (`Foster–Rakhlin '20`, `Section 2`):**
   - Proves existence and strict uniqueness (`squarecb_mu_exists_unique`) via the Intermediate Value
     Theorem of `μ ∈ [1, K]` solving `∑_a 1 / (μ + γ(ŷ_b - ŷ_a)) = 1` whenever `K ≥ 1`, `γ ≥ 0`,
     and `b ∈ argmax_a ŷ_a`.
   - Proves the exact universal minimax bound (`foster_rakhlin20_squarecb_igw_bound`) and tight
     attainment (`foster_rakhlin20_squarecb_exact_sup`): for *all* `fStar : Fin K → Real` and
     *all* `aStar : Fin K`,
     **`∑_a p_μ(a)(f*(a*) - f*(a)) - (γ / 4) ∑_a p_μ(a)(ŷ_a - f*(a))^2 ≤ (K - 1) / γ < K / γ`**
     (both `μ` and `ŷ_b - ŷ_{a*}` cancel identically!).
   - Telescopes across `T` adversarial-context rounds (`foster_rakhlin20_squarecb_regret_reduction`)
     to prove **`Reg_CB(T) ≤ √(K T · Reg_Sq(T))`** at `γ = 2 √(K T / Reg_Sq(T))`.

3. **Closed-Form Fixed-`K` Inverse-Gap Weighting & Exact `401 / 2500 > 1 / 10` Separation
   (`Section 3`):**
   - Formalizes closed-form Fixed-`K` `p_K(a) = 1 / (K + γ(ŷ_b - ŷ_a))` (`a ≠ b`),
     `p_K(b) = 1 - ∑_{a ≠ b} p_K(a) ≥ 1 / K` (`fixedKIGWDist`).
   - Proves that Fixed-`K` satisfies **`≤ (2 K - 2) / γ < 2 K / γ`** at penalty `γ / 4`
     (`fixedK_igw_quarter_gamma_bound`) and **`≤ (K - 1) / γ < K / γ`** at penalty `γ / 2` under
     doubled gap scale `2 γ` (`fixedK_igw_doubled_scale_half_gamma_bound`).
   - Proves the **sharp `[0, 1]^{10}` rational separation witness**
     (`witness_fixedK_vs_squarecb_igw_separation`): on `K = 10`, `γ = 100`,
     `ŷ = (2/5, 0, ..., 0)` (`b = 0`), and `f* = (19/50, 49/50, 0, ..., 0)` (`a* = 1`), closed-form
     Fixed-`K` `IGW` has **`LHS(γ / 4) = 401 / 2500 > 1 / 10 = K / γ`**, whereas `SquareCB`
     `μ`-normalized `IGW` on the *exact same* instance satisfies **`LHS(γ / 4) ≤ 9 / 100 < 1 / 10`**!

4. **`FastCB` First-Order Triangular-Discrimination & `KL` Small-Loss Reduction
   (`Foster–Krishnamurthy '21`, `Section 4`):**
   - Defines triangular discrimination `triDisc u v = (u - v)^2 / (u + v)` and proves via scale
     invariance of `PNP.QuantumPinskerSDPEntropyCore.half_sq_sub_le_bregman_log` that
     **`triDisc u v ≤ 2 * bernKL v u`** for all `v ∈ [0, 1]`, `u ∈ (0, 1)` (`triDisc_le_two_bernKL`).
   - Formalizes `FastCB` loss-reweighted inverse-gap weighting
     `p(a) = l̂_b / (K l̂_b + γ(l̂_a - l̂_b))` (`b ∈ argmin_a l̂_a`), proving the per-round
     `l*(a*)`-proportional bound
     **`∑_a p(a)(l*(a) - l*(a*)) - 9 γ ∑_a p(a) triDisc(l̂_a, l*(a)) ≤ (4 K / γ) · l*(a*)`**
     (`foster_krishnamurthy21_fastcb_per_round_bound`) and the cumulative first-order small-loss
     regret guarantee **`Reg_CB(T) ≤ 18 √(K L* Reg_KL(T)) + 36 K Reg_KL(T)`**
     (`= O(√(K L* Reg_KL(T)) + K Reg_KL(T))`, `foster_krishnamurthy21_fastcb_small_loss_regret`)!

## Primary Peer-Reviewed Literature & Attribution

- Dylan J. Foster and Alexander Rakhlin (2020), *"Beyond UCB: Optimal and Efficient Contextual
  Bandits with Regression Oracles"*, *Proceedings of the 37th International Conference on Machine
  Learning (ICML 2020)*, PMLR 119:3199–3210, https://proceedings.mlr.press/v119/foster20a.html .
- Dylan J. Foster and Akshay Krishnamurthy (2021), *"Efficient First-Order Contextual Bandits:
  Prediction, Allocation, and Triangular Discrimination"*, *Advances in Neural Information
  Processing Systems 34 (NeurIPS 2021)*,
  https://proceedings.neurips.cc/paper_files/paper/2021/hash/9d684c589d67031a627ad33d59db65e5-Abstract.html .
- External Lean 4 prior-art attribution: https://github.com/facebookresearch/atlas-lean formalizes
  linear confidence-ellipsoid UCB (`LinearBandit/LinUCB.lean`, `EllipticalPotential.lean`) and
  stateless bandits (`Bandit/*`); https://github.com/cslib-community/cslib-frontier formalizes
  stateless online bandit algorithms (`OnlineLearning/Bandit*`).
-/

set_option autoImplicit false

namespace PNP.InverseGapWeightingSquareCBCore

open Classical
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: Exact Quadratic Sum-of-Squares (`SOS`) Duality for Action Allocations -/

/-- Per-round inverse-gap weighting minimax objective: expected contextual bandit regret of `p`
against comparator arm `aStar` under true rewards `fStar`, minus `λ`-weighted expected squared
prediction error of `yHat`. -/
noncomputable def igwObjective {K : Nat} (p : ProbDist K) (yHat fStar : Fin K → Real)
    (aStar : Fin K) (lam : Real) : Real :=
  Finset.univ.sum (fun a => p.val a * (fStar aStar - fStar a)) -
    lam * Finset.univ.sum (fun a => p.val a * (yHat a - fStar a) ^ 2)

/-- Exact unconstrained dual-maximizer vector `f* ∈ ℝ^K` achieving the closed-form supremum of
`igwObjective p yHat · aStar lam` for fixed `p`, `yHat`, `aStar`, and `lam > 0`. -/
noncomputable def igwDualMaximizer {K : Nat} (p : ProbDist K) (yHat : Fin K → Real)
    (aStar : Fin K) (lam : Real) : Fin K → Real :=
  fun a =>
    if a = aStar then yHat aStar + (1 - p.val aStar) / (2 * lam * p.val aStar)
    else yHat a - 1 / (2 * lam)

/-- **Exact Quadratic Sum-of-Squares (`SOS`) Identity (`igw_exact_sos_identity`):**
for *every* `p : ProbDist K`, *every* `yHat fStar : Fin K → Real`, *every* reference action
`b : Fin K`, *every* comparator action `aStar : Fin K` with `p(aStar) > 0`, and *every* `lam > 0`,
`igwObjective p yHat fStar aStar lam` decomposes identically into the closed-form value
`-(yHat b - yHat aStar) + ∑_a p(a)(yHat b - yHat a) + (1 - p(aStar)) / (4 lam p(aStar))`
minus explicit `lam`-weighted squared deviations from `igwDualMaximizer`. -/
theorem igw_exact_sos_identity {K : Nat} (p : ProbDist K) (yHat fStar : Fin K → Real)
    (b aStar : Fin K) {lam : Real} (hlam : 0 < lam) (hp : 0 < p.val aStar) :
    igwObjective p yHat fStar aStar lam =
      -(yHat b - yHat aStar) +
        Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) +
        (1 - p.val aStar) / (4 * lam * p.val aStar) -
        lam * p.val aStar *
          (fStar aStar - yHat aStar - (1 - p.val aStar) / (2 * lam * p.val aStar)) ^ 2 -
        lam * (Finset.univ.erase aStar).sum
          (fun a => p.val a * (fStar a - yHat a + 1 / (2 * lam)) ^ 2) := by
  unfold igwObjective
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hp_ne : p.val aStar ≠ 0 := hp.ne'
  -- Split all three sums over `Finset.univ` into `a = aStar` plus `Finset.univ.erase aStar`.
  have hreg_split :
      Finset.univ.sum (fun a => p.val a * (fStar aStar - fStar a)) =
        (1 - p.val aStar) * fStar aStar -
          (Finset.univ.erase aStar).sum (fun a => p.val a * fStar a) := by
    have h1 :
        Finset.univ.sum (fun a => p.val a * (fStar aStar - fStar a)) =
          Finset.univ.sum (fun a => p.val a * fStar aStar) -
            Finset.univ.sum (fun a => p.val a * fStar a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, ← Finset.sum_mul, p.sum_one, one_mul,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)]
    ring
  have hsq_split :
      Finset.univ.sum (fun a => p.val a * (yHat a - fStar a) ^ 2) =
        p.val aStar * (yHat aStar - fStar aStar) ^ 2 +
          (Finset.univ.erase aStar).sum (fun a => p.val a * (yHat a - fStar a) ^ 2) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ aStar)).symm
  have hgap_split :
      -(yHat b - yHat aStar) + Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) =
        (1 - p.val aStar) * yHat aStar -
          (Finset.univ.erase aStar).sum (fun a => p.val a * yHat a) := by
    have h1 :
        Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) =
          Finset.univ.sum (fun a => p.val a * yHat b) -
            Finset.univ.sum (fun a => p.val a * yHat a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, ← Finset.sum_mul, p.sum_one, one_mul,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)]
    ring
  have hp_erase :
      (Finset.univ.erase aStar).sum p.val = 1 - p.val aStar := by
    have h := Finset.add_sum_erase Finset.univ p.val (Finset.mem_univ aStar)
    linarith [p.sum_one]
  -- Complete the square on `a ≠ aStar`:
  -- `-p(a) f*(a) - lam * p(a) (yHat a - f*(a))^2`
  -- `= -p(a) yHat a + p(a) / (4 lam) - lam * p(a) (f*(a) - yHat a + 1 / (2 lam))^2`.
  have herase_sos :
      -(Finset.univ.erase aStar).sum (fun a => p.val a * fStar a) -
        lam * (Finset.univ.erase aStar).sum (fun a => p.val a * (yHat a - fStar a) ^ 2) =
      -(Finset.univ.erase aStar).sum (fun a => p.val a * yHat a) +
        (1 - p.val aStar) / (4 * lam) -
        lam * (Finset.univ.erase aStar).sum
          (fun a => p.val a * (fStar a - yHat a + 1 / (2 * lam)) ^ 2) := by
    have hterm :
        (Finset.univ.erase aStar).sum
          (fun a => -p.val a * fStar a - lam * (p.val a * (yHat a - fStar a) ^ 2)) =
        (Finset.univ.erase aStar).sum
          (fun a => -p.val a * yHat a + p.val a / (4 * lam) -
            lam * (p.val a * (fStar a - yHat a + 1 / (2 * lam)) ^ 2)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp [hlam_ne]
      ring
    have hlhs :
        -(Finset.univ.erase aStar).sum (fun a => p.val a * fStar a) -
          lam * (Finset.univ.erase aStar).sum (fun a => p.val a * (yHat a - fStar a) ^ 2) =
        (Finset.univ.erase aStar).sum
          (fun a => -p.val a * fStar a - lam * (p.val a * (yHat a - fStar a) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hrhs :
        (Finset.univ.erase aStar).sum
          (fun a => -p.val a * yHat a + p.val a / (4 * lam) -
            lam * (p.val a * (fStar a - yHat a + 1 / (2 * lam)) ^ 2)) =
        -(Finset.univ.erase aStar).sum (fun a => p.val a * yHat a) +
          (1 - p.val aStar) / (4 * lam) -
          lam * (Finset.univ.erase aStar).sum
            (fun a => p.val a * (fStar a - yHat a + 1 / (2 * lam)) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        hp_erase]
      have hneg :
          (Finset.univ.erase aStar).sum (fun a => -p.val a * yHat a) =
            -(Finset.univ.erase aStar).sum (fun a => p.val a * yHat a) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hneg]
    rw [hlhs, hterm, hrhs]
  -- Complete the square on `a = aStar` and combine with `(1 - p(a*)) / (4 lam)`.
  have hastar_sos :
      (1 - p.val aStar) * fStar aStar - lam * (p.val aStar * (yHat aStar - fStar aStar) ^ 2) +
        (1 - p.val aStar) / (4 * lam) =
      (1 - p.val aStar) * yHat aStar + (1 - p.val aStar) / (4 * lam * p.val aStar) -
        lam * p.val aStar *
          (fStar aStar - yHat aStar - (1 - p.val aStar) / (2 * lam * p.val aStar)) ^ 2 := by
    field_simp [hlam_ne, hp_ne]
    ring
  rw [hreg_split, hsq_split, hgap_split]
  linarith [herase_sos, hastar_sos]

/-- **Universal Upper Bound on `igwObjective` (`igw_sup_bound`):**
for all `fStar : Fin K → Real`, `b aStar : Fin K`, `lam > 0`, and `p(aStar) > 0`,
`igwObjective p yHat fStar aStar lam ≤ -(yHat b - yHat aStar) + ∑_a p(a)(yHat b - yHat a) +
(1 - p(aStar)) / (4 * lam * p(aStar))`. -/
theorem igw_sup_bound {K : Nat} (p : ProbDist K) (yHat fStar : Fin K → Real)
    (b aStar : Fin K) {lam : Real} (hlam : 0 < lam) (hp : 0 < p.val aStar) :
    igwObjective p yHat fStar aStar lam ≤
      -(yHat b - yHat aStar) +
        Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) +
        (1 - p.val aStar) / (4 * lam * p.val aStar) := by
  rw [igw_exact_sos_identity p yHat fStar b aStar hlam hp]
  have hsq1 :
      0 ≤ lam * p.val aStar *
        (fStar aStar - yHat aStar - (1 - p.val aStar) / (2 * lam * p.val aStar)) ^ 2 :=
    mul_nonneg (mul_nonneg hlam.le hp.le) (sq_nonneg _)
  have hsq2 :
      0 ≤ lam * (Finset.univ.erase aStar).sum
        (fun a => p.val a * (fStar a - yHat a + 1 / (2 * lam)) ^ 2) :=
    mul_nonneg hlam.le (Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _))
  linarith

/-- **Exact Supremum Attainment on `ℝ^K` (`igw_sup_attained`):**
evaluating `igwObjective` at `igwDualMaximizer p yHat aStar lam` makes both squared residuals
vanish identically and achieves the exact upper bound of `igw_sup_bound`. -/
theorem igw_sup_attained {K : Nat} (p : ProbDist K) (yHat : Fin K → Real)
    (b aStar : Fin K) {lam : Real} (hlam : 0 < lam) (hp : 0 < p.val aStar) :
    igwObjective p yHat (igwDualMaximizer p yHat aStar lam) aStar lam =
      -(yHat b - yHat aStar) +
        Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) +
        (1 - p.val aStar) / (4 * lam * p.val aStar) := by
  rw [igw_exact_sos_identity p yHat (igwDualMaximizer p yHat aStar lam) b aStar hlam hp]
  have hz1 :
      igwDualMaximizer p yHat aStar lam aStar - yHat aStar -
        (1 - p.val aStar) / (2 * lam * p.val aStar) = 0 := by
    unfold igwDualMaximizer
    simp
  have hz2 :
      (Finset.univ.erase aStar).sum
        (fun a => p.val a *
          (igwDualMaximizer p yHat aStar lam a - yHat a + 1 / (2 * lam)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : a ≠ aStar := (Finset.mem_erase.mp ha).1
    unfold igwDualMaximizer
    simp [hne]
  rw [hz1, hz2]
  ring

/-! ## Section 2: `Foster–Rakhlin '20` `SquareCB` `μ`-Normalized Inverse-Gap Weighting -/

/-- `SquareCB` `μ`-parameterized action weight `p_μ(a) = 1 / (μ + γ * (yHat b - yHat a))`. -/
noncomputable def squareCBWeight {K : Nat} (yHat : Fin K → Real) (b : Fin K)
    (γ μ : Real) (a : Fin K) : Real :=
  1 / (μ + γ * (yHat b - yHat a))

/-- Total normalization sum `S(μ) = ∑_a 1 / (μ + γ * (yHat b - yHat a))` of `squareCBWeight`. -/
noncomputable def squareCBWeightSum {K : Nat} (yHat : Fin K → Real) (b : Fin K)
    (γ μ : Real) : Real :=
  Finset.univ.sum (fun a => squareCBWeight yHat b γ μ a)

/-- **Strict Decreasing Monotonicity of `squareCBWeightSum` (`squareCBWeightSum_strictAnti`):**
for `K ≥ 1`, `γ ≥ 0`, `b ∈ argmax_a yHat a`, and `0 < μ₁ < μ₂`,
`squareCBWeightSum yHat b γ μ₂ < squareCBWeightSum yHat b γ μ₁`. -/
theorem squareCBWeightSum_strictAnti {K : Nat} (yHat : Fin K → Real) (b : Fin K)
    {γ μ₁ μ₂ : Real} (hγ : 0 ≤ γ) (hb : ∀ a, yHat a ≤ yHat b)
    (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂) :
    squareCBWeightSum yHat b γ μ₂ < squareCBWeightSum yHat b γ μ₁ := by
  unfold squareCBWeightSum squareCBWeight
  refine Finset.sum_lt_sum (fun a _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
  · have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ (sub_nonneg.mpr (hb a))
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · simp only [sub_self, mul_zero, add_zero]
    exact one_div_lt_one_div_of_lt hμ₁ hlt

/-- **Intermediate Value Existence & Uniqueness of `SquareCB` Normalization `μ ∈ [1, K]`
(`squarecb_mu_exists_unique`):**
for every `K ≥ 1`, `γ ≥ 0`, `yHat : Fin K → Real`, and `b : Fin K` maximizing `yHat`
(`∀ a, yHat a ≤ yHat b`), there exists a **unique** `μ ∈ [1, (K : Real)]` such that
`squareCBWeightSum yHat b γ μ = 1`. -/
theorem squarecb_mu_exists_unique {K : Nat} (hK : 1 ≤ K) (yHat : Fin K → Real) (b : Fin K)
    {γ : Real} (hγ : 0 ≤ γ) (hb : ∀ a, yHat a ≤ yHat b) :
    ∃ μ : Real, 1 ≤ μ ∧ μ ≤ (K : Real) ∧ squareCBWeightSum yHat b γ μ = 1 ∧
      ∀ μ' : Real, 0 < μ' → squareCBWeightSum yHat b γ μ' = 1 → μ' = μ := by
  have hK1 : (1 : Real) ≤ (K : Real) := by exact_mod_cast hK
  -- At `μ = 1`, the `a = b` term alone equals `1`, and all other terms are positive.
  have h_at_one : 1 ≤ squareCBWeightSum yHat b γ 1 := by
    unfold squareCBWeightSum squareCBWeight
    have hnn : ∀ a ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ 1 / (1 + γ * (yHat b - yHat a)) := by
      intro a _
      have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ (sub_nonneg.mpr (hb a))
      exact div_nonneg zero_le_one (by linarith)
    have hsingle := Finset.single_le_sum hnn (Finset.mem_univ b)
    simpa using hsingle
  -- At `μ = K`, each of the `K` terms is at most `1 / K`, so the sum is at most `1`.
  have h_at_K : squareCBWeightSum yHat b γ (K : Real) ≤ 1 := by
    unfold squareCBWeightSum squareCBWeight
    have hKpos : (0 : Real) < (K : Real) := by linarith
    have hle : ∀ a ∈ (Finset.univ : Finset (Fin K)),
        1 / ((K : Real) + γ * (yHat b - yHat a)) ≤ 1 / (K : Real) := by
      intro a _
      have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ (sub_nonneg.mpr (hb a))
      exact one_div_le_one_div_of_le hKpos (by linarith)
    calc
      Finset.univ.sum (fun a => 1 / ((K : Real) + γ * (yHat b - yHat a)))
          ≤ Finset.univ.sum (fun _ : Fin K => 1 / (K : Real)) := Finset.sum_le_sum hle
      _ = (K : Real) * (1 / (K : Real)) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 := mul_one_div_cancel hKpos.ne'
  -- Continuity of `μ ↦ squareCBWeightSum yHat b γ μ` on `[1, K]`.
  have hcont : ContinuousOn (fun μ => squareCBWeightSum yHat b γ μ) (Set.Icc 1 (K : Real)) := by
    unfold squareCBWeightSum squareCBWeight
    refine continuousOn_finsetSum Finset.univ fun a _ => ?_
    refine ContinuousOn.div continuousOn_const
      (continuousOn_id.add continuousOn_const) fun μ hμ => ?_
    have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ (sub_nonneg.mpr (hb a))
    have h1 : 1 ≤ μ := hμ.1
    linarith
  -- Apply `intermediate_value_Icc'` on `[1, K]` since `S(K) ≤ 1 ≤ S(1)`.
  have hmem : (1 : Real) ∈ Set.Icc (squareCBWeightSum yHat b γ (K : Real))
      (squareCBWeightSum yHat b γ 1) := ⟨h_at_K, h_at_one⟩
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ := intermediate_value_Icc' hK1 hcont hmem
  refine ⟨μ, hμ_Icc.1, hμ_Icc.2, hμ_eq, fun μ' hμ'_pos hμ'_eq => ?_⟩
  rcases lt_trichotomy μ' μ with hlt | rfl | hgt
  · have hs := squareCBWeightSum_strictAnti yHat b hγ hb hμ'_pos hlt
    linarith
  · rfl
  · have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_Icc.1
    have hs := squareCBWeightSum_strictAnti yHat b hγ hb hμ_pos hgt
    linarith

/-- Construct a `ProbDist K` from any valid `SquareCB` parameter `μ > 0` satisfying
`squareCBWeightSum yHat b γ μ = 1`. -/
noncomputable def squareCBDist {K : Nat} (yHat : Fin K → Real) (b : Fin K)
    {γ μ : Real} (hγ : 0 ≤ γ) (hb : ∀ a, yHat a ≤ yHat b)
    (hμ : 0 < μ) (hsum : squareCBWeightSum yHat b γ μ = 1) : ProbDist K where
  val := squareCBWeight yHat b γ μ
  nonneg := fun a => by
    unfold squareCBWeight
    have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ (sub_nonneg.mpr (hb a))
    exact div_nonneg zero_le_one (by linarith)
  sum_one := hsum

/-- **`Foster–Rakhlin '20` `SquareCB` Exact Supremum Theorem
(`foster_rakhlin20_squarecb_exact_sup`):**
for *every* `K ≥ 1`, `γ > 0`, `yHat : Fin K → Real`, `b ∈ argmax_a yHat a`, `μ > 0` with
`squareCBWeightSum yHat b γ μ = 1`, and *every* comparator arm `aStar : Fin K`:
1. Both `μ` and the empirical gap `yHat b - yHat aStar` **cancel out identically**, so the exact
   supremum over `fStar ∈ ℝ^K` equals **`((K : Real) - 1) / γ`**; and
2. For **all** `fStar : Fin K → Real`,
   `igwObjective p_μ yHat fStar aStar (γ / 4) ≤ ((K : Real) - 1) / γ < (K : Real) / γ`! -/
theorem foster_rakhlin20_squarecb_igw_bound {K : Nat} (yHat : Fin K → Real) (b : Fin K)
    {γ μ : Real} (hγ : 0 < γ) (hb : ∀ a, yHat a ≤ yHat b)
    (hμ : 0 < μ) (hsum : squareCBWeightSum yHat b γ μ = 1)
    (aStar : Fin K) :
    let p := squareCBDist yHat b hγ.le hb hμ hsum
    (∀ fStar : Fin K → Real,
      igwObjective p yHat fStar aStar (γ / 4) ≤ ((K : Real) - 1) / γ ∧
      igwObjective p yHat fStar aStar (γ / 4) < (K : Real) / γ) ∧
    igwObjective p yHat (igwDualMaximizer p yHat aStar (γ / 4)) aStar (γ / 4) =
      ((K : Real) - 1) / γ := by
  intro p
  have hlam : 0 < γ / 4 := by linarith
  have hden_pos : ∀ a : Fin K, 0 < μ + γ * (yHat b - yHat a) := by
    intro a
    have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ.le (sub_nonneg.mpr (hb a))
    linarith
  have hp_pos : 0 < p.val aStar := by
    change 0 < 1 / (μ + γ * (yHat b - yHat aStar))
    exact div_pos one_pos (hden_pos aStar)
  -- Key algebraic cancellation:
  -- 1) `p(a) * (μ + γ * Δ_a) = 1` for every `a`, so `γ * ∑_a p(a) Δ_a = K - μ`.
  have hsum_gap :
      Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) = ((K : Real) - μ) / γ := by
    have hterm : ∀ a : Fin K,
        γ * (p.val a * (yHat b - yHat a)) = 1 - μ * p.val a := by
      intro a
      change γ * ((1 / (μ + γ * (yHat b - yHat a))) * (yHat b - yHat a)) =
        1 - μ * (1 / (μ + γ * (yHat b - yHat a)))
      have hne : (μ + γ * (yHat b - yHat a)) ≠ 0 := (hden_pos a).ne'
      field_simp [hne]
      ring
    have hmul :
        γ * Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) = (K : Real) - μ := by
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]
      simp [Finset.sum_const, Fintype.card_fin]
    rw [eq_div_iff hγ.ne']
    linarith
  -- 2) `(1 - p(aStar)) / (4 * (γ / 4) * p(aStar)) = (μ - 1) / γ + (yHat b - yHat aStar)`.
  have hinv_term :
      (1 - p.val aStar) / (4 * (γ / 4) * p.val aStar) =
        (μ - 1) / γ + (yHat b - yHat aStar) := by
    change (1 - 1 / (μ + γ * (yHat b - yHat aStar))) /
        (4 * (γ / 4) * (1 / (μ + γ * (yHat b - yHat aStar)))) =
      (μ - 1) / γ + (yHat b - yHat aStar)
    have hne : (μ + γ * (yHat b - yHat aStar)) ≠ 0 := (hden_pos aStar).ne'
    field_simp [hne, hγ.ne']
    ring
  have hclosed :
      -(yHat b - yHat aStar) +
        Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) +
        (1 - p.val aStar) / (4 * (γ / 4) * p.val aStar) =
      ((K : Real) - 1) / γ := by
    rw [hsum_gap, hinv_term]
    field_simp [hγ.ne']
    ring
  refine ⟨fun fStar => ?_, ?_⟩
  · have hub := igw_sup_bound p yHat fStar b aStar hlam hp_pos
    rw [hclosed] at hub
    refine ⟨hub, lt_of_le_of_lt hub ?_⟩
    exact div_lt_div_of_pos_right (by linarith) hγ
  · rw [igw_sup_attained p yHat b aStar hlam hp_pos, hclosed]

/-- **`Foster–Rakhlin '20` `T`-Round Adversarial `SquareCB` Regret Reduction
(`foster_rakhlin20_squarecb_regret_reduction`):**
over `T` adversarial rounds with per-round online square-loss predictions `yHat t`, argmax actions
`b t`, `SquareCB` normalizations `μ t > 0` (`∑_a p_{μ_t}(a) = 1`), true reward vectors `fStar t`,
and comparator actions `aStar t`:
1. For every `γ > 0`, cumulative contextual bandit regret satisfies
   `Reg_CB(T) ≤ ((K - 1) * T) / γ + (γ / 4) * Reg_Sq(T) ≤ (K * T) / γ + (γ / 4) * Reg_Sq(T)`; and
2. Choosing `γ = 2 * √(K * T / RegSqBound)` (`K ≥ 1`, `T ≥ 1`, `0 < RegSqBound`,
   `Reg_Sq(T) ≤ RegSqBound`) yields **`Reg_CB(T) ≤ √((K : Real) * (T : Real) * RegSqBound)`**! -/
theorem foster_rakhlin20_squarecb_regret_reduction {K T : Nat}
    (hK : 1 ≤ K) (hT : 1 ≤ T)
    (yHat fStar : Fin T → Fin K → Real)
    (b aStar : Fin T → Fin K)
    (hb : ∀ t a, yHat t a ≤ yHat t (b t)) :
    (∀ (γ : Real), 0 < γ → ∀ (μ : Fin T → Real),
      (∀ t, 0 < μ t) → (∀ t, squareCBWeightSum (yHat t) (b t) γ (μ t) = 1) →
      Finset.univ.sum (fun t =>
        Finset.univ.sum (fun a =>
          squareCBWeight (yHat t) (b t) γ (μ t) a * (fStar t (aStar t) - fStar t a))) ≤
      (((K : Real) - 1) * (T : Real)) / γ +
        (γ / 4) * Finset.univ.sum (fun t =>
          Finset.univ.sum (fun a =>
            squareCBWeight (yHat t) (b t) γ (μ t) a * (yHat t a - fStar t a) ^ 2))) ∧
    (∀ {RegSqBound : Real}, 0 < RegSqBound →
      let γ := 2 * Real.sqrt ((K : Real) * (T : Real) / RegSqBound)
      ∀ (μ : Fin T → Real), (∀ t, 0 < μ t) →
        (∀ t, squareCBWeightSum (yHat t) (b t) γ (μ t) = 1) →
      Finset.univ.sum (fun t =>
        Finset.univ.sum (fun a =>
          squareCBWeight (yHat t) (b t) γ (μ t) a * (yHat t a - fStar t a) ^ 2)) ≤
        RegSqBound →
      Finset.univ.sum (fun t =>
        Finset.univ.sum (fun a =>
          squareCBWeight (yHat t) (b t) γ (μ t) a * (fStar t (aStar t) - fStar t a))) ≤
        Real.sqrt ((K : Real) * (T : Real) * RegSqBound)) := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hTpos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hpart1 :
      ∀ (γ : Real), 0 < γ → ∀ (μ : Fin T → Real),
        (∀ t, 0 < μ t) → (∀ t, squareCBWeightSum (yHat t) (b t) γ (μ t) = 1) →
        Finset.univ.sum (fun t =>
          Finset.univ.sum (fun a =>
            squareCBWeight (yHat t) (b t) γ (μ t) a * (fStar t (aStar t) - fStar t a))) ≤
        (((K : Real) - 1) * (T : Real)) / γ +
          (γ / 4) * Finset.univ.sum (fun t =>
            Finset.univ.sum (fun a =>
              squareCBWeight (yHat t) (b t) γ (μ t) a * (yHat t a - fStar t a) ^ 2)) := by
    intro γ hγ μ hμ hsum
    have hround : ∀ t : Fin T,
        Finset.univ.sum (fun a =>
          squareCBWeight (yHat t) (b t) γ (μ t) a * (fStar t (aStar t) - fStar t a)) ≤
        ((K : Real) - 1) / γ +
          (γ / 4) * Finset.univ.sum (fun a =>
            squareCBWeight (yHat t) (b t) γ (μ t) a * (yHat t a - fStar t a) ^ 2) := by
      intro t
      have h := (foster_rakhlin20_squarecb_igw_bound (yHat t) (b t) hγ (hb t)
        (hμ t) (hsum t) (aStar t)).1 (fStar t)
      unfold igwObjective squareCBDist at h
      linarith [h.1]
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hround t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hconst : (T : Real) * (((K : Real) - 1) / γ) = (((K : Real) - 1) * (T : Real)) / γ := by
      ring
    linarith
  refine ⟨hpart1, ?_⟩
  intro RegSqBound hR γ μ hμ hsum hsq_le
  have hKT_pos : 0 < (K : Real) * (T : Real) := mul_pos hKpos hTpos
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    exact mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hKT_pos hR))
  have h1 := hpart1 γ hγ_pos μ hμ hsum
  have hKm1_le : (((K : Real) - 1) * (T : Real)) / γ ≤ ((K : Real) * (T : Real)) / γ := by
    refine div_le_div_of_nonneg_right ?_ hγ_pos.le
    nlinarith [hTpos]
  have hsq_term :
      (γ / 4) * Finset.univ.sum (fun t =>
        Finset.univ.sum (fun a =>
          squareCBWeight (yHat t) (b t) γ (μ t) a * (yHat t a - fStar t a) ^ 2)) ≤
      (γ / 4) * RegSqBound :=
    mul_le_mul_of_nonneg_left hsq_le (by linarith)
  -- Evaluate `(K * T) / γ + (γ / 4) * RegSqBound = √(K * T * RegSqBound)`.
  have hopt_eq :
      ((K : Real) * (T : Real)) / γ + (γ / 4) * RegSqBound =
        Real.sqrt ((K : Real) * (T : Real) * RegSqBound) := by
    dsimp [γ]
    set S := Real.sqrt ((K : Real) * (T : Real) / RegSqBound)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos hKT_pos hR)
    have hS_sq : S ^ 2 = (K : Real) * (T : Real) / RegSqBound :=
      Real.sq_sqrt (div_nonneg hKT_pos.le hR.le)
    have hKT_eq : (K : Real) * (T : Real) = S ^ 2 * RegSqBound := by
      rw [hS_sq, div_mul_cancel₀ _ hR.ne']
    have hSR_eq : S * RegSqBound = Real.sqrt ((K : Real) * (T : Real) * RegSqBound) := by
      have hR_sqrt : RegSqBound = Real.sqrt (RegSqBound ^ 2) :=
        (Real.sqrt_sq hR.le).symm
      calc
        S * RegSqBound
            = Real.sqrt ((K : Real) * (T : Real) / RegSqBound) * Real.sqrt (RegSqBound ^ 2) := by
              dsimp [S]; rw [← hR_sqrt]
        _ = Real.sqrt (((K : Real) * (T : Real) / RegSqBound) * RegSqBound ^ 2) := by
              rw [← Real.sqrt_mul (div_nonneg hKT_pos.le hR.le)]
        _ = Real.sqrt ((K : Real) * (T : Real) * RegSqBound) := by
              congr 1; field_simp [hR.ne']
    rw [← hSR_eq, hKT_eq]
    field_simp [hS_pos.ne']
    ring
  linarith [h1, hKm1_le, hsq_term, hopt_eq]

/-! ## Section 3: Closed-Form Fixed-`K` `IGW` & Exact `401 / 2500 > 1 / 10` Separation Witness -/

/-- Closed-form Fixed-`K` Inverse-Gap Weighting (`FALCON`-style) action probability vector:
`p_K(a) = 1 / (K + γ * (yHat b - yHat a))` for `a ≠ b`, and `p_K(b) = 1 - ∑_{c ≠ b} p_K(c)`. -/
noncomputable def fixedKIGWVal {K : Nat} (yHat : Fin K → Real) (b : Fin K)
    (γ : Real) (a : Fin K) : Real :=
  if a = b then
    1 - (Finset.univ.erase b).sum (fun c => 1 / ((K : Real) + γ * (yHat b - yHat c)))
  else
    1 / ((K : Real) + γ * (yHat b - yHat a))

/-- `fixedKIGWVal` forms a valid `ProbDist K` with `p_K(b) ≥ 1 / K` whenever `K ≥ 1`, `γ ≥ 0`,
and `∀ a, yHat a ≤ yHat b`. -/
noncomputable def fixedKIGWDist {K : Nat} (hK : 1 ≤ K) (yHat : Fin K → Real) (b : Fin K)
    {γ : Real} (hγ : 0 ≤ γ) (hb : ∀ a, yHat a ≤ yHat b) : ProbDist K where
  val := fixedKIGWVal yHat b γ
  nonneg := fun a => by
    have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
    unfold fixedKIGWVal
    split_ifs with hab
    · have hcard : (Finset.univ.erase b).card = K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      have hterm_le : ∀ c ∈ Finset.univ.erase b,
          1 / ((K : Real) + γ * (yHat b - yHat c)) ≤ 1 / (K : Real) := by
        intro c _
        have hgap : 0 ≤ γ * (yHat b - yHat c) := mul_nonneg hγ (sub_nonneg.mpr (hb c))
        exact one_div_le_one_div_of_le hKpos (by linarith)
      have hsum_le :
          (Finset.univ.erase b).sum (fun c => 1 / ((K : Real) + γ * (yHat b - yHat c))) ≤
            ((K - 1 : Nat) : Real) * (1 / (K : Real)) := by
        calc
          (Finset.univ.erase b).sum (fun c => 1 / ((K : Real) + γ * (yHat b - yHat c)))
              ≤ (Finset.univ.erase b).sum (fun _ => 1 / (K : Real)) := Finset.sum_le_sum hterm_le
          _ = ((K - 1 : Nat) : Real) * (1 / (K : Real)) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hcast : ((K - 1 : Nat) : Real) = (K : Real) - 1 := by
        rw [Nat.cast_sub hK, Nat.cast_one]
      rw [hcast] at hsum_le
      have hbound : ((K : Real) - 1) * (1 / (K : Real)) ≤ 1 := by
        rw [mul_one_div, div_le_one hKpos]
        linarith
      linarith
    · have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ (sub_nonneg.mpr (hb a))
      exact div_nonneg zero_le_one (by linarith)
  sum_one := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    unfold fixedKIGWVal
    simp only [↓reduceIte]
    have herase :
        (Finset.univ.erase b).sum
          (fun x => if x = b then
            1 - (Finset.univ.erase b).sum (fun c => 1 / ((K : Real) + γ * (yHat b - yHat c)))
          else 1 / ((K : Real) + γ * (yHat b - yHat x))) =
        (Finset.univ.erase b).sum (fun c => 1 / ((K : Real) + γ * (yHat b - yHat c))) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ b := (Finset.mem_erase.mp hx).1
      simp [hne]
    rw [herase]
    ring

/-- **Greedy-Action Floor for Fixed-`K` `IGW` (`fixedKIGW_greedy_ge_inv_K`):**
`fixedKIGWVal yHat b γ b ≥ 1 / (K : Real)`. -/
theorem fixedKIGW_greedy_ge_inv_K {K : Nat} (hK : 1 ≤ K) (yHat : Fin K → Real) (b : Fin K)
    {γ : Real} (hγ : 0 ≤ γ) (hb : ∀ a, yHat a ≤ yHat b) :
    1 / (K : Real) ≤ fixedKIGWVal yHat b γ b := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  unfold fixedKIGWVal
  simp only [↓reduceIte]
  have hcard : (Finset.univ.erase b).card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  have hterm_le : ∀ c ∈ Finset.univ.erase b,
      1 / ((K : Real) + γ * (yHat b - yHat c)) ≤ 1 / (K : Real) := by
    intro c _
    have hgap : 0 ≤ γ * (yHat b - yHat c) := mul_nonneg hγ (sub_nonneg.mpr (hb c))
    exact one_div_le_one_div_of_le hKpos (by linarith)
  have hsum_le :
      (Finset.univ.erase b).sum (fun c => 1 / ((K : Real) + γ * (yHat b - yHat c))) ≤
        ((K : Real) - 1) * (1 / (K : Real)) := by
    calc
      (Finset.univ.erase b).sum (fun c => 1 / ((K : Real) + γ * (yHat b - yHat c)))
          ≤ (Finset.univ.erase b).sum (fun _ => 1 / (K : Real)) := Finset.sum_le_sum hterm_le
      _ = ((K - 1 : Nat) : Real) * (1 / (K : Real)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ((K : Real) - 1) * (1 / (K : Real)) := by rw [Nat.cast_sub hK, Nat.cast_one]
  have hident : 1 - ((K : Real) - 1) * (1 / (K : Real)) = 1 / (K : Real) := by
    field_simp [hKpos.ne']
    ring
  linarith

/-- **Universal `(2 K - 2) / γ` Bound for Fixed-`K` `IGW` at Penalty `γ / 4`
(`fixedK_igw_quarter_gamma_bound`):**
for all `K ≥ 1`, `γ > 0`, `yHat fStar : Fin K → Real`, `b ∈ argmax_a yHat a`, and `aStar : Fin K`,
`igwObjective (fixedKIGWDist hK yHat b hγ.le hb) yHat fStar aStar (γ / 4) ≤ (2 * K - 2) / γ`. -/
theorem fixedK_igw_quarter_gamma_bound {K : Nat} (hK : 1 ≤ K) (yHat fStar : Fin K → Real)
    (b aStar : Fin K) {γ : Real} (hγ : 0 < γ) (hb : ∀ a, yHat a ≤ yHat b) :
    igwObjective (fixedKIGWDist hK yHat b hγ.le hb) yHat fStar aStar (γ / 4) ≤
      (2 * (K : Real) - 2) / γ := by
  set p := fixedKIGWDist hK yHat b hγ.le hb
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK1 : (1 : Real) ≤ (K : Real) := by exact_mod_cast hK
  have hlam : 0 < γ / 4 := by linarith
  have hden_pos : ∀ a : Fin K, 0 < (K : Real) + γ * (yHat b - yHat a) := by
    intro a
    have hgap : 0 ≤ γ * (yHat b - yHat a) := mul_nonneg hγ.le (sub_nonneg.mpr (hb a))
    linarith
  have hp_pos : 0 < p.val aStar := by
    by_cases hab : aStar = b
    · subst hab
      exact lt_of_lt_of_le (div_pos one_pos hKpos)
        (fixedKIGW_greedy_ge_inv_K hK yHat aStar hγ.le hb)
    · change 0 < fixedKIGWVal yHat b γ aStar
      unfold fixedKIGWVal
      simp [hab]
      exact hden_pos aStar
  -- Bound `∑_a p_K(a) (yHat b - yHat a) ≤ (K - 1) / γ`.
  have hgap_sum_le :
      Finset.univ.sum (fun a => p.val a * (yHat b - yHat a)) ≤ ((K : Real) - 1) / γ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    simp only [sub_self, mul_zero, zero_add]
    have hterm_le : ∀ a ∈ Finset.univ.erase b,
        p.val a * (yHat b - yHat a) ≤ 1 / γ := by
      intro a ha
      have hne : a ≠ b := (Finset.mem_erase.mp ha).1
      change fixedKIGWVal yHat b γ a * (yHat b - yHat a) ≤ 1 / γ
      unfold fixedKIGWVal
      simp only [hne, ↓reduceIte]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (hden_pos a) hγ]
      linarith
    have hcard : (Finset.univ.erase b).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    calc
      (Finset.univ.erase b).sum (fun a => p.val a * (yHat b - yHat a))
          ≤ (Finset.univ.erase b).sum (fun _ => 1 / γ) := Finset.sum_le_sum hterm_le
      _ = ((K - 1 : Nat) : Real) * (1 / γ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ((K : Real) - 1) / γ := by rw [Nat.cast_sub hK, Nat.cast_one, mul_one_div]
  -- Bound `-(yHat b - yHat aStar) + (1 - p_K(aStar)) / (γ * p_K(aStar)) ≤ (K - 1) / γ`.
  have hinv_le :
      -(yHat b - yHat aStar) + (1 - p.val aStar) / (4 * (γ / 4) * p.val aStar) ≤
        ((K : Real) - 1) / γ := by
    by_cases hab : aStar = b
    · subst hab
      have hpb : 1 / (K : Real) ≤ p.val aStar :=
        fixedKIGW_greedy_ge_inv_K hK yHat aStar hγ.le hb
      have hinv_pb : 1 / p.val aStar ≤ (K : Real) := by
        rw [div_le_iff₀ hp_pos]
        have h1 : 1 ≤ (K : Real) * p.val aStar := by
          have := mul_le_mul_of_nonneg_left hpb hKpos.le
          rwa [mul_one_div_cancel hKpos.ne'] at this
        exact h1
      have hrew :
          -(yHat aStar - yHat aStar) + (1 - p.val aStar) / (4 * (γ / 4) * p.val aStar) =
            (1 / p.val aStar - 1) / γ := by
        field_simp [hγ.ne', hp_pos.ne']
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) hγ.le
    · change -(yHat b - yHat aStar) +
          (1 - fixedKIGWVal yHat b γ aStar) / (4 * (γ / 4) * fixedKIGWVal yHat b γ aStar) ≤
        ((K : Real) - 1) / γ
      unfold fixedKIGWVal
      simp only [hab, ↓reduceIte]
      have hne : ((K : Real) + γ * (yHat b - yHat aStar)) ≠ 0 := (hden_pos aStar).ne'
      have h4 : 4 * (γ / 4) = γ := by ring
      have heq :
          -(yHat b - yHat aStar) +
            (1 - 1 / ((K : Real) + γ * (yHat b - yHat aStar))) /
              (4 * (γ / 4) * (1 / ((K : Real) + γ * (yHat b - yHat aStar)))) =
          ((K : Real) - 1) / γ := by
        set D := (K : Real) + γ * (yHat b - yHat aStar)
        have hD_ne : D ≠ 0 := hne
        rw [h4]
        have h1 : (1 - 1 / D) / (γ * (1 / D)) = (D - 1) / γ := by
          field_simp [hD_ne, hγ.ne']
        rw [h1]
        dsimp [D]
        field_simp [hγ.ne']
        ring
      exact heq.le
  have hub := igw_sup_bound p yHat fStar b aStar hlam hp_pos
  have hsum_two : ((K : Real) - 1) / γ + ((K : Real) - 1) / γ = (2 * (K : Real) - 2) / γ := by
    ring
  linarith

/-- **Doubled-Scale Fixed-`K` `IGW` Achieves `(K - 1) / γ` at Penalty `γ / 2`
(`fixedK_igw_doubled_scale_half_gamma_bound`):**
instantiating `fixedK_igw_quarter_gamma_bound` at inverse-gap scale `γ' = 2 * γ` (`γ' / 4 = γ / 2`)
yields **`≤ (2 K - 2) / (2 γ) = (K - 1) / γ < K / γ`** universally! -/
theorem fixedK_igw_doubled_scale_half_gamma_bound {K : Nat} (hK : 1 ≤ K)
    (yHat fStar : Fin K → Real) (b aStar : Fin K) {γ : Real} (hγ : 0 < γ)
    (hb : ∀ a, yHat a ≤ yHat b) :
    igwObjective (fixedKIGWDist hK yHat b (by linarith : 0 ≤ 2 * γ) hb)
        yHat fStar aStar (γ / 2) ≤
      ((K : Real) - 1) / γ := by
  have h2γ : 0 < 2 * γ := by linarith
  have h := fixedK_igw_quarter_gamma_bound hK yHat fStar b aStar h2γ hb
  have hpen : (2 * γ) / 4 = γ / 2 := by ring
  have hrhs : (2 * (K : Real) - 2) / (2 * γ) = ((K : Real) - 1) / γ := by
    field_simp [hγ.ne']
  rw [hpen, hrhs] at h
  exact h

/-- Explicit `10`-term expansion of `Finset.univ.sum` on `Fin 10`. -/
theorem fin10_sum (f : Fin 10 → Real) :
    Finset.univ.sum f =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
    (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
    (f ⟨8, by decide⟩ + f ⟨9, by decide⟩)))))))) = _
  ring

/-- Predicted score witness `ŷ = (2/5, 0, ..., 0) ∈ [0, 1]^{10}` on `Fin 10` (`b = 0`). -/
noncomputable def witnessYHat10 (a : Fin 10) : Real :=
  if a.val = 0 then 2 / 5 else 0

/-- Adversarial true reward witness `f* = (19/50, 49/50, 0, ..., 0) ∈ [0, 1]^{10}` (`a* = 1`). -/
noncomputable def witnessFStar10 (a : Fin 10) : Real :=
  if a.val = 0 then 19 / 50 else if a.val = 1 then 49 / 50 else 0

/-- **Sharp Rational Separation: Closed-Form Fixed-`K` `IGW` vs. `SquareCB` `μ`-Normalized `IGW`
(`witness_fixedK_vs_squarecb_igw_separation`):**
on `K = 10`, `γ = 100`, `witnessYHat10 = (2/5, 0, ..., 0) ∈ [0, 1]^{10}`, and
`witnessFStar10 = (19/50, 49/50, 0, ..., 0) ∈ [0, 1]^{10}` (`aStar = 1`):
1. Both `witnessYHat10` and `witnessFStar10` lie strictly in `[0, 1]^{10}`, with `b = 0` maximizing
   `witnessYHat10`;
2. Closed-form Fixed-`K` `IGW` evaluates to **`401 / 2500`** at penalty `γ / 4 = 25`, which
   **strictly exceeds `(K : Real) / γ = 1 / 10`** (`1 / 10 < 401 / 2500 ≤ 9 / 50 = (2 K - 2) / γ`),
   while at penalty `γ / 2 = 50` it evaluates to **`-41 / 125 ≤ 9 / 100`**; and
3. On the **exact same** `(witnessYHat10, witnessFStar10, K = 10, γ = 100)` instance, the unique
   `SquareCB` `μ`-normalized `IGW` distribution (`μ ∈ [1, 10]`) satisfies
   **`igwObjective p_μ ... (100 / 4) ≤ 9 / 100 < 1 / 10 < 401 / 2500`**! -/
theorem witness_fixedK_vs_squarecb_igw_separation :
    let b0 : Fin 10 := ⟨0, by decide⟩
    let a1 : Fin 10 := ⟨1, by decide⟩
    let hb0 : ∀ a : Fin 10, witnessYHat10 a ≤ witnessYHat10 b0 := fun a => by
      fin_cases a <;> norm_num [witnessYHat10, b0]
    let pFixed := fixedKIGWDist (by decide : 1 ≤ 10) witnessYHat10 b0
      (by norm_num : (0 : Real) ≤ 100) hb0
    (∀ a : Fin 10, 0 ≤ witnessYHat10 a ∧ witnessYHat10 a ≤ 1 ∧
      0 ≤ witnessFStar10 a ∧ witnessFStar10 a ≤ 1) ∧
    igwObjective pFixed witnessYHat10 witnessFStar10 a1 (100 / 4) = 401 / 2500 ∧
    (10 : Real) / 100 < igwObjective pFixed witnessYHat10 witnessFStar10 a1 (100 / 4) ∧
    igwObjective pFixed witnessYHat10 witnessFStar10 a1 (100 / 2) = -41 / 125 ∧
    (∃ (μ : Real) (hμ1 : 1 ≤ μ), μ ≤ 10 ∧
      ∃ hsum : squareCBWeightSum witnessYHat10 b0 100 μ = 1,
        igwObjective
            (squareCBDist witnessYHat10 b0 (by norm_num) hb0 (by linarith [hμ1]) hsum)
            witnessYHat10 witnessFStar10 a1 (100 / 4) ≤ 9 / 100 ∧
        igwObjective
            (squareCBDist witnessYHat10 b0 (by norm_num) hb0 (by linarith [hμ1]) hsum)
            witnessYHat10 witnessFStar10 a1 (100 / 4) <
          igwObjective pFixed witnessYHat10 witnessFStar10 a1 (100 / 4)) := by
  intro b0 a1 hb0 pFixed
  have hrange : ∀ a : Fin 10,
      0 ≤ witnessYHat10 a ∧ witnessYHat10 a ≤ 1 ∧
        0 ≤ witnessFStar10 a ∧ witnessFStar10 a ≤ 1 := by
    intro a; fin_cases a <;> norm_num [witnessYHat10, witnessFStar10]
  have hp_non0 : ∀ a : Fin 10, a ≠ b0 → pFixed.val a = 1 / 50 := by
    intro a ha
    change fixedKIGWVal witnessYHat10 b0 100 a = 1 / 50
    fin_cases a
    · exact absurd rfl ha
    all_goals norm_num [fixedKIGWVal, witnessYHat10, b0]
  have hp_0 : pFixed.val ⟨0, by decide⟩ = 41 / 50 := by
    have hs := pFixed.sum_one
    rw [fin10_sum] at hs
    have h1 := hp_non0 ⟨1, by decide⟩ (by decide)
    have h2 := hp_non0 ⟨2, by decide⟩ (by decide)
    have h3 := hp_non0 ⟨3, by decide⟩ (by decide)
    have h4 := hp_non0 ⟨4, by decide⟩ (by decide)
    have h5 := hp_non0 ⟨5, by decide⟩ (by decide)
    have h6 := hp_non0 ⟨6, by decide⟩ (by decide)
    have h7 := hp_non0 ⟨7, by decide⟩ (by decide)
    have h8 := hp_non0 ⟨8, by decide⟩ (by decide)
    have h9 := hp_non0 ⟨9, by decide⟩ (by decide)
    linarith
  have hobj_q : igwObjective pFixed witnessYHat10 witnessFStar10 a1 (100 / 4) = 401 / 2500 := by
    unfold igwObjective
    rw [fin10_sum, fin10_sum]
    have h1 := hp_non0 ⟨1, by decide⟩ (by decide)
    have h2 := hp_non0 ⟨2, by decide⟩ (by decide)
    have h3 := hp_non0 ⟨3, by decide⟩ (by decide)
    have h4 := hp_non0 ⟨4, by decide⟩ (by decide)
    have h5 := hp_non0 ⟨5, by decide⟩ (by decide)
    have h6 := hp_non0 ⟨6, by decide⟩ (by decide)
    have h7 := hp_non0 ⟨7, by decide⟩ (by decide)
    have h8 := hp_non0 ⟨8, by decide⟩ (by decide)
    have h9 := hp_non0 ⟨9, by decide⟩ (by decide)
    rw [hp_0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    norm_num [witnessYHat10, witnessFStar10, b0, a1]
  have hobj_h : igwObjective pFixed witnessYHat10 witnessFStar10 a1 (100 / 2) = -41 / 125 := by
    unfold igwObjective
    rw [fin10_sum, fin10_sum]
    have h1 := hp_non0 ⟨1, by decide⟩ (by decide)
    have h2 := hp_non0 ⟨2, by decide⟩ (by decide)
    have h3 := hp_non0 ⟨3, by decide⟩ (by decide)
    have h4 := hp_non0 ⟨4, by decide⟩ (by decide)
    have h5 := hp_non0 ⟨5, by decide⟩ (by decide)
    have h6 := hp_non0 ⟨6, by decide⟩ (by decide)
    have h7 := hp_non0 ⟨7, by decide⟩ (by decide)
    have h8 := hp_non0 ⟨8, by decide⟩ (by decide)
    have h9 := hp_non0 ⟨9, by decide⟩ (by decide)
    rw [hp_0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    norm_num [witnessYHat10, witnessFStar10, b0, a1]
  refine ⟨hrange, hobj_q, by rw [hobj_q]; norm_num, hobj_h, ?_⟩
  obtain ⟨μ, hμ1, hμ10, hsum, _⟩ :=
    squarecb_mu_exists_unique (by decide : 1 ≤ 10) witnessYHat10 b0
      (by norm_num : (0 : Real) ≤ 100) hb0
  refine ⟨μ, hμ1, hμ10, hsum, ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hsqcb := (foster_rakhlin20_squarecb_igw_bound witnessYHat10 b0
    (by norm_num : (0 : Real) < 100) hb0 hμ_pos hsum a1).1 witnessFStar10
  have h9 : (((10 : Nat) : Real) - 1) / 100 = 9 / 100 := by norm_num
  rw [h9] at hsqcb
  refine ⟨hsqcb.1, ?_⟩
  rw [hobj_q]
  linarith [hsqcb.1]

/-! ## Section 4: `Foster–Krishnamurthy '21` (`FastCB`) Triangular-Discrimination & `KL` Reduction -/

/-- Triangular discrimination `Δ(u, v) = (u - v)^2 / (u + v)` (`0` when `u + v = 0`). -/
noncomputable def triDisc (u v : Real) : Real :=
  if u + v = 0 then 0 else (u - v) ^ 2 / (u + v)

/-- Binary Bernoulli Kullback–Leibler divergence `d_KL(v ‖ u) = v ln(v/u) + (1-v) ln((1-v)/(1-u))`. -/
noncomputable def bernKL (v u : Real) : Real :=
  v * Real.log (v / u) + (1 - v) * Real.log ((1 - v) / (1 - u))

/-- Non-negativity and exact product identity `(u + v) * triDisc u v = (u - v)^2` for `u, v ≥ 0`. -/
theorem triDisc_nonneg_and_mul {u v : Real} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ triDisc u v ∧ (u + v) * triDisc u v = (u - v) ^ 2 := by
  unfold triDisc
  split_ifs with h0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0 hv0
    simp
  · have hpos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h0)
    exact ⟨div_nonneg (sq_nonneg _) hpos.le, mul_div_cancel₀ _ h0⟩

/-- **Triangular Discrimination vs. Binary `KL` Inequality (`triDisc_le_two_bernKL`):**
for all `v ∈ [0, 1]` and `u ∈ (0, 1)`, **`triDisc u v ≤ 2 * bernKL v u`**, proved directly by
applying `PNP.QuantumPinskerSDPEntropyCore.half_sq_sub_le_bregman_log` to the scale-normalized pair
`(v / (u + v), u / (u + v))` plus Gibbs' inequality on `1 - v` and `1 - u`! -/
theorem triDisc_le_two_bernKL {v u : Real}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu0 : 0 < u) (hu1 : u < 1) :
    triDisc u v ≤ 2 * bernKL v u := by
  have huv_pos : 0 < u + v := by linarith
  have hx0 : 0 ≤ v / (u + v) := div_nonneg hv0 huv_pos.le
  have hx1 : v / (u + v) ≤ 1 := (div_le_one huv_pos).mpr (by linarith)
  have hy0 : 0 < u / (u + v) := div_pos hu0 huv_pos
  have hy1 : u / (u + v) ≤ 1 := (div_le_one huv_pos).mpr (by linarith)
  have hbreg := half_sq_sub_le_bregman_log hx0 hx1 hy0 hy1
  have hratio_eq : (v / (u + v)) / (u / (u + v)) = v / u :=
    div_div_div_cancel_right₀ huv_pos.ne' v u
  have hdiff_eq : v / (u + v) - u / (u + v) = (v - u) / (u + v) := by ring
  rw [hratio_eq, hdiff_eq] at hbreg
  have hmul := mul_le_mul_of_nonneg_left hbreg huv_pos.le
  have hlhs : (u + v) * ((1 / 2 : Real) * ((v - u) / (u + v)) ^ 2) = (1 / 2) * triDisc u v := by
    unfold triDisc
    simp only [huv_pos.ne', ↓reduceIte]
    field_simp [huv_pos.ne']
    ring
  have hrhs1 :
      (u + v) * ((v / (u + v)) * Real.log (v / u) - (v - u) / (u + v)) =
        v * Real.log (v / u) - (v - u) := by
    field_simp [huv_pos.ne']
  rw [hlhs, hrhs1] at hmul
  -- For the second term `(1 - v) * log((1 - v) / (1 - u))`, apply `sub_le_mul_log_div`.
  have hterm2 : (1 - v) - (1 - u) ≤ (1 - v) * Real.log ((1 - v) / (1 - u)) :=
    sub_le_mul_log_div (by linarith) (by linarith)
  unfold bernKL
  linarith

/-- Elementary polynomial inequality relating `v - u` to `(1 / γ) * u + γ * triDisc u v` for
all `u, v ≥ 0` and `γ ≥ 2`. -/
theorem sub_le_inv_mul_add_mul_triDisc {u v γ : Real}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hγ : 2 ≤ γ) :
    v - u ≤ (1 / γ) * u + γ * triDisc u v := by
  have hγ_pos : 0 < γ := by linarith
  unfold triDisc
  by_cases h0 : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0 hv0
    simp
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    -- Multiply by `4 * (γ^2 - γ) * γ * (u + v) > 0` and verify non-negativity via exact SOS!
    have hγ2_pos : 0 < γ ^ 2 - γ := by nlinarith
    have hden_pos : 0 < 4 * (γ ^ 2 - γ) * (γ * (u + v)) :=
      mul_pos (mul_pos (by norm_num) hγ2_pos) (mul_pos hγ_pos huv_pos)
    suffices hpoly :
        0 ≤ 4 * (γ ^ 2 - γ) * (γ * (u + v)) *
          ((1 / γ) * u + γ * ((u - v) ^ 2 / (u + v)) - (v - u)) by
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpoly hden_pos)
    have hexpand :
        4 * (γ ^ 2 - γ) * (γ * (u + v)) *
            ((1 / γ) * u + γ * ((u - v) ^ 2 / (u + v)) - (v - u)) =
          (2 * (γ ^ 2 - γ) * v - (2 * γ ^ 2 - 1) * u) ^ 2 +
            (4 * γ ^ 2 - 4 * γ - 1) * u ^ 2 := by
      field_simp [hγ_pos.ne', huv_pos.ne']
      ring
    rw [hexpand]
    have h1 : 0 ≤ (2 * (γ ^ 2 - γ) * v - (2 * γ ^ 2 - 1) * u) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (4 * γ ^ 2 - 4 * γ - 1) * u ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg u)
    linarith

/-- `FastCB` (`Foster–Krishnamurthy '21`) loss-reweighted inverse-gap weighting probabilities for
predicted losses `lHat : Fin K → Real` (`b ∈ argmin_a lHat a`):
`p(a) = lHat b / (K * lHat b + γ * (lHat a - lHat b))` (`1 / K` when denominator is `0`) for `a ≠ b`,
and `p(b) = 1 - ∑_{c ≠ b} p(c)`. -/
noncomputable def fastCBVal {K : Nat} (lHat : Fin K → Real) (b : Fin K)
    (γ : Real) (a : Fin K) : Real :=
  if a = b then
    1 - (Finset.univ.erase b).sum (fun c =>
      let den := (K : Real) * lHat b + γ * (lHat c - lHat b)
      if den = 0 then 1 / (K : Real) else lHat b / den)
  else
    let den := (K : Real) * lHat b + γ * (lHat a - lHat b)
    if den = 0 then 1 / (K : Real) else lHat b / den

/-- `fastCBVal` forms a valid `ProbDist K` with `p(b) ≥ 1 / K` whenever `K ≥ 1`, `γ ≥ 0`,
`∀ a, 0 ≤ lHat a`, and `∀ a, lHat b ≤ lHat a`. -/
noncomputable def fastCBDist {K : Nat} (hK : 1 ≤ K) (lHat : Fin K → Real) (b : Fin K)
    {γ : Real} (hγ : 0 ≤ γ) (hl_nn : ∀ a, 0 ≤ lHat a) (hb : ∀ a, lHat b ≤ lHat a) :
    ProbDist K where
  val := fastCBVal lHat b γ
  nonneg := fun a => by
    have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
    have hterm_le : ∀ c : Fin K,
        (let den := (K : Real) * lHat b + γ * (lHat c - lHat b)
         if den = 0 then 1 / (K : Real) else lHat b / den) ≤ 1 / (K : Real) := by
      intro c
      dsimp only
      split_ifs with h0
      · exact le_rfl
      · have hgap : 0 ≤ γ * (lHat c - lHat b) := mul_nonneg hγ (sub_nonneg.mpr (hb c))
        have hden_nn : 0 ≤ (K : Real) * lHat b + γ * (lHat c - lHat b) :=
          add_nonneg (mul_nonneg hKpos.le (hl_nn b)) hgap
        have hden_pos : 0 < (K : Real) * lHat b + γ * (lHat c - lHat b) :=
          lt_of_le_of_ne hden_nn (Ne.symm h0)
        rw [div_le_div_iff₀ hden_pos hKpos]
        nlinarith [hKpos, hgap]
    unfold fastCBVal
    split_ifs with hab
    · have hcard : (Finset.univ.erase b).card = K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      have hsum_le :
          (Finset.univ.erase b).sum (fun c =>
            let den := (K : Real) * lHat b + γ * (lHat c - lHat b)
            if den = 0 then 1 / (K : Real) else lHat b / den) ≤
          ((K : Real) - 1) * (1 / (K : Real)) := by
        calc
          _ ≤ (Finset.univ.erase b).sum (fun _ => 1 / (K : Real)) :=
                Finset.sum_le_sum fun c _ => hterm_le c
          _ = ((K - 1 : Nat) : Real) * (1 / (K : Real)) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ = ((K : Real) - 1) * (1 / (K : Real)) := by rw [Nat.cast_sub hK, Nat.cast_one]
      have hbound : ((K : Real) - 1) * (1 / (K : Real)) ≤ 1 := by
        rw [mul_one_div, div_le_one hKpos]; linarith
      linarith
    · dsimp only
      split_ifs with h0
      · exact div_nonneg zero_le_one hKpos.le
      · have hgap : 0 ≤ γ * (lHat a - lHat b) := mul_nonneg hγ (sub_nonneg.mpr (hb a))
        have hden_nn : 0 ≤ (K : Real) * lHat b + γ * (lHat a - lHat b) :=
          add_nonneg (mul_nonneg hKpos.le (hl_nn b)) hgap
        exact div_nonneg (hl_nn b) hden_nn
  sum_one := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    unfold fastCBVal
    simp only [↓reduceIte]
    have herase :
        (Finset.univ.erase b).sum (fun x =>
          if x = b then
            1 - (Finset.univ.erase b).sum (fun c =>
              let den := (K : Real) * lHat b + γ * (lHat c - lHat b)
              if den = 0 then 1 / (K : Real) else lHat b / den)
          else
            let den := (K : Real) * lHat b + γ * (lHat x - lHat b)
            if den = 0 then 1 / (K : Real) else lHat b / den) =
        (Finset.univ.erase b).sum (fun c =>
          let den := (K : Real) * lHat b + γ * (lHat c - lHat b)
          if den = 0 then 1 / (K : Real) else lHat b / den) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ b := (Finset.mem_erase.mp hx).1
      simp [hne]
    rw [herase]
    ring

/-- **`Foster–Krishnamurthy '21` (`FastCB`) Per-Round First-Order Minimax Bound
(`foster_krishnamurthy21_fastcb_per_round_bound`):**
for `K ≥ 1`, `γ ≥ 2 * (K : Real)`, non-negative predicted losses `lHat` (`b ∈ argmin_a lHat a`),
non-negative true losses `lStar`, and comparator arm `aStar : Fin K`,
**`∑_a p(a)(lStar a - lStar aStar) - 9 * γ * ∑_a p(a) triDisc(lHat a, lStar a) ≤
(4 * K / γ) * lStar aStar`** (notice: **zero** additive `K / γ` term when `lStar aStar = 0`!). -/
theorem foster_krishnamurthy21_fastcb_per_round_bound {K : Nat} (hK : 1 ≤ K)
    (lHat lStar : Fin K → Real) (b aStar : Fin K) {γ : Real}
    (hγ : 2 * (K : Real) ≤ γ)
    (hl_nn : ∀ a, 0 ≤ lHat a) (hs_nn : ∀ a, 0 ≤ lStar a) (hb : ∀ a, lHat b ≤ lHat a) :
    let p := fastCBDist hK lHat b (γ := γ) (by
      have : (0 : Real) ≤ (K : Real) := Nat.cast_nonneg K; linarith) hl_nn hb
    Finset.univ.sum (fun a => p.val a * (lStar a - lStar aStar)) -
        9 * γ * Finset.univ.sum (fun a => p.val a * triDisc (lHat a) (lStar a)) ≤
      (4 * (K : Real) / γ) * lStar aStar := by
  have hK1 : (1 : Real) ≤ (K : Real) := by exact_mod_cast hK
  have hKpos : (0 : Real) < (K : Real) := by linarith
  have hγ_ge2 : 2 ≤ γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  intro p
  -- Step 1: `∑_a p(a) lStar(a) ≤ (1 + 1 / γ) * ∑_a p(a) lHat(a) + γ * ∑_a p(a) triDisc_a`.
  have hstep1 :
      Finset.univ.sum (fun a => p.val a * lStar a) ≤
        (1 + 1 / γ) * Finset.univ.sum (fun a => p.val a * lHat a) +
          γ * Finset.univ.sum (fun a => p.val a * triDisc (lHat a) (lStar a)) := by
    have hpt : ∀ a : Fin K,
        p.val a * lStar a ≤
          p.val a * ((1 + 1 / γ) * lHat a + γ * triDisc (lHat a) (lStar a)) := by
      intro a
      refine mul_le_mul_of_nonneg_left ?_ (p.nonneg a)
      have h := sub_le_inv_mul_add_mul_triDisc (hl_nn a) (hs_nn a) hγ_ge2
      linarith
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
    refine le_trans hsum ?_
    have heq :
        Finset.univ.sum (fun a =>
          p.val a * ((1 + 1 / γ) * lHat a + γ * triDisc (lHat a) (lStar a))) =
        (1 + 1 / γ) * Finset.univ.sum (fun a => p.val a * lHat a) +
          γ * Finset.univ.sum (fun a => p.val a * triDisc (lHat a) (lStar a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    exact heq.le
  -- Step 2: For every `a ≠ b`, `p(a) * (K * lHat b + γ * (lHat a - lHat b)) = lHat b`!
  have hprod_eq : ∀ a : Fin K, a ≠ b →
      p.val a * ((K : Real) * lHat b + γ * (lHat a - lHat b)) = lHat b := by
    intro a hne
    change fastCBVal lHat b γ a * ((K : Real) * lHat b + γ * (lHat a - lHat b)) = lHat b
    unfold fastCBVal
    simp only [hne, ↓reduceIte]
    set den := (K : Real) * lHat b + γ * (lHat a - lHat b)
    by_cases h0 : den = 0
    · simp only [h0, ↓reduceIte, mul_zero]
      have hgap : 0 ≤ γ * (lHat a - lHat b) := mul_nonneg hγ_pos.le (sub_nonneg.mpr (hb a))
      have hKb_nn : 0 ≤ (K : Real) * lHat b := mul_nonneg hKpos.le (hl_nn b)
      have hKb0 : (K : Real) * lHat b = 0 := by dsimp [den] at h0; linarith
      exact ((mul_eq_zero.mp hKb0).resolve_left hKpos.ne').symm
    · simp only [h0, ↓reduceIte]
      exact div_mul_cancel₀ _ h0
  -- Hence `∑_a p(a) lHat(a) ≤ (1 + (K - 1) / γ) * lHat b`, so `(1 + 1/γ) * ∑ p lHat ≤ (1 + 2 K / γ) * lHat b`.
  have hsum_lhat :
      (1 + 1 / γ) * Finset.univ.sum (fun a => p.val a * lHat a) ≤
        (1 + 2 * (K : Real) / γ) * lHat b := by
    have hdecomp :
        Finset.univ.sum (fun a => p.val a * lHat a) =
          lHat b + (Finset.univ.erase b).sum (fun a => p.val a * (lHat a - lHat b)) := by
      have h1 :
          Finset.univ.sum (fun a => p.val a * lHat a) =
            Finset.univ.sum (fun a => p.val a * lHat b) +
              Finset.univ.sum (fun a => p.val a * (lHat a - lHat b)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, ← Finset.sum_mul, p.sum_one, one_mul,
        ← Finset.add_sum_erase _ (fun a => p.val a * (lHat a - lHat b)) (Finset.mem_univ b)]
      simp
    have hgap_le : ∀ a ∈ Finset.univ.erase b,
        p.val a * (lHat a - lHat b) ≤ lHat b / γ := by
      intro a ha
      have hne : a ≠ b := (Finset.mem_erase.mp ha).1
      have hid := hprod_eq a hne
      have hKb_nn : 0 ≤ p.val a * ((K : Real) * lHat b) :=
        mul_nonneg (p.nonneg a) (mul_nonneg hKpos.le (hl_nn b))
      have hγ_le : γ * (p.val a * (lHat a - lHat b)) ≤ lHat b := by nlinarith
      rwa [le_div_iff₀ hγ_pos, mul_comm]
    have hcard : (Finset.univ.erase b).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    have herase_le :
        (Finset.univ.erase b).sum (fun a => p.val a * (lHat a - lHat b)) ≤
          (((K : Real) - 1) / γ) * lHat b := by
      calc
        _ ≤ (Finset.univ.erase b).sum (fun _ => lHat b / γ) := Finset.sum_le_sum hgap_le
        _ = ((K - 1 : Nat) : Real) * (lHat b / γ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = (((K : Real) - 1) / γ) * lHat b := by rw [Nat.cast_sub hK]; ring
    have hsum1 : Finset.univ.sum (fun a => p.val a * lHat a) ≤
        (1 + ((K : Real) - 1) / γ) * lHat b := by
      rw [hdecomp]; linarith
    have hcoeff_le : (1 + 1 / γ) * (1 + ((K : Real) - 1) / γ) ≤ 1 + 2 * (K : Real) / γ := by
      have hdiff :
          (1 + 2 * (K : Real) / γ) - (1 + 1 / γ) * (1 + ((K : Real) - 1) / γ) =
            ((K : Real) * γ - ((K : Real) - 1)) / γ ^ 2 := by
        field_simp [hγ_pos.ne']
        ring
      have hnum : 0 ≤ (K : Real) * γ - ((K : Real) - 1) := by nlinarith
      have hnn : 0 ≤ ((K : Real) * γ - ((K : Real) - 1)) / γ ^ 2 :=
        div_nonneg hnum (sq_nonneg γ)
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hsum1 (by positivity : 0 ≤ 1 + 1 / γ)
    have hm2 := mul_le_mul_of_nonneg_right hcoeff_le (hl_nn b)
    linarith
  -- Step 3: Bound `(1 + 2 K / γ) * lHat b - lStar aStar` using `p(aStar) * triDisc_{aStar}`.
  have htd_single :
      p.val aStar * triDisc (lHat aStar) (lStar aStar) ≤
        Finset.univ.sum (fun a => p.val a * triDisc (lHat a) (lStar a)) :=
    Finset.single_le_sum
      (fun a _ => mul_nonneg (p.nonneg a) (triDisc_nonneg_and_mul (hl_nn a) (hs_nn a)).1)
      (Finset.mem_univ aStar)
  have hreg_eq :
      Finset.univ.sum (fun a => p.val a * (lStar a - lStar aStar)) =
        Finset.univ.sum (fun a => p.val a * lStar a) - lStar aStar := by
    have h1 :
        Finset.univ.sum (fun a => p.val a * (lStar a - lStar aStar)) =
          Finset.univ.sum (fun a => p.val a * lStar a) -
            Finset.univ.sum (fun a => p.val a * lStar aStar) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, ← Finset.sum_mul, p.sum_one, one_mul]
  suffices hstep3 :
      (1 + 2 * (K : Real) / γ) * lHat b - lStar aStar ≤
        (4 * (K : Real) / γ) * lStar aStar +
          8 * γ * (p.val aStar * triDisc (lHat aStar) (lStar aStar)) by
    have htd_mul := mul_le_mul_of_nonneg_left htd_single (by positivity : 0 ≤ 8 * γ)
    linarith [hreg_eq, hstep1, hsum_lhat, hstep3, htd_mul]
  -- Prove `hstep3`: split on `(1 + 2 K / γ) * lHat b - lStar aStar ≤ (4 K / γ) * lStar aStar`!
  by_cases hsmall :
      (1 + 2 * (K : Real) / γ) * lHat b - lStar aStar ≤ (4 * (K : Real) / γ) * lStar aStar
  · have htd_nn : 0 ≤ 8 * γ * (p.val aStar * triDisc (lHat aStar) (lStar aStar)) :=
      mul_nonneg (by positivity)
        (mul_nonneg (p.nonneg aStar) (triDisc_nonneg_and_mul (hl_nn aStar) (hs_nn aStar)).1)
    linarith
  · have hlarge : (4 * (K : Real) / γ) * lStar aStar <
        (1 + 2 * (K : Real) / γ) * lHat b - lStar aStar := lt_of_not_ge hsmall
    -- Here `d := lHat b - lStar aStar > 0` AND `(2 K / γ) * lStar aStar < 2 * d` (`K * v < γ * d`)!
    set v := lStar aStar
    set b0 := lHat b
    set d := b0 - v
    set g := lHat aStar - b0
    have hg_nn : 0 ≤ g := sub_nonneg.mpr (hb aStar)
    have hv_nn : 0 ≤ v := hs_nn aStar
    have h2K_le1 : 2 * (K : Real) / γ ≤ 1 := (div_le_one hγ_pos).mpr hγ
    have hlhs_le_2d : (1 + 2 * (K : Real) / γ) * b0 - v - (4 * (K : Real) / γ) * v ≤ 2 * d := by
      have heq_d :
          (1 + 2 * (K : Real) / γ) * b0 - v - (4 * (K : Real) / γ) * v =
            (1 + 2 * (K : Real) / γ) * d - (2 * (K : Real) / γ) * v := by
        dsimp [d]; ring
      rw [heq_d]
      have hd_pos_aux : 0 < (1 + 2 * (K : Real) / γ) * d := by
        have hkv_nn : 0 ≤ (2 * (K : Real) / γ) * v := mul_nonneg (by positivity) hv_nn
        linarith
      have hd_pos : 0 < d := pos_of_mul_pos_right hd_pos_aux (by positivity)
      have hkv_nn : 0 ≤ (2 * (K : Real) / γ) * v := mul_nonneg (by positivity) hv_nn
      nlinarith
    have hd_pos : 0 < d := by linarith
    have hb0_pos : 0 < b0 := by dsimp [d] at hd_pos; linarith
    have hKv_lt : (K : Real) * v < γ * d := by
      have h1 : (2 * (K : Real) / γ) * v < 2 * d := by
        have heq_d :
            (1 + 2 * (K : Real) / γ) * b0 - v - (4 * (K : Real) / γ) * v =
              (1 + 2 * (K : Real) / γ) * d - (2 * (K : Real) / γ) * v := by
          dsimp [d]; ring
        nlinarith [hlarge, heq_d, h2K_le1, hd_pos]
      have h2 := mul_lt_mul_of_pos_left h1 hγ_pos
      have hsimp : γ * ((2 * (K : Real) / γ) * v) = 2 * ((K : Real) * v) := by
        field_simp [hγ_pos.ne']
      linarith
    -- Also `p(aStar) * (K * b0 + γ * g) ≥ b0` in BOTH `aStar = b` (`p(b) ≥ 1 / K`) and `aStar ≠ b` (`= b0`)!
    have hp_den_ge : b0 ≤ p.val aStar * ((K : Real) * b0 + γ * g) := by
      by_cases hab : aStar = b
      · subst hab
        have hg0 : g = 0 := sub_self _
        rw [hg0, mul_zero, add_zero]
        -- Show `p.val aStar ≥ 1 / K` directly for `fastCBVal`.
        have hpb_ge : 1 / (K : Real) ≤ p.val aStar := by
          change 1 / (K : Real) ≤ fastCBVal lHat aStar γ aStar
          unfold fastCBVal
          simp only [↓reduceIte]
          have hcard : (Finset.univ.erase aStar).card = K - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ, Fintype.card_fin]
          have hterm_le : ∀ c ∈ Finset.univ.erase aStar,
              (let den := (K : Real) * lHat aStar + γ * (lHat c - lHat aStar)
               if den = 0 then 1 / (K : Real) else lHat aStar / den) ≤ 1 / (K : Real) := by
            intro c _
            dsimp only
            split_ifs with h0
            · exact le_rfl
            · have hgapc : 0 ≤ γ * (lHat c - lHat aStar) :=
                mul_nonneg hγ_pos.le (sub_nonneg.mpr (hb c))
              have hden_pos : 0 < (K : Real) * lHat aStar + γ * (lHat c - lHat aStar) :=
                lt_of_le_of_ne (add_nonneg (mul_nonneg hKpos.le (hl_nn aStar)) hgapc) (Ne.symm h0)
              rw [div_le_div_iff₀ hden_pos hKpos]
              nlinarith
          have hsum_le :
              (Finset.univ.erase aStar).sum (fun c =>
                let den := (K : Real) * lHat aStar + γ * (lHat c - lHat aStar)
                if den = 0 then 1 / (K : Real) else lHat aStar / den) ≤
              ((K : Real) - 1) * (1 / (K : Real)) := by
            calc
              _ ≤ (Finset.univ.erase aStar).sum (fun _ => 1 / (K : Real)) :=
                    Finset.sum_le_sum hterm_le
              _ = ((K - 1 : Nat) : Real) * (1 / (K : Real)) := by
                    rw [Finset.sum_const, hcard, nsmul_eq_mul]
              _ = ((K : Real) - 1) * (1 / (K : Real)) := by rw [Nat.cast_sub hK, Nat.cast_one]
          have hident : 1 - ((K : Real) - 1) * (1 / (K : Real)) = 1 / (K : Real) := by
            field_simp [hKpos.ne']; ring
          linarith
        have hm := mul_le_mul_of_nonneg_right hpb_ge (mul_nonneg hKpos.le hb0_pos.le)
        have hcancel : (1 / (K : Real)) * ((K : Real) * b0) = b0 := by
          field_simp [hKpos.ne']
        linarith
      · exact (hprod_eq aStar hab).ge
    -- Now combine `K * b0 + γ * g = K * v + K * d + γ * g ≤ 2 * γ * (d + g)` with
    -- `2 * b0 * (d + g) = 2 * (v + d) * (d + g) ≥ d * (2 * v + d + g)`!
    have hden_pos : 0 < (K : Real) * b0 + γ * g := by nlinarith
    have hden_le : (K : Real) * b0 + γ * g ≤ 2 * γ * (d + g) := by
      have hb0_eq : b0 = v + d := by dsimp [d]; ring
      rw [hb0_eq]
      nlinarith [hKv_lt, hγ, hd_pos, hg_nn]
    have hsum_uv_pos : 0 < lHat aStar + lStar aStar := by
      have heq_uv : lHat aStar + lStar aStar = 2 * v + d + g := by dsimp [v, b0, d, g]; ring
      nlinarith
    have htd_eq : triDisc (lHat aStar) (lStar aStar) = (d + g) ^ 2 / (2 * v + d + g) := by
      unfold triDisc
      simp only [hsum_uv_pos.ne', ↓reduceIte]
      congr 1 <;> (dsimp [v, b0, d, g]; ring)
    have hnum_ge : d * (2 * v + d + g) * (d + g) ≤ 2 * b0 * (d + g) ^ 2 := by
      have hb0_eq : b0 = v + d := by dsimp [d]; ring
      have hdiff :
          2 * (v + d) * (d + g) ^ 2 - d * (2 * v + d + g) * (d + g) =
            (d + g) * (2 * v * g + d ^ 2 + d * g) := by ring
      have hpos_prod : 0 ≤ (d + g) * (2 * v * g + d ^ 2 + d * g) := by positivity
      rw [hb0_eq]
      linarith
    -- Show `2 * d ≤ 8 * γ * (p(aStar) * triDisc(lHat aStar, lStar aStar))`.
    have h2d_le : 2 * d ≤ 8 * γ * (p.val aStar * triDisc (lHat aStar) (lStar aStar)) := by
      rw [htd_eq]
      have h2vdg_pos : 0 < 2 * v + d + g := by linarith
      have hdg_pos : 0 < d + g := by linarith
      have hp_ge : b0 / (2 * γ * (d + g)) ≤ p.val aStar := by
        have h1 : b0 ≤ p.val aStar * (2 * γ * (d + g)) :=
          le_trans hp_den_ge (mul_le_mul_of_nonneg_left hden_le (p.nonneg aStar))
        rwa [div_le_iff₀ (by positivity)]
      have hprod1 :
          8 * γ * ((b0 / (2 * γ * (d + g))) * ((d + g) ^ 2 / (2 * v + d + g))) ≤
            8 * γ * (p.val aStar * ((d + g) ^ 2 / (2 * v + d + g))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp_ge (div_nonneg (sq_nonneg _) h2vdg_pos.le))
          (by positivity)
      have hprod2 :
          2 * d ≤ 8 * γ * ((b0 / (2 * γ * (d + g))) * ((d + g) ^ 2 / (2 * v + d + g))) := by
        have hsimp :
            8 * γ * ((b0 / (2 * γ * (d + g))) * ((d + g) ^ 2 / (2 * v + d + g))) =
              (4 * b0 * (d + g) ^ 2) / ((d + g) * (2 * v + d + g)) := by
          field_simp [hγ_pos.ne', hdg_pos.ne', h2vdg_pos.ne']
          ring
        rw [hsimp, le_div_iff₀ (mul_pos hdg_pos h2vdg_pos)]
        have hlhs_eq : 2 * d * ((d + g) * (2 * v + d + g)) = 2 * (d * (2 * v + d + g) * (d + g)) := by
          ring
        have hrhs_eq : 4 * b0 * (d + g) ^ 2 = 2 * (2 * b0 * (d + g) ^ 2) := by ring
        linarith [hnum_ge, hlhs_eq, hrhs_eq]
      linarith
    linarith [hlhs_le_2d, h2d_le]

/-- **`Foster–Krishnamurthy '21` (`FastCB`) Cumulative First-Order Small-Loss Regret Theorem
(`foster_krishnamurthy21_fastcb_small_loss_regret`):**
across `T` adversarial rounds with online Bernoulli-`KL` loss predictions `lHat t : Fin K → (0, 1)`,
true losses `lStar t : Fin K → [0, 1]`, comparator total loss
`LStar ≥ ∑_t lStar t (aStar t)` (`LStar ≥ 0`), and online `KL` regression bound
`RegKL ≥ ∑_t ∑_a p_t(a) bernKL(lStar t a, lHat t a)` (`RegKL > 0`), setting
`γ = 2 * K + √(K * LStar / (9 * RegKL))` (`≥ 2 * K`) yields cumulative first-order regret
**`Reg_CB(T) ≤ 18 * √(K * LStar * RegKL) + 36 * K * RegKL`**
(`= O(√(K L* Reg_KL(T)) + K Reg_KL(T))`)! -/
theorem foster_krishnamurthy21_fastcb_small_loss_regret {K T : Nat} (hK : 1 ≤ K)
    (lHat lStar : Fin T → Fin K → Real)
    (b aStar : Fin T → Fin K)
    (hl0 : ∀ t a, 0 < lHat t a) (hl1 : ∀ t a, lHat t a < 1)
    (hs0 : ∀ t a, 0 ≤ lStar t a) (hs1 : ∀ t a, lStar t a ≤ 1)
    (hb : ∀ t a, lHat t (b t) ≤ lHat t a)
    {LStar RegKL : Real} (hL : 0 ≤ LStar) (hR : 0 < RegKL)
    (hL_sum : Finset.univ.sum (fun t => lStar t (aStar t)) ≤ LStar) :
    let γ := 2 * (K : Real) + Real.sqrt ((K : Real) * LStar / (9 * RegKL))
    let p := fun t => fastCBDist hK (lHat t) (b t) (γ := γ)
      (by
        have : (0 : Real) ≤ (K : Real) := Nat.cast_nonneg K
        have : 0 ≤ Real.sqrt ((K : Real) * LStar / (9 * RegKL)) := Real.sqrt_nonneg _
        dsimp only [γ]
        linarith)
      (fun a => (hl0 t a).le) (hb t)
    Finset.univ.sum (fun t =>
      Finset.univ.sum (fun a => (p t).val a * bernKL (lStar t a) (lHat t a))) ≤ RegKL →
    Finset.univ.sum (fun t =>
      Finset.univ.sum (fun a => (p t).val a * (lStar t a - lStar t (aStar t)))) ≤
      18 * Real.sqrt ((K : Real) * LStar * RegKL) + 36 * (K : Real) * RegKL := by
  intro γ p hKL_le
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hγ_ge : 2 * (K : Real) ≤ γ := by
    dsimp [γ]; linarith [Real.sqrt_nonneg ((K : Real) * LStar / (9 * RegKL))]
  have hγ_pos : 0 < γ := by linarith
  have hround : ∀ t : Fin T,
      Finset.univ.sum (fun a => (p t).val a * (lStar t a - lStar t (aStar t))) ≤
        (4 * (K : Real) / γ) * lStar t (aStar t) +
          18 * γ * Finset.univ.sum (fun a => (p t).val a * bernKL (lStar t a) (lHat t a)) := by
    intro t
    have h1 := foster_krishnamurthy21_fastcb_per_round_bound hK (lHat t) (lStar t)
      (b t) (aStar t) hγ_ge (fun a => (hl0 t a).le) (hs0 t) (hb t)
    dsimp only at h1
    have h1' :
        Finset.univ.sum (fun a => (p t).val a * (lStar t a - lStar t (aStar t))) -
          9 * γ * Finset.univ.sum (fun a => (p t).val a * triDisc (lHat t a) (lStar t a)) ≤
        (4 * (K : Real) / γ) * lStar t (aStar t) := by
      have hval_eq : ∀ (h0 : 0 ≤ γ) (a : Fin K),
          (fastCBDist hK (lHat t) (b t) h0 (fun a => (hl0 t a).le) (hb t)).val a = (p t).val a :=
        fun _ _ => by dsimp only [p, fastCBDist]
      simp_rw [hval_eq] at h1
      exact h1
    have htd_kl :
        Finset.univ.sum (fun a => (p t).val a * triDisc (lHat t a) (lStar t a)) ≤
          2 * Finset.univ.sum (fun a => (p t).val a * bernKL (lStar t a) (lHat t a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have htk := triDisc_le_two_bernKL (hs0 t a) (hs1 t a) (hl0 t a) (hl1 t a)
      have hm := mul_le_mul_of_nonneg_left htk ((p t).nonneg a)
      linarith
    have hmul_td := mul_le_mul_of_nonneg_left htd_kl (by positivity : 0 ≤ 9 * γ)
    linarith [h1', hmul_td]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hround t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hL_term :
      (4 * (K : Real) / γ) * Finset.univ.sum (fun t => lStar t (aStar t)) ≤
        (4 * (K : Real) / γ) * LStar :=
    mul_le_mul_of_nonneg_left hL_sum (by positivity)
  have hR_term :
      18 * γ * Finset.univ.sum (fun t =>
        Finset.univ.sum (fun a => (p t).val a * bernKL (lStar t a) (lHat t a))) ≤
      18 * γ * RegKL :=
    mul_le_mul_of_nonneg_left hKL_le (by positivity)
  set S := Real.sqrt ((K : Real) * LStar / (9 * RegKL))
  have hS_mul : 18 * S * RegKL = 6 * Real.sqrt ((K : Real) * LStar * RegKL) := by
    dsimp [S]
    have h9 : (9 : Real) * RegKL = (3 : Real) ^ 2 * RegKL := by ring
    have hR_sqrt : RegKL = Real.sqrt (RegKL ^ 2) := (Real.sqrt_sq hR.le).symm
    have hsq :
        Real.sqrt ((K : Real) * LStar / (9 * RegKL)) * RegKL =
          (1 / 3) * Real.sqrt ((K : Real) * LStar * RegKL) := by
      calc
        Real.sqrt ((K : Real) * LStar / (9 * RegKL)) * RegKL
            = Real.sqrt ((K : Real) * LStar / (9 * RegKL)) * Real.sqrt (RegKL ^ 2) := by
              rw [← hR_sqrt]
        _ = Real.sqrt (((K : Real) * LStar / (9 * RegKL)) * RegKL ^ 2) := by
              rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hKpos.le hL) (by positivity))]
        _ = Real.sqrt ((1 / 9 : Real) * ((K : Real) * LStar * RegKL)) := by
              congr 1; field_simp [hR.ne']
        _ = Real.sqrt (1 / 9 : Real) * Real.sqrt ((K : Real) * LStar * RegKL) :=
              Real.sqrt_mul (by norm_num) _
        _ = (1 / 3) * Real.sqrt ((K : Real) * LStar * RegKL) := by
              have h13 : Real.sqrt (1 / 9 : Real) = 1 / 3 := by
                rw [show (1 / 9 : Real) = (1 / 3 : Real) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [h13]
    linarith
  have hL_bound : (4 * (K : Real) / γ) * LStar ≤ 12 * Real.sqrt ((K : Real) * LStar * RegKL) := by
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · simp
    · have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos (mul_pos hKpos hL_pos) (by positivity))
      have hS_le_γ : S ≤ γ := by dsimp [γ, S]; linarith
      have hdiv : 4 * (K : Real) / γ ≤ 4 * (K : Real) / S :=
        div_le_div_of_nonneg_left (by positivity) hS_pos hS_le_γ
      have hmul := mul_le_mul_of_nonneg_right hdiv hL_pos.le
      have heq : (4 * (K : Real) / S) * LStar = 12 * Real.sqrt ((K : Real) * LStar * RegKL) := by
        have hS_sq : S ^ 2 = (K : Real) * LStar / (9 * RegKL) :=
          Real.sq_sqrt (div_nonneg (mul_nonneg hKpos.le hL_pos.le) (by positivity))
        have hKL_eq : (K : Real) * LStar = 9 * RegKL * S ^ 2 := by
          rw [hS_sq]; field_simp [hR.ne']
        have hrew : (4 * (K : Real) / S) * LStar = 4 * ((K : Real) * LStar) / S := by ring
        calc
          (4 * (K : Real) / S) * LStar = 4 * ((K : Real) * LStar) / S := hrew
          _ = 4 * (9 * RegKL * S ^ 2) / S := by rw [hKL_eq]
          _ = 2 * (18 * S * RegKL) := by field_simp [hS_pos.ne']; ring
          _ = 12 * Real.sqrt ((K : Real) * LStar * RegKL) := by rw [hS_mul]; ring
      linarith
  have hR_expand : 18 * γ * RegKL = 36 * (K : Real) * RegKL + 18 * S * RegKL := by
    dsimp [γ, S]; ring
  linarith [hsum, hL_term, hR_term, hL_bound, hR_expand, hS_mul]

end PNP.InverseGapWeightingSquareCBCore
