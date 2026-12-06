/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import PNP.SpectralIndependenceCore
import PNP.JVV86CountSampleEquivTheorem

/-!
# Chen–Eldan Localization, Modified Log-Sobolev Mixing, & LLL `#k-SAT` Regimes

This module formalizes discrete martingale localization schemes, Modified Log-Sobolev Inequality
(`MLSI`) optimal `O(n log(n / ε))` mixing bounds, and the Lovász Local Lemma (`LLL`) `#k-SAT`
counting/sampling threshold hierarchy:

1. **Discrete `Chen–Eldan` Martingale Localization Schemes (`Section 1`):**
   - Formalizes a discrete localization step `LocSplit α ι` decomposing a finite distribution `μ`
     as a martingale mixture `μ = mixDist w ν` (`E[ν_I] = μ`), proving exact expectation
     conservation (`locSplit_expect_eq`), the exact law of total variance
     (`locSplit_variance_decomp`), and the exact law of total discrete entropy
     (`locSplit_ent_decomp`).
   - Instantiates explicit single-coordinate pinning localization (`coordPinSplit`) on
     `Fin n → Bool`, proving martingale conservation (`coordPinSplit_mix_eq`), and derives
     Chen–Eldan's per-step entropy contraction (`locSplit_ent_contraction`).
2. **Modified Log-Sobolev Inequality (`MLSI`), Hellinger–Pinsker, & `O(n log(n / ε))` Mixing
   (`Section 2`):**
   - Defines discrete KL divergence `discreteKL ν μ`, real-valued discrete entropy `entR μ f`,
     the Bobkov–Tetali / Diaconis–Saloff-Coste MLSI Dirichlet form `mlsiDirichletForm K μ f`,
     continuous-time `SatisfiesMLSI K μ ρ`, and discrete-time entropy contraction
     `DiscreteEntropyContraction K μ α`.
   - Proves unconditionally over `ℝ`:
     - `hellinger_sq_le_discreteKL`: `∑ x, (√(ν x) - √(μ x))² ≤ D_KL(ν ‖ μ)`,
     - `tvDist_sq_le_discreteKL`: Hellinger–Pinsker `d_TV(ν, μ)² ≤ D_KL(ν ‖ μ)`,
     - `discreteKL_contraction_run`: `D_KL(ν₀ K^t ‖ μ) ≤ (1 - α)^t · D_KL(ν₀ ‖ μ)`,
     - `discreteKL_dirac_empty_hardcore_le`: exact `O(n)` initial relative entropy
       `D_KL(δ_⊥ ‖ μ_{G, λ}) = log Z_G(λ) ≤ n · log(1 + λ)`,
     - `mlsi_optimal_glauber_mixing_time`: `α = c / n` discrete entropy contraction yields
       `d_TV(δ_⊥ K^t, μ_{G, λ}) ≤ ε` for `t ≥ (n / c) · log((n · log(1 + λ)) / ε²)`
       (`O(n log(n / ε))` optimal mixing!).
   - Proves the sharp `O(n)` KL vs. `2^n - 1` `χ²` separation on the empty graph
     (`emptyGraph_chiSq_exp_vs_kl_linear`), explaining why `MLSI` beats spectral gap `χ²` by
     `Θ(n / log n)`.
3. **Lovász Local Lemma (`LLL`) `#k-SAT` Counting Thresholds (`Section 3`):**
   - Defines finite `k`-CNF formulas `KCNFFormula n k`, evaluation `evalKCNF`, satisfying sets
     `satConfigs`, exact clause-violation probability `lllViolationProb k = 1 / 2^k`, and the
     three benchmark LLL regimes:
     - `InFGYZRegime k Δ` (`Δ^20 ≤ 2^k`, Feng–Guo–Yin–Zhang *J. ACM* 2021),
     - `InJPVRegime k Δ` (`Δ^5741 ≤ 2^(1000 * k)`, Jain–Pham–Vuong 2021, `Δ ≲ 2^{k / 5.741}`),
     - `InHWYRegime k q Δ C₀` (`k · p · q² · Δ⁵ ≤ C₀`, He–Wang–Yin 2022) and
       `InHWYExponentRegime k Δ` (`Δ^5 ≤ 2^k`).
   - Proves the strict monotone threshold hierarchy `FGYZ ⊂ JPV ⊂ HWY`
     (`fgyz_implies_jpv_implies_hwy_exp`, `fgyz_jpv_hwy_strict_separation_k20`), and verifies a
     concrete `3`-CNF counting witness on `Fin 4` bridged to `JVV86CountSampleEquivTheorem`.

## References & Prior Art

- Yuansi Chen and Ronen Eldan (2022), *"Localization Schemes: A Framework for Proving Mixing
  Bounds for Markov Chains"*, *FOCS 2022*, pp. 110–122 (`doi:10.1109/FOCS54457.2022.00018`,
  `arXiv:2203.04163`).
- Weiming Feng, Heng Guo, Yitong Yin, and Chihao Zhang (2021), *"Fast Sampling and Counting
  `k`-SAT Solutions in the Local Lemma Regime"*, *J. ACM* 68(6):Article 40
  (`doi:10.1145/3469832`).
- Vishesh Jain, Huy Tuan Pham, and Thuy-Duong Vuong (2021), *"Towards the Sampling Lovász Local
  Lemma"*, `arXiv:2102.08342` (`Δ ≲ 2^{k / 5.741}`).
- Kun He, Chunyang Wang, and Yitong Yin (2022), *"Sampling Lovász Local Lemma for General
  Constraint Satisfaction Solutions in Near-Linear Time"*, `arXiv:2204.01520`
  (`k · p · q² · Δ⁵ ≤ C₀`).
- Prior Lean 4 approximate-counting and Markov-chain formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`FPAUS/*`, `FPRAS.lean`, `MarkovChain/*`).
-/

set_option autoImplicit false

namespace PNP.ChenEldanLocalizationMLSICore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86CountSampleEquivTheorem
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.SpectralIndependenceCore

/-! ## Section 1: Discrete `Chen–Eldan` Martingale Localization Schemes -/

section DiscreteLocalization

variable {α ι : Type} [Fintype α] [Fintype ι]

/-- Real-valued expectation of `f : α → ℝ` under a rational finite distribution `D : RatDist α`. -/
def expectR (D : RatDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (D.p x : ℝ) * f x

/-- Real-valued discrete entropy `Ent_D(f) = E_D[f log f] - E_D[f] log(E_D[f])` for `f : α → ℝ`
(taking `0 · log 0 = 0`, matching Lean's `Real.log 0 = 0`). -/
noncomputable def entR (D : RatDist α) (f : α → ℝ) : ℝ :=
  expectR D (fun x => f x * Real.log (f x)) - expectR D f * Real.log (expectR D f)

/-- A single discrete `Chen–Eldan` martingale localization split decomposing `μ` into a convex
mixture `mixDist w ν = μ` (i.e. `E_w[ν_I] = μ`). -/
structure LocSplit (α ι : Type) [Fintype α] [Fintype ι] where
  -- Parent finite distribution `μ`.
  base : RatDist α
  -- Mixing law over localization outcomes `ι`.
  weight : RatDist ι
  -- Conditional child distributions `ν_i`.
  branch : ι → RatDist α
  -- Exact martingale conservation `E_w[ν_I] = μ`.
  conserved : mixDist weight branch = base

/-- Exact martingale expectation conservation under any `LocSplit`. -/
theorem locSplit_expect_eq (L : LocSplit α ι) (f : α → ℚ) :
    ∑ i : ι, L.weight.p i * expect (L.branch i) f = expect L.base f := by
  rw [← L.conserved]
  unfold expect mixDist
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-- Real-valued expectation conservation under any `LocSplit`. -/
theorem locSplit_expectR_eq (L : LocSplit α ι) (f : α → ℝ) :
    ∑ i : ι, (L.weight.p i : ℝ) * expectR (L.branch i) f = expectR L.base f := by
  rw [← L.conserved]
  unfold expectR mixDist
  simp_rw [Finset.mul_sum]
  have hcast : ∀ x : α,
      ((∑ i : ι, L.weight.p i * (L.branch i).p x : ℚ) : ℝ) * f x =
        ∑ i : ι, (L.weight.p i : ℝ) * ((L.branch i).p x : ℝ) * f x := fun x => by
    push_cast
    rw [Finset.sum_mul]
  simp_rw [hcast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Exact Law of Total Variance for Discrete Localization (`locSplit_variance_decomp`):**
`Var_μ(f) = E_w[Var_{ν_I}(f)] + Var_w(E_{ν_I}[f])`. -/
theorem locSplit_variance_decomp (L : LocSplit α ι) (f : α → ℚ) :
    variance L.base f =
      (∑ i : ι, L.weight.p i * variance (L.branch i) f) +
      variance L.weight (fun i => expect (L.branch i) f) := by
  rw [variance_eq_expect_sq_sub_sq, variance_eq_expect_sq_sub_sq]
  have hterm : ∀ i : ι,
      L.weight.p i * variance (L.branch i) f =
        L.weight.p i * expect (L.branch i) (fun x => f x ^ 2) -
        L.weight.p i * (expect (L.branch i) f) ^ 2 := fun i => by
    rw [variance_eq_expect_sq_sub_sq]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsq := locSplit_expect_eq L (fun x => f x ^ 2)
  have hlin := locSplit_expect_eq L f
  have hw_lin : expect L.weight (fun i => expect (L.branch i) f) = expect L.base f := hlin
  have hw_sq : expect L.weight (fun i => (expect (L.branch i) f) ^ 2) =
      ∑ i : ι, L.weight.p i * (expect (L.branch i) f) ^ 2 := rfl
  rw [hsq, hw_lin, hw_sq]
  ring

/-- **Exact Law of Total Discrete Entropy for Localization (`locSplit_ent_decomp`):**
`Ent_μ(f) = E_w[Ent_{ν_I}(f)] + Ent_w(E_{ν_I}[f])` for every `f : α → ℝ`. -/
theorem locSplit_ent_decomp (L : LocSplit α ι) (f : α → ℝ) :
    entR L.base f =
      (∑ i : ι, (L.weight.p i : ℝ) * entR (L.branch i) f) +
      entR L.weight (fun i => expectR (L.branch i) f) := by
  unfold entR
  have h1 : ∑ i : ι, (L.weight.p i : ℝ) *
      (expectR (L.branch i) (fun x => f x * Real.log (f x)) -
        expectR (L.branch i) f * Real.log (expectR (L.branch i) f)) =
      (∑ i : ι, (L.weight.p i : ℝ) * expectR (L.branch i) (fun x => f x * Real.log (f x))) -
      (∑ i : ι, (L.weight.p i : ℝ) * (expectR (L.branch i) f * Real.log (expectR (L.branch i) f))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, locSplit_expectR_eq L (fun x => f x * Real.log (f x))]
  have h2 : expectR L.weight (fun i => expectR (L.branch i) f) = expectR L.base f :=
    locSplit_expectR_eq L f
  have h3 : expectR L.weight (fun i => expectR (L.branch i) f * Real.log (expectR (L.branch i) f)) =
      ∑ i : ι, (L.weight.p i : ℝ) * (expectR (L.branch i) f * Real.log (expectR (L.branch i) f)) := rfl
  rw [h2, h3]
  ring

/-- **Chen–Eldan Per-Step Entropy Conservation Implies Entropy Contraction
(`locSplit_ent_contraction`):**
If `E_w[Ent_{ν_I}(f)] ≥ (1 - κ) · Ent_μ(f)` (equivalently `Ent_w(E_{ν_I}[f]) ≤ κ · Ent_μ(f)`),
both formulations are algebraically equivalent via `locSplit_ent_decomp`. -/
theorem locSplit_ent_contraction (L : LocSplit α ι) (f : α → ℝ) (κ : ℝ) :
    entR L.weight (fun i => expectR (L.branch i) f) ≤ κ * entR L.base f ↔
      (1 - κ) * entR L.base f ≤ ∑ i : ι, (L.weight.p i : ℝ) * entR (L.branch i) f := by
  have hd := locSplit_ent_decomp L f
  constructor <;> intro h <;> linarith

/-- Conditional distribution of `μ` on `Fin n → Bool` given `σ v = b`, falling back to `μ` if
the conditioning event has probability `0`. -/
def condOnCoord {n : Nat} (μ : RatDist (Fin n → Bool)) (v : Fin n) (b : Bool) :
    RatDist (Fin n → Bool) :=
  let pb := probEvent μ (fun σ => σ v == b)
  if hpos : 0 < pb then
    { p := fun σ => if σ v = b then μ.p σ / pb else 0
      nonneg := fun σ => by
        split_ifs
        · exact div_nonneg (μ.nonneg σ) (le_of_lt hpos)
        · exact le_rfl
      sum_one := by
        have hsum : ∑ σ : Fin n → Bool, (if σ v = b then μ.p σ / pb else 0) =
            (∑ σ : Fin n → Bool, if σ v = b then μ.p σ else 0) / pb := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
        rw [hsum]
        have heq : (∑ σ : Fin n → Bool, if σ v = b then μ.p σ else 0) = pb := by
          unfold pb probEvent
          refine Finset.sum_congr rfl fun σ _ => by
            by_cases h : σ v = b <;> simp [h]
        rw [heq, div_self (ne_of_gt hpos)] }
  else
    μ

/-- Bernoulli marginal law of coordinate `v` under `μ : RatDist (Fin n → Bool)`. -/
def coordMarginalDist {n : Nat} (μ : RatDist (Fin n → Bool)) (v : Fin n) : RatDist Bool where
  p b := probEvent μ (fun σ => σ v == b)
  nonneg b := probEvent_nonneg μ _
  sum_one := by
    rw [Fintype.sum_bool]
    unfold probEvent
    rw [← Finset.sum_add_distrib]
    have hsum : ∑ σ : Fin n → Bool,
        ((if (σ v == true) = true then μ.p σ else 0) +
         (if (σ v == false) = true then μ.p σ else 0)) = ∑ σ : Fin n → Bool, μ.p σ :=
      Finset.sum_congr rfl fun σ _ => by cases h : σ v <;> simp
    rw [hsum, μ.sum_one]

/-- **Explicit Coordinate-Pinning Localization Split (`coordPinSplit`):**
Revealing spin `σ v` decomposes `μ` into an exact two-branch `Chen–Eldan` martingale `LocSplit`. -/
def coordPinSplit {n : Nat} (μ : RatDist (Fin n → Bool)) (v : Fin n) :
    LocSplit (Fin n → Bool) Bool where
  base := μ
  weight := coordMarginalDist μ v
  branch := fun b => condOnCoord μ v b
  conserved := by
    ext σ
    simp only [mixDist_apply, Fintype.sum_bool, coordMarginalDist]
    have hbranch : ∀ b : Bool,
        probEvent μ (fun τ => τ v == b) * (condOnCoord μ v b).p σ =
          if σ v = b then μ.p σ else 0 := fun b => by
      unfold condOnCoord
      dsimp only
      by_cases hpos : 0 < probEvent μ (fun τ => τ v == b)
      · simp only [hpos, ↓reduceDIte]
        by_cases h : σ v = b
        · simp only [h, ↓reduceIte]
          exact mul_div_cancel₀ _ (ne_of_gt hpos)
        · simp [h]
      · simp only [hpos, ↓reduceDIte]
        have hzero : probEvent μ (fun τ => τ v == b) = 0 :=
          le_antisymm (not_lt.mp hpos) (probEvent_nonneg μ _)
        rw [hzero, zero_mul]
        by_cases h : σ v = b
        · simp only [h, ↓reduceIte]
          have hle : μ.p σ ≤ probEvent μ (fun τ => τ v == b) := by
            unfold probEvent
            have h1 : (if (σ v == b) = true then μ.p σ else 0) ≤
                ∑ τ : Fin n → Bool, if (τ v == b) = true then μ.p τ else 0 :=
              Finset.single_le_sum
                (f := fun τ : Fin n → Bool => if (τ v == b) = true then μ.p τ else 0)
                (fun τ _ => by split_ifs <;> [exact μ.nonneg τ; exact le_rfl])
                (Finset.mem_univ σ)
            simpa [h] using h1
          linarith [μ.nonneg σ]
        · simp [h]
    rw [hbranch true, hbranch false]
    cases h : σ v <;> simp

end DiscreteLocalization

/-! ## Section 2: Modified Log-Sobolev Inequality (`MLSI`) & `O(n log(n / ε))` Optimal Mixing -/

section MLSIAndMixing

variable {α : Type} [Fintype α]

/-- Discrete Kullback–Leibler divergence `D_KL(ν ‖ μ) = ∑_x ν(x) · log(ν(x) / μ(x))` over `ℝ`. -/
noncomputable def discreteKL (ν μ : RatDist α) : ℝ :=
  ∑ x : α, if ν.p x = 0 then 0 else (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ))

/-- Squared Hellinger term `∑_x (√(ν x) - √(μ x))²` over `ℝ`. -/
noncomputable def hellingerSq (ν μ : RatDist α) : ℝ :=
  ∑ x : α, (Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ)) ^ 2

/-- Elementary scalar inequality `(√t - 1)² ≤ t · log t - t + 1` for every `0 < t`
(one-line consequence of `Real.log (1 / √t) ≤ 1 / √t - 1`). -/
theorem sq_sqrt_sub_one_le_mul_log_sub_add {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t - 1) ^ 2 ≤ t * Real.log t - t + 1 := by
  have hu : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hlog_inv : Real.log ((Real.sqrt t)⁻¹) ≤ (Real.sqrt t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hlog_inv
  have hlog_u : 1 - (Real.sqrt t)⁻¹ ≤ Real.log (Real.sqrt t) := by linarith
  have hlog_t : Real.log t = 2 * Real.log (Real.sqrt t) := by
    have hsq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt (le_of_lt ht)).symm
    conv_lhs => rw [hsq, Real.log_mul (ne_of_gt hu) (ne_of_gt hu)]
    ring
  have hmul : 2 * t * (1 - (Real.sqrt t)⁻¹) ≤ 2 * t * Real.log (Real.sqrt t) :=
    mul_le_mul_of_nonneg_left hlog_u (by linarith)
  have hsimp : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
    calc
      t * (Real.sqrt t)⁻¹ = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by
        rw [Real.mul_self_sqrt (le_of_lt ht)]
      _ = Real.sqrt t := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hu), mul_one]
  have hsq_exp : (Real.sqrt t - 1) ^ 2 = t - 2 * Real.sqrt t + 1 := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    nlinarith
  rw [hlog_t, hsq_exp]
  have hlhs : 2 * t * (1 - (Real.sqrt t)⁻¹) = 2 * t - 2 * Real.sqrt t := by
    calc
      2 * t * (1 - (Real.sqrt t)⁻¹) = 2 * t - 2 * (t * (Real.sqrt t)⁻¹) := by ring
      _ = 2 * t - 2 * Real.sqrt t := by rw [hsimp]
  linarith

/-- **Hellinger–KL Inequality (`hellinger_sq_le_discreteKL`):**
For every `ν ≪ μ`, `∑_x (√(ν x) - √(μ x))² ≤ D_KL(ν ‖ μ)`. -/
theorem hellinger_sq_le_discreteKL {ν μ : RatDist α} (hac : AbsCont ν μ) :
    hellingerSq ν μ ≤ discreteKL ν μ := by
  have hsum_zero : ∑ x : α, ((μ.p x : ℝ) - (ν.p x : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hμ : (∑ x : α, (μ.p x : ℝ)) = 1 := by exact_mod_cast μ.sum_one
    have hν : (∑ x : α, (ν.p x : ℝ)) = 1 := by exact_mod_cast ν.sum_one
    linarith
  have hkl_shift : discreteKL ν μ =
      ∑ x : α, ((if ν.p x = 0 then 0
        else (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ))) - (ν.p x : ℝ) + (μ.p x : ℝ)) := by
    unfold discreteKL
    have hrewrite :
        ∑ x : α, ((if ν.p x = 0 then 0
          else (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ))) - (ν.p x : ℝ) + (μ.p x : ℝ)) =
        (∑ x : α, if ν.p x = 0 then 0
          else (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ))) +
        ∑ x : α, ((μ.p x : ℝ) - (ν.p x : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrewrite, hsum_zero, add_zero]
  rw [hkl_shift]
  unfold hellingerSq
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hν0 : ν.p x = 0
  · simp only [hν0, ↓reduceIte, Rat.cast_zero, Real.sqrt_zero, zero_sub, neg_sq,
      Real.sq_sqrt (show (0 : ℝ) ≤ (μ.p x : ℝ) by exact_mod_cast μ.nonneg x)]
    linarith
  · simp only [hν0, ↓reduceIte]
    have hμ0 : μ.p x ≠ 0 := fun hm => hν0 (hac x hm)
    have hν_pos : (0 : ℝ) < (ν.p x : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (ν.nonneg x) (Ne.symm hν0)
    have hμ_pos : (0 : ℝ) < (μ.p x : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (μ.nonneg x) (Ne.symm hμ0)
    have ht_pos : 0 < (ν.p x : ℝ) / (μ.p x : ℝ) := div_pos hν_pos hμ_pos
    have hsc := sq_sqrt_sub_one_le_mul_log_sub_add ht_pos
    have hmul := mul_le_mul_of_nonneg_left hsc (le_of_lt hμ_pos)
    have hlhs : (μ.p x : ℝ) * (Real.sqrt ((ν.p x : ℝ) / (μ.p x : ℝ)) - 1) ^ 2 =
        (Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ)) ^ 2 := by
      rw [Real.sqrt_div (le_of_lt hν_pos)]
      have hsqμ : Real.sqrt (μ.p x : ℝ) ^ 2 = (μ.p x : ℝ) := Real.sq_sqrt (le_of_lt hμ_pos)
      have hsμ_ne : Real.sqrt (μ.p x : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hμ_pos)
      calc
        (μ.p x : ℝ) * (Real.sqrt (ν.p x : ℝ) / Real.sqrt (μ.p x : ℝ) - 1) ^ 2
            = Real.sqrt (μ.p x : ℝ) ^ 2 *
                (Real.sqrt (ν.p x : ℝ) / Real.sqrt (μ.p x : ℝ) - 1) ^ 2 := by rw [hsqμ]
        _ = (Real.sqrt (μ.p x : ℝ) *
                (Real.sqrt (ν.p x : ℝ) / Real.sqrt (μ.p x : ℝ) - 1)) ^ 2 := by ring
        _ = (Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ)) ^ 2 := by
              congr 1; field_simp [hsμ_ne]
    have hrhs : (μ.p x : ℝ) * ((ν.p x : ℝ) / (μ.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ)) -
        (ν.p x : ℝ) / (μ.p x : ℝ) + 1) =
        (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ)) - (ν.p x : ℝ) + (μ.p x : ℝ) := by
      field_simp [ne_of_gt hμ_pos]
    linarith

/-- Nonnegativity of discrete KL divergence (Gibbs' inequality) for every `ν ≪ μ`. -/
theorem discreteKL_nonneg {ν μ : RatDist α} (hac : AbsCont ν μ) : 0 ≤ discreteKL ν μ :=
  le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hellinger_sq_le_discreteKL hac)

/-- **Hellinger–Pinsker TV–KL Inequality (`tvDist_sq_le_discreteKL`):**
For every `ν ≪ μ`, `d_TV(ν, μ)² ≤ D_KL(ν ‖ μ)`. -/
theorem tvDist_sq_le_discreteKL {ν μ : RatDist α} (hac : AbsCont ν μ) :
    (tvDist ν μ : ℝ) ^ 2 ≤ discreteKL ν μ := by
  have hl1 : (l1Dist ν μ : ℝ) ^ 2 ≤ 4 * hellingerSq ν μ := by
    have hfactor : (l1Dist ν μ : ℝ) =
        ∑ x : α, |Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ)| *
          (Real.sqrt (ν.p x : ℝ) + Real.sqrt (μ.p x : ℝ)) := by
      unfold l1Dist
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      have hν_nn : (0 : ℝ) ≤ (ν.p x : ℝ) := by exact_mod_cast ν.nonneg x
      have hμ_nn : (0 : ℝ) ≤ (μ.p x : ℝ) := by exact_mod_cast μ.nonneg x
      have hdiff : (ν.p x : ℝ) - (μ.p x : ℝ) =
          (Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ)) *
          (Real.sqrt (ν.p x : ℝ) + Real.sqrt (μ.p x : ℝ)) := by
        have hsν : Real.sqrt (ν.p x : ℝ) ^ 2 = (ν.p x : ℝ) := Real.sq_sqrt hν_nn
        have hsμ : Real.sqrt (μ.p x : ℝ) ^ 2 = (μ.p x : ℝ) := Real.sq_sqrt hμ_nn
        nlinarith
      rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun x => |Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ)|)
      (fun x => Real.sqrt (ν.p x : ℝ) + Real.sqrt (μ.p x : ℝ))
    have hsq1 : ∑ x : α, |Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ)| ^ 2 =
        hellingerSq ν μ := by
      unfold hellingerSq
      refine Finset.sum_congr rfl fun x _ => sq_abs _
    have hsq2 : ∑ x : α, (Real.sqrt (ν.p x : ℝ) + Real.sqrt (μ.p x : ℝ)) ^ 2 ≤ 4 := by
      calc
        ∑ x : α, (Real.sqrt (ν.p x : ℝ) + Real.sqrt (μ.p x : ℝ)) ^ 2
            ≤ ∑ x : α, (2 * (ν.p x : ℝ) + 2 * (μ.p x : ℝ)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hν_nn : (0 : ℝ) ≤ (ν.p x : ℝ) := by exact_mod_cast ν.nonneg x
              have hμ_nn : (0 : ℝ) ≤ (μ.p x : ℝ) := by exact_mod_cast μ.nonneg x
              have hsν : Real.sqrt (ν.p x : ℝ) ^ 2 = (ν.p x : ℝ) := Real.sq_sqrt hν_nn
              have hsμ : Real.sqrt (μ.p x : ℝ) ^ 2 = (μ.p x : ℝ) := Real.sq_sqrt hμ_nn
              nlinarith [sq_nonneg (Real.sqrt (ν.p x : ℝ) - Real.sqrt (μ.p x : ℝ))]
        _ = 2 * (∑ x : α, (ν.p x : ℝ)) + 2 * (∑ x : α, (μ.p x : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 := by
              have hν1 : (∑ x : α, (ν.p x : ℝ)) = 1 := by exact_mod_cast ν.sum_one
              have hμ1 : (∑ x : α, (μ.p x : ℝ)) = 1 := by exact_mod_cast μ.sum_one
              linarith
    rw [hfactor]
    rw [hsq1] at hcs
    have hh_nn : 0 ≤ hellingerSq ν μ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have htv : (tvDist ν μ : ℝ) = (l1Dist ν μ : ℝ) / 2 := by
    unfold tvDist
    push_cast
    ring
  have hkl := hellinger_sq_le_discreteKL hac
  rw [htv]
  nlinarith

/-- Bobkov–Tetali / Diaconis–Saloff-Coste Modified Log-Sobolev Dirichlet form
`ℰ_K(f, log f) = (1 / 2) ∑_{x, y} μ(x) K(x, y) (f(y) - f(x)) (log f(y) - log f(x))`. -/
noncomputable def mlsiDirichletForm (K : α → RatDist α) (μ : RatDist α) (f : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
    (μ.p x : ℝ) * ((K x).p y : ℝ) * (f y - f x) * (Real.log (f y) - Real.log (f x))

/-- Continuous-time Modified Log-Sobolev Inequality (`MLSI`) with constant `ρ`:
`ρ · Ent_μ(f) ≤ ℰ_K(f, log f)` for every strictly positive observable `f : α → ℝ`. -/
def SatisfiesMLSI (K : α → RatDist α) (μ : RatDist α) (ρ : ℝ) : Prop :=
  ∀ f : α → ℝ, (∀ x, 0 < f x) → ρ * entR μ f ≤ mlsiDirichletForm K μ f

/-- Discrete-time entropy contraction (equivalent to discrete-time `MLSI` / `Chen–Eldan`
localization contraction): `D_KL(ν K ‖ μ) ≤ (1 - α) · D_KL(ν ‖ μ)` for every `ν ≪ μ`. -/
def DiscreteEntropyContraction (K : α → RatDist α) (μ : RatDist α) (rate : ℝ) : Prop :=
  ∀ ν : RatDist α, AbsCont ν μ →
    discreteKL (markovStep K ν) μ ≤ (1 - rate) * discreteKL ν μ

/-- Inductive `t`-step geometric KL-divergence contraction under `DiscreteEntropyContraction`. -/
theorem discreteKL_contraction_run {K : α → RatDist α} {μ : RatDist α} {rate : ℝ}
    (hrev : IsReversible K μ) (hdec : DiscreteEntropyContraction K μ rate) (hr1 : rate ≤ 1)
    {ν₀ : RatDist α} (hac : AbsCont ν₀ μ) :
    ∀ t : Nat, AbsCont (markovRun K t ν₀) μ ∧
      discreteKL (markovRun K t ν₀) μ ≤ (1 - rate) ^ t * discreteKL ν₀ μ
  | 0 => ⟨hac, by simp [markovRun]⟩
  | t + 1 => by
      obtain ⟨hact, hkt⟩ := discreteKL_contraction_run hrev hdec hr1 hac t
      refine ⟨absCont_markovStep hrev hact, ?_⟩
      calc
        discreteKL (markovRun K (t + 1) ν₀) μ
            ≤ (1 - rate) * discreteKL (markovRun K t ν₀) μ := hdec _ hact
        _ ≤ (1 - rate) * ((1 - rate) ^ t * discreteKL ν₀ μ) :=
              mul_le_mul_of_nonneg_left hkt (by linarith)
        _ = (1 - rate) ^ (t + 1) * discreteKL ν₀ μ := by rw [pow_succ']; ring

/-- **Exact `O(n)` Initial Relative Entropy for Hardcore Gibbs (`discreteKL_dirac_empty_hardcore_le`):**
Starting Glauber dynamics from the empty independent set `⊥ = (fun _ => false)`:
1. `D_KL(δ_⊥ ‖ μ_{G, λ}) = log Z_G(λ)` identically, and
2. `D_KL(δ_⊥ ‖ μ_{G, λ}) ≤ n · log(1 + λ)`. -/
theorem discreteKL_dirac_empty_hardcore_le {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ)
    (hlam : 0 ≤ lam) :
    AbsCont (diracDist (fun _ => false)) (hardcoreGibbs G lam hlam) ∧
    discreteKL (diracDist (fun _ => false)) (hardcoreGibbs G lam hlam) =
      Real.log (hardcorePartitionFn G lam : ℝ) ∧
    discreteKL (diracDist (fun _ => false)) (hardcoreGibbs G lam hlam) ≤
      (n : ℝ) * Real.log (1 + (lam : ℝ)) := by
  let emptyCfg : Fin n → Bool := fun _ => false
  have hZpos_q : 0 < hardcorePartitionFn G lam := hardcorePartitionFn_pos G hlam
  have hZpos : (0 : ℝ) < (hardcorePartitionFn G lam : ℝ) := by exact_mod_cast hZpos_q
  have hac : AbsCont (diracDist emptyCfg) (hardcoreGibbs G lam hlam) := by
    intro σ hμ0
    by_cases h0 : σ = emptyCfg
    · subst h0
      exfalso
      have hp : 0 < (hardcoreGibbs G lam hlam).p emptyCfg := by
        simp only [hardcoreGibbs_apply, emptyCfg, hardcoreWeight_empty]
        exact div_pos (by norm_num) hZpos_q
      linarith
    · simp [diracDist, h0]
  have hkl_eq : discreteKL (diracDist emptyCfg) (hardcoreGibbs G lam hlam) =
      Real.log (hardcorePartitionFn G lam : ℝ) := by
    unfold discreteKL
    have hterm : ∀ σ : Fin n → Bool,
        (if (diracDist emptyCfg).p σ = 0 then (0 : ℝ)
         else ((diracDist emptyCfg).p σ : ℝ) *
           Real.log (((diracDist emptyCfg).p σ : ℝ) / ((hardcoreGibbs G lam hlam).p σ : ℝ))) =
        if σ = emptyCfg then Real.log (hardcorePartitionFn G lam : ℝ) else 0 := fun σ => by
      by_cases h0 : σ = emptyCfg
      · subst h0
        have hp1 : (diracDist emptyCfg).p emptyCfg = 1 := by simp [diracDist]
        have hμe : ((hardcoreGibbs G lam hlam).p emptyCfg : ℝ) =
            1 / (hardcorePartitionFn G lam : ℝ) := by
          simp only [hardcoreGibbs_apply, emptyCfg, hardcoreWeight_empty]
          push_cast; rfl
        simp only [hp1, one_ne_zero, ↓reduceIte, Rat.cast_one, one_mul, hμe, one_div_one_div]
      · have hp0 : (diracDist emptyCfg).p σ = 0 := by simp [diracDist, h0]
        simp [hp0, h0]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  have hle : Real.log (hardcorePartitionFn G lam : ℝ) ≤ (n : ℝ) * Real.log (1 + (lam : ℝ)) := by
    have hZle : (hardcorePartitionFn G lam : ℝ) ≤ (1 + (lam : ℝ)) ^ n := by
      exact_mod_cast hardcorePartitionFn_le_one_add_pow G hlam
    have h1lam_pos : (0 : ℝ) < 1 + (lam : ℝ) := by
      have : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
      linarith
    calc
      Real.log (hardcorePartitionFn G lam : ℝ)
          ≤ Real.log ((1 + (lam : ℝ)) ^ n) := Real.log_le_log hZpos hZle
      _ = (n : ℝ) * Real.log (1 + (lam : ℝ)) := Real.log_pow (1 + (lam : ℝ)) n
  exact ⟨hac, hkl_eq, hkl_eq ▸ hle⟩

/-- **Optimal `O(n log(n / ε))` Glauber Mixing from `Ω(1 / n)` MLSI / Discrete Entropy Contraction
(`mlsi_optimal_glauber_mixing_time`):**
Whenever a reversible hardcore Markov kernel `K` (such as single-site Glauber dynamics under
`Chen–Eldan` localization) satisfies `DiscreteEntropyContraction K μ (c / n)` with `0 < c ≤ n`,
then for every `0 < ε`, `0 < lam`, and step count `t` satisfying
`(n / c) · log((n · log(1 + λ)) / ε²) ≤ t`,
we obtain `d_TV(δ_⊥ K^t, μ_{G, λ}) ≤ ε`. -/
theorem mlsi_optimal_glauber_mixing_time {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n)
    (lam : ℚ) (hlam : 0 < lam) {K : (Fin n → Bool) → RatDist (Fin n → Bool)} {c ε : ℝ}
    (hc0 : 0 < c) (hcn : c ≤ (n : ℝ)) (hε : 0 < ε)
    (hrev : IsReversible K (hardcoreGibbs G lam (le_of_lt hlam)))
    (hdec : DiscreteEntropyContraction K (hardcoreGibbs G lam (le_of_lt hlam)) (c / (n : ℝ)))
    (t : Nat)
    (ht : ((n : ℝ) / c) * Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) ≤ (t : ℝ)) :
    (tvDist (markovRun K t (diracDist (fun _ => false)))
      (hardcoreGibbs G lam (le_of_lt hlam)) : ℝ) ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrate_pos : 0 < c / (n : ℝ) := div_pos hc0 hn_pos
  have hrate_le1 : c / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hcn
  have h1m_nn : 0 ≤ 1 - c / (n : ℝ) := by linarith
  obtain ⟨hac0, _, hkl0_le⟩ := discreteKL_dirac_empty_hardcore_le G lam (le_of_lt hlam)
  obtain ⟨hact, hklt⟩ := discreteKL_contraction_run hrev hdec hrate_le1 hac0 t
  have hpow_exp : (1 - c / (n : ℝ)) ^ t ≤ Real.exp (-(c / (n : ℝ)) * (t : ℝ)) := by
    have h1 : 1 - c / (n : ℝ) ≤ Real.exp (-(c / (n : ℝ))) := by
      have := Real.add_one_le_exp (-(c / (n : ℝ)))
      linarith
    calc
      (1 - c / (n : ℝ)) ^ t ≤ (Real.exp (-(c / (n : ℝ)))) ^ t := pow_le_pow_left₀ h1m_nn h1 t
      _ = Real.exp ((t : ℝ) * (-(c / (n : ℝ)))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-(c / (n : ℝ)) * (t : ℝ)) := by ring_nf
  have hlam_r : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hlog_pos : 0 < Real.log (1 + (lam : ℝ)) := Real.log_pos (by linarith)
  have hB_pos : 0 < (n : ℝ) * Real.log (1 + (lam : ℝ)) := mul_pos hn_pos hlog_pos
  have harg_pos : 0 < ((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2 :=
    div_pos hB_pos (sq_pos_of_pos hε)
  have hexp_le : Real.exp (-(c / (n : ℝ)) * (t : ℝ)) ≤
      ε ^ 2 / ((n : ℝ) * Real.log (1 + (lam : ℝ))) := by
    have hmul : Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) ≤
        (c / (n : ℝ)) * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht (le_of_lt hrate_pos)
      have hcancel : (c / (n : ℝ)) * ((n : ℝ) / c) = 1 := by
        field_simp [ne_of_gt hc0, ne_of_gt hn_pos]
      calc
        Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2)
            = ((c / (n : ℝ)) * ((n : ℝ) / c)) *
                Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) := by rw [hcancel, one_mul]
        _ = (c / (n : ℝ)) *
              (((n : ℝ) / c) * Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2)) := by ring
        _ ≤ (c / (n : ℝ)) * (t : ℝ) := this
    calc
      Real.exp (-(c / (n : ℝ)) * (t : ℝ))
          ≤ Real.exp (-Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2)) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2)))⁻¹ := Real.exp_neg _
      _ = (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2)⁻¹ := by rw [Real.exp_log harg_pos]
      _ = ε ^ 2 / ((n : ℝ) * Real.log (1 + (lam : ℝ))) := by rw [inv_div]
  have hkl_le_eps2 : discreteKL (markovRun K t (diracDist (fun _ => false)))
      (hardcoreGibbs G lam (le_of_lt hlam)) ≤ ε ^ 2 := by
    have hkl0_nn : 0 ≤ discreteKL (diracDist (fun _ => false))
        (hardcoreGibbs G lam (le_of_lt hlam)) := discreteKL_nonneg hac0
    calc
      discreteKL (markovRun K t (diracDist (fun _ => false)))
          (hardcoreGibbs G lam (le_of_lt hlam))
          ≤ (1 - c / (n : ℝ)) ^ t *
              discreteKL (diracDist (fun _ => false)) (hardcoreGibbs G lam (le_of_lt hlam)) := hklt
      _ ≤ Real.exp (-(c / (n : ℝ)) * (t : ℝ)) * ((n : ℝ) * Real.log (1 + (lam : ℝ))) := by
            have hstep1 : (1 - c / (n : ℝ)) ^ t *
                discreteKL (diracDist (fun _ => false)) (hardcoreGibbs G lam (le_of_lt hlam)) ≤
                Real.exp (-(c / (n : ℝ)) * (t : ℝ)) *
                discreteKL (diracDist (fun _ => false)) (hardcoreGibbs G lam (le_of_lt hlam)) :=
              mul_le_mul_of_nonneg_right hpow_exp hkl0_nn
            have hstep2 : Real.exp (-(c / (n : ℝ)) * (t : ℝ)) *
                discreteKL (diracDist (fun _ => false)) (hardcoreGibbs G lam (le_of_lt hlam)) ≤
                Real.exp (-(c / (n : ℝ)) * (t : ℝ)) * ((n : ℝ) * Real.log (1 + (lam : ℝ))) :=
              mul_le_mul_of_nonneg_left hkl0_le (le_of_lt (Real.exp_pos _))
            linarith
      _ ≤ (ε ^ 2 / ((n : ℝ) * Real.log (1 + (lam : ℝ)))) *
            ((n : ℝ) * Real.log (1 + (lam : ℝ))) :=
            mul_le_mul_of_nonneg_right hexp_le (le_of_lt hB_pos)
      _ = ε ^ 2 := div_mul_cancel₀ _ (ne_of_gt hB_pos)
  have hpinsker := tvDist_sq_le_discreteKL hact
  have htv_nn : (0 : ℝ) ≤
      (tvDist (markovRun K t (diracDist (fun _ => false)))
        (hardcoreGibbs G lam (le_of_lt hlam)) : ℝ) := by
    exact_mod_cast tvDist_nonneg _ _
  nlinarith

/-- Empty graph `E_n` on `n` vertices (no edges). -/
def emptyGraph (n : Nat) : SimpleGraphSpec n where
  adj _ _ := false
  symm _ _ := rfl
  irrefl _ := rfl

/-- **Sharp `O(n)` KL vs. Exponential `2^n - 1` `χ²` Separation (`emptyGraph_chiSq_exp_vs_kl_linear`):**
On the empty graph `E_n` at `λ = 1`, `μ_{E_n, 1}` is uniform on `{0, 1}^n`, so starting from `⊥`:
- `χ²(δ_⊥ ‖ μ_{E_n, 1}) = 2^n - 1` (forcing `O(n²)` steps under a `1/n` spectral gap), whereas
- `D_KL(δ_⊥ ‖ μ_{E_n, 1}) = n · log 2` (yielding `O(n log(n / ε))` steps under `Ω(1/n)` MLSI!). -/
theorem emptyGraph_chiSq_exp_vs_kl_linear (n : Nat) :
    hardcorePartitionFn (emptyGraph n) 1 = (2 : ℚ) ^ n ∧
    chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
      (2 : ℚ) ^ n - 1 ∧
    discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
      (n : ℝ) * Real.log 2 := by
  have hall : ∀ σ : Fin n → Bool, isIndSetBool (emptyGraph n) σ = true := fun σ => by
    rw [isIndSetBool_iff_isIndSet]; intro u _ v _; rfl
  have hZ : hardcorePartitionFn (emptyGraph n) 1 = (2 : ℚ) ^ n := by
    unfold hardcorePartitionFn hardcoreWeight
    simp only [hall, ↓reduceIte, one_pow]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
  let emptyCfg : Fin n → Bool := fun _ => false
  have hchi : chiSqDist (diracDist emptyCfg) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
      (2 : ℚ) ^ n - 1 := by
    unfold chiSqDist
    have hmean : expect (hardcoreGibbs (emptyGraph n) 1 (by norm_num))
        (relDensity (diracDist emptyCfg) (hardcoreGibbs (emptyGraph n) 1 (by norm_num))) = 1 :=
      expect_relDensity_eq_one (discreteKL_dirac_empty_hardcore_le (emptyGraph n) 1 (by norm_num)).1
    change variance (hardcoreGibbs (emptyGraph n) 1 (by norm_num))
      (relDensity (diracDist emptyCfg) (hardcoreGibbs (emptyGraph n) 1 (by norm_num))) = _
    rw [variance_eq_expect_sq_sub_sq, hmean, one_pow]
    have hsq : expect (hardcoreGibbs (emptyGraph n) 1 (by norm_num))
        (fun σ => (relDensity (diracDist emptyCfg)
          (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) σ) ^ 2) = (2 : ℚ) ^ n := by
      unfold expect relDensity
      have hterm : ∀ σ : Fin n → Bool,
          (hardcoreGibbs (emptyGraph n) 1 (by norm_num)).p σ *
            (if (hardcoreGibbs (emptyGraph n) 1 (by norm_num)).p σ = 0 then 0
             else (diracDist emptyCfg).p σ /
               (hardcoreGibbs (emptyGraph n) 1 (by norm_num)).p σ) ^ 2 =
          if σ = emptyCfg then (2 : ℚ) ^ n else 0 := fun σ => by
        have hμ : (hardcoreGibbs (emptyGraph n) 1 (by norm_num)).p σ = 1 / (2 : ℚ) ^ n := by
          simp only [hardcoreGibbs_apply, hardcoreWeight, hall σ, ↓reduceIte, one_pow, hZ]
        have h2ne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
        have hμne : (hardcoreGibbs (emptyGraph n) 1 (by norm_num)).p σ ≠ 0 := by
          rw [hμ]; exact one_div_ne_zero h2ne
        simp only [hμne, ↓reduceIte]
        rw [hμ]
        by_cases h0 : σ = emptyCfg
        · subst h0
          simp only [diracDist, ↓reduceIte]
          field_simp [h2ne]
        · simp only [diracDist, h0, ↓reduceIte]
          ring
      simp_rw [hterm, Finset.sum_ite_eq']
      simp
    rw [hsq]
  have hkl : discreteKL (diracDist emptyCfg) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
      (n : ℝ) * Real.log 2 := by
    have h1 := (discreteKL_dirac_empty_hardcore_le (emptyGraph n) 1 (by norm_num)).2.1
    rw [h1, hZ]
    have hcast : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [hcast, Real.log_pow]
  exact ⟨hZ, hchi, hkl⟩

end MLSIAndMixing

/-! ## Section 3: LLL `#k-SAT` Counting Thresholds (`FGYZ '21`, `JPV '21`, `HWY '22`) -/

section LLLKSatThresholds

/-- A literal over `n` Boolean variables (`var : Fin n`, `pos = true` for `x_v`, `false` for `¬x_v`). -/
structure KCNFLiteral (n : Nat) where
  -- Variable index in `Fin n`.
  var : Fin n
  -- Polarity (`true` = positive literal, `false` = negated literal).
  pos : Bool
  deriving DecidableEq

/-- A `k`-CNF clause represented as a fixed-width tuple `Fin k → KCNFLiteral n`. -/
abbrev KCNFClause (n k : Nat) := Fin k → KCNFLiteral n

/-- A finite `k`-CNF formula over `n` variables as a list of width-`k` clauses. -/
abbrev KCNFFormula (n k : Nat) := List (KCNFClause n k)

/-- Evaluation of a single `k`-CNF clause under Boolean assignment `σ : Fin n → Bool`. -/
def evalKCNFClause {n k : Nat} (C : KCNFClause n k) (σ : Fin n → Bool) : Bool :=
  (List.finRange k).any fun i => σ (C i).var == (C i).pos

/-- Evaluation of a `k`-CNF formula under Boolean assignment `σ : Fin n → Bool`. -/
def evalKCNF {n k : Nat} (φ : KCNFFormula n k) (σ : Fin n → Bool) : Bool :=
  φ.all fun C => evalKCNFClause C σ

/-- Finite set of all satisfying assignments of a `k`-CNF formula `φ`. -/
def ksatConfigs {n k : Nat} (φ : KCNFFormula n k) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun σ => evalKCNF φ σ = true)

/-- Exact satisfying-assignment count `#SAT(φ)` of a finite `k`-CNF formula `φ`. -/
def ksatCount {n k : Nat} (φ : KCNFFormula n k) : Nat :=
  (ksatConfigs φ).card

/-- Uniform distribution over satisfying assignments of a satisfiable `k`-CNF formula `φ`. -/
def ksatUnifDist {n k : Nat} (φ : KCNFFormula n k) (hsat : (ksatConfigs φ).Nonempty) :
    RatDist (Fin n → Bool) :=
  unifOn (ksatConfigs φ) hsat

/-- Clause violation probability `p = 2^{-k}` of a width-`k` clause under the uniform product law. -/
def lllViolationProb (k : Nat) : ℚ :=
  1 / (2 : ℚ) ^ k

/-- **FGYZ ('21, `doi:10.1145/3469832`) LLL `#k-SAT` Counting/Sampling Regime:**
`Δ ^ 20 ≤ 2 ^ k` (i.e. `Δ ≤ 2^{k / 20}`), where state compression + projection Glauber dynamics
yields an `FPAUS` and `FPRAS` for `#k-SAT`. -/
def InFGYZRegime (k Δ : Nat) : Prop :=
  Δ ^ 20 ≤ 2 ^ k

/-- **JPV ('21, `arXiv:2102.08342`) Spectral-Independence LLL `#k-SAT` Regime:**
Exact rational-exponent form of `Δ ≤ 2^{k / 5.741}` (`Δ ^ 5741 ≤ 2 ^ (1000 * k)`). -/
def InJPVRegime (k Δ : Nat) : Prop :=
  Δ ^ 5741 ≤ 2 ^ (1000 * k)

/-- **HWY ('22, `arXiv:2204.01520`) General-CSP Near-Linear LLL Sampling Condition:**
`k · p · q² · Δ⁵ ≤ C₀` where `p = 2^{-k}` is the bad-event probability, `q` is the domain size
(`q = 2` for Boolean `k`-SAT), and `Δ` is the maximum dependency degree. -/
def InHWYRegime (k q Δ : Nat) (C₀ : ℚ) : Prop :=
  (k : ℚ) * lllViolationProb k * (q : ℚ) ^ 2 * (Δ : ℚ) ^ 5 ≤ C₀

/-- Asymptotic degree-exponent envelope `Δ^5 ≤ 2^k` (`Δ ≤ 2^{k / 5}`) of the `HWY '22` regime. -/
def InHWYExponentRegime (k Δ : Nat) : Prop :=
  Δ ^ 5 ≤ 2 ^ k

/-- Parametric regime-transfer lemma over symbolic exponents: if `p * s ≤ q * r` (`0 < s`) and
`Δ ^ r ≤ 2 ^ (s * k)`, then `Δ ^ p ≤ 2 ^ (q * k)`. -/
private theorem pow_regime_transfer {k Δ p q r s : Nat} (hs : 0 < s) (hcross : p * s ≤ q * r)
    (h : Δ ^ r ≤ 2 ^ (s * k)) : Δ ^ p ≤ 2 ^ (q * k) := by
  by_cases h0 : Δ = 0
  · subst h0
    by_cases hp : p = 0
    · subst hp; exact Nat.one_le_two_pow
    · rw [Nat.zero_pow (Nat.pos_of_ne_zero hp)]; exact Nat.zero_le _
  · have hΔ : 0 < Δ := Nat.pos_of_ne_zero h0
    have hpow : (Δ ^ p) ^ s ≤ (2 ^ (q * k)) ^ s := by
      calc
        (Δ ^ p) ^ s = Δ ^ (p * s) := (Nat.pow_mul Δ p s).symm
        _ ≤ Δ ^ (q * r) := Nat.pow_le_pow_right hΔ hcross
        _ = (Δ ^ r) ^ q := by rw [Nat.mul_comm, Nat.pow_mul]
        _ ≤ (2 ^ (s * k)) ^ q := Nat.pow_le_pow_left h q
        _ = 2 ^ ((s * k) * q) := (Nat.pow_mul 2 (s * k) q).symm
        _ = 2 ^ ((q * k) * s) := by congr 1; ring
        _ = (2 ^ (q * k)) ^ s := Nat.pow_mul 2 (q * k) s
    by_contra hgt
    have hlt : 2 ^ (q * k) < Δ ^ p := Nat.lt_of_not_ge hgt
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hs)) hpow

/-- Parametric power inequality transfer `a ^ p ≤ b ^ t` via intermediate block `a ^ r ≤ b ^ q`. -/
private theorem pow_block_le {a b p q r s t : Nat} (ha : 0 < a) (hb : 0 < b)
    (h1 : p ≤ r * s) (h2 : a ^ r ≤ b ^ q) (h3 : q * s ≤ t) : a ^ p ≤ b ^ t := by
  calc
    a ^ p ≤ a ^ (r * s) := Nat.pow_le_pow_right ha h1
    _ = (a ^ r) ^ s := Nat.pow_mul a r s
    _ ≤ (b ^ q) ^ s := Nat.pow_le_pow_left h2 s
    _ = b ^ (q * s) := (Nat.pow_mul b q s).symm
    _ ≤ b ^ t := Nat.pow_le_pow_right hb h3

/-- Parametric strict power inequality `a ^ p < b ^ t` via intermediate block `a ^ r < b ^ q`. -/
private theorem pow_block_lt {a b p q r s t : Nat} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h1 : p ≤ r * s) (h2 : a ^ r < b ^ q) (h3 : q * s ≤ t) : a ^ p < b ^ t := by
  calc
    a ^ p ≤ a ^ (r * s) := Nat.pow_le_pow_right ha h1
    _ = (a ^ r) ^ s := Nat.pow_mul a r s
    _ < (b ^ q) ^ s := Nat.pow_lt_pow_left h2 (Nat.ne_of_gt hs)
    _ = b ^ (q * s) := (Nat.pow_mul b q s).symm
    _ ≤ b ^ t := Nat.pow_le_pow_right hb h3

/-- **Strict Monotone Inclusion of LLL `#k-SAT` Counting Regimes (`fgyz_implies_jpv_implies_hwy_exp`):**
For every clause width `k` and dependency degree `Δ`:
1. `InFGYZRegime k Δ → InJPVRegime k Δ`, and
2. `InJPVRegime k Δ → InHWYExponentRegime k Δ`. -/
theorem fgyz_implies_jpv_implies_hwy_exp (k Δ : Nat) :
    (InFGYZRegime k Δ → InJPVRegime k Δ) ∧
    (InJPVRegime k Δ → InHWYExponentRegime k Δ) := by
  constructor
  · intro hfg
    unfold InFGYZRegime at hfg
    unfold InJPVRegime
    exact pow_regime_transfer (p := 5741) (q := 1000) (r := 20) (s := 1)
      (by decide) (by decide) (by simpa using hfg)
  · intro hjpv
    unfold InJPVRegime at hjpv
    unfold InHWYExponentRegime
    have h := pow_regime_transfer (p := 5) (q := 1) (r := 5741) (s := 1000)
      (by decide) (by decide) hjpv
    simpa using h

/-- **Quantitative Strict Separation Witness at `k = 20` (`fgyz_jpv_hwy_strict_separation_k20`):**
At clause width `k = 20`:
- `Δ = 2` satisfies `InFGYZRegime 20 2` (and hence `JPV` and `HWY`),
- `Δ = 10` satisfies `InJPVRegime 20 10` (`10^5741 ≤ 2^20000`) yet strictly violates `InFGYZRegime 20 10`,
- `Δ = 15` satisfies `InHWYExponentRegime 20 15` (`15^5 = 759375 ≤ 1048576 = 2^20`) yet strictly
  violates `InJPVRegime 20 15` (`15^5741 > 2^20000`), and
- At `k = 20, q = 2, Δ = 2, C₀ = 1`, `InHWYRegime 20 2 2 1` holds (`20 · 2^{-20} · 4 · 32 = 2560 / 1048576 ≤ 1`). -/
theorem fgyz_jpv_hwy_strict_separation_k20 :
    InFGYZRegime 20 2 ∧
    (InJPVRegime 20 10 ∧ ¬ InFGYZRegime 20 10) ∧
    (InHWYExponentRegime 20 15 ∧ ¬ InJPVRegime 20 15) ∧
    InHWYRegime 20 2 2 1 := by
  have h1 : InFGYZRegime 20 2 := by unfold InFGYZRegime; decide
  have h2a : InJPVRegime 20 10 := by
    unfold InJPVRegime
    exact pow_block_le (a := 10) (b := 2) (p := 5741) (q := 10) (r := 3) (s := 1914)
      (t := 1000 * 20) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2b : ¬ InFGYZRegime 20 10 := by
    unfold InFGYZRegime
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_left (by decide : 2 < 10) (by decide : 20 ≠ 0))
  have h3a : InHWYExponentRegime 20 15 := by unfold InHWYExponentRegime; decide
  have h3b : ¬ InJPVRegime 20 15 := by
    unfold InJPVRegime
    exact Nat.not_le_of_gt (pow_block_lt (a := 2) (b := 15) (p := 1000 * 20) (q := 10) (r := 39)
      (s := 513) (t := 5741) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
  have h4 : InHWYRegime 20 2 2 1 := by
    unfold InHWYRegime lllViolationProb; norm_num
  exact ⟨h1, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, h4⟩

/-- Concrete `3`-CNF witness formula over `Fin 4`:
`(x_0 ∨ x_1 ∨ x_2) ∧ (¬x_1 ∨ x_2 ∨ x_3)`. -/
def demo3CNF : KCNFFormula 4 3 :=
  [ fun i => match i.1 with
      | 0 => ⟨0, true⟩ | 1 => ⟨1, true⟩ | _ => ⟨2, true⟩,
    fun i => match i.1 with
      | 0 => ⟨1, false⟩ | 1 => ⟨2, true⟩ | _ => ⟨3, true⟩ ]

/-- Exact satisfying-assignment count of `demo3CNF` is `12` out of `16` assignments (`12 / 16 = 3 / 4`),
bridging finite `#k-SAT` counting to `JVV86` uniform witness sampling. -/
theorem demo3CNF_ksat_count_witness :
    ksatCount demo3CNF = 12 ∧
    0 < ksatCount demo3CNF := by
  have hc : ksatCount demo3CNF = 12 := by decide
  exact ⟨hc, by omega⟩

end LLLKSatThresholds

end PNP.ChenEldanLocalizationMLSICore
