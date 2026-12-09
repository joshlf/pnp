/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KST16ShiftedPartialsAndPruningCore
import PNP.IdealProofSystemAndValiant
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Composed Nisan–Wigderson Polynomial Family, Constructive `VNP` Witness, and `SP` Lower Bound

This module constructs the explicit homogeneous multilinear `VNP` polynomial family `{f_n}` of
Neeraj Kayal, Chandan Saha, and Sébastien Tavenas (*ICALP* 2016, LIPIcs **55**:33:1–15,
`doi:10.4230/LIPIcs.ICALP.2016.33`; full version ECCC TR16-006) and establishes its affine-subspace
shifted partial-derivative lower bound (`Theorem 5`):

1. **Effective Parameters, Floor-Based Bertrand Prime, and Elementary Bounds (Section 1):**
   - Proves the elementary inequalities `Real.exp (x / 2) ≤ 1 + x` on `[0, 1]` and
     `(Real.log n) ^ 5 ≤ 120 * n` for `n ≥ 1`.
   - Applies Bertrand's postulate to `⌊x⌋ ≥ 2` (`bertrand_strict_double`) to guarantee a prime `q`
     satisfying strict `x < q < 2 * x` (avoiding the ceiling overshoot at `x = 5 / 2`, documented
     in `bertrand_ceil_overshoot_counterexample`).
   - Packages the canonical parameter bundle `KST16Params m₀` for `9 * m₀ ≥ 2 ^ 150` (`k = ⌊ln n⌋`,
     `n₀ = 480 * k`, `q` prime in `(n / (1000 ln n), 2 n / (1000 ln n))`, `ℓ = ⌊n² / (32 k ln q)⌋`)
     with all effective finite-threshold inequalities verified explicitly.
2. **Greedy Monomial Code `M_{Z_i}` via Elementary Exponential Markov / Hoeffding Bounds
   (`Prop. 14`, `Claim 15`, Section 2):**
   - Proves exact powerset moment-generating bounds `∑_{S ⊆ U} a^{|S|} = (1 + a)^{|U|}` yielding
     the Hoeffding-tight overlap probability `(3125 / 3456) ^ (32 * k) ≤ exp(-(16 / 5) * k) <
     (1 / 25) ^ k` (`claim15_hoeffding_overlap_bound`) alongside the floor-slack witness
     `claim15_chernoff_floor_slack_witness`.
   - Constructs `greedyMonomialCode k q : Fin q → Finset (Fin (480 * k))` with uniform size
     `160 * k` and pairwise set-difference distance at least `64 * k` (`Prop. 14`).
3. **Composed `𝔽_q[r]` Nisan–Wigderson Polynomial Family `f_n` and Constructive `InVNP` Witness
   (`Lemma 13`, `Claim 16`, Section 3):**
   - Proves the `ZMod q` polynomial agreement bound (`evalPolyMod_agree_le`, at most `k - 1`
     agreements for distinct degree-`< k` polynomials) and deduces the linear pairwise distance
     `∆(m₁, m₂) ≥ (q - k) * (64 * k) ≥ ⌈n / 16⌉` (`composedMono_dist`, `Claim 16`).
   - Indexes the degree-`k` `y`-monomials `β_c` across `k` disjoint `q`-blocks (`k * q < n / 500`),
     defines the homogeneous multilinear family `kstPolyFamily R : PolyFamily R`, and constructs a
     characteristic-free polynomial-size, polynomial-formal-degree `AlgCircuit` witness via a
     rank-DP table, a one-hot DP table, and a `k`-layer mod-`q` evaluation DP table, proving
     `kstPolyFamily_inVNP : InVNP R (kstPolyFamily R)` over every commutative ring `R`.
4. **Affine Survival (`Obs. 17 & 18`) and Bonferroni `SP` Lower Bound (`Prop. 19`, `Claim 20`,
   `Theorem 5`, Section 4):**
   - Proves `kst16_obs17_affine_survival` (`restrictToSBar S hS σ (f_n) = F_n(y_{S̄}, x_{S̄})`),
     `kst16_obs18_y_derivatives`, the exact `ℕ` Bonferroni union inequality, `Prop. 19` shifted-cone
     intersections, `Claim 20` binomial ratio `q ^ k * C(n + ℓ - ⌈n/16⌉, n) ≤ C(n + ℓ, n)`, and
     **Theorem 5**: `q ^ k * C(n + ℓ, n) ≤ 2 * sspDim F (isRedY m₀) k ℓ (restrictToSBar S hS σ f_n)`.
-/

namespace PNP.KST16ComposedNWPolynomialCore

open scoped BigOperators
open PNP.KST16ShiftedPartialsAndPruningCore
open PNP.KSTMultiRicDepth4IMMLowerBound
open PNP.ShiftedPartialDerivativesCore
open PNP.ProjectedShiftedPartialDerivsCore
open PNP.PartialDerivMatrixRankBounds (subsetMono subsetMono_apply subsetMono_injective)
open PNP.IdealProofSystem

/-! ## Section 1: Effective Parameters, Floor-Based Bertrand Prime, and Elementary Bounds -/

section Parameters

/-- Effective finite threshold `N₀ = 2 ^ 150` above which all `KST '16` parameter inequalities
hold explicitly with wide margin. -/
def kstN0 : ℕ := 2 ^ 150

/-- Elementary exponential bound: `Real.exp (x / 2) ≤ 1 + x` for all `0 ≤ x ≤ 1`. -/
theorem exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have h1 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
    linarith [Real.add_one_le_exp (-(x / 2))]
  have h2 : (1 : ℝ) ≤ (1 - x / 2) * (1 + x) := by nlinarith
  have h3 : (1 : ℝ) ≤ Real.exp (-(x / 2)) * (1 + x) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_left h3 hexp_pos.le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  exact h4

/-- Elementary logarithmic growth bound: `(Real.log n) ^ 5 ≤ 120 * n` for every `n ≥ 1`. -/
theorem log_pow_five_le_120_mul {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 5 ≤ 120 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hsum := Real.sum_le_exp_of_nonneg hlog_nn 6
  have hterm : (Real.log (n : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) ≤
      ∑ i ∈ Finset.range 6, (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (by decide : 5 ∈ Finset.range 6)
  have hexp : Real.exp (Real.log (n : ℝ)) = (n : ℝ) := Real.exp_log hn_pos
  have hle : (Real.log (n : ℝ)) ^ 5 / (120 : ℝ) ≤ (n : ℝ) := by
    have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [← hf5]
    exact (hterm.trans hsum).trans_eq hexp
  linarith

/-- Lower bound `100 < Real.log (n : ℝ)` for every `n ≥ kstN0 = 2 ^ 150`. -/
theorem hundred_lt_log_of_ge_kstN0 {n : ℕ} (hn : kstN0 ≤ n) :
    (100 : ℝ) < Real.log (n : ℝ) := by
  have he1 : Real.exp 1 < (272 / 100 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he100 : Real.exp 100 < (2 ^ 150 : ℝ) := by
    have hpow : Real.exp 100 = (Real.exp 1) ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (Real.exp 1) ^ 100 < (272 / 100 : ℝ) ^ 100 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have h2 : (272 / 100 : ℝ) ^ 100 < (2 ^ 150 : ℝ) := by
      have hsq : ((272 / 100 : ℝ) ^ 2) < (8 : ℝ) := by norm_num
      calc (272 / 100 : ℝ) ^ 100
          = ((272 / 100 : ℝ) ^ 2) ^ 50 := by ring
        _ < (8 : ℝ) ^ 50 := pow_lt_pow_left₀ hsq (by positivity) (by norm_num)
        _ = (2 ^ 150 : ℝ) := by norm_num
    exact h1.trans h2
  have hnR : (2 ^ 150 : ℝ) ≤ (n : ℝ) := by
    have : 2 ^ 150 ≤ n := hn
    exact_mod_cast this
  have hlt : Real.exp 100 < (n : ℝ) := he100.trans_le hnR
  have hlog := Real.log_lt_log (Real.exp_pos 100) hlt
  rwa [Real.log_exp] at hlog

/-- Floor-based Bertrand prime existence: whenever `2 ≤ Nat.floor x`, there exists a prime `q`
strictly between `x` and `2 * x` (`Nat.floor x < q ∧ q < 2 * Nat.floor x`). -/
theorem bertrand_strict_double {x : ℝ} (hx : 2 ≤ Nat.floor x) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.floor x < q ∧ q < 2 * Nat.floor x ∧
      x < (q : ℝ) ∧ (q : ℝ) < 2 * x := by
  set m := Nat.floor x
  obtain ⟨q, hqp, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hqne : q ≠ 2 * m := by
    intro heq
    have h2dvd : 2 ∣ q := ⟨m, heq⟩
    rcases hqp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · omega
  have hqlt : q < 2 * m := lt_of_le_of_ne hq2m hqne
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by
    by_contra hneg
    push Not at hneg
    have hfl0 : Nat.floor x = 0 := Nat.floor_eq_zero.mpr (hneg.trans zero_lt_one)
    omega)
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmqR : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ q)
  have hq2mR : (q : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hqlt
  exact ⟨q, hqp, hmq, hqlt, hx_lt.trans_le hmqR, hq2mR.trans_le (by linarith)⟩

/-- Counterexample showing Bertrand applied to `⌈x⌉` can hit equality `q = 2 * x` at `x = 5 / 2`,
whereas Bertrand on `⌊x⌋ = 2` yields prime `3 ∈ (5 / 2, 5)`. -/
theorem bertrand_ceil_overshoot_counterexample :
    let x : ℚ := 5 / 2
    Nat.ceil x = 3 ∧ Nat.Prime 5 ∧ (5 : ℚ) = 2 * x ∧
    Nat.floor x = 2 ∧ Nat.Prime 3 ∧ x < (3 : ℚ) ∧ (3 : ℚ) < 2 * x := by
  have hceil : Nat.ceil (5 / 2 : ℚ) = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hfloor : Nat.floor (5 / 2 : ℚ) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  exact ⟨hceil, by decide, by norm_num, hfloor, by decide, by norm_num, by norm_num⟩

/-- Upper bound `1000000 * (Real.log n) ^ 2 ≤ n` for all `n ≥ kstN0 = 2 ^ 150`. -/
theorem log_sq_small_of_ge_kstN0 {n : ℕ} (hn : kstN0 ≤ n) :
    1000000 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num [kstN0] : 1 ≤ kstN0) hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have h5 := log_pow_five_le_120_mul hn1
  have hnR : (2 ^ 150 : ℝ) ≤ (n : ℝ) := by
    have : 2 ^ 150 ≤ n := hn
    exact_mod_cast this
  have hpow5 : (1000000 * (Real.log (n : ℝ)) ^ 2) ^ 5 ≤ (n : ℝ) ^ 5 := by
    have hconst : (1000000 : ℝ) ^ 5 * 120 ^ 2 ≤ (2 ^ 150 : ℝ) ^ 3 := by norm_num
    have hncube : (2 ^ 150 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hnR 3
    calc (1000000 * (Real.log (n : ℝ)) ^ 2) ^ 5
        = (1000000 : ℝ) ^ 5 * ((Real.log (n : ℝ)) ^ 5) ^ 2 := by ring
      _ ≤ (1000000 : ℝ) ^ 5 * (120 * (n : ℝ)) ^ 2 := by
          gcongr
      _ = ((1000000 : ℝ) ^ 5 * 120 ^ 2) * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 2 := by
          gcongr
          exact hconst.trans hncube
      _ = (n : ℝ) ^ 5 := by ring
  by_contra hgt
  push Not at hgt
  have hstrict : (n : ℝ) ^ 5 < (1000000 * (Real.log (n : ℝ)) ^ 2) ^ 5 :=
    pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
  linarith

/-- Canonical `k = ⌊ln (9 * m₀)⌋` parameter for `KST '16`. -/
noncomputable def kstK (m₀ : ℕ) : ℕ :=
  Nat.floor (Real.log ((9 * m₀ : ℕ) : ℝ))

/-- Canonical prime `q` chosen as the smallest prime strictly exceeding
`⌊(9 * m₀) / (1000 * ln (9 * m₀))⌋` when `kstN0 ≤ 9 * m₀` (and `2` otherwise). -/
noncomputable def kstQ (m₀ : ℕ) : ℕ :=
  if h : kstN0 ≤ 9 * m₀ then
    Nat.find (p := fun q => Nat.Prime q ∧
      Nat.floor (((9 * m₀ : ℕ) : ℝ) / (1000 * Real.log ((9 * m₀ : ℕ) : ℝ))) < q) (by
      have hlog := hundred_lt_log_of_ge_kstN0 h
      have hsmall := log_sq_small_of_ge_kstN0 h
      have hx2 : 2 ≤ Nat.floor (((9 * m₀ : ℕ) : ℝ) / (1000 * Real.log ((9 * m₀ : ℕ) : ℝ))) := by
        refine Nat.le_floor ?_
        have hden : (0 : ℝ) < 1000 * Real.log ((9 * m₀ : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hden]
        have hsq : Real.log ((9 * m₀ : ℕ) : ℝ) ≤ (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 := by nlinarith
        rw [Nat.cast_ofNat]
        linarith
      obtain ⟨q, hqp, hmq, _⟩ := bertrand_strict_double hx2
      exact ⟨q, hqp, hmq⟩)
  else 2

/-- Canonical shift degree `ℓ = ⌊n² / (32 * k * ln q)⌋`. -/
noncomputable def kstEll (m₀ : ℕ) : ℕ :=
  Nat.floor ((((9 * m₀ : ℕ) : ℝ) ^ 2) / (32 * (kstK m₀ : ℝ) * Real.log (kstQ m₀ : ℝ)))

/-- Complete verified parameter bundle for `m₀` with `kstN0 ≤ 9 * m₀`. -/
structure KST16ParamSpec (m₀ : ℕ) where
  -- Lower bound `n = 9 * m₀ ≥ 2 ^ 150`.
  hn_ge : kstN0 ≤ 9 * m₀
  -- Lower bound `100 ≤ k = ⌊ln n⌋`.
  hk_ge : 100 ≤ kstK m₀
  -- `q` is prime.
  hq_prime : Nat.Prime (kstQ m₀)
  -- Strict Bertrand lower bound `n / (1000 ln n) < q`.
  hq_gt : ((9 * m₀ : ℕ) : ℝ) / (1000 * Real.log ((9 * m₀ : ℕ) : ℝ)) < (kstQ m₀ : ℝ)
  -- Strict Bertrand upper bound `q < 2 * n / (1000 ln n)`.
  hq_lt : (kstQ m₀ : ℝ) < 2 * (((9 * m₀ : ℕ) : ℝ) / (1000 * Real.log ((9 * m₀ : ℕ) : ℝ)))
  -- Disjoint variable-block fit `q * (480 * k) ≤ n`.
  hqn0_le : kstQ m₀ * (480 * kstK m₀) ≤ 9 * m₀
  -- Block-indexing fit `k * q ≤ n` (in fact `500 * k * q < n`).
  hkq_lt : 500 * (kstK m₀ * kstQ m₀) < 9 * m₀
  -- `x`-degree lies in `[2n / 13, n / 3]`.
  hdx_lo : 2 * (9 * m₀) ≤ 13 * (kstQ m₀ * (160 * kstK m₀))
  -- Upper bound on `x`-degree `3 * dx ≤ n`.
  hdx_hi : 3 * (kstQ m₀ * (160 * kstK m₀)) ≤ 9 * m₀
  -- Pairwise distance bound `(q - k) * (64 * k) ≥ ⌈n / 16⌉`.
  hdist_ge : (9 * m₀ + 15) / 16 ≤ (kstQ m₀ - kstK m₀) * (64 * kstK m₀)
  -- `k < q` and `q < n`.
  hk_lt_q : kstK m₀ < kstQ m₀
  -- `q < n`.
  hq_lt_n : kstQ m₀ < 9 * m₀
  -- `q < 3 ^ (k + 1)` (used in Claim 15).
  hq_lt_three_pow : (kstQ m₀ : ℝ) < 3 ^ (kstK m₀ + 1)
  -- Shift parameter satisfies `n ≤ ℓ`.
  hn_le_ell : 9 * m₀ ≤ kstEll m₀

/-- Construct the verified `KST16ParamSpec m₀` whenever `kstN0 ≤ 9 * m₀`. -/
theorem mkKST16ParamSpec {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀) : KST16ParamSpec m₀ := by
  set n := 9 * m₀
  have hlog : (100 : ℝ) < Real.log (n : ℝ) := hundred_lt_log_of_ge_kstN0 hn
  have hsmall : 1000000 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := log_sq_small_of_ge_kstN0 hn
  have hk_ge : 100 ≤ kstK m₀ := by
    unfold kstK
    exact Nat.le_floor hlog.le
  have hk_le_log : (kstK m₀ : ℝ) ≤ Real.log (n : ℝ) :=
    Nat.floor_le (by linarith)
  have hlog_lt_k1 : Real.log (n : ℝ) < (kstK m₀ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk_ratio : (99 / 100 : ℝ) * Real.log (n : ℝ) ≤ (kstK m₀ : ℝ) := by
    linarith
  set x : ℝ := (n : ℝ) / (1000 * Real.log (n : ℝ))
  have hx2 : 2 ≤ Nat.floor x := by
    refine Nat.le_floor ?_
    have hden : (0 : ℝ) < 1000 * Real.log (n : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    push_cast
    linarith
  obtain ⟨q₀, hq₀p, hmq₀, hq₀lt, _, hq₀_2x⟩ := bertrand_strict_double hx2
  have hq_spec := Nat.find_spec (p := fun q => Nat.Prime q ∧ Nat.floor x < q) ⟨q₀, hq₀p, hmq₀⟩
  have hq_min : kstQ m₀ ≤ q₀ := by
    have heq : kstQ m₀ = Nat.find (p := fun q => Nat.Prime q ∧ Nat.floor x < q) ⟨q₀, hq₀p, hmq₀⟩ := by
      simp [kstQ, hn, n, x]
    rw [heq]
    exact Nat.find_min' _ ⟨hq₀p, hmq₀⟩
  have hq_eq : kstQ m₀ = Nat.find (p := fun q => Nat.Prime q ∧ Nat.floor x < q) ⟨q₀, hq₀p, hmq₀⟩ := by
    simp [kstQ, hn, n, x]
  have hq_prime : Nat.Prime (kstQ m₀) := hq_eq ▸ hq_spec.1
  have hq_gt_fl : Nat.floor x < kstQ m₀ := hq_eq ▸ hq_spec.2
  have hq_gt : x < (kstQ m₀ : ℝ) := by
    have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (Nat.floor x : ℝ) + 1 ≤ (kstQ m₀ : ℝ) := by exact_mod_cast (by omega : Nat.floor x + 1 ≤ kstQ m₀)
    exact h1.trans_le h2
  have hq_lt : (kstQ m₀ : ℝ) < 2 * x := by
    have h1 : (kstQ m₀ : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq_min
    exact h1.trans_lt hq₀_2x
  have hq_mul_log_lt : (kstQ m₀ : ℝ) * Real.log (n : ℝ) < (n : ℝ) / 500 := by
    have hden : (0 : ℝ) < 1000 * Real.log (n : ℝ) := by positivity
    have h1 : (kstQ m₀ : ℝ) < (n : ℝ) / (500 * Real.log (n : ℝ)) := by
      have : 2 * x = (n : ℝ) / (500 * Real.log (n : ℝ)) := by dsimp only [x]; ring
      linarith
    have hpos : (0 : ℝ) < 500 * Real.log (n : ℝ) := by positivity
    have h2 := (lt_div_iff₀ hpos).mp h1
    linarith
  have hq_mul_log_gt : (n : ℝ) / 1000 < (kstQ m₀ : ℝ) * Real.log (n : ℝ) := by
    have hpos : (0 : ℝ) < 1000 * Real.log (n : ℝ) := by positivity
    have h2 := (div_lt_iff₀ hpos).mp hq_gt
    linarith
  have hkq_lt_R : 500 * ((kstK m₀ : ℝ) * (kstQ m₀ : ℝ)) < (n : ℝ) := by
    have h1 : (kstK m₀ : ℝ) * (kstQ m₀ : ℝ) ≤ Real.log (n : ℝ) * (kstQ m₀ : ℝ) :=
      mul_le_mul_of_nonneg_right hk_le_log (Nat.cast_nonneg _)
    linarith
  have hkq_lt : 500 * (kstK m₀ * kstQ m₀) < n := by
    exact_mod_cast hkq_lt_R
  have hqn0_le : kstQ m₀ * (480 * kstK m₀) ≤ n := by
    have hmul : kstQ m₀ * (480 * kstK m₀) = 480 * (kstK m₀ * kstQ m₀) := by ring
    omega
  have hdx_hi : 3 * (kstQ m₀ * (160 * kstK m₀)) ≤ n := by
    have hmul : 3 * (kstQ m₀ * (160 * kstK m₀)) = 480 * (kstK m₀ * kstQ m₀) := by ring
    omega
  have hdx_lo_R : 2 * (n : ℝ) ≤ 13 * ((kstQ m₀ : ℝ) * (160 * (kstK m₀ : ℝ))) := by
    have h1 : (99 / 100 : ℝ) * ((kstQ m₀ : ℝ) * Real.log (n : ℝ)) ≤
        (kstQ m₀ : ℝ) * (kstK m₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_ratio (Nat.cast_nonneg (kstQ m₀))
      linarith
    nlinarith
  have hdx_lo : 2 * n ≤ 13 * (kstQ m₀ * (160 * kstK m₀)) := by
    exact_mod_cast hdx_lo_R
  have hk_lt_q_R : (kstK m₀ : ℝ) < (kstQ m₀ : ℝ) := by
    have h1 : (kstK m₀ : ℝ) * (1000 * Real.log (n : ℝ)) ≤ 1000 * (Real.log (n : ℝ)) ^ 2 := by
      nlinarith
    have h2 : 1000 * (Real.log (n : ℝ)) ^ 2 < (n : ℝ) := by linarith
    have h3 : (kstK m₀ : ℝ) < (n : ℝ) / (1000 * Real.log (n : ℝ)) :=
      (lt_div_iff₀ (by positivity)).mpr (h1.trans_lt h2)
    exact h3.trans hq_gt
  have hk_lt_q : kstK m₀ < kstQ m₀ := by exact_mod_cast hk_lt_q_R
  have hq_lt_n : kstQ m₀ < n := by
    have hpos : 1 ≤ kstK m₀ := by omega
    nlinarith
  have hdist_R : ((n + 15 : ℕ) : ℝ) / 16 ≤ ((kstQ m₀ - kstK m₀ : ℕ) : ℝ) * (64 * (kstK m₀ : ℝ)) := by
    rw [Nat.cast_sub hk_lt_q.le]
    have h1 : (99 / 100 : ℝ) * ((kstQ m₀ : ℝ) * Real.log (n : ℝ)) ≤
        (kstQ m₀ : ℝ) * (kstK m₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_ratio (Nat.cast_nonneg (kstQ m₀))
      linarith
    have h2 : (kstK m₀ : ℝ) * (kstK m₀ : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      have hsq := mul_le_mul hk_le_log hk_le_log (Nat.cast_nonneg _) (by linarith)
      simpa [sq] using hsq
    have hn_ge_100k : (100000 : ℝ) ≤ (n : ℝ) := by
      have h100k : 100000 ≤ kstN0 := by norm_num [kstN0]
      exact_mod_cast h100k.trans hn
    have hexpand : ((kstQ m₀ : ℝ) - (kstK m₀ : ℝ)) * (64 * (kstK m₀ : ℝ)) =
        64 * ((kstQ m₀ : ℝ) * (kstK m₀ : ℝ)) - 64 * ((kstK m₀ : ℝ) * (kstK m₀ : ℝ)) := by ring
    rw [hexpand]
    push_cast
    linarith
  have hdist_ge : (n + 15) / 16 ≤ (kstQ m₀ - kstK m₀) * (64 * kstK m₀) := by
    have hdiv : (((n + 15) / 16 : ℕ) : ℝ) ≤ ((n + 15 : ℕ) : ℝ) / 16 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (n + 15) 16
    exact_mod_cast (hdiv.trans hdist_R)
  have hq_lt_three_pow : (kstQ m₀ : ℝ) < 3 ^ (kstK m₀ + 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h0n : 0 < n := lt_of_lt_of_le (by norm_num [kstN0] : 0 < kstN0) hn
      exact_mod_cast h0n
    have h1 : (kstQ m₀ : ℝ) < (n : ℝ) := by exact_mod_cast hq_lt_n
    have h2 : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
    have h3 : Real.exp (Real.log (n : ℝ)) < Real.exp ((kstK m₀ + 1 : ℕ) : ℝ) :=
      Real.exp_lt_exp.mpr (by push_cast; linarith)
    have h4 : Real.exp ((kstK m₀ + 1 : ℕ) : ℝ) < 3 ^ (kstK m₀ + 1) := by
      rw [show ((kstK m₀ + 1 : ℕ) : ℝ) = ((kstK m₀ + 1 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (Nat.succ_ne_zero _)
    exact h1.trans (h2 ▸ h3.trans h4)
  have hn_le_ell : n ≤ kstEll m₀ := by
    unfold kstEll
    refine Nat.le_floor ?_
    have hq2 : 2 ≤ kstQ m₀ := hq_prime.two_le
    have hlogq_pos : 0 < Real.log (kstQ m₀ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < kstQ m₀))
    have hlogq_le : Real.log (kstQ m₀ : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hq_lt_n.le)
    have hden_pos : 0 < 32 * (kstK m₀ : ℝ) * Real.log (kstQ m₀ : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hprod : 32 * (kstK m₀ : ℝ) * Real.log (kstQ m₀ : ℝ) ≤ 32 * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : (kstK m₀ : ℝ) * Real.log (kstQ m₀ : ℝ) ≤ Real.log (n : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul hk_le_log hlogq_le hlogq_pos.le (by linarith)
      nlinarith
    have h32 : 32 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by linarith
    nlinarith
  exact ⟨hn, hk_ge, hq_prime, hq_gt, hq_lt, hqn0_le, hkq_lt, hdx_lo, hdx_hi, hdist_ge,
    hk_lt_q, hq_lt_n, hq_lt_three_pow, hn_le_ell⟩

end Parameters

/-! ## Section 2: Greedy Monomial Code `M_{Z_i}` via Elementary Exponential Markov (`Prop. 14`) -/

section GreedyCode

/-- Exact powerset moment-generating identity: `∑ S ∈ U.powerset, a ^ S.card = (1 + a) ^ U.card`. -/
theorem sum_powerset_pow_card {α : Type*} [DecidableEq α] (U : Finset α) (a : ℝ) :
    ∑ S ∈ U.powerset, a ^ S.card = (1 + a) ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem hx, pow_succ]
      · rw [ih, Finset.sum_image]
        · have hterm : ∀ t ∈ s.powerset, a ^ (insert x t).card = a ^ t.card * a := by
            intro t ht
            have hxt : x ∉ t := fun hm => hx (Finset.mem_powerset.mp ht hm)
            rw [Finset.card_insert_of_notMem hxt, pow_succ]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ih]
          ring
        · intro t₁ ht₁ t₂ ht₂ heq
          have hx1 : x ∉ t₁ := fun hm => hx (Finset.mem_powerset.mp ht₁ hm)
          have hx2 : x ∉ t₂ := fun hm => hx (Finset.mem_powerset.mp ht₂ hm)
          have := congrArg (fun u => u.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact hx (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self x u))

/-- Exponential Markov upper tail bound on `U.powerset` for `a ≥ 1`. -/
theorem card_powerset_ge_le {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ) {a : ℝ}
    (ha : 1 ≤ a) :
    ((U.powerset.filter fun S => r ≤ S.card).card : ℝ) * a ^ r ≤ (1 + a) ^ U.card := by
  have h1 : ∑ S ∈ U.powerset.filter fun S => r ≤ S.card, a ^ r ≤
      ∑ S ∈ U.powerset.filter fun S => r ≤ S.card, a ^ S.card :=
    Finset.sum_le_sum fun S hS =>
      pow_le_pow_right₀ ha (Finset.mem_filter.mp hS).2
  have h2 : ∑ S ∈ U.powerset.filter fun S => r ≤ S.card, a ^ S.card ≤
      ∑ S ∈ U.powerset, a ^ S.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact (h1.trans h2).trans_eq (sum_powerset_pow_card U a)

/-- Exponential Markov lower tail bound on `U.powerset` for `0 < a ≤ 1`. -/
theorem card_powerset_le_le {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ((U.powerset.filter fun S => S.card ≤ r).card : ℝ) * a ^ r ≤ (1 + a) ^ U.card := by
  have h1 : ∑ S ∈ U.powerset.filter fun S => S.card ≤ r, a ^ r ≤
      ∑ S ∈ U.powerset.filter fun S => S.card ≤ r, a ^ S.card :=
    Finset.sum_le_sum fun S hS =>
      pow_le_pow_of_le_one ha0.le ha1 (Finset.mem_filter.mp hS).2
  have h2 : ∑ S ∈ U.powerset.filter fun S => S.card ≤ r, a ^ S.card ≤
      ∑ S ∈ U.powerset, a ^ S.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact (h1.trans h2).trans_eq (sum_powerset_pow_card U a)

/-- Exact count of subsets `γ ⊆ U` with `r ≤ (γ ∩ η).card` when `η ⊆ U`:
factors as `2 ^ (U.card - η.card) * (η.powerset.filter (r ≤ card)).card`. -/
theorem card_powerset_inter_ge {α : Type*} [DecidableEq α] {U η : Finset α} (hη : η ⊆ U) (r : ℕ) :
    (U.powerset.filter fun γ => r ≤ (γ ∩ η).card).card =
      2 ^ (U.card - η.card) * (η.powerset.filter fun T => r ≤ T.card).card := by
  let A := (U \ η).powerset
  let B := η.powerset.filter fun T => r ≤ T.card
  let f : Finset α × Finset α → Finset α := fun p => p.1 ∪ p.2
  have hbij : Finset.image f (A ×ˢ B) = U.powerset.filter fun γ => r ≤ (γ ∩ η).card := by
    ext γ
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      A, B, f, Prod.exists]
    constructor
    · rintro ⟨S, T, ⟨hS, hT, hTr⟩, rfl⟩
      have hdisj : S ∩ η = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        (Finset.mem_sdiff.mp (hS (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
      have hinter : (S ∪ T) ∩ η = T := by
        rw [Finset.union_inter_distrib_right, hdisj, Finset.empty_union,
          Finset.inter_eq_left.mpr hT]
      refine ⟨Finset.union_subset (hS.trans Finset.sdiff_subset) (hT.trans hη), ?_⟩
      rwa [hinter]
    · rintro ⟨hγU, hγr⟩
      refine ⟨γ \ η, γ ∩ η, ⟨Finset.sdiff_subset_sdiff hγU (le_refl _),
        Finset.inter_subset_right, hγr⟩, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
  have hinj : Set.InjOn f (A ×ˢ B : Finset (Finset α × Finset α)) := by
    rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
      A, B] at h1 h2
    have hd1 : S₁ ∩ η = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Finset.mem_sdiff.mp (h1.1 (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
    have hd2 : S₂ ∩ η = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Finset.mem_sdiff.mp (h2.1 (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
    have hT : T₁ = T₂ := by
      have := congrArg (fun u => u ∩ η) heq
      dsimp only [f] at this
      rwa [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hd1, hd2,
        Finset.empty_union, Finset.empty_union, Finset.inter_eq_left.mpr h1.2.1,
        Finset.inter_eq_left.mpr h2.2.1] at this
    have hS : S₁ = S₂ := by
      have := congrArg (fun u => u \ η) heq
      dsimp only [f] at this
      have hs1 : (S₁ ∪ T₁) \ η = S₁ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxS | hxT, hxη⟩
          · exact hxS
          · exact absurd (h1.2.1 hxT) hxη
        · intro hxS
          exact ⟨Or.inl hxS, (Finset.mem_sdiff.mp (h1.1 hxS)).2⟩
      have hs2 : (S₂ ∪ T₂) \ η = S₂ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxS | hxT, hxη⟩
          · exact hxS
          · exact absurd (h2.2.1 hxT) hxη
        · intro hxS
          exact ⟨Or.inl hxS, (Finset.mem_sdiff.mp (h2.1 hxS)).2⟩
      rwa [hs1, hs2] at this
    exact Prod.ext hS hT
  rw [← hbij, Finset.card_image_of_injOn hinj, Finset.card_product]
  simp only [A, B, Finset.card_powerset, Finset.card_sdiff, Finset.inter_eq_left.mpr hη]

/-- **Claim 15 Hoeffding-Tight Overlap Bound:** For `|η| = 160 * k`, the fraction of subsets
`T ⊆ η` with `|T| ≥ 96 * k` is at most `(3125 / 3456) ^ (32 * k) ≤ exp(-(16 / 5) * k) <
(1 / 25) ^ k`. -/
theorem claim15_hoeffding_overlap_bound {α : Type*} [DecidableEq α] {η : Finset α} {k : ℕ}
    (hη : η.card = 160 * k) :
    ((η.powerset.filter fun T => 96 * k ≤ T.card).card : ℝ) / (2 ^ (160 * k) : ℝ) ≤
      (3125 / 3456 : ℝ) ^ (32 * k) ∧
    (3125 / 3456 : ℝ) ^ (32 * k) ≤ Real.exp (-(16 / 5 : ℝ) * (k : ℝ)) ∧
    (3125 / 3456 : ℝ) ^ (32 * k) ≤ (1 / 25 : ℝ) ^ k := by
  have hmk := card_powerset_ge_le η (96 * k) (a := (3 / 2 : ℝ)) (by norm_num)
  rw [hη] at hmk
  have hfrac : ((η.powerset.filter fun T => 96 * k ≤ T.card).card : ℝ) / (2 ^ (160 * k) : ℝ) ≤
      (3125 / 3456 : ℝ) ^ (32 * k) := by
    rw [div_le_iff₀ (by positivity)]
    have hpow : (3125 / 3456 : ℝ) ^ (32 * k) * (2 : ℝ) ^ (160 * k) * (3 / 2 : ℝ) ^ (96 * k) =
        (1 + (3 / 2 : ℝ)) ^ (160 * k) := by
      calc (3125 / 3456 : ℝ) ^ (32 * k) * (2 : ℝ) ^ (160 * k) * (3 / 2 : ℝ) ^ (96 * k)
          = ((3125 / 3456 : ℝ) * 2 ^ 5 * (3 / 2 : ℝ) ^ 3) ^ (32 * k) := by
              rw [show 160 * k = 5 * (32 * k) by ring, show 96 * k = 3 * (32 * k) by ring,
                pow_mul (2 : ℝ), pow_mul (3 / 2 : ℝ), ← mul_pow, ← mul_pow]
        _ = ((5 / 2 : ℝ) ^ 5) ^ (32 * k) := by norm_num
        _ = (1 + (3 / 2 : ℝ)) ^ (160 * k) := by
              rw [← pow_mul, show 5 * (32 * k) = 160 * k by ring]; norm_num
    have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (96 * k) := by positivity
    nlinarith
  have h25 : (3125 / 3456 : ℝ) ^ (32 * k) ≤ (1 / 25 : ℝ) ^ k := by
    rw [show 32 * k = 32 * k from rfl, pow_mul]
    refine pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hexp : (3125 / 3456 : ℝ) ^ (32 * k) ≤ Real.exp (-(16 / 5 : ℝ) * (k : ℝ)) := by
    have hstep : (3125 / 3456 : ℝ) ^ 32 ≤ Real.exp (-(16 / 5 : ℝ)) := by
      have he1 : Real.exp 1 < (2718281829 / 1000000000 : ℝ) :=
        lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he16 : (Real.exp (16 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 16 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hbd5 : (Real.exp (16 / 5 : ℝ)) ^ 5 ≤ (3456 / 3125 : ℝ) ^ 160 := by
        rw [he16]
        have h1 : (Real.exp 1) ^ 16 ≤ (2718281829 / 1000000000 : ℝ) ^ 16 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 16
        have h2 : (2718281829 / 1000000000 : ℝ) ^ 16 ≤ (3456 / 3125 : ℝ) ^ 160 := by
          have hbase : (2718281829 / 1000000000 : ℝ) ≤ (3456 / 3125 : ℝ) ^ 10 := by norm_num
          calc (2718281829 / 1000000000 : ℝ) ^ 16
              ≤ ((3456 / 3125 : ℝ) ^ 10) ^ 16 := pow_le_pow_left₀ (by positivity) hbase 16
            _ = (3456 / 3125 : ℝ) ^ 160 := by rw [← pow_mul]
        exact h1.trans h2
      have hbd : Real.exp (16 / 5 : ℝ) ≤ (3456 / 3125 : ℝ) ^ 32 := by
        by_contra hgt
        push Not at hgt
        have hlt := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 5 ≠ 0)
        rw [← pow_mul] at hlt
        linarith
      have hpos : 0 < Real.exp (16 / 5 : ℝ) := Real.exp_pos _
      rw [Real.exp_neg]
      have hinv := inv_anti₀ hpos hbd
      calc (3125 / 3456 : ℝ) ^ 32
          = ((3456 / 3125 : ℝ) ^ 32)⁻¹ := by norm_num
        _ ≤ (Real.exp (16 / 5 : ℝ))⁻¹ := hinv
    calc (3125 / 3456 : ℝ) ^ (32 * k)
        = ((3125 / 3456 : ℝ) ^ 32) ^ k := by rw [pow_mul]
      _ ≤ (Real.exp (-(16 / 5 : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hstep k
      _ = Real.exp (-(16 / 5 : ℝ) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  exact ⟨hfrac, hexp, h25⟩

/-- Explicit floor-slack witness for Claim 15: at `k = ⌊ln n⌋ = 20` and `ln n = 20.99`,
the Chernoff exponent `(16 / 15) * k` falls below `1.06 * ln n`, whereas our Hoeffding exponent
`(16 / 5) * k` strictly exceeds `3 * ln n`. -/
theorem claim15_chernoff_floor_slack_witness :
    (16 / 15 : ℚ) * 20 < (106 / 100 : ℚ) * (2099 / 100) ∧
    3 * (2099 / 100 : ℚ) < (16 / 5 : ℚ) * 20 := by
  norm_num

/-- **Claim 15 (`exists_distant_subset_step`):**
For any `k ≥ 1`, `q : ℕ` with `(q : ℝ) < 3 ^ (k + 1)`, and any collection `M` of subsets of
`Fin (480 * k)` of size `160 * k` with `M.card < q`, there exists a subset `γ ⊆ Fin (480 * k)`
of exact cardinality `160 * k` such that `64 * k ≤ (γ \ η).card` for every `η ∈ M` (hence `γ ∉ M`). -/
theorem exists_distant_subset_step {k q : ℕ} (hk : 1 ≤ k) (hq : (q : ℝ) < 3 ^ (k + 1))
    (M : Finset (Finset (Fin (480 * k))))
    (hMcard : M.card < q) (hMsz : ∀ η ∈ M, η.card = 160 * k) :
    ∃ γ : Finset (Fin (480 * k)), γ.card = 160 * k ∧ ∀ η ∈ M, 64 * k ≤ (γ \ η).card := by
  classical
  let U : Finset (Fin (480 * k)) := Finset.univ
  have hUcard : U.card = 480 * k := by simp [U]
  let badSmall := U.powerset.filter fun γ => γ.card < 160 * k
  let badOverlap : Finset (Fin (480 * k)) → Finset (Finset (Fin (480 * k))) := fun η =>
    U.powerset.filter fun γ => 96 * k ≤ (γ ∩ η).card
  let badAll := badSmall ∪ M.biUnion badOverlap
  have hsmall_bd : (badSmall.card : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (480 * k) := by
    have hsub : badSmall ⊆ U.powerset.filter fun γ => γ.card ≤ 160 * k := by
      intro γ hγ
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2.le⟩
    have hmk := card_powerset_le_le U (160 * k) (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rw [hUcard] at hmk
    have hle1 : (badSmall.card : ℝ) ≤ (27 / 32 : ℝ) ^ (160 * k) * (2 : ℝ) ^ (480 * k) := by
      have hcard_le : (badSmall.card : ℝ) ≤
          ((U.powerset.filter fun γ => γ.card ≤ 160 * k).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hmul : (27 / 32 : ℝ) ^ (160 * k) * (2 : ℝ) ^ (480 * k) * (1 / 2 : ℝ) ^ (160 * k) =
          (1 + (1 / 2 : ℝ)) ^ (480 * k) := by
        calc (27 / 32 : ℝ) ^ (160 * k) * (2 : ℝ) ^ (480 * k) * (1 / 2 : ℝ) ^ (160 * k)
            = ((27 / 32 : ℝ) * 2 ^ 3 * (1 / 2 : ℝ)) ^ (160 * k) := by
                rw [show 480 * k = 3 * (160 * k) by ring, pow_mul (2 : ℝ), ← mul_pow, ← mul_pow]
          _ = ((3 / 2 : ℝ) ^ 3) ^ (160 * k) := by norm_num
          _ = (1 + (1 / 2 : ℝ)) ^ (480 * k) := by
                rw [← pow_mul, show 3 * (160 * k) = 480 * k by ring]; norm_num
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (160 * k) := by positivity
      nlinarith
    have hpow_lt : (27 / 32 : ℝ) ^ (160 * k) < (1 / 2 : ℝ) := by
      have h160 : (27 / 32 : ℝ) ^ 160 < (1 / 2 : ℝ) := by
        have h6 : (27 / 32 : ℝ) ^ 6 < (1 / 2 : ℝ) := by norm_num
        have h6le : (27 / 32 : ℝ) ^ 160 ≤ (27 / 32 : ℝ) ^ 6 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
        exact h6le.trans_lt h6
      have hkle : (27 / 32 : ℝ) ^ (160 * k) ≤ (27 / 32 : ℝ) ^ 160 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by nlinarith)
      exact hkle.trans_lt h160
    exact hle1.trans_lt (mul_lt_mul_of_pos_right hpow_lt (by positivity))
  have hover_bd : ∀ η ∈ M, ((badOverlap η).card : ℝ) ≤ (1 / 25 : ℝ) ^ k * (2 : ℝ) ^ (480 * k) := by
    intro η hη
    have hcnt := card_powerset_inter_ge (Finset.subset_univ η) (96 * k)
    rw [hUcard, hMsz η hη] at hcnt
    have hhoeff := claim15_hoeffding_overlap_bound (hMsz η hη)
    have h1 : ((η.powerset.filter fun T => 96 * k ≤ T.card).card : ℝ) ≤
        (1 / 25 : ℝ) ^ k * (2 : ℝ) ^ (160 * k) :=
      (div_le_iff₀ (by positivity)).mp (hhoeff.1.trans hhoeff.2.2)
    have hcast : ((badOverlap η).card : ℝ) =
        (2 : ℝ) ^ (480 * k - 160 * k) *
          ((η.powerset.filter fun T => 96 * k ≤ T.card).card : ℝ) := by
      exact_mod_cast hcnt
    rw [hcast]
    calc (2 : ℝ) ^ (480 * k - 160 * k) *
            ((η.powerset.filter fun T => 96 * k ≤ T.card).card : ℝ)
        ≤ (2 : ℝ) ^ (480 * k - 160 * k) * ((1 / 25 : ℝ) ^ k * (2 : ℝ) ^ (160 * k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / 25 : ℝ) ^ k * ((2 : ℝ) ^ (480 * k - 160 * k) * (2 : ℝ) ^ (160 * k)) := by ring
      _ = (1 / 25 : ℝ) ^ k * (2 : ℝ) ^ (480 * k) := by
          rw [← pow_add, show 480 * k - 160 * k + 160 * k = 480 * k by omega]
  have hbi_bd : ((M.biUnion badOverlap).card : ℝ) ≤
      (9 / 25 : ℝ) * (2 : ℝ) ^ (480 * k) := by
    have h1 : ((M.biUnion badOverlap).card : ℝ) ≤ ∑ η ∈ M, ((badOverlap η).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ η ∈ M, ((badOverlap η).card : ℝ) ≤
        ∑ _η ∈ M, (1 / 25 : ℝ) ^ k * (2 : ℝ) ^ (480 * k) :=
      Finset.sum_le_sum hover_bd
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hMlt : (M.card : ℝ) < 3 ^ (k + 1) :=
      (Nat.cast_lt.mpr hMcard).trans hq
    have hrat : (3 : ℝ) ^ (k + 1) * (1 / 25 : ℝ) ^ k ≤ 9 / 25 := by
      have hpow : (3 : ℝ) ^ (k + 1) * (1 / 25 : ℝ) ^ k = 3 * (3 / 25 : ℝ) ^ k := by
        rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
      rw [hpow]
      have hle : (3 / 25 : ℝ) ^ k ≤ (3 / 25 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk
      linarith
    calc ((M.biUnion badOverlap).card : ℝ)
        ≤ (M.card : ℝ) * ((1 / 25 : ℝ) ^ k * (2 : ℝ) ^ (480 * k)) := h1.trans h2
      _ ≤ 3 ^ (k + 1) * ((1 / 25 : ℝ) ^ k * (2 : ℝ) ^ (480 * k)) := by
          gcongr
      _ = (3 ^ (k + 1) * (1 / 25 : ℝ) ^ k) * (2 : ℝ) ^ (480 * k) := by ring
      _ ≤ (9 / 25 : ℝ) * (2 : ℝ) ^ (480 * k) := by gcongr
  have hbad_lt : badAll.card < U.powerset.card := by
    have hle : (badAll.card : ℝ) ≤ (badSmall.card : ℝ) + ((M.biUnion badOverlap).card : ℝ) := by
      exact_mod_cast Finset.card_union_le badSmall (M.biUnion badOverlap)
    have hlt_R : (badAll.card : ℝ) < (2 : ℝ) ^ (480 * k) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (480 * k) := by positivity
      linarith
    have hpow_card : (U.powerset.card : ℝ) = (2 : ℝ) ^ (480 * k) := by
      rw [Finset.card_powerset, hUcard]; norm_cast
    exact_mod_cast (hpow_card ▸ hlt_R)
  have hsub_all : badAll ⊆ U.powerset :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  obtain ⟨γ₀, hγ₀_mem, hγ₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hγ₀_ge : 160 * k ≤ γ₀.card := by
    by_contra hlt
    push Not at hlt
    exact hγ₀_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ₀_mem, hlt⟩))
  obtain ⟨γ, hγsub, hγcard⟩ := Finset.exists_subset_card_eq hγ₀_ge
  refine ⟨γ, hγcard, fun η hη => ?_⟩
  have hγ₀_ov : (γ₀ ∩ η).card < 96 * k := by
    by_contra hge
    push Not at hge
    exact hγ₀_not (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨η, hη, Finset.mem_filter.mpr ⟨hγ₀_mem, hge⟩⟩))
  have hγ_ov : (γ ∩ η).card ≤ (γ₀ ∩ η).card :=
    Finset.card_le_card (Finset.inter_subset_inter hγsub Finset.Subset.rfl)
  have hsdiff := Finset.card_sdiff_add_card_inter γ η
  omega

-- Recursive construction of a list of `r ≤ q` pairwise distant `160 * k`-subsets of
-- `Fin (480 * k)` (`Proposition 14`).
private noncomputable def greedyCodeAux (k q : ℕ) (hk : 1 ≤ k) (hq : (q : ℝ) < 3 ^ (k + 1)) :
    (r : ℕ) → r ≤ q →
      { L : List (Finset (Fin (480 * k))) //
        L.length = r ∧
        (∀ γ ∈ L, γ.card = 160 * k) ∧
        (∀ i j : Fin L.length, i ≠ j → 64 * k ≤ (L[i.val] \ L[j.val]).card) }
  | 0, _ => ⟨[], rfl, (fun _ h => nomatch h), (fun i => Fin.elim0 i)⟩
  | r + 1, hr => by
      classical
      obtain ⟨L, hlen, hsz, hdist⟩ := greedyCodeAux k q hk hq r (by omega)
      have hcard_lt : L.toFinset.card < q := by
        have hle := List.toFinset_card_le L
        omega
      have hex := exists_distant_subset_step hk hq L.toFinset hcard_lt
        (fun η hη => hsz η (List.mem_toFinset.mp hη))
      set γ := Classical.choose hex
      have hγ : γ.card = 160 * k ∧ ∀ η ∈ L.toFinset, 64 * k ≤ (γ \ η).card :=
        Classical.choose_spec hex
      refine ⟨γ :: L, by simp [hlen], ?_, ?_⟩
      · intro η hη
        rcases List.mem_cons.mp hη with rfl | htl
        · exact hγ.1
        · exact hsz η htl
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j' =>
                simpa using hγ.2 L[j'.val] (List.mem_toFinset.mpr (List.getElem_mem _))
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                have hd := hγ.2 L[i'.val] (List.mem_toFinset.mpr (List.getElem_mem _))
                have hsz1 : L[i'.val].card = 160 * k := hsz _ (List.getElem_mem _)
                have hsz2 : γ.card = 160 * k := hγ.1
                have hs1 := Finset.card_sdiff_add_card_inter L[i'.val] γ
                have hs2 := Finset.card_sdiff_add_card_inter γ L[i'.val]
                rw [Finset.inter_comm] at hs2
                simpa using (show 64 * k ≤ (L[i'.val] \ γ).card by omega)
            | succ j' =>
                have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
                simpa using hdist i' j' hne

/-- **Proposition 14 (`greedyMonomialCode`):** Canonical family of `q` subsets of `Fin (480 * k)`,
each of size `160 * k`, with pairwise set-difference distance at least `64 * k` whenever `k ≥ 1`
and `q < 3 ^ (k + 1)`. -/
noncomputable def greedyMonomialCode (k q : ℕ) : Fin q → Finset (Fin (480 * k)) :=
  if h : 1 ≤ k ∧ (q : ℝ) < 3 ^ (k + 1) then
    let res := greedyCodeAux k q h.1 h.2 q (le_refl q)
    fun j => res.1[j.val]'(res.2.1.symm ▸ j.isLt)
  else
    fun _ => ∅

/-- Specification of `greedyMonomialCode`: uniform cardinality `160 * k` and pairwise distance
at least `64 * k`. -/
theorem greedyMonomialCode_spec {k q : ℕ} (hk : 1 ≤ k) (hq : (q : ℝ) < 3 ^ (k + 1)) :
    (∀ j : Fin q, (greedyMonomialCode k q j).card = 160 * k) ∧
    (∀ j₁ j₂ : Fin q, j₁ ≠ j₂ →
      64 * k ≤ (greedyMonomialCode k q j₁ \ greedyMonomialCode k q j₂).card) := by
  have h : 1 ≤ k ∧ (q : ℝ) < 3 ^ (k + 1) := ⟨hk, hq⟩
  simp only [greedyMonomialCode, h]
  set res := greedyCodeAux k q h.1 h.2 q (le_refl q)
  refine ⟨fun j => res.2.2.1 _ (List.getElem_mem _), fun j₁ j₂ hne => ?_⟩
  let i₁ : Fin res.1.length := ⟨j₁.val, res.2.1.symm ▸ j₁.isLt⟩
  let i₂ : Fin res.1.length := ⟨j₂.val, res.2.1.symm ▸ j₂.isLt⟩
  have hne' : i₁ ≠ i₂ := fun heq => by
    have hval : i₁.val = i₂.val := congrArg Fin.val heq
    exact hne (Fin.ext hval)
  exact res.2.2.2 i₁ i₂ hne'

end GreedyCode

/-! ## Section 3: Composed `𝔽_q[r]` NW Polynomial Family & Constructive `InVNP` Witness -/

section ComposedNWAndVNP

/-- Evaluate a univariate polynomial with coefficients `c : Fin k → Fin q` at point `i : Fin q`
modulo `q`. -/
def evalPolyMod (q : ℕ) [NeZero q] {k : ℕ} (c : Fin k → Fin q) (i : Fin q) : Fin q :=
  ⟨(∑ t : Fin k, (c t).val * i.val ^ t.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩

-- Link `evalPolyMod` to evaluation in `Polynomial (ZMod q)`.
private noncomputable def coeffToZModPoly (q : ℕ) {k : ℕ} (c : Fin k → Fin q) :
    Polynomial (ZMod q) :=
  ∑ t : Fin k, Polynomial.C ((c t).val : ZMod q) * Polynomial.X ^ t.val

private theorem eval_coeffToZModPoly (q : ℕ) [NeZero q] {k : ℕ} (c : Fin k → Fin q) (i : Fin q) :
    (coeffToZModPoly q c).eval (i.val : ZMod q) = ((evalPolyMod q c i).val : ZMod q) := by
  unfold coeffToZModPoly evalPolyMod
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]

private theorem coeff_coeffToZModPoly (q : ℕ) {k : ℕ} (c : Fin k → Fin q) (t : Fin k) :
    (coeffToZModPoly q c).coeff t.val = ((c t).val : ZMod q) := by
  unfold coeffToZModPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single t]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  · intro s _ hst
    have hne : t.val ≠ s.val := fun h => hst (Fin.ext h.symm)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ t) hnot

private theorem natDegree_coeffToZModPoly_lt (q : ℕ) {k : ℕ} (c : Fin k → Fin q) :
    (coeffToZModPoly q c).natDegree ≤ k - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le t.val).trans (by omega)

/-- **Polynomial Distinctness over `𝔽_q`:** Two distinct coefficient tuples `c₁ ≠ c₂ : Fin k → Fin q`
with `q` prime agree on at most `k - 1` points `i : Fin q`, hence disagree on at least `q - k`
points. -/
theorem evalPolyMod_disagree_ge {q k : ℕ} (hq : Nat.Prime q) [NeZero q]
    {c₁ c₂ : Fin k → Fin q} (hne : c₁ ≠ c₂) :
    q - k ≤ (Finset.univ.filter fun i : Fin q => evalPolyMod q c₁ i ≠ evalPolyMod q c₂ i).card := by
  have : Fact q.Prime := ⟨hq⟩
  let P : Polynomial (ZMod q) := coeffToZModPoly q c₁ - coeffToZModPoly q c₂
  have hPne : P ≠ 0 := by
    intro h0
    apply hne
    funext t
    have hc : P.coeff t.val = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_sub, coeff_coeffToZModPoly, coeff_coeffToZModPoly, sub_eq_zero] at hc
    exact Fin.ext ((ZMod.val_natCast_of_lt (c₁ t).isLt).symm.trans
      ((congrArg ZMod.val hc).trans (ZMod.val_natCast_of_lt (c₂ t).isLt)))
  have hPdeg : P.natDegree ≤ k - 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_coeffToZModPoly_lt q c₁) (natDegree_coeffToZModPoly_lt q c₂))
  let agree := Finset.univ.filter fun i : Fin q => evalPolyMod q c₁ i = evalPolyMod q c₂ i
  have hcard_agree : agree.card ≤ k - 1 := by
    let img : Finset (ZMod q) := agree.image fun i : Fin q => (i.val : ZMod q)
    have hinj : Function.Injective (fun i : Fin q => (i.val : ZMod q)) := fun a b hab =>
      Fin.ext ((ZMod.val_natCast_of_lt a.isLt).symm.trans
        ((congrArg ZMod.val hab).trans (ZMod.val_natCast_of_lt b.isLt)))
    have himg_card : img.card = agree.card := Finset.card_image_of_injective agree hinj
    have hsub : img.val ≤ P.roots := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ img
      · have hcount1 : Multiset.count a img.val = 1 :=
          (Multiset.nodup_iff_count_eq_one.mp img.nodup) a ha
        rw [hcount1]
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        have heq : evalPolyMod q c₁ i = evalPolyMod q c₂ i := (Finset.mem_filter.mp hi).2
        have hroot : P.IsRoot (i.val : ZMod q) := by
          simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, eval_coeffToZModPoly, heq, sub_self]
        exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hPne).mpr hroot)
      · have hcount0 : Multiset.count a img.val = 0 := Multiset.count_eq_zero.mpr ha
        rw [hcount0]; exact Nat.zero_le _
    calc agree.card = img.card := himg_card.symm
      _ = img.val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card hsub
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ k - 1 := hPdeg
  have hcomp : agree.card +
      (Finset.univ.filter fun i : Fin q => evalPolyMod q c₁ i ≠ evalPolyMod q c₂ i).card = q := by
    let disagree := Finset.univ.filter fun i : Fin q => evalPolyMod q c₁ i ≠ evalPolyMod q c₂ i
    have hdisj : Disjoint agree disagree := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : agree ∪ disagree = Finset.univ := by
      ext i; simp only [agree, disagree, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Variable index `(i, r) ↦ i * (480 * k) + r` in `Fin n` when `q * (480 * k) ≤ n`. -/
def blockVarIdx {n q k : ℕ} (hqn0 : q * (480 * k) ≤ n) (i : Fin q) (r : Fin (480 * k)) : Fin n :=
  ⟨i.val * (480 * k) + r.val, by
    have hi := i.isLt; have hr := r.isLt
    calc i.val * (480 * k) + r.val
        < i.val * (480 * k) + 480 * k := Nat.add_lt_add_left hr _
      _ = (i.val + 1) * (480 * k) := by ring
      _ ≤ q * (480 * k) := Nat.mul_le_mul_right _ hi
      _ ≤ n := hqn0⟩

/-- `blockVarIdx` is jointly injective in `(i, r)`. -/
theorem blockVarIdx_inj {n q k : ℕ} (hqn0 : q * (480 * k) ≤ n)
    {i₁ i₂ : Fin q} {r₁ r₂ : Fin (480 * k)}
    (h : blockVarIdx hqn0 i₁ r₁ = blockVarIdx hqn0 i₂ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h
  simp only [blockVarIdx] at hv
  have hkpos : 0 < 480 * k := Nat.pos_of_ne_zero (by intro hz; have := r₁.isLt; omega)
  have hdiv : (i₁.val * (480 * k) + r₁.val) / (480 * k) =
      (i₂.val * (480 * k) + r₂.val) / (480 * k) := congrArg (· / (480 * k)) hv
  rw [Nat.mul_comm i₁.val, Nat.mul_comm i₂.val, Nat.mul_add_div hkpos, Nat.mul_add_div hkpos,
    Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, add_zero, add_zero] at hdiv
  have hi : i₁ = i₂ := Fin.ext hdiv
  subst hi
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Composed NW monomial `m_c` on `Fin n`: union over `i : Fin q` of `blockVarIdx hqn0 i '' γ(h_c(i))`. -/
def composedMono {n q k : ℕ} [NeZero q] (hqn0 : q * (480 * k) ≤ n)
    (γ : Fin q → Finset (Fin (480 * k))) (c : Fin k → Fin q) : Finset (Fin n) :=
  Finset.univ.biUnion fun i : Fin q => (γ (evalPolyMod q c i)).image (blockVarIdx hqn0 i)

/-- Exact degree `q * (160 * k)` of each composed NW monomial `composedMono`. -/
theorem composedMono_card {n q k : ℕ} [NeZero q] (hqn0 : q * (480 * k) ≤ n)
    (γ : Fin q → Finset (Fin (480 * k))) (hγsz : ∀ j, (γ j).card = 160 * k)
    (c : Fin k → Fin q) :
    (composedMono hqn0 γ c).card = q * (160 * k) := by
  unfold composedMono
  rw [Finset.card_biUnion]
  · simp_rw [Finset.card_image_of_injective _ (fun a b h => (blockVarIdx_inj hqn0 h).2), hγsz]
    simp
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hv2
    exact hne (blockVarIdx_inj hqn0 heq).1.symm

/-- **Claim 16 (`composedMono_dist`):** Any two distinct composed NW monomials `c₁ ≠ c₂` have
set-difference distance at least `(q - k) * (64 * k)`. -/
theorem composedMono_dist {n q k : ℕ} (hq : Nat.Prime q) [NeZero q] (hqn0 : q * (480 * k) ≤ n)
    (γ : Fin q → Finset (Fin (480 * k)))
    (hγdist : ∀ j₁ j₂ : Fin q, j₁ ≠ j₂ → 64 * k ≤ (γ j₁ \ γ j₂).card)
    {c₁ c₂ : Fin k → Fin q} (hne : c₁ ≠ c₂) :
    (q - k) * (64 * k) ≤ (composedMono hqn0 γ c₁ \ composedMono hqn0 γ c₂).card := by
  let diffI := Finset.univ.filter fun i : Fin q => evalPolyMod q c₁ i ≠ evalPolyMod q c₂ i
  let subSet : Finset (Fin n) := diffI.biUnion fun i =>
    (γ (evalPolyMod q c₁ i) \ γ (evalPolyMod q c₂ i)).image (blockVarIdx hqn0 i)
  have hsub : subSet ⊆ composedMono hqn0 γ c₁ \ composedMono hqn0 γ c₂ := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hvi
    rw [Finset.mem_sdiff] at hr ⊢
    refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hr.1⟩, ?_⟩
    intro hmem
    obtain ⟨i', _, hvi'⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hvi'
    obtain ⟨rfl, rfl⟩ := blockVarIdx_inj hqn0 heq
    exact hr.2 hr'
  have hcard_sub : subSet.card = ∑ i ∈ diffI, (γ (evalPolyMod q c₁ i) \ γ (evalPolyMod q c₂ i)).card := by
    unfold subSet
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ (fun a b h => (blockVarIdx_inj hqn0 h).2)
    · intro i₁ _ i₂ _ hne_i
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hv2
      exact hne_i (blockVarIdx_inj hqn0 heq).1.symm
  calc (q - k) * (64 * k)
      ≤ diffI.card * (64 * k) := Nat.mul_le_mul_right _ (evalPolyMod_disagree_ge hq hne)
    _ = ∑ _i ∈ diffI, 64 * k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ diffI, (γ (evalPolyMod q c₁ i) \ γ (evalPolyMod q c₂ i)).card :=
        Finset.sum_le_sum fun i hi => hγdist _ _ (Finset.mem_filter.mp hi).2
    _ = subSet.card := hcard_sub.symm
    _ ≤ (composedMono hqn0 γ c₁ \ composedMono hqn0 γ c₂).card := Finset.card_le_card hsub

/-- Block-indexed `y`-variable position `(t, v) ↦ t * q + v` in `Fin n` when `k * q ≤ n`. -/
def betaVarIdx {n q k : ℕ} (hkq : k * q ≤ n) (t : Fin k) (v : Fin q) : Fin n :=
  ⟨t.val * q + v.val, by
    have ht := t.isLt; have hv := v.isLt
    calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left hv _
      _ = (t.val + 1) * q := by ring
      _ ≤ k * q := Nat.mul_le_mul_right q ht
      _ ≤ n := hkq⟩

/-- `betaVarIdx` is jointly injective in `(t, v)`. -/
theorem betaVarIdx_inj {n q k : ℕ} (hkq : k * q ≤ n)
    {t₁ t₂ : Fin k} {v₁ v₂ : Fin q}
    (h : betaVarIdx hkq t₁ v₁ = betaVarIdx hkq t₂ v₂) : t₁ = t₂ ∧ v₁ = v₂ := by
  have hv := congrArg Fin.val h
  simp only [betaVarIdx] at hv
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro hz; have := v₁.isLt; omega)
  have hdiv : (t₁.val * q + v₁.val) / q = (t₂.val * q + v₂.val) / q := congrArg (· / q) hv
  rw [Nat.mul_comm t₁.val, Nat.mul_comm t₂.val, Nat.mul_add_div hqpos, Nat.mul_add_div hqpos,
    Nat.div_eq_of_lt v₁.isLt, Nat.div_eq_of_lt v₂.isLt, add_zero, add_zero] at hdiv
  have ht : t₁ = t₂ := Fin.ext hdiv
  subst ht
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Block-indexed degree-`k` `y`-monomial `β_c` for `c : Fin k → Fin q`. -/
def betaMono {n q k : ℕ} (hkq : k * q ≤ n) (c : Fin k → Fin q) : Finset (Fin n) :=
  Finset.univ.image fun t : Fin k => betaVarIdx hkq t (c t)

/-- `betaMono` has exact cardinality `k`. -/
theorem betaMono_card {n q k : ℕ} (hkq : k * q ≤ n) (c : Fin k → Fin q) :
    (betaMono hkq c).card = k := by
  unfold betaMono
  rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => (betaVarIdx_inj hkq h).1),
    Finset.card_univ, Fintype.card_fin]

/-- `betaMono` is injective in `c : Fin k → Fin q`. -/
theorem betaMono_injective {n q k : ℕ} (hkq : k * q ≤ n) :
    Function.Injective (betaMono hkq) := by
  intro c₁ c₂ heq
  funext t
  have hm : betaVarIdx hkq t (c₁ t) ∈ betaMono hkq c₂ :=
    heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
  obtain ⟨t', _, h⟩ := Finset.mem_image.mp hm
  obtain ⟨rfl, hv⟩ := betaVarIdx_inj hkq h
  exact hv.symm

/-- Universal ring evaluation of the inner polynomial `F_n(w, z)` given `w, z : Fin n → S`. -/
def kstInnerEval {S : Type} [CommRing S] {n q k : ℕ} [NeZero q]
    (hkq : k * q ≤ n) (hqn0 : q * (480 * k) ≤ n)
    (γ : Fin q → Finset (Fin (480 * k))) (w z : Fin n → S) : S :=
  ∑ c : Fin k → Fin q,
    (∏ t : Fin k, w (betaVarIdx hkq t (c t))) *
      (∏ i : Fin q, ∏ r ∈ γ (evalPolyMod q c i), z (blockVarIdx hqn0 i r))

/-- Universal ring evaluation of the full `30 * m₀`-variate KST '16 polynomial `f_n(u, y, x)`. -/
def kstFullEval {S : Type} [CommRing S] {m₀ q k : ℕ} [NeZero q]
    (hkq : k * q ≤ 9 * m₀) (hqn0 : q * (480 * k) ≤ 9 * m₀)
    (γ : Fin q → Finset (Fin (480 * k))) (X : Fin (30 * m₀) → S) : S :=
  ∑ A ∈ (Finset.univ : Finset (Fin (10 * m₀))).powersetCard (9 * m₀),
    if hA : A.card = 9 * m₀ then
      let emb := A.orderEmbOfFin hA
      (∏ j ∈ A, X (uIdx m₀ j)) *
        kstInnerEval hkq hqn0 γ (fun r => X (yIdx m₀ (emb r))) (fun r => X (xIdx m₀ (emb r)))
    else 0

/-- Ring homomorphisms commute with `kstInnerEval`. -/
theorem map_kstInnerEval {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    {n q k : ℕ} [NeZero q] (hkq : k * q ≤ n) (hqn0 : q * (480 * k) ≤ n)
    (γ : Fin q → Finset (Fin (480 * k))) (w z : Fin n → S) :
    φ (kstInnerEval hkq hqn0 γ w z) = kstInnerEval hkq hqn0 γ (φ ∘ w) (φ ∘ z) := by
  unfold kstInnerEval
  simp only [map_sum, map_mul, map_prod, Function.comp_apply]

/-- Ring homomorphisms commute with `kstFullEval`. -/
theorem map_kstFullEval {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    {m₀ q k : ℕ} [NeZero q] (hkq : k * q ≤ 9 * m₀) (hqn0 : q * (480 * k) ≤ 9 * m₀)
    (γ : Fin q → Finset (Fin (480 * k))) (X : Fin (30 * m₀) → S) :
    φ (kstFullEval hkq hqn0 γ X) = kstFullEval hkq hqn0 γ (φ ∘ X) := by
  unfold kstFullEval
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs with hA
  · rw [map_mul, map_prod, map_kstInnerEval]
    rfl
  · exact map_zero φ

/-- The canonical KST '16 formal polynomial `f_n ∈ R[u, y, x]` on `30 * m₀` variables for any
`m₀` with `kstN0 ≤ 9 * m₀`. -/
noncomputable def kstTargetPoly (R : Type) [CommRing R] (m₀ : ℕ) (hn : kstN0 ≤ 9 * m₀) :
    MvPolynomial (Fin (30 * m₀)) R :=
  let P := mkKST16ParamSpec hn
  have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
  kstFullEval (by have := P.hkq_lt; omega) P.hqn0_le
    (greedyMonomialCode (kstK m₀) (kstQ m₀)) MvPolynomial.X

/-- **Homogeneity and Multilinearity of `kstTargetPoly`:**
`kstTargetPoly R m₀ hn` is homogeneous of exact degree `9 * m₀ + kstK m₀ + kstQ m₀ * (160 * kstK m₀)`
(which is `Θ(n)`) and multilinear in all `30 * m₀` variables over every commutative ring `R`. -/
theorem kstTargetPoly_isHomogeneous_and_multilinear (R : Type) [CommRing R]
    (m₀ : ℕ) (hn : kstN0 ≤ 9 * m₀) :
    (kstTargetPoly R m₀ hn).IsHomogeneous
      (9 * m₀ + kstK m₀ + kstQ m₀ * (160 * kstK m₀)) ∧
    ∀ μ ∈ (kstTargetPoly R m₀ hn).support, ∀ v : Fin (30 * m₀), μ v ≤ 1 := by
  classical
  let P := mkKST16ParamSpec hn
  have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
  let hkq : kstK m₀ * kstQ m₀ ≤ 9 * m₀ := by have := P.hkq_lt; omega
  let γ := greedyMonomialCode (kstK m₀) (kstQ m₀)
  have hγspec := greedyMonomialCode_spec (by have := P.hk_ge; omega) P.hq_lt_three_pow
  have hterm_mono : ∀ (A : Finset (Fin (10 * m₀))) (hA : A.card = 9 * m₀)
      (c : Fin (kstK m₀) → Fin (kstQ m₀)),
      let emb := A.orderEmbOfFin hA
      (∏ j ∈ A, (MvPolynomial.X (uIdx m₀ j) : MvPolynomial (Fin (30 * m₀)) R)) *
        ((∏ t : Fin (kstK m₀), MvPolynomial.X (yIdx m₀ (emb (betaVarIdx hkq t (c t))))) *
          (∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c i),
            MvPolynomial.X (xIdx m₀ (emb (blockVarIdx P.hqn0_le i r))))) =
        MvPolynomial.monomial (subsetMono
          (A.image (uIdx m₀) ∪
            (betaMono hkq c).image (fun p => yIdx m₀ (emb p)) ∪
            (composedMono P.hqn0_le γ c).image (fun p => xIdx m₀ (emb p)))) (1 : R) := by
    intro A hA c emb
    have hu : (∏ j ∈ A, (MvPolynomial.X (uIdx m₀ j) : MvPolynomial (Fin (30 * m₀)) R)) =
        ∏ v ∈ A.image (uIdx m₀), MvPolynomial.X v :=
      (Finset.prod_image fun a _ b _ h => uIdx_inj h).symm
    have hy : (∏ t : Fin (kstK m₀),
        (MvPolynomial.X (yIdx m₀ (emb (betaVarIdx hkq t (c t)))) : MvPolynomial (Fin (30 * m₀)) R)) =
        ∏ v ∈ (betaMono hkq c).image (fun p => yIdx m₀ (emb p)), MvPolynomial.X v := by
      have h1 : (∏ p ∈ betaMono hkq c,
          (MvPolynomial.X (yIdx m₀ (emb p)) : MvPolynomial (Fin (30 * m₀)) R)) =
          ∏ t : Fin (kstK m₀), MvPolynomial.X (yIdx m₀ (emb (betaVarIdx hkq t (c t)))) :=
        Finset.prod_image fun t₁ _ t₂ _ h => (betaVarIdx_inj hkq h).1
      rw [← h1]
      exact (Finset.prod_image fun a _ b _ h => emb.injective (yIdx_inj h)).symm
    have hx : (∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c i),
        (MvPolynomial.X (xIdx m₀ (emb (blockVarIdx P.hqn0_le i r))) : MvPolynomial (Fin (30 * m₀)) R)) =
        ∏ v ∈ (composedMono P.hqn0_le γ c).image (fun p => xIdx m₀ (emb p)), MvPolynomial.X v := by
      have h1 : (∏ p ∈ composedMono P.hqn0_le γ c,
          (MvPolynomial.X (xIdx m₀ (emb p)) : MvPolynomial (Fin (30 * m₀)) R)) =
          ∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c i),
            MvPolynomial.X (xIdx m₀ (emb (blockVarIdx P.hqn0_le i r))) := by
        unfold composedMono
        rw [Finset.prod_biUnion]
        · refine Finset.prod_congr rfl fun i _ => ?_
          exact Finset.prod_image fun r₁ _ r₂ _ h => (blockVarIdx_inj P.hqn0_le h).2
        · intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hv1
          obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hv2
          exact hne (blockVarIdx_inj P.hqn0_le heq).1.symm
      rw [← h1]
      exact (Finset.prod_image fun a _ b _ h => emb.injective (xIdx_inj h)).symm
    have hduy : Disjoint (A.image (uIdx m₀)) ((betaMono hkq c).image (fun p => yIdx m₀ (emb p))) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p, _, heq⟩ := Finset.mem_image.mp h2
      exact uIdx_ne_yIdx i (emb p) heq.symm
    have hdux : Disjoint (A.image (uIdx m₀) ∪ (betaMono hkq c).image (fun p => yIdx m₀ (emb p)))
        ((composedMono P.hqn0_le γ c).image (fun p => xIdx m₀ (emb p))) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨p, _, heq⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with hu1 | hy1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
        exact uIdx_ne_xIdx i (emb p) heq.symm
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy1
        exact yIdx_ne_xIdx (emb q) (emb p) heq.symm
    rw [hu, hy, hx, ← mul_assoc, ← Finset.prod_union hduy, ← Finset.prod_union hdux,
      prod_X_eq_monomial_subsetMono]
  have hcard_union : ∀ (A : Finset (Fin (10 * m₀))) (hA : A.card = 9 * m₀)
      (c : Fin (kstK m₀) → Fin (kstQ m₀)),
      let emb := A.orderEmbOfFin hA
      (A.image (uIdx m₀) ∪ (betaMono hkq c).image (fun p => yIdx m₀ (emb p)) ∪
        (composedMono P.hqn0_le γ c).image (fun p => xIdx m₀ (emb p))).card =
        9 * m₀ + kstK m₀ + kstQ m₀ * (160 * kstK m₀) := by
    intro A hA c emb
    have hduy : Disjoint (A.image (uIdx m₀)) ((betaMono hkq c).image (fun p => yIdx m₀ (emb p))) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p, _, heq⟩ := Finset.mem_image.mp h2
      exact uIdx_ne_yIdx i (emb p) heq.symm
    have hdux : Disjoint (A.image (uIdx m₀) ∪ (betaMono hkq c).image (fun p => yIdx m₀ (emb p)))
        ((composedMono P.hqn0_le γ c).image (fun p => xIdx m₀ (emb p))) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨p, _, heq⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with hu1 | hy1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
        exact uIdx_ne_xIdx i (emb p) heq.symm
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy1
        exact yIdx_ne_xIdx (emb q) (emb p) heq.symm
    rw [Finset.card_union_of_disjoint hdux, Finset.card_union_of_disjoint hduy,
      Finset.card_image_of_injective _ (fun _ _ h => uIdx_inj h),
      Finset.card_image_of_injective _ (fun _ _ h => emb.injective (yIdx_inj h)),
      Finset.card_image_of_injective _ (fun _ _ h => emb.injective (xIdx_inj h)),
      hA, betaMono_card hkq c, composedMono_card P.hqn0_le γ hγspec.1 c]
  have hdeg_subsetMono : ∀ s : Finset (Fin (30 * m₀)), (subsetMono s).degree = s.card := by
    intro s
    rw [Finsupp.degree_eq_sum]
    simp only [subsetMono_apply, Finset.sum_boole, Nat.cast_id]
    congr 1; ext v; simp
  have hexpand : kstTargetPoly R m₀ hn =
      ∑ A ∈ (Finset.univ : Finset (Fin (10 * m₀))).powersetCard (9 * m₀),
        if hA : A.card = 9 * m₀ then
          ∑ c : Fin (kstK m₀) → Fin (kstQ m₀),
            MvPolynomial.monomial (subsetMono
              (A.image (uIdx m₀) ∪
                (betaMono hkq c).image (fun p => yIdx m₀ (A.orderEmbOfFin hA p)) ∪
                (composedMono P.hqn0_le γ c).image (fun p => xIdx m₀ (A.orderEmbOfFin hA p)))) (1 : R)
        else 0 := by
    unfold kstTargetPoly kstFullEval kstInnerEval
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with hA
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => hterm_mono A hA c
    · rfl
  constructor
  · rw [hexpand]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun A _ => ?_
    split_ifs with hA
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => ?_
      refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [hdeg_subsetMono, hcard_union A hA c]
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · intro μ hμ v
    rw [hexpand] at hμ
    obtain ⟨A, _, hAμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
    by_cases hA : A.card = 9 * m₀
    · simp only [hA, ↓reduceDIte] at hAμ
      obtain ⟨c, _, hcμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hAμ)
      have hμeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hcμ)
      rw [hμeq, subsetMono_apply]
      split_ifs <;> omega
    · simp [hA] at hAμ

/-! ### Part 3A: Constructive Characteristic-Free `AlgBuilder` DP Circuit for `InVNP` -/

/-- Exact count of `true` bits among the first `j` entries of `a : Fin M → Bool`. -/
private def countTruePrefix {M : ℕ} (a : Fin M → Bool) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin M)).filter fun i => i.val < j ∧ a i = true).card

private theorem countTruePrefix_zero {M : ℕ} (a : Fin M → Bool) :
    countTruePrefix a 0 = 0 := by
  simp [countTruePrefix]

private theorem countTruePrefix_succ {M : ℕ} (a : Fin M → Bool) {j : ℕ} (hj : j < M) :
    countTruePrefix a (j + 1) = countTruePrefix a j + if a ⟨j, hj⟩ = true then 1 else 0 := by
  unfold countTruePrefix
  set s := (Finset.univ : Finset (Fin M)).filter fun i => i.val < j ∧ a i = true
  set s' := (Finset.univ : Finset (Fin M)).filter fun i => i.val < j + 1 ∧ a i = true
  have hnot : (⟨j, hj⟩ : Fin M) ∉ s := by simp [s]
  by_cases ha : a ⟨j, hj⟩ = true
  · have heq : s' = insert ⟨j, hj⟩ s := by
      ext i
      simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hai⟩
        by_cases hij : i.val = j
        · exact Or.inl (Fin.ext hij)
        · exact Or.inr ⟨by omega, hai⟩
      · rintro (rfl | ⟨hlt, hai⟩)
        · exact ⟨by simp, ha⟩
        · exact ⟨by omega, hai⟩
    rw [heq, Finset.card_insert_of_notMem hnot, ite_eq_left ha]
  · have heq : s' = s := by
      ext i
      simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hai⟩
        have hne : i.val ≠ j := fun h => ha (by have : i = ⟨j, hj⟩ := Fin.ext h; rwa [← this])
        exact ⟨by omega, hai⟩
      · rintro ⟨hlt, hai⟩
        exact ⟨by omega, hai⟩
    rw [heq, ite_eq_right ha, add_zero]

private theorem countTruePrefix_full {M : ℕ} (a : Fin M → Bool) :
    countTruePrefix a M = ((Finset.univ : Finset (Fin M)).filter fun i => a i = true).card := by
  unfold countTruePrefix
  congr 1; ext i; simp

/-- Characterization of the `r`-th smallest element of `A = {i | a i = true}` via `countTruePrefix`:
`A.orderEmbOfFin hA r = j` iff `a j = true` and `countTruePrefix a j.val = r`. -/
private theorem orderEmbOfFin_eq_iff_countTruePrefix {M n : ℕ} (a : Fin M → Bool)
    (hA : ((Finset.univ : Finset (Fin M)).filter fun i => a i = true).card = n)
    (r : Fin n) (j : Fin M) :
    ((Finset.univ : Finset (Fin M)).filter fun i => a i = true).orderEmbOfFin hA r = j ↔
      a j = true ∧ countTruePrefix a j.val = r.val := by
  set A := (Finset.univ : Finset (Fin M)).filter fun i => a i = true
  let emb := A.orderEmbOfFin hA
  have hcount_emb : ∀ t : Fin n, countTruePrefix a (emb t).val = t.val := by
    intro t
    have hbij : (Finset.univ.filter fun s : Fin n => s < t).image emb =
        (Finset.univ : Finset (Fin M)).filter fun i => i.val < (emb t).val ∧ a i = true := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hst, rfl⟩
        have hmem : emb s ∈ A := Finset.orderEmbOfFin_mem A hA s
        exact ⟨emb.strictMono hst, (Finset.mem_filter.mp hmem).2⟩
      · rintro ⟨hlt, hai⟩
        have hmem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
        have hmemR : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        obtain ⟨s, rfl⟩ := hmemR
        exact ⟨s, emb.lt_iff_lt.mp hlt, rfl⟩
    unfold countTruePrefix
    rw [← hbij, Finset.card_image_of_injective _ emb.injective]
    have hlt_card : (Finset.univ.filter fun s : Fin n => s < t).card = t.val := by
      have heq : (Finset.univ.filter fun s : Fin n => s < t) =
          (Finset.range t.val).attach.image fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) t.isLt⟩ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hst; exact ⟨s.val, hst, Fin.ext rfl⟩
        · rintro ⟨x, hxt, rfl⟩; exact hxt
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    exact hlt_card
  constructor
  · rintro rfl
    have hmem : emb r ∈ A := Finset.orderEmbOfFin_mem A hA r
    exact ⟨(Finset.mem_filter.mp hmem).2, hcount_emb r⟩
  · rintro ⟨haj, hcnt⟩
    have hmem : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩
    have hmemR : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨t, rfl⟩ := hmemR
    have htr : t = r := Fin.ext ((hcount_emb t).symm.trans hcnt)
    rw [htr]

/-- Emit a list of pairs/values via `AlgBuilder`, building a row of `m` wires sequentially. -/
private def emitRow {R : Type} {N m : ℕ} (b : AlgBuilder R N)
    (f : AlgBuilder R N → Fin m → AlgBuilder R N × Nat) : AlgBuilder R N × (Fin m → Nat) :=
  go m (le_refl m) b (fun _ => 0)
where
  go : (k : ℕ) → k ≤ m → AlgBuilder R N → (Fin m → Nat) → AlgBuilder R N × (Fin m → Nat)
    | 0, _, b, ws => (b, ws)
    | k + 1, hk, b, ws =>
        let (b₁, ws₁) := go k (by omega) b ws
        let idx : Fin m := ⟨k, hk⟩
        let (b₂, w) := f b₁ idx
        (b₂, fun i => if i = idx then w else ws₁ i)

private theorem emitRow_spec_cond {R S : Type} [CommRing R] [CommRing S] {N m : ℕ}
    (b₀ : AlgBuilder R N) (f : AlgBuilder R N → Fin m → AlgBuilder R N × Nat)
    (Gstep Dstep : ℕ) (P : Prop) (val : Fin m → S) (ι : R →+* S) (x : Fin N → S)
    (hf : ∀ (b : AlgBuilder R N) (i : Fin m), b₀.IsPrefix b →
      b.IsPrefix (f b i).1 ∧
      (f b i).1.gates.length ≤ b.gates.length + Gstep ∧
      (f b i).2 < (f b i).1.gates.length ∧
      (P → (f b i).1.evalWire ι x (f b i).2 = val i) ∧
      (f b i).1.wireDeg (f b i).2 ≤ Dstep) :
    b₀.IsPrefix (emitRow b₀ f).1 ∧
    (emitRow b₀ f).1.gates.length ≤ b₀.gates.length + m * Gstep ∧
    (∀ i : Fin m, (emitRow b₀ f).2 i < (emitRow b₀ f).1.gates.length ∧
      (P → (emitRow b₀ f).1.evalWire ι x ((emitRow b₀ f).2 i) = val i) ∧
      (emitRow b₀ f).1.wireDeg ((emitRow b₀ f).2 i) ≤ Dstep) := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ m),
      let res := emitRow.go f k hk b₀ (fun _ => 0)
      b₀.IsPrefix res.1 ∧
      res.1.gates.length ≤ b₀.gates.length + k * Gstep ∧
      (∀ i : Fin m, i.val < k →
        res.2 i < res.1.gates.length ∧
        (P → res.1.evalWire ι x (res.2 i) = val i) ∧
        res.1.wireDeg (res.2 i) ≤ Dstep) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨AlgBuilder.IsPrefix.refl b₀, by simp [emitRow.go], fun i hi => by omega⟩
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        set res₁ := emitRow.go f k (by omega) b₀ (fun _ => 0)
        let idx : Fin m := ⟨k, hk⟩
        have hstep := hf res₁.1 idx hprev.1
        have hgo_eq : emitRow.go f (k + 1) hk b₀ (fun _ => 0) =
            let (b₂, w) := f res₁.1 idx
            (b₂, fun i => if i = idx then w else res₁.2 i) := rfl
        rw [hgo_eq]
        dsimp only
        refine ⟨hprev.1.trans hstep.1, ?_, fun i hi => ?_⟩
        · have h1 := hprev.2.1
          have h2 := hstep.2.1
          rw [Nat.succ_mul]
          omega
        · by_cases heq : i = idx
          · subst heq
            simp only [↓reduceIte]
            exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩
          · have hlt : i.val < k := by
              have hne : i.val ≠ k := fun h => heq (Fin.ext h)
              omega
            have hpi := hprev.2.2 i hlt
            simp only [heq, ↓reduceIte]
            exact ⟨lt_of_lt_of_le hpi.1 hstep.1.length_le,
              fun hP => (hstep.1.evalWire_eq hpi.1 ι x).trans (hpi.2.1 hP),
              (hstep.1.wireDeg_eq hpi.1).trans_le hpi.2.2⟩
  have hfull := hgo m (le_refl m)
  exact ⟨hfull.1, hfull.2.1, fun i => hfull.2.2 i i.isLt⟩

private theorem emitRow_spec {R S : Type} [CommRing R] [CommRing S] {N m : ℕ}
    (b₀ : AlgBuilder R N) (f : AlgBuilder R N → Fin m → AlgBuilder R N × Nat)
    (Gstep Dstep : ℕ) (val : Fin m → S) (ι : R →+* S) (x : Fin N → S)
    (hf : ∀ (b : AlgBuilder R N) (i : Fin m), b₀.IsPrefix b →
      b.IsPrefix (f b i).1 ∧
      (f b i).1.gates.length ≤ b.gates.length + Gstep ∧
      (f b i).2 < (f b i).1.gates.length ∧
      (f b i).1.evalWire ι x (f b i).2 = val i ∧
      (f b i).1.wireDeg (f b i).2 ≤ Dstep) :
    b₀.IsPrefix (emitRow b₀ f).1 ∧
    (emitRow b₀ f).1.gates.length ≤ b₀.gates.length + m * Gstep ∧
    (∀ i : Fin m, (emitRow b₀ f).2 i < (emitRow b₀ f).1.gates.length ∧
      (emitRow b₀ f).1.evalWire ι x ((emitRow b₀ f).2 i) = val i ∧
      (emitRow b₀ f).1.wireDeg ((emitRow b₀ f).2 i) ≤ Dstep) := by
  have h := emitRow_spec_cond b₀ f Gstep Dstep True val ι x fun b i hp =>
    let r := hf b i hp
    ⟨r.1, r.2.1, r.2.2.1, fun _ => r.2.2.2.1, r.2.2.2.2⟩
  exact ⟨h.1, h.2.1, fun i => ⟨(h.2.2 i).1, (h.2.2 i).2.1 trivial, (h.2.2 i).2.2⟩⟩

/-- Emit the `(j, r)` rank-DP table for `a : Fin M → Bool` (`0 ≤ j ≤ M`, `0 ≤ r ≤ n`) along with
`isRank[j][r] = a_j * DP[j][r]` (`j < M, r < n`), in `O(M * n)` gates and formal degree `≤ M + 1`. -/
private def buildRankDP {R : Type} {N M n : ℕ} (b₀ : AlgBuilder R N)
    (aW oneSubAW : Fin M → Nat) :
    (j : ℕ) → j ≤ M →
      AlgBuilder R N × (Fin (n + 1) → Nat) × (Fin M → Fin n → Nat)
  | 0, _ => (b₀, fun r => if r.val = 0 then 1 else 0, fun _ _ => 0)
  | j + 1, hj =>
      let (b₁, dp, isR) := buildRankDP b₀ aW oneSubAW j (by omega)
      let jj : Fin M := ⟨j, hj⟩
      let (b₂, rankRow) := emitRow b₁ fun b r => b.emitMul (aW jj) (dp ⟨r.val, by omega⟩)
      let (b₃, nextDP) := emitRow b₂ fun b r =>
        if hr : r.val = 0 then
          b.emitMul (oneSubAW jj) (dp 0)
        else
          let s1 := b.emitMul (aW jj) (dp ⟨r.val - 1, by omega⟩)
          let s2 := s1.1.emitMul (oneSubAW jj) (dp r)
          s2.1.emitAdd s1.2 s2.2
      (b₃, nextDP, fun i r => if i = jj then rankRow r else isR i r)

private theorem buildRankDP_spec {R S : Type} [CommRing R] [CommRing S] {N M n : ℕ}
    {b₀ : AlgBuilder R N} (hs₀ : b₀.Seeded) (aW oneSubAW : Fin M → Nat)
    (a : Fin M → Bool) (ι : R →+* S) (x : Fin N → S)
    (haW : ∀ i : Fin M, aW i < b₀.gates.length ∧
      b₀.evalWire ι x (aW i) = (if a i then 1 else 0) ∧ b₀.wireDeg (aW i) ≤ 1)
    (h1aW : ∀ i : Fin M, oneSubAW i < b₀.gates.length ∧
      b₀.evalWire ι x (oneSubAW i) = (if a i then 0 else 1) ∧ b₀.wireDeg (oneSubAW i) ≤ 1) :
    ∀ (j : ℕ) (hj : j ≤ M),
      let res := buildRankDP b₀ aW oneSubAW j hj
      b₀.IsPrefix res.1 ∧
      res.1.gates.length ≤ b₀.gates.length + j * (4 * n + 3) ∧
      (∀ r : Fin (n + 1),
        res.2.1 r < res.1.gates.length ∧
        res.1.evalWire ι x (res.2.1 r) = (if countTruePrefix a j = r.val then 1 else 0) ∧
        res.1.wireDeg (res.2.1 r) ≤ j) ∧
      (∀ (i : Fin M) (r : Fin n), i.val < j →
        res.2.2 i r < res.1.gates.length ∧
        res.1.evalWire ι x (res.2.2 i r) =
          (if a i = true ∧ countTruePrefix a i.val = r.val then 1 else 0) ∧
        res.1.wireDeg (res.2.2 i r) ≤ j)
  | 0, _ => by
      have hb := hs₀.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b₀, by simp [buildRankDP], fun r => ?_, fun i _ hi => by omega⟩
      dsimp only [buildRankDP]
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte, countTruePrefix_zero]
        exact ⟨by omega, hb.2.2.1, by rw [hb.2.2.2.2.2.1]⟩
      · have hne : ¬ (countTruePrefix a 0 = r.val) := by rw [countTruePrefix_zero]; omega
        simp only [hr, hne, ↓reduceIte]
        exact ⟨by omega, hb.2.1, by rw [hb.2.2.2.2.1]⟩
  | j + 1, hj => by
      have ih := buildRankDP_spec (n := n) hs₀ aW oneSubAW a ι x haW h1aW j (by omega)
      set res₁ := buildRankDP b₀ aW oneSubAW j (by omega)
      let jj : Fin M := ⟨j, hj⟩
      have hrow := emitRow_spec res₁.1 (fun b (r : Fin n) => b.emitMul (aW jj) (res₁.2.1 ⟨r.val, by omega⟩))
        1 (j + 1) (fun r => if a jj = true ∧ countTruePrefix a j = r.val then 1 else 0) ι x
        (fun b r hpre => by
          have hm := b.emitMul_spec (aW jj) (res₁.2.1 ⟨r.val, by omega⟩) ι x
          have hpre0 : b₀.IsPrefix b := ih.1.trans hpre
          have ha := haW jj
          have hdp := ih.2.2.1 ⟨r.val, by omega⟩
          refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
          · rw [hm.2.2.2.1, hpre0.evalWire_eq ha.1, ha.2.1, hpre.evalWire_eq hdp.1, hdp.2.1]
            by_cases h1 : a jj = true <;> by_cases h2 : countTruePrefix a j = r.val <;>
              simp [h1, h2]
          · rw [hm.2.2.2.2, hpre0.wireDeg_eq ha.1, hpre.wireDeg_eq hdp.1]
            have := ha.2.2; have := hdp.2.2; omega)
      set res₂ := emitRow res₁.1 fun b (r : Fin n) => b.emitMul (aW jj) (res₁.2.1 ⟨r.val, by omega⟩)
      have hnext := emitRow_spec res₂.1
        (fun b (r : Fin (n + 1)) =>
          if hr : r.val = 0 then b.emitMul (oneSubAW jj) (res₁.2.1 0)
          else
            let s1 := b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)
            let s2 := s1.1.emitMul (oneSubAW jj) (res₁.2.1 r)
            s2.1.emitAdd s1.2 s2.2)
        3 (j + 1) (fun r => if countTruePrefix a (j + 1) = r.val then 1 else 0) ι x
        (fun b r hpre => by
          have hpre1 : res₁.1.IsPrefix b := hrow.1.trans hpre
          have hpre0 : b₀.IsPrefix b := ih.1.trans hpre1
          have hcnt := countTruePrefix_succ a hj
          by_cases hr : r.val = 0
          · simp only [hr, ↓reduceDIte]
            have hm := b.emitMul_spec (oneSubAW jj) (res₁.2.1 0) ι x
            have h1a := h1aW jj; have hdp0 := ih.2.2.1 0
            refine ⟨hm.1, by rw [hm.2.1]; omega, hm.2.2.1, ?_, ?_⟩
            · rw [hm.2.2.2.1, hpre0.evalWire_eq h1a.1, h1a.2.1, hpre1.evalWire_eq hdp0.1,
                hdp0.2.1, hcnt]
              change (if a jj = true then (0 : S) else 1) *
                (if countTruePrefix a j = 0 then 1 else 0) = _
              by_cases ha : a jj = true <;> by_cases hc : countTruePrefix a j = 0 <;>
                simp [ha, hc, jj]
            · rw [hm.2.2.2.2, hpre0.wireDeg_eq h1a.1, hpre1.wireDeg_eq hdp0.1]
              have := h1a.2.2; have := hdp0.2.2; omega
          · simp only [hr, ↓reduceDIte]
            have s1 := b.emitMul_spec (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩) ι x
            have s2 := (b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).1.emitMul_spec
              (oneSubAW jj) (res₁.2.1 r) ι x
            have s3 := ((b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).1.emitMul
              (oneSubAW jj) (res₁.2.1 r)).1.emitAdd_spec
              (b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).2
              ((b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)).1.emitMul
                (oneSubAW jj) (res₁.2.1 r)).2 ι x
            have ha := haW jj; have h1a := h1aW jj
            have hdp_m := ih.2.2.1 ⟨r.val - 1, by omega⟩; have hdp_r := ih.2.2.1 r
            refine ⟨s1.1.trans (s2.1.trans s3.1), by rw [s3.2.1, s2.2.1, s1.2.1], s3.2.2.1, ?_, ?_⟩
            · rw [s3.2.2.2.1, s2.1.evalWire_eq s1.2.2.1, s1.2.2.2.1, s2.2.2.2.1,
                hpre0.evalWire_eq ha.1, ha.2.1, hpre1.evalWire_eq hdp_m.1, hdp_m.2.1,
                (hpre0.trans s1.1).evalWire_eq h1a.1, h1a.2.1,
                (hpre1.trans s1.1).evalWire_eq hdp_r.1, hdp_r.2.1, hcnt]
              by_cases hc1 : a jj = true
              · have hiff : countTruePrefix a j + 1 = r.val ↔ countTruePrefix a j = r.val - 1 := by omega
                have hr1 : r.val - 1 + 1 = r.val := by omega
                by_cases hc2 : countTruePrefix a j = r.val - 1 <;>
                  simp [hc1, hc2, hiff, hr1, jj]
              · by_cases hc2 : countTruePrefix a j = r.val <;>
                  simp [hc1, hc2, jj]
            · rw [s3.2.2.2.2, s2.1.wireDeg_eq s1.2.2.1, s1.2.2.2.2, s2.2.2.2.2,
                hpre0.wireDeg_eq ha.1, hpre1.wireDeg_eq hdp_m.1,
                (hpre0.trans s1.1).wireDeg_eq h1a.1, (hpre1.trans s1.1).wireDeg_eq hdp_r.1]
              have := ha.2.2; have := h1a.2.2; have := hdp_m.2.2; have := hdp_r.2.2; omega)
      have hrec_eq : buildRankDP b₀ aW oneSubAW (j + 1) hj =
          let (b₃, nextDP) := emitRow res₂.1 fun b (r : Fin (n + 1)) =>
            if hr : r.val = 0 then b.emitMul (oneSubAW jj) (res₁.2.1 0)
            else
              let s1 := b.emitMul (aW jj) (res₁.2.1 ⟨r.val - 1, by omega⟩)
              let s2 := s1.1.emitMul (oneSubAW jj) (res₁.2.1 r)
              s2.1.emitAdd s1.2 s2.2
          (b₃, nextDP, fun i r => if i = jj then res₂.2 r else res₁.2.2 i r) := rfl
      rw [hrec_eq]
      dsimp only
      refine ⟨ih.1.trans (hrow.1.trans hnext.1), ?_, hnext.2.2, fun i r hi => ?_⟩
      · have h1 := ih.2.1; have h2 := hrow.2.1; have h3 := hnext.2.1
        calc (emitRow res₂.1 _).1.gates.length
            ≤ res₂.1.gates.length + (n + 1) * 3 := h3
          _ ≤ (res₁.1.gates.length + n * 1) + (n + 1) * 3 := by omega
          _ ≤ (b₀.gates.length + j * (4 * n + 3)) + n + (n + 1) * 3 := by omega
          _ = b₀.gates.length + (j + 1) * (4 * n + 3) := by ring
      · by_cases hij : i = jj
        · subst hij
          simp only [↓reduceIte]
          have hri := hrow.2.2 r
          exact ⟨lt_of_lt_of_le hri.1 hnext.1.length_le,
            (hnext.1.evalWire_eq hri.1 ι x).trans hri.2.1,
            (hnext.1.wireDeg_eq hri.1).trans_le hri.2.2⟩
        · have hlt : i.val < j := by
            have hne : i.val ≠ j := fun h => hij (Fin.ext h)
            omega
          have hpi := ih.2.2.2 i r hlt
          have hpre13 := hrow.1.trans hnext.1
          simp only [hij, ↓reduceIte]
          exact ⟨lt_of_lt_of_le hpi.1 hpre13.length_le,
            (hpre13.evalWire_eq hpi.1 ι x).trans hpi.2.1,
            (hpre13.wireDeg_eq hpi.1).trans_le (hpi.2.2.trans (by omega))⟩

/-- Emit the 2-state one-hot DP over a single row `b : Fin q → Bool` in `≤ 4 * q` gates and
formal degree `≤ q`. -/
private def buildOneHotRow {R : Type} {N q : ℕ} (b₀ : AlgBuilder R N)
    (bW oneSubBW : Fin q → Nat) : (v : ℕ) → v ≤ q → AlgBuilder R N × Nat × Nat
  | 0, _ => (b₀, 1, 0)
  | v + 1, hv =>
      let (b₁, zW, oW) := buildOneHotRow b₀ bW oneSubBW v (by omega)
      let vv : Fin q := ⟨v, hv⟩
      let s1 := b₁.emitMul (oneSubBW vv) zW
      let s2 := s1.1.emitMul (bW vv) zW
      let s3 := s2.1.emitMul (oneSubBW vv) oW
      let s4 := s3.1.emitAdd s2.2 s3.2
      (s4.1, s1.2, s4.2)

private theorem buildOneHotRow_spec {R S : Type} [CommRing R] [CommRing S] {N q : ℕ}
    {b₀ : AlgBuilder R N} (hs₀ : b₀.Seeded) (bW oneSubBW : Fin q → Nat)
    (row : Fin q → Bool) (ι : R →+* S) (x : Fin N → S)
    (hbW : ∀ v : Fin q, bW v < b₀.gates.length ∧
      b₀.evalWire ι x (bW v) = (if row v then 1 else 0) ∧ b₀.wireDeg (bW v) ≤ 1)
    (h1bW : ∀ v : Fin q, oneSubBW v < b₀.gates.length ∧
      b₀.evalWire ι x (oneSubBW v) = (if row v then 0 else 1) ∧ b₀.wireDeg (oneSubBW v) ≤ 1) :
    ∀ (v : ℕ) (hv : v ≤ q),
      let res := buildOneHotRow b₀ bW oneSubBW v hv
      b₀.IsPrefix res.1 ∧
      res.1.gates.length ≤ b₀.gates.length + 4 * v ∧
      res.2.1 < res.1.gates.length ∧ res.2.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2.1 = (if countTruePrefix row v = 0 then 1 else 0) ∧
      res.1.evalWire ι x res.2.2 = (if countTruePrefix row v = 1 then 1 else 0) ∧
      res.1.wireDeg res.2.1 ≤ v ∧ res.1.wireDeg res.2.2 ≤ v
  | 0, _ => by
      have hb := hs₀.base_wires ι x
      dsimp only [buildOneHotRow]
      refine ⟨AlgBuilder.IsPrefix.refl b₀, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · simp [countTruePrefix_zero, hb.2.2.1]
      · simp [countTruePrefix_zero, hb.2.1]
      · simp [hb.2.2.2.2.2.1]
      · simp [hb.2.2.2.2.1]
  | v + 1, hv => by
      have ih := buildOneHotRow_spec hs₀ bW oneSubBW row ι x hbW h1bW v (by omega)
      set r1 := buildOneHotRow b₀ bW oneSubBW v (by omega)
      let vv : Fin q := ⟨v, hv⟩
      have s1 := r1.1.emitMul_spec (oneSubBW vv) r1.2.1 ι x
      have s2 := (r1.1.emitMul (oneSubBW vv) r1.2.1).1.emitMul_spec (bW vv) r1.2.1 ι x
      have s3 := ((r1.1.emitMul (oneSubBW vv) r1.2.1).1.emitMul (bW vv) r1.2.1).1.emitMul_spec
        (oneSubBW vv) r1.2.2 ι x
      have s4 := (((r1.1.emitMul (oneSubBW vv) r1.2.1).1.emitMul (bW vv) r1.2.1).1.emitMul
        (oneSubBW vv) r1.2.2).1.emitAdd_spec
        ((r1.1.emitMul (oneSubBW vv) r1.2.1).1.emitMul (bW vv) r1.2.1).2
        (((r1.1.emitMul (oneSubBW vv) r1.2.1).1.emitMul (bW vv) r1.2.1).1.emitMul
          (oneSubBW vv) r1.2.2).2 ι x
      have hpre14 := s2.1.trans (s3.1.trans s4.1)
      have hcnt := countTruePrefix_succ row hv
      have hb := hbW vv; have h1b := h1bW vv
      dsimp only [buildOneHotRow]
      refine ⟨ih.1.trans (s1.1.trans hpre14), ?_, lt_of_lt_of_le s1.2.2.1 hpre14.length_le,
        s4.2.2.1, ?_, ?_, ?_, ?_⟩
      · have := ih.2.1; rw [s4.2.1, s3.2.1, s2.2.1, s1.2.1]; omega
      · rw [hpre14.evalWire_eq s1.2.2.1, s1.2.2.2.1, ih.1.evalWire_eq h1b.1, h1b.2.1, ih.2.2.2.2.1, hcnt]
        by_cases hr : row vv = true <;> by_cases hc : countTruePrefix row v = 0 <;>
          simp [hr, hc, vv]
      · rw [s4.2.2.2.1, s3.1.evalWire_eq s2.2.2.1, s2.2.2.2.1, s3.2.2.2.1,
          (ih.1.trans s1.1).evalWire_eq hb.1, hb.2.1, s1.1.evalWire_eq ih.2.2.1, ih.2.2.2.2.1,
          (ih.1.trans (s1.1.trans s2.1)).evalWire_eq h1b.1, h1b.2.1,
          (s1.1.trans s2.1).evalWire_eq ih.2.2.2.1, ih.2.2.2.2.2.1, hcnt]
        by_cases hr : row vv = true
        · by_cases hc : countTruePrefix row v = 0 <;> simp [hr, hc, vv]
        · by_cases hc : countTruePrefix row v = 1 <;> simp [hr, hc, vv]
      · rw [hpre14.wireDeg_eq s1.2.2.1, s1.2.2.2.2, ih.1.wireDeg_eq h1b.1]
        have := h1b.2.2; have := ih.2.2.2.2.2.2.1; omega
      · rw [s4.2.2.2.2, s3.1.wireDeg_eq s2.2.2.1, s2.2.2.2.2, s3.2.2.2.2,
          (ih.1.trans s1.1).wireDeg_eq hb.1, s1.1.wireDeg_eq ih.2.2.1,
          (ih.1.trans (s1.1.trans s2.1)).wireDeg_eq h1b.1, (s1.1.trans s2.1).wireDeg_eq ih.2.2.2.1]
        have := hb.2.2; have := h1b.2.2; have := ih.2.2.2.2.2.2.1; have := ih.2.2.2.2.2.2.2; omega

/-- Partial polynomial sum `∑_{s < t} c_s * i^s mod q`. -/
private def partialPolyMod (q : ℕ) [NeZero q] {k : ℕ} (c : Fin k → Fin q) (i : Fin q) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun s => s.val < t)).sum
    (fun s => (c s).val * i.val ^ s.val) % q

private theorem partialPolyMod_zero (q : ℕ) [NeZero q] {k : ℕ} (c : Fin k → Fin q) (i : Fin q) :
    partialPolyMod q c i 0 = 0 := by
  simp [partialPolyMod]

private theorem partialPolyMod_succ (q : ℕ) [NeZero q] {k : ℕ} (c : Fin k → Fin q) (i : Fin q)
    {t : ℕ} (ht : t < k) :
    partialPolyMod q c i (t + 1) =
      (partialPolyMod q c i t + (c ⟨t, ht⟩).val * i.val ^ t) % q := by
  unfold partialPolyMod
  set s := (Finset.univ : Finset (Fin k)).filter fun u => u.val < t
  set s' := (Finset.univ : Finset (Fin k)).filter fun u => u.val < t + 1
  have hnot : (⟨t, ht⟩ : Fin k) ∉ s := by simp [s]
  have heq : s' = insert ⟨t, ht⟩ s := by
    ext u
    simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt
      by_cases hu : u.val = t
      · exact Or.inl (Fin.ext hu)
      · exact Or.inr (by omega)
    · rintro (rfl | hlt)
      · simp
      · omega
  rw [heq, Finset.sum_insert hnot, add_comm]
  simp only [Nat.add_mod, Nat.mod_mod]

private theorem partialPolyMod_full (q : ℕ) [NeZero q] {k : ℕ} (c : Fin k → Fin q) (i : Fin q) :
    partialPolyMod q c i k = (evalPolyMod q c i).val := by
  unfold partialPolyMod evalPolyMod
  congr 2
  ext s; simp

/-- Modular subtraction lookup: for `u, v' < q` and `d : ℕ`,
`(u + d) % q = v' ↔ u = (v' + q - d % q) % q`. -/
private theorem add_mod_eq_iff_sub_mod {q u v' d : ℕ} (hq : 0 < q) (hu : u < q) (hv' : v' < q) :
    (u + d) % q = v' ↔ u = (v' + q - d % q) % q := by
  have hd : d % q < q := Nat.mod_lt d hq
  have hmod : (u + d) % q = (u + d % q) % q := by simp only [Nat.add_mod, Nat.mod_mod]
  rw [hmod]
  constructor
  · intro heq
    have h1 : (u + d % q) % q = v' := heq
    by_cases hlt : u + d % q < q
    · rw [Nat.mod_eq_of_lt hlt] at h1
      have hsub : v' + q - d % q = u + q := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · have hlt2 : u + d % q - q < q := by omega
      have h2 : (u + d % q) % q = u + d % q - q := by
        conv_lhs => rw [show u + d % q = (u + d % q - q) + q by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [h2] at h1
      have hsub : v' + q - d % q = u := by omega
      rw [hsub, Nat.mod_eq_of_lt hu]
  · intro heq
    subst heq
    by_cases hge : d % q ≤ v'
    · have hsub : v' + q - d % q = (v' - d % q) + q := by omega
      have hlt1 : v' - d % q < q := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
        show v' - d % q + d % q = v' by omega, Nat.mod_eq_of_lt hv']
    · have hlt1 : v' + q - d % q < q := by omega
      rw [Nat.mod_eq_of_lt hlt1, show v' + q - d % q + d % q = v' + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hv']

/-- Emit the `k`-layer mod-`q` DP table `S[t][v]` for fixed `i : Fin q` (`t = 0 .. k`, `v : Fin q`)
in `O(k * q^2)` gates and formal degree `≤ k`. -/
private def buildModQDP {R : Type} {N k q : ℕ} [NeZero q] (b₀ : AlgBuilder R N)
    (bW : Fin k → Fin q → Nat) (i : Fin q) :
    (t : ℕ) → t ≤ k → AlgBuilder R N × (Fin q → Nat)
  | 0, _ => (b₀, fun v => if v.val = 0 then 1 else 0)
  | t + 1, ht =>
      let (b₁, prev) := buildModQDP b₀ bW i t (by omega)
      let tt : Fin k := ⟨t, ht⟩
      emitRow b₁ fun b (v' : Fin q) =>
        let (b₂, prods) := emitRow b fun b' (a : Fin q) =>
          let u : Fin q := ⟨(v'.val + q - (a.val * i.val ^ t) % q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
          b'.emitMul (bW tt a) (prev u)
        b₂.emitSum ((List.finRange q).map prods)

private theorem buildModQDP_spec_cond {R S : Type} [CommRing R] [CommRing S] {N k q : ℕ} [NeZero q]
    {b₀ : AlgBuilder R N} (hs₀ : b₀.Seeded) (bW : Fin k → Fin q → Nat) (P : Prop)
    (c : Fin k → Fin q) (i : Fin q) (ι : R →+* S) (x : Fin N → S)
    (hbW : ∀ (t : Fin k) (a : Fin q), bW t a < b₀.gates.length ∧
      (P → b₀.evalWire ι x (bW t a) = (if a = c t then 1 else 0)) ∧ b₀.wireDeg (bW t a) ≤ 1) :
    ∀ (t : ℕ) (ht : t ≤ k),
      let res := buildModQDP b₀ bW i t ht
      b₀.IsPrefix res.1 ∧
      res.1.gates.length ≤ b₀.gates.length + t * (2 * q * q) ∧
      (∀ v : Fin q,
        res.2 v < res.1.gates.length ∧
        (P → res.1.evalWire ι x (res.2 v) = (if partialPolyMod q c i t = v.val then 1 else 0)) ∧
        res.1.wireDeg (res.2 v) ≤ t)
  | 0, _ => by
      have hb := hs₀.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b₀, by simp [buildModQDP], fun v => ?_⟩
      dsimp only [buildModQDP]
      by_cases hv : v.val = 0
      · simp only [hv, ↓reduceIte, partialPolyMod_zero]
        exact ⟨by omega, fun _ => hb.2.2.1, by rw [hb.2.2.2.2.2.1]⟩
      · have hne : ¬ (partialPolyMod q c i 0 = v.val) := by rw [partialPolyMod_zero]; omega
        simp only [hv, hne, ↓reduceIte]
        exact ⟨by omega, fun _ => hb.2.1, by rw [hb.2.2.2.2.1]⟩
  | t + 1, ht => by
      have ih := buildModQDP_spec_cond hs₀ bW P c i ι x hbW t (by omega)
      set res₁ := buildModQDP b₀ bW i t (by omega)
      let tt : Fin k := ⟨t, ht⟩
      have hlayer := emitRow_spec_cond res₁.1
        (fun b (v' : Fin q) =>
          let (b₂, prods) := emitRow b fun b' (a : Fin q) =>
            let u : Fin q := ⟨(v'.val + q - (a.val * i.val ^ t) % q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
            b'.emitMul (bW tt a) (res₁.2 u)
          b₂.emitSum ((List.finRange q).map prods))
        (2 * q) (t + 1) P (fun (v' : Fin q) => if partialPolyMod q c i (t + 1) = v'.val then 1 else 0) ι x
        (fun b (v' : Fin q) hpre => by
          have hpre0 : b₀.IsPrefix b := ih.1.trans hpre
          have hprods := emitRow_spec_cond b
            (fun b' (a : Fin q) =>
              let u : Fin q := ⟨(v'.val + q - (a.val * i.val ^ t) % q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
              b'.emitMul (bW tt a) (res₁.2 u))
            1 (t + 1) P
            (fun (a : Fin q) =>
              let u : Fin q := ⟨(v'.val + q - (a.val * i.val ^ t) % q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
              (if a = c tt then (1 : S) else 0) * (if partialPolyMod q c i t = u.val then 1 else 0))
            ι x
            (fun b' (a : Fin q) hpre' => by
              let u : Fin q := ⟨(v'.val + q - (a.val * i.val ^ t) % q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
              have hm := b'.emitMul_spec (bW tt a) (res₁.2 u) ι x
              have hba := hbW tt a; have hpu := ih.2.2 u
              refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, fun hP => ?_, ?_⟩
              · rw [hm.2.2.2.1, (hpre0.trans hpre').evalWire_eq hba.1, hba.2.1 hP,
                  (hpre.trans hpre').evalWire_eq hpu.1, hpu.2.1 hP]
              · rw [hm.2.2.2.2, (hpre0.trans hpre').wireDeg_eq hba.1,
                  (hpre.trans hpre').wireDeg_eq hpu.1]
                have := hba.2.2; have := hpu.2.2; omega)
          set resP := emitRow b fun b' (a : Fin q) =>
            let u : Fin q := ⟨(v'.val + q - (a.val * i.val ^ t) % q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
            b'.emitMul (bW tt a) (res₁.2 u)
          have hsum := AlgBuilder.emitSum_spec ((List.finRange q).map resP.2)
            (hs₀.mono (hpre0.trans hprods.1))
            (fun w hw => by
              obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
              exact (hprods.2.2 a).1)
            ι x
          dsimp only
          refine ⟨hprods.1.trans hsum.1, ?_, hsum.2.2.1, fun hP => ?_, ?_⟩
          · have h1 := hprods.2.1
            have h2 := hsum.2.1
            rw [List.length_map, List.length_finRange] at h2
            omega
          · rw [hsum.2.2.2.1, List.map_map]
            have hmap_eq : ((List.finRange q).map (resP.1.evalWire ι x ∘ resP.2)).sum =
                ∑ a : Fin q,
                  (if a = c tt then (1 : S) else 0) *
                    (if partialPolyMod q c i t = (v'.val + q - (a.val * i.val ^ t) % q) % q
                      then 1 else 0) := by
              rw [← Fin.sum_univ_def]
              refine Finset.sum_congr rfl fun a _ => (hprods.2.2 a).2.1 hP
            rw [hmap_eq, Finset.sum_eq_single (c tt)]
            · simp only [↓reduceIte, one_mul, partialPolyMod_succ q c i ht]
              have hlt_p : partialPolyMod q c i t < q := Nat.mod_lt _ (NeZero.pos q)
              have hiff := add_mod_eq_iff_sub_mod (NeZero.pos q) hlt_p v'.isLt
                (d := (c tt).val * i.val ^ t)
              by_cases hmatch : (partialPolyMod q c i t + (c tt).val * i.val ^ t) % q = v'.val
              · have hm1 : partialPolyMod q c i t = (v'.val + q - (c tt).val * i.val ^ t % q) % q :=
                  hiff.mp hmatch
                change (if partialPolyMod q c i t = (v'.val + q - (c tt).val * i.val ^ t % q) % q then (1 : S) else 0) =
                  if (partialPolyMod q c i t + (c tt).val * i.val ^ t) % q = v'.val then 1 else 0
                rw [ite_eq_left hm1, ite_eq_left hmatch]
              · have hne : ¬ (partialPolyMod q c i t = (v'.val + q - ((c tt).val * i.val ^ t) % q) % q) :=
                  fun h => hmatch (hiff.mpr h)
                change (if partialPolyMod q c i t = (v'.val + q - (c tt).val * i.val ^ t % q) % q then (1 : S) else 0) =
                  if (partialPolyMod q c i t + (c tt).val * i.val ^ t) % q = v'.val then 1 else 0
                rw [ite_eq_right hne, ite_eq_right hmatch]
            · intro a _ ha; simp [ha]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · exact hsum.2.2.2.2 (t + 1) fun w hw => by
              obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
              exact (hprods.2.2 a).2.2)
      dsimp only [buildModQDP]
      refine ⟨ih.1.trans hlayer.1, ?_, hlayer.2.2⟩
      have h1 := ih.2.1; have h2 := hlayer.2.1
      calc (emitRow res₁.1 _).1.gates.length
          ≤ res₁.1.gates.length + q * (2 * q) := h2
        _ ≤ b₀.gates.length + t * (2 * q * q) + q * (2 * q) := by omega
        _ = b₀.gates.length + (t + 1) * (2 * q * q) := by ring

/-- Complete constructive `AlgCircuit` witness for `kstFullEval` on `30 * m₀` primary variables and
`10 * m₀ + k * q` Boolean witness variables `(a, b)`, valid over **every commutative ring `R`**. -/
private def kstWitnessCircuit (R : Type) [CommRing R] {m₀ q k : ℕ} [NeZero q]
    (hkq : k * q ≤ 9 * m₀) (hqn0 : q * (480 * k) ≤ 9 * m₀)
    (γ : Fin q → Finset (Fin (480 * k))) :
    AlgCircuit R (30 * m₀ + (10 * m₀ + k * q)) :=
  let b0 := AlgBuilder.init R (30 * m₀ + (10 * m₀ + k * q))
  -- 1. Emit input variable wires `u, y, x` and Boolean witness wires `a, 1-a, b, 1-b`
  let (b1, uW) := emitRow b0 fun b (j : Fin (10 * m₀)) =>
    b.emitVar ⟨(uIdx m₀ j).val, by have := (uIdx m₀ j).isLt; omega⟩
  let (b2, yW) := emitRow b1 fun b (j : Fin (10 * m₀)) =>
    b.emitVar ⟨(yIdx m₀ j).val, by have := (yIdx m₀ j).isLt; omega⟩
  let (b3, xW) := emitRow b2 fun b (j : Fin (10 * m₀)) =>
    b.emitVar ⟨(xIdx m₀ j).val, by have := (xIdx m₀ j).isLt; omega⟩
  let (b4, aW) := emitRow b3 fun b (j : Fin (10 * m₀)) =>
    b.emitVar ⟨30 * m₀ + j.val, by omega⟩
  let (b5, oneSubAW) := emitRow b4 fun b (j : Fin (10 * m₀)) => b.emitOneSub (aW j)
  let (b6, bFlatW) := emitRow b5 fun b (idx : Fin (k * q)) =>
    b.emitVar ⟨30 * m₀ + 10 * m₀ + idx.val, by omega⟩
  let (b7, oneSubBFlatW) := emitRow b6 fun b (idx : Fin (k * q)) => b.emitOneSub (bFlatW idx)
  let bW : Fin k → Fin q → Nat := fun t v =>
    bFlatW ⟨t.val * q + v.val, by
      calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
        _ = (t.val + 1) * q := by ring
        _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
  let oneSubBW : Fin k → Fin q → Nat := fun t v =>
    oneSubBFlatW ⟨t.val * q + v.val, by
      calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
        _ = (t.val + 1) * q := by ring
        _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
  -- 2. Rank-DP table `DP[10*m₀][9*m₀]` and `IsRank[j][r]`
  let (b8, finalDP, isRankW) := buildRankDP b7 aW oneSubAW (10 * m₀) (le_refl _)
  let cardEqNW := finalDP ⟨9 * m₀, by omega⟩
  -- 3. `yA[r]`, `xA[r]`, and `uProd`
  let (b9, yAW) := emitRow b8 fun b (r : Fin (9 * m₀)) =>
    let (b', terms) := emitRow b fun b' (j : Fin (10 * m₀)) => b'.emitMul (isRankW j r) (yW j)
    b'.emitSum ((List.finRange (10 * m₀)).map terms)
  let (b10, xAW) := emitRow b9 fun b (r : Fin (9 * m₀)) =>
    let (b', terms) := emitRow b fun b' (j : Fin (10 * m₀)) => b'.emitMul (isRankW j r) (xW j)
    b'.emitSum ((List.finRange (10 * m₀)).map terms)
  let (b11, uFactors) := emitRow b10 fun b (j : Fin (10 * m₀)) =>
    let s1 := b.emitMul (aW j) (uW j)
    s1.1.emitAdd s1.2 (oneSubAW j)
  let (b12, uProdW) := b11.emitProd ((List.finRange (10 * m₀)).map uFactors)
  -- 4. One-hot check `AllOneHot` across all `k` rows
  let (b13, oneHotW) := emitRow b12 fun b (t : Fin k) =>
    let res := buildOneHotRow b (bW t) (oneSubBW t) q (le_refl q)
    (res.1, res.2.2)
  let (b14, allOneHotW) := b13.emitProd ((List.finRange k).map oneHotW)
  -- 5. Block `β_c(y_A)` product
  let (b15, betaFactors) := emitRow b14 fun b (t : Fin k) =>
    let (b', terms) := emitRow b fun b' (v : Fin q) =>
      b'.emitMul (bW t v) (yAW (betaVarIdx hkq t v))
    b'.emitSum ((List.finRange q).map terms)
  let (b16, betaProdW) := b15.emitProd ((List.finRange k).map betaFactors)
  -- 6. Composed `g_n(x_A)` product via `k`-layer mod-`q` DP
  let (b17, blockFactors) := emitRow b16 fun b (i : Fin q) =>
    let (b', sFinal) := buildModQDP b bW i k (le_refl k)
    let (b'', terms) := emitRow b' fun b'' (v : Fin q) =>
      let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
        fun r => xAW (blockVarIdx hqn0 i r)
      let (b''', gW) := b''.emitProd xList
      b'''.emitMul (sFinal v) gW
    b''.emitSum ((List.finRange q).map terms)
  let (b18, gProdW) := b17.emitProd ((List.finRange q).map blockFactors)
  -- 7. Final 5-way product `CardEqN * AllOneHot * uProd * βProd * gProd`
  let (b19, p1) := b18.emitMul cardEqNW allOneHotW
  let (b20, p2) := b19.emitMul p1 uProdW
  let (b21, p3) := b20.emitMul p2 betaProdW
  let (b22, outW) := b21.emitMul p3 gProdW
  b22.toCircuit outW

/-- Split a Boolean witness assignment `e : FiniteSearch.Assignment (10 * m₀ + k * q)` into `(a, b)`. -/
private def splitA {m₀ k q : ℕ} (e : FiniteSearch.Assignment (10 * m₀ + k * q)) :
    Fin (10 * m₀) → Bool :=
  fun j => e ⟨j.val, by omega⟩

private def splitB {m₀ k q : ℕ} (e : FiniteSearch.Assignment (10 * m₀ + k * q)) :
    Fin k → Fin q → Bool :=
  fun t v => e ⟨10 * m₀ + (t.val * q + v.val), by
    have ht := t.isLt; have hv := v.isLt
    calc 10 * m₀ + (t.val * q + v.val)
        < 10 * m₀ + (t.val * q + q) := by omega
      _ = 10 * m₀ + (t.val + 1) * q := by ring
      _ ≤ 10 * m₀ + k * q := Nat.add_le_add_left (Nat.mul_le_mul_right q ht) _⟩

/-- Construct the unique Boolean witness encoding `(A, c)`. -/
private def packAC {m₀ k q : ℕ} (A : Finset (Fin (10 * m₀))) (c : Fin k → Fin q) :
    FiniteSearch.Assignment (10 * m₀ + k * q) :=
  fun idx =>
    if h : idx.val < 10 * m₀ then
      decide (⟨idx.val, h⟩ ∈ A)
    else
      let rem := idx.val - 10 * m₀
      if hq : 0 < q then
        let t : Fin k := ⟨rem / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
        decide ((c t).val = rem % q)
      else false

private theorem exists_true_of_countTruePrefix_eq_one {q : ℕ} {row : Fin q → Bool}
    (h : countTruePrefix row q = 1) : ∃ v : Fin q, row v = true := by
  rw [countTruePrefix_full] at h
  have hpos : 0 < ((Finset.univ : Finset (Fin q)).filter fun v => row v = true).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

private theorem list_prod_filter_finRange_eq {S : Type} [CommRing S] {m : ℕ}
    (s : Finset (Fin m)) (f : Fin m → S) :
    (((List.finRange m).filter fun r => decide (r ∈ s)).map f).prod = ∏ r ∈ s, f r := by
  classical
  have h1 : (((List.finRange m).filter fun r => decide (r ∈ s)).map f).prod =
      ((List.finRange m).map fun r => if r ∈ s then f r else 1).prod := by
    have hgen : ∀ ls : List (Fin m),
        ((ls.filter fun r => decide (r ∈ s)).map f).prod =
          (ls.map fun r => if r ∈ s then f r else 1).prod := by
      intro ls
      induction ls with
      | nil => simp
      | cons r tl ih =>
          by_cases hr : r ∈ s <;> simp [hr, ih]
    exact hgen (List.finRange m)
  rw [h1, ← Fin.prod_univ_def, Finset.prod_ite_mem, Finset.univ_inter]

/-- Exact size, formal-degree, and pointwise-evaluation specification of `kstWitnessCircuit`. -/
private theorem kstWitnessCircuit_spec (R S : Type) [CommRing R] [CommRing S]
    {m₀ q k : ℕ} [NeZero q] (hkq : k * q ≤ 9 * m₀) (hqn0 : q * (480 * k) ≤ 9 * m₀)
    (hqn : q ≤ 9 * m₀)
    (γ : Fin q → Finset (Fin (480 * k))) (ι : R →+* S) (X : Fin (30 * m₀) → S)
    (e : FiniteSearch.Assignment (10 * m₀ + k * q)) :
    let C := kstWitnessCircuit R hkq hqn0 γ
    C.size ≤ 600 * (9 * m₀ + 2) ^ 3 ∧
    C.formalDegree ≤ 50 * (9 * m₀ + 2) ^ 2 ∧
    C.evalHom ι (concatBoolWitness X e) =
      let a := splitA e
      let b := splitB e
      let A := (Finset.univ : Finset (Fin (10 * m₀))).filter fun j => a j = true
      if hA : A.card = 9 * m₀ then
        if hb : ∀ t : Fin k, countTruePrefix (b t) q = 1 then
          let c : Fin k → Fin q := fun t =>
            Classical.choose (show ∃ v : Fin q, b t v = true by
              have h1 := hb t
              rw [countTruePrefix_full] at h1
              have hpos : 0 < ((Finset.univ : Finset (Fin q)).filter fun v => b t v = true).card := by
                omega
              obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
              exact ⟨v, (Finset.mem_filter.mp hv).2⟩)
          let emb := A.orderEmbOfFin hA
          (∏ j ∈ A, X (uIdx m₀ j)) *
            (∏ t : Fin k, X (yIdx m₀ (emb (betaVarIdx hkq t (c t))))) *
            (∏ i : Fin q, ∏ r ∈ γ (evalPolyMod q c i), X (xIdx m₀ (emb (blockVarIdx hqn0 i r))))
        else 0
      else 0 := by
  classical
  set n := 9 * m₀
  let x := concatBoolWitness X e
  let a := splitA e
  let b := splitB e
  have hconcat_left : ∀ v : Fin (30 * m₀), x ⟨v.val, by omega⟩ = X v := fun v => by
    simp [x, concatBoolWitness, v.isLt]
  have hconcat_a : ∀ j : Fin (10 * m₀),
      x ⟨30 * m₀ + j.val, by omega⟩ = if a j then 1 else 0 := fun j => by
    simp [x, concatBoolWitness, a, splitA]
  have hconcat_b : ∀ idx : Fin (k * q),
      x ⟨30 * m₀ + 10 * m₀ + idx.val, by omega⟩ = if e ⟨10 * m₀ + idx.val, by omega⟩ then 1 else 0 := by
    intro idx
    dsimp only [x, concatBoolWitness]
    have hnot : ¬ (30 * m₀ + 10 * m₀ + idx.val < 30 * m₀) := by omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨30 * m₀ + 10 * m₀ + idx.val - 30 * m₀, by omega⟩ : Fin (10 * m₀ + k * q)) =
        ⟨10 * m₀ + idx.val, by omega⟩ := by ext; simp; omega
    rw [hidx]
  -- Unpack every stage of `kstWitnessCircuit`
  let b0 := AlgBuilder.init R (30 * m₀ + (10 * m₀ + k * q))
  have hs0 : b0.Seeded := (AlgBuilder.init_seeded R _).1
  have hl0 : b0.gates.length = 3 := (AlgBuilder.init_seeded R _).2
  -- Stage 1: input & witness wires
  have h1 := emitRow_spec b0 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨(uIdx m₀ j).val, by have := (uIdx m₀ j).isLt; omega⟩)
    1 1 (fun j => X (uIdx m₀ j)) ι x (fun bl j _ => by
      have hv := bl.emitVar_spec ⟨(uIdx m₀ j).val, by have := (uIdx m₀ j).isLt; omega⟩ ι x
      exact ⟨hv.1, by rw [hv.2.1], hv.2.2.1, hv.2.2.2.1.trans (hconcat_left (uIdx m₀ j)),
        hv.2.2.2.2.le⟩)
  set r1 := emitRow b0 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨(uIdx m₀ j).val, by have := (uIdx m₀ j).isLt; omega⟩)
  have h2 := emitRow_spec r1.1 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨(yIdx m₀ j).val, by have := (yIdx m₀ j).isLt; omega⟩)
    1 1 (fun j => X (yIdx m₀ j)) ι x (fun bl j _ => by
      have hv := bl.emitVar_spec ⟨(yIdx m₀ j).val, by have := (yIdx m₀ j).isLt; omega⟩ ι x
      exact ⟨hv.1, by rw [hv.2.1], hv.2.2.1, hv.2.2.2.1.trans (hconcat_left (yIdx m₀ j)),
        hv.2.2.2.2.le⟩)
  set r2 := emitRow r1.1 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨(yIdx m₀ j).val, by have := (yIdx m₀ j).isLt; omega⟩)
  have h3 := emitRow_spec r2.1 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨(xIdx m₀ j).val, by have := (xIdx m₀ j).isLt; omega⟩)
    1 1 (fun j => X (xIdx m₀ j)) ι x (fun bl j _ => by
      have hv := bl.emitVar_spec ⟨(xIdx m₀ j).val, by have := (xIdx m₀ j).isLt; omega⟩ ι x
      exact ⟨hv.1, by rw [hv.2.1], hv.2.2.1, hv.2.2.2.1.trans (hconcat_left (xIdx m₀ j)),
        hv.2.2.2.2.le⟩)
  set r3 := emitRow r2.1 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨(xIdx m₀ j).val, by have := (xIdx m₀ j).isLt; omega⟩)
  have h4 := emitRow_spec r3.1 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨30 * m₀ + j.val, by omega⟩)
    1 1 (fun j => if a j then (1 : S) else 0) ι x (fun bl j _ => by
      have hv := bl.emitVar_spec ⟨30 * m₀ + j.val, by omega⟩ ι x
      exact ⟨hv.1, by rw [hv.2.1], hv.2.2.1, hv.2.2.2.1.trans (hconcat_a j), hv.2.2.2.2.le⟩)
  set r4 := emitRow r3.1 (fun bl (j : Fin (10 * m₀)) =>
    bl.emitVar ⟨30 * m₀ + j.val, by omega⟩)
  have hs4 : r4.1.Seeded := hs0.mono (h1.1.trans (h2.1.trans (h3.1.trans h4.1)))
  have h5 := emitRow_spec r4.1 (fun bl (j : Fin (10 * m₀)) => bl.emitOneSub (r4.2 j))
    2 1 (fun j => if a j then (0 : S) else 1) ι x (fun bl j hpre => by
      have ho := AlgBuilder.emitOneSub_spec (hs4.mono hpre) (r4.2 j) ι x
      have hj := h4.2.2 j
      refine ⟨ho.1, by rw [ho.2.1], ho.2.2.1, ?_, ?_⟩
      · rw [ho.2.2.2.1, hpre.evalWire_eq hj.1, hj.2.1]; cases a j <;> simp
      · rw [ho.2.2.2.2, hpre.wireDeg_eq hj.1]; exact hj.2.2)
  set r5 := emitRow r4.1 (fun bl (j : Fin (10 * m₀)) => bl.emitOneSub (r4.2 j))
  have h6 := emitRow_spec r5.1 (fun bl (idx : Fin (k * q)) =>
    bl.emitVar ⟨30 * m₀ + 10 * m₀ + idx.val, by omega⟩)
    1 1 (fun idx => if e ⟨10 * m₀ + idx.val, by omega⟩ then (1 : S) else 0) ι x (fun bl idx _ => by
      have hv := bl.emitVar_spec ⟨30 * m₀ + 10 * m₀ + idx.val, by omega⟩ ι x
      exact ⟨hv.1, by rw [hv.2.1], hv.2.2.1, hv.2.2.2.1.trans (hconcat_b idx), hv.2.2.2.2.le⟩)
  set r6 := emitRow r5.1 (fun bl (idx : Fin (k * q)) =>
    bl.emitVar ⟨30 * m₀ + 10 * m₀ + idx.val, by omega⟩)
  have hs6 : r6.1.Seeded := hs4.mono (h5.1.trans h6.1)
  have h7 := emitRow_spec r6.1 (fun bl (idx : Fin (k * q)) => bl.emitOneSub (r6.2 idx))
    2 1 (fun idx => if e ⟨10 * m₀ + idx.val, by omega⟩ then (0 : S) else 1) ι x (fun bl idx hpre => by
      have ho := AlgBuilder.emitOneSub_spec (hs6.mono hpre) (r6.2 idx) ι x
      have hi := h6.2.2 idx
      refine ⟨ho.1, by rw [ho.2.1], ho.2.2.1, ?_, ?_⟩
      · rw [ho.2.2.2.1, hpre.evalWire_eq hi.1, hi.2.1]
        cases e ⟨10 * m₀ + idx.val, by omega⟩ <;> simp
      · rw [ho.2.2.2.2, hpre.wireDeg_eq hi.1]; exact hi.2.2)
  set r7 := emitRow r6.1 (fun bl (idx : Fin (k * q)) => bl.emitOneSub (r6.2 idx))
  have hs7 : r7.1.Seeded := hs6.mono h7.1
  let bW : Fin k → Fin q → Nat := fun t v =>
    r6.2 ⟨t.val * q + v.val, by
      calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
        _ = (t.val + 1) * q := by ring
        _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
  let oneSubBW : Fin k → Fin q → Nat := fun t v =>
    r7.2 ⟨t.val * q + v.val, by
      calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
        _ = (t.val + 1) * q := by ring
        _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
  have h47 : r4.1.IsPrefix r7.1 := h5.1.trans (h6.1.trans h7.1)
  have h57 : r5.1.IsPrefix r7.1 := h6.1.trans h7.1
  have h17 : r1.1.IsPrefix r7.1 := h2.1.trans (h3.1.trans (h4.1.trans h47))
  have h27 : r2.1.IsPrefix r7.1 := h3.1.trans (h4.1.trans h47)
  have h37 : r3.1.IsPrefix r7.1 := h4.1.trans h47
  -- Stage 2: Rank-DP
  have h8 := buildRankDP_spec (n := 9 * m₀) hs7 r4.2 r5.2 a ι x
    (fun j => ⟨lt_of_lt_of_le (h4.2.2 j).1 h47.length_le,
      (h47.evalWire_eq (h4.2.2 j).1 ι x).trans (h4.2.2 j).2.1,
      (h47.wireDeg_eq (h4.2.2 j).1).trans_le (h4.2.2 j).2.2⟩)
    (fun j => ⟨lt_of_lt_of_le (h5.2.2 j).1 h57.length_le,
      (h57.evalWire_eq (h5.2.2 j).1 ι x).trans (h5.2.2 j).2.1,
      (h57.wireDeg_eq (h5.2.2 j).1).trans_le (h5.2.2 j).2.2⟩)
    (10 * m₀) (le_refl _)
  set r8 := buildRankDP r7.1 r4.2 r5.2 (10 * m₀) (le_refl _)
  have hs8 : r8.1.Seeded := hs7.mono h8.1
  -- Stage 3: yA, xA, uProd
  let yAVal : Fin (9 * m₀) → S := fun r =>
    ∑ j : Fin (10 * m₀), (if a j = true ∧ countTruePrefix a j.val = r.val then 1 else 0) * X (yIdx m₀ j)
  let xAVal : Fin (9 * m₀) → S := fun r =>
    ∑ j : Fin (10 * m₀), (if a j = true ∧ countTruePrefix a j.val = r.val then 1 else 0) * X (xIdx m₀ j)
  have h9 := emitRow_spec r8.1
    (fun bl (r : Fin (9 * m₀)) =>
      let (bl', terms) := emitRow bl fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r2.2 j)
      bl'.emitSum ((List.finRange (10 * m₀)).map terms))
    (20 * m₀) (10 * m₀ + 1) yAVal ι x
    (fun bl r hpre => by
      have hts := emitRow_spec bl (fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r2.2 j))
        1 (10 * m₀ + 1)
        (fun j => (if a j = true ∧ countTruePrefix a j.val = r.val then (1 : S) else 0) * X (yIdx m₀ j))
        ι x
        (fun b' j hpre' => by
          have hm := b'.emitMul_spec (r8.2.2 j r) (r2.2 j) ι x
          have hrj := h8.2.2.2 j r j.isLt
          have hyj := h2.2.2 j
          have hp2 := h27.trans (h8.1.trans (hpre.trans hpre'))
          refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
          · rw [hm.2.2.2.1, (hpre.trans hpre').evalWire_eq hrj.1, hrj.2.1,
              hp2.evalWire_eq hyj.1, hyj.2.1]
          · rw [hm.2.2.2.2, (hpre.trans hpre').wireDeg_eq hrj.1, hp2.wireDeg_eq hyj.1]
            have := hrj.2.2; have := hyj.2.2; omega)
      set rt := emitRow bl fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r2.2 j)
      have hsm := AlgBuilder.emitSum_spec ((List.finRange (10 * m₀)).map rt.2)
        (hs8.mono (hpre.trans hts.1))
        (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (hts.2.2 j).1) ι x
      dsimp only
      refine ⟨hts.1.trans hsm.1, ?_, hsm.2.2.1, ?_, ?_⟩
      · have h1' := hts.2.1; have h2' := hsm.2.1
        rw [List.length_map, List.length_finRange] at h2'; omega
      · rw [hsm.2.2.2.1, List.map_map, ← Fin.sum_univ_def]
        exact Finset.sum_congr rfl fun j _ => (hts.2.2 j).2.1
      · exact hsm.2.2.2.2 (10 * m₀ + 1) fun w hw => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (hts.2.2 j).2.2)
  set r9 := emitRow r8.1 (fun bl (r : Fin (9 * m₀)) =>
    let (bl', terms) := emitRow bl fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r2.2 j)
    bl'.emitSum ((List.finRange (10 * m₀)).map terms))
  have hs9 : r9.1.Seeded := hs8.mono h9.1
  have h10 := emitRow_spec r9.1
    (fun bl (r : Fin (9 * m₀)) =>
      let (bl', terms) := emitRow bl fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r3.2 j)
      bl'.emitSum ((List.finRange (10 * m₀)).map terms))
    (20 * m₀) (10 * m₀ + 1) xAVal ι x
    (fun bl r hpre => by
      have hts := emitRow_spec bl (fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r3.2 j))
        1 (10 * m₀ + 1)
        (fun j => (if a j = true ∧ countTruePrefix a j.val = r.val then (1 : S) else 0) * X (xIdx m₀ j))
        ι x
        (fun b' j hpre' => by
          have hm := b'.emitMul_spec (r8.2.2 j r) (r3.2 j) ι x
          have hrj := h8.2.2.2 j r j.isLt
          have hxj := h3.2.2 j
          have hp8 := h9.1.trans (hpre.trans hpre')
          have hp3 := h37.trans (h8.1.trans hp8)
          refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
          · rw [hm.2.2.2.1, hp8.evalWire_eq hrj.1, hrj.2.1, hp3.evalWire_eq hxj.1, hxj.2.1]
          · rw [hm.2.2.2.2, hp8.wireDeg_eq hrj.1, hp3.wireDeg_eq hxj.1]
            have := hrj.2.2; have := hxj.2.2; omega)
      set rt := emitRow bl fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r3.2 j)
      have hsm := AlgBuilder.emitSum_spec ((List.finRange (10 * m₀)).map rt.2)
        (hs9.mono (hpre.trans hts.1))
        (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (hts.2.2 j).1) ι x
      dsimp only
      refine ⟨hts.1.trans hsm.1, ?_, hsm.2.2.1, ?_, ?_⟩
      · have h1' := hts.2.1; have h2' := hsm.2.1
        rw [List.length_map, List.length_finRange] at h2'; omega
      · rw [hsm.2.2.2.1, List.map_map, ← Fin.sum_univ_def]
        exact Finset.sum_congr rfl fun j _ => (hts.2.2 j).2.1
      · exact hsm.2.2.2.2 (10 * m₀ + 1) fun w hw => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (hts.2.2 j).2.2)
  set r10 := emitRow r9.1 (fun bl (r : Fin (9 * m₀)) =>
    let (bl', terms) := emitRow bl fun b' (j : Fin (10 * m₀)) => b'.emitMul (r8.2.2 j r) (r3.2 j)
    bl'.emitSum ((List.finRange (10 * m₀)).map terms))
  have hs10 : r10.1.Seeded := hs9.mono h10.1
  have h11 := emitRow_spec r10.1
    (fun bl (j : Fin (10 * m₀)) =>
      let s1 := bl.emitMul (r4.2 j) (r1.2 j)
      s1.1.emitAdd s1.2 (r5.2 j))
    2 2 (fun j => if a j = true then X (uIdx m₀ j) else 1) ι x
    (fun bl j hpre => by
      have s1 := bl.emitMul_spec (r4.2 j) (r1.2 j) ι x
      have s2 := (bl.emitMul (r4.2 j) (r1.2 j)).1.emitAdd_spec
        (bl.emitMul (r4.2 j) (r1.2 j)).2 (r5.2 j) ι x
      have hp7 := h8.1.trans (h9.1.trans (h10.1.trans hpre))
      have haj := h4.2.2 j; have huj := h1.2.2 j; have h1aj := h5.2.2 j
      refine ⟨s1.1.trans s2.1, by rw [s2.2.1, s1.2.1], s2.2.2.1, ?_, ?_⟩
      · rw [s2.2.2.2.1, s1.2.2.2.1, (h47.trans hp7).evalWire_eq haj.1, haj.2.1,
          (h17.trans hp7).evalWire_eq huj.1, huj.2.1,
          (h57.trans (hp7.trans s1.1)).evalWire_eq h1aj.1, h1aj.2.1]
        cases a j <;> simp
      · rw [s2.2.2.2.2, s1.2.2.2.2, (h47.trans hp7).wireDeg_eq haj.1,
          (h17.trans hp7).wireDeg_eq huj.1, (h57.trans (hp7.trans s1.1)).wireDeg_eq h1aj.1]
        have := haj.2.2; have := huj.2.2; have := h1aj.2.2; omega)
  set r11 := emitRow r10.1 (fun bl (j : Fin (10 * m₀)) =>
    let s1 := bl.emitMul (r4.2 j) (r1.2 j)
    s1.1.emitAdd s1.2 (r5.2 j))
  have h12 := AlgBuilder.emitProd_spec ((List.finRange (10 * m₀)).map r11.2)
    (hs10.mono h11.1)
    (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (h11.2.2 j).1) ι x
  set r12 := r11.1.emitProd ((List.finRange (10 * m₀)).map r11.2)
  have hs12 : r12.1.Seeded := hs10.mono (h11.1.trans h12.1)
  -- Stage 4: One-hot check
  have hp6_12 : r6.1.IsPrefix r12.1 := h7.1.trans (h8.1.trans (h9.1.trans (h10.1.trans (h11.1.trans h12.1))))
  have hp7_12 : r7.1.IsPrefix r12.1 := h8.1.trans (h9.1.trans (h10.1.trans (h11.1.trans h12.1)))
  have h13 := emitRow_spec r12.1
    (fun bl (t : Fin k) =>
      let res := buildOneHotRow bl (bW t) (oneSubBW t) q (le_refl q)
      (res.1, res.2.2))
    (4 * q) q (fun t => if countTruePrefix (b t) q = 1 then 1 else 0) ι x
    (fun bl t hpre => by
      have hoh := buildOneHotRow_spec (hs12.mono hpre) (bW t) (oneSubBW t) (b t) ι x
        (fun v => by
          have hi := h6.2.2 ⟨t.val * q + v.val, by
            calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
              _ = (t.val + 1) * q := by ring
              _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
          exact ⟨lt_of_lt_of_le hi.1 (hp6_12.trans hpre).length_le,
            ((hp6_12.trans hpre).evalWire_eq hi.1 ι x).trans hi.2.1,
            ((hp6_12.trans hpre).wireDeg_eq hi.1).trans_le hi.2.2⟩)
        (fun v => by
          have hi := h7.2.2 ⟨t.val * q + v.val, by
            calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
              _ = (t.val + 1) * q := by ring
              _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
          exact ⟨lt_of_lt_of_le hi.1 (hp7_12.trans hpre).length_le,
            ((hp7_12.trans hpre).evalWire_eq hi.1 ι x).trans hi.2.1,
            ((hp7_12.trans hpre).wireDeg_eq hi.1).trans_le hi.2.2⟩)
        q (le_refl q)
      exact ⟨hoh.1, hoh.2.1, hoh.2.2.2.1, hoh.2.2.2.2.2.1, hoh.2.2.2.2.2.2.2⟩)
  set r13 := emitRow r12.1 (fun bl (t : Fin k) =>
    let res := buildOneHotRow bl (bW t) (oneSubBW t) q (le_refl q)
    (res.1, res.2.2))
  have h14 := AlgBuilder.emitProd_spec ((List.finRange k).map r13.2)
    (hs12.mono h13.1)
    (fun w hw => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact (h13.2.2 t).1) ι x
  set r14 := r13.1.emitProd ((List.finRange k).map r13.2)
  have hs14 : r14.1.Seeded := hs12.mono (h13.1.trans h14.1)
  have hp9_14 : r9.1.IsPrefix r14.1 := h10.1.trans (h11.1.trans (h12.1.trans (h13.1.trans h14.1)))
  have hp6_14 : r6.1.IsPrefix r14.1 := hp6_12.trans (h13.1.trans h14.1)
  -- Stage 5: βProd
  have h15 := emitRow_spec r14.1
    (fun bl (t : Fin k) =>
      let (bl', terms) := emitRow bl fun b' (v : Fin q) =>
        b'.emitMul (bW t v) (r9.2 (betaVarIdx hkq t v))
      bl'.emitSum ((List.finRange q).map terms))
    (2 * q) (10 * m₀ + 2)
    (fun t => ∑ v : Fin q, (if b t v = true then (1 : S) else 0) * yAVal (betaVarIdx hkq t v)) ι x
    (fun bl t hpre => by
      have hts := emitRow_spec bl
        (fun b' (v : Fin q) => b'.emitMul (bW t v) (r9.2 (betaVarIdx hkq t v)))
        1 (10 * m₀ + 2)
        (fun v => (if b t v = true then (1 : S) else 0) * yAVal (betaVarIdx hkq t v)) ι x
        (fun b' v hpre' => by
          have hm := b'.emitMul_spec (bW t v) (r9.2 (betaVarIdx hkq t v)) ι x
          have hbv := h6.2.2 ⟨t.val * q + v.val, by
            calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
              _ = (t.val + 1) * q := by ring
              _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
          have hyv := h9.2.2 (betaVarIdx hkq t v)
          refine ⟨hm.1, by rw [hm.2.1], hm.2.2.1, ?_, ?_⟩
          · rw [hm.2.2.2.1, (hp6_14.trans (hpre.trans hpre')).evalWire_eq hbv.1, hbv.2.1,
              (hp9_14.trans (hpre.trans hpre')).evalWire_eq hyv.1, hyv.2.1]; rfl
          · rw [hm.2.2.2.2, (hp6_14.trans (hpre.trans hpre')).wireDeg_eq hbv.1,
              (hp9_14.trans (hpre.trans hpre')).wireDeg_eq hyv.1]
            have := hbv.2.2; have := hyv.2.2; omega)
      set rt := emitRow bl fun b' (v : Fin q) => b'.emitMul (bW t v) (r9.2 (betaVarIdx hkq t v))
      have hsm := AlgBuilder.emitSum_spec ((List.finRange q).map rt.2)
        (hs14.mono (hpre.trans hts.1))
        (fun w hw => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact (hts.2.2 v).1) ι x
      dsimp only
      refine ⟨hts.1.trans hsm.1, ?_, hsm.2.2.1, ?_, ?_⟩
      · have h1' := hts.2.1; have h2' := hsm.2.1
        rw [List.length_map, List.length_finRange] at h2'; omega
      · rw [hsm.2.2.2.1, List.map_map, ← Fin.sum_univ_def]
        exact Finset.sum_congr rfl fun v _ => (hts.2.2 v).2.1
      · exact hsm.2.2.2.2 (10 * m₀ + 2) fun w hw => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact (hts.2.2 v).2.2)
  set r15 := emitRow r14.1 (fun bl (t : Fin k) =>
    let (bl', terms) := emitRow bl fun b' (v : Fin q) =>
      b'.emitMul (bW t v) (r9.2 (betaVarIdx hkq t v))
    bl'.emitSum ((List.finRange q).map terms))
  have h16 := AlgBuilder.emitProd_spec ((List.finRange k).map r15.2)
    (hs14.mono h15.1)
    (fun w hw => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact (h15.2.2 t).1) ι x
  set r16 := r15.1.emitProd ((List.finRange k).map r15.2)
  have hs16 : r16.1.Seeded := hs14.mono (h15.1.trans h16.1)
  -- Stage 6: gProd via `k`-layer mod-`q` DP
  have hp6_16 : r6.1.IsPrefix r16.1 := hp6_14.trans (h15.1.trans h16.1)
  have hp10_16 : r10.1.IsPrefix r16.1 := h11.1.trans (h12.1.trans (h13.1.trans (h14.1.trans (h15.1.trans h16.1))))
  -- Size & degree bounds for each block `i : Fin q` unconditionally, and exact value when `b` is one-hot!
  have hblock_step : ∀ (bl : AlgBuilder R (30 * m₀ + (10 * m₀ + k * q))) (i : Fin q),
      r16.1.IsPrefix bl →
      let step :=
        let (b', sFinal) := buildModQDP bl bW i k (le_refl k)
        let (b'', terms) := emitRow b' fun b'' (v : Fin q) =>
          let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
            fun r => r10.2 (blockVarIdx hqn0 i r)
          let (b''', gW) := b''.emitProd xList
          b'''.emitMul (sFinal v) gW
        b''.emitSum ((List.finRange q).map terms)
      bl.IsPrefix step.1 ∧
      step.1.gates.length ≤ bl.gates.length + (k * (2 * q * q) + q * (480 * k + 1) + q) ∧
      step.2 < step.1.gates.length ∧
      step.1.wireDeg step.2 ≤ k + 480 * k * (10 * m₀ + 1) ∧
      (∀ (c : Fin k → Fin q), (∀ t v, b t v = true ↔ v = c t) →
        step.1.evalWire ι x step.2 = ∏ r ∈ γ (evalPolyMod q c i), xAVal (blockVarIdx hqn0 i r)) := by
    intro bl i hpre
    have hsb : bl.Seeded := hs16.mono hpre
    have hmod := buildModQDP_spec_cond hsb bW False (fun _ => ⟨0, NeZero.pos q⟩) i ι x
      (fun t v => by
        have hbv := h6.2.2 ⟨t.val * q + v.val, by
          calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
            _ = (t.val + 1) * q := by ring
            _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
        exact ⟨lt_of_lt_of_le hbv.1 (hp6_16.trans hpre).length_le, False.elim,
          ((hp6_16.trans hpre).wireDeg_eq hbv.1).trans_le hbv.2.2⟩)
      k (le_refl k)
    set rm := buildModQDP bl bW i k (le_refl k)
    have hterms := emitRow_spec rm.1
      (fun b'' (v : Fin q) =>
        let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
          fun r => r10.2 (blockVarIdx hqn0 i r)
        let (b''', gW) := b''.emitProd xList
        b'''.emitMul (rm.2 v) gW)
      (480 * k + 1) (k + 480 * k * (10 * m₀ + 1))
      (fun v => rm.1.evalWire ι x (rm.2 v) * ∏ r ∈ γ v, xAVal (blockVarIdx hqn0 i r)) ι x
      (fun b'' v hpm => by
        let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
          fun r => r10.2 (blockVarIdx hqn0 i r)
        have hxlen : xList.length ≤ 480 * k := by
          dsimp only [xList]
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
        have hp10_b : r10.1.IsPrefix b'' := hp10_16.trans (hpre.trans (hmod.1.trans hpm))
        have hg := AlgBuilder.emitProd_spec xList (hsb.mono (hmod.1.trans hpm))
          (fun w hw => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
            exact lt_of_lt_of_le (h10.2.2 (blockVarIdx hqn0 i r)).1 hp10_b.length_le) ι x
        have hm := (b''.emitProd xList).1.emitMul_spec (rm.2 v) (b''.emitProd xList).2 ι x
        refine ⟨hg.1.trans hm.1, ?_, hm.2.2.1, ?_, ?_⟩
        · rw [hm.2.1, hg.2.1]; omega
        · rw [hm.2.2.2.1, (hpm.trans hg.1).evalWire_eq (hmod.2.2 v).1, hg.2.2.2.1]
          congr 1
          dsimp only [xList]
          rw [List.map_map]
          have hcong : (((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
              (b''.evalWire ι x ∘ fun r => r10.2 (blockVarIdx hqn0 i r))).prod =
              (((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
                fun r => xAVal (blockVarIdx hqn0 i r)).prod := by
            apply congrArg List.prod
            refine List.map_congr_left fun r _ => ?_
            exact (hp10_b.evalWire_eq (h10.2.2 _).1 ι x).trans (h10.2.2 _).2.1
          rw [hcong, list_prod_filter_finRange_eq]
        · rw [hm.2.2.2.2, (hpm.trans hg.1).wireDeg_eq (hmod.2.2 v).1]
          have hd1 := (hmod.2.2 v).2.2
          have hd2 := hg.2.2.2.2 (10 * m₀ + 1) fun w hw => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
            exact (hp10_b.wireDeg_eq (h10.2.2 _).1).trans_le (h10.2.2 _).2.2
          have hd3 : xList.length * (10 * m₀ + 1) ≤ 480 * k * (10 * m₀ + 1) :=
            Nat.mul_le_mul_right _ hxlen
          omega)
    set rts := emitRow rm.1 (fun b'' (v : Fin q) =>
      let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
        fun r => r10.2 (blockVarIdx hqn0 i r)
      let (b''', gW) := b''.emitProd xList
      b'''.emitMul (rm.2 v) gW)
    have hsm := AlgBuilder.emitSum_spec ((List.finRange q).map rts.2)
      (hsb.mono (hmod.1.trans hterms.1))
      (fun w hw => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact (hterms.2.2 v).1) ι x
    have hstep_eq :
        (let (b', sFinal) := buildModQDP bl bW i k (le_refl k)
         let (b'', terms) := emitRow b' fun b'' (v : Fin q) =>
           let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
             fun r => r10.2 (blockVarIdx hqn0 i r)
           let (b''', gW) := b''.emitProd xList
           b'''.emitMul (sFinal v) gW
         b''.emitSum ((List.finRange q).map terms)) =
        rts.1.emitSum ((List.finRange q).map rts.2) := rfl
    change bl.IsPrefix (rts.1.emitSum ((List.finRange q).map rts.2)).1 ∧
      (rts.1.emitSum ((List.finRange q).map rts.2)).1.gates.length ≤
        bl.gates.length + (k * (2 * q * q) + q * (480 * k + 1) + q) ∧
      (rts.1.emitSum ((List.finRange q).map rts.2)).2 <
        (rts.1.emitSum ((List.finRange q).map rts.2)).1.gates.length ∧
      (rts.1.emitSum ((List.finRange q).map rts.2)).1.wireDeg
        (rts.1.emitSum ((List.finRange q).map rts.2)).2 ≤ k + 480 * k * (10 * m₀ + 1) ∧
      (∀ (c : Fin k → Fin q), (∀ t v, b t v = true ↔ v = c t) →
        (rts.1.emitSum ((List.finRange q).map rts.2)).1.evalWire ι x
          (rts.1.emitSum ((List.finRange q).map rts.2)).2 =
          ∏ r ∈ γ (evalPolyMod q c i), xAVal (blockVarIdx hqn0 i r))
    refine ⟨hmod.1.trans (hterms.1.trans hsm.1), ?_, hsm.2.2.1, ?_, fun c hc => ?_⟩
    · have h1' := hmod.2.1; have h2' := hterms.2.1; have h3' := hsm.2.1
      rw [List.length_map, List.length_finRange] at h3'; omega
    · exact hsm.2.2.2.2 (k + 480 * k * (10 * m₀ + 1)) fun w hw => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact (hterms.2.2 v).2.2
    · have hmod_c := buildModQDP_spec_cond hsb bW True c i ι x (fun t v => by
        have hbv := h6.2.2 ⟨t.val * q + v.val, by
          calc t.val * q + v.val < t.val * q + q := Nat.add_lt_add_left v.isLt _
            _ = (t.val + 1) * q := by ring
            _ ≤ k * q := Nat.mul_le_mul_right q t.isLt⟩
        refine ⟨lt_of_lt_of_le hbv.1 (hp6_16.trans hpre).length_le, fun _ => ?_,
          ((hp6_16.trans hpre).wireDeg_eq hbv.1).trans_le hbv.2.2⟩
        rw [(hp6_16.trans hpre).evalWire_eq hbv.1, hbv.2.1]
        change (if b t v = true then (1 : S) else 0) = if v = c t then 1 else 0
        by_cases hv : v = c t
        · subst hv; rw [(hc t (c t)).mpr rfl]; simp
        · have hf : ¬ (b t v = true) := fun h => hv ((hc t v).mp h)
          simp [hv, hf]) k (le_refl k)
      rw [hsm.2.2.2.1, List.map_map, ← Fin.sum_univ_def]
      simp only [Function.comp_apply]
      have heq_sum : (∑ v : Fin q, rts.1.evalWire ι x (rts.2 v)) =
          ∑ v : Fin q, (if evalPolyMod q c i = v then (1 : S) else 0) *
            ∏ r ∈ γ v, xAVal (blockVarIdx hqn0 i r) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [(hterms.2.2 v).2.1, (hmod_c.2.2 v).2.1 trivial, partialPolyMod_full]
        have hiff : (evalPolyMod q c i).val = v.val ↔ evalPolyMod q c i = v :=
          ⟨Fin.ext, congrArg Fin.val⟩
        simp [hiff]
      rw [heq_sum, Finset.sum_eq_single (evalPolyMod q c i)]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let hbProp : Prop := ∀ t : Fin k, countTruePrefix (b t) q = 1
  let cChosen : hbProp → (Fin k → Fin q) := fun hb t =>
    Classical.choose (exists_true_of_countTruePrefix_eq_one (hb t))
  have hcChosen_iff : ∀ (hb : hbProp) (t : Fin k) (v : Fin q), b t v = true ↔ v = cChosen hb t := by
    intro hb t v
    have hc_true : b t (cChosen hb t) = true :=
      Classical.choose_spec (exists_true_of_countTruePrefix_eq_one (hb t))
    constructor
    · intro hv
      have hcard := hb t
      rw [countTruePrefix_full] at hcard
      set s := (Finset.univ : Finset (Fin q)).filter fun u => b t u = true
      have hm1 : v ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hm2 : cChosen hb t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_true⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
      rw [hu, Finset.mem_singleton] at hm1 hm2
      exact hm1.trans hm2.symm
    · rintro rfl; exact hc_true
  have h17 := emitRow_spec_cond r16.1
    (fun bl (i : Fin q) =>
      let (b', sFinal) := buildModQDP bl bW i k (le_refl k)
      let (b'', terms) := emitRow b' fun b'' (v : Fin q) =>
        let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
          fun r => r10.2 (blockVarIdx hqn0 i r)
        let (b''', gW) := b''.emitProd xList
        b'''.emitMul (sFinal v) gW
      b''.emitSum ((List.finRange q).map terms))
    (k * (2 * q * q) + q * (480 * k + 1) + q) (k + 480 * k * (10 * m₀ + 1))
    hbProp (fun i => if hb : hbProp then ∏ r ∈ γ (evalPolyMod q (cChosen hb) i), xAVal (blockVarIdx hqn0 i r) else 0)
    ι x
    (fun bl i hpre => by
      have hst := hblock_step bl i hpre
      refine ⟨hst.1, hst.2.1, hst.2.2.1, fun hb => ?_, hst.2.2.2.1⟩
      simp only [hb, ↓reduceDIte]
      exact hst.2.2.2.2 (cChosen hb) (hcChosen_iff hb))
  set r17 := emitRow r16.1 (fun bl (i : Fin q) =>
    let (b', sFinal) := buildModQDP bl bW i k (le_refl k)
    let (b'', terms) := emitRow b' fun b'' (v : Fin q) =>
      let xList := ((List.finRange (480 * k)).filter fun r => decide (r ∈ γ v)).map
        fun r => r10.2 (blockVarIdx hqn0 i r)
      let (b''', gW) := b''.emitProd xList
      b'''.emitMul (sFinal v) gW
    b''.emitSum ((List.finRange q).map terms))
  have h18 := AlgBuilder.emitProd_spec ((List.finRange q).map r17.2)
    (hs16.mono h17.1)
    (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (h17.2.2 i).1) ι x
  set r18 := r17.1.emitProd ((List.finRange q).map r17.2)
  -- Stage 7: 5-way output product
  let cardEqNW := r8.2.1 ⟨9 * m₀, by omega⟩
  have h19 := r18.1.emitMul_spec cardEqNW r14.2 ι x
  set r19 := r18.1.emitMul cardEqNW r14.2
  have h20 := r19.1.emitMul_spec r19.2 r12.2 ι x
  set r20 := r19.1.emitMul r19.2 r12.2
  have h21 := r20.1.emitMul_spec r20.2 r16.2 ι x
  set r21 := r20.1.emitMul r20.2 r16.2
  have h22 := r21.1.emitMul_spec r21.2 r18.2 ι x
  set r22 := r21.1.emitMul r21.2 r18.2
  -- Prefix links to `r18`..`r21`
  have hp8_18 : r8.1.IsPrefix r18.1 :=
    h9.1.trans (h10.1.trans (h11.1.trans (h12.1.trans
      (h13.1.trans (h14.1.trans (h15.1.trans (h16.1.trans (h17.1.trans h18.1))))))))
  have hp14_18 : r14.1.IsPrefix r18.1 := h15.1.trans (h16.1.trans (h17.1.trans h18.1))
  have hp12_19 : r12.1.IsPrefix r19.1 := (h13.1.trans (h14.1.trans hp14_18)).trans h19.1
  have hp16_20 : r16.1.IsPrefix r20.1 := (h17.1.trans h18.1).trans (h19.1.trans h20.1)
  have hp18_21 : r18.1.IsPrefix r21.1 := h19.1.trans (h20.1.trans h21.1)
  have hk_le_n : k ≤ n := by
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * q := Nat.mul_le_mul_left k hq1
      _ ≤ n := hkq
  have hm0_le : 10 * m₀ ≤ 2 * n := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Size bound `C.size ≤ 600 * (n + 2)^3`
    change r22.1.gates.length + 1 ≤ 600 * (n + 2) ^ 3
    have hlen_chain : r22.1.gates.length ≤
        3 + 10 * m₀ + 10 * m₀ + 10 * m₀ + 10 * m₀ + 10 * m₀ * 2 +
        k * q + k * q * 2 +
        10 * m₀ * (4 * (9 * m₀) + 3) +
        (9 * m₀) * (20 * m₀) + (9 * m₀) * (20 * m₀) +
        10 * m₀ * 2 + 10 * m₀ +
        k * (4 * q) + k +
        k * (2 * q) + k +
        q * (k * (2 * q * q) + q * (480 * k + 1) + q) + q + 4 := by
      have s1 := h1.2.1; have s2 := h2.2.1; have s3 := h3.2.1; have s4 := h4.2.1
      have s5 := h5.2.1; have s6 := h6.2.1; have s7 := h7.2.1; have s8 := h8.2.1
      have s9 := h9.2.1; have s10 := h10.2.1; have s11 := h11.2.1; have s12 := h12.2.1
      have s13 := h13.2.1; have s14 := h14.2.1; have s15 := h15.2.1; have s16 := h16.2.1
      have s17 := h17.2.1; have s18 := h18.2.1
      have s19 := h19.2.1; have s20 := h20.2.1; have s21 := h21.2.1; have s22 := h22.2.1
      simp only [List.length_map, List.length_finRange] at s12 s14 s16 s18
      omega
    have hq_cube : q * (k * (2 * q * q) + q * (480 * k + 1) + q) ≤ 2 * n ^ 3 + 3 * n ^ 2 := by
      have h3' : 2 * (k * q) * (q * q) ≤ 2 * n * (n * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hkq) (Nat.mul_le_mul hqn hqn)
      have h4' : q * (q * (480 * k)) ≤ n * n := Nat.mul_le_mul hqn hqn0
      have h5' : q * q ≤ n * n := Nat.mul_le_mul hqn hqn
      have h6' : q * (k * (2 * q * q) + q * (480 * k + 1) + q) =
          2 * (k * q) * (q * q) + q * (q * (480 * k)) + 2 * (q * q) := by ring
      have hpow : 2 * n * (n * n) = 2 * n ^ 3 ∧ n * n = n ^ 2 := ⟨by ring, by ring⟩
      omega
    have hlin : 3 + 10 * m₀ + 10 * m₀ + 10 * m₀ + 10 * m₀ + 10 * m₀ * 2 +
        k * q + k * q * 2 + 10 * m₀ * (4 * (9 * m₀) + 3) +
        (9 * m₀) * (20 * m₀) + (9 * m₀) * (20 * m₀) +
        10 * m₀ * 2 + 10 * m₀ + k * (4 * q) + k + k * (2 * q) + k + q + 4 + 1 ≤
        10 * n ^ 2 + 40 * n + 8 := by
      have h10m : 10 * m₀ * (4 * (9 * m₀) + 3) + (9 * m₀) * (20 * m₀) + (9 * m₀) * (20 * m₀) =
          720 * (m₀ * m₀) + 30 * m₀ := by ring
      have h720 : 720 * (m₀ * m₀) ≤ 10 * n ^ 2 := by
        have : 10 * n ^ 2 = 810 * (m₀ * m₀) := by dsimp only [n]; ring
        omega
      have hk1 : k * (4 * q) = 4 * (k * q) := by ring
      have hk2 : k * (2 * q) = 2 * (k * q) := by ring
      have hn_eq : 9 * m₀ = n := rfl
      omega
    have hcub : 2 * n ^ 3 + 13 * n ^ 2 + 40 * n + 8 ≤ 600 * (n + 2) ^ 3 := by
      have hexp : 600 * (n + 2) ^ 3 = 600 * n ^ 3 + 3600 * n ^ 2 + 7200 * n + 4800 := by ring
      omega
    omega
  · -- Formal degree bound `C.formalDegree ≤ 50 * (n + 2)^2`
    change r22.1.wireDeg r22.2 ≤ 50 * (n + 2) ^ 2
    have hd_card : r18.1.wireDeg cardEqNW ≤ 10 * m₀ :=
      (hp8_18.wireDeg_eq (h8.2.2.1 ⟨n, by omega⟩).1).trans_le (h8.2.2.1 ⟨n, by omega⟩).2.2
    have hd_oh : r18.1.wireDeg r14.2 ≤ k * q := by
      have h14d := h14.2.2.2.2 q fun w hw => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact (h13.2.2 t).2.2
      simp only [List.length_map, List.length_finRange] at h14d
      exact (hp14_18.wireDeg_eq h14.2.2.1).trans_le h14d
    have hd_u : r19.1.wireDeg r12.2 ≤ 10 * m₀ * 2 := by
      have h12d := h12.2.2.2.2 2 fun w hw => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (h11.2.2 j).2.2
      simp only [List.length_map, List.length_finRange] at h12d
      exact (hp12_19.wireDeg_eq h12.2.2.1).trans_le h12d
    have hd_beta : r20.1.wireDeg r16.2 ≤ k * (10 * m₀ + 2) := by
      have h16d := h16.2.2.2.2 (10 * m₀ + 2) fun w hw => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact (h15.2.2 t).2.2
      simp only [List.length_map, List.length_finRange] at h16d
      exact (hp16_20.wireDeg_eq h16.2.2.1).trans_le h16d
    have hd_g : r21.1.wireDeg r18.2 ≤ q * (k + 480 * k * (10 * m₀ + 1)) := by
      have h18d := h18.2.2.2.2 (k + 480 * k * (10 * m₀ + 1)) fun w hw => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (h17.2.2 i).2.2
      simp only [List.length_map, List.length_finRange] at h18d
      exact (hp18_21.wireDeg_eq h18.2.2.1).trans_le h18d
    have hdeg_g_le : q * (k + 480 * k * (10 * m₀ + 1)) ≤ n + n * (2 * n + 1) := by
      have h1' : q * (k + 480 * k * (10 * m₀ + 1)) = k * q + (q * (480 * k)) * (10 * m₀ + 1) := by ring
      rw [h1']
      have h2' : (q * (480 * k)) * (10 * m₀ + 1) ≤ n * (2 * n + 1) :=
        Nat.mul_le_mul hqn0 (by omega)
      omega
    have hdeg_beta_le : k * (10 * m₀ + 2) ≤ n * (2 * n + 2) :=
      Nat.mul_le_mul hk_le_n (by omega)
    have hdeg_out : r22.1.wireDeg r22.2 =
        r18.1.wireDeg cardEqNW + r18.1.wireDeg r14.2 + r19.1.wireDeg r12.2 +
          r20.1.wireDeg r16.2 + r21.1.wireDeg r18.2 := by
      rw [h22.2.2.2.2, h21.2.2.2.2, h20.2.2.2.2, h19.2.2.2.2]
    rw [hdeg_out]
    have hsq : 50 * (n + 2) ^ 2 = 50 * (n * n) + 200 * n + 200 := by ring
    have hb1 : n * (2 * n + 2) = 2 * (n * n) + 2 * n := by ring
    have hb2 : n * (2 * n + 1) = 2 * (n * n) + n := by ring
    omega
  · -- Exact evaluation identity over arbitrary `CommRing S`
    change r22.1.evalWire ι x r22.2 = _
    have hev_out : r22.1.evalWire ι x r22.2 =
        r18.1.evalWire ι x cardEqNW * r18.1.evalWire ι x r14.2 *
          r19.1.evalWire ι x r12.2 * r20.1.evalWire ι x r16.2 *
          r21.1.evalWire ι x r18.2 := by
      rw [h22.2.2.2.1, h21.2.2.2.1, h20.2.2.2.1, h19.2.2.2.1]
    rw [hev_out]
    set A := (Finset.univ : Finset (Fin (10 * m₀))).filter fun j => a j = true
    have hev_card : r18.1.evalWire ι x cardEqNW = if A.card = n then 1 else 0 := by
      rw [hp8_18.evalWire_eq (h8.2.2.1 ⟨n, by omega⟩).1, (h8.2.2.1 ⟨n, by omega⟩).2.1,
        countTruePrefix_full]
    have hev_oh : r18.1.evalWire ι x r14.2 = if hbProp then 1 else 0 := by
      rw [hp14_18.evalWire_eq h14.2.2.1, h14.2.2.2.1, List.map_map, ← Fin.prod_univ_def]
      simp only [Function.comp_apply]
      have hprod : (∏ t : Fin k, r13.1.evalWire ι x (r13.2 t)) =
          ∏ t : Fin k, if countTruePrefix (b t) q = 1 then (1 : S) else 0 :=
        Finset.prod_congr rfl fun t _ => (h13.2.2 t).2.1
      rw [hprod]
      by_cases hb : hbProp
      · simp only [hb, ↓reduceIte]
        exact Finset.prod_eq_one fun t _ => by simp [hb t]
      · simp only [hb, ↓reduceIte]
        have hex : ∃ t : Fin k, countTruePrefix (b t) q ≠ 1 := by
          unfold hbProp at hb; push Not at hb; exact hb
        obtain ⟨t₀, ht₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])
    rw [hev_card, hev_oh]
    change (if A.card = n then (1 : S) else 0) * (if hbProp then 1 else 0) *
        r19.1.evalWire ι x r12.2 * r20.1.evalWire ι x r16.2 * r21.1.evalWire ι x r18.2 =
      if hA : A.card = n then
        if hb : hbProp then
          let c := cChosen hb
          let emb := A.orderEmbOfFin hA
          (∏ j ∈ A, X (uIdx m₀ j)) *
            (∏ t : Fin k, X (yIdx m₀ (emb (betaVarIdx hkq t (c t))))) *
            (∏ i : Fin q, ∏ r ∈ γ (evalPolyMod q c i), X (xIdx m₀ (emb (blockVarIdx hqn0 i r))))
        else 0
      else 0
    by_cases hA : A.card = n
    · simp only [hA, ↓reduceDIte, ↓reduceIte, one_mul]
      by_cases hb : hbProp
      · simp only [hb, ↓reduceDIte, ↓reduceIte, one_mul]
        let c := cChosen hb
        let emb := A.orderEmbOfFin hA
        have hyA_eq : ∀ r : Fin n, yAVal r = X (yIdx m₀ (emb r)) := fun r => by
          dsimp only [yAVal]
          rw [Finset.sum_eq_single (emb r)]
          · have hiff := (orderEmbOfFin_eq_iff_countTruePrefix a hA r (emb r)).mp rfl
            simp [hiff.1, hiff.2]
          · intro j _ hjne
            have hnot : ¬ (a j = true ∧ countTruePrefix a j.val = r.val) := fun h =>
              hjne ((orderEmbOfFin_eq_iff_countTruePrefix a hA r j).mpr h).symm
            simp [hnot]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hxA_eq : ∀ r : Fin n, xAVal r = X (xIdx m₀ (emb r)) := fun r => by
          dsimp only [xAVal]
          rw [Finset.sum_eq_single (emb r)]
          · have hiff := (orderEmbOfFin_eq_iff_countTruePrefix a hA r (emb r)).mp rfl
            simp [hiff.1, hiff.2]
          · intro j _ hjne
            have hnot : ¬ (a j = true ∧ countTruePrefix a j.val = r.val) := fun h =>
              hjne ((orderEmbOfFin_eq_iff_countTruePrefix a hA r j).mpr h).symm
            simp [hnot]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hu_eq : r19.1.evalWire ι x r12.2 = ∏ j ∈ A, X (uIdx m₀ j) := by
          rw [hp12_19.evalWire_eq h12.2.2.1, h12.2.2.2.1, List.map_map, ← Fin.prod_univ_def]
          simp only [Function.comp_apply]
          have h1' : (∏ j : Fin (10 * m₀), r11.1.evalWire ι x (r11.2 j)) =
              ∏ j : Fin (10 * m₀), if j ∈ A then X (uIdx m₀ j) else 1 :=
            Finset.prod_congr rfl fun j _ => by
              rw [(h11.2.2 j).2.1]
              by_cases hj : a j = true <;> simp [A, hj]
          rw [h1', Finset.prod_ite_mem, Finset.univ_inter]
        have hbeta_eq : r20.1.evalWire ι x r16.2 =
            ∏ t : Fin k, X (yIdx m₀ (emb (betaVarIdx hkq t (c t)))) := by
          rw [hp16_20.evalWire_eq h16.2.2.1, h16.2.2.2.1, List.map_map, ← Fin.prod_univ_def]
          simp only [Function.comp_apply]
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [(h15.2.2 t).2.1, Finset.sum_eq_single (c t)]
          · simp [(hcChosen_iff hb t (c t)).mpr rfl, hyA_eq]
          · intro v _ hv
            have hf : ¬ (b t v = true) := fun h => hv ((hcChosen_iff hb t v).mp h)
            simp [hf]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hg_eq : r21.1.evalWire ι x r18.2 =
            ∏ i : Fin q, ∏ r ∈ γ (evalPolyMod q c i), X (xIdx m₀ (emb (blockVarIdx hqn0 i r))) := by
          rw [hp18_21.evalWire_eq h18.2.2.1, h18.2.2.2.1, List.map_map, ← Fin.prod_univ_def]
          simp only [Function.comp_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [(h17.2.2 i).2.1 hb]
          simp only [hb, ↓reduceDIte]
          exact Finset.prod_congr rfl fun r _ => hxA_eq (blockVarIdx hqn0 i r)
        rw [hu_eq, hbeta_eq, hg_eq]
      · simp [hb]
    · simp [hA]

/-- Bijection summation identity: summing `kstWitnessCircuit` over all `2 ^ (10 * m₀ + k * q)`
Boolean assignments reproduces `kstFullEval` identically over every commutative ring `S`. -/
private theorem sum_kstWitnessCircuit_eq_kstFullEval (R S : Type) [CommRing R] [CommRing S]
    {m₀ q k : ℕ} [NeZero q] (hkq : k * q ≤ 9 * m₀) (hqn0 : q * (480 * k) ≤ 9 * m₀)
    (hqn : q ≤ 9 * m₀) (γ : Fin q → Finset (Fin (480 * k)))
    (ι : R →+* S) (X : Fin (30 * m₀) → S) :
    ((allAssignments (10 * m₀ + k * q)).map fun e =>
      (kstWitnessCircuit R hkq hqn0 γ).evalHom ι (concatBoolWitness X e)).sum =
      kstFullEval hkq hqn0 γ X := by
  classical
  have hall_nodup : ∀ w : ℕ, (allAssignments w).Nodup ∧ ∀ e : FiniteSearch.Assignment w, e ∈ allAssignments w := by
    intro w
    induction w with
    | zero =>
        refine ⟨List.nodup_singleton _, fun e => ?_⟩
        have he : e = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [he]; simp [allAssignments]
    | succ w ih =>
        constructor
        · unfold allAssignments
          rw [List.nodup_append]
          refine ⟨ih.1.map fun e₁ e₂ h => funext fun i => by simpa [consAssign] using congrFun h i.succ,
            ih.1.map fun e₁ e₂ h => funext fun i => by simpa [consAssign] using congrFun h i.succ, ?_⟩
          intro e₁ h1 e₂ h2 heq
          subst heq
          obtain ⟨a₁, _, ha₁⟩ := List.mem_map.mp h1
          obtain ⟨a₂, _, ha₂⟩ := List.mem_map.mp h2
          have h0 := congrFun (ha₁.trans ha₂.symm) 0
          simp [consAssign] at h0
        · intro e
          unfold allAssignments
          rw [List.mem_append, List.mem_map, List.mem_map]
          have hrec : consAssign (e 0) (fun i => e i.succ) = e := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          cases h0 : e 0
          · left; exact ⟨fun i => e i.succ, ih.2 _, by rw [← h0]; exact hrec⟩
          · right; exact ⟨fun i => e i.succ, ih.2 _, by rw [← h0]; exact hrec⟩
  have hsum_univ : ∀ (g : FiniteSearch.Assignment (10 * m₀ + k * q) → S),
      ((allAssignments (10 * m₀ + k * q)).map g).sum =
        ∑ e : FiniteSearch.Assignment (10 * m₀ + k * q), g e := by
    intro g
    have hnd := (hall_nodup (10 * m₀ + k * q)).1
    have hmem := (hall_nodup (10 * m₀ + k * q)).2
    have hfin : (allAssignments (10 * m₀ + k * q)).toFinset = Finset.univ := by
      ext e; simp [hmem e]
    rw [← List.sum_toFinset _ hnd, hfin]
  rw [hsum_univ]
  have hpoint : ∑ e : FiniteSearch.Assignment (10 * m₀ + k * q),
      (kstWitnessCircuit R hkq hqn0 γ).evalHom ι (concatBoolWitness X e) =
      ∑ e : FiniteSearch.Assignment (10 * m₀ + k * q),
        let a := splitA e
        let b := splitB e
        let A := (Finset.univ : Finset (Fin (10 * m₀))).filter fun j => a j = true
        if hA : A.card = 9 * m₀ then
          if hb : ∀ t : Fin k, countTruePrefix (b t) q = 1 then
            let c : Fin k → Fin q := fun t =>
              Classical.choose (show ∃ v : Fin q, b t v = true by
                have h1 := hb t; rw [countTruePrefix_full] at h1
                have hpos : 0 < ((Finset.univ : Finset (Fin q)).filter fun v => b t v = true).card := by omega
                obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
                exact ⟨v, (Finset.mem_filter.mp hv).2⟩)
            let emb := A.orderEmbOfFin hA
            (∏ j ∈ A, X (uIdx m₀ j)) *
              (∏ t : Fin k, X (yIdx m₀ (emb (betaVarIdx hkq t (c t))))) *
              (∏ i : Fin q, ∏ r ∈ γ (evalPolyMod q c i), X (xIdx m₀ (emb (blockVarIdx hqn0 i r))))
          else 0
        else 0 :=
    Finset.sum_congr rfl fun e _ => (kstWitnessCircuit_spec R S hkq hqn0 hqn γ ι X e).2.2
  rw [hpoint]
  -- Reindex the nonzero terms via `(A, c) ↦ packAC A c`
  let dom := ((Finset.univ : Finset (Fin (10 * m₀))).powersetCard (9 * m₀)) ×ˢ
    (Finset.univ : Finset (Fin k → Fin q))
  have hpack_splitA : ∀ (A : Finset (Fin (10 * m₀))) (c : Fin k → Fin q),
      (Finset.univ.filter fun j : Fin (10 * m₀) => splitA (packAC A c) j = true) = A := by
    intro A c; ext j; simp [splitA, packAC]
  have hpack_splitB : ∀ (A : Finset (Fin (10 * m₀))) (c : Fin k → Fin q) (t : Fin k) (v : Fin q),
      splitB (packAC A c) t v = true ↔ v = c t := by
    intro A c t v
    have hqpos : 0 < q := NeZero.pos q
    have hge : ¬ (10 * m₀ + (t.val * q + v.val) < 10 * m₀) := by omega
    have hdiv : (t.val * q + v.val) / q = t.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hmod : (t.val * q + v.val) % q = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    simp only [splitB, packAC, hge, ↓reduceDIte, Nat.add_sub_cancel_left, hqpos, hdiv, hmod,
      Fin.eta, decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  have hpack_onehot : ∀ (A : Finset (Fin (10 * m₀))) (c : Fin k → Fin q) (t : Fin k),
      countTruePrefix (splitB (packAC A c) t) q = 1 := by
    intro A c t
    rw [countTruePrefix_full]
    have heq : (Finset.univ.filter fun v : Fin q => splitB (packAC A c) t v = true) = {c t} := by
      ext v; simp [hpack_splitB A c t v]
    rw [heq, Finset.card_singleton]
  have hpack_inj : Set.InjOn (fun p : Finset (Fin (10 * m₀)) × (Fin k → Fin q) => packAC p.1 p.2)
      (dom : Set _) := by
    rintro ⟨A₁, c₁⟩ _ ⟨A₂, c₂⟩ _ heq
    dsimp only at heq
    have hA : A₁ = A₂ := by
      rw [← hpack_splitA A₁ c₁, ← hpack_splitA A₂ c₂, heq]
    have hc : c₁ = c₂ := by
      funext t
      have := (hpack_splitB A₁ c₁ t (c₁ t)).mpr rfl
      rw [heq] at this
      exact (hpack_splitB A₂ c₂ t (c₁ t)).mp this
    exact Prod.ext hA hc
  have hrhs : kstFullEval hkq hqn0 γ X =
      ∑ p ∈ dom,
        if hA : p.1.card = 9 * m₀ then
          let emb := p.1.orderEmbOfFin hA
          (∏ j ∈ p.1, X (uIdx m₀ j)) *
            (∏ t : Fin k, X (yIdx m₀ (emb (betaVarIdx hkq t (p.2 t))))) *
            (∏ i : Fin q, ∏ r ∈ γ (evalPolyMod q p.2 i), X (xIdx m₀ (emb (blockVarIdx hqn0 i r))))
        else 0 := by
    unfold kstFullEval kstInnerEval dom
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with hA
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · simp
  rw [hrhs]
  let img := dom.image fun p => packAC p.1 p.2
  have hzero_outside : ∀ e : FiniteSearch.Assignment (10 * m₀ + k * q), e ∉ img →
      (let a := splitA e
       let b := splitB e
       let A := (Finset.univ : Finset (Fin (10 * m₀))).filter fun j => a j = true
       if hA : A.card = 9 * m₀ then
         if hb : ∀ t : Fin k, countTruePrefix (b t) q = 1 then
           let c : Fin k → Fin q := fun t =>
             Classical.choose (exists_true_of_countTruePrefix_eq_one (hb t))
           let emb := A.orderEmbOfFin hA
           (∏ j ∈ A, X (uIdx m₀ j)) *
             (∏ t : Fin k, X (yIdx m₀ (emb (betaVarIdx hkq t (c t))))) *
             (∏ i : Fin q, ∏ r ∈ γ (evalPolyMod q c i), X (xIdx m₀ (emb (blockVarIdx hqn0 i r))))
         else 0
       else 0) = 0 := by
    intro e hnot
    dsimp only
    split_ifs with hA hb
    · exfalso
      apply hnot
      set A := (Finset.univ : Finset (Fin (10 * m₀))).filter fun j => splitA e j = true
      let c : Fin k → Fin q := fun t =>
        Classical.choose (exists_true_of_countTruePrefix_eq_one (hb t))
      have hc_iff : ∀ (t : Fin k) (v : Fin q), splitB e t v = true ↔ v = c t := by
        intro t v
        have hct : splitB e t (c t) = true :=
          Classical.choose_spec (exists_true_of_countTruePrefix_eq_one (hb t))
        constructor
        · intro hv
          have hcard := hb t; rw [countTruePrefix_full] at hcard
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
          have hm1 : v ∈ (Finset.univ.filter fun w : Fin q => splitB e t w = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          have hm2 : c t ∈ (Finset.univ.filter fun w : Fin q => splitB e t w = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩
          rw [hu, Finset.mem_singleton] at hm1 hm2
          exact hm1.trans hm2.symm
        · rintro rfl; exact hct
      have heq_e : packAC A c = e := by
        funext idx
        by_cases hlt : idx.val < 10 * m₀
        · simp only [packAC, hlt, ↓reduceDIte]
          have hfin : (⟨idx.val, by omega⟩ : Fin (10 * m₀ + k * q)) = idx := Fin.ext rfl
          have hmem : (⟨idx.val, hlt⟩ : Fin (10 * m₀)) ∈ A ↔ e idx = true := by
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, splitA, hfin]
          cases hval : e idx
          · exact decide_eq_false (by rw [hmem, hval]; decide)
          · exact decide_eq_true (hmem.mpr hval)
        · have hqpos : 0 < q := NeZero.pos q
          let rem := idx.val - 10 * m₀
          let t : Fin k := ⟨rem / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
          let v : Fin q := ⟨rem % q, Nat.mod_lt rem hqpos⟩
          have hidx_eq : idx = ⟨10 * m₀ + (t.val * q + v.val), by
            have ht := t.isLt; have hv := v.isLt
            calc 10 * m₀ + (t.val * q + v.val)
                < 10 * m₀ + (t.val * q + q) := by omega
              _ = 10 * m₀ + (t.val + 1) * q := by ring
              _ ≤ 10 * m₀ + k * q := Nat.add_le_add_left (Nat.mul_le_mul_right q ht) _⟩ := by
            ext
            have hdm := Nat.div_add_mod (idx.val - 10 * m₀) q
            have hmul : t.val * q = q * ((idx.val - 10 * m₀) / q) := Nat.mul_comm _ _
            change idx.val = 10 * m₀ + (t.val * q + (idx.val - 10 * m₀) % q)
            omega
          have hsb : splitB e t v = e idx := by
            unfold splitB; exact congrArg e hidx_eq.symm
          simp only [packAC, hlt, ↓reduceDIte, hqpos]
          change decide ((c t).val = v.val) = e idx
          rw [← hsb]
          by_cases hvc : v = c t
          · rw [hvc, (hc_iff t (c t)).mpr rfl]; simp
          · have hne : (c t).val ≠ v.val := fun h => hvc (Fin.ext h.symm)
            have hf : splitB e t v = false := by
              cases hval : splitB e t v
              · rfl
              · exact absurd ((hc_iff t v).mp hval) hvc
            simp [hne, hf]
      exact Finset.mem_image.mpr ⟨(A, c), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩, Finset.mem_univ c⟩, heq_e⟩
    · rfl
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ img) (fun e _ hnot => hzero_outside e hnot)]
  rw [Finset.sum_image hpack_inj]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases p with ⟨A, c⟩
  have hAcard : A.card = 9 * m₀ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
  have hAeq : (Finset.univ.filter fun j : Fin (10 * m₀) => splitA (packAC A c) j = true) = A :=
    hpack_splitA A c
  have hbeq : ∀ t : Fin k, countTruePrefix (splitB (packAC A c) t) q = 1 := hpack_onehot A c
  have hceq : ∀ t : Fin k,
      Classical.choose (exists_true_of_countTruePrefix_eq_one (hbeq t)) = c t := fun t => by
    have hsp := Classical.choose_spec (exists_true_of_countTruePrefix_eq_one (hbeq t))
    exact (hpack_splitB A c t _).mp hsp
  have hc_fun : (fun t : Fin k =>
      Classical.choose (exists_true_of_countTruePrefix_eq_one (hbeq t))) = c := funext hceq
  dsimp only
  have hA1 : ((Finset.univ : Finset (Fin (10 * m₀))).filter fun j => splitA (packAC A c) j = true).card = 9 * m₀ :=
    hAeq.symm ▸ hAcard
  rw [dite_eq_left hA1, dite_eq_left hbeq, dite_eq_left hAcard]
  revert hA1
  rw [hAeq]
  intro hA1
  simp only [hceq]

/-- **The Explicit KST '16 Polynomial Family (`kstPolyFamily R : PolyFamily R`):**
At every `n = 9 * m₀ ≥ kstN0` (`9 ∣ n ∧ kstN0 ≤ n`), evaluates the homogeneous multilinear
`30 * m₀`-variate polynomial `f_n(u, y, x)` (`0` at smaller or non-multiple indices). -/
noncomputable def kstPolyFamily (R : Type) [CommRing R] : PolyFamily R where
  numVars n := 30 * (n / 9)
  evalHom := fun _ n X =>
    if h : 9 ∣ n ∧ kstN0 ≤ n then
      let m₀ := n / 9
      have hn_eq : 9 * m₀ = n := Nat.mul_div_cancel' h.1
      have hm₀ : kstN0 ≤ 9 * m₀ := hn_eq.symm ▸ h.2
      let P := mkKST16ParamSpec hm₀
      letI : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
      kstFullEval (by have := P.hkq_lt; omega) P.hqn0_le
        (greedyMonomialCode (kstK m₀) (kstQ m₀)) X
    else 0
  map_evalHom := fun _ φ n X => by
    dsimp only
    split_ifs with h
    · have hn_eq : 9 * (n / 9) = n := Nat.mul_div_cancel' h.1
      have hm₀ : kstN0 ≤ 9 * (n / 9) := hn_eq.symm ▸ h.2
      let P := mkKST16ParamSpec hm₀
      have : NeZero (kstQ (n / 9)) := ⟨P.hq_prime.ne_zero⟩
      exact map_kstFullEval (q := kstQ (n / 9)) φ (by have := P.hkq_lt; omega) P.hqn0_le
        (greedyMonomialCode (kstK (n / 9)) (kstQ (n / 9))) X
    · exact map_zero φ

private theorem kstFullEval_cast_eq {S : Type} [CommRing S] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (hm₁ : kstN0 ≤ 9 * m₁) (hm₂ : kstN0 ≤ 9 * m₂) (X : Fin (30 * m₂) → S) :
    let P₁ := mkKST16ParamSpec hm₁
    let P₂ := mkKST16ParamSpec hm₂
    letI : NeZero (kstQ m₁) := ⟨P₁.hq_prime.ne_zero⟩
    letI : NeZero (kstQ m₂) := ⟨P₂.hq_prime.ne_zero⟩
    kstFullEval (by have := P₁.hkq_lt; omega) P₁.hqn0_le
      (greedyMonomialCode (kstK m₁) (kstQ m₁)) (fun v => X (v.cast (by rw [hm]))) =
    kstFullEval (by have := P₂.hkq_lt; omega) P₂.hqn0_le
      (greedyMonomialCode (kstK m₂) (kstQ m₂)) X := by
  subst hm; rfl

/-- At every index `n = 9 * m₀ ≥ kstN0`, `(kstPolyFamily R).evalHom MvPolynomial.C (9 * m₀)
MvPolynomial.X` coincides with `kstTargetPoly R m₀ hn`. -/
theorem kstPolyFamily_eq_kstTargetPoly (R : Type) [CommRing R] (m₀ : ℕ) (hn : kstN0 ≤ 9 * m₀) :
    (kstPolyFamily R).evalHom MvPolynomial.C (9 * m₀)
      (fun v => MvPolynomial.X (v.cast (by change 30 * (9 * m₀ / 9) = 30 * m₀; rw [Nat.mul_div_right m₀ (by omega)]))) =
      kstTargetPoly R m₀ hn := by
  have hdvd : 9 ∣ 9 * m₀ := dvd_mul_right 9 m₀
  have hcond : 9 ∣ 9 * m₀ ∧ kstN0 ≤ 9 * m₀ := ⟨hdvd, hn⟩
  have hdiv : 9 * m₀ / 9 = m₀ := Nat.mul_div_right m₀ (by omega)
  dsimp only [kstPolyFamily]
  rw [dite_eq_left hcond]
  exact kstFullEval_cast_eq hdiv (by rw [hdiv]; exact hn) hn MvPolynomial.X

/-- **Constructive `InVNP R` Witness (`kstPolyFamily_inVNP`):**
Over **every** commutative ring `R`, the KST '16 polynomial family `kstPolyFamily R` belongs to
Valiant's class `InVNP R`, witnessed by linear witness width `≤ 2 * n`, circuit size
`≤ 600 * (n + 2) ^ 3`, and formal degree `≤ 50 * (n + 2) ^ 2`. -/
theorem kstPolyFamily_inVNP (R : Type) [CommRing R] : InVNP R (kstPolyFamily R) := by
  classical
  let wFn : ℕ → ℕ := fun n =>
    if h : 9 ∣ n ∧ kstN0 ≤ n then
      let m₀ := n / 9
      10 * m₀ + kstK m₀ * kstQ m₀
    else 0
  let CFn : (n : ℕ) → AlgCircuit R ((kstPolyFamily R).numVars n + wFn n) := fun n =>
    if h : 9 ∣ n ∧ kstN0 ≤ n then
      let m₀ := n / 9
      have hn_eq : 9 * m₀ = n := Nat.mul_div_cancel' h.1
      have hm₀ : kstN0 ≤ 9 * m₀ := hn_eq.symm ▸ h.2
      let P := mkKST16ParamSpec hm₀
      letI : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
      let C := kstWitnessCircuit R (by have := P.hkq_lt; omega) P.hqn0_le
        (greedyMonomialCode (kstK m₀) (kstQ m₀))
      cast (by simp [kstPolyFamily, wFn, h, m₀]) C
    else
      cast (by simp [kstPolyFamily, wFn, h])
        ({ gates := [.const 0], out := 0 } : AlgCircuit R (30 * (n / 9) + 0))
  have hsz_cast : ∀ {a b : ℕ} (heq : a = b) (C : AlgCircuit R a),
      (cast (congrArg (AlgCircuit R) heq) C).size = C.size := by
    intro a b heq C; subst heq; rfl
  have hd_cast : ∀ {a b : ℕ} (heq : a = b) (C : AlgCircuit R a),
      (cast (congrArg (AlgCircuit R) heq) C).formalDegree = C.formalDegree := by
    intro a b heq C; subst heq; rfl
  refine ⟨⟨4, 1, fun n => by
      change 30 * (n / 9) ≤ 4 * (n + 2) ^ 1; simp only [pow_one]; omega⟩,
    wFn, CFn, 600, 3, 50, 2, ?_, ?_, ?_, ?_⟩
  · refine ⟨3, 1, fun n => ?_⟩
    dsimp only [wFn]
    simp only [pow_one]
    split_ifs with h
    · set m₀ := n / 9
      have hn_eq : 9 * m₀ = n := Nat.mul_div_cancel' h.1
      have hm₀ : kstN0 ≤ 9 * m₀ := hn_eq.symm ▸ h.2
      have hkq := (mkKST16ParamSpec hm₀).hkq_lt
      omega
    · omega
  · intro n
    dsimp only [CFn]
    split_ifs with h
    · set m₀ := n / 9
      have hn_eq : 9 * m₀ = n := Nat.mul_div_cancel' h.1
      have hm₀ : kstN0 ≤ 9 * m₀ := hn_eq.symm ▸ h.2
      let P := mkKST16ParamSpec hm₀
      have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
      have hsp := kstWitnessCircuit_spec R R (by have := P.hkq_lt; omega) P.hqn0_le P.hq_lt_n.le
        (greedyMonomialCode (kstK m₀) (kstQ m₀)) (RingHom.id R) (fun _ => 0) (fun _ => false)
      have heq : 30 * m₀ + (10 * m₀ + kstK m₀ * kstQ m₀) = (kstPolyFamily R).numVars n + wFn n := by
        simp [kstPolyFamily, wFn, h, m₀]
      rw [hsz_cast heq]
      simpa [hn_eq] using hsp.1
    · have heq : 30 * (n / 9) + 0 = (kstPolyFamily R).numVars n + wFn n := by
        simp [kstPolyFamily, wFn, h]
      rw [hsz_cast heq]
      change 2 ≤ 600 * (n + 2) ^ 3
      have h1 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
      omega
  · intro n
    dsimp only [CFn]
    split_ifs with h
    · set m₀ := n / 9
      have hn_eq : 9 * m₀ = n := Nat.mul_div_cancel' h.1
      have hm₀ : kstN0 ≤ 9 * m₀ := hn_eq.symm ▸ h.2
      let P := mkKST16ParamSpec hm₀
      have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
      have hsp := kstWitnessCircuit_spec R R (by have := P.hkq_lt; omega) P.hqn0_le P.hq_lt_n.le
        (greedyMonomialCode (kstK m₀) (kstQ m₀)) (RingHom.id R) (fun _ => 0) (fun _ => false)
      have heq : 30 * m₀ + (10 * m₀ + kstK m₀ * kstQ m₀) = (kstPolyFamily R).numVars n + wFn n := by
        simp [kstPolyFamily, wFn, h, m₀]
      rw [hd_cast heq]
      simpa [hn_eq] using hsp.2.1
    · have heq : 30 * (n / 9) + 0 = (kstPolyFamily R).numVars n + wFn n := by
        simp [kstPolyFamily, wFn, h]
      rw [hd_cast heq]
      exact Nat.zero_le _
  · intro S _ ι n X
    simp only [kstPolyFamily, CFn]
    split_ifs with h
    · set m₀ := n / 9
      have hn_eq : 9 * m₀ = n := Nat.mul_div_cancel' h.1
      have hm₀ : kstN0 ≤ 9 * m₀ := hn_eq.symm ▸ h.2
      let P := mkKST16ParamSpec hm₀
      have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
      have hw_eq : wFn n = 10 * m₀ + kstK m₀ * kstQ m₀ := by simp [wFn, h, m₀]
      have hsum_cast : ∀ (w' : ℕ) (hw : 30 * m₀ + (10 * m₀ + kstK m₀ * kstQ m₀) = 30 * m₀ + w')
          (hw' : w' = 10 * m₀ + kstK m₀ * kstQ m₀)
          (C : AlgCircuit R (30 * m₀ + (10 * m₀ + kstK m₀ * kstQ m₀))),
          ((allAssignments w').map fun e =>
            (cast (congrArg (AlgCircuit R) hw) C).evalHom ι (concatBoolWitness X e)).sum =
          ((allAssignments (10 * m₀ + kstK m₀ * kstQ m₀)).map fun e =>
            C.evalHom ι (concatBoolWitness X e)).sum := by
        intro w' hw hw' C; subst hw'; rfl
      rw [hsum_cast (wFn n) (by simp [wFn, h, m₀]) hw_eq]
      exact (sum_kstWitnessCircuit_eq_kstFullEval R S (by have := P.hkq_lt; omega) P.hqn0_le
        P.hq_lt_n.le (greedyMonomialCode (kstK m₀) (kstQ m₀)) ι X).symm
    · have hw0 : wFn n = 0 := by simp [wFn, h]
      have hsum0 : ∀ (w' : ℕ) (hw : 30 * (n / 9) + 0 = 30 * (n / 9) + w') (hw' : w' = 0),
          ((allAssignments w').map fun e =>
            (cast (congrArg (AlgCircuit R) hw)
              ({ gates := [.const 0], out := 0 } : AlgCircuit R (30 * (n / 9) + 0))).evalHom ι
              (concatBoolWitness X e)).sum = (0 : S) := by
        intro w' hw hw'; subst hw'
        simp [allAssignments, AlgCircuit.evalHom, evalAlgGates, evalAlgGate]
      rw [hsum0 (wFn n) (by simp [wFn, h]) hw0]

end ComposedNWAndVNP

/-! ## Section 4: Affine Survival (`Obs. 17 & 18`) and Bonferroni `SP` Lower Bound (`Theorem 5`) -/

section Theorem5

variable {F : Type} [Field F]

/-- The reduced target polynomial `F_n(y_{S̄}, x_{S̄}) ∈ F[y, x_{S̄}]` on `Fin (19 * m₀)` obtained
from `kstTargetPoly F m₀ hn` after restricting modulo `L_S` and setting `u_S = 0, u_{S̄} = 1`. -/
noncomputable def kstReducedPoly (F : Type) [CommRing F] {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀)
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) : MvPolynomial (Fin (19 * m₀)) F :=
  let P := mkKST16ParamSpec hn
  have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
  kstInnerEval (by have := P.hkq_lt; omega) P.hqn0_le (greedyMonomialCode (kstK m₀) (kstQ m₀))
    (fun r => MvPolynomial.X (redYIdx m₀ (sbarOrderEmb S hS r)))
    (fun r => MvPolynomial.X (redXIdx m₀ r))

/-- **KST '16 Observation 17 (`kst16_obs17_affine_survival`):**
For EVERY subset `S ⊆ Fin (10 * m₀)` of size `m₀` and EVERY affine substitution
`σ : AffineXSubst F m₀ S`, restricting `kstTargetPoly F m₀ hn` modulo `L_S` and setting
`u_S = 0, u_{S̄} = 1` recovers `kstReducedPoly F hn S hS` identically. -/
theorem kst16_obs17_affine_survival {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀)
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S) :
    restrictToSBar S hS σ (kstTargetPoly F m₀ hn) = kstReducedPoly F hn S hS := by
  classical
  let P := mkKST16ParamSpec hn
  have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
  unfold kstTargetPoly kstReducedPoly
  rw [map_kstFullEval]
  unfold kstFullEval
  have hSbar_card : (Finset.univ \ S : Finset (Fin (10 * m₀))).card = 9 * m₀ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]; omega
  rw [Finset.sum_eq_single (Finset.univ \ S)]
  · simp only [hSbar_card, ↓reduceDIte, Function.comp_apply]
    have hu1 : (∏ j ∈ Finset.univ \ S,
        restrictToSBar S hS σ (MvPolynomial.X (uIdx m₀ j))) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      rw [restrictToSBar_uIdx, ite_eq_right (Finset.mem_sdiff.mp hj).2]
    rw [hu1, one_mul]
    have hy : (fun r : Fin (9 * m₀) =>
        restrictToSBar S hS σ (MvPolynomial.X (yIdx m₀ ((Finset.univ \ S).orderEmbOfFin hSbar_card r)))) =
        fun r => MvPolynomial.X (redYIdx m₀ (sbarOrderEmb S hS r)) := by
      funext r
      rw [restrictToSBar_yIdx]; rfl
    have hx : (fun r : Fin (9 * m₀) =>
        restrictToSBar S hS σ (MvPolynomial.X (xIdx m₀ ((Finset.univ \ S).orderEmbOfFin hSbar_card r)))) =
        fun r => MvPolynomial.X (redXIdx m₀ r) := by
      funext r
      exact restrictToSBar_xIdx_sbar S hS σ r
    change kstInnerEval _ _ _ (fun r => restrictToSBar S hS σ _) (fun r => restrictToSBar S hS σ _) = _
    rw [hy, hx]
  · intro A hA hAne
    split_ifs with hAcard
    · have hex : ∃ j ∈ A, j ∈ S := by
        by_contra hnone
        push Not at hnone
        have hsub : A ⊆ Finset.univ \ S := fun j hj =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnone j hj⟩
        have heq : A = Finset.univ \ S :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hAne heq
      obtain ⟨j₀, hj₀A, hj₀S⟩ := hex
      have hu0 : (∏ j ∈ A, (restrictToSBar S hS σ ∘ MvPolynomial.X) (uIdx m₀ j)) = 0 := by
        refine Finset.prod_eq_zero hj₀A ?_
        simp [Function.comp_apply, restrictToSBar_uIdx, hj₀S]
      rw [hu0, zero_mul]
    · rfl
  · intro hnot
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSbar_card⟩) hnot

/-- **KST '16 Observation 18 (`kst16_obs18_y_derivatives`):**
For every `c : Fin (kstK m₀) → Fin (kstQ m₀)`, taking the `k`-th `y`-derivative of
`kstReducedPoly F hn S hS` along the `k` variables `betaMono c` yields the pure `x_{S̄}` monomial
`MvPolynomial.monomial (subsetMono (composedMono ... c).image (redXIdx m₀)) 1`, which is fixed
by `sigmaY F (isRedY m₀)`. -/
theorem kst16_obs18_y_derivatives {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀)
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀)
    (c : Fin (kstK m₀) → Fin (kstQ m₀)) :
    let P := mkKST16ParamSpec hn
    letI : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
    let hkq : kstK m₀ * kstQ m₀ ≤ 9 * m₀ := by have := P.hkq_lt; omega
    let γ := greedyMonomialCode (kstK m₀) (kstQ m₀)
    let wY : Fin (kstK m₀) → {v : Fin (19 * m₀) // isRedY m₀ v} := fun t =>
      ⟨redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c t))),
        by simp [isRedY, redYIdx]⟩
    sigmaY F (isRedY m₀) (ldv F (List.ofFn fun t => (wY t).1) (kstReducedPoly F hn S hS)) =
      MvPolynomial.monomial
        (subsetMono ((composedMono P.hqn0_le γ c).image (redXIdx m₀))) (1 : F) := by
  classical
  let P := mkKST16ParamSpec hn
  have : NeZero (kstQ m₀) := ⟨P.hq_prime.ne_zero⟩
  let hkq : kstK m₀ * kstQ m₀ ≤ 9 * m₀ := by have := P.hkq_lt; omega
  let γ := greedyMonomialCode (kstK m₀) (kstQ m₀)
  let wY : Fin (kstK m₀) → {v : Fin (19 * m₀) // isRedY m₀ v} := fun t =>
    ⟨redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c t))),
      by simp [isRedY, redYIdx]⟩
  have hwY_inj : Function.Injective (fun t : Fin (kstK m₀) => (wY t).1) := fun t₁ t₂ h =>
    (betaVarIdx_inj hkq ((sbarOrderEmb S hS).injective (redYIdx_inj h))).1
  have hprodX_eq : ∀ c' : Fin (kstK m₀) → Fin (kstQ m₀),
      (∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c' i),
        (MvPolynomial.X (redXIdx m₀ (blockVarIdx P.hqn0_le i r)) : MvPolynomial (Fin (19 * m₀)) F)) =
      MvPolynomial.monomial
        (subsetMono ((composedMono P.hqn0_le γ c').image (redXIdx m₀))) (1 : F) := by
    intro c'
    have h1 : (∏ p ∈ composedMono P.hqn0_le γ c',
        (MvPolynomial.X (redXIdx m₀ p) : MvPolynomial (Fin (19 * m₀)) F)) =
        ∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c' i),
          MvPolynomial.X (redXIdx m₀ (blockVarIdx P.hqn0_le i r)) := by
      unfold composedMono
      rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun i _ =>
          Finset.prod_image fun r₁ _ r₂ _ h => (blockVarIdx_inj P.hqn0_le h).2
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hv2
        exact hne (blockVarIdx_inj P.hqn0_le heq).1.symm
    rw [← h1, ← Finset.prod_image (f := fun v => (MvPolynomial.X v : MvPolynomial (Fin (19 * m₀)) F))
      (g := redXIdx m₀) (fun _ _ _ _ h => redXIdx_inj h)]
    exact prod_X_eq_monomial_subsetMono _
  have hldv_sum : ∀ {ι : Type} (s : Finset ι) (l : List (Fin (19 * m₀)))
      (f : ι → MvPolynomial (Fin (19 * m₀)) F),
      ldv F l (∑ i ∈ s, f i) = ∑ i ∈ s, ldv F l (f i) := by
    intro ι s l f
    induction s using Finset.induction_on with
    | empty =>
        induction l with
        | nil => simp [ldv]
        | cons a tl _ => simp [ldv_cons]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, ldv_add, ih, Finset.sum_insert ha]
  have hldv_eq : ldv F (List.ofFn fun t => (wY t).1) (kstReducedPoly F hn S hS) =
      ∑ c' : Fin (kstK m₀) → Fin (kstQ m₀),
        ldv F (List.ofFn fun t => (wY t).1)
          ((∏ t : Fin (kstK m₀), MvPolynomial.X (redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c' t))))) *
            (∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c' i),
              MvPolynomial.X (redXIdx m₀ (blockVarIdx P.hqn0_le i r)))) := by
    unfold kstReducedPoly kstInnerEval
    exact hldv_sum (Finset.univ : Finset (Fin (kstK m₀) → Fin (kstQ m₀)))
      (List.ofFn fun t => (wY t).1) _
  dsimp only
  change sigmaY F (isRedY m₀) (ldv F (List.ofFn fun t => (wY t).1) (kstReducedPoly F hn S hS)) = _
  rw [hldv_eq]
  have hterm : ∀ c' : Fin (kstK m₀) → Fin (kstQ m₀),
      ldv F (List.ofFn fun t => (wY t).1)
        ((∏ t : Fin (kstK m₀), MvPolynomial.X (redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c' t))))) *
          (∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c' i),
            MvPolynomial.X (redXIdx m₀ (blockVarIdx P.hqn0_le i r)))) =
      if c' = c then
        MvPolynomial.monomial (subsetMono ((composedMono P.hqn0_le γ c).image (redXIdx m₀))) (1 : F)
      else 0 := by
    intro c'
    rw [hprodX_eq c']
    let T' : Finset (Fin (19 * m₀)) :=
      Finset.univ.image fun t : Fin (kstK m₀) => redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c' t)))
    have hT'_prod : (∏ t : Fin (kstK m₀),
        (MvPolynomial.X (redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c' t)))) :
          MvPolynomial (Fin (19 * m₀)) F)) = ∏ v ∈ T', MvPolynomial.X v :=
      (Finset.prod_image fun t₁ _ t₂ _ h =>
        (betaVarIdx_inj hkq ((sbarOrderEmb S hS).injective (redYIdx_inj h))).1).symm
    have hT'_card : T'.card = kstK m₀ := by
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ h =>
        (betaVarIdx_inj hkq ((sbarOrderEmb S hS).injective (redYIdx_inj h))).1),
        Finset.card_univ, Fintype.card_fin]
    have hg_free : ∀ t : Fin (kstK m₀),
        (MvPolynomial.monomial (subsetMono ((composedMono P.hqn0_le γ c').image (redXIdx m₀))) (1 : F)).degreeOf
          (wY t).1 = 0 := by
      intro t
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun μ hμ => ?_)
      have hμeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
      rw [hμeq, subsetMono_apply]
      have hnot : (wY t).1 ∉ (composedMono P.hqn0_le γ c').image (redXIdx m₀) := by
        intro hm
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
        exact redYIdx_ne_redXIdx _ p hp.symm
      simp [hnot]
    rw [hT'_prod, ldv_prod_X_mul_yFree (fun t => (wY t).1) hwY_inj T' hT'_card hg_free]
    have hiff : T' = Finset.univ.image (fun t => (wY t).1) ↔ c' = c := by
      constructor
      · intro heq
        funext t
        have hm : redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c' t))) ∈
            Finset.univ.image (fun s => (wY s).1) :=
          heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
        obtain ⟨rfl, hv⟩ := betaVarIdx_inj hkq ((sbarOrderEmb S hS).injective (redYIdx_inj hs))
        exact hv.symm
      · rintro rfl; rfl
    by_cases hc' : c' = c
    · subst hc'; simp [hiff]
    · simp [hiff, hc']
  have hsum_eq : (∑ c' : Fin (kstK m₀) → Fin (kstQ m₀),
      ldv F (List.ofFn fun t => (wY t).1)
        ((∏ t : Fin (kstK m₀), MvPolynomial.X (redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c' t))))) *
          (∏ i : Fin (kstQ m₀), ∏ r ∈ γ (evalPolyMod (kstQ m₀) c' i),
            MvPolynomial.X (redXIdx m₀ (blockVarIdx P.hqn0_le i r))))) =
      MvPolynomial.monomial (subsetMono ((composedMono P.hqn0_le γ c).image (redXIdx m₀))) (1 : F) := by
    rw [Finset.sum_congr rfl fun c' _ => hterm c', Finset.sum_ite_eq']
    simp
  rw [hsum_eq]
  refine sigmaY_eq_self_of_forall_isY F (isRedY m₀) fun v hv => ?_
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun μ hμ => ?_)
  have hμeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  rw [hμeq, subsetMono_apply]
  have hnot : v ∉ (composedMono P.hqn0_le γ c).image (redXIdx m₀) := by
    intro hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    simp [isRedY, redXIdx] at hv
  simp [hnot]

/-- **KST '16 Claim 20 (`kst16_claim20_binomial_ratio`):**
For every `m₀` with `kstN0 ≤ 9 * m₀` and `d = (9 * m₀ + 15) / 16`,
`q ^ k * Nat.choose (9 * m₀ + (ℓ - d)) (9 * m₀) ≤ Nat.choose (9 * m₀ + ℓ) (9 * m₀)`. -/
theorem kst16_claim20_binomial_ratio {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀) :
    let n := 9 * m₀
    let d := (n + 15) / 16
    (kstQ m₀) ^ (kstK m₀) * Nat.choose (n + (kstEll m₀ - d)) n ≤
      Nat.choose (n + kstEll m₀) n := by
  let P := mkKST16ParamSpec hn
  set n := 9 * m₀
  set k := kstK m₀
  set q := kstQ m₀
  set ℓ := kstEll m₀
  set d := (n + 15) / 16
  have hn_pos : 1 ≤ n := le_trans (by norm_num [kstN0] : 1 ≤ kstN0) hn
  have hℓ_ge_n : n ≤ ℓ := P.hn_le_ell
  have hd_le_n : d ≤ n := by dsimp only [d]; omega
  have hd_le_ℓ : d ≤ ℓ := hd_le_n.trans hℓ_ge_n
  have hℓ_pos : 1 ≤ ℓ := hn_pos.trans hℓ_ge_n
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr P.hq_prime.pos
  have hlogq_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast P.hq_prime.one_lt)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := P.hk_ge; omega)
  have hratio := choose_ratio_ge_one_add_pow (n := n) (ℓ := ℓ) (d := d) hℓ_pos hd_le_ℓ
  have hqpow_le : ((q : ℝ) ^ k) ≤ (1 + (n : ℝ) / (ℓ : ℝ)) ^ d := by
    have hx0 : (0 : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by positivity
    have hx1 : (n : ℝ) / (ℓ : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hℓ_ge_n)
    have hexp_base : Real.exp (((n : ℝ) / (ℓ : ℝ)) / 2) ≤ 1 + (n : ℝ) / (ℓ : ℝ) :=
      exp_half_le_one_add hx0 hx1
    have hℓ_le_real : (ℓ : ℝ) ≤ (n : ℝ) ^ 2 / (32 * (k : ℝ) * Real.log (q : ℝ)) :=
      Nat.floor_le (by positivity)
    have h32d : (n : ℝ) ≤ 16 * (d : ℝ) := by
      have : n ≤ 16 * d := by dsimp only [d]; omega
      exact_mod_cast this
    have hexp_ge : (k : ℝ) * Real.log (q : ℝ) ≤ (d : ℝ) * (((n : ℝ) / (ℓ : ℝ)) / 2) := by
      have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
      have hden_pos : (0 : ℝ) < 32 * (k : ℝ) * Real.log (q : ℝ) := by positivity
      have h1 : (ℓ : ℝ) * (32 * (k : ℝ) * Real.log (q : ℝ)) ≤ (n : ℝ) ^ 2 :=
        (le_div_iff₀ hden_pos).mp hℓ_le_real
      have h2 : (n : ℝ) ^ 2 ≤ 16 * (d : ℝ) * (n : ℝ) := by nlinarith
      rw [show (d : ℝ) * (((n : ℝ) / (ℓ : ℝ)) / 2) = (d : ℝ) * (n : ℝ) / (2 * (ℓ : ℝ)) by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc (q : ℝ) ^ k
        = (Real.exp (Real.log (q : ℝ))) ^ k := by rw [Real.exp_log hq_pos]
      _ = Real.exp ((k : ℝ) * Real.log (q : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((d : ℝ) * (((n : ℝ) / (ℓ : ℝ)) / 2)) := Real.exp_le_exp.mpr hexp_ge
      _ = (Real.exp (((n : ℝ) / (ℓ : ℝ)) / 2)) ^ d := by rw [Real.exp_nat_mul]
      _ ≤ (1 + (n : ℝ) / (ℓ : ℝ)) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hexp_base d
  have hreal : ((q ^ k * Nat.choose (n + (ℓ - d)) n : ℕ) : ℝ) ≤ (Nat.choose (n + ℓ) n : ℝ) := by
    push_cast
    exact (mul_le_mul_of_nonneg_right hqpow_le (Nat.cast_nonneg _)).trans hratio
  exact_mod_cast hreal

/-- **KST '16 Theorem 5 (`kst16_theorem5_sspDim_lb`):**
Over **every field `[Field F]`**, for every `m₀` with `kstN0 ≤ 9 * m₀`, every subset
`S ⊆ Fin (10 * m₀)` of size `m₀`, and every affine `x`-substitution `σ : AffineXSubst F m₀ S`,
the restricted target polynomial `restrictToSBar S hS σ (kstTargetPoly F m₀ hn)` satisfies
`q ^ k * Nat.choose (9 * m₀ + ℓ) (9 * m₀) ≤ 2 * sspDim F (isRedY m₀) k ℓ (restrictToSBar ...)`. -/
theorem kst16_theorem5_sspDim_lb {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀)
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S) :
    (kstQ m₀) ^ (kstK m₀) * Nat.choose (9 * m₀ + kstEll m₀) (9 * m₀) ≤
      2 * sspDim F (isRedY m₀) (kstK m₀) (kstEll m₀)
        (restrictToSBar S hS σ (kstTargetPoly F m₀ hn)) := by
  classical
  rw [kst16_obs17_affine_survival hn S hS σ]
  set n := 9 * m₀
  set k := kstK m₀
  set q := kstQ m₀
  set ℓ := kstEll m₀
  set d := (n + 15) / 16
  let P := mkKST16ParamSpec hn
  have : NeZero q := ⟨P.hq_prime.ne_zero⟩
  have hkq_lt : 500 * (k * q) < n := P.hkq_lt
  let hkq : k * q ≤ n := by omega
  let γ := greedyMonomialCode k q
  have hγspec := greedyMonomialCode_spec (by have := P.hk_ge; omega) P.hq_lt_three_pow
  let Z := ZVars (isRedY m₀)
  have hZcard : Z.card = n := card_ZVars_isRedY m₀
  let L : (Fin k → Fin q) → Finset (Fin (19 * m₀)) := fun c =>
    (composedMono P.hqn0_le γ c).image (redXIdx m₀)
  let B : (Fin k → Fin q) → Finset (Fin (19 * m₀) →₀ ℕ) := fun c =>
    (monosLE Z ℓ).image fun μ => μ + subsetMono (L c)
  have hBmem : ∀ c : Fin k → Fin q, ∀ ν ∈ B c,
      MvPolynomial.monomial ν (1 : F) ∈ sspSpace F (isRedY m₀) k ℓ (kstReducedPoly F hn S hS) := by
    intro c ν hν
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hν
    let wY : Fin k → {v : Fin (19 * m₀) // isRedY m₀ v} := fun t =>
      ⟨redYIdx m₀ (sbarOrderEmb S hS (betaVarIdx hkq t (c t))), by simp [isRedY, redYIdx]⟩
    have hm := monomial_mul_sigmaY_ldv_mem_sspSpace F (isRedY m₀) wY hμ (kstReducedPoly F hn S hS)
    have hobs := kst16_obs18_y_derivatives (F := F) hn S hS c
    change MvPolynomial.monomial μ (1 : F) *
        sigmaY F (isRedY m₀) (ldv F (List.ofFn fun t => (wY t).1) (kstReducedPoly F hn S hS)) ∈ _ at hm
    rw [hobs, MvPolynomial.monomial_mul_monomial, mul_one] at hm
    exact hm
  have hdim_ge : ((Finset.univ : Finset (Fin k → Fin q)).biUnion B).card ≤
      sspDim F (isRedY m₀) k ℓ (kstReducedPoly F hn S hS) := by
    refine card_le_sspDim_of_monomials_mem F (isRedY m₀) k ℓ (kstReducedPoly F hn S hS) _ fun ν hν => ?_
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hν
    exact hBmem c ν hc
  have hBcard : ∀ c : Fin k → Fin q, (B c).card = Nat.choose (n + ℓ) n := fun c => by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_monosLE,
      Nat.choose_symm_add, hZcard]
  have hd_le_ℓ : d ≤ ℓ := (by dsimp only [d]; omega : d ≤ n).trans P.hn_le_ell
  have hinter_le : ∀ c₁ c₂ : Fin k → Fin q, c₁ ≠ c₂ →
      (B c₁ ∩ B c₂).card ≤ Nat.choose (n + (ℓ - d)) n := by
    intro c₁ c₂ hne
    have hdist_comp : d ≤ (composedMono P.hqn0_le γ c₂ \ composedMono P.hqn0_le γ c₁).card :=
      P.hdist_ge.trans (composedMono_dist P.hq_prime P.hqn0_le γ hγspec.2 (Ne.symm hne))
    have hdist_L : d ≤ (L c₂ \ L c₁).card := by
      have heq_sd : L c₂ \ L c₁ = (composedMono P.hqn0_le γ c₂ \ composedMono P.hqn0_le γ c₁).image (redXIdx m₀) := by
        ext v
        simp only [L, Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp2, rfl⟩, hnot⟩
          refine ⟨p, ⟨hp2, fun hp1 => hnot ⟨p, hp1, rfl⟩⟩, rfl⟩
        · rintro ⟨p, ⟨hp2, hp1⟩, rfl⟩
          refine ⟨⟨p, hp2, rfl⟩, ?_⟩
          rintro ⟨p', hp', heq⟩
          exact hp1 (redXIdx_inj heq ▸ hp')
      rw [heq_sd, Finset.card_image_of_injective _ (fun _ _ h => redXIdx_inj h)]
      exact hdist_comp
    have h19 := kst16_prop19_cone_intersection Z (L c₁) (L c₂) ℓ d hdist_L hd_le_ℓ
    rwa [hZcard] at h19
  have hbonf := bonferroni_biUnion_card_ge (Finset.univ : Finset (Fin k → Fin q)) B
  have hsum_B : ∑ c : Fin k → Fin q, (B c).card = q ^ k * Nat.choose (n + ℓ) n := by
    simp [hBcard]
  have hpair_sum : ∑ c₁ : Fin k → Fin q, ∑ c₂ ∈ Finset.univ.erase c₁, (B c₁ ∩ B c₂).card ≤
      q ^ k * (q ^ k * Nat.choose (n + (ℓ - d)) n) := by
    calc ∑ c₁ : Fin k → Fin q, ∑ c₂ ∈ Finset.univ.erase c₁, (B c₁ ∩ B c₂).card
        ≤ ∑ c₁ : Fin k → Fin q, ∑ _c₂ ∈ Finset.univ.erase c₁, Nat.choose (n + (ℓ - d)) n :=
          Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ hc₂ =>
            hinter_le c₁ c₂ (Finset.mem_erase.mp hc₂).1.symm
      _ ≤ ∑ _c₁ : Fin k → Fin q, ∑ _c₂ : Fin k → Fin q, Nat.choose (n + (ℓ - d)) n :=
          Finset.sum_le_sum fun c₁ _ =>
            Finset.sum_le_sum_of_subset (Finset.erase_subset c₁ Finset.univ)
      _ = q ^ k * (q ^ k * Nat.choose (n + (ℓ - d)) n) := by simp
  have h20 := kst16_claim20_binomial_ratio hn
  have hpair_le : ∑ c₁ : Fin k → Fin q, ∑ c₂ ∈ Finset.univ.erase c₁, (B c₁ ∩ B c₂).card ≤
      q ^ k * Nat.choose (n + ℓ) n :=
    hpair_sum.trans (Nat.mul_le_mul_left (q ^ k) h20)
  rw [hsum_B] at hbonf
  omega

end Theorem5

end PNP.KST16ComposedNWPolynomialCore


