/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McM56UniqueDecodabilityCore
import PNP.McM56McMillanAndSardinasCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Optimality, Shannon Source-Coding Bounds, and Sharpness Witnesses

This module derives the information-theoretic consequences of Brockway McMillan's 1956 inequality
(*Two inequalities implied by unique decipherability*, IRE Trans. Inform. Theory 2(4):115–116,
`doi:10.1109/tit.1956.1056818`) together with sharpness separations and kernel-verified concrete
witnesses for the Sardinas–Patterson unique-decodability decider.

## Main Results

1. **Gibbs' Inequality & Shannon Noiseless Source-Coding Bounds
   (`mcm56_gibbs_and_shannon_noiseless_bound`):**
   - `gibbs_inequality`: for any strictly positive finite probability distribution `p : Fin m → ℝ`
     and any positive sub-probability `q : Fin m → ℝ` (`∑ q_i ≤ 1`),
     `∑ p_i log_D(1 / p_i) ≤ ∑ p_i log_D(1 / q_i)`.
   - `shannon_source_coding_lower_bound`: combining Gibbs' inequality with McMillan's inequality
     (`q_i = D ^ (-ℓ_i)`) proves `H_D(p) ≤ ∑ p_i ℓ_i` for **every** uniquely decodable `D`-ary code.
   - `shannon_fano_prefix_code`: constructive Shannon–Fano prefix-free code with codeword lengths
     `ℓ_i = ⌈log_D(1 / p_i)⌉` achieving `∑ p_i ℓ_i < H_D(p) + 1` whenever `∀ i, p_i < 1`
     (in particular whenever `2 ≤ m`).
   - `dyadic_entropy_attainment`: exact attainment `∑ p_i ℓ_i = H_2(p)` for every dyadic
     distribution `p_i = 2 ^ (-k_i)`.
2. **Sharpness Hierarchy, Decoding Delay, and Kernel-Verified Witnesses
   (`mcm56_sharpness_and_concrete_witnesses`):**
   - Strict hierarchy `PrefixFree ⊊ UniquelyDecodable ⊊ NonSingular`:
     `suffixCode01` (`{"0", "01"}`) is uniquely decodable but not prefix-free;
     `nonUDCode0101` (`{"0", "1", "01"}`) is non-singular but not uniquely decodable;
     `overKraftCode` (`{"0", "10", "110", "11"}`) violates McMillan's inequality (`9 / 8 > 1`);
     `ambiguousFourCode` (`{"01", "10", "011", "110"}`) satisfies Kraft (`3 / 4 ≤ 1`) yet is still
     not uniquely decodable (`"01" ++ "110" = "011" ++ "10"`).
   - Decoding delay separation: every prefix-free code has `0`-symbol lookahead delay
     (`IsPrefixFree.zero_decoding_delay`), whereas the uniquely decodable non-prefix code
     `delayCode` (`{"0", "01", "11"}`) has unbounded decoding delay
     (`delayCode_unbounded_decoding_delay`).
   - Kernel-verified `decideUniquelyDecodable` evaluations (via kernel `decide`) on prefix-free,
     non-prefix UD, unbounded-delay UD, non-UD, and ambiguous concrete binary codebooks.
-/

namespace PNP
namespace McM56EntropyOptimalityTheorem

open McM56UniqueDecodabilityCore
open McM56McMillanAndSardinasCore

/-! ## Section 1: Probability Distributions, Shannon Entropy, and Gibbs' Inequality -/

/-- A strictly positive finite probability distribution on `Fin m`. -/
def IsProbDist {m : ℕ} (p : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 < p i) ∧ ∑ i : Fin m, p i = 1

/-- Base-`D` Shannon entropy `H_D(p) = ∑ i, p_i · log_D(1 / p_i)`. -/
noncomputable def shannonEntropyD (D : ℕ) {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, p i * Real.logb (D : ℝ) (1 / p i)

/-- Expected codeword length `∑ i, p_i · |(c.encode i)|` of a codebook `c` under distribution `p`. -/
def expectedLength {m : ℕ} {Γ : Type} (p : Fin m → ℝ) (c : CodeBook (Fin m) Γ) : ℝ :=
  ∑ i : Fin m, p i * ((c.encode i).length : ℝ)

/-- Elementary logarithm inequality: `Real.log x ≤ x - 1` for every `0 < x`. -/
private theorem log_le_sub_one_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

/-- **Gibbs' Inequality (`gibbs_inequality`):**
For any base `D ≥ 2`, strictly positive probability distribution `p : Fin m → ℝ`, and positive
sub-probability vector `q : Fin m → ℝ` (`∀ i, 0 < q i` and `∑ i, q i ≤ 1`),
`H_D(p) ≤ ∑ i, p_i · log_D(1 / q_i)`. -/
theorem gibbs_inequality {m D : ℕ} (hD : 2 ≤ D) {p q : Fin m → ℝ}
    (hp : IsProbDist p) (hq_pos : ∀ i : Fin m, 0 < q i) (hq_sum : ∑ i : Fin m, q i ≤ 1) :
    shannonEntropyD D p ≤ ∑ i : Fin m, p i * Real.logb (D : ℝ) (1 / q i) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hterm : ∀ i : Fin m,
      p i * (Real.log (1 / p i) - Real.log (1 / q i)) ≤ q i - p i := by
    intro i
    have hpi : 0 < p i := hp.1 i
    have hqi : 0 < q i := hq_pos i
    have hratio : 0 < q i / p i := div_pos hqi hpi
    have hlog := log_le_sub_one_pos hratio
    have hmul : p i * Real.log (q i / p i) ≤ p i * (q i / p i - 1) :=
      mul_le_mul_of_nonneg_left hlog hpi.le
    have hlhs : Real.log (q i / p i) = Real.log (1 / p i) - Real.log (1 / q i) := by
      rw [Real.log_div hqi.ne' hpi.ne', Real.log_div one_ne_zero hpi.ne',
        Real.log_div one_ne_zero hqi.ne', Real.log_one]
      ring
    have hrhs : p i * (q i / p i - 1) = q i - p i := by
      rw [mul_sub, mul_div_cancel₀ _ hpi.ne', mul_one]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hsum_le : ∑ i : Fin m, p i * (Real.log (1 / p i) - Real.log (1 / q i)) ≤ 0 := by
    calc
      ∑ i : Fin m, p i * (Real.log (1 / p i) - Real.log (1 / q i))
        ≤ ∑ i : Fin m, (q i - p i) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin m, q i) - (∑ i : Fin m, p i) := Finset.sum_sub_distrib _ _
      _ ≤ 1 - 1 := by linarith [hp.2]
      _ = 0 := sub_self 1
  have hsum_split :
      (∑ i : Fin m, p i * Real.log (1 / p i)) - (∑ i : Fin m, p i * Real.log (1 / q i)) ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∑ i : Fin m, (p i * Real.log (1 / p i) - p i * Real.log (1 / q i)) =
        ∑ i : Fin m, p i * (Real.log (1 / p i) - Real.log (1 / q i)) :=
      Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
    rw [hcongr]
    exact hsum_le
  have hnat_le : ∑ i : Fin m, p i * Real.log (1 / p i) ≤ ∑ i : Fin m, p i * Real.log (1 / q i) := by
    linarith
  have hdiv :
      (∑ i : Fin m, p i * Real.log (1 / p i)) / Real.log (D : ℝ) ≤
      (∑ i : Fin m, p i * Real.log (1 / q i)) / Real.log (D : ℝ) :=
    div_le_div_of_nonneg_right hnat_le hlogD_pos.le
  unfold shannonEntropyD
  have hL : (∑ i : Fin m, p i * Real.logb (D : ℝ) (1 / p i)) =
      (∑ i : Fin m, p i * Real.log (1 / p i)) / Real.log (D : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.logb, mul_div_assoc]
  have hR : (∑ i : Fin m, p i * Real.logb (D : ℝ) (1 / q i)) =
      (∑ i : Fin m, p i * Real.log (1 / q i)) / Real.log (D : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.logb, mul_div_assoc]
  rw [hL, hR]
  exact hdiv

/-! ## Section 2: Shannon Source-Coding Lower Bound, Shannon–Fano Upper Bound, and Dyadic Attainment -/

/-- Casting `kraftSumLen D ℓ` from `ℚ` to `ℝ` equals `∑ i, (1 / (D : ℝ)) ^ (ℓ i)`. -/
private theorem kraftSumLen_cast_real {m : ℕ} (D : ℕ) (ℓ : Fin m → ℕ) :
    ((kraftSumLen D ℓ : ℚ) : ℝ) = ∑ i : Fin m, (1 / (D : ℝ)) ^ (ℓ i) := by
  unfold kraftSumLen
  push_cast
  rfl

/-- **Shannon's Noiseless Source-Coding Lower Bound (`shannon_source_coding_lower_bound`):**
Every uniquely decodable `D`-ary codebook `c` (`D = |Γ| ≥ 2`) has expected codeword length at
least the base-`D` Shannon entropy `H_D(p)` of the source distribution `p`. -/
theorem shannon_source_coding_lower_bound {m : ℕ} {Γ : Type} [Fintype Γ]
    (hΓ : 2 ≤ Fintype.card Γ) {p : Fin m → ℝ} (hp : IsProbDist p)
    (c : CodeBook (Fin m) Γ) (hud : IsUniquelyDecodable c) :
    shannonEntropyD (Fintype.card Γ) p ≤ expectedLength p c := by
  let D : ℕ := Fintype.card Γ
  have hDpos : 0 < D := by omega
  have hD1 : (1 : ℝ) < (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hΓ
    linarith
  have hDreal_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hkraft_q : kraftSum c ≤ 1 := mcm56_mcmillan_inequality hDpos c hud
  let q : Fin m → ℝ := fun i => (1 / (D : ℝ)) ^ (c.encode i).length
  have hq_pos : ∀ i : Fin m, 0 < q i := fun i => by dsimp only [q]; positivity
  have hq_sum : ∑ i : Fin m, q i ≤ 1 := by
    have hcast : ((kraftSum c : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hkraft_q
    rw [kraftSum, kraftSumLen_cast_real] at hcast
    simpa [q, D] using hcast
  have hgibbs := gibbs_inequality hΓ hp hq_pos hq_sum
  have hrhs : ∑ i : Fin m, p i * Real.logb (D : ℝ) (1 / q i) = expectedLength p c := by
    unfold expectedLength
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv : 1 / q i = (D : ℝ) ^ (c.encode i).length := by
      dsimp only [q]
      rw [one_div, one_div, inv_pow, inv_inv]
    rw [hinv, Real.logb_pow, Real.logb_self_eq_one hD1, mul_one]
  rw [← hrhs]
  exact hgibbs

/-- For any probability distribution on `Fin m` with `2 ≤ m`, every symbol probability is strictly
less than `1`. -/
theorem prob_lt_one_of_two_le {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : IsProbDist p) :
    ∀ i : Fin m, p i < 1 := by
  intro i
  obtain ⟨j, hij⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases hi : i.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hv : (1 : ℕ) = i.1 := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hv : (0 : ℕ) = i.1 := congrArg Fin.val h
      omega
  have hle : p i + p j ≤ ∑ k : Fin m, p k := by
    have hpair : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair : ∑ k ∈ ({i, j} : Finset (Fin m)), p k = p i + p j := by
      rw [Finset.sum_pair hij.symm]
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => (hp.1 k).le)
  have hjpos : 0 < p j := hp.1 j
  linarith [hp.2]

/-- **Constructive Shannon–Fano Prefix Code (`shannon_fano_prefix_code`):**
For any channel alphabet `Γ` with `|Γ| ≥ 2` and any strictly positive probability distribution
`p : Fin m → ℝ` with `∀ i, p i < 1`, there exists a prefix-free codebook `c : CodeBook (Fin m) Γ`
with exact Shannon–Fano codeword lengths `ℓ_i = ⌈log_D(1 / p_i)⌉` satisfying
`expectedLength p c < H_D(p) + 1`. -/
theorem shannon_fano_prefix_code {m : ℕ} {Γ : Type} [Fintype Γ]
    (hΓ : 2 ≤ Fintype.card Γ) {p : Fin m → ℝ} (hp : IsProbDist p) (hlt1 : ∀ i : Fin m, p i < 1) :
    ∃ c : CodeBook (Fin m) Γ,
      IsPrefixFree c ∧
      (∀ i : Fin m, (c.encode i).length = Nat.ceil (Real.logb (Fintype.card Γ : ℝ) (1 / p i))) ∧
      expectedLength p c < shannonEntropyD (Fintype.card Γ) p + 1 := by
  let D : ℕ := Fintype.card Γ
  have hDpos : 0 < D := by omega
  have hD1 : (1 : ℝ) < (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hΓ
    linarith
  have hDreal_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  let ℓ : Fin m → ℕ := fun i => Nat.ceil (Real.logb (D : ℝ) (1 / p i))
  have hlog_pos : ∀ i : Fin m, 0 < Real.logb (D : ℝ) (1 / p i) := by
    intro i
    have hgt1 : 1 < 1 / p i := (one_lt_div (hp.1 i)).mpr (hlt1 i)
    exact Real.logb_pos hD1 hgt1
  have hpos : ∀ i : Fin m, 1 ≤ ℓ i := fun i =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (hlog_pos i)).ne'
  -- Verify Kraft's inequality: `(1 / D) ^ ℓ_i ≤ p_i`, hence `∑ (1 / D) ^ ℓ_i ≤ ∑ p_i = 1`.
  have hterm_le : ∀ i : Fin m, (1 / (D : ℝ)) ^ (ℓ i) ≤ p i := by
    intro i
    have hceil : Real.logb (D : ℝ) (1 / p i) ≤ (ℓ i : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log (1 / p i) ≤ Real.log ((D : ℝ) ^ (ℓ i)) := by
      rw [Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_right hceil hlogD_pos.le
      rw [Real.logb, div_mul_cancel₀ _ hlogD_pos.ne'] at hmul
      exact hmul
    have h1p_pos : 0 < 1 / p i := div_pos one_pos (hp.1 i)
    have hpow_pos : 0 < (D : ℝ) ^ (ℓ i) := pow_pos hDreal_pos _
    have hle_pow : 1 / p i ≤ (D : ℝ) ^ (ℓ i) :=
      (Real.log_le_log_iff h1p_pos hpow_pos).mp hlog_le
    rw [one_div, inv_pow]
    have h1 : ((D : ℝ) ^ (ℓ i))⁻¹ ≤ (1 / p i)⁻¹ :=
      (inv_le_inv₀ hpow_pos h1p_pos).mpr hle_pow
    simpa [one_div] using h1
  have hkraft_real : ((kraftSumLen D ℓ : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
    rw [kraftSumLen_cast_real]
    calc
      ∑ i : Fin m, (1 / (D : ℝ)) ^ (ℓ i) ≤ ∑ i : Fin m, p i :=
        Finset.sum_le_sum fun i _ => hterm_le i
      _ = 1 := hp.2
      _ = ((1 : ℚ) : ℝ) := by norm_num
  have hkraft : kraftSumLen D ℓ ≤ 1 := Rat.cast_le.mp hkraft_real
  obtain ⟨c, hpf, hlen⟩ := kraft_prefix_code_exists hDpos ℓ hpos hkraft
  refine ⟨c, hpf, hlen, ?_⟩
  -- `Fin m` must be nonempty since `∑ p i = 1`.
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hp.2
    rw [hemp, Finset.sum_empty] at h0
    norm_num at h0
  have hlt : ∑ i : Fin m, p i * ((c.encode i).length : ℝ) <
      ∑ i : Fin m, p i * (Real.logb (D : ℝ) (1 / p i) + 1) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro i _
    rw [hlen i]
    have hceil_lt : (ℓ i : ℝ) < Real.logb (D : ℝ) (1 / p i) + 1 :=
      Nat.ceil_lt_add_one (hlog_pos i).le
    exact mul_lt_mul_of_pos_left hceil_lt (hp.1 i)
  have hrhs : ∑ i : Fin m, p i * (Real.logb (D : ℝ) (1 / p i) + 1) =
      shannonEntropyD D p + 1 := by
    unfold shannonEntropyD
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hp.2]
  rw [hrhs] at hlt
  exact hlt

/-- **Exact Dyadic Entropy Attainment (`dyadic_entropy_attainment`):**
Whenever `p_i = 2 ^ (-k_i)` is a dyadic probability distribution (`k_i ≥ 1`, `∑ 2 ^ (-k_i) = 1`),
there exists a binary prefix-free codebook realizing exact codeword lengths `k_i` whose expected
codeword length equals `H_2(p)` exactly. -/
theorem dyadic_entropy_attainment {m : ℕ} (k : Fin m → ℕ) (hk : ∀ i : Fin m, 1 ≤ k i)
    (hsum : ∑ i : Fin m, (1 / (2 : ℝ)) ^ (k i) = 1) :
    let p : Fin m → ℝ := fun i => (1 / (2 : ℝ)) ^ (k i)
    IsProbDist p ∧
    ∃ c : CodeBook (Fin m) Bool,
      IsPrefixFree c ∧
      (∀ i : Fin m, (c.encode i).length = k i) ∧
      expectedLength p c = shannonEntropyD 2 p := by
  intro p
  have hp : IsProbDist p := ⟨fun i => by dsimp only [p]; positivity, hsum⟩
  have hkraft_real : ((kraftSumLen 2 k : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
    rw [kraftSumLen_cast_real]
    simpa [p] using hsum.le
  have hkraft : kraftSumLen (Fintype.card Bool) k ≤ 1 := by
    rw [Fintype.card_bool]
    exact Rat.cast_le.mp hkraft_real
  have hBoolPos : 0 < Fintype.card Bool := by decide
  obtain ⟨c, hpf, hlen⟩ := kraft_prefix_code_exists hBoolPos k hk hkraft
  refine ⟨hp, c, hpf, hlen, ?_⟩
  unfold expectedLength shannonEntropyD
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hlen i]
  have h1p : 1 / p i = (2 : ℝ) ^ (k i) := by
    dsimp only [p]
    rw [one_div, one_div, inv_pow, inv_inv]
  rw [h1p, Real.logb_pow]
  have h2cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [h2cast, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- **Flagship Theorem 2 — Gibbs' Inequality and Shannon's Noiseless Source-Coding Theorem
(`mcm56_gibbs_and_shannon_noiseless_bound`):**
Unites four core consequences of McMillan's 1956 inequality:
1. Gibbs' inequality `H_D(p) ≤ ∑ p_i log_D(1 / q_i)` for any positive sub-probability `q`.
2. Shannon's lower bound `H_D(p) ≤ expectedLength p c` for EVERY uniquely decodable `D`-ary code.
3. Constructive Shannon–Fano prefix-free upper bound `expectedLength p c < H_D(p) + 1` for every
   source distribution with `2 ≤ m` positive-probability symbols.
4. Exact binary dyadic attainment `expectedLength p c = H_2(p)` whenever `p_i = 2 ^ (-k_i)`. -/
theorem mcm56_gibbs_and_shannon_noiseless_bound :
    (∀ {m D : ℕ}, 2 ≤ D → ∀ {p q : Fin m → ℝ},
      IsProbDist p → (∀ i, 0 < q i) → (∑ i, q i ≤ 1) →
      shannonEntropyD D p ≤ ∑ i, p i * Real.logb (D : ℝ) (1 / q i)) ∧
    (∀ {m : ℕ} {Γ : Type} [Fintype Γ], 2 ≤ Fintype.card Γ → ∀ {p : Fin m → ℝ},
      IsProbDist p → ∀ (c : CodeBook (Fin m) Γ), IsUniquelyDecodable c →
      shannonEntropyD (Fintype.card Γ) p ≤ expectedLength p c) ∧
    (∀ {m : ℕ} {Γ : Type} [Fintype Γ], 2 ≤ m → 2 ≤ Fintype.card Γ → ∀ {p : Fin m → ℝ},
      IsProbDist p →
      ∃ c : CodeBook (Fin m) Γ, IsPrefixFree c ∧
        expectedLength p c < shannonEntropyD (Fintype.card Γ) p + 1) ∧
    (∀ {m : ℕ} (k : Fin m → ℕ), (∀ i, 1 ≤ k i) → (∑ i : Fin m, (1 / (2 : ℝ)) ^ (k i) = 1) →
      ∃ c : CodeBook (Fin m) Bool, IsPrefixFree c ∧
        (∀ i, (c.encode i).length = k i) ∧
        expectedLength (fun i => (1 / (2 : ℝ)) ^ (k i)) c =
          shannonEntropyD 2 (fun i => (1 / (2 : ℝ)) ^ (k i))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m D hD p q hp hq1 hq2
    exact gibbs_inequality hD hp hq1 hq2
  · intro m Γ _ hΓ p hp c hud
    exact shannon_source_coding_lower_bound hΓ hp c hud
  · intro m Γ _ hm hΓ p hp
    obtain ⟨c, hpf, -, hlt⟩ := shannon_fano_prefix_code hΓ hp (prob_lt_one_of_two_le hm hp)
    exact ⟨c, hpf, hlt⟩
  · intro m k hk hsum
    exact (dyadic_entropy_attainment k hk hsum).2

/-! ## Section 3: Bounded vs. Unbounded Decoding Delay -/

/-- A codebook `c` has decoding delay at most `d` symbols if looking at the first
`(c.encode a).length + d` channel symbols of an encoded message `encodeWord c (a :: xs)`
uniquely identifies the leading source symbol `a` among all messages whose encoding has length at
least `(c.encode a).length + d`. -/
def HasBoundedDecodingDelay {S Γ : Type} (c : CodeBook S Γ) (d : ℕ) : Prop :=
  ∀ (a b : S) (xs ys : List S),
    (c.encode a).length + d ≤ (encodeWord c (a :: xs)).length →
    (c.encode a).length + d ≤ (encodeWord c (b :: ys)).length →
    (encodeWord c (a :: xs)).take ((c.encode a).length + d) =
      (encodeWord c (b :: ys)).take ((c.encode a).length + d) →
    a = b

/-- Every prefix-free (instantaneous) codebook has zero decoding delay (`d = 0`). -/
theorem IsPrefixFree.zero_decoding_delay {S Γ : Type} {c : CodeBook S Γ}
    (hpf : IsPrefixFree c) : HasBoundedDecodingDelay c 0 := by
  intro a b xs ys _ hlenB htake
  simp only [Nat.add_zero, encodeWord_cons] at hlenB htake
  rw [List.take_left] at htake
  have hpre : c.encode a <+: c.encode b ++ encodeWord c ys := by
    rw [htake]
    exact List.take_prefix _ _
  rcases hpre with ⟨r, hr⟩
  rcases List.append_eq_append_iff.mp hr with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
  · exact hpf.2 a b ⟨s, hs.symm⟩
  · exact (hpf.2 b a ⟨s, hs.symm⟩).symm

/-- Binary codebook `{"0", "01", "11"}` over `Fin 3`, which is uniquely decodable yet has
unbounded decoding delay. -/
def delayCode : CodeBook (Fin 3) Bool where
  encode
    | ⟨0, _⟩ => [false]
    | ⟨1, _⟩ => [false, true]
    | ⟨2, _⟩ => [true, true]

/-- Kernel-verified Sardinas–Patterson witness: `decideUniquelyDecodable delayCode = true`. -/
theorem witness_delayCode_ud : decideUniquelyDecodable delayCode = true := by decide

/-- `delayCode` (`{"0", "01", "11"}`) is uniquely decodable. -/
theorem delayCode_isUniquelyDecodable : IsUniquelyDecodable delayCode :=
  (decideUniquelyDecodable_iff delayCode).mp witness_delayCode_ud

/-- `delayCode` (`{"0", "01", "11"}`) is NOT prefix-free (`"0" <+: "01"`). -/
theorem delayCode_not_prefixFree : ¬ IsPrefixFree delayCode := by
  intro hpf
  have hpre : delayCode.encode 0 <+: delayCode.encode 1 := ⟨[true], rfl⟩
  exact absurd (hpf.2 0 1 hpre) (by decide)

/-- Encoding `k` copies of symbol `2` under `delayCode` produces `2 * k` copies of `true`. -/
private theorem encodeWord_delayCode_rep2 (k : ℕ) :
    encodeWord delayCode (List.replicate k (2 : Fin 3)) = List.replicate (2 * k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, encodeWord_cons, ih]
    change [true, true] ++ List.replicate (2 * k) true = List.replicate (2 * k + 2) true
    rw [List.replicate_succ, List.replicate_succ]
    rfl

/-- **Sharpness 2 (`delayCode_unbounded_decoding_delay`):**
The uniquely decodable code `{"0", "01", "11"}` has NO finite decoding-delay bound `d : ℕ`:
for any `d`, `"0" ++ "11"^d` and `"01" ++ "11"^d` share all `2d + 1 ≥ 1 + d` leading bits while
starting with distinct source symbols `0 ≠ 1`. -/
theorem delayCode_unbounded_decoding_delay :
    ¬ ∃ d : ℕ, HasBoundedDecodingDelay delayCode d := by
  rintro ⟨d, hd⟩
  let xs : List (Fin 3) := List.replicate d 2
  have h1 : encodeWord delayCode ((0 : Fin 3) :: xs) =
      false :: List.replicate (2 * d) true := by
    rw [encodeWord_cons, encodeWord_delayCode_rep2]; rfl
  have h2 : encodeWord delayCode ((1 : Fin 3) :: xs) =
      false :: List.replicate (2 * d) true ++ [true] := by
    rw [encodeWord_cons, encodeWord_delayCode_rep2]
    change [false, true] ++ List.replicate (2 * d) true =
      false :: List.replicate (2 * d) true ++ [true]
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
    rw [← List.replicate_succ, List.replicate_succ']
  have hlen0 : (delayCode.encode 0).length = 1 := rfl
  have hlen1 : (delayCode.encode 0).length + d ≤ (encodeWord delayCode ((0 : Fin 3) :: xs)).length := by
    rw [h1, hlen0]; simp; omega
  have hlen2 : (delayCode.encode 0).length + d ≤ (encodeWord delayCode ((1 : Fin 3) :: xs)).length := by
    rw [h2, hlen0]; simp; omega
  have htake :
      (encodeWord delayCode ((0 : Fin 3) :: xs)).take ((delayCode.encode 0).length + d) =
      (encodeWord delayCode ((1 : Fin 3) :: xs)).take ((delayCode.encode 0).length + d) := by
    rw [h1, h2]
    have hle : (delayCode.encode 0).length + d ≤ (false :: List.replicate (2 * d) true).length := by
      rw [hlen0]; simp; omega
    rw [List.take_append_of_le_length hle]
  have h01 : (0 : Fin 3) = 1 := hd 0 1 xs xs hlen1 hlen2 htake
  exact absurd h01 (by decide)

/-! ## Section 4: Strict Hierarchy and Kernel-Verified Concrete Witnesses -/

/-- Canonical prefix-free binary code `{"0", "10", "11"}`. -/
def prefixCode01011 : CodeBook (Fin 3) Bool where
  encode
    | ⟨0, _⟩ => [false]
    | ⟨1, _⟩ => [true, false]
    | ⟨2, _⟩ => [true, true]

/-- `prefixCode01011` (`{"0", "10", "11"}`) is prefix-free. -/
theorem prefixCode01011_isPrefixFree : IsPrefixFree prefixCode01011 := by
  refine ⟨fun a => by fin_cases a <;> simp [prefixCode01011], fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> first | rfl | (rcases h with ⟨r, hr⟩; simp [prefixCode01011] at hr)

/-- Non-singular yet non-uniquely-decodable binary code `{"0", "1", "01"}`. -/
def nonUDCode0101 : CodeBook (Fin 3) Bool where
  encode
    | ⟨0, _⟩ => [false]
    | ⟨1, _⟩ => [true]
    | ⟨2, _⟩ => [false, true]

/-- `nonUDCode0101` (`{"0", "1", "01"}`) is non-singular (injective on single symbols). -/
theorem nonUDCode0101_isNonSingular : IsNonSingular nonUDCode0101 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [nonUDCode0101] at h)

/-- `nonUDCode0101` (`{"0", "1", "01"}`) is NOT uniquely decodable (`"0" ++ "1" = "01"`). -/
theorem nonUDCode0101_not_ud : ¬ IsUniquelyDecodable nonUDCode0101 := by
  intro hud
  have hcol : encodeWord nonUDCode0101 [0, 1] = encodeWord nonUDCode0101 [2] := rfl
  have hEq : ([0, 1] : List (Fin 3)) = [2] := hud hcol
  exact absurd hEq (by decide)

/-- Non-singular binary code `{"0", "10", "110", "11"}` whose Kraft sum equals `9 / 8 > 1`. -/
def overKraftCode : CodeBook (Fin 4) Bool where
  encode
    | ⟨0, _⟩ => [false]
    | ⟨1, _⟩ => [true, false]
    | ⟨2, _⟩ => [true, true, false]
    | ⟨3, _⟩ => [true, true]

/-- `overKraftCode` (`{"0", "10", "110", "11"}`) has Kraft sum `9 / 8 > 1`. -/
theorem overKraftCode_kraftSum : kraftSum overKraftCode = 9 / 8 := by
  unfold kraftSum kraftSumLen
  rw [Fintype.card_bool, Fin.sum_univ_four]
  norm_num [overKraftCode]

/-- `overKraftCode` fails McMillan's inequality (`kraftSum > 1`) and is therefore NOT uniquely
decodable. -/
theorem overKraftCode_not_ud : ¬ IsUniquelyDecodable overKraftCode := by
  intro hud
  have hle := mcm56_mcmillan_inequality (by decide : 0 < Fintype.card Bool) overKraftCode hud
  rw [overKraftCode_kraftSum] at hle
  norm_num at hle

/-- Binary 4-word suffix-free (non-prefix-free) code `{"01", "10", "011", "100"}`, verified
uniquely decodable by `decideUniquelyDecodable`. -/
def udFourCode : CodeBook (Fin 4) Bool where
  encode
    | ⟨0, _⟩ => [false, true]
    | ⟨1, _⟩ => [true, false]
    | ⟨2, _⟩ => [false, true, true]
    | ⟨3, _⟩ => [true, false, false]

/-- Binary 4-word non-singular ambiguous code `{"01", "10", "011", "110"}`: satisfies Kraft's
inequality (`3 / 4 ≤ 1`), yet `"01" ++ "110" = "011" ++ "10"`. -/
def ambiguousFourCode : CodeBook (Fin 4) Bool where
  encode
    | ⟨0, _⟩ => [false, true]
    | ⟨1, _⟩ => [true, false]
    | ⟨2, _⟩ => [false, true, true]
    | ⟨3, _⟩ => [true, true, false]

/-- `ambiguousFourCode` satisfies Kraft's inequality (`kraftSum = 3 / 4 ≤ 1`). -/
theorem ambiguousFourCode_kraftSum : kraftSum ambiguousFourCode = 3 / 4 := by
  unfold kraftSum kraftSumLen
  rw [Fintype.card_bool, Fin.sum_univ_four]
  norm_num [ambiguousFourCode]

/-- `ambiguousFourCode` is non-singular yet NOT uniquely decodable (`"01" ++ "110" = "011" ++ "10"`),
showing Kraft's inequality alone does not make a given codebook uniquely decodable. -/
theorem ambiguousFourCode_nonSingular_not_ud :
    IsNonSingular ambiguousFourCode ∧ ¬ IsUniquelyDecodable ambiguousFourCode := by
  refine ⟨fun a b h => by fin_cases a <;> fin_cases b <;> first | rfl | simp [ambiguousFourCode] at h,
    fun hud => ?_⟩
  have hcol : encodeWord ambiguousFourCode [0, 3] = encodeWord ambiguousFourCode [2, 1] := rfl
  exact absurd (hud hcol) (by decide)

/-- Kernel-verified `decideUniquelyDecodable` witness on prefix-free `{"0", "10", "11"}`. -/
theorem witness_prefixCode01011 : decideUniquelyDecodable prefixCode01011 = true := by decide

/-- Kernel-verified `decideUniquelyDecodable` witness on non-prefix UD `{"0", "01"}`. -/
theorem witness_suffixCode01 : decideUniquelyDecodable suffixCode01 = true := by decide

/-- Kernel-verified `decideUniquelyDecodable` witness on non-UD `{"0", "1", "01"}`. -/
theorem witness_nonUDCode0101 : decideUniquelyDecodable nonUDCode0101 = false := by decide

/-- Kernel-verified `decideUniquelyDecodable` witness on over-Kraft `{"0", "10", "110", "11"}`. -/
theorem witness_overKraftCode : decideUniquelyDecodable overKraftCode = false := by decide

/-- Kernel-verified `decideUniquelyDecodable` witness on 4-word UD `{"01", "10", "011", "100"}`. -/
theorem witness_udFourCode : decideUniquelyDecodable udFourCode = true := by decide

/-- Kernel-verified `decideUniquelyDecodable` witness on ambiguous `{"01", "10", "011", "110"}`. -/
theorem witness_ambiguousFourCode : decideUniquelyDecodable ambiguousFourCode = false := by decide

/-- **Flagship Theorem 3 — Sharpness Separations and Kernel-Verified Witnesses
(`mcm56_sharpness_and_concrete_witnesses`):**
Combines:
1. Strict `PrefixFree ⊊ UniquelyDecodable ⊊ NonSingular` hierarchy (`prefixCode01011`,
   `suffixCode01`, `nonUDCode0101`).
2. Over-Kraft impossibility (`overKraftCode`: `kraftSum = 9 / 8 > 1`, `¬ IsUniquelyDecodable`)
   contrasted with Kraft-satisfied ambiguity (`ambiguousFourCode`: `kraftSum = 3 / 4 ≤ 1`,
   `IsNonSingular`, `¬ IsUniquelyDecodable`).
3. Decoding-delay separation: zero lookahead for every prefix-free code vs. unbounded decoding
   delay for uniquely decodable `delayCode` (`{"0", "01", "11"}`).
4. Seven kernel-verified `decideUniquelyDecodable` concrete witnesses (via kernel `decide`). -/
theorem mcm56_sharpness_and_concrete_witnesses :
    (IsPrefixFree prefixCode01011 ∧
      (IsUniquelyDecodable suffixCode01 ∧ ¬ IsPrefixFree suffixCode01) ∧
      (IsNonSingular nonUDCode0101 ∧ ¬ IsUniquelyDecodable nonUDCode0101)) ∧
    ((kraftSum overKraftCode = 9 / 8 ∧ ¬ IsUniquelyDecodable overKraftCode) ∧
      (kraftSum ambiguousFourCode = 3 / 4 ∧ IsNonSingular ambiguousFourCode ∧
        ¬ IsUniquelyDecodable ambiguousFourCode)) ∧
    ((∀ {S Γ : Type} {c : CodeBook S Γ}, IsPrefixFree c → HasBoundedDecodingDelay c 0) ∧
      (IsUniquelyDecodable delayCode ∧ ¬ IsPrefixFree delayCode ∧
        ¬ ∃ d : ℕ, HasBoundedDecodingDelay delayCode d)) ∧
    (decideUniquelyDecodable prefixCode01011 = true ∧
      decideUniquelyDecodable suffixCode01 = true ∧
      decideUniquelyDecodable delayCode = true ∧
      decideUniquelyDecodable udFourCode = true ∧
      decideUniquelyDecodable nonUDCode0101 = false ∧
      decideUniquelyDecodable overKraftCode = false ∧
      decideUniquelyDecodable ambiguousFourCode = false) :=
  ⟨⟨prefixCode01011_isPrefixFree, suffixCode01_ud_not_prefix,
      ⟨nonUDCode0101_isNonSingular, nonUDCode0101_not_ud⟩⟩,
   ⟨⟨overKraftCode_kraftSum, overKraftCode_not_ud⟩,
      ⟨ambiguousFourCode_kraftSum, ambiguousFourCode_nonSingular_not_ud.1,
        ambiguousFourCode_nonSingular_not_ud.2⟩⟩,
   ⟨fun hpf => IsPrefixFree.zero_decoding_delay hpf,
      ⟨delayCode_isUniquelyDecodable, delayCode_not_prefixFree,
        delayCode_unbounded_decoding_delay⟩⟩,
   ⟨witness_prefixCode01011, witness_suffixCode01, witness_delayCode_ud, witness_udFourCode,
      witness_nonUDCode0101, witness_overKraftCode, witness_ambiguousFourCode⟩⟩

end McM56EntropyOptimalityTheorem
end PNP
