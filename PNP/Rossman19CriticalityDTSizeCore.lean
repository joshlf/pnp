/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import PNP.Rossman19CriticalityCore
import PNP.Rossman19SizeDNFSwitchingAndAvgSensCore

/-!
# Binomial Anticoncentration, Decision-Tree Size, and Parity Correlation (Rossman 2019)

This module proves the decision-tree size and parity-correlation implications of criticality from
Section 3 of Benjamin Rossman, *Criticality of Regular Formulas*, 34th Computational Complexity
Conference (CCC 2019), LIPIcs Vol. 137, pp. 1:1–1:28 (`doi:10.4230/LIPIcs.CCC.2019.1`), together
with the self-contained elementary binomial anticoncentration repair replacing external tail
estimates.

## Main Results

1. **Refutation of Printed Proposition 13 Anticoncentration (`Section 1`):**
   - `rossman19_prop13_anticonc_counterexample`: refutes the printed claim
     `Pr[Bin(n, p) ≥ pn + √(pn) + 1] > 0.05` for `n ≥ 10, p ∈ [1/n, 1/2]` at `n = 10, p = 1/2`,
     where `Pr[Bin(10, 1/2) ≥ 9] = 11 / 1024 < 1 / 20`.
2. **Self-Contained Elementary Binomial Anticoncentration (`Section 1`):**
   - `binPMF_mean`, `binPMF_variance`, `binPMF_succ_mul`, `binPMF_le_mode`.
   - `binomial_anticonc_elementary`: proves `binAnticoncConst ≤ Pr[Bin(n, p) ≥ pn + (1/2) √(pn)]`
     for all `n ≥ 2` and `p ∈ [1/n, 1/2]` via Chebyshev's inequality + adjacent-mode-ratio lower
     bounds for `np ≥ 25` (`binomial_anticonc_large_mu`) and a direct single-term bound for
     `1 ≤ np < 25` (`binomial_anticonc_small_mu`).
3. **Decision-Tree Size & Parity Correlation (`Section 2`, Prop. 13, Thm. 2, Thm. 14(1)–(2)):**
   - `dtSize_le_sum_restrict_stars`: `dtSize f ≤ ∑_{ρ : stars ρ = S} dtSize (f|_ρ)`.
   - `rossman19_prop13_dtSize_bound`: repaired Proposition 13 sub-exponential savings.
   - `rossman19_theorem2_dtSize_bound`: Theorem 2 & Theorem 14(1),
     `dtSize f ≤ dtSizeUniversalConst * 2 ^ ((1 - 1 / (2 * λ)) * n)`.
   - `abs_fourierCoeff_univ_le_dtSize` and `rossman19_theorem14_parity_correlation`: Theorem 14(2),
     `agreeProb f parityVec ≤ 1/2 + (dtSizeUniversalConst / 2) * 2 ^ (-(n / (2 * λ)))`.
4. **Regular Depth-`d` Formulas and Canonical Trees `T` / `T*` (`Section 3`, Defs. 19–23, Lemmas 20 & 22):**
   - Depth-indexed formulas `RegFormula n d`, regularity predicate `IsRegular`, ordered restrictions
     `OrdRestr n`, bit-overwriting `ordOverwrite`, independent chains `RestrChain n d` (`chainProb`,
     `chainCum`), `canonTree` (`T_{ρ₁..ρ_d}(F)`), and pruned `CanonTree.toDTree` (`T*`).
   - `rossman19_lemma20_canonTree_valid` and `rossman19_lemma22_canonDTree`.
-/

set_option autoImplicit false

namespace PNP.Rossman19CriticalityDTSizeCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.Rossman19CriticalityCore
open PNP.Rossman19SizeDNFSwitchingAndAvgSensCore

/-! ## Section 1: Elementary Binomial Anticoncentration & Proposition 13 Refutation -/

/-- Elementary exponential lower bound: `exp (-2 * x) ≤ 1 - x` for all `x ∈ [0, 1/2]`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have h1 : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [ne_of_gt h1x]; ring
    have h2 : x / (1 - x) ≤ 2 * x := by
      rw [div_le_iff₀ h1x]; nlinarith
    rw [h1]
    exact (by linarith : 1 + x / (1 - x) ≤ 1 + 2 * x).trans
      (by linarith [Real.add_one_le_exp (2 * x)])
  have hle := inv_anti₀ (inv_pos.mpr h1x) hinv
  rw [inv_inv, ← Real.exp_neg] at hle
  simpa [neg_mul] using hle

/-- **Refutation of Rossman (2019) Proposition 13 Printed Binomial Anticoncentration Claim:**
At `n = 10, p = 1/2`, `pn + √(pn) + 1 ∈ (8, 9)`, so `Pr[Bin(10, 1/2) ≥ pn + √(pn) + 1] = 11/1024`,
strictly below the printed `0.05 = 1/20`. -/
theorem rossman19_prop13_anticonc_counterexample :
    let τ : ℝ := (10 : ℝ) * (1 / 2) + Real.sqrt ((10 : ℝ) * (1 / 2)) + 1
    8 < τ ∧ τ < 9 ∧ binTailGe 10 (1 / 2) τ = 11 / 1024 ∧
      binTailGe 10 (1 / 2) τ < (1 : ℝ) / 20 := by
  dsimp only
  have hsq1 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5 : (10 : ℝ) * (1 / 2) = 5 := by norm_num
  have hlt1 : 8 < (10 : ℝ) * (1 / 2) + Real.sqrt ((10 : ℝ) * (1 / 2)) + 1 := by rw [h5]; linarith
  have hlt2 : (10 : ℝ) * (1 / 2) + Real.sqrt ((10 : ℝ) * (1 / 2)) + 1 < 9 := by rw [h5]; linarith
  have hfilt : (Finset.range 11).filter (fun k : ℕ =>
      (10 : ℝ) * (1 / 2) + Real.sqrt ((10 : ℝ) * (1 / 2)) + 1 ≤ (k : ℝ)) = {9, 10} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk11, hle⟩
      have hk9 : (8 : ℝ) < (k : ℝ) := lt_of_lt_of_le hlt1 hle
      have hk9' : 9 ≤ k := by
        have : (8 : ℕ) < k := by exact_mod_cast hk9
        omega
      omega
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, le_of_lt hlt2⟩
      · exact ⟨by norm_num, by linarith⟩
  have hval : binTailGe 10 (1 / 2) ((10 : ℝ) * (1 / 2) + Real.sqrt ((10 : ℝ) * (1 / 2)) + 1) =
      11 / 1024 := by
    unfold binTailGe
    rw [hfilt, Finset.sum_pair (by decide)]
    unfold binPMF
    norm_num [Nat.choose]
  exact ⟨hlt1, hlt2, hval, by rw [hval]; norm_num⟩

/-- Exact binomial first moment: `∑ k * binPMF n p k = n * p`. -/
theorem binPMF_mean (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * binPMF n p k = (n : ℝ) * p := by
  cases n with
  | zero => simp [binPMF]
  | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℝ) * binPMF (n + 1) p (k + 1) = ((n + 1 : ℕ) : ℝ) * p * binPMF n p k := by
        intro k _
        unfold binPMF
        have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
          have h := Nat.add_one_mul_choose_eq n k
          exact_mod_cast (by linarith :
            (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k)
        rw [Nat.succ_sub_succ_eq_sub, pow_succ']
        calc
          ((k + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (k + 1) : ℝ) * (p * p ^ k) * (1 - p) ^ (n - k))
              = (((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ)) *
                  p * p ^ k * (1 - p) ^ (n - k) := by ring
          _ = (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) * p * p ^ k * (1 - p) ^ (n - k) := by
                rw [hch]
          _ = ((n + 1 : ℕ) : ℝ) * p * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binPMF_eq_one, mul_one]

/-- Exact binomial variance: `∑ (k - n * p)^2 * binPMF n p k = n * p * (1 - p)`. -/
theorem binPMF_variance (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * p) ^ 2 * binPMF n p k =
      (n : ℝ) * p * (1 - p) := by
  have hfact2 :
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * binPMF n p k =
        (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
    cases n with
    | zero => simp [binPMF]
    | succ n =>
        cases n with
        | zero => simp [Finset.sum_range_succ, binPMF]
        | succ n =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * binPMF (n + 2) p 0 = 0 := by norm_num
            have h1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
                binPMF (n + 2) p (0 + 1) = 0 := by norm_num
            rw [h0, h1, add_zero, add_zero]
            have hterm : ∀ k ∈ Finset.range (n + 1),
                ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * binPMF (n + 2) p (k + 2) =
                  ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 * binPMF n p k := by
              intro k _
              unfold binPMF
              have hch1 : ((k + 2 : ℕ) : ℝ) * (Nat.choose (n + 2) (k + 2) : ℝ) =
                  ((n + 2 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ) := by
                have h := Nat.add_one_mul_choose_eq (n + 1) (k + 1)
                exact_mod_cast (by linarith :
                  (k + 2) * Nat.choose (n + 2) (k + 2) = (n + 2) * Nat.choose (n + 1) (k + 1))
              have hch2 : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ) =
                  ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
                have h := Nat.add_one_mul_choose_eq n k
                exact_mod_cast (by linarith :
                  (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k)
              have hk1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
              have hn1 : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
              have hsub : n + 2 - (k + 2) = n - k := by omega
              have hpow : p ^ (k + 2) = p ^ 2 * p ^ k := by rw [pow_add]; ring
              rw [hk1, hn1, hsub, hpow]
              calc
                ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
                    ((Nat.choose (n + 2) (k + 2) : ℝ) * (p ^ 2 * p ^ k) * (1 - p) ^ (n - k))
                    = ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * (Nat.choose (n + 2) (k + 2) : ℝ)) *
                        p ^ 2 * p ^ k * (1 - p) ^ (n - k) := by ring
                _ = ((n + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ)) *
                      p ^ 2 * p ^ k * (1 - p) ^ (n - k) := by rw [hch1]; ring
                _ = ((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) *
                      p ^ 2 * p ^ k * (1 - p) ^ (n - k) := by rw [hch2]
                _ = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * p ^ 2 *
                      ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binPMF_eq_one, mul_one]
  have hexp :
      ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * p) ^ 2 * binPMF n p k =
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * binPMF n p k) +
        (1 - 2 * (n : ℝ) * p) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * binPMF n p k) +
        ((n : ℝ) * p) ^ 2 * (∑ k ∈ Finset.range (n + 1), binPMF n p k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hexp, hfact2, binPMF_mean, sum_binPMF_eq_one]
  ring

/-- Adjacent binomial PMF ratio identity:
`(k + 1) * (1 - p) * binPMF n p (k + 1) = (n - k) * p * binPMF n p k` for `k < n`. -/
theorem binPMF_succ_mul (n : ℕ) (p : ℝ) {k : ℕ} (hk : k < n) :
    ((k + 1 : ℕ) : ℝ) * (1 - p) * binPMF n p (k + 1) =
      ((n - k : ℕ) : ℝ) * p * binPMF n p k := by
  unfold binPMF
  have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
    have hnat : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
      have := Nat.choose_succ_right_eq n k
      linarith
    exact_mod_cast (by linarith : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k)
  have hpow1 : (1 - p) * (1 - p) ^ (n - (k + 1)) = (1 - p) ^ (n - k) := by
    rw [← pow_succ']; congr 1; omega
  have hpow2 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
  calc
    ((k + 1 : ℕ) : ℝ) * (1 - p) *
        ((Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)))
        = (((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ)) * p ^ (k + 1) *
            ((1 - p) * (1 - p) ^ (n - (k + 1))) := by ring
    _ = (((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ)) * (p * p ^ k) * (1 - p) ^ (n - k) := by
          rw [hch, hpow2, hpow1]
    _ = ((n - k : ℕ) : ℝ) * p * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring

/-- Mode optimality of `m = ⌊(n + 1) * p⌋₊`: `binPMF n p k ≤ binPMF n p m` for all `k ≤ n`. -/
theorem binPMF_le_mode (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let m : ℕ := Nat.floor (((n + 1 : ℕ) : ℝ) * p)
    ∀ k ≤ n, binPMF n p k ≤ binPMF n p m := by
  intro m
  have h1p : 0 < 1 - p := by linarith
  have hstep_up : ∀ j < n, j + 1 ≤ m → binPMF n p j ≤ binPMF n p (j + 1) := by
    intro j hjn hjm
    have hjm_r : ((j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p :=
      (Nat.cast_le.mpr hjm).trans (Nat.floor_le (by positivity))
    have heq := binPMF_succ_mul n p hjn
    have hnn := binPMF_nonneg n hp0 (le_of_lt hp1) j
    have hcoeff : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - j : ℕ) : ℝ) * p := by
      have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hjn)
      rw [hsub]; push_cast at hjm_r ⊢; nlinarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    nlinarith
  have hstep_dn : ∀ j < n, m ≤ j → binPMF n p (j + 1) ≤ binPMF n p j := by
    intro j hjn hmj
    have hmj_r : ((n + 1 : ℕ) : ℝ) * p < ((j + 1 : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * p)
      have h2 : (m + 1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hmj 1
      linarith
    have heq := binPMF_succ_mul n p hjn
    have hnn := binPMF_nonneg n hp0 (le_of_lt hp1) j
    have hcoeff : ((n - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
      have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hjn)
      rw [hsub]; push_cast at hmj_r ⊢; nlinarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    nlinarith
  have hm_le_n : m ≤ n := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlt : ((n + 1 : ℕ) : ℝ) * p < ((n + 1 : ℕ) : ℝ) := by nlinarith
    have : m < n + 1 := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  intro k hkn
  by_cases hkm : k ≤ m
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d generalizing k with
    | zero => simp at hd; rw [hd]
    | succ d ih =>
        have hkn' : k < n := by omega
        have h1 := hstep_up k hkn' (by omega)
        have h2 := ih (k + 1) (by omega) (by omega)
        exact h1.trans h2
  · have hmk : m ≤ k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    clear hkm hmk
    subst hd
    induction d with
    | zero => simp
    | succ d ih =>
        have h1 := hstep_dn (m + d) (by omega) (by omega)
        exact h1.trans (ih (by omega))

/-- Explicit universal positive constant for elementary binomial anticoncentration. -/
noncomputable def binAnticoncConst : ℝ :=
  min ((7 / 120 : ℝ) * Real.exp (-4))
    (min ((1 / 55 : ℝ) ^ 28 * (1 / 2 : ℝ) ^ 55)
      ((1 / (Nat.factorial 28 : ℝ)) * (1 / 2 : ℝ) ^ 28 * Real.exp (-50)))

/-- `binAnticoncConst` is strictly positive. -/
theorem binAnticoncConst_pos : 0 < binAnticoncConst := by
  unfold binAnticoncConst
  have h1 : 0 < (7 / 120 : ℝ) * Real.exp (-4) := by positivity
  have h2 : 0 < (1 / 55 : ℝ) ^ 28 * (1 / 2 : ℝ) ^ 55 := by positivity
  have h3 : 0 < (1 / (Nat.factorial 28 : ℝ)) * (1 / 2 : ℝ) ^ 28 * Real.exp (-50) := by
    have hf : (0 : ℝ) < (Nat.factorial 28 : ℝ) := by exact_mod_cast Nat.factorial_pos 28
    positivity
  exact lt_min h1 (lt_min h2 h3)

/-- Helper (Case A, `25 ≤ p * n`): Chebyshev + adjacent-mode-ratio anticoncentration bound. -/
private theorem binomial_anticonc_large_mu {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_hi : p ≤ 1 / 2) (hμ25 : 25 ≤ p * (n : ℝ)) :
    (7 / 120 : ℝ) * Real.exp (-4) ≤
      binTailGe n p (p * (n : ℝ) + (1 / 2) * Real.sqrt (p * (n : ℝ))) := by
  have hp1 : p < 1 := by linarith
  let μ : ℝ := p * (n : ℝ)
  have hμ_pos : 0 < μ := by linarith
  have hμ_le_half : μ ≤ (n : ℝ) / 2 := by simp only [μ]; nlinarith
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
  have hsq_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ_pos)
  have hsq5 : 5 ≤ Real.sqrt μ := by
    have : Real.sqrt 25 ≤ Real.sqrt μ := Real.sqrt_le_sqrt hμ25
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h5sq : 5 * Real.sqrt μ ≤ μ := by
    have := mul_le_mul_of_nonneg_right hsq5 (le_of_lt hsq_pos)
    linarith [hsq_sq]
  let m : ℕ := Nat.floor (((n + 1 : ℕ) : ℝ) * p)
  have hm_le_r : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p := Nat.floor_le (by positivity)
  have hm_gt_r : ((n + 1 : ℕ) : ℝ) * p < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Step A1: Chebyshev gives `Pr[|k - μ| < 2 √μ] ≥ 3/4`, hence `binPMF n p m ≥ 1 / (6 √μ)`.
  have hcheb_bad :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => 2 * Real.sqrt μ ≤ |(k : ℝ) - μ|),
          binPMF n p k ≤ 1 / 4 := by
    have hvar := binPMF_variance n p
    have hle :
        4 * μ * ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ => 2 * Real.sqrt μ ≤ |(k : ℝ) - μ|), binPMF n p k ≤
          ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * p) ^ 2 * binPMF n p k := by
      rw [Finset.mul_sum]
      calc
        ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ => 2 * Real.sqrt μ ≤ |(k : ℝ) - μ|), 4 * μ * binPMF n p k
            ≤ ∑ k ∈ (Finset.range (n + 1)).filter
                (fun k : ℕ => 2 * Real.sqrt μ ≤ |(k : ℝ) - μ|),
                ((k : ℝ) - (n : ℝ) * p) ^ 2 * binPMF n p k := by
              apply Finset.sum_le_sum; intro k hk
              have hge := (Finset.mem_filter.mp hk).2
              have hsq : 4 * μ ≤ ((k : ℝ) - μ) ^ 2 := by
                have h1 := sq_le_sq' (by linarith) hge
                rw [sq_abs] at h1
                nlinarith [hsq_sq]
              rw [show (n : ℝ) * p = μ by simp only [μ]; ring]
              exact mul_le_mul_of_nonneg_right hsq (binPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) k)
        _ ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * p) ^ 2 * binPMF n p k := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro k _ _
              exact mul_nonneg (sq_nonneg _) (binPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) k)
    rw [hvar] at hle
    have hvar_le : (n : ℝ) * p * (1 - p) ≤ μ := by
      rw [show (n : ℝ) * p = μ by simp only [μ]; ring]; nlinarith
    nlinarith
  let G := (Finset.range (n + 1)).filter (fun k : ℕ => |(k : ℝ) - μ| < 2 * Real.sqrt μ)
  have hgood_ge : (3 / 4 : ℝ) ≤ ∑ k ∈ G, binPMF n p k := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun k : ℕ => |(k : ℝ) - μ| < 2 * Real.sqrt μ) (fun k => binPMF n p k))
    rw [sum_binPMF_eq_one] at hpart
    have hcompl : (Finset.range (n + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - μ| < 2 * Real.sqrt μ) =
        (Finset.range (n + 1)).filter (fun k : ℕ => 2 * Real.sqrt μ ≤ |(k : ℝ) - μ|) := by
      ext k; simp [not_lt]
    rw [hcompl] at hpart
    linarith
  have hGcard : (G.card : ℝ) ≤ 4 * Real.sqrt μ + 1 := by
    let lo : ℕ := Nat.ceil (μ - 2 * Real.sqrt μ)
    let hi : ℕ := Nat.floor (μ + 2 * Real.sqrt μ)
    have hGsub : G ⊆ Finset.Icc lo hi := by
      intro k hk
      have habs := (Finset.mem_filter.mp hk).2
      rw [abs_lt] at habs
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
    have hcard_le : G.card ≤ hi + 1 - lo := by
      calc G.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hGsub
        _ = hi + 1 - lo := Nat.card_Icc lo hi
    by_cases hle : lo ≤ hi
    · have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hlo : μ - 2 * Real.sqrt μ ≤ (lo : ℝ) := Nat.le_ceil _
      have hhi : (hi : ℝ) ≤ μ + 2 * Real.sqrt μ := Nat.floor_le (by linarith)
      have h1 : (G.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard_le
      linarith
    · have hempty : G = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk; have := Finset.mem_Icc.mp (hGsub hk); omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]; linarith
  have hmode_lb : 1 / (6 * Real.sqrt μ) ≤ binPMF n p m := by
    have hsum_le : ∑ k ∈ G, binPMF n p k ≤ (G.card : ℝ) * binPMF n p m := by
      calc
        ∑ k ∈ G, binPMF n p k ≤ ∑ _k ∈ G, binPMF n p m := by
          apply Finset.sum_le_sum; intro k hk
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
          exact binPMF_le_mode n (le_of_lt hp0) hp1 k hk_le
        _ = (G.card : ℝ) * binPMF n p m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hG45 : (G.card : ℝ) ≤ 9 / 2 * Real.sqrt μ := by linarith
    have hm_nn := binPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) m
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 6 * Real.sqrt μ)]
    have h1 : (G.card : ℝ) * binPMF n p m ≤ (9 / 2 * Real.sqrt μ) * binPMF n p m :=
      mul_le_mul_of_nonneg_right hG45 hm_nn
    linarith
  -- Step A2: Adjacent-ratio bound for `0 ≤ j ≤ ⌊(5/4) √μ⌋`.
  let jMax : ℕ := Nat.floor ((5 / 4 : ℝ) * Real.sqrt μ)
  let jMin : ℕ := Nat.ceil ((1 / 2 : ℝ) * Real.sqrt μ + 1)
  have hjMax_r : (jMax : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt μ := Nat.floor_le (by positivity)
  have hmj_lt_n : m + jMax ≤ n := by
    have h1 : (m : ℝ) + (jMax : ℝ) < (n : ℝ) + 1 := by
      have hm1 : (m : ℝ) ≤ μ + 1 / 2 := by push_cast at hm_le_r; linarith
      have hj1 : (jMax : ℝ) ≤ μ / 4 := by linarith
      linarith
    have : m + jMax < n + 1 := by exact_mod_cast h1
    omega
  have hstep_exp : ∀ i < jMax,
      Real.exp (-4 * ((i + 1 : ℕ) : ℝ) / μ) * binPMF n p (m + i) ≤ binPMF n p (m + i + 1) := by
    intro i hi
    have hmi_lt : m + i < n := by omega
    have heq := binPMF_succ_mul n p hmi_lt
    have h1p : 1 / 2 ≤ 1 - p := by linarith
    have hden_pos : (0 : ℝ) < ((m + i + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hden_ge : μ / 2 ≤ ((m + i + 1 : ℕ) : ℝ) * (1 - p) := by
      have h1 : μ < ((m + i + 1 : ℕ) : ℝ) := by
        have h2 : μ ≤ ((n + 1 : ℕ) : ℝ) * p := by simp only [μ]; push_cast; linarith
        have h3 : (m : ℝ) + 1 ≤ ((m + i + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith [hm_gt_r]
      have hprod := mul_le_mul (le_of_lt h1) h1p (by norm_num) (by positivity)
      linarith
    have hnum_le : ((m + i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p ≤ ((i + 1 : ℕ) : ℝ) := by
      push_cast at hm_le_r ⊢; linarith
    have hx0 : 0 ≤ 2 * ((i + 1 : ℕ) : ℝ) / μ := by positivity
    have hx1 : 2 * ((i + 1 : ℕ) : ℝ) / μ ≤ 1 / 2 := by
      have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (jMax : ℝ) := by exact_mod_cast hi
      rw [div_le_iff₀ hμ_pos]
      linarith [hjMax_r, h5sq]
    have hexp := exp_neg_two_mul_le_one_sub hx0 hx1
    have hratio : 1 - 2 * ((i + 1 : ℕ) : ℝ) / μ ≤
        ((n - (m + i) : ℕ) : ℝ) * p / (((m + i + 1 : ℕ) : ℝ) * (1 - p)) := by
      have hsub : ((n - (m + i) : ℕ) : ℝ) = (n : ℝ) - ((m + i : ℕ) : ℝ) :=
        Nat.cast_sub (le_of_lt hmi_lt)
      have hident :
          ((n - (m + i) : ℕ) : ℝ) * p =
            ((m + i + 1 : ℕ) : ℝ) * (1 - p) - (((m + i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p) := by
        rw [hsub]; push_cast; ring
      rw [hident, sub_div, div_self (ne_of_gt hden_pos)]
      have hfrac : (((m + i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p) /
          (((m + i + 1 : ℕ) : ℝ) * (1 - p)) ≤ 2 * ((i + 1 : ℕ) : ℝ) / μ := by
        rw [div_le_div_iff₀ hden_pos hμ_pos]
        have h1 := mul_le_mul_of_nonneg_right hnum_le (le_of_lt hμ_pos)
        have h2 := mul_le_mul_of_nonneg_left hden_ge (by positivity : (0 : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ))
        linarith
      linarith
    have hcomb : Real.exp (-4 * ((i + 1 : ℕ) : ℝ) / μ) ≤
        ((n - (m + i) : ℕ) : ℝ) * p / (((m + i + 1 : ℕ) : ℝ) * (1 - p)) := by
      have harg : -2 * (2 * ((i + 1 : ℕ) : ℝ) / μ) = -4 * ((i + 1 : ℕ) : ℝ) / μ := by ring
      rw [← harg]
      exact hexp.trans hratio
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (binPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) (m + i))
    have hrhs_eq :
        ((n - (m + i) : ℕ) : ℝ) * p / (((m + i + 1 : ℕ) : ℝ) * (1 - p)) * binPMF n p (m + i) =
          binPMF n p (m + i + 1) := by
      rw [div_mul_eq_mul_div, ← heq, mul_div_cancel_left₀ _ (ne_of_gt hden_pos)]
    rwa [hrhs_eq] at hmul
  have htele : ∀ j ≤ jMax, Real.exp (-4) * binPMF n p m ≤ binPMF n p (m + j) := by
    have hprod_le : ∀ j ≤ jMax,
        Real.exp (-(2 * ((j : ℝ) * ((j : ℝ) + 1)) / μ)) * binPMF n p m ≤ binPMF n p (m + j) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          have h2 := hstep_exp j (by omega)
          have h3 := (mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))).trans h2
          rw [← mul_assoc, ← Real.exp_add] at h3
          have hexp_eq : -4 * ((j + 1 : ℕ) : ℝ) / μ + -(2 * ((j : ℝ) * ((j : ℝ) + 1)) / μ) =
              -(2 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) / μ) := by
            push_cast; field_simp [ne_of_gt hμ_pos]; ring
          rw [hexp_eq, Nat.add_assoc] at h3
          exact h3
    intro j hj
    have hj_r : (j : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt μ := (Nat.cast_le.mpr hj).trans hjMax_r
    have hexp_ge : (-4 : ℝ) ≤ -(2 * ((j : ℝ) * ((j : ℝ) + 1)) / μ) := by
      have hj1 : (j : ℝ) + 1 ≤ (29 / 20 : ℝ) * Real.sqrt μ := by linarith
      have hprod_j : (j : ℝ) * ((j : ℝ) + 1) ≤ (5 / 4 : ℝ) * (29 / 20 : ℝ) * μ := by
        have := mul_le_mul hj_r hj1 (by positivity) (by positivity)
        have heq : (5 / 4 : ℝ) * Real.sqrt μ * ((29 / 20 : ℝ) * Real.sqrt μ) =
            (5 / 4 : ℝ) * (29 / 20 : ℝ) * Real.sqrt μ ^ 2 := by ring
        rw [heq, hsq_sq] at this; exact this
      have h1 : 2 * ((j : ℝ) * ((j : ℝ) + 1)) ≤ 4 * μ := by linarith
      have := (div_le_iff₀ hμ_pos).mpr h1
      linarith
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_ge)
      (binPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) m)).trans (hprod_le j hj)
  -- Step A3: Sum over `j ∈ Finset.Icc jMin jMax`.
  have hcount_ge : (7 / 20 : ℝ) * Real.sqrt μ ≤ ((Finset.Icc jMin jMax).card : ℝ) := by
    have hjMin_lt : (jMin : ℝ) < (1 / 2 : ℝ) * Real.sqrt μ + 2 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt μ + 1)
      linarith
    have hjMax_gt : (5 / 4 : ℝ) * Real.sqrt μ - 1 < (jMax : ℝ) := by
      have := Nat.lt_floor_add_one ((5 / 4 : ℝ) * Real.sqrt μ)
      linarith
    have hle_j : jMin ≤ jMax := by
      have : (jMin : ℝ) < (jMax : ℝ) + 1 := by linarith
      have : jMin < jMax + 1 := by exact_mod_cast this
      omega
    rw [Nat.card_Icc]
    have hcast : ((jMax + 1 - jMin : ℕ) : ℝ) = (jMax : ℝ) + 1 - (jMin : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; linarith
  have hsub_tail :
      (Finset.Icc jMin jMax).image (fun j => m + j) ⊆
        (Finset.range (n + 1)).filter (fun k : ℕ => μ + (1 / 2) * Real.sqrt μ ≤ (k : ℝ)) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have h1 : (1 / 2 : ℝ) * Real.sqrt μ + 1 ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hj1)
    have h2 : μ - 1 < (m : ℝ) := by push_cast at hm_gt_r; linarith
    push_cast; linarith
  unfold binTailGe
  calc
    (7 / 120 : ℝ) * Real.exp (-4)
        = ((7 / 20 : ℝ) * Real.sqrt μ) * (Real.exp (-4) * (1 / (6 * Real.sqrt μ))) := by
          field_simp [ne_of_gt hsq_pos]; ring
    _ ≤ ((Finset.Icc jMin jMax).card : ℝ) * (Real.exp (-4) * binPMF n p m) := by
          apply mul_le_mul hcount_ge
            (mul_le_mul_of_nonneg_left hmode_lb (le_of_lt (Real.exp_pos _)))
            (by positivity) (Nat.cast_nonneg _)
    _ = ∑ _j ∈ Finset.Icc jMin jMax, Real.exp (-4) * binPMF n p m := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Icc jMin jMax, binPMF n p (m + j) :=
          Finset.sum_le_sum (fun j hj => htele j (Finset.mem_Icc.mp hj).2)
    _ = ∑ k ∈ (Finset.Icc jMin jMax).image (fun j => m + j), binPMF n p k := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
    _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => μ + (1 / 2) * Real.sqrt μ ≤ (k : ℝ)), binPMF n p k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_tail
            (fun k _ _ => binPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) k)

/-- Helper (Case B, `1 ≤ p * n < 25`): Direct single-term lower bound at `k = ⌈μ + (1/2) √μ⌉`. -/
private theorem binomial_anticonc_small_mu {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp_lo : (1 : ℝ) / (n : ℝ) ≤ p) (hp_hi : p ≤ 1 / 2) (hμ25 : p * (n : ℝ) < 25) :
    min ((1 / 55 : ℝ) ^ 28 * (1 / 2 : ℝ) ^ 55)
        ((1 / (Nat.factorial 28 : ℝ)) * (1 / 2 : ℝ) ^ 28 * Real.exp (-50)) ≤
      binTailGe n p (p * (n : ℝ) + (1 / 2) * Real.sqrt (p * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos one_pos hn_pos) hp_lo
  have hp1 : p < 1 := by linarith
  let μ : ℝ := p * (n : ℝ)
  have hμ1 : 1 ≤ μ := by
    have := (div_le_iff₀ hn_pos).mp hp_lo
    simpa [μ, mul_comm] using this
  have hμ_le_half : μ ≤ (n : ℝ) / 2 := by simp only [μ]; nlinarith
  have hsq_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (by linarith)
  have hsq5 : Real.sqrt μ < 5 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  let k : ℕ := Nat.ceil (μ + (1 / 2) * Real.sqrt μ)
  have hk_le28 : k ≤ 28 := Nat.ceil_le.mpr (by linarith)
  have hk_le_n : k ≤ n := by
    apply Nat.ceil_le.mpr
    by_cases hn4 : 4 ≤ n
    · have hsq_le : Real.sqrt μ ≤ (n : ℝ) / 2 := by
        have h1 : (Real.sqrt μ) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
          rw [hsq_sq]
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          nlinarith [hμ_le_half]
        nlinarith [Real.sqrt_nonneg μ]
      linarith
    · have hn_cases : n = 2 ∨ n = 3 := by omega
      rcases hn_cases with rfl | rfl
      · have hμ1' : μ ≤ 1 := by linarith
        have hsq1 : Real.sqrt μ ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
        norm_num; linarith
      · have hμ15 : μ ≤ 3 / 2 := by linarith
        have hsq2 : Real.sqrt μ ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
        norm_num; linarith
  have hk_in : k ∈ (Finset.range (n + 1)).filter
      (fun j : ℕ => μ + (1 / 2) * Real.sqrt μ ≤ (j : ℝ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_ceil _⟩
  have hsingle : binPMF n p k ≤ binTailGe n p (μ + (1 / 2) * Real.sqrt μ) := by
    unfold binTailGe
    exact Finset.single_le_sum
      (fun j _ => binPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) j) hk_in
  by_cases hn2k : n < 2 * k
  · have hn55 : n ≤ 55 := by omega
    have hp55 : (1 / 55 : ℝ) ≤ p :=
      (one_div_le_one_div_of_le hn_pos (by exact_mod_cast hn55)).trans hp_lo
    have hch1 : (1 : ℝ) ≤ (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hk_le_n
    have hpk : (1 / 55 : ℝ) ^ 28 ≤ p ^ k :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le28).trans
        (pow_le_pow_left₀ (by norm_num) hp55 k)
    have h1pk : (1 / 2 : ℝ) ^ 55 ≤ (1 - p) ^ (n - k) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) (n - k))
    have hpmf_lb : (1 / 55 : ℝ) ^ 28 * (1 / 2 : ℝ) ^ 55 ≤ binPMF n p k := by
      unfold binPMF
      have h1 : (1 / 55 : ℝ) ^ 28 ≤ (Nat.choose n k : ℝ) * p ^ k := by nlinarith
      exact mul_le_mul h1 h1pk (by positivity) (by positivity)
    exact (min_le_left _ _).trans (hpmf_lb.trans hsingle)
  · have h2k : 2 * k ≤ n := by omega
    have hdesc : (1 / 2 : ℝ) ^ k ≤ (Nat.descFactorial n k : ℝ) * p ^ k := by
      have hprod : (Nat.descFactorial n k : ℝ) * p ^ k =
          ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) * p := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        congr 1
        clear hk_le28 hk_le_n hk_in hsingle hn2k h2k
        induction k with
        | zero => simp
        | succ k' ih =>
            rw [Finset.prod_range_succ, Nat.descFactorial_succ]
            push_cast; rw [ih]; ring
      rw [hprod]
      calc
        (1 / 2 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) * p := by
          have hterm : ∀ j < k, (1 / 2 : ℝ) ≤ ((n - j : ℕ) : ℝ) * p := by
            intro j hjk
            have hnj : (n : ℝ) / 2 ≤ ((n - j : ℕ) : ℝ) := by
              have : 2 * j ≤ n := by omega
              have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
              rw [hsub]
              have : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
              linarith
            have hmul := mul_le_mul_of_nonneg_right hnj (le_of_lt hp0)
            linarith [show (n : ℝ) / 2 * p = μ / 2 by simp only [μ]; ring]
          have haux : ∀ m : ℕ, m ≤ k →
              ∏ _j ∈ Finset.range m, (1 / 2 : ℝ) ≤
                ∏ j ∈ Finset.range m, ((n - j : ℕ) : ℝ) * p := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ r ihr =>
                intro hr
                rw [Finset.prod_range_succ, Finset.prod_range_succ]
                exact mul_le_mul (ihr (by omega)) (hterm r (by omega)) (by norm_num)
                  (Finset.prod_nonneg (fun j _ => by positivity))
          exact haux k (le_refl k)
    have hchoose_p : (1 / (Nat.factorial 28 : ℝ)) * (1 / 2 : ℝ) ^ 28 ≤
        (Nat.choose n k : ℝ) * p ^ k := by
      have hfact_eq : (Nat.descFactorial n k : ℝ) = (Nat.factorial k : ℝ) * (Nat.choose n k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
      have hfk_le : (Nat.factorial k : ℝ) ≤ (Nat.factorial 28 : ℝ) := by
        exact_mod_cast Nat.factorial_le hk_le28
      have hhalf28 : (1 / 2 : ℝ) ^ 28 ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le28
      have h1 : (1 / 2 : ℝ) ^ 28 ≤ (Nat.factorial k : ℝ) * ((Nat.choose n k : ℝ) * p ^ k) := by
        calc (1 / 2 : ℝ) ^ 28 ≤ (1 / 2 : ℝ) ^ k := hhalf28
          _ ≤ (Nat.descFactorial n k : ℝ) * p ^ k := hdesc
          _ = (Nat.factorial k : ℝ) * ((Nat.choose n k : ℝ) * p ^ k) := by rw [hfact_eq]; ring
      have h2 : (1 / 2 : ℝ) ^ 28 ≤ (Nat.factorial 28 : ℝ) * ((Nat.choose n k : ℝ) * p ^ k) :=
        h1.trans (mul_le_mul_of_nonneg_right hfk_le (by positivity))
      have hf28_pos : (0 : ℝ) < (Nat.factorial 28 : ℝ) := by exact_mod_cast Nat.factorial_pos 28
      rw [one_div_mul_eq_div, div_le_iff₀ hf28_pos]; linarith
    have h1p_exp : Real.exp (-50) ≤ (1 - p) ^ (n - k) := by
      have h1 : Real.exp (-2 * p) ≤ 1 - p := exp_neg_two_mul_le_one_sub (le_of_lt hp0) hp_hi
      have h2 : Real.exp (-2 * μ) ≤ (1 - p) ^ n := by
        have := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 n
        rw [← Real.exp_nat_mul] at this
        have harg : (n : ℝ) * (-2 * p) = -2 * μ := by simp only [μ]; ring
        rwa [harg] at this
      have h3 : (1 - p) ^ n ≤ (1 - p) ^ (n - k) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n k)
      exact (Real.exp_le_exp.mpr (by linarith)).trans (h2.trans h3)
    have hpmf_lb : (1 / (Nat.factorial 28 : ℝ)) * (1 / 2 : ℝ) ^ 28 * Real.exp (-50) ≤
        binPMF n p k := by
      unfold binPMF
      exact mul_le_mul hchoose_p h1p_exp (le_of_lt (Real.exp_pos _)) (by positivity)
    exact (min_le_right _ _).trans (hpmf_lb.trans hsingle)

/-- **Self-Contained Elementary Binomial Anticoncentration:**
For every `n ≥ 2` and `p ∈ [1/n, 1/2]`,
`binAnticoncConst ≤ Pr[Bin(n, p) ≥ p * n + (1 / 2) * √(p * n)]`. -/
theorem binomial_anticonc_elementary {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp_lo : (1 : ℝ) / (n : ℝ) ≤ p) (hp_hi : p ≤ 1 / 2) :
    binAnticoncConst ≤ binTailGe n p (p * (n : ℝ) + (1 / 2) * Real.sqrt (p * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos one_pos hn_pos) hp_lo
  by_cases hμ25 : 25 ≤ p * (n : ℝ)
  · exact (min_le_left _ _).trans (binomial_anticonc_large_mu hp0 hp_hi hμ25)
  · push Not at hμ25
    exact (min_le_right _ _).trans (binomial_anticonc_small_mu hn hp_lo hp_hi hμ25)

/-! ## Section 2: Decision-Tree Size (`Prop. 13`, `Thm. 2`) & Parity Correlation (`Thm. 14(2)`) -/

/-- Splitting `dtSize f` along a fixed set of coordinates `D = Sᶜ`:
`dtSize f ≤ ∑_{ρ : stars ρ = S} dtSize (restrictBool f ρ)`. -/
theorem dtSize_le_sum_restrict_stars {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    dtSize f ≤ ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
      dtSize (restrictBool f ρ) := by
  classical
  suffices hgen : ∀ (m : ℕ) (D : Finset (Fin n)) (g : (Fin n → Bool) → Bool), D.card = m →
      dtSize g ≤ ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D),
        dtSize (restrictBool g ρ) by
    have hdom : ∀ ρ : Restriction n, stars ρ = S ↔ restrDom ρ = Sᶜ := by
      intro ρ
      constructor
      · intro h; ext i; simp [restrDom, ← h, stars]
      · intro h; ext i
        have hi := Finset.ext_iff.mp h i
        simp only [restrDom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hi
        simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
    have hfilt : Finset.univ.filter (fun ρ : Restriction n => stars ρ = S) =
        Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = Sᶜ) := by
      ext ρ; simp [hdom]
    rw [hfilt]
    exact hgen Sᶜ.card Sᶜ f rfl
  intro m
  induction m with
  | zero =>
      intro D g hcard
      have hD : D = ∅ := Finset.card_eq_zero.mp hcard
      subst hD
      let ρ0 : Restriction n := fun _ => none
      have hρ0 : ρ0 ∈ Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = ∅) := by
        simp [restrDom, ρ0]
      have heq : restrictBool g ρ0 = g := by funext x; rfl
      calc
        dtSize g = dtSize (restrictBool g ρ0) := by rw [heq]
        _ ≤ ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = ∅),
              dtSize (restrictBool g ρ) :=
              Finset.single_le_sum (f := fun ρ => dtSize (restrictBool g ρ))
                (fun _ _ => Nat.zero_le _) hρ0
  | succ m ih =>
      intro D g hcard
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      let D' := D.erase v
      have hD'card : D'.card = m := by
        dsimp only [D']
        have := Finset.card_erase_add_one hv; omega
      have h0 := ih D' (fixCoord g v false) hD'card
      have h1 := ih D' (fixCoord g v true) hD'card
      obtain ⟨T0, _, hT0ev, hT0s⟩ := exists_dtree_of_dtSize (fixCoord g v false)
      obtain ⟨T1, _, hT1ev, hT1s⟩ := exists_dtree_of_dtSize (fixCoord g v true)
      have hbr_ev : (DTree.branch v T0 T1).eval = g := by
        funext x
        simp only [DTree.eval, hT0ev, hT1ev, fixCoord]
        cases hxv : x v <;> simp
        · congr 1; funext i; by_cases hi : i = v
          · subst hi; simp [hxv]
          · simp [hi]
        · congr 1; funext i; by_cases hi : i = v
          · subst hi; simp [hxv]
          · simp [hi]
      have hdt_le : dtSize g ≤ dtSize (fixCoord g v false) + dtSize (fixCoord g v true) := by
        calc dtSize g ≤ dtreeLeafCount (DTree.branch v T0 T1) := dtSize_le_of_eval hbr_ev
          _ = dtreeLeafCount T0 + dtreeLeafCount T1 := rfl
          _ ≤ dtSize (fixCoord g v false) + dtSize (fixCoord g v true) := Nat.add_le_add hT0s hT1s
      have hpart :
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D),
              dtSize (restrictBool g ρ) =
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D'),
                dtSize (restrictBool (fixCoord g v false) ρ)) +
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D'),
                dtSize (restrictBool (fixCoord g v true) ρ)) := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D))
          (fun ρ : Restriction n => ρ v = some false)
          (fun ρ => dtSize (restrictBool g ρ))).symm
        rw [hsplit]
        have hbranch : ∀ b : Bool,
            ∑ ρ ∈ (Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D)).filter
                (fun ρ => ρ v = some b), dtSize (restrictBool g ρ) =
              ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D'),
                dtSize (restrictBool (fixCoord g v b) ρ) := by
          intro b
          refine Finset.sum_bij (fun ρ _ => Function.update ρ v none) ?_ ?_ ?_ ?_
          · intro ρ hρ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
            ext i
            simp only [restrDom, Finset.mem_filter, Finset.mem_univ, true_and, D', Finset.mem_erase]
            by_cases hi : i = v
            · subst hi; simp
            · rw [Function.update_of_ne hi, ← hρ.1]; simp [restrDom, hi]
          · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ₁ hρ₂
            funext i
            by_cases hi : i = v
            · subst hi; rw [hρ₁.2, hρ₂.2]
            · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
          · intro ρ' hρ'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
            have hρ'v : ρ' v = none := by
              by_contra hne
              have : v ∈ restrDom ρ' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hρ'] at this
              exact (Finset.notMem_erase v D) this
            refine ⟨Function.update ρ' v (some b), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
                and_true]
              ext i
              simp only [restrDom, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i = v
              · subst hi; simp [hv]
              · rw [Function.update_of_ne hi]
                have hiff := Finset.ext_iff.mp hρ' i
                simp only [restrDom, Finset.mem_filter, Finset.mem_univ, true_and, D',
                  Finset.mem_erase] at hiff
                exact ⟨fun h => (hiff.mp h).2, fun h => hiff.mpr ⟨hi, h⟩⟩
            · funext i; by_cases hi : i = v
              · subst hi; simp [hρ'v]
              · simp [hi]
          · intro ρ hρ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
            apply dtSize_congr; intro x
            unfold restrictBool fixCoord
            congr 1; funext i; by_cases hi : i = v
            · subst hi; simp [completeAssign, hρ.2]
            · simp [completeAssign, hi]
        have htrue_filt :
            (Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D)).filter
                (fun ρ => ¬ ρ v = some false) =
              (Finset.univ.filter (fun ρ : Restriction n => restrDom ρ = D)).filter
                (fun ρ => ρ v = some true) := by
          ext ρ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hD, hnf⟩
            have hne : ρ v ≠ none := by
              have : v ∈ restrDom ρ := hD.symm ▸ hv
              exact (Finset.mem_filter.mp this).2
            cases hρv : ρ v with
            | none => exact absurd hρv hne
            | some b =>
                cases b with
                | false => exact absurd hρv hnf
                | true => exact ⟨hD, rfl⟩
          · rintro ⟨hD, ht⟩
            exact ⟨hD, by rw [ht]; decide⟩
        rw [htrue_filt, hbranch false, hbranch true]
      omega

/-- **Proposition 13 (Rossman 2019, Repaired):**
If `f : (Fin n → Bool) → Bool` is `1 / (2 * ε)`-critical (`0 < ε ≤ 1/2`) and `2 ≤ ε * n`, then
`dtSize f ≤ (4 / binAnticoncConst) * (ε * n) * 2^{n - ε * n - (1 / 2) * √(ε * n - 1)}`. -/
theorem rossman19_prop13_dtSize_bound {n : ℕ} {f : (Fin n → Bool) → Bool} {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 2) (hεn : 2 ≤ ε * (n : ℝ))
    (hcrit : IsCritical f (1 / (2 * ε))) :
    (dtSize f : ℝ) ≤
      (4 / binAnticoncConst) * (ε * (n : ℝ)) *
        (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < (n : ℝ) + 1 := by nlinarith
    have : 2 < n + 1 := by exact_mod_cast this
    omega
  let p : ℝ := ε - 1 / (n : ℝ)
  have hp_lo : 1 / (n : ℝ) ≤ p := by
    simp only [p]
    have h1 : 2 / (n : ℝ) ≤ ε := (div_le_iff₀ hn_pos).mpr hεn
    have h2 : 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
    linarith
  have hp_hi : p ≤ 1 / 2 := by
    simp only [p]
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos one_pos hn_pos) hp_lo
  have hp1 : p ≤ 1 := by linarith
  have hpn : p * (n : ℝ) = ε * (n : ℝ) - 1 := by
    simp only [p]; field_simp [ne_of_gt hn_pos]
  have hexp_le : restrictExpect p (fun ρ => (dtSize (restrictBool f ρ) : ℝ)) ≤ ε * (n : ℝ) := by
    have h1 : restrictExpect p (fun ρ => (dtSize (restrictBool f ρ) : ℝ)) ≤
        restrictExpect p (fun ρ => (2 : ℝ) ^ dtDepth (restrictBool f ρ)) := by
      unfold restrictExpect
      apply Finset.sum_le_sum; intro ρ _
      apply mul_le_mul_of_nonneg_left _ (restrictPMF_nonneg (le_of_lt hp0) hp1 ρ)
      show (dtSize (restrictBool f ρ) : ℝ) ≤ (2 : ℝ) ^ dtDepth (restrictBool f ρ)
      exact_mod_cast dtSize_le_two_pow_dtDepth (restrictBool f ρ)
    have h2 : restrictExpect p (fun ρ => (2 : ℝ) ^ dtDepth (restrictBool f ρ)) ≤
        ∑ t ∈ Finset.range (n + 1), (2 : ℝ) ^ t *
          restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) := by
      classical
      have hrew :
          ∑ t ∈ Finset.range (n + 1), (2 : ℝ) ^ t *
              restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) =
            ∑ t ∈ Finset.range (n + 1), ∑ ρ : Restriction n,
              if t ≤ dtDepth (restrictBool f ρ) then (2 : ℝ) ^ t * restrictPMF p ρ else 0 := by
        apply Finset.sum_congr rfl; intro t _
        unfold restrictProb
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ρ _
        by_cases h : t ≤ dtDepth (restrictBool f ρ) <;> simp [h]
      rw [hrew, Finset.sum_comm]
      unfold restrictExpect
      apply Finset.sum_le_sum; intro ρ _
      have hmem : dtDepth (restrictBool f ρ) ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (dtDepth_le_n _))
      have hsingle := Finset.single_le_sum
        (f := fun t => if t ≤ dtDepth (restrictBool f ρ) then (2 : ℝ) ^ t * restrictPMF p ρ else 0)
        (fun t _ => by
          split_ifs
          · exact mul_nonneg (by positivity) (restrictPMF_nonneg (le_of_lt hp0) hp1 ρ)
          · exact le_refl 0) hmem
      simpa [mul_comm] using hsingle
    have hr : 2 * (p * (1 / (2 * ε))) = 1 - 1 / (ε * (n : ℝ)) := by
      simp only [p]; field_simp [ne_of_gt hε0, ne_of_gt hn_pos]
    have h3 : ∑ t ∈ Finset.range (n + 1), (2 : ℝ) ^ t *
          restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) ≤ ε * (n : ℝ) := by
      calc
        ∑ t ∈ Finset.range (n + 1), (2 : ℝ) ^ t *
            restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ))
            ≤ ∑ t ∈ Finset.range (n + 1), (2 : ℝ) ^ t * (p * (1 / (2 * ε))) ^ t := by
              apply Finset.sum_le_sum; intro t _
              exact mul_le_mul_of_nonneg_left (hcrit.2 p (le_of_lt hp0) hp1 t) (by positivity)
        _ = ∑ t ∈ Finset.range (n + 1), (1 - 1 / (ε * (n : ℝ))) ^ t := by
              apply Finset.sum_congr rfl; intro t _
              rw [← mul_pow, hr]
        _ ≤ ε * (n : ℝ) := by
              have hgeom := geom_sum_mul_neg (1 - 1 / (ε * (n : ℝ))) (n + 1)
              have h1sub : 1 - (1 - 1 / (ε * (n : ℝ))) = 1 / (ε * (n : ℝ)) := by ring
              rw [h1sub] at hgeom
              have hpow_nn : 0 ≤ (1 - 1 / (ε * (n : ℝ))) ^ (n + 1) := by
                apply pow_nonneg
                have : 1 / (ε * (n : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                linarith
              have hle : (∑ t ∈ Finset.range (n + 1), (1 - 1 / (ε * (n : ℝ))) ^ t) *
                  (1 / (ε * (n : ℝ))) ≤ 1 := by linarith
              rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < ε * (n : ℝ))] at hle
              linarith
    exact h1.trans (h2.trans h3)
  let τ : ℝ := p * (n : ℝ) + (1 / 2) * Real.sqrt (p * (n : ℝ))
  have hanti_r : binAnticoncConst ≤
      restrictProb p (fun ρ : Restriction n => τ ≤ ((stars ρ).card : ℝ)) := by
    rw [restrictProb_stars_ge n p τ]
    exact binomial_anticonc_elementary hn2 hp_lo hp_hi
  have hdirect :
      (dtSize f : ℝ) * binAnticoncConst ≤
        (2 : ℝ) ^ ((n : ℝ) - τ) * restrictExpect p (fun ρ => (dtSize (restrictBool f ρ) : ℝ)) := by
    have hstep1 :
        (dtSize f : ℝ) * restrictProb p (fun ρ : Restriction n => τ ≤ ((stars ρ).card : ℝ)) ≤
          (2 : ℝ) ^ ((n : ℝ) - τ) * restrictExpect p (fun ρ => (dtSize (restrictBool f ρ) : ℝ)) := by
      have hfib_pmf : ∀ (S : Finset (Fin n)) (ρ : Restriction n), stars ρ = S →
          restrictPMF p ρ = p ^ S.card * ((1 - p) / 2) ^ (n - S.card) := by
        intro S ρ hS
        unfold restrictPMF
        have hrew : ∀ i : Fin n, coordPMF p (ρ i) = if i ∈ S then p else (1 - p) / 2 := by
          intro i
          by_cases hi : i ∈ S
          · rw [ite_eq_left hi]
            have hi' : i ∈ stars ρ := hS.symm ▸ hi
            have hnone : ρ i = none := (Finset.mem_filter.mp hi').2
            simp [hnone, coordPMF]
          · rw [ite_eq_right hi]
            have hne : ρ i ≠ none := by
              intro hnone; exact hi (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
            simp [hb, coordPMF]
        simp_rw [hrew]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have h1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
          congr 1; ext i; simp
        have h2 : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
          have : Finset.univ.filter (fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
          rw [this, Finset.card_compl, Fintype.card_fin]
        rw [h1, h2]
      have hfib_sum : ∀ S : Finset (Fin n), τ ≤ (S.card : ℝ) →
          (dtSize f : ℝ) * (p ^ S.card * (1 - p) ^ (n - S.card)) ≤
            (2 : ℝ) ^ ((n : ℝ) - τ) *
              ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                restrictPMF p ρ * (dtSize (restrictBool f ρ) : ℝ) := by
        intro S hSτ
        have hsum_eq :
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                restrictPMF p ρ * (dtSize (restrictBool f ρ) : ℝ) =
              p ^ S.card * ((1 - p) / 2) ^ (n - S.card) *
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                  (dtSize (restrictBool f ρ) : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ρ hρ
          rw [hfib_pmf S ρ (Finset.mem_filter.mp hρ).2]
        rw [hsum_eq]
        have hdt_r : (dtSize f : ℝ) ≤
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
              (dtSize (restrictBool f ρ) : ℝ) := by
          exact_mod_cast dtSize_le_sum_restrict_stars f S
        have h2pow : (2 : ℝ) ^ (n - S.card) ≤ (2 : ℝ) ^ ((n : ℝ) - τ) := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hSn : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
          rw [Nat.cast_sub hSn]; linarith
        have hdiv : ((1 - p) / 2) ^ (n - S.card) = (1 - p) ^ (n - S.card) / (2 : ℝ) ^ (n - S.card) :=
          div_pow _ _ _
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - S.card) := by positivity
        have hfac : (1 - p) ^ (n - S.card) ≤
            (2 : ℝ) ^ ((n : ℝ) - τ) * ((1 - p) / 2) ^ (n - S.card) := by
          rw [hdiv, ← mul_div_assoc, le_div_iff₀ h2pos, mul_comm ((1 - p) ^ (n - S.card))]
          have h1p0 : 0 ≤ 1 - p := by linarith
          exact mul_le_mul_of_nonneg_right h2pow (pow_nonneg h1p0 _)
        calc
          (dtSize f : ℝ) * (p ^ S.card * (1 - p) ^ (n - S.card))
              ≤ (dtSize f : ℝ) *
                  (p ^ S.card * ((2 : ℝ) ^ ((n : ℝ) - τ) * ((1 - p) / 2) ^ (n - S.card))) := by
                apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                exact mul_le_mul_of_nonneg_left hfac (pow_nonneg (le_of_lt hp0) _)
          _ = (2 : ℝ) ^ ((n : ℝ) - τ) *
                (p ^ S.card * ((1 - p) / 2) ^ (n - S.card)) * (dtSize f : ℝ) := by ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) - τ) * (p ^ S.card * ((1 - p) / 2) ^ (n - S.card)) *
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                  (dtSize (restrictBool f ρ) : ℝ) := by
                apply mul_le_mul_of_nonneg_left hdt_r
                have : 0 ≤ (2 : ℝ) ^ ((n : ℝ) - τ) := Real.rpow_nonneg (by norm_num) _
                have : 0 ≤ (1 - p) / 2 := by linarith
                positivity
          _ = (2 : ℝ) ^ ((n : ℝ) - τ) *
                (p ^ S.card * ((1 - p) / 2) ^ (n - S.card) *
                  ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                    (dtSize (restrictBool f ρ) : ℝ)) := by ring
      have hprob_S :
          restrictProb p (fun ρ : Restriction n => τ ≤ ((stars ρ).card : ℝ)) =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => τ ≤ (S.card : ℝ)),
              p ^ S.card * (1 - p) ^ (n - S.card) := by
        rw [restrictProb_stars_ge]
        unfold binTailGe
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => τ ≤ (S.card : ℝ)))
          (t := (Finset.range (n + 1)).filter (fun k : ℕ => τ ≤ (k : ℝ)))
          (g := fun S : Finset (Fin n) => S.card)
          (f := fun S => p ^ S.card * (1 - p) ^ (n - S.card))
          (fun S hS => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hS ⊢
            exact ⟨Nat.lt_succ_of_le ((Finset.card_le_univ S).trans (by simp)), hS⟩)
        rw [← hfib]
        apply Finset.sum_congr rfl; intro k hk
        have hSk : (Finset.univ.filter (fun S : Finset (Fin n) => τ ≤ (S.card : ℝ))).filter
            (fun S => S.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (Finset.mem_filter.mp hk).2, h⟩⟩
        rw [hSk]
        have hconst :
            ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
                p ^ S.card * (1 - p) ^ (n - S.card) =
              ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
                p ^ k * (1 - p) ^ (n - k) :=
          Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])
        rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        unfold binPMF; ring
      rw [hprob_S, Finset.mul_sum]
      calc
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => τ ≤ (S.card : ℝ)),
            (dtSize f : ℝ) * (p ^ S.card * (1 - p) ^ (n - S.card))
            ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => τ ≤ (S.card : ℝ)),
                (2 : ℝ) ^ ((n : ℝ) - τ) *
                  ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                    restrictPMF p ρ * (dtSize (restrictBool f ρ) : ℝ) :=
              Finset.sum_le_sum (fun S hS => hfib_sum S (Finset.mem_filter.mp hS).2)
        _ = (2 : ℝ) ^ ((n : ℝ) - τ) *
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => τ ≤ (S.card : ℝ)),
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                  restrictPMF p ρ * (dtSize (restrictBool f ρ) : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) - τ) *
              ∑ S : Finset (Fin n),
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S),
                  restrictPMF p ρ * (dtSize (restrictBool f ρ) : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
              apply Finset.sum_le_univ_sum_of_nonneg
              intro S
              exact Finset.sum_nonneg (fun ρ _ =>
                mul_nonneg (restrictPMF_nonneg (le_of_lt hp0) hp1 ρ) (Nat.cast_nonneg _))
        _ = (2 : ℝ) ^ ((n : ℝ) - τ) *
              restrictExpect p (fun ρ => (dtSize (restrictBool f ρ) : ℝ)) := by
              congr 1
              exact Finset.sum_fiberwise Finset.univ (fun ρ : Restriction n => stars ρ)
                (fun ρ => restrictPMF p ρ * (dtSize (restrictBool f ρ) : ℝ))
    exact (mul_le_mul_of_nonneg_left hanti_r (Nat.cast_nonneg _)).trans hstep1
  have hc_pos := binAnticoncConst_pos
  have h1 : (dtSize f : ℝ) ≤ (1 / binAnticoncConst) * (ε * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - τ) := by
    have h2 : (dtSize f : ℝ) * binAnticoncConst ≤ (2 : ℝ) ^ ((n : ℝ) - τ) * (ε * (n : ℝ)) :=
      hdirect.trans (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (by norm_num) _))
    rw [show (1 / binAnticoncConst) * (ε * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - τ) =
      ((2 : ℝ) ^ ((n : ℝ) - τ) * (ε * (n : ℝ))) / binAnticoncConst by ring, le_div_iff₀ hc_pos]
    exact h2
  have hexp_eq : (n : ℝ) - τ =
      ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1)) + 1 := by
    simp only [τ, hpn]; ring
  rw [hexp_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at h1
  have h4 : (2 / binAnticoncConst) ≤ 4 / binAnticoncConst :=
    div_le_div_of_nonneg_right (by norm_num) (le_of_lt hc_pos)
  have hnn : 0 ≤ (ε * (n : ℝ)) *
      (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1)) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have h1' : (dtSize f : ℝ) ≤ (2 / binAnticoncConst) * ((ε * (n : ℝ)) *
      (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1))) := by
    have hring : (1 / binAnticoncConst) * (ε * (n : ℝ)) *
        ((2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1)) * 2) =
        (2 / binAnticoncConst) * ((ε * (n : ℝ)) *
        (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1))) := by ring
    linarith
  calc
    (dtSize f : ℝ) ≤ (2 / binAnticoncConst) * ((ε * (n : ℝ)) *
        (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1))) := h1'
    _ ≤ (4 / binAnticoncConst) * ((ε * (n : ℝ)) *
        (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1))) :=
      mul_le_mul_of_nonneg_right h4 hnn
    _ = (4 / binAnticoncConst) * (ε * (n : ℝ)) *
        (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1)) := by ring

/-- Universal constant for Theorem 2 / Theorem 14(1): `dtSize f ≤ C * 2^{(1 - 1/(2λ)) n}`. -/
noncomputable def dtSizeUniversalConst : ℝ :=
  max 4 ((4 / binAnticoncConst) * 64)

/-- `dtSizeUniversalConst` is strictly positive. -/
theorem dtSizeUniversalConst_pos : 0 < dtSizeUniversalConst :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- **Theorem 2 & Theorem 14(1) (Rossman 2019):**
If `f : (Fin n → Bool) → Bool` is `lam`-critical (`1 ≤ lam`), then
`dtSize f ≤ dtSizeUniversalConst * 2 ^ ((1 - 1 / (2 * lam)) * n)`. -/
theorem rossman19_theorem2_dtSize_bound {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hf : IsCritical f lam) :
    (dtSize f : ℝ) ≤ dtSizeUniversalConst * (2 : ℝ) ^ ((1 - 1 / (2 * lam)) * (n : ℝ)) := by
  have hlam : 1 ≤ lam := hf.1
  let ε : ℝ := 1 / (2 * lam)
  have hε0 : 0 < ε := by positivity
  have hε_hi : ε ≤ 1 / 2 := by
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexp_eq : (1 - 1 / (2 * lam)) * (n : ℝ) = (n : ℝ) - ε * (n : ℝ) := by
    simp only [ε]; ring
  rw [hexp_eq]
  by_cases hεn : 2 ≤ ε * (n : ℝ)
  · have hcrit' : IsCritical f (1 / (2 * ε)) := by
      have heq : 1 / (2 * ε) = lam := by
        simp only [ε]; field_simp [ne_of_gt (by linarith : 0 < lam)]
      rwa [heq]
    have hp13 := rossman19_prop13_dtSize_bound hε0 hε_hi hεn hcrit'
    have h64 : (ε * (n : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * Real.sqrt (ε * (n : ℝ) - 1)) ≤ 64 := by
      let u : ℝ := Real.sqrt (ε * (n : ℝ) - 1)
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have husq : u ^ 2 = ε * (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have harg : (1 / 4 : ℝ) * u ≤ (1 / 2 : ℝ) * u * Real.log 2 := by nlinarith
      have hexp2 : (1 / 2 : ℝ) * ((1 / 4 : ℝ) * u) ^ 2 ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * u) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : (1 / 2 : ℝ) * ((1 / 4 : ℝ) * u) ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * u) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * u) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          nlinarith
        exact h1.trans (Real.exp_le_exp.mpr (by linarith))
      have hdiv_le : ε * (n : ℝ) ≤ 64 * (2 : ℝ) ^ ((1 / 2 : ℝ) * u) := by
        have : ε * (n : ℝ) ≤ 2 * u ^ 2 := by linarith
        nlinarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) * u) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [neg_mul, Real.rpow_neg (by norm_num), mul_inv_le_iff₀ hpow_pos]
      exact hdiv_le
    have hsplit : (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ) - (1 / 2) * Real.sqrt (ε * (n : ℝ) - 1)) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * Real.sqrt (ε * (n : ℝ) - 1)) *
          (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hsplit] at hp13
    have hc_pos := binAnticoncConst_pos
    calc
      (dtSize f : ℝ)
          ≤ (4 / binAnticoncConst) *
              ((ε * (n : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * Real.sqrt (ε * (n : ℝ) - 1))) *
              (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ)) := by linarith
      _ ≤ (4 / binAnticoncConst) * 64 * (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
            exact mul_le_mul_of_nonneg_left h64 (by positivity)
      _ ≤ dtSizeUniversalConst * (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
  · push Not at hεn
    have h1 : (dtSize f : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast dtSize_le_two_pow_n f
    have h2 : (2 : ℝ) ^ (n : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) - ε * (n : ℝ)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by norm_num) _))

/-- Agreement probability `Pr_x[f x = g x]` between two Boolean functions. -/
noncomputable def agreeProb {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool => f x = g x)).card : ℝ)

/-- Helper: every `dtreeNoDupPath` decision tree `T` satisfies
`|∑_{x extends ρ} boolSign (T.eval x) * χ_{univ}(x)| ≤ dtreeLeafCount (T.restrict ρ)`. -/
private theorem abs_sum_pm1_mul_parityChar_le_leafCount {n : ℕ} :
    ∀ (m : ℕ) (ρ : Restriction n) (T : DTree n),
      (stars ρ).card = m → dtreeNoDupPath T →
        |∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i, ρ i ≠ none → ρ i = some (x i)),
            pm1 T.eval x * fourierChar Finset.univ x| ≤ (dtreeLeafCount (T.restrict ρ) : ℝ)
  | 0, ρ, T, hcard, _ => by
      have hnone : ∀ i : Fin n, ρ i ≠ none := by
        intro i h; have := Finset.card_eq_zero.mp hcard
        exact Finset.notMem_empty i (this ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      let x0 : Fin n → Bool := fun i => (ρ i).getD false
      have hfilt : Finset.univ.filter (fun x : Fin n → Bool =>
          ∀ i, ρ i ≠ none → ρ i = some (x i)) = {x0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx; funext i
          have := hx i (hnone i); simp [x0, this]
        · rintro rfl i hi
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
          simp [x0, hb]
      rw [hfilt, Finset.sum_singleton, abs_mul]
      have h1 : |pm1 T.eval x0| = 1 := by
        unfold pm1 boolSign; cases T.eval x0 <;> norm_num
      have h2 : |fourierChar Finset.univ x0| = 1 := by
        unfold fourierChar; rw [Finset.abs_prod]
        exact Finset.prod_eq_one (fun i _ => by unfold boolSign; cases x0 i <;> norm_num)
      rw [h1, h2, mul_one]
      exact_mod_cast one_le_dtreeLeafCount (T.restrict ρ)
  | m + 1, ρ, T, hcard, hnd => by
      cases hTr : T.restrict ρ with
      | leaf b =>
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (stars ρ).card)
          have hρv : ρ v = none := (Finset.mem_filter.mp hv).2
          have hev_const : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
              ∀ i, ρ i ≠ none → ρ i = some (x i)), T.eval x = b := by
            intro x hx
            have hcomp : completeAssign ρ x = x := by
              funext i
              cases hρi : ρ i with
              | none => simp [completeAssign, hρi]
              | some c =>
                  have := (Finset.mem_filter.mp hx).2 i (by simp [hρi])
                  rw [hρi] at this; injection this with hcx
                  simp [completeAssign, hρi, hcx]
            have h1 := DTree.eval_restrict ρ x T
            rw [hcomp, hTr] at h1; exact h1.symm
          have hzero :
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  ∀ i, ρ i ≠ none → ρ i = some (x i)),
                pm1 T.eval x * fourierChar Finset.univ x = 0 := by
            have hneg :
                ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                    ∀ i, ρ i ≠ none → ρ i = some (x i)),
                  pm1 T.eval x * fourierChar Finset.univ x =
                -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                    ∀ i, ρ i ≠ none → ρ i = some (x i)),
                  pm1 T.eval x * fourierChar Finset.univ x) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_bij (fun x _ => flipBit x v) ?_ ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                intro i hi
                have hiv : i ≠ v := fun h => hi (h ▸ hρv)
                rw [flipBit_ne x hiv]; exact hx i hi
              · intro x₁ _ x₂ _ heq
                have := congrArg (fun y => flipBit y v) heq; simpa using this
              · intro y hy
                refine ⟨flipBit y v, ?_, flipBit_invol y v⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                intro i hi
                have hiv : i ≠ v := fun h => hi (h ▸ hρv)
                rw [flipBit_ne y hiv]; exact hy i hi
              · intro x hx
                have hfx : flipBit x v ∈ Finset.univ.filter (fun y : Fin n → Bool =>
                    ∀ i, ρ i ≠ none → ρ i = some (y i)) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  intro i hi; rw [flipBit_ne x (fun h => hi (by subst h; exact hρv))]; exact hx i hi
                rw [pm1, pm1, hev_const x hx, hev_const (flipBit x v) hfx, fourierChar_flipBit,
                  ite_eq_left (Finset.mem_univ v)]; ring
            linarith
          rw [hzero, abs_zero]
          exact Nat.cast_nonneg _
      | branch v lo' hi' =>
          have hv_star : ρ v = none :=
            (dtreeVars_restrict_subset ρ T v (by rw [hTr]; simp [dtreeVars])).2
          let ρ0 : Restriction n := Function.update ρ v (some false)
          let ρ1 : Restriction n := Function.update ρ v (some true)
          have hcard_upd : ∀ b : Bool, (stars (Function.update ρ v (some b))).card = m := by
            intro b
            have heq : stars (Function.update ρ v (some b)) = (stars ρ).erase v := by
              ext i; by_cases hi : i = v
              · subst hi; simp [stars]
              · simp [stars, hi]
            rw [heq]
            have hvm : v ∈ stars ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_star⟩
            have := Finset.card_erase_add_one hvm; omega
          have hpart :
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  ∀ i, ρ i ≠ none → ρ i = some (x i)),
                pm1 T.eval x * fourierChar Finset.univ x =
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  ∀ i, ρ0 i ≠ none → ρ0 i = some (x i)),
                pm1 T.eval x * fourierChar Finset.univ x) +
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  ∀ i, ρ1 i ≠ none → ρ1 i = some (x i)),
                pm1 T.eval x * fourierChar Finset.univ x) := by
            have hs := (Finset.sum_filter_add_sum_filter_not
              (Finset.univ.filter (fun x : Fin n → Bool => ∀ i, ρ i ≠ none → ρ i = some (x i)))
              (fun x : Fin n → Bool => x v = false)
              (fun x => pm1 T.eval x * fourierChar Finset.univ x)).symm
            rw [hs]
            congr 1
            · apply Finset.sum_congr _ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hx, hxv⟩ i hi
                by_cases hiv : i = v
                · subst hiv; simp [ρ0, hxv]
                · simp only [ρ0, Function.update_of_ne hiv] at hi ⊢; exact hx i hi
              · intro hx
                refine ⟨fun i hi => ?_, ?_⟩
                · have hiv : i ≠ v := fun h => hi (h ▸ hv_star)
                  have := hx i (by simp [ρ0, hiv, hi]); simpa [ρ0, hiv] using this
                · have := hx v (by simp [ρ0]); simp [ρ0] at this; exact this
            · apply Finset.sum_congr _ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hx, hxv⟩ i hi
                have hxvt : x v = true := by cases h : x v <;> simp_all
                by_cases hiv : i = v
                · subst hiv; simp [ρ1, hxvt]
                · simp only [ρ1, Function.update_of_ne hiv] at hi ⊢; exact hx i hi
              · intro hx
                refine ⟨fun i hi => ?_, ?_⟩
                · have hiv : i ≠ v := fun h => hi (h ▸ hv_star)
                  have := hx i (by simp [ρ1, hiv, hi]); simpa [ρ1, hiv] using this
                · have := hx v (by simp [ρ1]); simp [ρ1] at this; rw [this]; decide
          have ih0 := abs_sum_pm1_mul_parityChar_le_leafCount m ρ0 T (hcard_upd false) hnd
          have ih1 := abs_sum_pm1_mul_parityChar_le_leafCount m ρ1 T (hcard_upd true) hnd
          have hcomp_restrict : ∀ b : Bool,
              (T.restrict (Function.update ρ v (some b))) =
                (T.restrict ρ).restrict (fun i => if i = v then some b else none) := by
            intro b
            clear hTr ih0 ih1 hpart hcard_upd hcard hnd
            induction T with
            | leaf c => rfl
            | branch w l r ihl ihr =>
                simp only [DTree.restrict]
                by_cases hwv : w = v
                · subst hwv
                  simp only [Function.update_self, hv_star, DTree.restrict, ↓reduceIte]
                  cases b with
                  | false => exact ihl
                  | true => exact ihr
                · simp only [Function.update_of_ne hwv]
                  cases hρw : ρ w with
                  | none =>
                      simp only [DTree.restrict, ite_eq_right hwv]
                      rw [ihl, ihr]
                  | some c =>
                      cases c with
                      | false => exact ihl
                      | true => exact ihr
          have hlc0 : dtreeLeafCount (T.restrict ρ0) ≤ dtreeLeafCount lo' := by
            rw [hcomp_restrict false, hTr]
            simp only [DTree.restrict, ↓reduceIte]
            exact dtreeLeafCount_restrict_le _ lo'
          have hlc1 : dtreeLeafCount (T.restrict ρ1) ≤ dtreeLeafCount hi' := by
            rw [hcomp_restrict true, hTr]
            simp only [DTree.restrict, ↓reduceIte]
            exact dtreeLeafCount_restrict_le _ hi'
          rw [hpart]
          calc
            |(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  ∀ i, ρ0 i ≠ none → ρ0 i = some (x i)),
                pm1 T.eval x * fourierChar Finset.univ x) +
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                  ∀ i, ρ1 i ≠ none → ρ1 i = some (x i)),
                pm1 T.eval x * fourierChar Finset.univ x|
                ≤ |∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                    ∀ i, ρ0 i ≠ none → ρ0 i = some (x i)),
                  pm1 T.eval x * fourierChar Finset.univ x| +
                  |∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
                    ∀ i, ρ1 i ≠ none → ρ1 i = some (x i)),
                  pm1 T.eval x * fourierChar Finset.univ x| := abs_add_le _ _
            _ ≤ (dtreeLeafCount (T.restrict ρ0) : ℝ) + (dtreeLeafCount (T.restrict ρ1) : ℝ) :=
                  add_le_add ih0 ih1
            _ ≤ (dtreeLeafCount lo' : ℝ) + (dtreeLeafCount hi' : ℝ) :=
                  add_le_add (Nat.cast_le.mpr hlc0) (Nat.cast_le.mpr hlc1)
            _ = (dtreeLeafCount (DTree.branch v lo' hi') : ℝ) := by
                  simp [dtreeLeafCount]

/-- Top Fourier coefficient vs. decision-tree size: `|f̂([n])| ≤ DTsize(f) / 2^n`. -/
theorem abs_fourierCoeff_univ_le_dtSize {n : ℕ} (f : (Fin n → Bool) → Bool) :
    |fourierCoeff (pm1 f) Finset.univ| ≤ (dtSize f : ℝ) / (2 : ℝ) ^ n := by
  obtain ⟨T, hnd, hev, hlc⟩ := exists_dtree_of_dtSize f
  let ρ0 : Restriction n := fun _ => none
  have hcards : (stars ρ0).card = n := by
    have : stars ρ0 = Finset.univ := by ext i; simp [stars, ρ0]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have h1 := abs_sum_pm1_mul_parityChar_le_leafCount n ρ0 T hcards hnd
  have hfilt : Finset.univ.filter (fun x : Fin n → Bool =>
      ∀ i, ρ0 i ≠ none → ρ0 i = some (x i)) = Finset.univ := by ext x; simp [ρ0]
  have hTρ0 : T.restrict ρ0 = T := by
    clear h1 hev hlc hnd hcards hfilt
    induction T with
    | leaf _ => rfl
    | branch v lo hi ih1 ih2 => simp [DTree.restrict, ρ0, ih1, ih2]
  rw [hfilt, hTρ0, hev] at h1
  unfold fourierCoeff
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n), inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (h1.trans (Nat.cast_le.mpr hlc)) (by positivity)

/-- **Theorem 14(2) (Rossman 2019, Parity Correlation):**
If `f : (Fin n → Bool) → Bool` is `lam`-critical (`1 ≤ lam`), then `f` agrees with `PARITY_n` on
at most `1 / 2 + (dtSizeUniversalConst / 2) * 2 ^ (-(n / (2 * lam)))` fraction of inputs. -/
theorem rossman19_theorem14_parity_correlation {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hf : IsCritical f lam) :
    agreeProb f (@parityVec n) ≤
      1 / 2 + (dtSizeUniversalConst / 2) * (2 : ℝ) ^ (-((n : ℝ) / (2 * lam))) := by
  have hparity_sign : ∀ x : Fin n → Bool, pm1 (@parityVec n) x = fourierChar Finset.univ x := by
    intro x
    unfold pm1 parityVec fourierChar boolSign
    have hprod : ∏ i : Fin n, (if x i = true then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hprod]
    by_cases hodd : (Finset.univ.filter (fun i : Fin n => x i = true)).card % 2 = 1
    · rw [decide_eq_true hodd, ite_eq_left rfl]
      have : Odd (Finset.univ.filter (fun i : Fin n => x i = true)).card := Nat.odd_iff.mpr hodd
      exact (Odd.neg_one_pow this).symm
    · rw [decide_eq_false hodd, ite_eq_right (by decide)]
      have : Even (Finset.univ.filter (fun i : Fin n => x i = true)).card :=
        Nat.even_iff.mpr (by omega)
      exact (Even.neg_one_pow this).symm
  have hagree : agreeProb f (@parityVec n) = (1 + fourierCoeff (pm1 f) Finset.univ) / 2 := by
    unfold agreeProb fourierCoeff
    have hterm : ∀ x : Fin n → Bool,
        (if f x = parityVec x then (1 : ℝ) else 0) =
          (1 + pm1 f x * fourierChar Finset.univ x) / 2 := by
      intro x
      rw [← hparity_sign x]
      unfold pm1 boolSign
      cases f x <;> cases parityVec x <;> norm_num
    rw [Finset.card_filter, Nat.cast_sum]
    have hcast : ∑ x : Fin n → Bool, ((if f x = parityVec x then 1 else 0 : ℕ) : ℝ) =
        ∑ x : Fin n → Bool, (1 + pm1 f x * fourierChar Finset.univ x) / 2 := by
      apply Finset.sum_congr rfl; intro x _
      rw [← hterm x]; split_ifs <;> simp
    rw [hcast, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_boolFun, nsmul_eq_mul, mul_one]
    have h2 : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    push_cast
    calc
      (2 : ℝ)⁻¹ ^ n * (((2 : ℝ) ^ n + ∑ x : Fin n → Bool, pm1 f x * fourierChar Finset.univ x) / 2)
          = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n +
              (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, pm1 f x * fourierChar Finset.univ x) / 2 := by ring
      _ = (1 + (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, pm1 f x * fourierChar Finset.univ x) / 2 := by
            rw [h2]
  rw [hagree]
  have hcoeff := (le_abs_self _).trans (abs_fourierCoeff_univ_le_dtSize f)
  have hdt := rossman19_theorem2_dtSize_bound hf
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : (dtSize f : ℝ) / (2 : ℝ) ^ n ≤
      dtSizeUniversalConst * (2 : ℝ) ^ (-((n : ℝ) / (2 * lam))) := by
    calc
      (dtSize f : ℝ) / (2 : ℝ) ^ n
          ≤ (dtSizeUniversalConst * (2 : ℝ) ^ ((1 - 1 / (2 * lam)) * (n : ℝ))) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hdt (le_of_lt h2n_pos)
      _ = dtSizeUniversalConst *
            ((2 : ℝ) ^ ((1 - 1 / (2 * lam)) * (n : ℝ)) / (2 : ℝ) ^ (n : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = dtSizeUniversalConst * (2 : ℝ) ^ (-((n : ℝ) / (2 * lam))) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
  linarith

/-! ## Section 3: Regular Formulas, Restriction Chains, and Canonical Trees (`Defs. 19–23`, `Lemmas 20 & 22`) -/


/-- Depth-0 leaf of a `RegFormula`: Boolean constant or literal. -/
inductive RegLeaf (n : ℕ) : Type
  | const (b : Bool) : RegLeaf n
  | lit (l : Lit n) : RegLeaf n
  deriving DecidableEq, Repr

/-- Depth-indexed Boolean formula `RegFormula n d` (`RegLeaf n` at depth `0`, unified `OR`/`AND`
gate pair `(isOr, children)` at depth `d + 1`). -/
def RegFormula (n : ℕ) : ℕ → Type
  | 0 => RegLeaf n
  | d + 1 => Bool × List (RegFormula n d)

/-- Constant depth-0 `RegFormula`. -/
abbrev RegFormula.const {n : ℕ} (b : Bool) : RegFormula n 0 := RegLeaf.const b

/-- Literal depth-0 `RegFormula`. -/
abbrev RegFormula.lit {n : ℕ} (l : Lit n) : RegFormula n 0 := RegLeaf.lit l

/-- Gate constructor at depth `d + 1` (`isOr = true` for `OR`, `false` for `AND`). -/
abbrev RegFormula.gate {n d : ℕ} (isOr : Bool) (children : List (RegFormula n d)) :
    RegFormula n (d + 1) := (isOr, children)

/-- Evaluate a `RegFormula n d` on Boolean assignment `x`. -/
def RegFormula.eval {n : ℕ} : {d : ℕ} → RegFormula n d → (Fin n → Bool) → Bool
  | 0, .const b, _ => b
  | 0, .lit l, x => l.eval x
  | _ + 1, (isOr, cs), x =>
      if isOr then cs.any (fun c => c.eval x) else cs.all (fun c => c.eval x)

/-- Variable support of a `RegFormula n d`. -/
def RegFormula.supp {n : ℕ} : {d : ℕ} → RegFormula n d → Finset (Fin n)
  | 0, .const _ => ∅
  | 0, .lit l => {l.var}
  | _ + 1, (_, cs) => cs.foldl (fun acc c => acc ∪ c.supp) ∅

/-- Syntactic restriction `F ↾ ρ` of a `RegFormula n d` (preserves depth, polarity, and fan-in). -/
def RegFormula.restrict {n : ℕ} (ρ : Restriction n) : {d : ℕ} → RegFormula n d → RegFormula n d
  | 0, .const b => .const b
  | 0, .lit l =>
      match ρ l.var with
      | none => .lit l
      | some b => .const (if l.pos then b else !b)
  | _ + 1, (isOr, cs) => (isOr, cs.map (RegFormula.restrict ρ))

/-- Regularity predicate: every gate at height `i + 1` (`i : Fin d`) has top fan-in `fanins i`. -/
def RegFormula.IsRegular {n : ℕ} : {d : ℕ} → RegFormula n d → (Fin d → ℕ) → Prop
  | 0, _, _ => True
  | d + 1, (_, cs), fanins =>
      cs.length = fanins (Fin.last d) ∧
        ∀ c ∈ cs, RegFormula.IsRegular c (Fin.init fanins)

/-- Top fan-in upper bound at height `d + 1` and all regular sizes `∏_{i=1}^{d} m_{i+1}`. -/
def regFaninSize {d : ℕ} (fanins : Fin (d + 1) → ℕ) : ℕ :=
  ∏ i : Fin d, fanins i.succ

/-- Single-variable restriction `{v ↦ b}`. -/
def singleRestr {n : ℕ} (v : Fin n) (b : Bool) : Restriction n :=
  Function.update emptyRestr v (some b)

/-- Syntactic restriction agrees semantically with `restrictBool`. -/
theorem RegFormula.eval_restrict {n : ℕ} (ρ : Restriction n) :
    ∀ {d : ℕ} (F : RegFormula n d) (x : Fin n → Bool),
      (F.restrict ρ).eval x = restrictBool F.eval ρ x
  | 0, .const _, _ => rfl
  | 0, .lit l, x => by
      simp only [RegFormula.restrict, restrictBool, RegFormula.eval]
      cases hρ : ρ l.var with
      | none => simp [RegFormula.eval, Lit.eval, completeAssign, hρ]
      | some b =>
          cases hp : l.pos <;> simp [RegFormula.eval, Lit.eval, completeAssign, hρ, hp]
  | d + 1, (isOr, cs), x => by
      simp only [RegFormula.restrict, RegFormula.eval, restrictBool]
      have hmap : ∀ (gs : List (RegFormula n d)),
          (gs.map (RegFormula.restrict ρ)).any (fun c => c.eval x) =
            gs.any (fun c => c.eval (completeAssign ρ x)) ∧
          (gs.map (RegFormula.restrict ρ)).all (fun c => c.eval x) =
            gs.all (fun c => c.eval (completeAssign ρ x)) := by
        intro gs
        induction gs with
        | nil => simp
        | cons g gs' ih =>
            simp only [List.map_cons, List.any_cons, List.all_cons, ih.1, ih.2]
            have hg := RegFormula.eval_restrict ρ g x
            simp only [restrictBool] at hg
            rw [hg]; exact ⟨rfl, rfl⟩
      cases isOr <;> simp [hmap cs]

/-- Iterated syntactic restriction composes via `refineRestr`. -/
theorem RegFormula.restrict_restrict {n : ℕ} (ρ δ : Restriction n) :
    ∀ {d : ℕ} (F : RegFormula n d),
      (F.restrict ρ).restrict δ = F.restrict (refineRestr ρ δ)
  | 0, .const _ => rfl
  | 0, .lit l => by
      simp only [RegFormula.restrict, refineRestr]
      cases hρ : ρ l.var <;> simp [RegFormula.restrict]
  | d + 1, (isOr, cs) => by
      simp only [RegFormula.restrict, List.map_map]
      congr 1
      apply List.map_congr_left
      intro c _; exact RegFormula.restrict_restrict ρ δ c

/-- Helper: `foldl (· ∪ ·)` distributes over an initial accumulator. -/
private theorem foldl_union_eq {n : ℕ} {α : Type*} (f : α → Finset (Fin n)) :
    ∀ (l : List α) (init : Finset (Fin n)),
      l.foldl (fun acc a => acc ∪ f a) init = init ∪ l.foldl (fun acc a => acc ∪ f a) ∅
  | [], init => by simp
  | a :: l, init => by
      simp only [List.foldl_cons, Finset.empty_union]
      rw [foldl_union_eq f l (init ∪ f a), foldl_union_eq f l (f a), Finset.union_assoc]

/-- Membership in `supp` of a gate equals membership in some child's `supp`. -/
theorem RegFormula.mem_supp_gate {n d : ℕ} (isOr : Bool) (cs : List (RegFormula n d)) (v : Fin n) :
    v ∈ (RegFormula.gate isOr cs).supp ↔ ∃ c ∈ cs, v ∈ c.supp := by
  simp only [RegFormula.supp]
  induction cs with
  | nil => simp
  | cons c cs' ih =>
      simp only [List.foldl_cons, Finset.empty_union, List.mem_cons]
      rw [foldl_union_eq RegFormula.supp cs' c.supp, Finset.mem_union, ih]
      constructor
      · rintro (h | ⟨g, hg, hv⟩)
        · exact ⟨c, Or.inl rfl, h⟩
        · exact ⟨g, Or.inr hg, hv⟩
      · rintro ⟨g, rfl | hg, hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨g, hg, hv⟩

/-- Syntactic restriction removes `restrDom ρ` from `F.supp` exactly. -/
theorem RegFormula.supp_restrict {n : ℕ} (ρ : Restriction n) :
    ∀ {d : ℕ} (F : RegFormula n d), (F.restrict ρ).supp = F.supp \ restrDom ρ
  | 0, .const _ => by simp [RegFormula.restrict, RegFormula.supp]
  | 0, .lit l => by
      simp only [RegFormula.restrict]
      cases hρ : ρ l.var with
      | none =>
          ext v; simp only [RegFormula.supp, Finset.mem_singleton, Finset.mem_sdiff, restrDom,
            Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          constructor
          · rintro rfl; exact ⟨rfl, hρ⟩
          · rintro ⟨rfl, _⟩; rfl
      | some b =>
          ext v; simp only [RegFormula.supp, Finset.notMem_empty, Finset.mem_sdiff,
            Finset.mem_singleton, restrDom, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not, false_iff, not_and]
          rintro rfl; simp [hρ]
  | d + 1, (isOr, cs) => by
      ext v
      rw [RegFormula.restrict]
      change v ∈ (RegFormula.gate isOr (cs.map (RegFormula.restrict ρ))).supp ↔ _
      rw [RegFormula.mem_supp_gate, Finset.mem_sdiff]
      change _ ↔ v ∈ (RegFormula.gate isOr cs).supp ∧ _
      rw [RegFormula.mem_supp_gate]
      constructor
      · rintro ⟨c', hc', hv⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        rw [RegFormula.supp_restrict ρ c, Finset.mem_sdiff] at hv
        exact ⟨⟨c, hc, hv.1⟩, hv.2⟩
      · rintro ⟨⟨c, hc, hv⟩, hnot⟩
        refine ⟨c.restrict ρ, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
        rw [RegFormula.supp_restrict ρ c]
        exact Finset.mem_sdiff.mpr ⟨hv, hnot⟩

/-- Two assignments agreeing on `F.supp` evaluate `F` identically. -/
theorem RegFormula.eval_eq_of_eq_on_supp {n : ℕ} :
    ∀ {d : ℕ} (F : RegFormula n d) {x y : Fin n → Bool},
      (∀ v ∈ F.supp, x v = y v) → F.eval x = F.eval y
  | 0, .const _, _, _, _ => rfl
  | 0, .lit l, x, y, h => by
      have hv : x l.var = y l.var := h l.var (by simp [RegFormula.supp])
      simp [RegFormula.eval, Lit.eval, hv]
  | d + 1, (isOr, cs), x, y, h => by
      have hall : ∀ c ∈ cs, c.eval x = c.eval y := fun c hc =>
        RegFormula.eval_eq_of_eq_on_supp c (fun v hv =>
          h v ((RegFormula.mem_supp_gate isOr cs v).mpr ⟨c, hc, hv⟩))
      simp only [RegFormula.eval]
      cases isOr
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
        constructor <;> intro H c hc
        · rw [← hall c hc]; exact H c hc
        · rw [hall c hc]; exact H c hc
      · simp only [↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        constructor <;> rintro ⟨c, hc, hce⟩
        · exact ⟨c, hc, by rw [← hall c hc]; exact hce⟩
        · exact ⟨c, hc, by rw [hall c hc]; exact hce⟩

/-- Restriction preserves `IsRegular` with identical fan-ins. -/
theorem RegFormula.isRegular_restrict {n : ℕ} (ρ : Restriction n) :
    ∀ {d : ℕ} {F : RegFormula n d} {fanins : Fin d → ℕ},
      F.IsRegular fanins → (F.restrict ρ).IsRegular fanins
  | 0, _, _, _ => trivial
  | d + 1, (_, cs), fanins, ⟨hlen, hch⟩ => by
      refine ⟨by simpa [RegFormula.restrict] using hlen, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact RegFormula.isRegular_restrict ρ (hch c hc)

/-- Ordered restriction `⟨v₁ ↦ a₁, ..., v_u ↦ a_u⟩`. -/
abbrev OrdRestr (n : ℕ) := List (Fin n × Bool)

/-- Variable domain `Dom(α)` of an ordered restriction `α`. -/
def ordDom {n : ℕ} (α : OrdRestr n) : Finset (Fin n) :=
  (α.map Prod.fst).toFinset

/-- Convert an ordered restriction `α` to a `Restriction n` (earlier entries win on duplicates). -/
def ordToRestr {n : ℕ} : OrdRestr n → Restriction n
  | [] => emptyRestr
  | (v, b) :: rest => Function.update (ordToRestr rest) v (some b)

/-- Membership in `restrDom ρ` is equivalent to `ρ v ≠ none`. -/
@[simp]
theorem mem_restrDom {n : ℕ} {ρ : Restriction n} {v : Fin n} :
    v ∈ restrDom ρ ↔ ρ v ≠ none := by
  simp [restrDom]

/-- Membership in `restrDom (singleRestr v b)` is equivalent to `w = v`. -/
theorem mem_restrDom_singleRestr {n : ℕ} {v w : Fin n} {b : Bool} :
    w ∈ restrDom (singleRestr v b) ↔ w = v := by
  simp only [mem_restrDom]
  by_cases h : w = v
  · subst h; simp [singleRestr]
  · simp [singleRestr, emptyRestr, h]

/-- `restrDom (singleRestr v b) = {v}`. -/
@[simp]
theorem restrDom_singleRestr {n : ℕ} (v : Fin n) (b : Bool) :
    restrDom (singleRestr v b) = {v} := by
  ext w; rw [mem_restrDom_singleRestr, Finset.mem_singleton]

/-- `restrDom (ordToRestr α) = ordDom α`. -/
theorem restrDom_ordToRestr {n : ℕ} :
    ∀ α : OrdRestr n, restrDom (ordToRestr α) = ordDom α
  | [] => by ext v; simp [ordToRestr, emptyRestr, ordDom]
  | (v, b) :: rest => by
      ext w
      rw [mem_restrDom]
      simp only [ordToRestr, ordDom, List.map_cons, List.toFinset_cons, Finset.mem_insert]
      by_cases hw : w = v
      · subst hw; simp
      · rw [Function.update_of_ne hw]
        have ih := Finset.ext_iff.mp (restrDom_ordToRestr rest) w
        rw [mem_restrDom] at ih
        simpa [ordDom, hw] using ih

/-- `ordToRestr (α ++ β) = refineRestr (ordToRestr α) (ordToRestr β)`. -/
theorem ordToRestr_append {n : ℕ} :
    ∀ (α β : OrdRestr n), ordToRestr (α ++ β) = refineRestr (ordToRestr α) (ordToRestr β)
  | [], β => by funext v; simp [ordToRestr, refineRestr, emptyRestr]
  | (v, b) :: rest, β => by
      funext w
      simp only [List.cons_append, ordToRestr, refineRestr]
      by_cases hw : w = v
      · subst hw; simp
      · rw [Function.update_of_ne hw, Function.update_of_ne hw, ordToRestr_append rest β]
        rfl

/-- An ordered restriction `α` is `ρ`-consistent when every coordinate fixed by `ρ` matches `α`. -/
def ordConsistent {n : ℕ} (ρ : Restriction n) (α : OrdRestr n) : Prop :=
  ∀ p ∈ α, ∀ b : Bool, ρ p.1 = some b → p.2 = b

/-- Boolean input `x` agrees with ordered restriction `α` (`α ⊆ x`). -/
def ordAgrees {n : ℕ} (α : OrdRestr n) (x : Fin n → Bool) : Prop :=
  ∀ p ∈ α, x p.1 = p.2

instance instDecidableOrdAgrees {n : ℕ} (α : OrdRestr n) (x : Fin n → Bool) :
    Decidable (ordAgrees α x) := by
  unfold ordAgrees; infer_instance

/-- If `α` is `ρ`-consistent and `(α.map Prod.fst).Nodup`, then `refineRestr (ordToRestr α) ρ`
equals `refineRestr ρ (ordToRestr α)`. -/
theorem refineRestr_ordToRestr_comm {n : ℕ} {ρ : Restriction n} {α : OrdRestr n}
    (hc : ordConsistent ρ α) :
    refineRestr (ordToRestr α) ρ = refineRestr ρ (ordToRestr α) := by
  induction α with
  | nil => funext v; cases h : ρ v <;> simp [ordToRestr, refineRestr, emptyRestr, h]
  | cons p rest ih =>
      obtain ⟨v, a⟩ := p
      have hc_rest : ordConsistent ρ rest := fun q hq => hc q (List.mem_cons_of_mem _ hq)
      have ih' := ih hc_rest
      funext w
      by_cases hw : w = v
      · subst hw
        cases hρ : ρ w with
        | none => simp [ordToRestr, refineRestr, hρ]
        | some b =>
            have hab : a = b := hc (w, a) (List.mem_cons_self ..) b hρ
            subst hab; simp [ordToRestr, refineRestr, hρ]
      · have hw' := congrFun ih' w
        simp only [ordToRestr, refineRestr, Function.update_of_ne hw] at hw' ⊢
        exact hw'

/-- Restrict an ordered restriction `α` to its subsequence on `S` (`α*` when `S = Stars(ρ)`). -/
def ordFilter {n : ℕ} (S : Finset (Fin n)) (α : OrdRestr n) : OrdRestr n :=
  α.filter (fun p => decide (p.1 ∈ S))

/-- Overwrite the bits of `α` on coordinates in `S` with the entries of `bits` in order (`α ←_S bits`). -/
def ordOverwrite {n : ℕ} (S : Finset (Fin n)) : OrdRestr n → List Bool → OrdRestr n
  | [], _ => []
  | (v, a) :: rest, bits =>
      if v ∈ S then
        match bits with
        | [] => (v, a) :: ordOverwrite S rest []
        | c :: cs => (v, c) :: ordOverwrite S rest cs
      else
        (v, a) :: ordOverwrite S rest bits

/-- Bitstring overwrite `b ←_q a`: replace entries where `q_j = true` by successive bits of `a`. -/
def mergeBits : List Bool → List Bool → List Bool → List Bool
  | [], _, _ => []
  | b :: bs, [], a => b :: mergeBits bs [] a
  | b :: bs, false :: qs, a => b :: mergeBits bs qs a
  | b :: bs, true :: qs, [] => b :: mergeBits bs qs []
  | _ :: bs, true :: qs, c :: cs => c :: mergeBits bs qs cs

/-- `ordOverwrite` preserves the variable list `α.map Prod.fst` identically. -/
theorem ordOverwrite_map_fst {n : ℕ} (S : Finset (Fin n)) :
    ∀ (α : OrdRestr n) (bits : List Bool), (ordOverwrite S α bits).map Prod.fst = α.map Prod.fst
  | [], _ => rfl
  | (v, a) :: rest, bits => by
      simp only [ordOverwrite]
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        cases bits with
        | nil => simp [ordOverwrite_map_fst S rest []]
        | cons c cs => simp [ordOverwrite_map_fst S rest cs]
      · simp only [hv, ↓reduceIte, List.map_cons, ordOverwrite_map_fst S rest bits]

/-- `ordOverwrite` preserves `ordDom`. -/
theorem ordDom_ordOverwrite {n : ℕ} (S : Finset (Fin n)) (α : OrdRestr n) (bits : List Bool) :
    ordDom (ordOverwrite S α bits) = ordDom α := by
  unfold ordDom; rw [ordOverwrite_map_fst]

/-- `ordOverwrite` distributes across `α ++ β` when `bits` splits at `(ordFilter S α).length`. -/
theorem ordOverwrite_append {n : ℕ} (S : Finset (Fin n)) :
    ∀ (α β : OrdRestr n) (bits₁ bits₂ : List Bool),
      bits₁.length = (ordFilter S α).length →
      ordOverwrite S (α ++ β) (bits₁ ++ bits₂) =
        ordOverwrite S α bits₁ ++ ordOverwrite S β bits₂
  | [], β, bits₁, bits₂, hlen => by
      cases bits₁ with
      | nil => rfl
      | cons _ _ => simp [ordFilter] at hlen
  | (v, a) :: rest, β, bits₁, bits₂, hlen => by
      simp only [List.cons_append, ordOverwrite]
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        cases bits₁ with
        | nil => simp [ordFilter, hv] at hlen
        | cons c cs =>
            simp only [List.cons_append, List.cons.injEq, true_and]
            exact ordOverwrite_append S rest β cs bits₂ (by simpa [ordFilter, hv] using hlen)
      · simp only [hv, ↓reduceIte, List.cons_append, List.cons.injEq, true_and]
        exact ordOverwrite_append S rest β bits₁ bits₂ (by simpa [ordFilter, hv] using hlen)

/-- Composing `ordOverwrite` on `S₂ ⊆ S₁` equals a single `ordOverwrite` on `S₁` with `mergeBits`. -/
theorem ordOverwrite_nested {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hsub : S₂ ⊆ S₁) :
    ∀ (α : OrdRestr n) (b q a : List Bool),
      b.length = (ordFilter S₁ α).length →
      q = (ordFilter S₁ α).map (fun p => decide (p.1 ∈ S₂)) →
      ordOverwrite S₂ (ordOverwrite S₁ α b) a = ordOverwrite S₁ α (mergeBits b q a)
  | [], b, q, a, hb, hq => by simp [ordOverwrite]
  | (v, val) :: rest, b, q, a, hb, hq => by
      by_cases hv1 : v ∈ S₁
      · cases b with
        | nil => simp [ordFilter, hv1] at hb
        | cons b0 bs =>
            have hq' : q = decide (v ∈ S₂) :: (ordFilter S₁ rest).map (fun p => decide (p.1 ∈ S₂)) := by
              simpa [ordFilter, hv1] using hq
            by_cases hv2 : v ∈ S₂
            · rw [hq']
              simp only [hv1, hv2, decide_true, ↓reduceIte, ordOverwrite]
              cases a with
              | nil =>
                  simp only [mergeBits, List.cons.injEq, true_and]
                  exact ordOverwrite_nested hsub rest bs _ [] (by simpa [ordFilter, hv1] using hb) rfl
              | cons a0 as' =>
                  simp only [mergeBits, List.cons.injEq, true_and]
                  exact ordOverwrite_nested hsub rest bs _ as' (by simpa [ordFilter, hv1] using hb) rfl
            · rw [hq']
              simp only [hv1, hv2, decide_false, ↓reduceIte, ordOverwrite, mergeBits,
                List.cons.injEq, true_and]
              exact ordOverwrite_nested hsub rest bs _ a (by simpa [ordFilter, hv1] using hb) rfl
      · have hv2 : v ∉ S₂ := fun h => hv1 (hsub h)
        simp only [hv1, hv2, ↓reduceIte, ordOverwrite, List.cons.injEq, true_and]
        exact ordOverwrite_nested hsub rest b q a (by simpa [ordFilter, hv1] using hb)
          (by simpa [ordFilter, hv1] using hq)

/-- Independent restriction chain of depth `d`: `δs i` is the `i`-th refinement step. -/
abbrev RestrChain (n d : ℕ) := Fin d → Restriction n

/-- Cumulative restriction `ρ_d = δ_0 ∘ δ_1 ∘ ... ∘ δ_{d-1}` of a chain `δs`. -/
def chainCum {n : ℕ} : {d : ℕ} → RestrChain n d → Restriction n
  | 0, _ => emptyRestr
  | d + 1, δs => refineRestr (chainCum (Fin.init δs)) (δs (Fin.last d))

/-- `stars (chainCum δs)` shrinks monotonically along a chain. -/
theorem stars_chainCum_subset_init {n d : ℕ} (δs : RestrChain n (d + 1)) :
    stars (chainCum δs) ⊆ stars (chainCum (Fin.init δs)) := by
  intro v hv
  have hnone := (Finset.mem_filter.mp hv).2
  simp only [chainCum, refineRestr] at hnone
  cases hprev : chainCum (Fin.init δs) v with
  | some b => rw [hprev] at hnone; cases hnone
  | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hprev⟩

/-- Product PMF of an independent random restriction chain with parameters `ps : Fin d → ℝ`. -/
noncomputable def chainPMF {n d : ℕ} (ps : Fin d → ℝ) (δs : RestrChain n d) : ℝ :=
  ∏ i : Fin d, restrictPMF (ps i) (δs i)

/-- Probability of an event under `chainPMF ps`. -/
noncomputable def chainProb {n d : ℕ} (ps : Fin d → ℝ) (E : RestrChain n d → Prop) : ℝ :=
  by classical exact ∑ δs : RestrChain n d, if E δs then chainPMF ps δs else 0

/-- Expectation under `chainPMF ps`. -/
noncomputable def chainExpect {n d : ℕ} (ps : Fin d → ℝ) (g : RestrChain n d → ℝ) : ℝ :=
  ∑ δs : RestrChain n d, chainPMF ps δs * g δs

/-- `chainPMF` is nonnegative when every `ps i ∈ [0, 1]`. -/
theorem chainPMF_nonneg {n d : ℕ} {ps : Fin d → ℝ} (h0 : ∀ i, 0 ≤ ps i) (h1 : ∀ i, ps i ≤ 1)
    (δs : RestrChain n d) : 0 ≤ chainPMF ps δs :=
  Finset.prod_nonneg (fun i _ => restrictPMF_nonneg (h0 i) (h1 i) (δs i))

/-- `chainPMF` sums to `1`. -/
theorem chainPMF_sum_eq_one {n d : ℕ} (ps : Fin d → ℝ) :
    ∑ δs : RestrChain n d, chainPMF ps δs = 1 := by
  unfold chainPMF
  rw [← Fintype.prod_sum (fun i o => restrictPMF (ps i) o)]
  exact Finset.prod_eq_one (fun i _ => restrictPMF_sum_eq_one (ps i))

/-- Equivalence splitting `RestrChain n (d + 1)` into `(Fin.init, Fin.last)`. -/
def chainSnocEquiv (n d : ℕ) : RestrChain n (d + 1) ≃ RestrChain n d × Restriction n where
  toFun := fun δs => (Fin.init δs, δs (Fin.last d))
  invFun := fun p => Fin.snoc p.1 p.2
  left_inv := fun δs => Fin.snoc_init_self δs
  right_inv := fun p => Prod.ext (by simp) (by simp)

/-- Factoring `chainExpect` on `d + 1` steps into outer `Fin.init` and inner `Fin.last`. -/
theorem chainExpect_succ {n d : ℕ} (ps : Fin (d + 1) → ℝ) (g : RestrChain n (d + 1) → ℝ) :
    chainExpect ps g =
      ∑ δs : RestrChain n d, chainPMF (Fin.init ps) δs *
        ∑ δ : Restriction n, restrictPMF (ps (Fin.last d)) δ * g (Fin.snoc δs δ) := by
  unfold chainExpect
  rw [Fintype.sum_equiv (chainSnocEquiv n d)
    (fun δs => chainPMF ps δs * g δs)
    (fun p => chainPMF (Fin.init ps) p.1 * (restrictPMF (ps (Fin.last d)) p.2 * g (Fin.snoc p.1 p.2)))]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro δs _
    dsimp only
    rw [← Finset.mul_sum]
  · intro δs
    change chainPMF ps δs * g δs =
      chainPMF (Fin.init ps) (Fin.init δs) *
        (restrictPMF (ps (Fin.last d)) (δs (Fin.last d)) *
          g (Fin.snoc (Fin.init δs) (δs (Fin.last d))))
    rw [Fin.snoc_init_self]
    unfold chainPMF
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring

/-- **Marginal Law of Independent Restriction Chains:**
The marginal distribution of `chainCum δs` under `chainPMF ps` is exact `R_{∏ i, ps i}`. -/
theorem chainExpect_cum {n : ℕ} :
    ∀ {d : ℕ} (ps : Fin d → ℝ) (g : Restriction n → ℝ),
      chainExpect ps (fun δs => g (chainCum δs)) = restrictExpect (∏ i : Fin d, ps i) g
  | 0, ps, g => by
      simp only [chainExpect, chainPMF, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
        one_smul, chainCum]
      unfold restrictExpect
      have h1 : ∀ ρ : Restriction n, restrictPMF 1 ρ = if ρ = emptyRestr then 1 else 0 := by
        intro ρ
        by_cases h : ρ = emptyRestr
        · subst h; simp [restrictPMF, emptyRestr, coordPMF]
        · rw [ite_eq_right h]
          have hex : ∃ i : Fin n, ρ i ≠ none := by
            by_contra hall; push Not at hall; exact h (funext hall)
          obtain ⟨i, hi⟩ := hex
          unfold restrictPMF
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hρi : ρ i with
          | none => exact absurd hρi hi
          | some b => cases b <;> norm_num [coordPMF]
      simp_rw [h1]
      rw [Finset.sum_eq_single emptyRestr]
      · simp
      · intro ρ _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | d + 1, ps, g => by
      rw [chainExpect_succ, Fin.prod_univ_castSucc]
      have hinner : ∀ δs : RestrChain n d,
          ∑ δ : Restriction n, restrictPMF (ps (Fin.last d)) δ * g (chainCum (Fin.snoc δs δ)) =
            ∑ δ : Restriction n, restrictPMF (ps (Fin.last d)) δ *
              g (refineRestr (chainCum δs) δ) := by
        intro δs; apply Finset.sum_congr rfl; intro δ _
        simp only [chainCum, Fin.init_snoc, Fin.snoc_last]
      simp_rw [hinner]
      have hih := chainExpect_cum (Fin.init ps)
        (fun ρ => ∑ δ : Restriction n, restrictPMF (ps (Fin.last d)) δ * g (refineRestr ρ δ))
      unfold chainExpect at hih
      rw [hih, ← restrictExpect_refineRestr]
      rfl

/-- Probability marginal law: `chainProb ps (E ∘ chainCum) = restrictProb (∏ ps) E`. -/
theorem chainProb_cum {n d : ℕ} (ps : Fin d → ℝ) (E : Restriction n → Prop) :
    chainProb ps (fun δs => E (chainCum δs)) = restrictProb (∏ i : Fin d, ps i) E := by
  classical
  have h := chainExpect_cum ps (fun ρ => if E ρ then (1 : ℝ) else 0)
  have hlhs : chainExpect ps (fun δs => if E (chainCum δs) then (1 : ℝ) else 0) =
      chainProb ps (fun δs => E (chainCum δs)) := by
    unfold chainExpect chainProb
    apply Finset.sum_congr rfl; intro δs _
    by_cases hE : E (chainCum δs) <;> simp [hE]
  have hrhs : restrictExpect (∏ i : Fin d, ps i) (fun ρ => if E ρ then (1 : ℝ) else 0) =
      restrictProb (∏ i : Fin d, ps i) E := by
    unfold restrictExpect restrictProb
    apply Finset.sum_congr rfl; intro ρ _
    by_cases hE : E ρ <;> simp [hE]
  rw [← hlhs, h, hrhs]

/-- Monotonicity and union bounds for `chainProb`. -/
theorem chainProb_mono {n d : ℕ} {ps : Fin d → ℝ} (h0 : ∀ i, 0 ≤ ps i) (h1 : ∀ i, ps i ≤ 1)
    {E₁ E₂ : RestrChain n d → Prop} (h : ∀ δs, E₁ δs → E₂ δs) :
    chainProb ps E₁ ≤ chainProb ps E₂ := by
  classical
  unfold chainProb
  apply Finset.sum_le_sum; intro δs _
  split_ifs with ha hb
  · exact le_refl _
  · exact absurd (h δs ha) hb
  · exact chainPMF_nonneg h0 h1 δs
  · exact le_refl 0

/-- Finite union bound for `chainProb`. -/
theorem chainProb_exists_le_sum {n d : ℕ} {ι : Type*} {ps : Fin d → ℝ}
    (h0 : ∀ i, 0 ≤ ps i) (h1 : ∀ i, ps i ≤ 1)
    (s : Finset ι) (E : ι → RestrChain n d → Prop) :
    chainProb ps (fun δs => ∃ i ∈ s, E i δs) ≤ ∑ i ∈ s, chainProb ps (E i) := by
  classical
  unfold chainProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro δs _
  by_cases hex : ∃ i ∈ s, E i δs
  · rw [ite_eq_left hex]
    obtain ⟨i₀, hi₀, hE⟩ := hex
    calc
      chainPMF ps δs = (if E i₀ δs then chainPMF ps δs else 0) := by simp [hE]
      _ ≤ ∑ i ∈ s, (if E i δs then chainPMF ps δs else 0) := by
            apply Finset.single_le_sum (fun i _ => ?_) hi₀
            split_ifs
            · exact chainPMF_nonneg h0 h1 δs
            · exact le_refl 0
  · rw [ite_eq_right hex]
    apply Finset.sum_nonneg; intro i _
    split_ifs
    · exact chainPMF_nonneg h0 h1 δs
    · exact le_refl 0

/-- Canonical tree `CanonTree n` encoding `T_{ρ₁..ρ_d}(F)` (Definition 19):
`leaf` is `{⟨⟩}`, `fix v b next` is a forced `Dom(ρ_d)` variable, and `branch v lo hi` is a
live `Stars(ρ_d)` variable branching on `false` (`lo`) and `true` (`hi`). -/
inductive CanonTree (n : ℕ) : Type
  | leaf : CanonTree n
  | fix (v : Fin n) (b : Bool) (next : CanonTree n) : CanonTree n
  | branch (v : Fin n) (lo hi : CanonTree n) : CanonTree n
  deriving DecidableEq, Repr

/-- Exact list of ordered-restriction branches `T_{ρ₁..ρ_d}(F)`. -/
def CanonTree.branches {n : ℕ} : CanonTree n → List (OrdRestr n)
  | .leaf => [[]]
  | .fix v b next => next.branches.map ((v, b) :: ·)
  | .branch v lo hi =>
      lo.branches.map ((v, false) :: ·) ++ hi.branches.map ((v, true) :: ·)

/-- Exact branch count `|T_{ρ₁..ρ_d}(F)|`. -/
def CanonTree.branchCount {n : ℕ} : CanonTree n → ℕ
  | .leaf => 1
  | .fix _ _ next => next.branchCount
  | .branch _ lo hi => lo.branchCount + hi.branchCount

/-- `τ.branches.length = τ.branchCount`. -/
theorem CanonTree.length_branches {n : ℕ} : ∀ τ : CanonTree n, τ.branches.length = τ.branchCount
  | .leaf => rfl
  | .fix _ _ next => by simp [CanonTree.branches, CanonTree.branchCount, next.length_branches]
  | .branch _ lo hi => by
      simp [CanonTree.branches, CanonTree.branchCount, lo.length_branches, hi.length_branches]

/-- Every `CanonTree n` has at least one branch (`Lemma 20` nonemptiness). -/
theorem CanonTree.branchCount_pos {n : ℕ} : ∀ τ : CanonTree n, 1 ≤ τ.branchCount
  | .leaf => le_refl 1
  | .fix _ _ next => next.branchCount_pos
  | .branch _ lo _ => lo.branchCount_pos.trans (Nat.le_add_right _ _)

/-- Star-depth (maximum number of `branch` nodes along any root-to-leaf path, i.e., depth of `T*`). -/
def CanonTree.starDepth {n : ℕ} : CanonTree n → ℕ
  | .leaf => 0
  | .fix _ _ next => next.starDepth
  | .branch _ lo hi => 1 + max lo.starDepth hi.starDepth

/-- Partial function `T^{(a)}` (Definition 23): follow bitstring `a` across `branch` nodes,
returning the unique full ordered restriction `α ∈ T` if `a` reaches a `leaf`. -/
def CanonTree.follow {n : ℕ} : CanonTree n → List Bool → Option (OrdRestr n)
  | .leaf, [] => some []
  | .leaf, _ :: _ => none
  | .fix v b next, a => (next.follow a).map ((v, b) :: ·)
  | .branch _ _ _, [] => none
  | .branch v lo _hi, false :: rest => (lo.follow rest).map ((v, false) :: ·)
  | .branch v _lo hi, true :: rest => (hi.follow rest).map ((v, true) :: ·)

/-- Convert a `CanonTree n` into an ordinary binary `DTree n` (`T*`, Definition 21) by stripping
`fix` nodes and labeling leaves with the constant value of `f` on the induced completion. -/
def CanonTree.toDTree {n : ℕ} (f : (Fin n → Bool) → Bool) (ρ : Restriction n) :
    CanonTree n → DTree n
  | .leaf => .leaf (f (completeAssign ρ (fun _ => false)))
  | .fix _ _ next => next.toDTree f ρ
  | .branch v lo hi =>
      .branch v
        (lo.toDTree f (Function.update ρ v (some false)))
        (hi.toDTree f (Function.update ρ v (some true)))

/-- Depth of `τ.toDTree f ρ` equals `τ.starDepth`. -/
theorem CanonTree.depth_toDTree {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∀ (τ : CanonTree n) (ρ : Restriction n), (τ.toDTree f ρ).depth = τ.starDepth
  | .leaf, _ => rfl
  | .fix _ _ next, ρ => next.depth_toDTree f ρ
  | .branch v lo hi, ρ => by
      simp [CanonTree.toDTree, DTree.depth, CanonTree.starDepth,
        lo.depth_toDTree, hi.depth_toDTree]

/-- Every `τ` with `τ.starDepth = u` has some bitstring `a` of length `u` with `(τ.follow a).isSome`. -/
theorem CanonTree.exists_follow_of_starDepth {n : ℕ} :
    ∀ (τ : CanonTree n) (u : ℕ), τ.starDepth = u →
      ∃ a : List Bool, a.length = u ∧ (τ.follow a).isSome
  | .leaf, u, hu => by
      simp only [CanonTree.starDepth] at hu; subst hu
      exact ⟨[], rfl, by simp [CanonTree.follow]⟩
  | .fix v b next, u, hu => by
      obtain ⟨a, hlen, hsome⟩ := next.exists_follow_of_starDepth u hu
      refine ⟨a, hlen, ?_⟩
      cases hf : next.follow a with
      | none => rw [hf] at hsome; simp at hsome
      | some α => simp [CanonTree.follow, hf]
  | .branch v lo hi, u, hu => by
      simp only [CanonTree.starDepth] at hu
      rcases max_choice lo.starDepth hi.starDepth with hlo | hhi
      · rw [hlo] at hu
        obtain ⟨a, hlen, hsome⟩ := lo.exists_follow_of_starDepth (u - 1) (by omega)
        refine ⟨false :: a, by simp; omega, ?_⟩
        cases hf : lo.follow a with
        | none => rw [hf] at hsome; simp at hsome
        | some α => simp [CanonTree.follow, hf]
      · rw [hhi] at hu
        obtain ⟨a, hlen, hsome⟩ := hi.exists_follow_of_starDepth (u - 1) (by omega)
        refine ⟨true :: a, by simp; omega, ?_⟩
        cases hf : hi.follow a with
        | none => rw [hf] at hsome; simp at hsome
        | some α => simp [CanonTree.follow, hf]

/-- Structural invariant bundling Lemma 20(a)–(e) for a `CanonTree n` with respect to `ρ` and `F`:
every `fix v b` has `ρ v = some b`, every `branch v` has `ρ v = none`, all queried variables lie
in `F.supp` with no duplicates along any path, and `F` is constant under `ρ ∪ α` at every `leaf`. -/
def CanonTree.Valid {n d : ℕ} (ρ : Restriction n) (F : RegFormula n d) : CanonTree n → Prop
  | .leaf => ∃ c : Bool, ∀ x : Fin n → Bool, restrictBool F.eval ρ x = c
  | .fix v b next =>
      v ∈ F.supp ∧ ρ v = some b ∧
        next.Valid ρ (F.restrict (singleRestr v b))
  | .branch v lo hi =>
      v ∈ F.supp ∧ ρ v = none ∧
        lo.Valid (Function.update ρ v (some false)) (F.restrict (singleRestr v false)) ∧
        hi.Valid (Function.update ρ v (some true)) (F.restrict (singleRestr v true))

/-- Helper: if `ρ v = some b`, restricting `F` by `singleRestr v b` does not change `F|_ρ`. -/
theorem eval_restrict_singleRestr_of_eq {n d : ℕ} {ρ : Restriction n} {v : Fin n}
    {b : Bool} (hρv : ρ v = some b) (F : RegFormula n d) (x : Fin n → Bool) :
    (F.restrict (singleRestr v b)).eval (completeAssign ρ x) = F.eval (completeAssign ρ x) := by
  rw [RegFormula.eval_restrict]
  simp only [restrictBool]
  congr 1; funext i
  by_cases hi : i = v
  · subst hi; simp [completeAssign, singleRestr, hρv]
  · simp [completeAssign, singleRestr, emptyRestr, hi]

/-- Helper: if `ρ v = none`, updating `ρ` at `v` to `some b` matches restricting `F` by `singleRestr v b`. -/
private theorem eval_restrict_singleRestr_of_none {n d : ℕ} {ρ : Restriction n} {v : Fin n}
    (_hρv : ρ v = none) (b : Bool) (F : RegFormula n d) (x : Fin n → Bool) :
    (F.restrict (singleRestr v b)).eval (completeAssign (Function.update ρ v (some b)) x) =
      F.eval (completeAssign (Function.update ρ v (some b)) x) := by
  exact eval_restrict_singleRestr_of_eq (by simp) F x

/-- Strengthened evaluation soundness of `CanonTree.toDTree` (`Lemma 22`). -/
theorem CanonTree.toDTree_eval_of_valid_aux {n d : ℕ} :
    ∀ (τ : CanonTree n) (ρ : Restriction n) (f : (Fin n → Bool) → Bool) (F : RegFormula n d),
      (∀ y, f (completeAssign ρ y) = F.eval (completeAssign ρ y)) →
      τ.Valid ρ F →
      ∀ x : Fin n → Bool, (τ.toDTree f ρ).eval x = f (completeAssign ρ x)
  | .leaf, ρ, f, F, hf, ⟨c, hc⟩, x => by
      simp only [CanonTree.toDTree, DTree.eval]
      rw [hf (fun _ => false), hf x]
      have h1 := hc (fun _ => false)
      have h2 := hc x
      simp only [restrictBool] at h1 h2
      rw [h1, h2]
  | .fix v b next, ρ, f, F, hf, ⟨_, hρv, hnext⟩, x => by
      simp only [CanonTree.toDTree]
      exact next.toDTree_eval_of_valid_aux ρ f (F.restrict (singleRestr v b))
        (fun y => by rw [hf y, eval_restrict_singleRestr_of_eq hρv F y]) hnext x
  | .branch v lo hi, ρ, f, F, hf, ⟨_, hρv, hlo, hhi⟩, x => by
      simp only [CanonTree.toDTree, DTree.eval]
      have hcomp : ∀ (b : Bool) (y : Fin n → Bool),
          completeAssign (Function.update ρ v (some b)) y =
            completeAssign ρ (Function.update y v b) := by
        intro b y; funext i
        by_cases hi' : i = v
        · subst hi'; simp [completeAssign, hρv]
        · simp [completeAssign, hi']
      have hself : ∀ b : Bool, x v = b →
          completeAssign (Function.update ρ v (some b)) x = completeAssign ρ x := by
        intro b hxb; funext i
        by_cases hi' : i = v
        · subst hi'; simp [completeAssign, hρv, hxb]
        · simp [completeAssign, hi']
      cases hxv : x v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [lo.toDTree_eval_of_valid_aux (Function.update ρ v (some false)) f
            (F.restrict (singleRestr v false))
            (fun y => by
              rw [eval_restrict_singleRestr_of_none hρv false F y, hcomp false y, hf])
            hlo x, hself false hxv]
      | true =>
          simp only [↓reduceIte]
          rw [hi.toDTree_eval_of_valid_aux (Function.update ρ v (some true)) f
            (F.restrict (singleRestr v true))
            (fun y => by
              rw [eval_restrict_singleRestr_of_none hρv true F y, hcomp true y, hf])
            hhi x, hself true hxv]

/-- **Lemma 22 (Rossman 2019):** Every valid `CanonTree` projects to a binary decision tree
`τ.toDTree F.eval ρ` computing `restrictBool F.eval ρ` of depth `τ.starDepth`. -/
theorem CanonTree.toDTree_eval_of_valid {n d : ℕ} {τ : CanonTree n} {ρ : Restriction n}
    {F : RegFormula n d} (hv : τ.Valid ρ F) :
    (τ.toDTree F.eval ρ).eval = restrictBool F.eval ρ :=
  funext (τ.toDTree_eval_of_valid_aux ρ F.eval F (fun _ => rfl) hv)

/-- `dtDepth (restrictBool F.eval ρ) ≤ τ.starDepth` whenever `τ.Valid ρ F`. -/
theorem dtDepth_le_starDepth_of_valid {n d : ℕ} {τ : CanonTree n} {ρ : Restriction n}
    {F : RegFormula n d} (hv : τ.Valid ρ F) :
    dtDepth (restrictBool F.eval ρ) ≤ τ.starDepth := by
  have h := dtDepth_le_of_eval (CanonTree.toDTree_eval_of_valid hv)
  rwa [CanonTree.depth_toDTree] at h

/-- `τ.Valid` implies `τ.starDepth ≤ F.supp.card`. -/
theorem CanonTree.starDepth_le_supp_card {n d : ℕ} :
    ∀ (τ : CanonTree n) (ρ : Restriction n) (F : RegFormula n d),
      τ.Valid ρ F → τ.starDepth ≤ F.supp.card
  | .leaf, _, _, _ => Nat.zero_le _
  | .fix v b next, ρ, F, ⟨hv, _, hnext⟩ => by
      have hlt : (F.restrict (singleRestr v b)).supp.card < F.supp.card := by
        rw [RegFormula.supp_restrict, restrDom_singleRestr,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), Finset.card_singleton]
        have hpos : 0 < F.supp.card := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      exact (next.starDepth_le_supp_card ρ _ hnext).trans (Nat.le_of_lt hlt)
  | .branch v lo hi, ρ, F, ⟨hv, _, hlo, hhi⟩ => by
      have hcard : ∀ b : Bool, (F.restrict (singleRestr v b)).supp.card + 1 = F.supp.card := by
        intro b
        rw [RegFormula.supp_restrict, restrDom_singleRestr,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), Finset.card_singleton]
        have hpos : 1 ≤ F.supp.card := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      have h1 := lo.starDepth_le_supp_card _ _ hlo
      have h2 := hi.starDepth_le_supp_card _ _ hhi
      have hc0 := hcard false
      have hc1 := hcard true
      simp only [CanonTree.starDepth]; omega

/-- Complete specification of `τ.follow a = some α` under `τ.Valid ρ F` (Lemma 20(a)–(e) + Def. 23):
`α` is `ρ`-consistent, `ordDom α ⊆ F.supp`, `(α.map Prod.fst).Nodup`, `ordFilter (stars ρ) α` has
bits exactly `a`, and `F` is constant under `refineRestr ρ (ordToRestr α)`. -/
theorem CanonTree.follow_valid_spec {n d : ℕ} :
    ∀ (τ : CanonTree n) (ρ : Restriction n) (F : RegFormula n d) (a : List Bool) (α : OrdRestr n),
      τ.Valid ρ F → τ.follow a = some α →
      ordConsistent ρ α ∧ ordDom α ⊆ F.supp ∧ (α.map Prod.fst).Nodup ∧
        (ordFilter (stars ρ) α).map Prod.snd = a ∧
        ∃ c : Bool, ∀ x : Fin n → Bool,
          restrictBool F.eval (refineRestr ρ (ordToRestr α)) x = c
  | .leaf, ρ, F, a, α, ⟨c, hc⟩, hf => by
      cases a with
      | nil =>
          simp only [CanonTree.follow, Option.some.injEq] at hf; subst hf
          refine ⟨fun _ h => absurd h List.not_mem_nil, Finset.empty_subset _, List.nodup_nil,
            rfl, c, fun x => ?_⟩
          have heq : refineRestr ρ (ordToRestr ([] : OrdRestr n)) = ρ := by
            funext i; cases h : ρ i <;> simp [refineRestr, ordToRestr, emptyRestr, h]
          rw [heq]; exact hc x
      | cons _ _ => simp [CanonTree.follow] at hf
  | .fix v b next, ρ, F, a, α, ⟨hv, hρv, hnext⟩, hf => by
      simp only [CanonTree.follow, Option.map_eq_some_iff] at hf
      obtain ⟨α', hα', rfl⟩ := hf
      obtain ⟨hc, hsub, hnd, hbits, c, hconst⟩ :=
        next.follow_valid_spec ρ (F.restrict (singleRestr v b)) a α' hnext hα'
      have hv_not : v ∉ ordDom α' := by
        intro hmem
        have h1 := hsub hmem
        rw [RegFormula.supp_restrict, restrDom_singleRestr] at h1
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_singleton_self v)
      have hv_not_star : v ∉ stars ρ := by simp [stars, hρv]
      refine ⟨?_, ?_, ?_, ?_, c, fun x => ?_⟩
      · intro p hp b' hρp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hρv] at hρp; exact Option.some.inj hρp
        · exact hc p hp' b' hρp
      · intro w hw
        simp only [ordDom, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hw
        rcases hw with rfl | hw'
        · exact hv
        · have h1 := hsub hw'
          rw [RegFormula.supp_restrict] at h1
          exact (Finset.mem_sdiff.mp h1).1
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun hmem => hv_not (List.mem_toFinset.mpr hmem), hnd⟩
      · simpa [ordFilter, hv_not_star] using hbits
      · have h1 := hconst x
        rw [restrictBool, RegFormula.eval_restrict, restrictBool, ← completeAssign_refineRestr] at h1
        have hreq : refineRestr (singleRestr v b) (refineRestr ρ (ordToRestr α')) =
            refineRestr ρ (ordToRestr ((v, b) :: α')) := by
          funext i; by_cases hi : i = v
          · subst hi; simp [refineRestr, singleRestr, hρv]
          · simp [refineRestr, singleRestr, emptyRestr, ordToRestr, hi]
        rw [hreq] at h1; exact h1
  | .branch v lo hi, ρ, F, a, α, ⟨hv, hρv, hlo, hhi⟩, hf => by
      cases a with
      | nil => simp [CanonTree.follow] at hf
      | cons bit rest =>
          have hv_star : v ∈ stars ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hρv⟩
          have hbranch : ∀ (sub : CanonTree n),
              sub.Valid (Function.update ρ v (some bit)) (F.restrict (singleRestr v bit)) →
              (sub.follow rest).map ((v, bit) :: ·) = some α →
              ordConsistent ρ α ∧ ordDom α ⊆ F.supp ∧ (α.map Prod.fst).Nodup ∧
                (ordFilter (stars ρ) α).map Prod.snd = bit :: rest ∧
                ∃ c : Bool, ∀ x : Fin n → Bool,
                  restrictBool F.eval (refineRestr ρ (ordToRestr α)) x = c := by
            intro sub hsub_v hmap
            obtain ⟨α', hα', rfl⟩ := Option.map_eq_some_iff.mp hmap
            obtain ⟨hc, hsub, hnd, hbits, c, hconst⟩ :=
              sub.follow_valid_spec (Function.update ρ v (some bit))
                (F.restrict (singleRestr v bit)) rest α' hsub_v hα'
            have hv_not : v ∉ ordDom α' := by
              intro hmem
              have h1 := hsub hmem
              rw [RegFormula.supp_restrict, restrDom_singleRestr] at h1
              exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_singleton_self v)
            have hfilt_eq : ordFilter (stars ρ) α' =
                ordFilter (stars (Function.update ρ v (some bit))) α' := by
              unfold ordFilter
              apply List.filter_congr
              intro p hp
              have hpne : p.1 ≠ v := fun heq => hv_not (List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨p, hp, heq⟩))
              simp [stars, Function.update_of_ne hpne]
            refine ⟨?_, ?_, ?_, ?_, c, fun x => ?_⟩
            · intro p hp b' hρp
              rcases List.mem_cons.mp hp with rfl | hp'
              · rw [hρv] at hρp; cases hρp
              · have hpne : p.1 ≠ v := fun heq => hv_not (List.mem_toFinset.mpr
                  (List.mem_map.mpr ⟨p, hp', heq⟩))
                exact hc p hp' b' (by rw [Function.update_of_ne hpne]; exact hρp)
            · intro w hw
              simp only [ordDom, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hw
              rcases hw with rfl | hw'
              · exact hv
              · have h1 := hsub hw'
                rw [RegFormula.supp_restrict] at h1
                exact (Finset.mem_sdiff.mp h1).1
            · simp only [List.map_cons, List.nodup_cons]
              exact ⟨fun hmem => hv_not (List.mem_toFinset.mpr hmem), hnd⟩
            · simp only [ordFilter, List.filter_cons, hv_star, decide_true, ↓reduceIte,
                List.map_cons, List.cons.injEq, true_and]
              change ((ordFilter (stars ρ) α').map Prod.snd) = rest
              rw [hfilt_eq]; exact hbits
            · have h1 := hconst x
              rw [restrictBool, RegFormula.eval_restrict, restrictBool,
                ← completeAssign_refineRestr] at h1
              have hreq : refineRestr (singleRestr v bit)
                  (refineRestr (Function.update ρ v (some bit)) (ordToRestr α')) =
                  refineRestr ρ (ordToRestr ((v, bit) :: α')) := by
                funext i; by_cases hi' : i = v
                · subst hi'; simp [refineRestr, singleRestr, ordToRestr, hρv]
                · simp [refineRestr, singleRestr, emptyRestr, ordToRestr, hi']
              rw [hreq] at h1; exact h1
          cases bit with
          | false => exact hbranch lo hlo hf
          | true => exact hbranch hi hhi hf

/-- **Unique Input-Branch Selection:** Given any `τ : CanonTree n` and any Boolean input `x`,
at most one bitstring `a` satisfies `τ.follow a = some α ∧ ordAgrees α x`. -/
theorem CanonTree.follow_unique_on_input {n : ℕ} :
    ∀ (τ : CanonTree n) (x : Fin n → Bool) {a₁ a₂ : List Bool} {α₁ α₂ : OrdRestr n},
      τ.follow a₁ = some α₁ → ordAgrees α₁ x →
      τ.follow a₂ = some α₂ → ordAgrees α₂ x →
      a₁ = a₂ ∧ α₁ = α₂
  | .leaf, _, a₁, a₂, α₁, α₂, hf1, _, hf2, _ => by
      cases a₁ <;> cases a₂ <;> simp [CanonTree.follow] at hf1 hf2
      subst hf1; subst hf2; exact ⟨rfl, rfl⟩
  | .fix v b next, x, a₁, a₂, α₁, α₂, hf1, hag1, hf2, hag2 => by
      simp only [CanonTree.follow, Option.map_eq_some_iff] at hf1 hf2
      obtain ⟨β₁, hβ1, rfl⟩ := hf1
      obtain ⟨β₂, hβ2, rfl⟩ := hf2
      obtain ⟨ha, hβ⟩ := next.follow_unique_on_input x hβ1
        (fun p hp => hag1 p (List.mem_cons_of_mem _ hp)) hβ2
        (fun p hp => hag2 p (List.mem_cons_of_mem _ hp))
      exact ⟨ha, congrArg ((v, b) :: ·) hβ⟩
  | .branch v lo hi, x, a₁, a₂, α₁, α₂, hf1, hag1, hf2, hag2 => by
      cases a₁ with
      | nil => simp [CanonTree.follow] at hf1
      | cons b₁ r₁ =>
          cases a₂ with
          | nil => simp [CanonTree.follow] at hf2
          | cons b₂ r₂ =>
              have hx1 : x v = b₁ := by
                cases b₁ <;> simp only [CanonTree.follow, Option.map_eq_some_iff] at hf1
                · obtain ⟨β₁, _, rfl⟩ := hf1; exact hag1 (v, false) (List.mem_cons_self ..)
                · obtain ⟨β₁, _, rfl⟩ := hf1; exact hag1 (v, true) (List.mem_cons_self ..)
              have hx2 : x v = b₂ := by
                cases b₂ <;> simp only [CanonTree.follow, Option.map_eq_some_iff] at hf2
                · obtain ⟨β₂, _, rfl⟩ := hf2; exact hag2 (v, false) (List.mem_cons_self ..)
                · obtain ⟨β₂, _, rfl⟩ := hf2; exact hag2 (v, true) (List.mem_cons_self ..)
              have hb : b₁ = b₂ := hx1.symm.trans hx2
              subst hb
              cases b₁
              · simp only [CanonTree.follow, Option.map_eq_some_iff] at hf1 hf2
                obtain ⟨β₁, hβ1, rfl⟩ := hf1
                obtain ⟨β₂, hβ2, rfl⟩ := hf2
                obtain ⟨hr, hβ⟩ := lo.follow_unique_on_input x hβ1
                  (fun p hp => hag1 p (List.mem_cons_of_mem _ hp)) hβ2
                  (fun p hp => hag2 p (List.mem_cons_of_mem _ hp))
                exact ⟨congrArg (false :: ·) hr, congrArg ((v, false) :: ·) hβ⟩
              · simp only [CanonTree.follow, Option.map_eq_some_iff] at hf1 hf2
                obtain ⟨β₁, hβ1, rfl⟩ := hf1
                obtain ⟨β₂, hβ2, rfl⟩ := hf2
                obtain ⟨hr, hβ⟩ := hi.follow_unique_on_input x hβ1
                  (fun p hp => hag1 p (List.mem_cons_of_mem _ hp)) hβ2
                  (fun p hp => hag2 p (List.mem_cons_of_mem _ hp))
                exact ⟨congrArg (true :: ·) hr, congrArg ((v, true) :: ·) hβ⟩

/-- Computable check whether a Boolean function `f` is identically equal to constant `b`. -/
def isConstFun {n : ℕ} (f : (Fin n → Bool) → Bool) (b : Bool) : Bool :=
  decide (∀ x : Fin n → Bool, f x = b)

/-- `isConstFun f b = true ↔ ∀ x, f x = b`. -/
@[simp]
theorem isConstFun_eq_true {n : ℕ} (f : (Fin n → Bool) → Bool) (b : Bool) :
    isConstFun f b = true ↔ ∀ x : Fin n → Bool, f x = b := by
  simp [isConstFun]

/-- **Definition 19 Case (iii) Tree Walker (`liftSubtree`):**
Walks the lower-depth canonical tree `τ = T_{ρ₁..ρ_d}(G)` under finer restriction `ρ`, fixing
coordinates in `Dom(ρ)` to `ρ(v)` and flipping falsifying `Stars(ρ)` branches of `G ↾ ρ` per
Rossman (2019), Definition 19 (pp. 1:12–1:13), before invoking continuation `cont` on the
accumulated `a`-prefix `γ`. -/
def liftSubtree {n d : ℕ} (ρ : Restriction n) (isOr : Bool) :
    CanonTree n → RegFormula n d → OrdRestr n → (OrdRestr n → CanonTree n) → CanonTree n
  | .leaf, _, γ, cont => cont γ
  | .fix v b next, G, γ, cont =>
      .fix v b (liftSubtree ρ isOr next (G.restrict (singleRestr v b)) (γ ++ [(v, b)]) cont)
  | .branch v lo hi, G, γ, cont =>
      match ρ v with
      | some false =>
          .fix v false (liftSubtree ρ isOr lo
            (G.restrict (singleRestr v false)) (γ ++ [(v, false)]) cont)
      | some true =>
          .fix v true (liftSubtree ρ isOr hi
            (G.restrict (singleRestr v true)) (γ ++ [(v, true)]) cont)
      | none =>
          let G0 := G.restrict (singleRestr v false)
          let G1 := G.restrict (singleRestr v true)
          let loChild :=
            if isConstFun (restrictBool G0.eval ρ) (!isOr) then
              liftSubtree ρ isOr hi G1 (γ ++ [(v, false)]) cont
            else
              liftSubtree ρ isOr lo G0 (γ ++ [(v, false)]) cont
          let hiChild :=
            if isConstFun (restrictBool G1.eval ρ) (!isOr) then
              liftSubtree ρ isOr lo G0 (γ ++ [(v, true)]) cont
            else
              liftSubtree ρ isOr hi G1 (γ ++ [(v, true)]) cont
          .branch v loChild hiChild

/-- First child index `ℓ : Fin cs.length` with `cs[ℓ] ↾ ρ ≢ !isOr`. -/
def firstNonZeroChild {n d : ℕ} (ρ : Restriction n) (isOr : Bool) (cs : List (RegFormula n d)) :
    Option (Fin cs.length) :=
  (List.finRange cs.length).find? (fun ℓ => !(isConstFun (restrictBool (cs.get ℓ).eval ρ) (!isOr)))

/-- Fuel-indexed computable construction of Rossman's canonical tree `T_{ρ₁..ρ_d}(F)` (Def. 19). -/
def canonTreeAux {n : ℕ} : (d : ℕ) → ℕ → RestrChain n d → RegFormula n d → CanonTree n
  | 0, _, _, .const _ => .leaf
  | 0, _, _, .lit l => .branch l.var .leaf .leaf
  | _ + 1, 0, _, _ => .leaf
  | d + 1, fuel + 1, δs, (isOr, cs) =>
      let ρ := chainCum δs
      match firstNonZeroChild ρ isOr cs with
      | none => .leaf
      | some ℓ =>
          let child := cs.get ℓ
          if isConstFun (restrictBool child.eval ρ) isOr then
            .leaf
          else
            let τ := canonTreeAux d child.supp.card (Fin.init δs) child
            liftSubtree ρ isOr τ child []
              (fun γ => canonTreeAux (d + 1) fuel δs
                ((RegFormula.gate isOr cs).restrict (ordToRestr γ)))

/-- **Definition 19 (`T_{ρ₁..ρ_d}(F)`):** Canonical tree of a depth-`d` formula `F` under a
chain `δs : RestrChain n d`. -/
def canonTree {n d : ℕ} (δs : RestrChain n d) (F : RegFormula n d) : CanonTree n :=
  canonTreeAux d F.supp.card δs F

/-- Restricting by `emptyRestr` is the identity on `RegFormula`. -/
theorem RegFormula.restrict_emptyRestr {n : ℕ} :
    ∀ {d : ℕ} (F : RegFormula n d), F.restrict emptyRestr = F
  | 0, .const _ => rfl
  | 0, .lit _ => rfl
  | d + 1, (isOr, cs) => by
      simp only [RegFormula.restrict]
      congr 1
      induction cs with
      | nil => rfl
      | cons c cs' ih =>
          simp only [List.map_cons, RegFormula.restrict_emptyRestr c, ih]

/-- `CanonTree.Valid` depends on `ρ` only through its values on `F.supp`. -/
theorem CanonTree.Valid.congr_restr {n d : ℕ} :
    ∀ {τ : CanonTree n} {ρ₁ ρ₂ : Restriction n} {F : RegFormula n d},
      (∀ w ∈ F.supp, ρ₁ w = ρ₂ w) → τ.Valid ρ₁ F → τ.Valid ρ₂ F
  | .leaf, ρ₁, ρ₂, F, h, ⟨c, hc⟩ => by
      refine ⟨c, fun x => ?_⟩
      rw [← hc x]
      exact RegFormula.eval_eq_of_eq_on_supp F (fun w hw => by simp [completeAssign, h w hw])
  | .fix v b next, ρ₁, ρ₂, F, h, ⟨hv, hρv, hnext⟩ => by
      refine ⟨hv, by rw [← h v hv]; exact hρv, ?_⟩
      exact hnext.congr_restr (fun w hw => h w (by
        rw [RegFormula.supp_restrict] at hw; exact (Finset.mem_sdiff.mp hw).1))
  | .branch v lo hi, ρ₁, ρ₂, F, h, ⟨hv, hρv, hlo, hhi⟩ => by
      refine ⟨hv, by rw [← h v hv]; exact hρv, ?_, ?_⟩
      · exact hlo.congr_restr (fun w hw => by
          rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
            Finset.mem_singleton] at hw
          simp [Function.update_of_ne hw.2, h w hw.1])
      · exact hhi.congr_restr (fun w hw => by
          rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
            Finset.mem_singleton] at hw
          simp [Function.update_of_ne hw.2, h w hw.1])

/-- Helper: restricting `F0` by `ordToRestr (γ ++ [(v, b)])` equals applying `singleRestr v b`. -/
private theorem restrict_ordToRestr_snoc {n d : ℕ} (F0 : RegFormula n d) (γ : OrdRestr n)
    (v : Fin n) (b : Bool) :
    (F0.restrict (ordToRestr γ)).restrict (singleRestr v b) =
      F0.restrict (ordToRestr (γ ++ [(v, b)])) := by
  rw [RegFormula.restrict_restrict, ordToRestr_append]
  rfl

/-- Helper: restricting by `singleRestr v b` strictly shrinks `supp.card` when `v ∈ F.supp`. -/
private theorem supp_card_restrict_singleRestr_lt {n d : ℕ} {F : RegFormula n d} {v : Fin n}
    (hv : v ∈ F.supp) (b : Bool) :
    (F.restrict (singleRestr v b)).supp.card < F.supp.card := by
  rw [RegFormula.supp_restrict, restrDom_singleRestr,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), Finset.card_singleton]
  have hpos : 0 < F.supp.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- Helper: if `F0` is restricted by `γ` then `singleRestr v b` with `v ∈ (F0 ↾ γ).supp`,
its support is strictly smaller than `F0.supp.card`. -/
private theorem supp_card_restrict_snoc_lt {n d : ℕ} {F0 : RegFormula n d} {γ : OrdRestr n}
    {v : Fin n} (hv : v ∈ (F0.restrict (ordToRestr γ)).supp) (b : Bool) :
    (F0.restrict (ordToRestr (γ ++ [(v, b)]))).supp.card < F0.supp.card := by
  rw [← restrict_ordToRestr_snoc]
  have hlt := supp_card_restrict_singleRestr_lt hv b
  have hle : (F0.restrict (ordToRestr γ)).supp.card ≤ F0.supp.card := by
    rw [RegFormula.supp_restrict]; exact Finset.card_le_card Finset.sdiff_subset
  exact lt_of_lt_of_le hlt hle

/-- Helper: `liftSubtree` validity invariant (Definition 19 Case (iii)). -/
private theorem liftSubtree_valid {n d : ℕ} (isOr : Bool) :
    ∀ (τ : CanonTree n) (ρ_prev ρ_d ρ_cur : Restriction n) (G : RegFormula n d)
      (F0 : RegFormula n (d + 1)) (γ : OrdRestr n) (cont : OrdRestr n → CanonTree n),
      (∀ w ∈ G.supp, ∀ b, ρ_prev w = some b → ρ_d w = some b) →
      (∀ w ∈ G.supp, ρ_cur w = ρ_d w) →
      (∀ w ∈ (F0.restrict (ordToRestr γ)).supp, ρ_cur w = ρ_d w) →
      τ.Valid ρ_prev G →
      G.supp ⊆ (F0.restrict (ordToRestr γ)).supp →
      (∃ x : Fin n → Bool, restrictBool G.eval ρ_d x = isOr) →
      ((∃ c : Bool, ∀ x : Fin n → Bool, restrictBool G.eval ρ_d x = c) →
        (F0.restrict (ordToRestr γ)).supp.card < F0.supp.card) →
      (∀ γ' : OrdRestr n,
        (F0.restrict (ordToRestr γ')).supp.card < F0.supp.card →
        (cont γ').Valid ρ_d (F0.restrict (ordToRestr γ'))) →
      (liftSubtree ρ_d isOr τ G γ cont).Valid ρ_cur (F0.restrict (ordToRestr γ))
  | .leaf, ρ_prev, ρ_d, ρ_cur, G, F0, γ, cont, hprev_d, _, hcurF, ⟨c, hc⟩, _, _, hprog, hcont => by
      simp only [liftSubtree]
      have hconst_d : ∀ x : Fin n → Bool, restrictBool G.eval ρ_d x = c := by
        intro x
        have heq : restrictBool G.eval ρ_d x =
            restrictBool G.eval ρ_prev (completeAssign ρ_d x) := by
          apply RegFormula.eval_eq_of_eq_on_supp G
          intro w hw
          cases hp : ρ_prev w with
          | none => simp [completeAssign, hp]
          | some b =>
              have hd := hprev_d w hw b hp
              simp [completeAssign, hp, hd]
        rw [heq, hc]
      exact (hcont γ (hprog ⟨c, hconst_d⟩)).congr_restr (fun w hw => (hcurF w hw).symm)
  | .fix v b next, ρ_prev, ρ_d, ρ_cur, G, F0, γ, cont,
      hprev_d, hcurG, hcurF, ⟨hvG, hρpv, hnext⟩, hsub, hsat, _, hcont => by
      have hρdv : ρ_d v = some b := hprev_d v hvG b hρpv
      have hρcurv : ρ_cur v = some b := (hcurG v hvG).trans hρdv
      have hvF : v ∈ (F0.restrict (ordToRestr γ)).supp := hsub hvG
      simp only [liftSubtree, CanonTree.Valid]
      refine ⟨hvF, hρcurv, ?_⟩
      rw [restrict_ordToRestr_snoc]
      refine liftSubtree_valid isOr next ρ_prev ρ_d ρ_cur (G.restrict (singleRestr v b))
        F0 (γ ++ [(v, b)]) cont ?_ ?_ ?_ hnext ?_ ?_ ?_ hcont
      · intro w hw; rw [RegFormula.supp_restrict] at hw
        exact hprev_d w (Finset.mem_sdiff.mp hw).1
      · intro w hw; rw [RegFormula.supp_restrict] at hw
        exact hcurG w (Finset.mem_sdiff.mp hw).1
      · intro w hw; rw [← restrict_ordToRestr_snoc, RegFormula.supp_restrict] at hw
        exact hcurF w (Finset.mem_sdiff.mp hw).1
      · intro w hw; rw [← restrict_ordToRestr_snoc, RegFormula.supp_restrict]
        rw [RegFormula.supp_restrict] at hw
        exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
      · obtain ⟨x, hx⟩ := hsat
        exact ⟨x, by rwa [restrictBool, eval_restrict_singleRestr_of_eq hρdv G x]⟩
      · intro _; exact supp_card_restrict_snoc_lt hvF b
  | .branch v lo hi, ρ_prev, ρ_d, ρ_cur, G, F0, γ, cont,
      hprev_d, hcurG, hcurF, ⟨hvG, hρpv, hlo, hhi⟩, hsub, hsat, _, hcont => by
      have hvF : v ∈ (F0.restrict (ordToRestr γ)).supp := hsub hvG
      have hsub_supp : ∀ a b : Bool,
          (G.restrict (singleRestr v b)).supp ⊆
            (F0.restrict (ordToRestr (γ ++ [(v, a)]))).supp := by
        intro a b w hw
        rw [← restrict_ordToRestr_snoc, RegFormula.supp_restrict, restrDom_singleRestr]
        rw [RegFormula.supp_restrict, restrDom_singleRestr] at hw
        exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
      have hprev_sub : ∀ b : Bool, ∀ w ∈ (G.restrict (singleRestr v b)).supp, ∀ c,
          Function.update ρ_prev v (some b) w = some c → ρ_d w = some c := by
        intro b w hw c hup
        rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
          Finset.mem_singleton] at hw
        rw [Function.update_of_ne hw.2] at hup
        exact hprev_d w hw.1 c hup
      simp only [liftSubtree]
      cases hρdv : ρ_d v with
      | some b =>
          have hρcurv : ρ_cur v = some b := (hcurG v hvG).trans hρdv
          have hsat_b : ∃ x, restrictBool (G.restrict (singleRestr v b)).eval ρ_d x = isOr := by
            obtain ⟨x, hx⟩ := hsat
            exact ⟨x, by rwa [restrictBool, eval_restrict_singleRestr_of_eq hρdv G x]⟩
          have hcurG_b : ∀ w ∈ (G.restrict (singleRestr v b)).supp, ρ_cur w = ρ_d w := by
            intro w hw; rw [RegFormula.supp_restrict] at hw
            exact hcurG w (Finset.mem_sdiff.mp hw).1
          have hcurF_b : ∀ w ∈ (F0.restrict (ordToRestr (γ ++ [(v, b)]))).supp, ρ_cur w = ρ_d w := by
            intro w hw; rw [← restrict_ordToRestr_snoc, RegFormula.supp_restrict] at hw
            exact hcurF w (Finset.mem_sdiff.mp hw).1
          cases b
          · refine ⟨hvF, hρcurv, ?_⟩
            rw [restrict_ordToRestr_snoc]
            exact liftSubtree_valid isOr lo (Function.update ρ_prev v (some false)) ρ_d ρ_cur
              (G.restrict (singleRestr v false)) F0 (γ ++ [(v, false)]) cont
              (hprev_sub false) hcurG_b hcurF_b hlo (hsub_supp false false) hsat_b
              (fun _ => supp_card_restrict_snoc_lt hvF false) hcont
          · refine ⟨hvF, hρcurv, ?_⟩
            rw [restrict_ordToRestr_snoc]
            exact liftSubtree_valid isOr hi (Function.update ρ_prev v (some true)) ρ_d ρ_cur
              (G.restrict (singleRestr v true)) F0 (γ ++ [(v, true)]) cont
              (hprev_sub true) hcurG_b hcurF_b hhi (hsub_supp true true) hsat_b
              (fun _ => supp_card_restrict_snoc_lt hvF true) hcont
      | none =>
          have hρcurv : ρ_cur v = none := (hcurG v hvG).trans hρdv
          have hcurG_up : ∀ a b : Bool, ∀ w ∈ (G.restrict (singleRestr v b)).supp,
              Function.update ρ_cur v (some a) w = ρ_d w := by
            intro a b w hw
            rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
              Finset.mem_singleton] at hw
            rw [Function.update_of_ne hw.2]; exact hcurG w hw.1
          have hcurF_up : ∀ a : Bool, ∀ w ∈ (F0.restrict (ordToRestr (γ ++ [(v, a)]))).supp,
              Function.update ρ_cur v (some a) w = ρ_d w := by
            intro a w hw
            rw [← restrict_ordToRestr_snoc, RegFormula.supp_restrict, restrDom_singleRestr,
              Finset.mem_sdiff, Finset.mem_singleton] at hw
            rw [Function.update_of_ne hw.2]; exact hcurF w hw.1
          have hsat_alt : ∀ a : Bool,
              isConstFun (restrictBool (G.restrict (singleRestr v a)).eval ρ_d) (!isOr) = true →
              ∃ x, restrictBool (G.restrict (singleRestr v (!a))).eval ρ_d x = isOr := by
            intro a hcz
            have hnot_a := (isConstFun_eq_true _ _).mp hcz
            obtain ⟨x, hx⟩ := hsat
            refine ⟨x, ?_⟩
            have hxv : x v ≠ a := by
              intro hxa
              have h1 : restrictBool (G.restrict (singleRestr v a)).eval ρ_d x =
                  restrictBool G.eval ρ_d x := by
                rw [restrictBool, RegFormula.eval_restrict, restrictBool]
                congr 1; funext i
                by_cases hi' : i = v
                · subst hi'; simp [completeAssign, singleRestr, hρdv, hxa]
                · simp [completeAssign, singleRestr, emptyRestr, hi']
              have hcontra := hnot_a x
              rw [h1, hx] at hcontra
              cases isOr <;> simp at hcontra
            have hxna : x v = !a := by cases hxv' : x v <;> cases a <;> simp_all
            have h2 : restrictBool (G.restrict (singleRestr v (!a))).eval ρ_d x =
                restrictBool G.eval ρ_d x := by
              rw [restrictBool, RegFormula.eval_restrict, restrictBool]
              congr 1; funext i
              by_cases hi' : i = v
              · subst hi'; simp [completeAssign, singleRestr, hρdv, hxna]
              · simp [completeAssign, singleRestr, emptyRestr, hi']
            rw [h2, hx]
          have hsat_same : ∀ a : Bool,
              isConstFun (restrictBool (G.restrict (singleRestr v a)).eval ρ_d) (!isOr) ≠ true →
              ∃ x, restrictBool (G.restrict (singleRestr v a)).eval ρ_d x = isOr := by
            intro a hcz
            by_contra hnone; push Not at hnone
            have hall : ∀ x, restrictBool (G.restrict (singleRestr v a)).eval ρ_d x = !isOr := by
              intro x; have hx := hnone x
              cases hval : restrictBool (G.restrict (singleRestr v a)).eval ρ_d x <;>
                cases isOr <;> simp_all
            exact hcz ((isConstFun_eq_true _ _).mpr hall)
          refine ⟨hvF, hρcurv, ?_, ?_⟩
          · rw [restrict_ordToRestr_snoc]
            by_cases hcz : isConstFun
                (restrictBool (G.restrict (singleRestr v false)).eval ρ_d) (!isOr) = true
            · rw [ite_eq_left hcz]
              exact liftSubtree_valid isOr hi (Function.update ρ_prev v (some true)) ρ_d
                (Function.update ρ_cur v (some false)) (G.restrict (singleRestr v true)) F0
                (γ ++ [(v, false)]) cont (hprev_sub true) (hcurG_up false true)
                (hcurF_up false) hhi (hsub_supp false true) (hsat_alt false hcz)
                (fun _ => supp_card_restrict_snoc_lt hvF false) hcont
            · rw [ite_eq_right hcz]
              exact liftSubtree_valid isOr lo (Function.update ρ_prev v (some false)) ρ_d
                (Function.update ρ_cur v (some false)) (G.restrict (singleRestr v false)) F0
                (γ ++ [(v, false)]) cont (hprev_sub false) (hcurG_up false false)
                (hcurF_up false) hlo (hsub_supp false false) (hsat_same false hcz)
                (fun _ => supp_card_restrict_snoc_lt hvF false) hcont
          · rw [restrict_ordToRestr_snoc]
            by_cases hcz : isConstFun
                (restrictBool (G.restrict (singleRestr v true)).eval ρ_d) (!isOr) = true
            · rw [ite_eq_left hcz]
              exact liftSubtree_valid isOr lo (Function.update ρ_prev v (some false)) ρ_d
                (Function.update ρ_cur v (some true)) (G.restrict (singleRestr v false)) F0
                (γ ++ [(v, true)]) cont (hprev_sub false) (hcurG_up true false)
                (hcurF_up true) hlo (hsub_supp true false) (hsat_alt true hcz)
                (fun _ => supp_card_restrict_snoc_lt hvF true) hcont
            · rw [ite_eq_right hcz]
              exact liftSubtree_valid isOr hi (Function.update ρ_prev v (some true)) ρ_d
                (Function.update ρ_cur v (some true)) (G.restrict (singleRestr v true)) F0
                (γ ++ [(v, true)]) cont (hprev_sub true) (hcurG_up true true)
                (hcurF_up true) hhi (hsub_supp true true) (hsat_same true hcz)
                (fun _ => supp_card_restrict_snoc_lt hvF true) hcont

/-- Helper: `liftSubtree` depends on `cont` only at `γ'` shrinking `F0.supp.card`. -/
private theorem liftSubtree_congr_cont {n d : ℕ} (isOr : Bool) :
    ∀ (τ : CanonTree n) (ρ_prev ρ_d : Restriction n) (G : RegFormula n d)
      (F0 : RegFormula n (d + 1)) (γ : OrdRestr n) (cont₁ cont₂ : OrdRestr n → CanonTree n),
      (∀ w ∈ G.supp, ∀ b, ρ_prev w = some b → ρ_d w = some b) →
      τ.Valid ρ_prev G →
      G.supp ⊆ (F0.restrict (ordToRestr γ)).supp →
      ((∃ c : Bool, ∀ x : Fin n → Bool, restrictBool G.eval ρ_d x = c) →
        (F0.restrict (ordToRestr γ)).supp.card < F0.supp.card) →
      (∀ γ' : OrdRestr n,
        (F0.restrict (ordToRestr γ')).supp.card < F0.supp.card → cont₁ γ' = cont₂ γ') →
      liftSubtree ρ_d isOr τ G γ cont₁ = liftSubtree ρ_d isOr τ G γ cont₂
  | .leaf, ρ_prev, ρ_d, G, F0, γ, cont₁, cont₂, hprev_d, ⟨c, hc⟩, _, hprog, hcont => by
      simp only [liftSubtree]
      have hconst_d : ∀ x : Fin n → Bool, restrictBool G.eval ρ_d x = c := by
        intro x
        have heq : restrictBool G.eval ρ_d x =
            restrictBool G.eval ρ_prev (completeAssign ρ_d x) := by
          apply RegFormula.eval_eq_of_eq_on_supp G
          intro w hw
          cases hp : ρ_prev w with
          | none => simp [completeAssign, hp]
          | some b => simp [completeAssign, hp, hprev_d w hw b hp]
        rw [heq, hc]
      exact hcont γ (hprog ⟨c, hconst_d⟩)
  | .fix v b next, ρ_prev, ρ_d, G, F0, γ, cont₁, cont₂,
      hprev_d, ⟨hvG, _, hnext⟩, hsub, _, hcont => by
      simp only [liftSubtree]; congr 1
      refine liftSubtree_congr_cont isOr next ρ_prev ρ_d (G.restrict (singleRestr v b))
        F0 (γ ++ [(v, b)]) cont₁ cont₂ ?_ hnext ?_ (fun _ => supp_card_restrict_snoc_lt (hsub hvG) b)
        hcont
      · intro w hw; rw [RegFormula.supp_restrict] at hw
        exact hprev_d w (Finset.mem_sdiff.mp hw).1
      · intro w hw; rw [← restrict_ordToRestr_snoc, RegFormula.supp_restrict]
        rw [RegFormula.supp_restrict] at hw
        exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
  | .branch v lo hi, ρ_prev, ρ_d, G, F0, γ, cont₁, cont₂,
      hprev_d, ⟨hvG, _, hlo, hhi⟩, hsub, _, hcont => by
      have hvF : v ∈ (F0.restrict (ordToRestr γ)).supp := hsub hvG
      have hprev_sub : ∀ b : Bool, ∀ w ∈ (G.restrict (singleRestr v b)).supp, ∀ c,
          Function.update ρ_prev v (some b) w = some c → ρ_d w = some c := by
        intro b w hw c hup
        rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
          Finset.mem_singleton] at hw
        rw [Function.update_of_ne hw.2] at hup
        exact hprev_d w hw.1 c hup
      have hsub_supp : ∀ a b : Bool,
          (G.restrict (singleRestr v b)).supp ⊆
            (F0.restrict (ordToRestr (γ ++ [(v, a)]))).supp := by
        intro a b w hw
        rw [← restrict_ordToRestr_snoc, RegFormula.supp_restrict, restrDom_singleRestr]
        rw [RegFormula.supp_restrict, restrDom_singleRestr] at hw
        exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
      simp only [liftSubtree]
      cases hρdv : ρ_d v with
      | some b =>
          cases b
          · simp only [CanonTree.fix.injEq, true_and]
            exact liftSubtree_congr_cont isOr lo (Function.update ρ_prev v (some false)) ρ_d
              (G.restrict (singleRestr v false)) F0 (γ ++ [(v, false)]) cont₁ cont₂
              (hprev_sub false) hlo (hsub_supp false false)
              (fun _ => supp_card_restrict_snoc_lt hvF false) hcont
          · simp only [CanonTree.fix.injEq, true_and]
            exact liftSubtree_congr_cont isOr hi (Function.update ρ_prev v (some true)) ρ_d
              (G.restrict (singleRestr v true)) F0 (γ ++ [(v, true)]) cont₁ cont₂
              (hprev_sub true) hhi (hsub_supp true true)
              (fun _ => supp_card_restrict_snoc_lt hvF true) hcont
      | none =>
          simp only [CanonTree.branch.injEq, true_and]
          constructor
          · split_ifs
            · exact liftSubtree_congr_cont isOr hi (Function.update ρ_prev v (some true)) ρ_d
                (G.restrict (singleRestr v true)) F0 (γ ++ [(v, false)]) cont₁ cont₂
                (hprev_sub true) hhi (hsub_supp false true)
                (fun _ => supp_card_restrict_snoc_lt hvF false) hcont
            · exact liftSubtree_congr_cont isOr lo (Function.update ρ_prev v (some false)) ρ_d
                (G.restrict (singleRestr v false)) F0 (γ ++ [(v, false)]) cont₁ cont₂
                (hprev_sub false) hlo (hsub_supp false false)
                (fun _ => supp_card_restrict_snoc_lt hvF false) hcont
          · split_ifs
            · exact liftSubtree_congr_cont isOr lo (Function.update ρ_prev v (some false)) ρ_d
                (G.restrict (singleRestr v false)) F0 (γ ++ [(v, true)]) cont₁ cont₂
                (hprev_sub false) hlo (hsub_supp true false)
                (fun _ => supp_card_restrict_snoc_lt hvF true) hcont
            · exact liftSubtree_congr_cont isOr hi (Function.update ρ_prev v (some true)) ρ_d
                (G.restrict (singleRestr v true)) F0 (γ ++ [(v, true)]) cont₁ cont₂
                (hprev_sub true) hhi (hsub_supp true true)
                (fun _ => supp_card_restrict_snoc_lt hvF true) hcont

/-- Helper: `firstNonZeroChild` specification. -/
private theorem firstNonZeroChild_none_spec {n d : ℕ} {ρ : Restriction n} {isOr : Bool}
    {cs : List (RegFormula n d)} (h : firstNonZeroChild ρ isOr cs = none) :
    ∀ c ∈ cs, ∀ x : Fin n → Bool, restrictBool c.eval ρ x = !isOr := by
  intro c hc
  obtain ⟨ℓ, rfl⟩ := List.mem_iff_get.mp hc
  have hfind := List.find?_eq_none.mp h ℓ (List.mem_finRange ℓ)
  simpa [List.get_eq_getElem] using hfind

/-- Helper: `firstNonZeroChild = some ℓ` specification. -/
theorem firstNonZeroChild_some_spec {n d : ℕ} {ρ : Restriction n} {isOr : Bool}
    {cs : List (RegFormula n d)} {ℓ : Fin cs.length} (h : firstNonZeroChild ρ isOr cs = some ℓ) :
    (∀ ℓ' : Fin cs.length, ℓ'.val < ℓ.val →
      ∀ x : Fin n → Bool, restrictBool (cs.get ℓ').eval ρ x = !isOr) ∧
    (∃ x : Fin n → Bool, restrictBool (cs.get ℓ).eval ρ x = isOr) := by
  have hpred := List.find?_some h
  refine ⟨?_, ?_⟩
  · intro ℓ' hlt
    rcases List.find?_eq_some_iff_getElem.mp h with ⟨_, j, hj, hj_eq, hbef⟩
    have hjv : j = ℓ.val := by
      have h1 : (List.finRange cs.length)[j]'hj = ⟨j, by simpa using hj⟩ :=
        List.getElem_finRange hj
      rw [h1] at hj_eq
      exact congrArg Fin.val hj_eq
    have hbef' := hbef ℓ'.val (by omega)
    have hget' : (List.finRange cs.length)[ℓ'.val]'(by simp) = ℓ' :=
      List.getElem_finRange _
    rw [hget'] at hbef'
    simpa [List.get_eq_getElem] using hbef'
  · have hnot : ¬ ∀ x : Fin n → Bool, restrictBool (cs.get ℓ).eval ρ x = !isOr := by
      intro hall
      have ht : isConstFun (restrictBool (cs.get ℓ).eval ρ) (!isOr) = true :=
        (isConstFun_eq_true _ _).mpr hall
      rw [ht] at hpred
      cases hpred
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    refine ⟨x, ?_⟩
    cases hval : restrictBool (cs.get ℓ).eval ρ x <;> cases isOr <;> simp_all

/-- Validity of `canonTreeAux` whenever `F.supp.card ≤ fuel`. -/
theorem canonTreeAux_valid {n : ℕ} :
    ∀ (d fuel : ℕ) (δs : RestrChain n d) (F : RegFormula n d),
      F.supp.card ≤ fuel → (canonTreeAux d fuel δs F).Valid (chainCum δs) F
  | 0, _, δs, .const b, _ => by
      simp only [canonTreeAux, CanonTree.Valid]; exact ⟨b, fun _ => rfl⟩
  | 0, _, δs, .lit l, _ => by
      simp only [canonTreeAux, CanonTree.Valid]
      refine ⟨Finset.mem_singleton_self l.var, rfl, ?_, ?_⟩
      · refine ⟨if l.pos then false else true, fun x => ?_⟩
        simp [RegFormula.restrict, RegFormula.eval, restrictBool, singleRestr]
      · refine ⟨if l.pos then true else false, fun x => ?_⟩
        simp [RegFormula.restrict, RegFormula.eval, restrictBool, singleRestr]
  | d + 1, 0, δs, F, hle => by
      simp only [canonTreeAux, CanonTree.Valid]
      have hemp : F.supp = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      refine ⟨F.eval (fun _ => false), fun x => ?_⟩
      exact RegFormula.eval_eq_of_eq_on_supp F (fun v hv => by rw [hemp] at hv; cases hv)
  | d + 1, fuel + 1, δs, (isOr, cs), hle => by
      let F : RegFormula n (d + 1) := RegFormula.gate isOr cs
      change (canonTreeAux (d + 1) (fuel + 1) δs F).Valid (chainCum δs) F
      simp only [F, RegFormula.gate, canonTreeAux]
      cases hfnz : firstNonZeroChild (chainCum δs) isOr cs with
      | none =>
          have hall := firstNonZeroChild_none_spec hfnz
          refine ⟨!isOr, fun x => ?_⟩
          simp only [restrictBool, RegFormula.eval]
          cases isOr
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.all_eq_true]
            intro c hc; exact hall c hc x
          · simp only [↓reduceIte, Bool.not_true, List.any_eq_false]
            intro c hc; exact Bool.eq_false_iff.mp (hall c hc x)
      | some ℓ =>
          dsimp only
          split_ifs with hct
          · have hsat : ∀ x, restrictBool (cs.get ℓ).eval (chainCum δs) x = isOr :=
              (isConstFun_eq_true _ _).mp hct
            refine ⟨isOr, fun x => ?_⟩
            simp only [restrictBool, RegFormula.eval]
            cases isOr
            · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_false]
              exact ⟨cs.get ℓ, List.get_mem cs ℓ, by simpa [restrictBool] using hsat x⟩
            · simp only [↓reduceIte, List.any_eq_true]
              exact ⟨cs.get ℓ, List.get_mem cs ℓ, by simpa [restrictBool] using hsat x⟩
          · have hprev_valid := canonTreeAux_valid d (cs.get ℓ).supp.card (Fin.init δs)
              (cs.get ℓ) (le_refl _)
            have hspec := firstNonZeroChild_some_spec hfnz
            have hnonconst : ¬ ∃ c : Bool, ∀ x,
                restrictBool (cs.get ℓ).eval (chainCum δs) x = c := by
              rintro ⟨c, hc⟩
              obtain ⟨x, hx⟩ := hspec.2
              have hcx := hc x
              rw [hx] at hcx
              subst hcx
              exact hct ((isConstFun_eq_true _ _).mpr hc)
            have hF_eq : F.restrict (ordToRestr ([] : OrdRestr n)) = F :=
              RegFormula.restrict_emptyRestr F
            have hres := liftSubtree_valid isOr
              (canonTreeAux d (cs.get ℓ).supp.card (Fin.init δs) (cs.get ℓ))
              (chainCum (Fin.init δs)) (chainCum δs) (chainCum δs) (cs.get ℓ)
              F [] (fun γ => canonTreeAux (d + 1) fuel δs (F.restrict (ordToRestr γ)))
              (fun w _ b hp => by simp only [chainCum, refineRestr, hp])
              (fun _ _ => rfl) (fun _ _ => rfl) hprev_valid
              (by
                rw [hF_eq]; intro w hw
                exact (RegFormula.mem_supp_gate isOr cs w).mpr ⟨cs.get ℓ, List.get_mem cs ℓ, hw⟩)
              hspec.2 (fun h => absurd h hnonconst)
              (fun γ' hlt => canonTreeAux_valid (d + 1) fuel δs _ (by
                have hle' : F.supp.card ≤ fuel + 1 := hle
                omega))
            rwa [hF_eq] at hres

/-- Helper: zero fuel on depth `d + 1` always produces `.leaf`. -/
@[simp]
private theorem canonTreeAux_succ_zero {n d : ℕ} (δs : RestrChain n (d + 1))
    (F : RegFormula n (d + 1)) :
    canonTreeAux (d + 1) 0 δs F = .leaf := by
  simp [canonTreeAux]

/-- `canonTreeAux` is independent of `fuel` once `F.supp.card ≤ fuel`. -/
theorem canonTreeAux_eq_of_le_fuel {n : ℕ} :
    ∀ (d fuel₁ fuel₂ : ℕ) (δs : RestrChain n d) (F : RegFormula n d),
      F.supp.card ≤ fuel₁ → F.supp.card ≤ fuel₂ →
      canonTreeAux d fuel₁ δs F = canonTreeAux d fuel₂ δs F
  | 0, _, _, _, .const _, _, _ => by simp [canonTreeAux]
  | 0, _, _, _, .lit _, _, _ => by simp [canonTreeAux]
  | d + 1, 0, 0, _, _, _, _ => rfl
  | d + 1, 0, fuel₂ + 1, δs, (isOr, cs), h1, _ => by
      let F : RegFormula n (d + 1) := RegFormula.gate isOr cs
      have hemp : F.supp = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h1)
      change canonTreeAux (d + 1) 0 δs F = canonTreeAux (d + 1) (fuel₂ + 1) δs F
      rw [canonTreeAux_succ_zero]
      simp only [F, RegFormula.gate, canonTreeAux]
      cases hfnz : firstNonZeroChild (chainCum δs) isOr cs with
      | none => rfl
      | some ℓ =>
          dsimp only
          have hcemp : (cs.get ℓ).supp = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]
            intro hw
            have hmem := (RegFormula.mem_supp_gate isOr cs w).mpr ⟨cs.get ℓ, List.get_mem cs ℓ, hw⟩
            rw [hemp] at hmem; cases hmem
          obtain ⟨x0, hx0⟩ := (firstNonZeroChild_some_spec hfnz).2
          have hct : isConstFun (restrictBool (cs.get ℓ).eval (chainCum δs)) isOr = true := by
            apply (isConstFun_eq_true _ _).mpr; intro x
            rw [← hx0]
            exact RegFormula.eval_eq_of_eq_on_supp (cs.get ℓ) (fun v hv => by
              rw [hcemp] at hv; cases hv)
          split_ifs
          rfl
  | d + 1, fuel₁ + 1, 0, δs, F, h1, h2 =>
      (canonTreeAux_eq_of_le_fuel (d + 1) 0 (fuel₁ + 1) δs F h2 h1).symm
  | d + 1, fuel₁ + 1, fuel₂ + 1, δs, (isOr, cs), h1, h2 => by
      let F : RegFormula n (d + 1) := RegFormula.gate isOr cs
      have h1' : F.supp.card ≤ fuel₁ + 1 := h1
      have h2' : F.supp.card ≤ fuel₂ + 1 := h2
      change canonTreeAux (d + 1) (fuel₁ + 1) δs F = canonTreeAux (d + 1) (fuel₂ + 1) δs F
      simp only [F, RegFormula.gate, canonTreeAux]
      cases hfnz : firstNonZeroChild (chainCum δs) isOr cs with
      | none => rfl
      | some ℓ =>
          dsimp only
          split_ifs with hct
          · rfl
          · have hprev_valid := canonTreeAux_valid d (cs.get ℓ).supp.card (Fin.init δs)
              (cs.get ℓ) (le_refl _)
            have hspec := firstNonZeroChild_some_spec hfnz
            have hnonconst : ¬ ∃ c : Bool, ∀ x,
                restrictBool (cs.get ℓ).eval (chainCum δs) x = c := by
              rintro ⟨c, hc⟩
              obtain ⟨x, hx⟩ := hspec.2
              have hcx := hc x; rw [hx] at hcx; subst hcx
              exact hct ((isConstFun_eq_true _ _).mpr hc)
            have hF_eq : F.restrict (ordToRestr ([] : OrdRestr n)) = F :=
              RegFormula.restrict_emptyRestr F
            exact liftSubtree_congr_cont isOr
              (canonTreeAux d (cs.get ℓ).supp.card (Fin.init δs) (cs.get ℓ))
              (chainCum (Fin.init δs)) (chainCum δs) (cs.get ℓ) F [] _ _
              (fun w _ b hp => by simp only [chainCum, refineRestr, hp])
              hprev_valid
              (by
                rw [hF_eq]; intro w hw
                exact (RegFormula.mem_supp_gate isOr cs w).mpr ⟨cs.get ℓ, List.get_mem cs ℓ, hw⟩)
              (fun h => absurd h hnonconst)
              (fun γ' hlt => canonTreeAux_eq_of_le_fuel (d + 1) fuel₁ fuel₂ δs _
                (by dsimp only [F, RegFormula.gate] at h1' h2' hlt; omega)
                (by dsimp only [F, RegFormula.gate] at h1' h2' hlt; omega))

/-- Clean fuel-free unfolding equation for `canonTree` at depth `d + 1` (Definition 19). -/
theorem canonTree_unfold_gate {n d : ℕ} (δs : RestrChain n (d + 1)) (isOr : Bool)
    (cs : List (RegFormula n d)) :
    canonTree δs (RegFormula.gate isOr cs) =
      match firstNonZeroChild (chainCum δs) isOr cs with
      | none => .leaf
      | some ℓ =>
          let child := cs.get ℓ
          if isConstFun (restrictBool child.eval (chainCum δs)) isOr then
            .leaf
          else
            liftSubtree (chainCum δs) isOr (canonTree (Fin.init δs) child) child []
              (fun γ => canonTree δs ((RegFormula.gate isOr cs).restrict (ordToRestr γ))) := by
  let F : RegFormula n (d + 1) := RegFormula.gate isOr cs
  have hEq := canonTreeAux_eq_of_le_fuel (d + 1) F.supp.card (F.supp.card + 1) δs F
    (le_refl _) (Nat.le_succ _)
  change canonTreeAux (d + 1) F.supp.card δs F = _
  rw [hEq]
  simp only [F, RegFormula.gate, canonTreeAux]
  cases hfnz : firstNonZeroChild (chainCum δs) isOr cs with
  | none => rfl
  | some ℓ =>
      dsimp only
      split_ifs with hct
      · rfl
      · have hprev_valid := canonTreeAux_valid d (cs.get ℓ).supp.card (Fin.init δs)
          (cs.get ℓ) (le_refl _)
        have hspec := firstNonZeroChild_some_spec hfnz
        have hnonconst : ¬ ∃ c : Bool, ∀ x,
            restrictBool (cs.get ℓ).eval (chainCum δs) x = c := by
          rintro ⟨c, hc⟩
          obtain ⟨x, hx⟩ := hspec.2
          have hcx := hc x; rw [hx] at hcx; subst hcx
          exact hct ((isConstFun_eq_true _ _).mpr hc)
        have hF_eq : F.restrict (ordToRestr ([] : OrdRestr n)) = F :=
          RegFormula.restrict_emptyRestr F
        exact liftSubtree_congr_cont isOr
          (canonTreeAux d (cs.get ℓ).supp.card (Fin.init δs) (cs.get ℓ))
          (chainCum (Fin.init δs)) (chainCum δs) (cs.get ℓ) F [] _ _
          (fun w _ b hp => by simp only [chainCum, refineRestr, hp])
          hprev_valid
          (by
            rw [hF_eq]; intro w hw
            exact (RegFormula.mem_supp_gate isOr cs w).mpr ⟨cs.get ℓ, List.get_mem cs ℓ, hw⟩)
          (fun h => absurd h hnonconst)
          (fun γ' hlt => canonTreeAux_eq_of_le_fuel (d + 1) _ _ δs _ (Nat.le_of_lt hlt) (le_refl _))

/-- **Lemma 20 (Rossman 2019, Validity Invariant):** For every depth-`d` formula `F` and restriction
chain `δs`, `canonTree δs F` is nonempty and satisfies `CanonTree.Valid (chainCum δs) F`. -/
theorem rossman19_lemma20_canonTree_valid {n d : ℕ} (δs : RestrChain n d) (F : RegFormula n d) :
    1 ≤ (canonTree δs F).branchCount ∧ (canonTree δs F).Valid (chainCum δs) F :=
  ⟨(canonTree δs F).branchCount_pos, canonTreeAux_valid d F.supp.card δs F (le_refl _)⟩

/-- **Lemma 22 (Rossman 2019):** `T*_{ρ₁..ρ_d}(F)` computes `F ↾ ρ_d` with decision-tree depth
`(canonTree δs F).starDepth`, hence `dtDepth (restrictBool F.eval (chainCum δs)) ≤ starDepth`. -/
theorem rossman19_lemma22_canonDTree {n d : ℕ} (δs : RestrChain n d) (F : RegFormula n d) :
    ((canonTree δs F).toDTree F.eval (chainCum δs)).eval = restrictBool F.eval (chainCum δs) ∧
      dtDepth (restrictBool F.eval (chainCum δs)) ≤ (canonTree δs F).starDepth :=
  ⟨CanonTree.toDTree_eval_of_valid (rossman19_lemma20_canonTree_valid δs F).2,
    dtDepth_le_starDepth_of_valid (rossman19_lemma20_canonTree_valid δs F).2⟩


end PNP.Rossman19CriticalityDTSizeCore
