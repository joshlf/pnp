/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.TensorSliceAndPartitionRankCore

/-!
# Croot–Lev–Pach (2017) and Ellenberg–Gijswijt (2017) Cap-Set Bounds

This module proves the general-dimension polynomial-method and slice-rank upper bounds for
three-term arithmetic-progression-free sets in `𝔽_qⁿ` and `ℤ₄ⁿ`, following:

- **Ernie Croot, Vsevolod F. Lev, & Péter Pál Pach**, *"Progression-free sets in `ℤ₄ⁿ` are
  exponentially small"*, *Annals of Mathematics* 185(1):331–337 (2017),
  `doi:10.4007/annals.2017.185.1.7`, and
- **Jordan S. Ellenberg & Dion Gijswijt**, *"On large subsets of `𝔽_qⁿ` with no three-term
  arithmetic progression"*, *Annals of Mathematics* 185(1):339–343 (2017),
  `doi:10.4007/annals.2017.185.1.8`,

together with Terence Tao's symmetric slice-rank formulation (2016) built in
`PNP.TensorSliceAndPartitionRankCore`.

## Prior Formalization Credits

This module establishes general-`n`, general-`q` exponential upper bounds (complementing, not
duplicating, prior Lean 4 formalizations):
- `google-deepmind/formal-papers` (`91adefe6`, 2026-12-05, `SliceRank.lean`, `PartitionRank.lean`,
  `CrootLevPach.lean`): concurrent independent Lean 4 formalizations of slice/partition rank and
  Croot–Lev–Pach. Our non-duplicated deltas here include the `ℤ₄ⁿ` `2`-torsion separation
  (`x ≠ y` exact `2ⁿ` vs. `x ≠ z` exponential `< 3.78ⁿ` and `ℤ₄²` `4` vs. `6`), the zero-calculus
  general-`q` exponential base `c < q`, and reusable `sliceRank_bounded_monomial_sum_le` bridges
  to `EGOW` `SubadditiveMeasure`, Naslund–Sawin sunflowers, Naslund `k`-right corners, and the
  Alon–Shpilka–Umans matrix-multiplication barrier.
- `atlas-lean` (`CapSetDimThree`, `CapSetDimFour`): exact finite cap-set maxima `9` in `𝔽₃³` and
  `20` in `𝔽₃⁴`.
- `cslib-frontier` (`SumsetCover`): `q = 2` sumset-cover polynomial-method formalization.
- `mathlib4` (`Mathlib.Combinatorics.Nullstellensatz`, `Mathlib.NumberTheory.ChevalleyWarning`):
  Alon's Combinatorial Nullstellensatz (`doi:10.1017/s0963548398003411`) and Chevalley–Warning.

## Main Definitions & Theorems

1. **Bounded-Degree Monomial Counts & Saddle-Point Bounds (`Section 1`):**
   - `boundedExps q n d`, `egMonomialCount q n d`, and `binomSum n d` (`egMonomialCount 2 n d =
     binomSum n d`).
   - `egMonomialCount_mul_pow_le`: generating-function bound
     `egMonomialCount q n d * t^d ≤ (∑ j : Fin q, t^j)^n` for `0 < t ≤ 1`.
   - `egMonomialCount_three_cubed_le` (`5625^n * M(3, n, 2n/3)^3 ≤ 117649^n`),
     `egMonomialCount_three_real_le` (`≤ 2.756^n`), `exists_eg_base_lt_card` (strict exponential
     saving `c < q` for every `q ≥ 2`), and `binomSum_div_three_real_le` (`≤ (3 / 2^{2/3})^n`).
2. **General-`n`, General-`q` Ellenberg–Gijswijt Theorem (`Section 2`):**
   - Reusable `sliceRank_bounded_monomial_sum_le` for trivariate bounded-degree polynomial tensors.
   - `ellenberg_gijswijt_exact`: `A.card ≤ 3 * egMonomialCount q n (n * (q - 1) / 3)` over every
     finite field `F` with `(2 : F) ≠ 0`.
   - `ellenberg_gijswijt_general_q_exp` (strict exponential base `c < q`) and
     `ellenberg_gijswijt_f3_exp` (`|A| ≤ 3 * 2.756^n` in `𝔽₃ⁿ`).
3. **General-`n` Croot–Lev–Pach Theorem with `2`-Torsion Scoping (`Section 3`):**
   - Explicitly distinguishes `IsThreeAPFreeZ4Strong` (`x + z = 2 y → x = y`, ruling out
     2-torsion pairs `(x, y, x)` with `x = y + 2v`) from `IsThreeAPFreeZ4Distinct`
     (`x + z = 2 y → x = z`, ruling out three pairwise distinct elements in 3AP).
   - `clp_z4_strong_card_le_two_pow` (sharp `|A| ≤ 2^n`, achieved by `{0, 1}^n`).
   - `clp_z4_distinct_coset_poly_bound` and `clp_z4_distinct_exp_bound`: general-`n` polynomial
     method over `𝔽₂` proving `|A|^3 ≤ 27 * 54^n` (`|A| ≤ 3 * (3 * 2^{1/3})^n ≪ 4^n`).
4. **Exact Small-Dimension Witnesses (`Section 4`):**
   - Exact cap-set maxima in `𝔽₃¹`, `𝔽₃²`, `𝔽₃³` (`2, 4, 9`).
   - Exact `ℤ₄²` 2-torsion separation (`max(x ≠ y) = 4` vs. `max(distinct x, y, z) = 6`).
-/

namespace PNP.CrootLevPachEllenbergGijswijtCapSet

open scoped BigOperators
open PNP.TensorSliceAndPartitionRankCore

/-! ## Section 1: Bounded-Degree Monomial Spaces and Saddle-Point Inequalities -/

/-- The `Finset` of exponent vectors `α : Fin n → Fin q` with coordinate sum at most `d`. -/
def boundedExps (q n d : Nat) : Finset (Fin n → Fin q) :=
  Finset.univ.filter (fun α : Fin n → Fin q => ∑ i : Fin n, (α i).val ≤ d)

/-- The number `M(q, n, d)` of monomials in `n` variables of individual degree `< q` and
total degree `≤ d`. -/
def egMonomialCount (q n d : Nat) : Nat :=
  (boundedExps q n d).card

/-- Partial binomial sum `∑_{j=0}^d C(n, j)`. -/
def binomSum (n d : Nat) : Nat :=
  ∑ j ∈ Finset.range (d + 1), Nat.choose n j

/-- `egMonomialCount` is monotone in the degree bound `d`. -/
theorem egMonomialCount_mono {q n d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    egMonomialCount q n d₁ ≤ egMonomialCount q n d₂ := by
  unfold egMonomialCount boundedExps
  exact Finset.card_le_card fun α hα =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ α, (Finset.mem_filter.mp hα).2.trans h⟩

/-- `binomSum` is monotone in `d`. -/
theorem binomSum_mono {n d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    binomSum n d₁ ≤ binomSum n d₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

/-- Exact cardinality of subsets of `Fin n` of size at most `d` equals `binomSum n d`. -/
theorem card_powerset_filter_le (n d : Nat) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card = binomSum n d := by
  have hpart : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d) =
      (Finset.range (d + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hle; exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · simp only [binomSum, Finset.card_powersetCard, Finset.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hi hj
    have h1 := (Finset.mem_powersetCard.mp hi).2
    have h2 := (Finset.mem_powersetCard.mp hj).2
    exact hij (h1.symm.trans h2)

/-- Exact identity `egMonomialCount 2 n d = binomSum n d`. -/
theorem egMonomialCount_two_eq_binomSum (n d : Nat) :
    egMonomialCount 2 n d = binomSum n d := by
  rw [← card_powerset_filter_le n d]
  unfold egMonomialCount boundedExps
  refine Finset.card_bij (fun α _ => Finset.univ.filter (fun i : Fin n => (α i).val = 1)) ?_ ?_ ?_
  · intro α hα
    have hsum : ∑ i : Fin n, (α i).val ≤ d := (Finset.mem_filter.mp hα).2
    have hcard : (Finset.univ.filter (fun i : Fin n => (α i).val = 1)).card =
        ∑ i : Fin n, (α i).val := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : (α i).val < 2 := (α i).isLt
      by_cases h1 : (α i).val = 1
      · simp [h1]
      · have h0 : (α i).val = 0 := by omega
        simp [h0]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard.le.trans hsum⟩
  · intro α₁ _ α₂ _ hEq
    funext i
    have hiff : (α₁ i).val = 1 ↔ (α₂ i).val = 1 := by
      have hm := congrArg (fun S => i ∈ S) hEq
      simpa using hm
    have h1 : (α₁ i).val < 2 := (α₁ i).isLt
    have h2 : (α₂ i).val < 2 := (α₂ i).isLt
    ext
    omega
  · intro S hS
    have hle : S.card ≤ d := (Finset.mem_filter.mp hS).2
    let α : Fin n → Fin 2 := fun i => if i ∈ S then 1 else 0
    have hsum : ∑ i : Fin n, (α i).val = S.card := by
      calc ∑ i : Fin n, (α i).val
          = ∑ i : Fin n, if i ∈ S then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S <;> simp [α, hi]
        _ = S.card := by simp
    refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hsum.le.trans hle⟩, ?_⟩
    ext i
    by_cases hi : i ∈ S <;> simp [α, hi]

/-- Complement symmetry of partial binomial sums:
`binomSum n d + binomSum n (n - d - 1) = 2 ^ n` whenever `d < n`. -/
theorem binomSum_add_compl {n d : Nat} (hd : d < n) :
    binomSum n d + binomSum n (n - d - 1) = 2 ^ n := by
  have hcompl : binomSum n (n - d - 1) = ∑ j ∈ Finset.Ico (d + 1) (n + 1), Nat.choose n j := by
    unfold binomSum
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt := Finset.mem_range.mp hj
      rw [Finset.mem_Ico]; omega
    · intro a ha b hb hEq
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega
    · intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hlt := Finset.mem_range.mp hj
      exact (Nat.choose_symm (by omega : j ≤ n)).symm
  rw [hcompl]
  unfold binomSum
  have hsplit : Finset.range (n + 1) = Finset.range (d + 1) ∪ Finset.Ico (d + 1) (n + 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) (n + 1)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have := Finset.mem_range.mp h1
    have := (Finset.mem_Ico.mp h2).1
    omega
  rw [← Finset.sum_union hdisj, ← hsplit, Nat.sum_range_choose]

/-- **Generating-Function Saddle-Point Inequality (`egMonomialCount_mul_pow_le`):**
For every `q, n, d : Nat` and real `t ∈ (0, 1]`,
`(egMonomialCount q n d : ℝ) * t ^ d ≤ (∑ j : Fin q, t ^ j.val) ^ n`. -/
theorem egMonomialCount_mul_pow_le (q n d : Nat) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (egMonomialCount q n d : ℝ) * t ^ d ≤ (∑ j : Fin q, t ^ j.val) ^ n := by
  have hprod : (∑ j : Fin q, t ^ j.val) ^ n =
      ∑ α : Fin n → Fin q, t ^ (∑ i : Fin n, (α i).val) := by
    calc (∑ j : Fin q, t ^ j.val) ^ n
        = ∏ _i : Fin n, ∑ j : Fin q, t ^ j.val := by simp
      _ = ∑ α : Fin n → Fin q, ∏ i : Fin n, t ^ (α i).val := by
          rw [Fintype.prod_sum]
      _ = ∑ α : Fin n → Fin q, t ^ (∑ i : Fin n, (α i).val) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  calc (egMonomialCount q n d : ℝ) * t ^ d
      = ∑ _α ∈ boundedExps q n d, t ^ d := by
        simp [egMonomialCount]
    _ ≤ ∑ α ∈ boundedExps q n d, t ^ (∑ i : Fin n, (α i).val) := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hle : ∑ i : Fin n, (α i).val ≤ d := (Finset.mem_filter.mp hα).2
        exact pow_le_pow_of_le_one ht0.le ht1 hle
    _ ≤ ∑ α : Fin n → Fin q, t ^ (∑ i : Fin n, (α i).val) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun α => pow_nonneg ht0.le _

/-- Pure natural-number Ellenberg–Gijswijt exponential bound for `q = 3`:
`egMonomialCount 3 n (2 * n / 3) ^ 3 * 5625 ^ n ≤ 117649 ^ n` (using `t = 3 / 5`,
where `117649 / 5625 ≈ 20.9154 < 27 = 3³`). -/
theorem egMonomialCount_three_cubed_le (n : Nat) :
    (egMonomialCount 3 n (2 * n / 3)) ^ 3 * 5625 ^ n ≤ 117649 ^ n := by
  have hgf := egMonomialCount_mul_pow_le 3 n (2 * n / 3) (t := (3 : ℝ) / 5)
    (by norm_num) (by norm_num)
  have hsum : (∑ j : Fin 3, ((3 : ℝ) / 5) ^ j.val) = 49 / 25 := by
    rw [Fin.sum_univ_three]
    norm_num
  rw [hsum] at hgf
  have hcubed : ((egMonomialCount 3 n (2 * n / 3) : ℝ) * ((3 : ℝ) / 5) ^ (2 * n / 3)) ^ 3 ≤
      ((49 / 25 : ℝ) ^ n) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hgf 3
  have hexp_le : 3 * (2 * n / 3) ≤ 2 * n := by omega
  have hpow_le : ((3 : ℝ) / 5) ^ (2 * n) ≤ ((3 : ℝ) / 5) ^ (3 * (2 * n / 3)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le
  have hreal : ((egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3) * ((3 : ℝ) / 5) ^ (2 * n) ≤
      ((49 / 25 : ℝ) ^ n) ^ 3 := by
    calc ((egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3) * ((3 : ℝ) / 5) ^ (2 * n)
        ≤ ((egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3) * ((3 : ℝ) / 5) ^ (3 * (2 * n / 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((egMonomialCount 3 n (2 * n / 3) : ℝ) * ((3 : ℝ) / 5) ^ (2 * n / 3)) ^ 3 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 * n / 3) 3]
      _ ≤ ((49 / 25 : ℝ) ^ n) ^ 3 := hcubed
  have hcast : ((egMonomialCount 3 n (2 * n / 3) ^ 3 * 5625 ^ n : Nat) : ℝ) ≤
      ((117649 ^ n : Nat) : ℝ) := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ (25 ^ 3 : ℝ) ^ n)
    have hlhs : ((egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3 * ((3 : ℝ) / 5) ^ (2 * n)) *
        (25 ^ 3 : ℝ) ^ n = (egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3 * (5625 : ℝ) ^ n := by
      rw [mul_assoc, pow_mul, ← mul_pow]
      congr 2
      norm_num
    have hrhs : ((49 / 25 : ℝ) ^ n) ^ 3 * (25 ^ 3 : ℝ) ^ n = (117649 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]
      congr 1
      norm_num
    linarith
  exact_mod_cast hcast

/-- Real exponential upper bound for `q = 3`:
`(egMonomialCount 3 n (2 * n / 3) : ℝ) ≤ (2.756 : ℝ) ^ n`. -/
theorem egMonomialCount_three_real_le (n : Nat) :
    (egMonomialCount 3 n (2 * n / 3) : ℝ) ≤ (2.756 : ℝ) ^ n := by
  have hnat := egMonomialCount_three_cubed_le n
  have hreal : ((egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3) * (5625 : ℝ) ^ n ≤ (117649 : ℝ) ^ n := by
    exact_mod_cast hnat
  have hpow3 : (egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3 ≤ ((2.756 : ℝ) ^ n) ^ 3 := by
    have hpos : (0 : ℝ) < (5625 : ℝ) ^ n := by positivity
    have h117 : (117649 : ℝ) ^ n ≤ ((2.756 : ℝ) ^ 3 * 5625) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [mul_pow, ← pow_mul, mul_comm 3 n, pow_mul] at h117
    have hmul : (egMonomialCount 3 n (2 * n / 3) : ℝ) ^ 3 * (5625 : ℝ) ^ n ≤
        ((2.756 : ℝ) ^ n) ^ 3 * (5625 : ℝ) ^ n := hreal.trans h117
    exact le_of_mul_le_mul_right hmul hpos
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow3

/-- Pure natural-number binomial saddle-point inequality (`t = 1 / 2`):
`(binomSum n (n / 3)) ^ 3 * 4 ^ n ≤ 27 ^ n`. -/
theorem binomSum_div_three_cubed_le (n : Nat) :
    (binomSum n (n / 3)) ^ 3 * 4 ^ n ≤ 27 ^ n := by
  have hgf := egMonomialCount_mul_pow_le 2 n (n / 3) (t := (1 : ℝ) / 2)
    (by norm_num) (by norm_num)
  rw [egMonomialCount_two_eq_binomSum] at hgf
  have hsum : (∑ j : Fin 2, ((1 : ℝ) / 2) ^ j.val) = 3 / 2 := by
    rw [Fin.sum_univ_two]; norm_num
  rw [hsum] at hgf
  have hcubed : ((binomSum n (n / 3) : ℝ) * ((1 : ℝ) / 2) ^ (n / 3)) ^ 3 ≤ ((3 / 2 : ℝ) ^ n) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hgf 3
  have hexp_le : 3 * (n / 3) ≤ n := by omega
  have hpow_le : ((1 : ℝ) / 2) ^ n ≤ ((1 : ℝ) / 2) ^ (3 * (n / 3)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le
  have hreal : (binomSum n (n / 3) : ℝ) ^ 3 * ((1 : ℝ) / 2) ^ n ≤ ((3 / 2 : ℝ) ^ n) ^ 3 := by
    calc (binomSum n (n / 3) : ℝ) ^ 3 * ((1 : ℝ) / 2) ^ n
        ≤ (binomSum n (n / 3) : ℝ) ^ 3 * ((1 : ℝ) / 2) ^ (3 * (n / 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((binomSum n (n / 3) : ℝ) * ((1 : ℝ) / 2) ^ (n / 3)) ^ 3 := by
          rw [mul_pow, ← pow_mul, mul_comm (n / 3) 3]
      _ ≤ ((3 / 2 : ℝ) ^ n) ^ 3 := hcubed
  have hcast : ((binomSum n (n / 3) ^ 3 * 4 ^ n : Nat) : ℝ) ≤ ((27 ^ n : Nat) : ℝ) := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ n)
    have hlhs : ((binomSum n (n / 3) : ℝ) ^ 3 * ((1 : ℝ) / 2) ^ n) * (8 : ℝ) ^ n =
        (binomSum n (n / 3) : ℝ) ^ 3 * (4 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]; congr 2; norm_num
    have hrhs : ((3 / 2 : ℝ) ^ n) ^ 3 * (8 : ℝ) ^ n = (27 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]; congr 1; norm_num
    linarith
  exact_mod_cast hcast

/-- Exact real exponential bound `(binomSum n (n / 3) : ℝ) ≤ (3 / 2^{2/3}) ^ n`, used both in
Croot–Lev–Pach (`ℤ₄ⁿ`) and in Naslund–Sawin (`𝒫([n])`). -/
theorem binomSum_div_three_real_le (n : Nat) :
    (binomSum n (n / 3) : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
  have hnat := binomSum_div_three_cubed_le n
  have hreal : (binomSum n (n / 3) : ℝ) ^ 3 * (4 : ℝ) ^ n ≤ (27 : ℝ) ^ n := by exact_mod_cast hnat
  have hbase : (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 * 4 = 27 := by
    rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpow3 : (binomSum n (n / 3) : ℝ) ^ 3 ≤ ((3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n) ^ 3 := by
    have hpos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hrhs : (27 : ℝ) ^ n = ((3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n) ^ 3 * (4 : ℝ) ^ n := by
      rw [← hbase, mul_pow, ← pow_mul, mul_comm 3 n, pow_mul]
    rw [hrhs] at hreal
    exact le_of_mul_le_mul_right hreal hpos
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow3

/-- **General-`q` Strict Exponential Saving (`exists_eg_base_lt_card`):**
For every `q ≥ 2`, there exists a real constant `c` with `0 < c < q` such that for all `n : Nat`,
`(egMonomialCount q n (n * (q - 1) / 3) : ℝ) ≤ c ^ n`. -/
theorem exists_eg_base_lt_card {q : Nat} (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ c < (q : ℝ) ∧
      ∀ n : Nat, (egMonomialCount q n (n * (q - 1) / 3) : ℝ) ≤ c ^ n := by
  let S : ℝ → ℝ := fun t => ∑ j : Fin q, t ^ j.val
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1_cast : ((q - 1 : Nat) : ℝ) = (q : ℝ) - 1 := by
    have h1 : 1 ≤ q := by omega
    simpa using Nat.cast_sub (R := ℝ) h1
  have hqm1_pos : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
  let ε : ℝ := 1 / (100 * (q : ℝ) ^ 3)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 100 := by
    dsimp only [ε]
    have hq3 : (1 : ℝ) < (q : ℝ) ^ 3 := by
      have : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) * (q : ℝ) := by ring
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let t : ℝ := 1 - ε
  have ht0 : 0 < t := by dsimp only [t]; linarith
  have ht1 : t < 1 := by dsimp only [t]; linarith
  -- Bernoulli lower bound: `1 - k * ε ≤ (1 - ε)^k`.
  have hbern : ∀ k : Nat, 1 - (k : ℝ) * ε ≤ t ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : (1 - (k : ℝ) * ε) * (1 - ε) ≤ t ^ k * t :=
          mul_le_mul_of_nonneg_right ih ht0.le
        have h2 : 1 - ((k : ℝ) + 1) * ε ≤ (1 - (k : ℝ) * ε) * (1 - ε) := by
          have : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
          nlinarith
        linarith
  -- Quadratic upper bound: `(1 - ε)^j ≤ 1 - j * ε + j^2 * ε^2`.
  have hquad : ∀ j : Nat, t ^ j ≤ 1 - (j : ℝ) * ε + (j : ℝ) ^ 2 * ε ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : t ^ j * t ≤ (1 - (j : ℝ) * ε + (j : ℝ) ^ 2 * ε ^ 2) * (1 - ε) :=
          mul_le_mul_of_nonneg_right ih ht0.le
        have h2 : (1 - (j : ℝ) * ε + (j : ℝ) ^ 2 * ε ^ 2) * (1 - ε) ≤
            1 - ((j : ℝ) + 1) * ε + ((j : ℝ) + 1) ^ 2 * ε ^ 2 := by
          have : 0 ≤ ((j : ℝ) + 1) * ε ^ 2 + (j : ℝ) ^ 2 * ε ^ 3 := by positivity
          nlinarith
        linarith
  -- Sum `j` over `Fin q`: `2 * ∑ j = q * (q - 1)`.
  have hsum_j : 2 * (∑ j : Fin q, (j.val : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) := by
    have hnat : ∀ m : Nat, 2 * (∑ j : Fin m, j.val) = m * (m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Fin.sum_univ_castSucc, mul_add]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          cases m with
          | zero => simp
          | succ m' => simp only [Nat.add_sub_cancel]; ring
    have hcast : ((2 * ∑ j : Fin q, j.val : Nat) : ℝ) = ((q * (q - 1) : Nat) : ℝ) := by
      exact_mod_cast hnat q
    push_cast [hqm1_cast] at hcast
    exact hcast
  -- Bound `∑ j^2 ≤ q^3`.
  have hsum_sq : ∑ j : Fin q, (j.val : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
    calc ∑ j : Fin q, (j.val : ℝ) ^ 2
        ≤ ∑ _j : Fin q, (q : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => by
          have hj : (j.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast j.isLt.le
          nlinarith
      _ = (q : ℝ) ^ 3 := by simp [pow_succ]; ring
  -- Hence `S t ≤ q - q * (q - 1) / 2 * ε + q^3 * ε^2`.
  have hSt_ub : S t ≤ (q : ℝ) * (1 - 5 / 12 * ((q : ℝ) - 1) * ε) := by
    have hsum1 : S t ≤ ∑ j : Fin q, (1 - (j.val : ℝ) * ε + (j.val : ℝ) ^ 2 * ε ^ 2) :=
      Finset.sum_le_sum fun j _ => hquad j.val
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum1
    have h1card : (∑ _j : Fin q, (1 : ℝ)) = (q : ℝ) := by simp
    rw [h1card] at hsum1
    have hq3_mul : (q : ℝ) ^ 3 * ε = 1 / 100 := by
      dsimp only [ε]; field_simp [hqpos.ne']
    have hq2ε : (q : ℝ) ^ 3 * ε ^ 2 ≤ (q : ℝ) * ((q : ℝ) - 1) / 12 * ε := by
      have h1 : (q : ℝ) ^ 3 * ε ^ 2 = (1 / 100) * ε := by
        calc (q : ℝ) ^ 3 * ε ^ 2 = ((q : ℝ) ^ 3 * ε) * ε := by ring
          _ = (1 / 100) * ε := by rw [hq3_mul]
      have h2 : (1 / 100 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / 12 := by nlinarith
      nlinarith
    have hlin : (∑ j : Fin q, (j.val : ℝ)) * ε = (q : ℝ) * ((q : ℝ) - 1) / 2 * ε := by
      linarith [congrArg (· * ε) hsum_j]
    have hsq_term : (∑ j : Fin q, (j.val : ℝ) ^ 2) * ε ^ 2 ≤ (q : ℝ) ^ 3 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_sq (by positivity)
    linarith
  have hSt_pos : 0 < S t := by
    have h0mem : (⟨0, by omega⟩ : Fin q) ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
    have hge : (1 : ℝ) ≤ S t := by
      simpa using Finset.single_le_sum (f := fun j : Fin q => t ^ j.val)
        (fun j _ => pow_nonneg ht0.le j.val) h0mem
    linarith
  have hSt3_lt : (S t) ^ 3 < (q : ℝ) ^ 3 * t ^ (q - 1) := by
    let a : ℝ := 5 / 12 * ((q : ℝ) - 1) * ε
    have ha0 : 0 < a := by positivity
    have ha_small : a < 1 / 100 := by
      dsimp only [a, ε]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hq3 : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) * (q : ℝ) := by ring
      nlinarith
    have h1ma_pos : 0 < 1 - a := by linarith
    have hcube1 : (S t) ^ 3 ≤ ((q : ℝ) * (1 - a)) ^ 3 :=
      pow_le_pow_left₀ hSt_pos.le hSt_ub 3
    have hcube2 : (1 - a) ^ 3 < 1 - ((q : ℝ) - 1) * ε := by
      -- `(1 - a)^3 = 1 - 3a + 3a^2 - a^3 < 1 - 2.9 a < 1 - (q - 1) ε` since `2.9 * 5/12 = 14.5/12 > 1`.
      have ha3 : 0 < a ^ 3 := pow_pos ha0 3
      have hsq : 3 * a ^ 2 < (1 / 10) * a := by nlinarith
      have hlin : (q : ℝ) * ε - ε < (29 / 10) * a := by
        dsimp only [a]; nlinarith
      nlinarith
    have hbern_q : 1 - ((q : ℝ) - 1) * ε ≤ t ^ (q - 1) := by
      simpa [hqm1_cast] using hbern (q - 1)
    have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := pow_pos hqpos 3
    calc (S t) ^ 3 ≤ (q : ℝ) ^ 3 * (1 - a) ^ 3 := by simpa [mul_pow] using hcube1
      _ < (q : ℝ) ^ 3 * (1 - ((q : ℝ) - 1) * ε) := mul_lt_mul_of_pos_left hcube2 hq3_pos
      _ ≤ (q : ℝ) ^ 3 * t ^ (q - 1) := mul_le_mul_of_nonneg_left hbern_q hq3_pos.le
  have hfrac_pos : 0 < (S t) ^ 3 / t ^ (q - 1) := by positivity
  have hfrac_lt : (S t) ^ 3 / t ^ (q - 1) < (q : ℝ) ^ 3 := by
    rw [div_lt_iff₀ (pow_pos ht0 (q - 1))]
    exact hSt3_lt
  let c : ℝ := ((S t) ^ 3 / t ^ (q - 1)) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hfrac_pos _
  have hc_pow3 : c ^ 3 = (S t) ^ 3 / t ^ (q - 1) := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hfrac_pos.le]
    norm_num
  have hc_lt : c < (q : ℝ) := by
    by_contra hge
    push Not at hge
    have : (q : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hqpos.le hge 3
    linarith
  refine ⟨c, hc_pos, hc_lt, fun n => ?_⟩
  have hgf := egMonomialCount_mul_pow_le q n (n * (q - 1) / 3) ht0 ht1.le
  have hcubed : ((egMonomialCount q n (n * (q - 1) / 3) : ℝ) * t ^ (n * (q - 1) / 3)) ^ 3 ≤
      ((S t) ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) hgf 3
  have hexp_le : 3 * (n * (q - 1) / 3) ≤ n * (q - 1) := by omega
  have hpow_le : t ^ (n * (q - 1)) ≤ t ^ (3 * (n * (q - 1) / 3)) :=
    pow_le_pow_of_le_one ht0.le ht1.le hexp_le
  have hmul : (egMonomialCount q n (n * (q - 1) / 3) : ℝ) ^ 3 * t ^ (n * (q - 1)) ≤
      ((S t) ^ 3) ^ n := by
    calc (egMonomialCount q n (n * (q - 1) / 3) : ℝ) ^ 3 * t ^ (n * (q - 1))
        ≤ (egMonomialCount q n (n * (q - 1) / 3) : ℝ) ^ 3 * t ^ (3 * (n * (q - 1) / 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((egMonomialCount q n (n * (q - 1) / 3) : ℝ) * t ^ (n * (q - 1) / 3)) ^ 3 := by
          rw [mul_pow, ← pow_mul, mul_comm (n * (q - 1) / 3) 3]
      _ ≤ ((S t) ^ n) ^ 3 := hcubed
      _ = ((S t) ^ 3) ^ n := by rw [← pow_mul, mul_comm n 3, pow_mul]
  have hpow3_le : (egMonomialCount q n (n * (q - 1) / 3) : ℝ) ^ 3 ≤ (c ^ n) ^ 3 := by
    rw [← pow_mul, mul_comm n 3, pow_mul, hc_pow3, div_pow, le_div_iff₀ (by positivity)]
    rw [← pow_mul, mul_comm (q - 1) n]
    exact hmul
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow3_le

/-! ## Section 2: General-`n`, General-`q` Ellenberg–Gijswijt (2017) Cap-Set Theorem -/

/-- **Reusable Trivariate Bounded-Degree Polynomial Slice-Rank Bound:**
If a 3-tensor `T : KTensor F 3 α` expands as a finite linear combination of monomial products
`∏ i, (ϕ₀ (x 0) i)^(a p i) * ∏ i, (ϕ₁ (x 1) i)^(b p i) * ∏ i, (ϕ₂ (x 2) i)^(e p i)`
with individual degrees `< q` and total degree `|a p| + |b p| + |e p| ≤ D`, then
`sliceRank T ≤ 3 * egMonomialCount q n (D / 3)`. -/
theorem sliceRank_bounded_monomial_sum_le {F α ι : Type*} [CommSemiring F]
    [Fintype α] [DecidableEq α] [DecidableEq ι]
    {q n D : Nat} (I : Finset ι) (c : ι → F)
    (a b e : ι → Fin n → Fin q)
    (hdeg : ∀ p ∈ I,
      (∑ i : Fin n, (a p i).val) + (∑ i : Fin n, (b p i).val) + (∑ i : Fin n, (e p i).val) ≤ D)
    (ϕ₀ ϕ₁ ϕ₂ : α → Fin n → F)
    (T : KTensor F 3 α)
    (hT : ∀ x : Fin 3 → α, T x =
      ∑ p ∈ I, c p *
        (∏ i : Fin n, (ϕ₀ (x 0) i) ^ (a p i).val) *
        (∏ i : Fin n, (ϕ₁ (x 1) i) ^ (b p i).val) *
        (∏ i : Fin n, (ϕ₂ (x 2) i) ^ (e p i).val)) :
    sliceRank (by omega : 1 ≤ 3) T ≤ 3 * egMonomialCount q n (D / 3) := by
  let d := D / 3
  let I₀ : Finset ι := I.filter (fun p => ∑ i : Fin n, (a p i).val ≤ d)
  let I₁ : Finset ι := (I \ I₀).filter (fun p => ∑ i : Fin n, (b p i).val ≤ d)
  let I₂ : Finset ι := (I \ (I₀ ∪ I₁)).filter (fun p => ∑ i : Fin n, (e p i).val ≤ d)
  have hcover : I = I₀ ∪ I₁ ∪ I₂ := by
    ext p
    simp only [Finset.mem_union, I₀, I₁, I₂, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · intro hp
      by_cases ha : ∑ i : Fin n, (a p i).val ≤ d
      · left; left; exact ⟨hp, ha⟩
      · by_cases hb : ∑ i : Fin n, (b p i).val ≤ d
        · left; right; exact ⟨⟨hp, fun h => ha h.2⟩, hb⟩
        · right
          refine ⟨⟨hp, ?_⟩, ?_⟩
          · rintro (h | h)
            · exact ha h.2
            · exact hb h.2
          · have hsum := hdeg p hp
            dsimp only [d] at ha hb ⊢
            omega
    · rintro ((⟨hp, _⟩ | ⟨⟨hp, _⟩, _⟩) | ⟨⟨hp, _⟩, _⟩) <;> exact hp
  have hd01 : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]; intro p h0 h1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 h0
  have hd012 : Disjoint (I₀ ∪ I₁) I₂ := by
    rw [Finset.disjoint_left]; intro p h01 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h01
  let term : ι → KTensor F 3 α := fun p x =>
    c p * (∏ i : Fin n, (ϕ₀ (x 0) i) ^ (a p i).val) *
      (∏ i : Fin n, (ϕ₁ (x 1) i) ^ (b p i).val) *
      (∏ i : Fin n, (ϕ₂ (x 2) i) ^ (e p i).val)
  let T₀ : KTensor F 3 α := fun x => ∑ p ∈ I₀, term p x
  let T₁ : KTensor F 3 α := fun x => ∑ p ∈ I₁, term p x
  let T₂ : KTensor F 3 α := fun x => ∑ p ∈ I₂, term p x
  have hTsplit : T = T₀ + T₁ + T₂ := by
    funext x
    rw [hT x, hcover, Finset.sum_union hd012, Finset.sum_union hd01]
    rfl
  let B := boundedExps q n d
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  -- Mode-0 grouping for `T₀`.
  have hsr0 : sliceRank (by omega : 1 ≤ 3) T₀ ≤ B.card := by
    rw [sliceRank_le_iff]
    refine ⟨fun j x =>
      (∏ i : Fin n, (ϕ₀ (x 0) i) ^ ((eB j).1 i).val) *
        (∑ p ∈ I₀.filter (fun p => a p = (eB j).1),
          c p * (∏ i : Fin n, (ϕ₁ (x 1) i) ^ (b p i).val) *
            (∏ i : Fin n, (ϕ₂ (x 2) i) ^ (e p i).val)), ?_, ?_⟩
    · intro j
      refine ⟨0, fun u => ∏ i : Fin n, (ϕ₀ u i) ^ ((eB j).1 i).val,
        fun x => ∑ p ∈ I₀.filter (fun p => a p = (eB j).1),
          c p * (∏ i : Fin n, (ϕ₁ (x 1) i) ^ (b p i).val) *
            (∏ i : Fin n, (ϕ₂ (x 2) i) ^ (e p i).val), ?_, fun _ => rfl⟩
      intro x y hxy
      dsimp only
      have h1 : x 1 = y 1 := hxy 1 (by decide)
      have h2 : x 2 = y 2 := hxy 2 (by decide)
      rw [h1, h2]
    · funext x
      simp only [T₀, term, Finset.sum_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := B)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hap : a p = (eB j).1 := (Finset.mem_filter.mp hp).2
      rw [hap]; ring
  -- Mode-1 grouping for `T₁`.
  have hsr1 : sliceRank (by omega : 1 ≤ 3) T₁ ≤ B.card := by
    rw [sliceRank_le_iff]
    refine ⟨fun j x =>
      (∏ i : Fin n, (ϕ₁ (x 1) i) ^ ((eB j).1 i).val) *
        (∑ p ∈ I₁.filter (fun p => b p = (eB j).1),
          c p * (∏ i : Fin n, (ϕ₀ (x 0) i) ^ (a p i).val) *
            (∏ i : Fin n, (ϕ₂ (x 2) i) ^ (e p i).val)), ?_, ?_⟩
    · intro j
      refine ⟨1, fun u => ∏ i : Fin n, (ϕ₁ u i) ^ ((eB j).1 i).val,
        fun x => ∑ p ∈ I₁.filter (fun p => b p = (eB j).1),
          c p * (∏ i : Fin n, (ϕ₀ (x 0) i) ^ (a p i).val) *
            (∏ i : Fin n, (ϕ₂ (x 2) i) ^ (e p i).val), ?_, fun _ => rfl⟩
      intro x y hxy
      dsimp only
      have h0 : x 0 = y 0 := hxy 0 (by decide)
      have h2 : x 2 = y 2 := hxy 2 (by decide)
      rw [h0, h2]
    · funext x
      simp only [T₁, term, Finset.sum_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := B)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hbp : b p = (eB j).1 := (Finset.mem_filter.mp hp).2
      rw [hbp]; ring
  -- Mode-2 grouping for `T₂`.
  have hsr2 : sliceRank (by omega : 1 ≤ 3) T₂ ≤ B.card := by
    rw [sliceRank_le_iff]
    refine ⟨fun j x =>
      (∏ i : Fin n, (ϕ₂ (x 2) i) ^ ((eB j).1 i).val) *
        (∑ p ∈ I₂.filter (fun p => e p = (eB j).1),
          c p * (∏ i : Fin n, (ϕ₀ (x 0) i) ^ (a p i).val) *
            (∏ i : Fin n, (ϕ₁ (x 1) i) ^ (b p i).val)), ?_, ?_⟩
    · intro j
      refine ⟨2, fun u => ∏ i : Fin n, (ϕ₂ u i) ^ ((eB j).1 i).val,
        fun x => ∑ p ∈ I₂.filter (fun p => e p = (eB j).1),
          c p * (∏ i : Fin n, (ϕ₀ (x 0) i) ^ (a p i).val) *
            (∏ i : Fin n, (ϕ₁ (x 1) i) ^ (b p i).val), ?_, fun _ => rfl⟩
      intro x y hxy
      dsimp only
      have h0 : x 0 = y 0 := hxy 0 (by decide)
      have h1 : x 1 = y 1 := hxy 1 (by decide)
      rw [h0, h1]
    · funext x
      simp only [T₂, term, Finset.sum_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := B)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hep : e p = (eB j).1 := (Finset.mem_filter.mp hp).2
      rw [hep]; ring
  rw [hTsplit]
  have h1 := sliceRank_add_le (by omega : 1 ≤ 3) (T₀ + T₁) T₂
  have h2 := sliceRank_add_le (by omega : 1 ≤ 3) T₀ T₁
  change sliceRank (by omega : 1 ≤ 3) (T₀ + T₁ + T₂) ≤ 3 * B.card
  omega

/-- Trivariate power expansion: `(u * x + v * y + w * z)^m` expands over `Fin 3 → Fin (m + 1)`
with coordinate sum `≤ m` (in fact `= m`). -/
theorem trilinear_pow_expand {F : Type*} [CommRing F] (u v w : F) (m : Nat) :
    ∃ coeff : (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) → F,
      (∀ t, m < t.1.val + t.2.1.val + t.2.2.val → coeff t = 0) ∧
      ∀ x y z : F, (u * x + v * y + w * z) ^ m =
        ∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
          coeff t * x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val := by
  induction m with
  | zero =>
      refine ⟨fun _ => 1, fun t ht => by
        have h1 := t.1.isLt; have h2 := t.2.1.isLt; have h3 := t.2.2.isLt; omega, fun _ _ _ => ?_⟩
      simp
  | succ m ih =>
      obtain ⟨c, hc0, hce⟩ := ih
      let get : Nat → Nat → Nat → F := fun a b e =>
        if h : a < m + 1 ∧ b < m + 1 ∧ e < m + 1 then c (⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨e, h.2.2⟩) else 0
      let c' : (Fin (m + 2) × Fin (m + 2) × Fin (m + 2)) → F := fun t =>
        (if 0 < t.1.val then u * get (t.1.val - 1) t.2.1.val t.2.2.val else 0) +
        (if 0 < t.2.1.val then v * get t.1.val (t.2.1.val - 1) t.2.2.val else 0) +
        (if 0 < t.2.2.val then w * get t.1.val t.2.1.val (t.2.2.val - 1) else 0)
      have hget0 : ∀ a b e, m < a + b + e → get a b e = 0 := by
        intro a b e hgt
        dsimp only [get]
        by_cases h : a < m + 1 ∧ b < m + 1 ∧ e < m + 1
        · simp only [h]
          exact hc0 (⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨e, h.2.2⟩) hgt
        · simp only [h, ↓reduceDIte]
      refine ⟨c', ?_, ?_⟩
      · intro t hgt
        dsimp only [c']
        have h1 : (if 0 < t.1.val then u * get (t.1.val - 1) t.2.1.val t.2.2.val else 0) = 0 := by
          by_cases h : 0 < t.1.val
          · have hgt1 : m < (t.1.val - 1) + t.2.1.val + t.2.2.val := by omega
            simp only [h, ↓reduceIte, hget0 _ _ _ hgt1, mul_zero]
          · simp [h]
        have h2 : (if 0 < t.2.1.val then v * get t.1.val (t.2.1.val - 1) t.2.2.val else 0) = 0 := by
          by_cases h : 0 < t.2.1.val
          · have hgt2 : m < t.1.val + (t.2.1.val - 1) + t.2.2.val := by omega
            simp only [h, ↓reduceIte, hget0 _ _ _ hgt2, mul_zero]
          · simp [h]
        have h3 : (if 0 < t.2.2.val then w * get t.1.val t.2.1.val (t.2.2.val - 1) else 0) = 0 := by
          by_cases h : 0 < t.2.2.val
          · have hgt3 : m < t.1.val + t.2.1.val + (t.2.2.val - 1) := by omega
            simp only [h, ↓reduceIte, hget0 _ _ _ hgt3, mul_zero]
          · simp [h]
        rw [h1, h2, h3, add_zero, add_zero]
      · intro x y z
        rw [pow_succ', hce x y z]
        have hsplit : (u * x + v * y + w * z) *
            (∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
              c t * x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val) =
            (∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
              (u * c t) * x ^ (t.1.val + 1) * y ^ t.2.1.val * z ^ t.2.2.val) +
            (∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
              (v * c t) * x ^ t.1.val * y ^ (t.2.1.val + 1) * z ^ t.2.2.val) +
            (∑ t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
              (w * c t) * x ^ t.1.val * y ^ t.2.1.val * z ^ (t.2.2.val + 1)) := by
          rw [add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun t _ => by rw [pow_succ]; ring
            · refine Finset.sum_congr rfl fun t _ => by rw [pow_succ]; ring
          · refine Finset.sum_congr rfl fun t _ => by rw [pow_succ]; ring
        rw [hsplit]
        simp only [c', add_mul, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · -- Match `x`-shifted sum.
            symm
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun t : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) =>
                0 < t.1.val ∧ t.2.1.val < m + 1 ∧ t.2.2.val < m + 1)]
            have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) =>
                ¬(0 < t.1.val ∧ t.2.1.val < m + 1 ∧ t.2.2.val < m + 1)),
                (if 0 < t.1.val then u * get (t.1.val - 1) t.2.1.val t.2.2.val else 0) *
                  x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              have hnot := (Finset.mem_filter.mp ht).2
              by_cases h1 : 0 < t.1.val
              · have hbad : ¬(t.1.val - 1 < m + 1 ∧ t.2.1.val < m + 1 ∧ t.2.2.val < m + 1) := by
                  rintro ⟨_, h2, h3⟩; exact hnot ⟨h1, h2, h3⟩
                have hg0 : get (t.1.val - 1) t.2.1.val t.2.2.val = 0 := by
                  dsimp only [get]; exact dite_eq_right_iff.mpr (fun hp => (hbad hp).elim)
                simp [h1, hg0]
              · simp [h1]
            rw [hzero, add_zero]
            refine Finset.sum_bij
              (fun t ht => (⟨t.1.val - 1, by have := t.1.isLt; omega⟩,
                ⟨t.2.1.val, (Finset.mem_filter.mp ht).2.2.1⟩,
                ⟨t.2.2.val, (Finset.mem_filter.mp ht).2.2.2⟩)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ ht₁ t₂ ht₂ hEq
              have h1 := (Finset.mem_filter.mp ht₁).2.1
              have h2 := (Finset.mem_filter.mp ht₂).2.1
              have e1 : t₁.1.val - 1 = t₂.1.val - 1 := congrArg (fun s => s.1.val) hEq
              have e2 : t₁.2.1.val = t₂.2.1.val := congrArg (fun s => s.2.1.val) hEq
              have e3 : t₁.2.2.val = t₂.2.2.val := congrArg (fun s => s.2.2.val) hEq
              exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext e2) (Fin.ext e3))
            · intro s _
              have hs1 := s.1.isLt; have hs2 := s.2.1.isLt; have hs3 := s.2.2.isLt
              refine ⟨(⟨s.1.val + 1, by omega⟩, ⟨s.2.1.val, by omega⟩, ⟨s.2.2.val, by omega⟩), ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, hs2, hs3⟩
              · exact Prod.ext (Fin.ext (by simp)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
            · intro t ht
              obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp ht).2
              have hlt1 : t.1.val - 1 < m + 1 := by have := t.1.isLt; omega
              have hadd1 : t.1.val - 1 + 1 = t.1.val := by omega
              simp only [h1, ↓reduceIte, get, hlt1, h2, h3, and_self, ↓reduceDIte, hadd1]
          · -- Match `y`-shifted sum.
            symm
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun t : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) =>
                t.1.val < m + 1 ∧ 0 < t.2.1.val ∧ t.2.2.val < m + 1)]
            have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) =>
                ¬(t.1.val < m + 1 ∧ 0 < t.2.1.val ∧ t.2.2.val < m + 1)),
                (if 0 < t.2.1.val then v * get t.1.val (t.2.1.val - 1) t.2.2.val else 0) *
                  x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              have hnot := (Finset.mem_filter.mp ht).2
              by_cases h2 : 0 < t.2.1.val
              · have hbad : ¬(t.1.val < m + 1 ∧ t.2.1.val - 1 < m + 1 ∧ t.2.2.val < m + 1) := by
                  rintro ⟨h1, _, h3⟩; exact hnot ⟨h1, h2, h3⟩
                have hg0 : get t.1.val (t.2.1.val - 1) t.2.2.val = 0 := by
                  dsimp only [get]; exact dite_eq_right_iff.mpr (fun hp => (hbad hp).elim)
                simp [h2, hg0]
              · simp [h2]
            rw [hzero, add_zero]
            refine Finset.sum_bij
              (fun t ht => (⟨t.1.val, (Finset.mem_filter.mp ht).2.1⟩,
                ⟨t.2.1.val - 1, by have := t.2.1.isLt; omega⟩,
                ⟨t.2.2.val, (Finset.mem_filter.mp ht).2.2.2⟩)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ ht₁ t₂ ht₂ hEq
              have h1 := (Finset.mem_filter.mp ht₁).2.2.1
              have h2 := (Finset.mem_filter.mp ht₂).2.2.1
              have e1 : t₁.1.val = t₂.1.val := congrArg (fun s => s.1.val) hEq
              have e2 : t₁.2.1.val - 1 = t₂.2.1.val - 1 := congrArg (fun s => s.2.1.val) hEq
              have e3 : t₁.2.2.val = t₂.2.2.val := congrArg (fun s => s.2.2.val) hEq
              exact Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext (by omega)) (Fin.ext e3))
            · intro s _
              have hs1 := s.1.isLt; have hs2 := s.2.1.isLt; have hs3 := s.2.2.isLt
              refine ⟨(⟨s.1.val, by omega⟩, ⟨s.2.1.val + 1, by omega⟩, ⟨s.2.2.val, by omega⟩), ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, Nat.succ_pos _, hs3⟩
              · exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext (by simp)) (Fin.ext rfl))
            · intro t ht
              obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp ht).2
              have hlt2 : t.2.1.val - 1 < m + 1 := by have := t.2.1.isLt; omega
              have hadd2 : t.2.1.val - 1 + 1 = t.2.1.val := by omega
              simp only [h2, ↓reduceIte, get, h1, hlt2, h3, and_self, ↓reduceDIte, hadd2]
        · -- Match `z`-shifted sum.
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun t : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) =>
              t.1.val < m + 1 ∧ t.2.1.val < m + 1 ∧ 0 < t.2.2.val)]
          have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) =>
              ¬(t.1.val < m + 1 ∧ t.2.1.val < m + 1 ∧ 0 < t.2.2.val)),
              (if 0 < t.2.2.val then w * get t.1.val t.2.1.val (t.2.2.val - 1) else 0) *
                x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.val = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hnot := (Finset.mem_filter.mp ht).2
            by_cases h3 : 0 < t.2.2.val
            · have hbad : ¬(t.1.val < m + 1 ∧ t.2.1.val < m + 1 ∧ t.2.2.val - 1 < m + 1) := by
                rintro ⟨h1, h2, _⟩; exact hnot ⟨h1, h2, h3⟩
              have hg0 : get t.1.val t.2.1.val (t.2.2.val - 1) = 0 := by
                dsimp only [get]; exact dite_eq_right_iff.mpr (fun hp => (hbad hp).elim)
              simp [h3, hg0]
            · simp [h3]
          rw [hzero, add_zero]
          refine Finset.sum_bij
            (fun t ht => (⟨t.1.val, (Finset.mem_filter.mp ht).2.1⟩,
              ⟨t.2.1.val, (Finset.mem_filter.mp ht).2.2.1⟩,
              ⟨t.2.2.val - 1, by have := t.2.2.isLt; omega⟩)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro t₁ ht₁ t₂ ht₂ hEq
            have h1 := (Finset.mem_filter.mp ht₁).2.2.2
            have h2 := (Finset.mem_filter.mp ht₂).2.2.2
            have e1 : t₁.1.val = t₂.1.val := congrArg (fun s => s.1.val) hEq
            have e2 : t₁.2.1.val = t₂.2.1.val := congrArg (fun s => s.2.1.val) hEq
            have e3 : t₁.2.2.val - 1 = t₂.2.2.val - 1 := congrArg (fun s => s.2.2.val) hEq
            exact Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext e2) (Fin.ext (by omega)))
          · intro s _
            have hs1 := s.1.isLt; have hs2 := s.2.1.isLt; have hs3 := s.2.2.isLt
            refine ⟨(⟨s.1.val, by omega⟩, ⟨s.2.1.val, by omega⟩, ⟨s.2.2.val + 1, by omega⟩), ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hs2, Nat.succ_pos _⟩
            · exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext (by simp)))
          · intro t ht
            obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp ht).2
            have hlt3 : t.2.2.val - 1 < m + 1 := by have := t.2.2.isLt; omega
            have hadd3 : t.2.2.val - 1 + 1 = t.2.2.val := by omega
            simp only [h3, ↓reduceIte, get, h1, h2, hlt3, and_self, ↓reduceDIte, hadd3]

/-- Slice-rank upper bound for the Ellenberg–Gijswijt indicator tensor
`T(x, y, z) = ∏ i, (1 - (u * ϕ₀ x i + v * ϕ₁ y i + w * ϕ₂ z i)^(q - 1))`. -/
theorem sliceRank_egIndicator_le {F α : Type*} [CommRing F]
    [Fintype α] [DecidableEq α] {q n : Nat} (hq : 1 ≤ q)
    (u v w : F) (ϕ₀ ϕ₁ ϕ₂ : α → Fin n → F) :
    sliceRank (by omega : 1 ≤ 3)
      (fun x : Fin 3 → α =>
        ∏ i : Fin n, (1 - (u * ϕ₀ (x 0) i + v * ϕ₁ (x 1) i + w * ϕ₂ (x 2) i) ^ (q - 1))) ≤
      3 * egMonomialCount q n (n * (q - 1) / 3) := by
  have hqm1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  obtain ⟨c₀, hc₀_zero, hc₀_eq⟩ := trilinear_pow_expand u v w (q - 1)
  let Tri := { t : Fin q × Fin q × Fin q // t.1.val + t.2.1.val + t.2.2.val ≤ q - 1 }
  let c₁ : Tri → F := fun t =>
    (if t.1.1.val = 0 ∧ t.1.2.1.val = 0 ∧ t.1.2.2.val = 0 then (1 : F) else 0) -
      c₀ (⟨t.1.1.val, by omega⟩, ⟨t.1.2.1.val, by omega⟩, ⟨t.1.2.2.val, by omega⟩)
  have hfactor : ∀ x y z : F,
      1 - (u * x + v * y + w * z) ^ (q - 1) =
        ∑ t : Tri, c₁ t * x ^ t.1.1.val * y ^ t.1.2.1.val * z ^ t.1.2.2.val := by
    intro x y z
    rw [hc₀_eq x y z]
    simp only [c₁, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · let z0 : Tri := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
      rw [Finset.sum_eq_single z0]
      · simp [z0]
      · intro t _ hne
        have hnot : ¬(t.1.1.val = 0 ∧ t.1.2.1.val = 0 ∧ t.1.2.2.val = 0) := by
          rintro ⟨h1, h2, h3⟩
          apply hne
          exact Subtype.ext (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ z0)).elim
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : Fin (q - 1 + 1) × Fin (q - 1 + 1) × Fin (q - 1 + 1) =>
          s.1.val + s.2.1.val + s.2.2.val ≤ q - 1)]
      have hhi : ∑ s ∈ Finset.univ.filter
          (fun s : Fin (q - 1 + 1) × Fin (q - 1 + 1) × Fin (q - 1 + 1) =>
            ¬(s.1.val + s.2.1.val + s.2.2.val ≤ q - 1)),
          c₀ s * x ^ s.1.val * y ^ s.2.1.val * z ^ s.2.2.val = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hgt : q - 1 < s.1.val + s.2.1.val + s.2.2.val := by
          have := (Finset.mem_filter.mp hs).2; omega
        rw [hc₀_zero s hgt, zero_mul, zero_mul, zero_mul]
      rw [hhi, add_zero]
      refine Finset.sum_bij
        (fun s hs => ⟨(⟨s.1.val, by omega⟩, ⟨s.2.1.val, by omega⟩, ⟨s.2.2.val, by omega⟩),
          (Finset.mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ _ s₂ _ hEq
        have e1 : s₁.1.val = s₂.1.val := congrArg (fun t : Tri => t.1.1.val) hEq
        have e2 : s₁.2.1.val = s₂.2.1.val := congrArg (fun t : Tri => t.1.2.1.val) hEq
        have e3 : s₁.2.2.val = s₂.2.2.val := congrArg (fun t : Tri => t.1.2.2.val) hEq
        exact Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext e2) (Fin.ext e3))
      · intro t _
        refine ⟨(⟨t.1.1.val, by omega⟩, ⟨t.1.2.1.val, by omega⟩, ⟨t.1.2.2.val, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, ?_⟩
        exact Subtype.ext (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
      · intro _ _; rfl
  refine sliceRank_bounded_monomial_sum_le
    (I := (Finset.univ : Finset (Fin n → Tri)))
    (c := fun p => ∏ i : Fin n, c₁ (p i))
    (a := fun p i => (p i).1.1)
    (b := fun p i => (p i).1.2.1)
    (e := fun p i => (p i).1.2.2)
    (D := n * (q - 1)) ?_ ϕ₀ ϕ₁ ϕ₂ _ ?_
  · intro p _
    calc (∑ i : Fin n, ((p i).1.1).val) + (∑ i : Fin n, ((p i).1.2.1).val) +
          (∑ i : Fin n, ((p i).1.2.2).val)
        = ∑ i : Fin n, (((p i).1.1).val + ((p i).1.2.1).val + ((p i).1.2.2).val) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin n, (q - 1) := Finset.sum_le_sum fun i _ => (p i).2
      _ = n * (q - 1) := by simp
  · intro x
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.prod_mul_distrib]

/-- A subset `A ⊆ (Fin n → F)` is a **cap set** (3AP-free) if `x + z = 2 • y` in `A` implies
`x = y` (equivalently `x = y ∧ y = z` whenever `(2 : F) ≠ 0`). -/
def IsCapSet {F : Type*} [AddCommMonoid F] [Module Nat F] {n : Nat}
    (A : Finset (Fin n → F)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y

/-- When `F` is a ring, `x + z = 2 • y` and `x = y` automatically implies `y = z`. -/
theorem isCapSet_iff_all_eq {F : Type*} [AddCommGroup F] {n : Nat} (A : Finset (Fin n → F)) :
    IsCapSet A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z := by
  constructor
  · intro hA x hx y hy z hz h3
    have hxy := hA x hx y hy z hz h3
    refine ⟨hxy, ?_⟩
    subst hxy
    have h2 : x + x = 2 • x := (two_nsmul x).symm
    rw [← h2] at h3
    exact (add_left_cancel h3).symm
  · intro h x hx y hy z hz h3
    exact (h x hx y hy z hz h3).1

/-- **Ellenberg–Gijswijt (2017) Exact Slice-Rank Upper Bound (`ellenberg_gijswijt_exact`):**
For every finite field `F` of cardinality `q` with `(2 : F) ≠ 0`, every dimension `n : Nat`, and
every 3AP-free subset `A : Finset (Fin n → F)`,
`A.card ≤ 3 * egMonomialCount q n (n * (q - 1) / 3)`. -/
theorem ellenberg_gijswijt_exact {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n : Nat} (A : Finset (Fin n → F)) (hA : IsCapSet A) :
    A.card ≤ 3 * egMonomialCount (Fintype.card F) n (n * (Fintype.card F - 1) / 3) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let T : KTensor F 3 A := fun x =>
    ∏ i : Fin n, (1 - (x 0).1 i - (x 2).1 i + 2 * (x 1).1 i |> fun _ =>
      1 - ((1 : F) * (x 0).1 i + (-2 : F) * (x 1).1 i + (1 : F) * (x 2).1 i) ^ (q - 1))
  have hdiag : ∀ a : A, T (fun _ => a) ≠ 0 := by
    intro a
    have hval : T (fun _ => a) = 1 := by
      dsimp only [T]
      refine Finset.prod_eq_one fun i _ => ?_
      have h0 : (1 : F) * a.1 i + (-2 : F) * a.1 i + (1 : F) * a.1 i = 0 := by ring
      rw [h0, zero_pow (by omega : q - 1 ≠ 0), sub_zero]
    rw [hval]
    exact one_ne_zero
  have hoff : ∀ x : Fin 3 → A, (∃ i j : Fin 3, x i ≠ x j) → T x = 0 := by
    intro x hne
    have hnotall : ¬((x 0).1 = (x 1).1 ∧ (x 1).1 = (x 2).1) := by
      rintro ⟨h01, h12⟩
      obtain ⟨i, j, hij⟩ := hne
      apply hij
      apply Subtype.ext
      fin_cases i <;> fin_cases j <;> simp_all
    have hsum_ne : (x 0).1 + (x 2).1 ≠ 2 • (x 1).1 := by
      intro heq
      exact hnotall ((isCapSet_iff_all_eq A).mp hA _ (x 0).2 _ (x 1).2 _ (x 2).2 heq)
    have hex : ∃ i : Fin n, (1 : F) * (x 0).1 i + (-2 : F) * (x 1).1 i + (1 : F) * (x 2).1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hsum_ne
      funext i
      have hi := hall i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination hi
    obtain ⟨i₀, hi₀⟩ := hex
    dsimp only [T]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hfermat : ((1 : F) * (x 0).1 i₀ + (-2 : F) * (x 1).1 i₀ + (1 : F) * (x 2).1 i₀) ^ (q - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one _ hi₀
    rw [hfermat, sub_self]
  have hrank_eq := (rank_eq_card_of_isDiagonal (by omega : 2 ≤ 3) T hdiag hoff).2
  have hsr_le := sliceRank_egIndicator_le (by omega : 1 ≤ q) (1 : F) (-2 : F) (1 : F)
    (fun a : A => a.1) (fun a : A => a.1) (fun a : A => a.1)
  have hcard : Fintype.card A = A.card := Fintype.card_coe A
  have _ := h2
  rw [← hcard, ← hrank_eq]
  exact hsr_le

/-- **General-`q` Ellenberg–Gijswijt Exponential Bound (`ellenberg_gijswijt_general_q_exp`):**
Over every finite field `F` with `(2 : F) ≠ 0`, there exists `0 < c < |F|` such that every cap set
`A ⊆ Fⁿ` has size at most `3 * cⁿ`. -/
theorem ellenberg_gijswijt_general_q_exp (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c < (Fintype.card F : ℝ) ∧
      ∀ (n : Nat) (A : Finset (Fin n → F)), IsCapSet A → (A.card : ℝ) ≤ 3 * c ^ n := by
  obtain ⟨c, hc0, hcq, hbound⟩ := exists_eg_base_lt_card (Fintype.one_lt_card (α := F))
  refine ⟨c, hc0, hcq, fun n A hA => ?_⟩
  have hexact : (A.card : ℝ) ≤ 3 * (egMonomialCount (Fintype.card F) n
      (n * (Fintype.card F - 1) / 3) : ℝ) := by
    exact_mod_cast ellenberg_gijswijt_exact h2 A hA
  linarith [hbound n]

/-- **Ellenberg–Gijswijt (2017) in `𝔽₃ⁿ` (`ellenberg_gijswijt_f3_exp`):**
Every cap set `A ⊆ 𝔽₃ⁿ` satisfies `A.card ≤ 3 * egMonomialCount 3 n (2 * n / 3)`,
`A.card ^ 3 * 5625 ^ n ≤ 27 * 117649 ^ n`, and `(A.card : ℝ) ≤ 3 * (2.756 : ℝ) ^ n`. -/
theorem ellenberg_gijswijt_f3_exp (n : Nat) (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    A.card ≤ 3 * egMonomialCount 3 n (2 * n / 3) ∧
      A.card ^ 3 * 5625 ^ n ≤ 27 * 117649 ^ n ∧
      (A.card : ℝ) ≤ 3 * (2.756 : ℝ) ^ n := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hexact : A.card ≤ 3 * egMonomialCount 3 n (2 * n / 3) := by
    simpa [ZMod.card, mul_comm n 2] using ellenberg_gijswijt_exact h2 A hA
  have hcubed : A.card ^ 3 * 5625 ^ n ≤ 27 * 117649 ^ n := by
    have h1 : A.card ^ 3 ≤ (3 * egMonomialCount 3 n (2 * n / 3)) ^ 3 := Nat.pow_le_pow_left hexact 3
    have h2' := egMonomialCount_three_cubed_le n
    calc A.card ^ 3 * 5625 ^ n
        ≤ (3 * egMonomialCount 3 n (2 * n / 3)) ^ 3 * 5625 ^ n := Nat.mul_le_mul_right _ h1
      _ = 27 * (egMonomialCount 3 n (2 * n / 3) ^ 3 * 5625 ^ n) := by ring
      _ ≤ 27 * 117649 ^ n := Nat.mul_le_mul_left 27 h2'
  have hreal : (A.card : ℝ) ≤ 3 * (2.756 : ℝ) ^ n := by
    have h1 : (A.card : ℝ) ≤ 3 * (egMonomialCount 3 n (2 * n / 3) : ℝ) := by exact_mod_cast hexact
    linarith [egMonomialCount_three_real_le n]
  exact ⟨hexact, hcubed, hreal⟩

/-! ## Section 3: Croot–Lev–Pach (2017) in `ℤ₄ⁿ` and `2`-Torsion Scoping -/

/-- **Strong (`x ≠ y`) 3AP-freeness in `ℤ₄ⁿ`:** forbids all solutions `x + z = 2 • y` with
`x ≠ y`, including 2-torsion pairs `(x, y, x)` where `x - y` has order `2`. -/
def IsThreeAPFreeZ4Strong {n : Nat} (A : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y

/-- **Pairwise-distinct (`x ≠ z`) 3AP-freeness in `ℤ₄ⁿ` (the Croot–Lev–Pach 2017 condition):**
forbids all three-term arithmetic progressions of three pairwise distinct elements `x, y, z ∈ A`. -/
def IsThreeAPFreeZ4Distinct {n : Nat} (A : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = z

/-- In `ℤ₄ⁿ`, `IsThreeAPFreeZ4Distinct` is equivalent to containing no three pairwise distinct
elements with `x + z = 2 • y`. -/
theorem isThreeAPFreeZ4Distinct_iff_no_distinct {n : Nat} (A : Finset (Fin n → ZMod 4)) :
    IsThreeAPFreeZ4Distinct A ↔
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y := by
  constructor
  · intro hA x hx y hy z hz _ _ hxz h3
    exact hxz (hA x hx y hy z hz h3)
  · intro hA x hx y hy z hz h3
    by_contra hxz
    have hxy : x ≠ y := by
      rintro rfl
      have h2 : x + x = 2 • x := (two_nsmul x).symm
      rw [← h2] at h3
      exact hxz (add_left_cancel h3).symm
    have hyz : y ≠ z := by
      rintro rfl
      have h2 : y + y = 2 • y := (two_nsmul y).symm
      rw [← h2] at h3
      exact hxz (add_right_cancel h3)
    exact hA x hx y hy z hz hxy hyz hxz h3

/-- Low bit (`mod 2`) projection `ℤ₄ⁿ → 𝔽₂ⁿ`. -/
def lowBit {n : Nat} (x : Fin n → ZMod 4) : Fin n → ZMod 2 :=
  fun i => ((x i).val % 2 : Nat)

/-- High bit (`div 2`) projection `ℤ₄ⁿ → 𝔽₂ⁿ`. -/
def highBit {n : Nat} (x : Fin n → ZMod 4) : Fin n → ZMod 2 :=
  fun i => ((x i).val / 2 : Nat)

/-- Recombine `(u, v) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ` into `u + 2 v ∈ ℤ₄ⁿ`. -/
def fromBits {n : Nat} (u v : Fin n → ZMod 2) : Fin n → ZMod 4 :=
  fun i => ((u i).val + 2 * (v i).val : Nat)

/-- Bit decomposition is a bijection `ℤ₄ⁿ ≃ 𝔽₂ⁿ × 𝔽₂ⁿ`. -/
theorem fromBits_lowBit_highBit {n : Nat} (x : Fin n → ZMod 4) :
    fromBits (lowBit x) (highBit x) = x := by
  funext i
  have h : ∀ a : ZMod 4, (((a.val % 2 : Nat) : ZMod 2).val +
      2 * ((a.val / 2 : Nat) : ZMod 2).val : ZMod 4) = a := by decide
  simpa [fromBits, lowBit, highBit] using h (x i)

/-- Left inverse of `fromBits` on low and high bits. -/
theorem lowBit_highBit_fromBits {n : Nat} (u v : Fin n → ZMod 2) :
    lowBit (fromBits u v) = u ∧ highBit (fromBits u v) = v := by
  have h1 : ∀ a b : ZMod 2,
      ((((a.val + 2 * b.val : Nat) : ZMod 4).val % 2 : Nat) : ZMod 2) = a := by decide
  have h2 : ∀ a b : ZMod 2,
      ((((a.val + 2 * b.val : Nat) : ZMod 4).val / 2 : Nat) : ZMod 2) = b := by decide
  exact ⟨funext fun i => h1 (u i) (v i), funext fun i => h2 (u i) (v i)⟩

/-- Exact `2`-torsion characterization in `ℤ₄ⁿ`: `x + x = 2 • y ↔ lowBit x = lowBit y`. -/
theorem double_eq_iff_lowBit_eq {n : Nat} (x y : Fin n → ZMod 4) :
    x + x = 2 • y ↔ lowBit x = lowBit y := by
  have hcoord : ∀ a b : ZMod 4,
      (a + a = 2 • b) ↔ (((a.val % 2 : Nat) : ZMod 2) = ((b.val % 2 : Nat) : ZMod 2)) := by decide
  constructor
  · intro h; funext i; exact (hcoord (x i) (y i)).mp (congrFun h i)
  · intro h; funext i; exact (hcoord (x i) (y i)).mpr (congrFun h i)

/-- **Strong (`x ≠ y`) 2-Torsion Upper Bound (`clp_z4_strong_card_le_two_pow`):**
Every `IsThreeAPFreeZ4Strong` subset `A ⊆ ℤ₄ⁿ` has `A.card ≤ 2 ^ n`, and this bound is sharp
(achieved by `{0, 1}ⁿ`). -/
theorem clp_z4_strong_card_le_two_pow {n : Nat} (A : Finset (Fin n → ZMod 4))
    (hA : IsThreeAPFreeZ4Strong A) :
    A.card ≤ 2 ^ n := by
  have hinj : Set.InjOn lowBit (A : Set (Fin n → ZMod 4)) := by
    intro x hx y hy hlow
    have h2 : x + x = 2 • y := (double_eq_iff_lowBit_eq x y).mpr hlow
    exact hA x hx y hy x hx h2
  calc A.card = (A.image lowBit).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ _
    _ = 2 ^ n := by simp [ZMod.card]

/-- Sharp witness `{0, 1}ⁿ ⊆ ℤ₄ⁿ` achieving `IsThreeAPFreeZ4Strong` with cardinality `2 ^ n`. -/
theorem clp_z4_strong_sharp (n : Nat) :
    ∃ A : Finset (Fin n → ZMod 4), IsThreeAPFreeZ4Strong A ∧ A.card = 2 ^ n := by
  let emb : (Fin n → ZMod 2) → (Fin n → ZMod 4) := fun u => fromBits u 0
  have hinj : Function.Injective emb := by
    intro u₁ u₂ h
    have := congrArg lowBit h
    simpa [emb, (lowBit_highBit_fromBits u₁ 0).1, (lowBit_highBit_fromBits u₂ 0).1] using this
  let A : Finset (Fin n → ZMod 4) := Finset.univ.image emb
  refine ⟨A, ?_, ?_⟩
  · intro x hx y hy z hz h3
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    have hcoord : ∀ a b c : ZMod 2,
        ((a.val + 2 * (0 : ZMod 2).val : Nat) : ZMod 4) +
          ((c.val + 2 * (0 : ZMod 2).val : Nat) : ZMod 4) =
          2 • ((b.val + 2 * (0 : ZMod 2).val : Nat) : ZMod 4) → a = b := by decide
    congr 1
    funext i
    exact hcoord (u i) (v i) (w i) (congrFun h3 i)
  · rw [Finset.card_image_of_injective _ hinj]
    simp [ZMod.card]

/-- Coordinatewise `ℤ₄` addition identity inside a `2 ℤ₄ⁿ`-coset:
`fromBits u x' + fromBits u z' = 2 • y ↔ lowBit y = u + x' + z'`. -/
theorem fromBits_add_eq_two_smul_iff {n : Nat}
    (u x' z' : Fin n → ZMod 2) (y : Fin n → ZMod 4) :
    fromBits u x' + fromBits u z' = 2 • y ↔ lowBit y = u + x' + z' := by
  have hcoord : ∀ (a b c : ZMod 2) (d : ZMod 4),
      (((a.val + 2 * b.val : Nat) : ZMod 4) + ((a.val + 2 * c.val : Nat) : ZMod 4) = 2 • d) ↔
        (((d.val % 2 : Nat) : ZMod 2) = a + b + c) := by decide
  constructor
  · intro h; funext i; exact (hcoord (u i) (x' i) (z' i) (y i)).mp (congrFun h i)
  · intro h; funext i; exact (hcoord (u i) (x' i) (z' i) (y i)).mpr (congrFun h i)

/-- Multilinear monomial `m_S(w) = ∏ i ∈ S, w i` on `𝔽₂ⁿ → 𝔽₂`. -/
def mlMono {n : Nat} (S : Finset (Fin n)) : (Fin n → ZMod 2) → ZMod 2 :=
  fun w => ∏ i ∈ S, w i

/-- Linear independence of the `2ⁿ` multilinear monomials `{mlMono S}` over `𝔽₂`. -/
theorem linearIndependent_mlMono (n : Nat) :
    LinearIndependent (ZMod 2) (fun S : Finset (Fin n) => mlMono S) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let supp : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => g S ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S₀, hS₀, hmin⟩ := Finset.exists_min_image supp Finset.card hsupp_ne
  let indS₀ : Fin n → ZMod 2 := fun i => if i ∈ S₀ then 1 else 0
  have heval := congrFun hg indS₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single S₀] at heval
  · have hmono1 : mlMono S₀ indS₀ = 1 := by
      dsimp only [mlMono, indS₀]
      exact Finset.prod_eq_one fun i hi => by simp [hi]
    rw [hmono1, mul_one] at heval
    exact (Finset.mem_filter.mp hS₀).2 heval
  · intro T _ hTne
    by_cases hTsub : T ⊆ S₀
    · have hcard_lt : T.card < S₀.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩)
      have hgT : g T = 0 := by
        by_contra hnz
        have hle := hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hnz⟩)
        omega
      rw [hgT, zero_mul]
    · rw [Finset.not_subset] at hTsub
      obtain ⟨i, hiT, hiS₀⟩ := hTsub
      have hmono0 : mlMono T indS₀ = 0 := by
        dsimp only [mlMono, indS₀]
        exact Finset.prod_eq_zero hiT (by simp [hiS₀])
      rw [hmono0, mul_zero]
  · intro h; exact (h (Finset.mem_univ S₀)).elim

/-- Helper: every shifted multilinear monomial `mlMono S (u + x + z)` over `𝔽₂` has 2-tensor slice
rank bounded by the subsets of `Fin n` of size `≤ d / 2` when `S.card ≤ d`. More generally, any
linear combination `P ∈ span {mlMono S | S.card ≤ d}` gives `M(x, z) = P(u + x + z)` of slice rank
at most `2 * binomSum n (d / 2)` on any `A_u : Finset (Fin n → ZMod 2)`. -/
theorem sliceRank_coset_matrix_le {n d : Nat} (u : Fin n → ZMod 2)
    (A_u : Finset (Fin n → ZMod 2))
    (c : Finset (Fin n) → ZMod 2)
    (hc : ∀ S : Finset (Fin n), d < S.card → c S = 0) :
    sliceRank (by omega : 1 ≤ 2)
      (fun p : Fin 2 → A_u =>
        ∑ S : Finset (Fin n), c S * mlMono S (u + (p 0).1 + (p 1).1)) ≤
      2 * binomSum n (d / 2) := by
  -- Expand each `mlMono S (u + x + z) = ∏ i ∈ S, (u i + x i + z i)` into `c' (S₁, S₂) * mlMono S₁ x * mlMono S₂ z`
  -- where `S₁, S₂ ⊆ S` are disjoint (so `S₁.card + S₂.card ≤ S.card ≤ d`).
  have hexpand_mono : ∀ (S : Finset (Fin n)) (x z : Fin n → ZMod 2),
      mlMono S (u + x + z) =
        ∑ f : S → Fin 3,
          (∏ i : S, if f i = 0 then u i.1 else 1) *
          (∏ i ∈ Finset.univ.filter (fun j : Fin n => ∃ h : j ∈ S, f ⟨j, h⟩ = 1), x i) *
          (∏ i ∈ Finset.univ.filter (fun j : Fin n => ∃ h : j ∈ S, f ⟨j, h⟩ = 2), z i) := by
    intro S x z
    dsimp only [mlMono]
    have hstep : ∏ i ∈ S, (u + x + z) i =
        ∏ i : S, ∑ r : Fin 3, (if r = 0 then u i.1 else if r = 1 then x i.1 else z i.1) := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_three]
      simp only [Pi.add_apply, ↓reduceIte]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [h10, h20, h21, ↓reduceIte]
    rw [hstep, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    -- Split `∏ i : S` into the 3 fibers `f i = 0`, `f i = 1`, `f i = 2`.
    let F0 : Finset S := Finset.univ.filter (fun i : S => f i = 0)
    let F1 : Finset S := Finset.univ.filter (fun i : S => f i = 1)
    let F2 : Finset S := Finset.univ.filter (fun i : S => f i = 2)
    have hd01 : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]; intro i h0 h1
      have c0 := (Finset.mem_filter.mp h0).2; have c1 := (Finset.mem_filter.mp h1).2
      rw [c0] at c1; exact absurd c1 (by decide)
    have hd012 : Disjoint (F0 ∪ F1) F2 := by
      rw [Finset.disjoint_left]; intro i h01 h2
      have c2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have c0 := (Finset.mem_filter.mp h0).2; rw [c0] at c2; exact absurd c2 (by decide)
      · have c1 := (Finset.mem_filter.mp h1).2; rw [c1] at c2; exact absurd c2 (by decide)
    have hunion : (F0 ∪ F1) ∪ F2 = Finset.univ := by
      ext i; simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      match f i with
      | ⟨0, _⟩ => left; left; rfl
      | ⟨1, _⟩ => left; right; rfl
      | ⟨2, _⟩ => right; rfl
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union hd012, Finset.prod_union hd01]
    have hp0 : (∏ i ∈ F0, if f i = 0 then u i.1 else if f i = 1 then x i.1 else z i.1) =
        ∏ i : S, if f i = 0 then u i.1 else 1 := by
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : S => f i = 0)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : S => ¬f i = 0),
          (if f i = 0 then u i.1 else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    have hp1 : (∏ i ∈ F1, if f i = 0 then u i.1 else if f i = 1 then x i.1 else z i.1) =
        ∏ i ∈ Finset.univ.filter (fun j : Fin n => ∃ h : j ∈ S, f ⟨j, h⟩ = 1), x i := by
      refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ hEq; exact Subtype.ext hEq
      · intro j hj
        obtain ⟨hjS, hfj⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩, rfl⟩
      · intro i hi
        have h1 : f i = 1 := (Finset.mem_filter.mp hi).2
        simp [h1]
    have hp2 : (∏ i ∈ F2, if f i = 0 then u i.1 else if f i = 1 then x i.1 else z i.1) =
        ∏ i ∈ Finset.univ.filter (fun j : Fin n => ∃ h : j ∈ S, f ⟨j, h⟩ = 2), z i := by
      refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ hEq; exact Subtype.ext hEq
      · intro j hj
        obtain ⟨hjS, hfj⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩, rfl⟩
      · intro i hi
        have h2 : f i = 2 := (Finset.mem_filter.mp hi).2
        simp [h2]
    rw [hp0, hp1, hp2]
  -- Index all expanded terms by `Σ S : Finset (Fin n), (S → Fin 3)` with `S.card ≤ d`.
  let ι := Σ S : Finset (Fin n), (S → Fin 3)
  let I : Finset ι := Finset.univ.filter (fun q : ι => q.1.card ≤ d)
  let S₁ : ι → Finset (Fin n) := fun q =>
    Finset.univ.filter (fun j : Fin n => ∃ h : j ∈ q.1, q.2 ⟨j, h⟩ = 1)
  let S₂ : ι → Finset (Fin n) := fun q =>
    Finset.univ.filter (fun j : Fin n => ∃ h : j ∈ q.1, q.2 ⟨j, h⟩ = 2)
  let wgt : ι → ZMod 2 := fun q => c q.1 * ∏ i : q.1, if q.2 i = 0 then u i.1 else 1
  have hsum_card : ∀ q ∈ I, (S₁ q).card + (S₂ q).card ≤ d := by
    intro q hq
    have hdisj : Disjoint (S₁ q) (S₂ q) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      obtain ⟨hS, hf1⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨_, hf2⟩ := (Finset.mem_filter.mp h2).2
      rw [hf1] at hf2; exact absurd hf2 (by decide)
    have hsub : S₁ q ∪ S₂ q ⊆ q.1 := by
      intro j hj
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1
      · exact (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hq).2
  have hT_eq : ∀ p : Fin 2 → A_u,
      (∑ S : Finset (Fin n), c S * mlMono S (u + (p 0).1 + (p 1).1)) =
        ∑ q ∈ I, wgt q * mlMono (S₁ q) (p 0).1 * mlMono (S₂ q) (p 1).1 := by
    intro p
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card ≤ d)]
    have hhi : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬S.card ≤ d),
        c S * mlMono S (u + (p 0).1 + (p 1).1) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hgt : d < S.card := by have := (Finset.mem_filter.mp hS).2; omega
      rw [hc S hgt, zero_mul]
    rw [hhi, add_zero]
    have hsigma : ∑ q ∈ I, wgt q * mlMono (S₁ q) (p 0).1 * mlMono (S₂ q) (p 1).1 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
          ∑ f : S → Fin 3, wgt ⟨S, f⟩ * mlMono (S₁ ⟨S, f⟩) (p 0).1 * mlMono (S₂ ⟨S, f⟩) (p 1).1 := by
      have hIeq : I = (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).sigma
          (fun S => (Finset.univ : Finset (S → Fin 3))) := by
        ext p
        rw [Finset.mem_sigma]
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      rw [hIeq, Finset.sum_sigma]
    rw [hsigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hexpand_mono S (p 0).1 (p 1).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [wgt, S₁, S₂, mlMono]
    ring
  -- Split `I` into `I₀ = {q ∈ I | (S₁ q).card ≤ d / 2}` and `I₁ = I \ I₀` (where `(S₂ q).card ≤ d / 2`).
  let I₀ : Finset ι := I.filter (fun q => (S₁ q).card ≤ d / 2)
  let I₁ : Finset ι := I \ I₀
  let B : Finset (Finset (Fin n)) := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d / 2)
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let T₀ : KTensor (ZMod 2) 2 A_u :=
    fun p => ∑ q ∈ I₀, wgt q * mlMono (S₁ q) (p 0).1 * mlMono (S₂ q) (p 1).1
  let T₁ : KTensor (ZMod 2) 2 A_u :=
    fun p => ∑ q ∈ I₁, wgt q * mlMono (S₁ q) (p 0).1 * mlMono (S₂ q) (p 1).1
  have hsplit : (fun p : Fin 2 → A_u =>
      ∑ S : Finset (Fin n), c S * mlMono S (u + (p 0).1 + (p 1).1)) = T₀ + T₁ := by
    funext p
    rw [hT_eq p]
    have hdisj : Disjoint I₀ I₁ := Finset.disjoint_sdiff
    have hunion : I₀ ∪ I₁ = I := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    rw [← hunion, Finset.sum_union hdisj]
    rfl
  have hsr0 : sliceRank (by omega : 1 ≤ 2) T₀ ≤ B.card := by
    rw [sliceRank_le_iff]
    refine ⟨fun j p => mlMono (eB j).1 (p 0).1 *
      (∑ q ∈ I₀.filter (fun q => S₁ q = (eB j).1), wgt q * mlMono (S₂ q) (p 1).1), ?_, ?_⟩
    · intro j
      refine ⟨0, fun a => mlMono (eB j).1 a.1,
        fun p => ∑ q ∈ I₀.filter (fun q => S₁ q = (eB j).1), wgt q * mlMono (S₂ q) (p 1).1,
        ?_, fun _ => rfl⟩
      intro x y hxy; dsimp only; rw [hxy 1 (by decide)]
    · funext p
      simp only [T₀, Finset.sum_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (g := S₁) (t := B)
        (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.mp hq).2]; ring
  have hsr1 : sliceRank (by omega : 1 ≤ 2) T₁ ≤ B.card := by
    rw [sliceRank_le_iff]
    refine ⟨fun j p => mlMono (eB j).1 (p 1).1 *
      (∑ q ∈ I₁.filter (fun q => S₂ q = (eB j).1), wgt q * mlMono (S₁ q) (p 0).1), ?_, ?_⟩
    · intro j
      refine ⟨1, fun a => mlMono (eB j).1 a.1,
        fun p => ∑ q ∈ I₁.filter (fun q => S₂ q = (eB j).1), wgt q * mlMono (S₁ q) (p 0).1,
        ?_, fun _ => rfl⟩
      intro x y hxy; dsimp only; rw [hxy 0 (by decide)]
    · funext p
      simp only [T₁, Finset.sum_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (g := S₂) (t := B) (fun q hq => by
        obtain ⟨hqI, hnot0⟩ := Finset.mem_sdiff.mp hq
        have hgt : ¬(S₁ q).card ≤ d / 2 := fun hle =>
          hnot0 (Finset.mem_filter.mpr ⟨hqI, hle⟩)
        have hsum := hsum_card q hqI
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)]
      rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.mp hq).2]; ring
  rw [hsplit]
  have hadd := sliceRank_add_le (by omega : 1 ≤ 2) T₀ T₁
  have hBcard : B.card = binomSum n (d / 2) := card_powerset_filter_le n (d / 2)
  omega

/-- **Croot–Lev–Pach (2017) General-`n` Coset Polynomial-Method Bound:**
For every `n : Nat`, `d < n`, and pairwise-distinct 3AP-free subset `A ⊆ ℤ₄ⁿ`
(`IsThreeAPFreeZ4Distinct A`),
`A.card ≤ 2 ^ n * (binomSum n (n - d - 1) + 2 * binomSum n (d / 2))`. -/
theorem clp_z4_distinct_coset_poly_bound {n d : Nat} (hd : d < n)
    (A : Finset (Fin n → ZMod 4)) (hA : IsThreeAPFreeZ4Distinct A) :
    A.card ≤ 2 ^ n * (binomSum n (n - d - 1) + 2 * binomSum n (d / 2)) := by
  let B : Finset (Fin n → ZMod 2) := A.image lowBit
  let fiber : (Fin n → ZMod 2) → Finset (Fin n → ZMod 2) :=
    fun u => (A.filter (fun x => lowBit x = u)).image highBit
  have hfiber_card : ∀ u : Fin n → ZMod 2,
      (fiber u).card = (A.filter (fun x => lowBit x = u)).card := by
    intro u
    refine Finset.card_image_of_injOn fun x hx y hy hhi => ?_
    have hlo : lowBit x = lowBit y := by
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    rw [← fromBits_lowBit_highBit x, ← fromBits_lowBit_highBit y, hlo, hhi]
  have hAcard : A.card = ∑ u ∈ B, (fiber u).card := by
    calc A.card = ∑ u ∈ B, (A.filter (fun x => lowBit x = u)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x
            simp only [B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            exact ⟨fun hx => ⟨lowBit x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
          · intro u _ v _ huv
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro x hx hy
            exact huv ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
      _ = ∑ u ∈ B, (fiber u).card := Finset.sum_congr rfl fun u _ => (hfiber_card u).symm
  -- Key coset property: for `u ∈ B` and `x', z' ∈ fiber u`, `u + x' + z' ∈ B → x' = z'`.
  have hcoset_avoid : ∀ u ∈ B, ∀ x' ∈ fiber u, ∀ z' ∈ fiber u, u + x' + z' ∈ B → x' = z' := by
    intro u _ x' hx' z' hz' hsumB
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hxA, hxlo⟩ := Finset.mem_filter.mp hxF
    obtain ⟨hzA, hzlo⟩ := Finset.mem_filter.mp hzF
    obtain ⟨y, hyA, hylo⟩ := Finset.mem_image.mp hsumB
    have h3 : x + z = 2 • y := by
      rw [← fromBits_lowBit_highBit x, ← fromBits_lowBit_highBit z, hxlo, hzlo]
      exact (fromBits_add_eq_two_smul_iff u (highBit x) (highBit z) y).mpr hylo
    have hxz : x = z := hA x hxA y hyA z hzA h3
    rw [hxz]
  -- Consider `V_d = span {mlMono S | S.card ≤ d}` inside `(Fin n → ZMod 2) → ZMod 2`.
  let Deg : Finset (Finset (Fin n)) := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
  let evalDeg : (Deg → ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) :=
    { toFun := fun coeff w => ∑ S : Deg, coeff S * mlMono S.1 w
      map_add' := fun c₁ c₂ => by
        funext w; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext w
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hevalDeg_inj : Function.Injective evalDeg := by
    rw [injective_iff_map_eq_zero]
    intro coeff h0
    let g : Finset (Fin n) → ZMod 2 := fun S => if hS : S ∈ Deg then coeff ⟨S, hS⟩ else 0
    have hsum0 : ∑ S : Finset (Fin n), g S • mlMono S = 0 := by
      funext w
      have hw := congrFun h0 w
      rw [← hw]
      simp only [evalDeg, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S ∈ Deg)]
      have hrest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ∉ Deg),
          g S * mlMono S w = 0 :=
        Finset.sum_eq_zero fun S hS => by simp [g, (Finset.mem_filter.mp hS).2]
      rw [hrest, add_zero]
      have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S ∈ Deg) = Deg := by
        ext S; simp
      rw [hfilt, ← Finset.sum_attach Deg]
      refine Finset.sum_congr rfl fun S _ => by simp [g, S.2]
    have hg0 := Fintype.linearIndependent_iff.mp (linearIndependent_mlMono n) g hsum0
    funext S
    simpa [g, S.2] using hg0 S.1
  -- Subspace `W ≤ (Deg → ZMod 2)` of polynomials vanishing outside `B`.
  let Bc : Finset (Fin n → ZMod 2) := Bᶜ
  let resCompl : (Deg → ZMod 2) →ₗ[ZMod 2] (Bc → ZMod 2) :=
    { toFun := fun coeff w => evalDeg coeff w.1
      map_add' := fun c₁ c₂ => by funext w; exact congrFun (evalDeg.map_add c₁ c₂) w.1
      map_smul' := fun r c => by funext w; exact congrFun (evalDeg.map_smul r c) w.1 }
  let W := LinearMap.ker resCompl
  have hdimW_lb : binomSum n d ≤ Module.finrank (ZMod 2) W + Bᶜ.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resCompl
    have hdom : Module.finrank (ZMod 2) (Deg → ZMod 2) = binomSum n d := by
      rw [Module.finrank_pi, Fintype.card_coe]
      exact card_powerset_filter_le n d
    have hrange : Module.finrank (ZMod 2) (LinearMap.range resCompl) ≤ Bc.card :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_coe])
    change binomSum n d ≤ Module.finrank (ZMod 2) (LinearMap.ker resCompl) + Bc.card
    omega
  -- Every `coeff ∈ W` must vanish on `B_big = {u ∈ B | 2 * binomSum n (d / 2) < (fiber u).card}`.
  let B_big : Finset (Fin n → ZMod 2) := B.filter (fun u => 2 * binomSum n (d / 2) < (fiber u).card)
  have hvanish_big : ∀ coeff ∈ W, ∀ u ∈ B_big, evalDeg coeff u = 0 := by
    intro coeff hW u huBig
    obtain ⟨huB, hbig⟩ := Finset.mem_filter.mp huBig
    by_contra hne
    let cFull : Finset (Fin n) → ZMod 2 := fun S => if hS : S ∈ Deg then coeff ⟨S, hS⟩ else 0
    have hcFull_deg : ∀ S : Finset (Fin n), d < S.card → cFull S = 0 := by
      intro S hgt
      have hnot : S ∉ Deg := by simp [Deg]; omega
      simp [cFull, hnot]
    have heval_eq : ∀ w, evalDeg coeff w = ∑ S : Finset (Fin n), cFull S * mlMono S w := by
      intro w
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S ∈ Deg)]
      have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ∉ Deg),
          cFull S * mlMono S w = 0 :=
        Finset.sum_eq_zero fun S hS => by simp [cFull, (Finset.mem_filter.mp hS).2]
      rw [h0, add_zero]
      have hf : Finset.univ.filter (fun S : Finset (Fin n) => S ∈ Deg) = Deg := by ext S; simp
      rw [hf, ← Finset.sum_attach Deg]
      refine Finset.sum_congr rfl fun S _ => by simp [cFull, S.2]
    let M : KTensor (ZMod 2) 2 (fiber u) :=
      fun p => ∑ S : Finset (Fin n), cFull S * mlMono S (u + (p 0).1 + (p 1).1)
    have hdiag : ∀ a : fiber u, M (fun _ => a) ≠ 0 := by
      intro a
      have hadd2 : u + a.1 + a.1 = u := by
        funext i
        simp only [Pi.add_apply]
        have h2z : ∀ x y : ZMod 2, x + y + y = x := by decide
        exact h2z (u i) (a.1 i)
      dsimp only [M]
      rw [hadd2, ← heval_eq u]
      exact hne
    have hoff : ∀ p : Fin 2 → fiber u, (∃ i j : Fin 2, p i ≠ p j) → M p = 0 := by
      intro p hdiff
      have hp01 : (p 0).1 ≠ (p 1).1 := by
        intro heq
        obtain ⟨i, j, hij⟩ := hdiff
        apply hij; apply Subtype.ext
        fin_cases i <;> fin_cases j <;> simp_all
      have hnotB : u + (p 0).1 + (p 1).1 ∉ B := fun hmem =>
        hp01 (hcoset_avoid u huB (p 0).1 (p 0).2 (p 1).1 (p 1).2 hmem)
      dsimp only [M]
      rw [← heval_eq]
      exact congrFun (LinearMap.mem_ker.mp hW) ⟨_, Finset.mem_compl.mpr hnotB⟩
    have hsr_eq : sliceRank (by omega : 1 ≤ 2) M = Fintype.card (fiber u) :=
      (rank_eq_card_of_isDiagonal (by omega : 2 ≤ 2) M hdiag hoff).2
    have hsr_le : sliceRank (by omega : 1 ≤ 2) M ≤ 2 * binomSum n (d / 2) :=
      sliceRank_coset_matrix_le u (fiber u) cFull hcFull_deg
    have hcard_eq : Fintype.card (fiber u) = (fiber u).card := Fintype.card_coe _
    omega
  -- Hence `evalDeg` restricted to `W` embeds injectively into `(B \ B_big) → ZMod 2`.
  let Bsmall : Finset (Fin n → ZMod 2) := B \ B_big
  let resSmall : W →ₗ[ZMod 2] (Bsmall → ZMod 2) :=
    { toFun := fun coeff w => evalDeg coeff.1 w.1
      map_add' := fun c₁ c₂ => by funext w; exact congrFun (evalDeg.map_add c₁.1 c₂.1) w.1
      map_smul' := fun r c => by funext w; exact congrFun (evalDeg.map_smul r c.1) w.1 }
  have hresSmall_inj : Function.Injective resSmall := by
    rw [injective_iff_map_eq_zero]
    intro coeff h0
    apply Subtype.ext
    apply hevalDeg_inj
    change evalDeg coeff.1 = evalDeg 0
    rw [map_zero]
    funext w
    by_cases hwB : w ∈ B
    · by_cases hwBig : w ∈ B_big
      · exact hvanish_big coeff.1 coeff.2 w hwBig
      · exact congrFun h0 ⟨w, Finset.mem_sdiff.mpr ⟨hwB, hwBig⟩⟩
    · exact congrFun (LinearMap.mem_ker.mp coeff.2) ⟨w, Finset.mem_compl.mpr hwB⟩
  have hdimW_ub : Module.finrank (ZMod 2) W ≤ (B \ B_big).card := by
    calc Module.finrank (ZMod 2) W
        ≤ Module.finrank (ZMod 2) (Bsmall → ZMod 2) :=
          LinearMap.finrank_le_finrank_of_injective hresSmall_inj
      _ = Bsmall.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hBsum : B.card + Bᶜ.card = 2 ^ n := by
    have h := Finset.card_add_card_compl B
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
    omega
  have hBbig_sub : B_big ⊆ B := Finset.filter_subset _ _
  have hBsdiff : (B \ B_big).card + B_big.card = B.card := Finset.card_sdiff_add_card_eq_card hBbig_sub
  have hbinom_compl := binomSum_add_compl hd
  have hBbig_le : B_big.card ≤ binomSum n (n - d - 1) := by omega
  -- Sum fiber sizes over `B_big` (each `≤ 2^n`) and `B \ B_big` (each `≤ 2 * binomSum n (d / 2)`).
  have hBcard_le : B.card ≤ 2 ^ n := by omega
  have hfiber_ub : ∀ u : Fin n → ZMod 2, (fiber u).card ≤ 2 ^ n := fun u => by
    calc (fiber u).card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ _
      _ = 2 ^ n := by simp [ZMod.card]
  have hunionB : B_big ∪ (B \ B_big) = B := Finset.union_sdiff_of_subset hBbig_sub
  rw [hAcard, ← hunionB, Finset.sum_union Finset.disjoint_sdiff]
  have hsum1 : ∑ u ∈ B_big, (fiber u).card ≤ B_big.card * 2 ^ n := by
    calc ∑ u ∈ B_big, (fiber u).card ≤ ∑ _u ∈ B_big, 2 ^ n := Finset.sum_le_sum fun u _ => hfiber_ub u
      _ = B_big.card * 2 ^ n := by simp
  have hsum2 : ∑ u ∈ B \ B_big, (fiber u).card ≤ (B \ B_big).card * (2 * binomSum n (d / 2)) := by
    calc ∑ u ∈ B \ B_big, (fiber u).card
        ≤ ∑ _u ∈ B \ B_big, (2 * binomSum n (d / 2)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hnotBig : u ∉ B_big := (Finset.mem_sdiff.mp hu).2
          have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
          by_contra hgt
          exact hnotBig (Finset.mem_filter.mpr ⟨huB, by omega⟩)
      _ = (B \ B_big).card * (2 * binomSum n (d / 2)) := by simp
  have h1 : B_big.card * 2 ^ n ≤ binomSum n (n - d - 1) * 2 ^ n := Nat.mul_le_mul_right _ hBbig_le
  have h2 : (B \ B_big).card * (2 * binomSum n (d / 2)) ≤ 2 ^ n * (2 * binomSum n (d / 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  calc (∑ u ∈ B_big, (fiber u).card) + (∑ u ∈ B \ B_big, (fiber u).card)
      ≤ binomSum n (n - d - 1) * 2 ^ n + 2 ^ n * (2 * binomSum n (d / 2)) := by omega
    _ = 2 ^ n * (binomSum n (n - d - 1) + 2 * binomSum n (d / 2)) := by ring

/-- **Croot–Lev–Pach (2017) General-`n` Exponential Upper Bound (`clp_z4_distinct_exp_bound`):**
For every `n : Nat` and every pairwise-distinct 3AP-free subset `A ⊆ ℤ₄ⁿ`,
`A.card ≤ 3 * 2 ^ n * binomSum n (n / 3)`, `A.card ^ 3 ≤ 27 * 54 ^ n` (strictly exponentially
below `(4 ^ n) ^ 3 = 64 ^ n`), and `(A.card : ℝ) ≤ 3 * (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ n`. -/
theorem clp_z4_distinct_exp_bound (n : Nat) (A : Finset (Fin n → ZMod 4))
    (hA : IsThreeAPFreeZ4Distinct A) :
    A.card ≤ 3 * 2 ^ n * binomSum n (n / 3) ∧
      A.card ^ 3 ≤ 27 * 54 ^ n ∧
      (A.card : ℝ) ≤ 3 * (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by
  have hmain : A.card ≤ 3 * 2 ^ n * binomSum n (n / 3) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hle : A.card ≤ Fintype.card (Fin 0 → ZMod 4) := Finset.card_le_univ A
      have h1 : Fintype.card (Fin 0 → ZMod 4) = 1 := by simp
      have hb : binomSum 0 (0 / 3) = 1 := by decide
      rw [hb]; simp only [pow_zero, mul_one]; omega
    · have hd : 2 * n / 3 < n := by omega
      have hbound := clp_z4_distinct_coset_poly_bound hd A hA
      have hm1 : binomSum n (n - 2 * n / 3 - 1) ≤ binomSum n (n / 3) := binomSum_mono (by omega)
      have hm2 : binomSum n (2 * n / 3 / 2) ≤ binomSum n (n / 3) := binomSum_mono (by omega)
      calc A.card
          ≤ 2 ^ n * (binomSum n (n - 2 * n / 3 - 1) + 2 * binomSum n (2 * n / 3 / 2)) := hbound
        _ ≤ 2 ^ n * (binomSum n (n / 3) + 2 * binomSum n (n / 3)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 3 * 2 ^ n * binomSum n (n / 3) := by ring
  have hcubed : A.card ^ 3 ≤ 27 * 54 ^ n := by
    have h1 := Nat.pow_le_pow_left hmain 3
    have hb3 := binomSum_div_three_cubed_le n
    have hstep : (3 * 2 ^ n * binomSum n (n / 3)) ^ 3 =
        27 * 2 ^ n * (binomSum n (n / 3) ^ 3 * 4 ^ n) := by
      calc (3 * 2 ^ n * binomSum n (n / 3)) ^ 3
          = 27 * (2 ^ n) ^ 3 * binomSum n (n / 3) ^ 3 := by ring
        _ = 27 * (2 ^ n * (2 ^ 2) ^ n) * binomSum n (n / 3) ^ 3 := by
            rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ = 27 * 2 ^ n * (binomSum n (n / 3) ^ 3 * 4 ^ n) := by norm_num; ring
    have hmul : 27 * 2 ^ n * (binomSum n (n / 3) ^ 3 * 4 ^ n) ≤ 27 * 2 ^ n * 27 ^ n :=
      Nat.mul_le_mul_left _ hb3
    have hrhs : 27 * 2 ^ n * 27 ^ n = 27 * 54 ^ n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    omega
  have hreal : (A.card : ℝ) ≤ 3 * (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by
    have h1 : (A.card : ℝ) ≤ 3 * (2 : ℝ) ^ n * (binomSum n (n / 3) : ℝ) := by exact_mod_cast hmain
    have hb := binomSum_div_three_real_le n
    have hbase : (2 : ℝ) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) = 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h2pow : (2 : ℝ) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hpos : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
      field_simp [hpos]
      linarith
    calc (A.card : ℝ) ≤ 3 * (2 : ℝ) ^ n * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
          have hnn : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ n := by positivity
          nlinarith
      _ = 3 * ((2 : ℝ) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3))) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 3 * (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ n := by rw [hbase]
  exact ⟨hmain, hcubed, hreal⟩

/-! ## Section 4: Exact Small-Dimension Witnesses (`𝔽₃^{1..3} = 2, 4, 9` & `ℤ₄²`: `4` vs. `6`) -/

/-- Exact cap-set maximum in `𝔽₃¹`: `max = 2`. -/
theorem f3_dim1_max_capSet :
    (∃ A : Finset (Fin 1 → ZMod 3), IsCapSet A ∧ A.card = 2) ∧
      (∀ A : Finset (Fin 1 → ZMod 3), IsCapSet A → A.card ≤ 2) := by
  refine ⟨⟨{![0], ![1]}, ?_, by decide⟩, ?_⟩
  · intro x hx y hy z hz h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    all_goals try rfl
    all_goals exact absurd (congrFun h3 0) (by decide)
  · intro A hA
    by_contra hgt
    have hcard : A.card = 3 := by
      have hle : A.card ≤ Fintype.card (Fin 1 → ZMod 3) := Finset.card_le_univ A
      have h3 : Fintype.card (Fin 1 → ZMod 3) = 3 := by decide
      omega
    have huniv : A = Finset.univ :=
      Finset.eq_univ_of_card A (by rw [hcard]; decide)
    have h01 : (![0] : Fin 1 → ZMod 3) = ![1] :=
      hA ![0] (huniv ▸ Finset.mem_univ _) ![1] (huniv ▸ Finset.mem_univ _)
        ![2] (huniv ▸ Finset.mem_univ _) (by funext i; fin_cases i; decide)
    exact absurd (congrFun h01 0) (by decide)

/-- Every cap set in `𝔽₃²` has size at most `4` (4-direction pair partition + horizontal-line
parity obstruction). -/
theorem f3_dim2_capSet_le_four (A : Finset (Fin 2 → ZMod 3)) (hA : IsCapSet A) :
    A.card ≤ 4 := by
  -- Every direction pair `{a + d, a + 2•d}` around `a ∈ A` meets `A` in at most `1` point.
  have hpair_le_one : ∀ (a d : Fin 2 → ZMod 3), a ∈ A → d ≠ 0 →
      (A.filter (fun x => x = a + d ∨ x = a + 2 • d)).card ≤ 1 := by
    intro a d ha hd
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxA, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyA, hy'⟩ := Finset.mem_filter.mp hy
    have h3 : (a + d) + (a + 2 • d) = 2 • a := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      have h3z : (3 : ZMod 3) = 0 := by decide
      calc a i + d i + (a i + 2 * d i) = 2 * a i + (3 : ZMod 3) * d i := by ring
        _ = 2 * a i := by rw [h3z, zero_mul, add_zero]
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · exfalso
      have heq := hA (a + d) hxA a ha (a + 2 • d) hyA h3
      exact hd (add_left_cancel (by simpa using heq : a + d = a + 0))
    · exfalso
      have heq := hA (a + d) hyA a ha (a + 2 • d) hxA h3
      exact hd (add_left_cancel (by simpa using heq : a + d = a + 0))
    · rfl
  let dirs : Fin 4 → (Fin 2 → ZMod 3) := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]
  have hdirs_ne : ∀ r : Fin 4, dirs r ≠ 0 := by
    intro r h0; fin_cases r
    · exact absurd (congrFun h0 0) (by decide)
    · exact absurd (congrFun h0 1) (by decide)
    · exact absurd (congrFun h0 0) (by decide)
    · exact absurd (congrFun h0 0) (by decide)
  have hcover : ∀ a : Fin 2 → ZMod 3,
      A.erase a ⊆ (Finset.univ : Finset (Fin 4)).biUnion
        (fun r => A.filter (fun x => x = a + dirs r ∨ x = a + 2 • dirs r)) := by
    intro a x hx
    obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
    rw [Finset.mem_biUnion]
    have hdiff : x - a ≠ 0 := sub_ne_zero.mpr hne
    have hcases : ∀ v : Fin 2 → ZMod 3, v ≠ 0 →
        ∃ r : Fin 4, v = dirs r ∨ v = 2 • dirs r := by
      have hall : ∀ a b : ZMod 3, ¬(a = 0 ∧ b = 0) →
          ∃ r : Fin 4, (![a, b] : Fin 2 → ZMod 3) = dirs r ∨ ![a, b] = 2 • dirs r := by decide
      intro v hv
      have hne0 : ¬(v 0 = 0 ∧ v 1 = 0) := by
        rintro ⟨h0, h1⟩; apply hv; funext i; fin_cases i <;> assumption
      have hv_eq : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv_eq]
      exact hall (v 0) (v 1) hne0
    obtain ⟨r, hr⟩ := hcases (x - a) hdiff
    refine ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hxA, ?_⟩⟩
    rcases hr with h | h
    · left; exact eq_add_of_sub_eq' h
    · right; exact eq_add_of_sub_eq' h
  by_contra hgt
  have hge5 : 5 ≤ A.card := by omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  -- For EVERY `a ∈ A`, `|A| ≤ 5` AND equality forces a horizontal partner in `dirs 0 = ![1, 0]`.
  have hfive_and_horiz : ∀ a ∈ A, A.card = 5 ∧
      ∃ b ∈ A, b ≠ a ∧ b 1 = a 1 := by
    intro a ha
    have hub : (A.erase a).card ≤ ∑ r : Fin 4,
        (A.filter (fun x => x = a + dirs r ∨ x = a + 2 • dirs r)).card :=
      (Finset.card_le_card (hcover a)).trans Finset.card_biUnion_le
    have hsum4 : ∑ r : Fin 4,
        (A.filter (fun x => x = a + dirs r ∨ x = a + 2 • dirs r)).card =
        (A.filter (fun x => x = a + dirs 0 ∨ x = a + 2 • dirs 0)).card +
        (A.filter (fun x => x = a + dirs 1 ∨ x = a + 2 • dirs 1)).card +
        (A.filter (fun x => x = a + dirs 2 ∨ x = a + 2 • dirs 2)).card +
        (A.filter (fun x => x = a + dirs 3 ∨ x = a + 2 • dirs 3)).card := by
      rw [Fin.sum_univ_four]
    have h0 := hpair_le_one a (dirs 0) ha (hdirs_ne 0)
    have h1 := hpair_le_one a (dirs 1) ha (hdirs_ne 1)
    have h2 := hpair_le_one a (dirs 2) ha (hdirs_ne 2)
    have h3 := hpair_le_one a (dirs 3) ha (hdirs_ne 3)
    have herase : (A.erase a).card = A.card - 1 := Finset.card_erase_of_mem ha
    have hcard5 : A.card = 5 := by omega
    have hpos0 : 0 < (A.filter (fun x => x = a + dirs 0 ∨ x = a + 2 • dirs 0)).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos0
    obtain ⟨hbA, hbdir⟩ := Finset.mem_filter.mp hb
    refine ⟨hcard5, b, hbA, ?_, ?_⟩
    · rcases hbdir with rfl | rfl
      · intro h; exact hdirs_ne 0 (add_left_cancel (by simpa using h : a + dirs 0 = a + 0))
      · intro h
        have h2d : 2 • dirs 0 = 0 := add_left_cancel (by simpa using h : a + 2 • dirs 0 = a + 0)
        exact absurd (congrFun h2d 0) (by decide)
    · rcases hbdir with rfl | rfl <;> simp [dirs]
  have hcard5 : A.card = 5 := (hfive_and_horiz a₀ ha₀).1
  -- Partition `A` into the 3 horizontal lines `H c = {x ∈ A | x 1 = c}`.
  let H : ZMod 3 → Finset (Fin 2 → ZMod 3) := fun c => A.filter (fun x => x 1 = c)
  have hH_even : ∀ c : ZMod 3, (H c).card = 0 ∨ (H c).card = 2 := by
    intro c
    by_cases hempty : H c = ∅
    · left; rw [hempty]; rfl
    · right
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨haA, ha1⟩ := Finset.mem_filter.mp ha
      obtain ⟨b, hbA, hba, hb1⟩ := (hfive_and_horiz a haA).2
      have hge2 : 2 ≤ (H c).card := by
        have hsub : ({a, b} : Finset _) ⊆ H c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha
          · exact Finset.mem_filter.mpr ⟨hbA, hb1.trans ha1⟩
        calc 2 = ({a, b} : Finset _).card := (Finset.card_pair hba.symm).symm
          _ ≤ (H c).card := Finset.card_le_card hsub
      have hle2 : (H c).card ≤ 2 := by
        by_contra hgt2
        have hsub3 : H c ⊆ {![0, c], ![1, c], ![2, c]} := by
          intro x hx
          have hx1 : x 1 = c := (Finset.mem_filter.mp hx).2
          have hxeq : x = ![x 0, c] := by funext i; fin_cases i <;> simp [hx1]
          have h3v : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by
            have hz : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
            exact hz (x 0)
          rcases h3v with h0 | h1 | h2
          · rw [hxeq, h0]; simp
          · rw [hxeq, h1]; simp
          · rw [hxeq, h2]; simp
        have hcard3 : ({![0, c], ![1, c], ![2, c]} : Finset (Fin 2 → ZMod 3)).card ≤ 3 := by
          calc _ ≤ ({![1, c], ![2, c]} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({![2, c]} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp
        have hEq := Finset.eq_of_subset_of_card_le hsub3 (by omega)
        have hm0 : (![0, c] : Fin 2 → ZMod 3) ∈ H c := by rw [hEq]; simp
        have hm1 : (![1, c] : Fin 2 → ZMod 3) ∈ H c := by rw [hEq]; simp
        have hm2 : (![2, c] : Fin 2 → ZMod 3) ∈ H c := by rw [hEq]; simp
        have h0A : ![0, c] ∈ A := (Finset.mem_filter.mp hm0).1
        have h1A : ![1, c] ∈ A := (Finset.mem_filter.mp hm1).1
        have h2A : ![2, c] ∈ A := (Finset.mem_filter.mp hm2).1
        have h3 : (![0, c] : Fin 2 → ZMod 3) + ![2, c] = 2 • ![1, c] := by
          funext i; fin_cases i
          · change (0 : ZMod 3) + 2 = 2 • (1 : ZMod 3); decide
          · change c + c = 2 • c; exact (two_nsmul c).symm
        have h01 : (![0, c] : Fin 2 → ZMod 3) 0 ≠ (![1, c] : Fin 2 → ZMod 3) 0 := by simp
        exact absurd (congrFun (hA _ h0A _ h1A _ h2A h3) 0) h01
      omega
  have hsumH : (H 0).card + (H 1).card + (H 2).card = A.card := by
    have hunion : A = H 0 ∪ H 1 ∪ H 2 := by
      ext x; simp only [H, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have h3v : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by
          have hz : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
          exact hz (x 1)
        rcases h3v with h0 | h1 | h2
        · left; left; exact ⟨hx, h0⟩
        · left; right; exact ⟨hx, h1⟩
        · right; exact ⟨hx, h2⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hd01 : Disjoint (H 0) (H 1) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have c0 := (Finset.mem_filter.mp h0).2; have c1 := (Finset.mem_filter.mp h1).2
      rw [c0] at c1; exact absurd c1 (by decide)
    have hd012 : Disjoint (H 0 ∪ H 1) (H 2) := by
      rw [Finset.disjoint_left]; intro x h01 h2
      have c2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have c0 := (Finset.mem_filter.mp h0).2; rw [c0] at c2; exact absurd c2 (by decide)
      · have c1 := (Finset.mem_filter.mp h1).2; rw [c1] at c2; exact absurd c2 (by decide)
    rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  rcases hH_even 0 with e0 | e0 <;> rcases hH_even 1 with e1 | e1 <;> rcases hH_even 2 with e2 | e2 <;>
    omega

/-- Exact cap-set maximum in `𝔽₃²`: `max = 4`. -/
theorem f3_dim2_max_capSet :
    (∃ A : Finset (Fin 2 → ZMod 3), IsCapSet A ∧ A.card = 4) ∧
      (∀ A : Finset (Fin 2 → ZMod 3), IsCapSet A → A.card ≤ 4) := by
  refine ⟨⟨{![0, 0], ![0, 1], ![1, 0], ![1, 1]}, ?_, by decide⟩, f3_dim2_capSet_le_four⟩
  intro x hx y hy z hz h3
  have hmem : ∀ v ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)),
      (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  have hcoord : ∀ a b c : ZMod 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      a + c = 2 • b → a = b := by decide
  funext i
  fin_cases i
  · exact hcoord (x 0) (y 0) (z 0) (hmem x hx).1 (hmem y hy).1 (hmem z hz).1 (congrFun h3 0)
  · exact hcoord (x 1) (y 1) (z 1) (hmem x hx).2 (hmem y hy).2 (hmem z hz).2 (congrFun h3 1)

/-- Helper: every affine plane `{x ∈ 𝔽₃³ | ∑ i, v i * x i = c}` (`v ≠ 0`) intersects any cap set
`A ⊆ 𝔽₃³` in at most `4` points. -/
private theorem f3_dim3_capSet_plane_le_four (A : Finset (Fin 3 → ZMod 3)) (hA : IsCapSet A)
    (v : Fin 3 → ZMod 3) (hv : v ≠ 0) (c : ZMod 3) :
    (A.filter (fun x => ∑ i : Fin 3, v i * x i = c)).card ≤ 4 := by
  have hex : ∃ j : Fin 3, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  -- Project out coordinate `j₀` to `Fin 2 → ZMod 3`: injective on the hyperplane and preserves 3APs!
  let dropCoord : Fin 3 → (Fin 3 → ZMod 3) → (Fin 2 → ZMod 3) :=
    ![fun x => ![x 1, x 2], fun x => ![x 0, x 2], fun x => ![x 0, x 1]]
  let proj : (Fin 3 → ZMod 3) → (Fin 2 → ZMod 3) := dropCoord j₀
  have hproj_add : ∀ x y, proj (x + y) = proj x + proj y := by
    intro x y
    dsimp only [proj, dropCoord]
    fin_cases j₀ <;> (funext i; fin_cases i <;> rfl)
  have hproj_smul : ∀ (k : Nat) x, proj (k • x) = k • proj x := by
    intro k x
    dsimp only [proj, dropCoord]
    fin_cases j₀ <;> (funext i; fin_cases i <;> rfl)
  have hproj_inj : Set.InjOn proj (A.filter (fun x => ∑ i : Fin 3, v i * x i = c) : Set _) := by
    intro x hx y hy hEq
    have hxv := (Finset.mem_filter.mp hx).2
    have hyv := (Finset.mem_filter.mp hy).2
    have hdiff : ∑ i : Fin 3, v i * (x i - y i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hxv, hyv, sub_self]
    rw [Fin.sum_univ_three] at hdiff
    dsimp only [proj, dropCoord] at hEq
    fin_cases j₀
    · have h1 : x 1 = y 1 := congrFun hEq 0
      have h2 : x 2 = y 2 := congrFun hEq 1
      rw [h1, h2, sub_self, mul_zero, sub_self, mul_zero, add_zero, add_zero] at hdiff
      have h0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hj₀)
      funext i; fin_cases i <;> assumption
    · have h0 : x 0 = y 0 := congrFun hEq 0
      have h2 : x 2 = y 2 := congrFun hEq 1
      rw [h0, h2, sub_self, mul_zero, sub_self, mul_zero, zero_add, add_zero] at hdiff
      have h1 : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hj₀)
      funext i; fin_cases i <;> assumption
    · have h0 : x 0 = y 0 := congrFun hEq 0
      have h1 : x 1 = y 1 := congrFun hEq 1
      rw [h0, h1, sub_self, mul_zero, sub_self, mul_zero, add_zero, zero_add] at hdiff
      have h2 : x 2 = y 2 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hj₀)
      funext i; fin_cases i <;> assumption
  let P := (A.filter (fun x => ∑ i : Fin 3, v i * x i = c)).image proj
  have hPcap : IsCapSet P := by
    intro a ha b hb e he h3
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    -- First show `x + z = 2 • y` via linearity of `v · · = c` and `proj`.
    have hxz_eq : x + z = 2 • y := by
      have hxv := (Finset.mem_filter.mp hx).2
      have hyv := (Finset.mem_filter.mp hy).2
      have hzv := (Finset.mem_filter.mp hz).2
      have h3v : ∑ i : Fin 3, v i * ((x + z) i - (2 • y) i) = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h2y : ∑ i : Fin 3, v i * (2 * y i) = 2 * ∑ i : Fin 3, v i * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2y, hxv, hyv, hzv]; ring
      rw [Fin.sum_univ_three] at h3v
      have hp3 : proj (x + z) = proj (2 • y) := by rw [hproj_add, hproj_smul, h3]
      dsimp only [proj, dropCoord] at hp3
      fin_cases j₀
      · have h1 : (x + z) 1 = (2 • y) 1 := congrFun hp3 0
        have h2 : (x + z) 2 = (2 • y) 2 := congrFun hp3 1
        rw [h1, h2, sub_self, mul_zero, sub_self, mul_zero, add_zero, add_zero] at h3v
        have h0 : (x + z) 0 = (2 • y) 0 :=
          sub_eq_zero.mp ((mul_eq_zero.mp h3v).resolve_left hj₀)
        funext i; fin_cases i <;> assumption
      · have h0 : (x + z) 0 = (2 • y) 0 := congrFun hp3 0
        have h2 : (x + z) 2 = (2 • y) 2 := congrFun hp3 1
        rw [h0, h2, sub_self, mul_zero, sub_self, mul_zero, zero_add, add_zero] at h3v
        have h1 : (x + z) 1 = (2 • y) 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp h3v).resolve_left hj₀)
        funext i; fin_cases i <;> assumption
      · have h0 : (x + z) 0 = (2 • y) 0 := congrFun hp3 0
        have h1 : (x + z) 1 = (2 • y) 1 := congrFun hp3 1
        rw [h0, h1, sub_self, mul_zero, sub_self, mul_zero, add_zero, zero_add] at h3v
        have h2 : (x + z) 2 = (2 • y) 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp h3v).resolve_left hj₀)
        funext i; fin_cases i <;> assumption
    have hxy := hA x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      z (Finset.mem_filter.mp hz).1 hxz_eq
    rw [hxy]
  rw [← Finset.card_image_of_injOn hproj_inj]
  exact f3_dim2_capSet_le_four P hPcap

/-- Exact cap-set maximum in `𝔽₃³`: `max = 9` (upper bound via the 4-plane pencil through any two
points + 3-parallel-plane dichotomy; lower bound via an explicit 9-element cap set). -/
theorem f3_dim3_max_capSet :
    (∃ A : Finset (Fin 3 → ZMod 3), IsCapSet A ∧ A.card = 9) ∧
      (∀ A : Finset (Fin 3 → ZMod 3), IsCapSet A → A.card ≤ 9) := by
  refine ⟨⟨{![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
      ![1, 0, 0], ![1, 0, 1], ![1, 1, 2], ![1, 2, 2], ![2, 1, 2]}, ?_, by decide⟩, ?_⟩
  · -- Verify the 9-element witness by `decide`!
    have hcheck : ∀ x ∈ ({![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
        ![1, 0, 0], ![1, 0, 1], ![1, 1, 2], ![1, 2, 2], ![2, 1, 2]} : Finset (Fin 3 → ZMod 3)),
      ∀ y ∈ ({![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
        ![1, 0, 0], ![1, 0, 1], ![1, 1, 2], ![1, 2, 2], ![2, 1, 2]} : Finset (Fin 3 → ZMod 3)),
      ∀ z ∈ ({![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
        ![1, 0, 0], ![1, 0, 1], ![1, 1, 2], ![1, 2, 2], ![2, 1, 2]} : Finset (Fin 3 → ZMod 3)),
      x + z = 2 • y → x = y := by decide
    exact hcheck
  · intro A hA
    by_contra hgt
    have hge10 : 10 ≤ A.card := by omega
    -- First show: if `a, b ∈ A` are distinct and `v ≠ 0` satisfies `v · a = v · b`,
    -- then the plane `{x | v · x = v · a}` has `|A ∩ H| = 4` (from the 4-plane pencil).
    have hplane_eq_four : ∀ (v : Fin 3 → ZMod 3), v ≠ 0 → ∀ c : ZMod 3,
        2 ≤ (A.filter (fun x => ∑ i : Fin 3, v i * x i = c)).card →
        A.card ≤ 10 ∧ (A.filter (fun x => ∑ i : Fin 3, v i * x i = c)).card = 4 := by
      intro v hv c h2
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (A.filter (fun x => ∑ i : Fin 3, v i * x i = c)).card)
      obtain ⟨haA, hav⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA, hbv⟩ := Finset.mem_filter.mp hb
      let d : Fin 3 → ZMod 3 := b - a
      have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
      -- Find a linearly independent vector `w` orthogonal to `d` (so `v, w` span `d^⊥`).
      have hex_w : ∃ w : Fin 3 → ZMod 3,
          (∑ i : Fin 3, w i * d i = 0) ∧
          (∀ α β : ZMod 3, α • v + β • w = 0 → α = 0 ∧ β = 0) := by
        let w₀ : Fin 3 → ZMod 3 := ![0, d 2, -d 1]
        let w₁ : Fin 3 → ZMod 3 := ![-d 2, 0, d 0]
        let w₂ : Fin 3 → ZMod 3 := ![d 1, -d 0, 0]
        have hw₀ : ∑ i : Fin 3, w₀ i * d i = 0 := by simp [w₀, Fin.sum_univ_three]; ring
        have hw₁ : ∑ i : Fin 3, w₁ i * d i = 0 := by simp [w₁, Fin.sum_univ_three]; ring
        have hw₂ : ∑ i : Fin 3, w₂ i * d i = 0 := by simp [w₂, Fin.sum_univ_three]; ring
        have hpick_of_pair : ∀ (u₁ u₂ : Fin 3 → ZMod 3),
            (∑ i : Fin 3, u₁ i * d i = 0) → (∑ i : Fin 3, u₂ i * d i = 0) →
            (∀ α β : ZMod 3, α • u₁ + β • u₂ = 0 → α = 0 ∧ β = 0) →
            ∃ w : Fin 3 → ZMod 3, (∑ i : Fin 3, w i * d i = 0) ∧
              (∀ α β : ZMod 3, α • v + β • w = 0 → α = 0 ∧ β = 0) := by
          intro u₁ u₂ hu₁ hu₂ hind12
          by_cases h1 : ∀ α β : ZMod 3, α • v + β • u₁ = 0 → α = 0 ∧ β = 0
          · exact ⟨u₁, hu₁, h1⟩
          · refine ⟨u₂, hu₂, fun α β hEq => ?_⟩
            by_cases hβ : β = 0
            · subst hβ
              have hαv : α • v = 0 := by simpa using hEq
              have hα : α = 0 := by
                by_contra hα0
                apply hv
                have := congrArg (fun x => α⁻¹ • x) hαv
                simpa [smul_smul, inv_mul_cancel₀ hα0] using this
              exact ⟨hα, rfl⟩
            · exfalso
              push Not at h1
              obtain ⟨α₁, β₁, hEq1, hne1⟩ := h1
              have hβ₁ : β₁ ≠ 0 := by
                intro h0; subst h0
                have hα₁ : α₁ = 0 := by
                  by_contra hα0
                  apply hv
                  have := congrArg (fun x => α₁⁻¹ • x) (by simpa using hEq1 : α₁ • v = 0)
                  simpa [smul_smul, inv_mul_cancel₀ hα0] using this
                exact hne1 hα₁ rfl
              have hlin : (α * β₁) • u₁ + (-(α₁ * β)) • u₂ = 0 := by
                funext i
                have e1 := congrFun hEq1 i
                have e2 := congrFun hEq i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
                linear_combination α * e1 - α₁ * e2
              have hboth := hind12 (α * β₁) (-(α₁ * β)) hlin
              have hα0 : α = 0 := (mul_eq_zero.mp hboth.1).resolve_right hβ₁
              subst hα0
              have hu₂0 : u₂ = 0 := by
                have := congrArg (fun x => β⁻¹ • x) (by simpa using hEq : β • u₂ = 0)
                simpa [smul_smul, inv_mul_cancel₀ hβ] using this
              have h01 := hind12 0 1 (by simp [hu₂0])
              exact one_ne_zero h01.2
        by_cases hd0 : d 0 ≠ 0
        · exact hpick_of_pair w₁ w₂ hw₁ hw₂ fun α β h => by
            have h2 : α * d 0 + β * 0 = 0 := congrFun h 2
            have h1 : α * 0 + β * (-d 0) = 0 := congrFun h 1
            exact ⟨(mul_eq_zero.mp (by linear_combination h2)).resolve_right hd0,
              (mul_eq_zero.mp (by linear_combination -h1)).resolve_right hd0⟩
        · push Not at hd0
          by_cases hd1 : d 1 ≠ 0
          · exact hpick_of_pair w₀ w₂ hw₀ hw₂ fun α β h => by
              have h2 : α * (-d 1) + β * 0 = 0 := congrFun h 2
              have h0 : α * 0 + β * d 1 = 0 := congrFun h 0
              exact ⟨(mul_eq_zero.mp (by linear_combination -h2)).resolve_right hd1,
                (mul_eq_zero.mp (by linear_combination h0)).resolve_right hd1⟩
          · push Not at hd1
            have hd2 : d 2 ≠ 0 := by
              intro hd2; apply hd; funext i; fin_cases i <;> assumption
            exact hpick_of_pair w₀ w₁ hw₀ hw₁ fun α β h => by
              have h1 : α * d 2 + β * 0 = 0 := congrFun h 1
              have h0 : α * 0 + β * (-d 2) = 0 := congrFun h 0
              exact ⟨(mul_eq_zero.mp (by linear_combination h1)).resolve_right hd2,
                (mul_eq_zero.mp (by linear_combination -h0)).resolve_right hd2⟩
      obtain ⟨w, hwd, hind⟩ := hex_w
      -- The 4 planes through line `L = {a, b, 2b - a}` have normals `v, w, v + w, v + 2•w`.
      let norms : Fin 4 → (Fin 3 → ZMod 3) := ![v, w, v + w, v + (2 : ZMod 3) • w]
      have hnorm_ne : ∀ r : Fin 4, norms r ≠ 0 := by
        intro r h0
        fin_cases r
        · exact hv h0
        · have := hind 0 1 (by simpa [norms] using h0); exact absurd this.2 (by decide)
        · have := hind 1 1 (by simpa [norms] using h0); exact absurd this.1 (by decide)
        · have := hind 1 2 (by simpa [norms] using h0); exact absurd this.1 (by decide)
      let H : Fin 4 → Finset (Fin 3 → ZMod 3) :=
        fun r => A.filter (fun x => ∑ i : Fin 3, norms r i * x i = ∑ i : Fin 3, norms r i * a i)
      let L : Finset (Fin 3 → ZMod 3) := {a, b}
      have hLsub : ∀ r : Fin 4, L ⊆ H r := by
        intro r x hx
        have hnd : ∑ i : Fin 3, norms r i * d i = 0 := by
          have hvd : ∑ i : Fin 3, v i * d i = 0 := by
            simp only [d, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hav, hbv, sub_self]
          fin_cases r
          · exact hvd
          · exact hwd
          · change ∑ i : Fin 3, (v i + w i) * d i = 0
            simp_rw [add_mul, Finset.sum_add_distrib, hvd, hwd, add_zero]
          · change ∑ i : Fin 3, (v i + 2 * w i) * d i = 0
            simp_rw [add_mul, Finset.sum_add_distrib, hvd, zero_add]
            calc ∑ i : Fin 3, 2 * w i * d i = 2 * ∑ i : Fin 3, w i * d i := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = 0 := by rw [hwd, mul_zero]
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨haA, rfl⟩
        · refine Finset.mem_filter.mpr ⟨hbA, ?_⟩
          have hx_eq : x = a + d := by funext i; simp [d]
          rw [hx_eq]
          simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hnd, add_zero]
      -- Every `x ∈ A \ L` lies in AT LEAST ONE of the 4 planes `H 0, H 1, H 2, H 3`.
      have hcover : A ⊆ L ∪ ((Finset.univ : Finset (Fin 4)).biUnion (fun r => H r \ L)) := by
        intro x hxA
        by_cases hxL : x ∈ L
        · exact Finset.mem_union_left _ hxL
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          let pv : ZMod 3 := ∑ i : Fin 3, v i * (x i - a i)
          let pw : ZMod 3 := ∑ i : Fin 3, w i * (x i - a i)
          have hpick : ∃ r : Fin 4, ∑ i : Fin 3, norms r i * x i = ∑ i : Fin 3, norms r i * a i := by
            have hrel : ∀ α β : ZMod 3,
                (∑ i : Fin 3, (α • v + β • w) i * x i = ∑ i : Fin 3, (α • v + β • w) i * a i) ↔
                α * pv + β * pw = 0 := by
              intro α β
              rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
              have hrewrite : ∑ i : Fin 3, ((α • v + β • w) i * x i - (α • v + β • w) i * a i) =
                  α * pv + β * pw := by
                dsimp only [pv, pw]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hrewrite]
            have hcases : pv = 0 ∨ pw = 0 ∨ pv + pw = 0 ∨ pv + 2 * pw = 0 := by
              have hz : ∀ u₁ u₂ : ZMod 3, u₁ = 0 ∨ u₂ = 0 ∨ u₁ + u₂ = 0 ∨ u₁ + 2 * u₂ = 0 := by
                decide
              exact hz pv pw
            rcases hcases with h0 | h1 | h2' | h3
            · refine ⟨0, ?_⟩
              have := (hrel 1 0).mpr (by simpa using h0)
              simpa [norms] using this
            · refine ⟨1, ?_⟩
              have := (hrel 0 1).mpr (by simpa using h1)
              simpa [norms] using this
            · refine ⟨2, ?_⟩
              have := (hrel 1 1).mpr (by simpa using h2')
              simpa [norms] using this
            · refine ⟨3, ?_⟩
              have := (hrel 1 2).mpr (by simpa using h3)
              simpa [norms] using this
          obtain ⟨r, hr⟩ := hpick
          exact ⟨r, Finset.mem_univ r, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxA, hr⟩, hxL⟩⟩
      have hHle : ∀ r : Fin 4, (H r).card ≤ 4 :=
        fun r => f3_dim3_capSet_plane_le_four A hA (norms r) (hnorm_ne r) _
      have hLcard : L.card = 2 := Finset.card_pair hab
      have hHdiff : ∀ r : Fin 4, (H r \ L).card + 2 = (H r).card := fun r => by
        rw [← hLcard]; exact Finset.card_sdiff_add_card_eq_card (hLsub r)
      have hA_ub : A.card ≤ 2 + ∑ r : Fin 4, (H r \ L).card := by
        calc A.card ≤ (L ∪ Finset.univ.biUnion (fun r : Fin 4 => H r \ L)).card :=
              Finset.card_le_card hcover
          _ ≤ L.card + (Finset.univ.biUnion (fun r : Fin 4 => H r \ L)).card :=
              Finset.card_union_le _ _
          _ ≤ 2 + ∑ r : Fin 4, (H r \ L).card := by
              rw [hLcard]; exact Nat.add_le_add_left Finset.card_biUnion_le 2
      have hsum_le : ∑ r : Fin 4, (H r \ L).card =
          (H 0 \ L).card + (H 1 \ L).card + (H 2 \ L).card + (H 3 \ L).card := by
        rw [Fin.sum_univ_four]
      have h0le := hHle 0; have h1le := hHle 1; have h2le := hHle 2; have h3le := hHle 3
      have hd0 := hHdiff 0; have hd1 := hHdiff 1; have hd2 := hHdiff 2; have hd3 := hHdiff 3
      have hH0eq : H 0 = A.filter (fun x => ∑ i : Fin 3, v i * x i = c) := by
        ext x; simp [H, norms, hav]
      rw [← hH0eq]
      exact ⟨by omega, by omega⟩
    -- Now partition `A` along the 3 parallel coordinate planes `x 0 = 0, 1, 2`.
    let e0 : Fin 3 → ZMod 3 := ![1, 0, 0]
    have he0 : e0 ≠ 0 := by intro h; exact absurd (congrFun h 0) (by decide)
    let P : ZMod 3 → Finset (Fin 3 → ZMod 3) :=
      fun c => A.filter (fun x => ∑ i : Fin 3, e0 i * x i = c)
    have hPsum : (P 0).card + (P 1).card + (P 2).card = A.card := by
      have hunion : A = P 0 ∪ P 1 ∪ P 2 := by
        ext x
        simp only [P, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          have hval : ∑ i : Fin 3, e0 i * x i = x 0 := by simp [e0, Fin.sum_univ_three]
          have hc : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by
            have hz : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
            exact hz (x 0)
          rcases hc with h | h | h
          · left; left; exact ⟨hx, hval.trans h⟩
          · left; right; exact ⟨hx, hval.trans h⟩
          · right; exact ⟨hx, hval.trans h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd01 : Disjoint (P 0) (P 1) := by
        rw [Finset.disjoint_left]; intro x h0 h1
        have c0 := (Finset.mem_filter.mp h0).2; have c1 := (Finset.mem_filter.mp h1).2
        rw [c0] at c1; exact absurd c1 (by decide)
      have hd012 : Disjoint (P 0 ∪ P 1) (P 2) := by
        rw [Finset.disjoint_left]; intro x h01 h2
        have c2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have c0 := (Finset.mem_filter.mp h0).2; rw [c0] at c2; exact absurd c2 (by decide)
        · have c1 := (Finset.mem_filter.mp h1).2; rw [c1] at c2; exact absurd c2 (by decide)
      rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
    have h0le : (P 0).card ≤ 4 := f3_dim3_capSet_plane_le_four A hA e0 he0 0
    have h1le : (P 1).card ≤ 4 := f3_dim3_capSet_plane_le_four A hA e0 he0 1
    have h2le : (P 2).card ≤ 4 := f3_dim3_capSet_plane_le_four A hA e0 he0 2
    have h0eq : A.card ≤ 10 ∧ (P 0).card = 4 :=
      hplane_eq_four e0 he0 0 (by change 2 ≤ (P 0).card; omega)
    have h1eq : A.card ≤ 10 ∧ (P 1).card = 4 :=
      hplane_eq_four e0 he0 1 (by change 2 ≤ (P 1).card; omega)
    have h2eq : A.card ≤ 10 ∧ (P 2).card = 4 :=
      hplane_eq_four e0 he0 2 (by change 2 ≤ (P 2).card; omega)
    omega

/-- **Exact `ℤ₄²` `2`-Torsion Separation (`z4_dim2_max_strong_vs_distinct`):**
In `ℤ₄²`, strong (`x ≠ y`) 3AP-free sets have exact maximum size `4`, whereas pairwise-distinct
(`x ≠ z`) 3AP-free sets have exact maximum size `6` (`4 < 6`). -/
theorem z4_dim2_max_strong_vs_distinct :
    ((∃ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Strong A ∧ A.card = 4) ∧
      (∀ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Strong A → A.card ≤ 4)) ∧
    ((∃ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Distinct A ∧ A.card = 6) ∧
      (∀ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Distinct A → A.card ≤ 6)) := by
  refine ⟨⟨?_, fun A hA => by simpa using clp_z4_strong_card_le_two_pow A hA⟩, ⟨?_, ?_⟩⟩
  · simpa using clp_z4_strong_sharp 2
  · refine ⟨{![0, 0], ![0, 1], ![1, 0], ![1, 2], ![2, 1], ![2, 2]}, ?_, by decide⟩
    have hcheck : ∀ x ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 2], ![2, 1], ![2, 2]} :
        Finset (Fin 2 → ZMod 4)),
      ∀ y ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 2], ![2, 1], ![2, 2]} :
        Finset (Fin 2 → ZMod 4)),
      ∀ z ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 2], ![2, 1], ![2, 2]} :
        Finset (Fin 2 → ZMod 4)),
      x + z = 2 • y → x = z := by decide
    exact hcheck
  · -- Coset decomposition proof that every `IsThreeAPFreeZ4Distinct A` in `ℤ₄²` has `A.card ≤ 6`.
    intro A hA
    let B : Finset (Fin 2 → ZMod 2) := A.image lowBit
    let fiber : (Fin 2 → ZMod 2) → Finset (Fin 2 → ZMod 2) :=
      fun u => (A.filter (fun x => lowBit x = u)).image highBit
    have hfiber_card : ∀ u : Fin 2 → ZMod 2,
        (fiber u).card = (A.filter (fun x => lowBit x = u)).card := by
      intro u
      refine Finset.card_image_of_injOn fun x hx y hy hhi => ?_
      have hlo : lowBit x = lowBit y := by
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
      rw [← fromBits_lowBit_highBit x, ← fromBits_lowBit_highBit y, hlo, hhi]
    have hAcard : A.card = ∑ u ∈ B, (fiber u).card := by
      calc A.card = ∑ u ∈ B, (A.filter (fun x => lowBit x = u)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext x
              simp only [B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun hx => ⟨lowBit x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
            · intro u _ v _ huv
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro x hx hy
              exact huv ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
        _ = ∑ u ∈ B, (fiber u).card := Finset.sum_congr rfl fun u _ => (hfiber_card u).symm
    have hcoset : ∀ u ∈ B, ∀ x' ∈ fiber u, ∀ z' ∈ fiber u, u + x' + z' ∈ B → x' = z' := by
      intro u _ x' hx' z' hz' hsumB
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hz'
      obtain ⟨hxA, hxlo⟩ := Finset.mem_filter.mp hxF
      obtain ⟨hzA, hzlo⟩ := Finset.mem_filter.mp hzF
      obtain ⟨y, hyA, hylo⟩ := Finset.mem_image.mp hsumB
      have h3 : x + z = 2 • y := by
        rw [← fromBits_lowBit_highBit x, ← fromBits_lowBit_highBit z, hxlo, hzlo]
        exact (fromBits_add_eq_two_smul_iff u (highBit x) (highBit z) y).mpr hylo
      rw [hA x hxA y hyA z hzA h3]
    have hB_le4 : B.card ≤ 4 := by
      calc B.card ≤ Fintype.card (Fin 2 → ZMod 2) := Finset.card_le_univ B
        _ = 4 := by decide
    have hF_le4 : ∀ u, (fiber u).card ≤ 4 := fun u => by
      calc (fiber u).card ≤ Fintype.card (Fin 2 → ZMod 2) := Finset.card_le_univ _
        _ = 4 := by decide
    -- Case 1: Some fiber has `≥ 3` elements; then all 3 nonzero differences occur in `fiber u + fiber u`,
    -- forcing `B = {u}`, so `A.card = (fiber u).card ≤ 4 ≤ 6`.
    by_cases hbig : ∃ u ∈ B, 3 ≤ (fiber u).card
    · obtain ⟨u, huB, hu3⟩ := hbig
      have hB_eq : B = {u} := by
        ext v
        simp only [Finset.mem_singleton]
        constructor
        · intro hvB
          by_contra hvu
          -- Since `|fiber u| ≥ 3` in `𝔽₂²`, `v + u` (`≠ 0`) is a sum of two distinct elements of `fiber u`!
          have hex : ∃ x' ∈ fiber u, ∃ z' ∈ fiber u, x' ≠ z' ∧ x' + z' = v + u := by
            -- The involution `x' ↦ x' + (v + u)` on `𝔽₂²` has no fixed points; by pigeonhole it hits `fiber u`.
            let sh : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) := fun x' => x' + (v + u)
            have hsh_inj : Function.Injective sh := fun a b h => add_right_cancel h
            have hinter : (fiber u ∩ (fiber u).image sh).Nonempty := by
              rw [← Finset.card_pos]
              have hu_le : (fiber u ∪ (fiber u).image sh).card ≤ 4 := by
                calc _ ≤ Fintype.card (Fin 2 → ZMod 2) := Finset.card_le_univ _
                  _ = 4 := by decide
              have hinc := Finset.card_union_add_card_inter (fiber u) ((fiber u).image sh)
              have himg : ((fiber u).image sh).card = (fiber u).card :=
                Finset.card_image_of_injective _ hsh_inj
              omega
            obtain ⟨z', hz'⟩ := hinter
            obtain ⟨hz'F, hz'img⟩ := Finset.mem_inter.mp hz'
            obtain ⟨x', hx'F, hxz⟩ := Finset.mem_image.mp hz'img
            refine ⟨x', hx'F, z', hz'F, ?_, ?_⟩
            · intro heq
              subst heq
              have hvu0 : v + u = 0 := by
                have h := add_left_cancel (by simpa [sh] using hxz.symm : x' + 0 = x' + (v + u))
                exact h.symm
              apply hvu
              funext i
              have hi := congrFun hvu0 i
              have hchar2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
              exact hchar2 (v i) (u i) hi
            · have : x' + z' = x' + (x' + (v + u)) := by rw [← hxz]
              rw [this]
              funext i
              simp only [Pi.add_apply]
              have hchar2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
              exact hchar2 (x' i) (v i + u i)
          obtain ⟨x', hx', z', hz', hne, hsum⟩ := hex
          have hv_eq : u + x' + z' = v := by
            rw [add_assoc, hsum]
            funext i
            simp only [Pi.add_apply]
            have hchar2 : ∀ a b : ZMod 2, a + (b + a) = b := by decide
            exact hchar2 (u i) (v i)
          exact hne (hcoset u huB x' hx' z' hz' (hv_eq.symm ▸ hvB))
        · rintro rfl; exact huB
      rw [hAcard, hB_eq, Finset.sum_singleton]
      exact (hF_le4 u).trans (by omega)
    · push Not at hbig
      -- Case 2: Every fiber has `≤ 2` elements.
      by_cases hB4 : B.card = 4
      · -- If `B = univ`, then NO fiber can have 2 distinct elements (`u + x' + z' ∈ univ = B`).
        have hBuniv : B = Finset.univ :=
          Finset.eq_univ_of_card B (by rw [hB4]; decide)
        have hF1 : ∀ u ∈ B, (fiber u).card ≤ 1 := by
          intro u huB
          rw [Finset.card_le_one]
          intro x' hx' z' hz'
          exact hcoset u huB x' hx' z' hz' (hBuniv ▸ Finset.mem_univ _)
        rw [hAcard]
        calc ∑ u ∈ B, (fiber u).card ≤ ∑ _u ∈ B, 1 := Finset.sum_le_sum hF1
          _ = B.card := by simp
          _ ≤ 6 := by omega
      · -- Otherwise `B.card ≤ 3` and every `(fiber u).card ≤ 2`, so `A.card ≤ 3 * 2 = 6`!
        rw [hAcard]
        calc ∑ u ∈ B, (fiber u).card ≤ ∑ _u ∈ B, 2 := Finset.sum_le_sum fun u hu => by
              have := hbig u hu; omega
          _ = B.card * 2 := by simp
          _ ≤ 6 := by omega

end PNP.CrootLevPachEllenbergGijswijtCapSet
