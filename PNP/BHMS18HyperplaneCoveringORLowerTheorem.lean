/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHMS18AlonFurediAndLittlewoodOffordCore
/-!
# Almost-Matching Hyperplane-Covering Probabilistic Degree Lower Bound for `OR_n` (`BHMS18`)
Formalizes Section 4.1 and `Theorem 1.3` of Siddharth Bhandari, Prahladh Harsha, Tulasimohan Molli,
and Srikanth Srinivasan, *"On the Probabilistic Degree of OR over the Reals"*, *FSTTCS 2018*,
LIPIcs 122, 5:1–5:12 (`doi:10.4230/LIPIcs.FSTTCS.2018.5`) / *Random Structures & Algorithms*
**59**(1):53–67, 2021 (`doi:10.1002/rsa.20991`) / `arXiv:1812.01982v2`
(`doi:10.48550/arXiv.1812.01982`) via rational bounds:
1. `Def 4.6` (`linFormWeight`, `potentialPhi`), `[BHMS18-E2]` `k = 3` refutation, & repaired `Claim 4.9` (`< 4`).
2. `[BHMS18-E3]` `ℓ = 0` & `Bin(160, 1/8) ≤ 10` refutations, `(1/2)^X` MGF `Claim 4.10` (`≤ 5`), & `Prop 4.7` (`< 9`).
3. Indexed-multiset fuelled greedy partition `Proposition 4.8`.
4. `[BHMS18-E4]` refutations, repaired `Theorem 4.5`, & full `Theorem 1.3` for all `n ≥ 1, ε ∈ (0, 1/3)`.
-/
set_option autoImplicit false
namespace PNP.BHMS18HyperplaneCoveringORLowerTheorem
open scoped BigOperators
open PNP.NisanZuckermanExtractorCore PNP.MZ13RegularPTFAndInvarianceCore PNP.PaturiSymApprox
open PNP.BHMS18HyperplaneCoveringAndORUpperCore PNP.BHMS18AlonFurediAndLittlewoodOffordCore
/-! ## Section 1: Potential Function (`Def 4.6`), `[BHMS18-E2]`, & Repaired `Claim 4.9` -/
/-- **Definition 4.6 (`linFormWeight`):** `w(L) = 0` if `supp(L) = ∅`, else `1 / (Nat.log 2 (2 * |supp(L)|))^2`. -/
noncomputable def linFormWeight {n : ℕ} (L : LinearForm n) : ℝ :=
  if L.support.card = 0 then 0 else 1 / ((Nat.log 2 (2 * L.support.card) : ℕ) : ℝ) ^ 2
/-- `0 ≤ linFormWeight L ≤ 1` for every linear form `L`. -/
theorem linFormWeight_bounds {n : ℕ} (L : LinearForm n) : 0 ≤ linFormWeight L ∧ linFormWeight L ≤ 1 := by
  unfold linFormWeight
  by_cases h0 : L.support.card = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ (Nat.log 2 (2 * L.support.card) : ℝ) := by
      exact_mod_cast Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ 2 * L.support.card)
    exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith only [h1]) (by positivity)⟩
/-- Dyadic `(0, *)`-restriction distribution `ρ_{1 / 2^{ℓ-1}}` used at epoch `ℓ`. -/
def epochRestrictDist (n ℓ : ℕ) : FinDist (Fin n → ZeroStar) :=
  restrictDist n (1 / (2 : ℚ) ^ (ℓ - 1)) (by positivity)
    (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow (ℓ - 1) 2 (by norm_num))
/-- **Definition 4.6 (`potentialPhi`):** Epoch-`ℓ` potential `Φ_ℓ(L) = 𝔼_{ρ ~ ρ_{1/2^{ℓ-1}}}[w(L|_ρ)]`. -/
noncomputable def potentialPhi {n : ℕ} (ℓ : ℕ) (L : LinearForm n) : ℝ :=
  expectR (epochRestrictDist n ℓ) (fun ρ => linFormWeight (restrictLinForm L ρ))
/-- `0 ≤ potentialPhi ℓ L` and `potentialPhi ℓ L = 0` when `L.support = ∅`. -/
theorem potentialPhi_nonneg_and_zero {n : ℕ} (ℓ : ℕ) (L : LinearForm n) :
    0 ≤ potentialPhi ℓ L ∧ (L.support.card = 0 → potentialPhi ℓ L = 0) := by
  refine ⟨Finset.sum_nonneg fun ρ _ => mul_nonneg
    (by exact_mod_cast (epochRestrictDist n ℓ).nonneg ρ) (linFormWeight_bounds _).1, fun h0 => ?_⟩
  unfold potentialPhi expectR; refine Finset.sum_eq_zero fun ρ _ => ?_
  have hsub : (restrictLinForm L ρ).support.card = 0 := by
    rw [(restrictLinForm_spec L ρ).2]; have := Finset.card_filter_le L.support (fun i => ρ i = .star); omega
  simp [linFormWeight, hsub]
/-- Generating-function identity `𝔼_{ρ ~ ρ_q}[α ^ |(L|_ρ).support|] = (1 - q * (1 - α)) ^ |L.support|`. -/
theorem expectR_pow_restrict_support_card {n : ℕ} (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (L : LinearForm n) (α : ℝ) :
    expectR (restrictDist n q hq0 hq1) (fun ρ => α ^ (restrictLinForm L ρ).support.card) =
      (1 - (q : ℝ) * (1 - α)) ^ L.support.card := by
  unfold expectR restrictDist; dsimp only
  have hterm : ∀ ρ : Fin n → ZeroStar,
      (((∏ i : Fin n, if ρ i = .star then q else 1 - q : ℚ) : ℝ) * α ^ (restrictLinForm L ρ).support.card) =
      ∏ i : Fin n, ((if ρ i = .star then (q : ℝ) else 1 - (q : ℝ)) *
        (if i ∈ L.support ∧ ρ i = .star then α else 1)) := fun ρ => by
    have hpow : α ^ (L.support.filter (fun i => ρ i = .star)).card =
        ∏ i : Fin n, (if i ∈ L.support ∧ ρ i = .star then α else 1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 2; ext i; simp
    rw [(restrictLinForm_spec L ρ).2, hpow, Rat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ρ i <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (r : ZeroStar) =>
    (if r = .star then (q : ℝ) else 1 - (q : ℝ)) * (if i ∈ L.support ∧ r = .star then α else 1))]
  have hfactor : ∀ i : Fin n,
      (∑ r : ZeroStar, (if r = .star then (q : ℝ) else 1 - (q : ℝ)) *
        (if i ∈ L.support ∧ r = .star then α else 1)) =
      if i ∈ L.support then 1 - (q : ℝ) * (1 - α) else 1 := fun i => by
    have hzs : (Finset.univ : Finset ZeroStar) = {.zero, .star} := rfl
    rw [hzs, Finset.sum_pair (by decide)]
    by_cases hi : i ∈ L.support
    · simp [hi]; ring
    · simp [hi]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; congr 2; ext i; simp
/-- **`[BHMS18-E2]` Refutation (`Claim 4.9` Published Bound `≤ 2` Fails at `k = 3`):** -/
theorem bhms18_e2_claim4_9_k3_refutation :
    (∑ ℓ ∈ Finset.Icc (2 : ℕ) 11, (1 - (1 - 1 / (2 : ℚ) ^ (ℓ - 1)) ^ 3)) = 2297730633 / 1073741824 ∧
    (2 : ℚ) < 2297730633 / 1073741824 := by
  rw [show Finset.Icc (2 : ℕ) 11 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]; norm_num
/-- **Repaired `Claim 4.9` (`bhms18_claim4_9_repaired`):** `∑_{ℓ ∈ Icc (⌊log₂ k⌋ + 1) M} Φ_ℓ(L) < 4`. -/
theorem bhms18_claim4_9_repaired {n : ℕ} (L : LinearForm n) (M : ℕ) :
    ∑ ℓ ∈ Finset.Icc (Nat.log 2 L.support.card + 1) M, potentialPhi ℓ L < 4 := by
  set k := L.support.card; set b := Nat.log 2 k
  by_cases hk0 : k = 0
  · rw [Finset.sum_eq_zero fun ℓ _ => (potentialPhi_nonneg_and_zero ℓ L).2 hk0]; norm_num
  · have hsingle : ∀ ℓ : ℕ, potentialPhi ℓ L ≤ (k : ℝ) / (2 : ℝ) ^ (ℓ - 1) := fun ℓ => by
      set q : ℚ := 1 / (2 : ℚ) ^ (ℓ - 1)
      have hq0 : (0 : ℚ) ≤ q := by positivity
      have hq1 : q ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow (ℓ - 1) 2 (by norm_num)
      have hpt : ∀ ρ : Fin n → ZeroStar,
          linFormWeight (restrictLinForm L ρ) ≤ 1 - (0 : ℝ) ^ (restrictLinForm L ρ).support.card := fun ρ => by
        by_cases hc : (restrictLinForm L ρ).support.card = 0
        · simp [linFormWeight, hc]
        · rw [zero_pow hc, sub_zero]; exact (linFormWeight_bounds _).2
      have hexp_le : potentialPhi ℓ L ≤ 1 - (1 - (q : ℝ)) ^ k := by
        unfold potentialPhi epochRestrictDist
        have hsum_le : expectR (restrictDist n q hq0 hq1) (fun ρ => linFormWeight (restrictLinForm L ρ)) ≤
            expectR (restrictDist n q hq0 hq1) (fun ρ => 1 - (0 : ℝ) ^ (restrictLinForm L ρ).support.card) :=
          Finset.sum_le_sum fun ρ _ =>
            mul_le_mul_of_nonneg_left (hpt ρ) (by exact_mod_cast (restrictDist n q hq0 hq1).nonneg ρ)
        have hlin : expectR (restrictDist n q hq0 hq1) (fun ρ => 1 - (0 : ℝ) ^ (restrictLinForm L ρ).support.card) =
            1 - expectR (restrictDist n q hq0 hq1) (fun ρ => (0 : ℝ) ^ (restrictLinForm L ρ).support.card) := by
          unfold expectR; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [show (∑ ρ : Fin n → ZeroStar, ((restrictDist n q hq0 hq1).p ρ : ℝ)) = 1 by
            exact_mod_cast (restrictDist n q hq0 hq1).sum_one]
        rw [hlin, expectR_pow_restrict_support_card q hq0 hq1 L 0, sub_zero, mul_one] at hsum_le
        exact hsum_le
      have hbern : ∀ m : ℕ, 1 - (m : ℝ) * (q : ℝ) ≤ (1 - (q : ℝ)) ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]; have hqR1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
          have hstep : 1 - ((m + 1 : ℕ) : ℝ) * (q : ℝ) ≤ (1 - (m : ℝ) * (q : ℝ)) * (1 - (q : ℝ)) := by
            push_cast; have hnn := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (q : ℝ))
            nlinarith only [hnn]
          exact hstep.trans (mul_le_mul_of_nonneg_right ih (by linarith))
      have hqR : (k : ℝ) * (q : ℝ) = (k : ℝ) / (2 : ℝ) ^ (ℓ - 1) := by dsimp only [q]; push_cast; ring
      linarith [hbern k]
    by_cases hMb : M < b + 1
    · rw [Finset.Icc_eq_empty (by omega)]; norm_num
    · have hgeom : (∑ j ∈ Finset.range (M - b), (1 / (2 : ℝ) ^ j)) ≤ 2 := by
        suffices h : ∀ m : ℕ, (∑ j ∈ Finset.range m, (1 / (2 : ℝ) ^ j)) = 2 - 2 / (2 : ℝ) ^ m by
          rw [h (M - b)]; linarith [show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (M - b) by positivity]
        intro m; induction m with | zero => norm_num | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      have hreindex : (∑ ℓ ∈ Finset.Icc (b + 1) M, (k : ℝ) / (2 : ℝ) ^ (ℓ - 1)) =
          ((k : ℝ) / (2 : ℝ) ^ b) * ∑ j ∈ Finset.range (M - b), (1 / (2 : ℝ) ^ j) := by
        rw [Finset.mul_sum]
        have himg : Finset.Icc (b + 1) M = (Finset.range (M - b)).image (fun j => b + 1 + j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨x - (b + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
        rw [himg, Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show b + 1 + j - 1 = b + j by omega, pow_add]; ring
      have hk_lt : (k : ℝ) / (2 : ℝ) ^ b < 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k; rw [pow_succ'] at hlt
        exact_mod_cast hlt
      calc ∑ ℓ ∈ Finset.Icc (b + 1) M, potentialPhi ℓ L
          ≤ ∑ ℓ ∈ Finset.Icc (b + 1) M, (k : ℝ) / (2 : ℝ) ^ (ℓ - 1) := Finset.sum_le_sum fun ℓ _ => hsingle ℓ
        _ = ((k : ℝ) / (2 : ℝ) ^ b) * ∑ j ∈ Finset.range (M - b), (1 / (2 : ℝ) ^ j) := hreindex
        _ ≤ ((k : ℝ) / (2 : ℝ) ^ b) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ < 4 := by linarith
/-! ## Section 2: `[BHMS18-E3]`, rational `Claim 4.10` (`≤ 5`), & `Proposition 4.7` (`C = 9`) -/
/-- **`[BHMS18-E3]` Refutation (`ℓ = 0` Invalid `p = 2` & `Bin(160, 1/8) ≤ 10` > `(60/163)^5 > e^{-5}`):** -/
theorem bhms18_e3_claim4_10_chernoff_and_ell0_refutation :
    (1 / ((2 : ℚ) ^ ((0 : ℤ) - 1)) = 2 ∧ (1 : ℚ) < 1 / ((2 : ℚ) ^ ((0 : ℤ) - 1))) ∧
    ((∑ j ∈ Finset.range 6, (1 : ℚ) / (Nat.factorial j : ℚ)) = 163 / 60 ∧
     ((60 / 163 : ℚ) ^ 5) <
       ((Nat.choose 160 8 * 7 ^ 152 + Nat.choose 160 9 * 7 ^ 151 +
         Nat.choose 160 10 * 7 ^ 150 : ℕ) : ℚ) / (8 : ℚ) ^ 160) := by
  have hc8 : Nat.choose 160 8 = 8917061687820 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 160 8
    norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h; omega
  have hc9 : Nat.choose 160 9 = 150599264060960 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 160 9
    norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h; omega
  have hc10 : Nat.choose 160 10 = 2274048887320496 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 160 10
    norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h; omega
  refine ⟨⟨by norm_num, by norm_num⟩,
    ⟨by rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]; norm_num [Nat.factorial_succ], ?_⟩⟩
  rw [hc8, hc9, hc10, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num
/-- Pure rational inequality `2 * (1 - 1 / (2 * D)) ^ (2 * D) ≤ 3 / 4` for all `D ≥ 1` (rational). -/
theorem two_mul_one_sub_inv_two_mul_pow_le_three_quarters {D : ℕ} (hD : 1 ≤ D) :
    2 * (1 - 1 / (2 * (D : ℝ))) ^ (2 * D) ≤ 3 / 4 := by
  by_cases hD1 : D = 1
  · subst hD1; norm_num
  · set r : ℕ := 2 * D - 1
    have hr3 : 3 ≤ r := by omega
    have hr1 : r + 1 = 2 * D := by omega
    have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hbase_eq : 1 - 1 / (2 * (D : ℝ)) = 1 / (1 + 1 / (r : ℝ)) := by
      rw [show (2 * (D : ℝ)) = (r : ℝ) + 1 by exact_mod_cast hr1.symm]; field_simp; ring
    have hbinom4 : (8 / 3 : ℝ) ≤ (1 + 1 / (r : ℝ)) ^ (r + 1) := by
      rw [add_comm (1 : ℝ), add_pow]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : 4 ≤ r + 1 + 1)) fun _ _ _ => by positivity)
      have hc2 : (Nat.choose (r + 1) 2 : ℝ) = ((r : ℝ) + 1) * (r : ℝ) / 2 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (r + 1) 2
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel, mul_one] at h
        norm_num [Nat.factorial_succ] at h
        have hR : (r : ℝ) * ((r : ℝ) + 1) = (2 : ℝ) * (Nat.choose (r + 1) 2 : ℝ) := by exact_mod_cast h
        linarith
      have hc3 : (Nat.choose (r + 1) 3 : ℝ) = ((r : ℝ) + 1) * (r : ℝ) * ((r : ℝ) - 1) / 6 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (r + 1) 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel, mul_one] at h
        norm_num [Nat.factorial_succ] at h
        have hR : ((r - 1 : ℕ) : ℝ) * ((r : ℝ) * ((r : ℝ) + 1)) = (6 : ℝ) * (Nat.choose (r + 1) 3 : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hR; linarith
      rw [show Finset.range 4 = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
        Nat.choose_one_right, Nat.cast_add, hc2, hc3]
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 6 * (r : ℝ) ^ 3)
      have hne : (r : ℝ) ≠ 0 := ne_of_gt hrR_pos
      have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      rw [show (1 + (1 / (r : ℝ) * ((r : ℝ) + 1) + ((1 / (r : ℝ)) ^ 2 * (((r : ℝ) + 1) * (r : ℝ) / 2) +
          (1 / (r : ℝ)) ^ 3 * (((r : ℝ) + 1) * (r : ℝ) * ((r : ℝ) - 1) / 6)))) * (6 * (r : ℝ) ^ 3) =
          16 * (r : ℝ) ^ 3 + 9 * (r : ℝ) ^ 2 - (r : ℝ) by field_simp; ring]
      nlinarith only [hr3R]
    rw [← hr1, hbase_eq, one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]; linarith
/-- Elementary telescoping sum `∑_{j=0}^{b-1} 1 / (j + 1)^2 ≤ 2` (`0` `π^2 / 6`). -/
theorem sum_inv_sq_succ_le_two (b : ℕ) : (∑ j ∈ Finset.range b, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  cases b with
  | zero => simp
  | succ m =>
    suffices h : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) ≤
        2 - 1 / ((m + 1 : ℕ) : ℝ) from (h m).trans (by linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity])
    intro m; induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 1 + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2), div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; have hm_nn := Nat.cast_nonneg (α := ℝ) m; nlinarith only [hm_nn]
      linarith
/-- **Repaired `Claim 4.10` (`bhms18_claim4_10_repaired`, rational):** `∑_{ℓ=1}^{⌊log₂ |supp(L)|⌋} Φ_ℓ(L) ≤ 5`.
-/
theorem bhms18_claim4_10_repaired {n : ℕ} (L : LinearForm n) (hL : 1 ≤ L.support.card) :
    ∑ ℓ ∈ Finset.Icc 1 (Nat.log 2 L.support.card), potentialPhi ℓ L ≤ 5 := by
  set k := L.support.card; set b := Nat.log 2 k
  have hpow_b : 2 ^ b ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hper_ell : ∀ ℓ ∈ Finset.Icc 1 b,
      potentialPhi ℓ L ≤ 1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 + (3 / 4 : ℝ) ^ (b - ℓ + 1) := by
    intro ℓ hℓ; rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓb⟩
    set D : ℕ := 2 ^ (ℓ - 1); have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by norm_num)
    have h2D : 2 * D = 2 ^ ℓ := by dsimp only [D]; conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    set m : ℕ := k / (2 * D)
    have hm_pow : 2 ^ (b - ℓ) ≤ m := by
      rw [Nat.le_div_iff_mul_le (by omega), h2D, ← pow_add, show b - ℓ + ℓ = b by omega]; exact hpow_b
    have hm_ge : b - ℓ + 1 ≤ m := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans hm_pow
    have hpt : ∀ ρ : Fin n → ZeroStar, linFormWeight (restrictLinForm L ρ) ≤
        1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 + (if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0) := fun ρ => by
      by_cases hle : (restrictLinForm L ρ).support.card ≤ m
      · simp only [hle, ↓reduceIte]
        linarith [(linFormWeight_bounds (restrictLinForm L ρ)).2,
          show (0 : ℝ) ≤ 1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 by positivity]
      · simp only [hle, ↓reduceIte, add_zero]
        have hgt : 2 ^ (b - ℓ) < (restrictLinForm L ρ).support.card := lt_of_le_of_lt hm_pow (by omega)
        have hpos_c : (restrictLinForm L ρ).support.card ≠ 0 := by omega
        unfold linFormWeight; simp only [hpos_c, ↓reduceIte]
        have hlog_ge : b - ℓ + 1 ≤ Nat.log 2 (2 * (restrictLinForm L ρ).support.card) :=
          Nat.le_log_of_pow_le (by norm_num) (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hgt.le)
        have hlogR : ((b - ℓ + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (2 * (restrictLinForm L ρ).support.card) : ℝ) := by
          exact_mod_cast hlog_ge
        have hbpos : (0 : ℝ) < ((b - ℓ + 1 : ℕ) : ℝ) := by positivity
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hlogR, hbpos])
    have hphi_split : potentialPhi ℓ L ≤ 1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 +
        expectR (epochRestrictDist n ℓ) (fun ρ => if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0) := by
      unfold potentialPhi
      have h1 : expectR (epochRestrictDist n ℓ) (fun ρ => linFormWeight (restrictLinForm L ρ)) ≤
          expectR (epochRestrictDist n ℓ) (fun ρ => 1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 +
            (if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun ρ _ =>
          mul_le_mul_of_nonneg_left (hpt ρ) (by exact_mod_cast (epochRestrictDist n ℓ).nonneg ρ)
      have h2 : expectR (epochRestrictDist n ℓ) (fun ρ => 1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 +
            (if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0)) =
          1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 +
            expectR (epochRestrictDist n ℓ) (fun ρ => if (restrictLinForm L ρ).support.card ≤ m then 1 else 0) := by
        unfold expectR; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [show (∑ ρ : Fin n → ZeroStar, ((epochRestrictDist n ℓ).p ρ : ℝ)) = 1 by
          exact_mod_cast (epochRestrictDist n ℓ).sum_one, one_mul]
      linarith
    have htail_le : expectR (epochRestrictDist n ℓ)
        (fun ρ => if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0) ≤ (3 / 4 : ℝ) ^ (b - ℓ + 1) := by
      have hmgf_pt : ∀ ρ : Fin n → ZeroStar,
          (1 / 2 : ℝ) ^ m * (if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0) ≤
            (1 / 2 : ℝ) ^ (restrictLinForm L ρ).support.card := fun ρ => by
        by_cases hle : (restrictLinForm L ρ).support.card ≤ m
        · simp only [hle, ↓reduceIte, mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        · simp only [hle, ↓reduceIte, mul_zero]; positivity
      have hmgf_exp : (1 / 2 : ℝ) ^ m * expectR (epochRestrictDist n ℓ)
          (fun ρ => if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0) ≤
          (1 - 1 / (2 * (D : ℝ))) ^ k := by
        have hle1 : (1 / 2 : ℝ) ^ m * expectR (epochRestrictDist n ℓ)
            (fun ρ => if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0) ≤
            expectR (epochRestrictDist n ℓ) (fun ρ => (1 / 2 : ℝ) ^ (restrictLinForm L ρ).support.card) := by
          unfold expectR; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ _ => ?_
          rw [mul_left_comm ((1 / 2 : ℝ) ^ m)]
          exact mul_le_mul_of_nonneg_left (hmgf_pt ρ) (by exact_mod_cast (epochRestrictDist n ℓ).nonneg ρ)
        unfold epochRestrictDist at hle1
        rw [expectR_pow_restrict_support_card _ _ _ L (1 / 2 : ℝ)] at hle1
        rwa [show 1 - ((1 / (2 : ℚ) ^ (ℓ - 1) : ℚ) : ℝ) * (1 - 1 / 2) = 1 - 1 / (2 * (D : ℝ)) by
          dsimp only [D]; push_cast; ring] at hle1
      have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (2 * (D : ℝ)) := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * D)
      have hpow_km : (1 - 1 / (2 * (D : ℝ))) ^ k ≤ ((1 - 1 / (2 * (D : ℝ))) ^ (2 * D)) ^ m := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hbase_nn
          (by linarith [div_pos one_pos (by positivity : (0 : ℝ) < 2 * D)]) (Nat.mul_div_le k (2 * D))
      have hmul2 : expectR (epochRestrictDist n ℓ)
          (fun ρ => if (restrictLinForm L ρ).support.card ≤ m then (1 : ℝ) else 0) ≤
          (2 * (1 - 1 / (2 * (D : ℝ))) ^ (2 * D)) ^ m := by
        have h1 := mul_le_mul_of_nonneg_left (hmgf_exp.trans hpow_km) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul, ← mul_pow] at h1
        exact h1
      exact hmul2.trans ((pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hbase_nn _))
        (two_mul_one_sub_inv_two_mul_pow_le_three_quarters hD1) m).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge))
    linarith
  have hgeom34 : (∑ j ∈ Finset.range b, (3 / 4 : ℝ) ^ (j + 1)) ≤ 3 := by
    suffices h : ∀ m : ℕ, (∑ j ∈ Finset.range m, (3 / 4 : ℝ) ^ (j + 1)) = 3 * (1 - (3 / 4 : ℝ) ^ m) by
      rw [h b]; linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ b by positivity]
    intro m; induction m with | zero => norm_num | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hrev : ∀ f : ℕ → ℝ, (∑ ℓ ∈ Finset.Icc 1 b, f (b - ℓ + 1)) = ∑ j ∈ Finset.range b, f (j + 1) := fun f => by
    have himg : Finset.Icc 1 b = (Finset.range b).image (fun j => b - j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨b - x, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun j₁ hj₁ j₂ hj₂ h => by
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; omega)]
    refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj; congr 1; omega
  calc ∑ ℓ ∈ Finset.Icc 1 b, potentialPhi ℓ L
      ≤ ∑ ℓ ∈ Finset.Icc 1 b, (1 / ((b - ℓ + 1 : ℕ) : ℝ) ^ 2 + (3 / 4 : ℝ) ^ (b - ℓ + 1)) :=
        Finset.sum_le_sum hper_ell
    _ = (∑ j ∈ Finset.range b, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) +
          (∑ j ∈ Finset.range b, (3 / 4 : ℝ) ^ (j + 1)) := by
        rw [Finset.sum_add_distrib, hrev (fun i => (1 : ℝ) / (i : ℝ) ^ 2), hrev (fun i => (3 / 4 : ℝ) ^ i)]
    _ ≤ 5 := by linarith [sum_inv_sq_succ_le_two b]
/-- **Proposition 4.7 (`bhms18_prop4_7_potential_sum_lt_nine`):** `∑_{ℓ=1}^M Φ_ℓ(L) < 9` (`C = 9`, rational). -/
theorem bhms18_prop4_7_potential_sum_lt_nine {n : ℕ} (L : LinearForm n) (M : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 M, potentialPhi ℓ L < 9 := by
  by_cases hk0 : L.support.card = 0
  · rw [Finset.sum_eq_zero fun ℓ _ => (potentialPhi_nonneg_and_zero ℓ L).2 hk0]; norm_num
  · set b := Nat.log 2 L.support.card
    have hcov : Finset.Icc 1 M ⊆ Finset.Icc 1 b ∪ Finset.Icc (b + 1) M := fun ℓ hℓ => by
      rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 b) (Finset.Icc (b + 1) M) :=
      Finset.disjoint_left.mpr fun ℓ h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have hle_u : ∑ ℓ ∈ Finset.Icc 1 M, potentialPhi ℓ L ≤
        (∑ ℓ ∈ Finset.Icc 1 b, potentialPhi ℓ L) + (∑ ℓ ∈ Finset.Icc (b + 1) M, potentialPhi ℓ L) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun ℓ _ _ => (potentialPhi_nonneg_and_zero ℓ L).1).trans_eq
        (Finset.sum_union hdisj)
    linarith [bhms18_claim4_10_repaired L (by omega), bhms18_claim4_9_repaired L M]
/-! ## Section 3: Indexed-Multiset Fuelled Greedy Partition (`Proposition 4.8`) -/
/-- Single greedy variable-accumulation step for `Proposition 4.8`. -/
noncomputable def greedyPartitionStep {n t : ℕ} (K : ℕ) (Ls : Fin t → LinearForm n)
    (state : Finset (Fin t) × Finset (Fin t) × Finset (Fin n)) :
    Finset (Fin t) × Finset (Fin t) × Finset (Fin n) :=
  let cands := state.2.1.filter fun i => ((Ls i).support \ state.2.2).card < K
  if h : cands.Nonempty then (insert h.choose state.1, state.2.1.erase h.choose, state.2.2 ∪ (Ls h.choose).support)
  else state
/-- `m`-step greedy partition runner starting from `(∅, {i | supp(Ls i) ≠ ∅}, ∅)`. -/
noncomputable def runGreedyPartition {n t : ℕ} (K : ℕ) (Ls : Fin t → LinearForm n) :
    ℕ → Finset (Fin t) × Finset (Fin t) × Finset (Fin n)
  | 0 => (∅, Finset.univ.filter fun i : Fin t => (Ls i).support.Nonempty, ∅)
  | m + 1 => greedyPartitionStep K Ls (runGreedyPartition K Ls m)
/-- **Proposition 4.8 (`bhms18_prop4_8_greedy_partition`):** Indexed-multiset greedy variable partition. -/
theorem bhms18_prop4_8_greedy_partition {n t R K : ℕ} (hR : 1 ≤ R) (hK : 1 ≤ K) (Ls : Fin t → LinearForm n)
    (hw : (∑ i : Fin t, linFormWeight (Ls i)) < (R : ℝ) / ((Nat.log 2 (2 * R * K) : ℕ) : ℝ) ^ 2) :
    ∃ (U : Finset (Fin n)) (S_small : Finset (Fin t)), U.card ≤ R * K ∧ S_small.card < R ∧
      (∀ i ∈ S_small, (Ls i).support ⊆ U) ∧
      (∀ i : Fin t, i ∉ S_small → (Ls i).support = ∅ ∨ K ≤ ((Ls i).support \ U).card) := by
  classical
  let rem₀ : Finset (Fin t) := Finset.univ.filter fun i => (Ls i).support.Nonempty
  have hinv : ∀ m : ℕ, let st := runGreedyPartition K Ls m
      Disjoint st.1 st.2.1 ∧ st.1 ∪ st.2.1 = rem₀ ∧ st.1.card ≤ m ∧ st.2.2.card ≤ m * K ∧
      (∀ i ∈ st.1, (Ls i).support ⊆ st.2.2) ∧
      (st.1.card < m → ∀ i ∈ st.2.1, K ≤ ((Ls i).support \ st.2.2).card) := fun m => by
    induction m with
    | zero =>
      dsimp only [runGreedyPartition]
      exact ⟨Finset.disjoint_empty_left _, Finset.empty_union _, le_rfl, by simp,
        fun _ h => by simp at h, fun h => by omega⟩
    | succ m ih =>
      rcases ih with ⟨hdisj, hunion, hcard_le, hU_le, hsubU, hdone⟩
      dsimp only [runGreedyPartition]
      set st := runGreedyPartition K Ls m
      dsimp only [greedyPartitionStep]
      by_cases hne : (st.2.1.filter fun i => ((Ls i).support \ st.2.2).card < K).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hne)]; dsimp only
        set i₀ := hne.choose
        have hspec : i₀ ∈ st.2.1.filter (fun i => ((Ls i).support \ st.2.2).card < K) := hne.choose_spec
        rcases Finset.mem_filter.mp hspec with ⟨hi₀_rm, hi₀_lt⟩
        have hi₀_nch : i₀ ∉ st.1 := Finset.disjoint_right.mp hdisj hi₀_rm
        have hdisj' : Disjoint (insert i₀ st.1) (st.2.1.erase i₀) :=
          Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase i₀ _, hdisj.mono_right (Finset.erase_subset i₀ _)⟩
        have hunion' : insert i₀ st.1 ∪ st.2.1.erase i₀ = rem₀ := by
          ext x; rw [← hunion]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hx : x = i₀
          · subst hx; exact ⟨fun _ => Or.inr hi₀_rm, fun _ => Or.inl (Or.inl rfl)⟩
          · tauto
        have hch_card : (insert i₀ st.1).card = st.1.card + 1 := Finset.card_insert_of_notMem hi₀_nch
        have hU_card : (st.2.2 ∪ (Ls i₀).support).card ≤ (m + 1) * K := by
          rw [show st.2.2 ∪ (Ls i₀).support = st.2.2 ∪ ((Ls i₀).support \ st.2.2) by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto]
          exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hU_le hi₀_lt.le).trans_eq (by ring))
        have hsub' : ∀ i ∈ insert i₀ st.1, (Ls i).support ⊆ st.2.2 ∪ (Ls i₀).support := fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hmem
          · exact Finset.subset_union_right
          · exact (hsubU i hmem).trans Finset.subset_union_left
        have hnot_done : ¬(st.1.card < m) := fun hlt => by have := hdone hlt i₀ hi₀_rm; omega
        exact ⟨hdisj', hunion', by omega, hU_card, hsub', fun _ => by omega⟩
      · rw [dite_eq_right_of_eq_false (eq_false hne)]
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨hdisj, hunion, hcard_le.trans (Nat.le_succ m),
          hU_le.trans (Nat.mul_le_mul_right K (Nat.le_succ m)), hsubU, fun _ i hi => ?_⟩
        by_contra hlt
        have : i ∈ st.2.1.filter (fun i => ((Ls i).support \ st.2.2).card < K) :=
          Finset.mem_filter.mpr ⟨hi, by omega⟩
        simp [hne] at this
  rcases hinv R with ⟨hdisj, hunion, hcard_le, hU_le, hsubU, hdone⟩
  set st := runGreedyPartition K Ls R
  have hcard_lt : st.1.card < R := by
    by_contra hge; have heqR : st.1.card = R := by omega
    have hRK1 : 1 ≤ R * K := Nat.mul_le_mul hR hK
    have hitem_lb : ∀ i ∈ st.1, 1 / ((Nat.log 2 (2 * R * K) : ℕ) : ℝ) ^ 2 ≤ linFormWeight (Ls i) := fun i hi => by
      have hi_rem0 : i ∈ rem₀ := by rw [← hunion]; exact Finset.mem_union_left _ hi
      have hpos_i : (Ls i).support.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.mem_filter.mp hi_rem0).2
      have hle_RK : (Ls i).support.card ≤ R * K := (Finset.card_le_card (hsubU i hi)).trans hU_le
      have hlog_le : Nat.log 2 (2 * (Ls i).support.card) ≤ Nat.log 2 (2 * R * K) :=
        Nat.log_mono_right (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle_RK)
      have hlog1 : 1 ≤ Nat.log 2 (2 * (Ls i).support.card) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      unfold linFormWeight; simp only [hpos_i, ↓reduceIte]
      have hR_le : (Nat.log 2 (2 * (Ls i).support.card) : ℝ) ≤ (Nat.log 2 (2 * R * K) : ℝ) := by exact_mod_cast hlog_le
      have hR1 : (0 : ℝ) < (Nat.log 2 (2 * (Ls i).support.card) : ℝ) := by exact_mod_cast hlog1
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hR_le, hR1])
    have hsum_ge : (R : ℝ) / ((Nat.log 2 (2 * R * K) : ℕ) : ℝ) ^ 2 ≤ ∑ i : Fin t, linFormWeight (Ls i) := by
      calc (R : ℝ) / ((Nat.log 2 (2 * R * K) : ℕ) : ℝ) ^ 2
          = ∑ _i ∈ st.1, (1 : ℝ) / ((Nat.log 2 (2 * R * K) : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_const, heqR, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ st.1, linFormWeight (Ls i) := Finset.sum_le_sum hitem_lb
        _ ≤ ∑ i : Fin t, linFormWeight (Ls i) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => (linFormWeight_bounds (Ls i)).1
    linarith
  refine ⟨st.2.2, st.1, hU_le, hcard_lt, hsubU, fun i hi_nch => ?_⟩
  by_cases hi_rem0 : i ∈ rem₀
  · rw [← hunion, Finset.mem_union] at hi_rem0
    rcases hi_rem0 with h1 | h2; exact False.elim (hi_nch h1); exact Or.inr (hdone hcard_lt i h2)
  · simp only [rem₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hi_rem0
    exact Or.inl hi_rem0
/-! ## Section 4: `[BHMS18-E4]`, Repaired `Theorem 4.5`, & Full `Theorem 1.3` -/
/-- **`[BHMS18-E4]` Refutation (`ε = 1/4` Negative `R`, Non-Strict `2ε - ε = ε`, & `Q''_ρ = 0` vs `Q''_ρ ≠ 0`):** -/
theorem bhms18_e4_thm4_5_parameter_and_complement_refutation :
    (let eps : ℚ := 1 / 4
     (0 < eps ∧ eps < 1 / 3) ∧ 1 / (8 * eps) < 1) ∧
    (∀ ε : ℝ, ¬(2 * ε - ε > ε)) ∧ (∀ q1 q2 : ℝ, q1 ≠ 0 → q2 = 0 → 1 - q1 * q2 = 1) ∧
    (∀ q1 q2 : ℝ, 1 - q1 * q2 ≠ 1 ↔ q1 ≠ 0 ∧ q2 ≠ 0) := by
  refine ⟨by norm_num, fun ε => by linarith, fun _ _ _ h2 => by rw [h2]; ring, fun q1 q2 =>
    ⟨fun h => ⟨fun h1 => h (by rw [h1]; ring), fun h2 => h (by rw [h2]; ring)⟩, fun ⟨h1, h2⟩ heq => ?_⟩⟩
  rcases mul_eq_zero.mp (by linarith : q1 * q2 = 0) with h | h <;> tauto
/-- Finite union bound for `probEventR (unifDist α)` over an arbitrary `Finset ι`. -/
theorem probEventR_unifDist_exists_le_sum {α ι : Type} [Fintype α] [Nonempty α]
    (S : Finset ι) (E : α → Bool) (P : ι → α → Bool)
    (hE : ∀ x, E x = true → ∃ i ∈ S, P i x = true) :
    probEventR (unifDist α) E ≤ ∑ i ∈ S, probEventR (unifDist α) (fun x => P i x) := by
  rw [probEventR_eq_expectR, expectR_unifDist]; simp_rw [probEventR_eq_expectR, expectR_unifDist]
  rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun x _ => ?_
  cases hxb : E x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · simp only [↓reduceIte]; rcases hE x hxb with ⟨i₀, hi₀, hP₀⟩
    have h1 := Finset.single_le_sum (f := fun i => if P i x = true then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hi₀
    simpa [hP₀] using h1
/-- **Repaired `Theorem 4.5` (`bhms18_thm4_5_repaired` — Single-Polynomial Lower Bound on `D_{ε'}`):** -/
theorem bhms18_thm4_5_repaired {n : ℕ} {ε' : ℝ} (hε0 : 0 < ε') (hε81 : ε' < 1 / 81)
    (hn4 : 4 * (log2FloorInv ε' + 1) ≤ n) (P : HCPoly n)
    (hdeg : P.deg = 0 ∨ (18 * (P.deg : ℝ)) / (hardMaxLevel n ε' : ℝ) <
      ((log2FloorInv ε' - 4 : ℕ) : ℝ) /
        ((Nat.log 2 (2 * (log2FloorInv ε' - 4) * (4 * P.deg ^ 2)) : ℕ) : ℝ) ^ 2) :
    letI := Classical.decEq ℝ
    ∃ hM : 1 ≤ hardMaxLevel n ε',
      3 * ε' < probEventR (hardDist n (hardMaxLevel n ε') hM)
        (fun x => decide (P.evalBool x ≠ orReal n x)) := by
  classical
  set k' := log2FloorInv ε'
  have hk'6 : 6 ≤ k' := by
    have h81 : (64 : ℝ) ≤ 1 / ε' := by rw [le_div_iff₀ hε0]; linarith
    have hfl64 : 64 ≤ Nat.floor (1 / ε') := by rw [Nat.le_floor_iff (by positivity)]; exact_mod_cast h81
    exact Nat.le_log_of_pow_le (by norm_num) ((by norm_num : 2 ^ 6 ≤ 64).trans hfl64)
  set R : ℕ := k' - 4
  have h16eps : 16 * ε' ≤ 1 / (2 : ℝ) ^ R := by
    have hlo := (log2FloorInv_bounds hε0 (by linarith)).1
    rw [show (2 : ℝ) ^ k' = 16 * (2 : ℝ) ^ R by rw [show k' = 4 + R by omega, pow_add]; norm_num] at hlo
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ hε0).mp hlo]
  set M := hardMaxLevel n ε'
  have hM2 : 2 ≤ M := Nat.le_log_of_pow_le (by norm_num)
    (by rw [Nat.le_div_iff_mul_le (by omega)]; norm_num; exact hn4)
  have hM1 : 1 ≤ M := by omega
  refine ⟨hM1, ?_⟩
  have hD_zero := bhms18_claim4_4_hardDist_zero_lt hε0 (by linarith) hM1
  have herr_from_ne1 : probEventR (hardDist n M hM1) (fun x => decide (P.evalBool x ≠ 1)) -
      (((hardDist n M hM1).p (fun _ => false) : ℚ) : ℝ) ≤
      probEventR (hardDist n M hM1) (fun x => decide (P.evalBool x ≠ orReal n x)) := by
    unfold probEventR probEvent; push_cast; rw [sub_le_iff_le_add]
    have hp0 : (((hardDist n M hM1).p (fun _ => false) : ℚ) : ℝ) =
        ∑ x : Fin n → Bool, if x = (fun _ => false) then
          (((hardDist n M hM1).p (fun _ => false) : ℚ) : ℝ) else 0 := by simp
    rw [hp0, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn : (0 : ℝ) ≤ (((hardDist n M hM1).p x : ℚ) : ℝ) := by exact_mod_cast (hardDist n M hM1).nonneg x
    by_cases hx0 : x = (fun _ => false)
    · subst hx0; simp only [↓reduceIte]; split_ifs <;> push_cast <;> linarith
    · have hex : ∃ i, x i = true := by
        by_contra hall; push Not at hall; exact hx0 (funext fun i => Bool.eq_false_iff.mpr (hall i))
      simp only [orReal_eq_one_of_exists_true hex, hx0, ↓reduceIte, add_zero]; exact le_rfl
  rcases hdeg with ht0 | hsmall_deg
  · have hall0 : ∀ x : Fin n → Bool, P.evalBool x = 0 := fun x => by
      unfold HCPoly.evalBool HCPoly.eval HCPoly.prodOneMinus
      simp [List.eq_nil_of_length_eq_zero ht0]
    have hne1 : probEventR (hardDist n M hM1) (fun x => decide (P.evalBool x ≠ 1)) = 1 := by
      unfold probEventR probEvent; simp [hall0]; exact_mod_cast (hardDist n M hM1).sum_one
    linarith
  · set t := P.deg
    have ht1 : 1 ≤ t := by
      by_contra ht0; have h0 : t = 0 := by omega
      simp [t, h0] at hsmall_deg
    set K : ℕ := 4 * t ^ 2
    have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith only [ht1]
    let Ls : Fin t → LinearForm n := fun i => P.forms.get (i.cast rfl)
    have hprod_Ls : ∀ (ρ : Fin n → ZeroStar) (x : Fin n → Bool),
        (restrictHCPoly P ρ).prodOneMinus (boolVec x) =
          ∏ i : Fin t, (1 - (restrictLinForm (Ls i) ρ).evalBool x) := fun ρ x => by
      unfold restrictHCPoly HCPoly.prodOneMinus LinearForm.evalBool
      rw [← List.prod_ofFn]
      exact congrArg List.prod (List.ext_getElem (by simp [t, HCPoly.deg]) fun j _ _ => by simp [Ls]; rfl)
    set thr : ℝ := (18 * (t : ℝ)) / (M : ℝ)
    have hthr_pos : 0 < thr := by positivity
    let W : (Fin n → ZeroStar) → ℝ := fun ρ => ∑ i : Fin t, linFormWeight (restrictLinForm (Ls i) ρ)
    let Good : (Fin n → ZeroStar) → Bool := fun ρ => decide (W ρ < thr)
    have havg_W : (1 / (M : ℝ)) * (∑ ℓ ∈ Finset.Icc 1 M, expectR (epochRestrictDist n ℓ) W) <
        (9 * (t : ℝ)) / (M : ℝ) := by
      have hswap : ∀ ℓ : ℕ, expectR (epochRestrictDist n ℓ) W = ∑ i : Fin t, potentialPhi ℓ (Ls i) := fun ℓ => by
        unfold expectR W potentialPhi; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
      simp_rw [hswap]; rw [Finset.sum_comm]
      have hsum_lt : (∑ i : Fin t, ∑ ℓ ∈ Finset.Icc 1 M, potentialPhi ℓ (Ls i)) < ∑ _i : Fin t, (9 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (letI : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩; Finset.univ_nonempty)
          fun i _ => bhms18_prop4_7_potential_sum_lt_nine (Ls i) M
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      exact (mul_lt_mul_of_pos_left hsum_lt (by positivity)).trans_eq (by ring)
    have hmarkov_good : (1 / 2 : ℝ) ≤
        (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M, probEventR (epochRestrictDist n ℓ) Good := by
      have hpt_m : ∀ ρ : Fin n → ZeroStar, thr * (1 - if Good ρ = true then (1 : ℝ) else 0) ≤ W ρ := fun ρ => by
        dsimp only [Good]
        split_ifs with h
        · rw [sub_self, mul_zero]; exact Finset.sum_nonneg fun _ _ => (linFormWeight_bounds _).1
        · have hge : ¬(W ρ < thr) := fun hlt => h (decide_eq_true hlt)
          linarith
      have hper_ℓ : ∀ ℓ : ℕ, thr * (1 - probEventR (epochRestrictDist n ℓ) Good) ≤
          expectR (epochRestrictDist n ℓ) W := fun ℓ => by
        rw [probEventR_eq_expectR]
        have h1 : thr * (1 - expectR (epochRestrictDist n ℓ) (fun ρ => if Good ρ = true then (1 : ℝ) else 0)) =
            expectR (epochRestrictDist n ℓ) (fun ρ => thr * (1 - if Good ρ = true then (1 : ℝ) else 0)) := by
          unfold expectR
          have hcomm : ∀ ρ : Fin n → ZeroStar,
              ((epochRestrictDist n ℓ).p ρ : ℝ) * (thr * (1 - if Good ρ = true then (1 : ℝ) else 0)) =
              thr * (((epochRestrictDist n ℓ).p ρ : ℝ) -
                ((epochRestrictDist n ℓ).p ρ : ℝ) * if Good ρ = true then 1 else 0) := fun _ => by ring
          simp_rw [hcomm, ← Finset.mul_sum, Finset.sum_sub_distrib]
          rw [show (∑ ρ : Fin n → ZeroStar, ((epochRestrictDist n ℓ).p ρ : ℝ)) = 1 by
            exact_mod_cast (epochRestrictDist n ℓ).sum_one]
        rw [h1]; exact Finset.sum_le_sum fun ρ _ =>
          mul_le_mul_of_nonneg_left (hpt_m ρ) (by exact_mod_cast (epochRestrictDist n ℓ).nonneg ρ)
      have havg_m : thr * (1 - (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M, probEventR (epochRestrictDist n ℓ) Good) ≤
          (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M, expectR (epochRestrictDist n ℓ) W := by
        have hmul := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.Icc 1 M) => hper_ℓ ℓ) (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
        have hlhs : (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M, thr * (1 - probEventR (epochRestrictDist n ℓ) Good) =
            thr * (1 - (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M, probEventR (epochRestrictDist n ℓ) Good) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          have hcard : (Finset.Icc 1 M).card = M := by simp
          simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          field_simp
        rwa [hlhs] at hmul
      have hlt_thr : thr * (1 - (1 / (M : ℝ)) *
          ∑ ℓ ∈ Finset.Icc 1 M, probEventR (epochRestrictDist n ℓ) Good) < thr * (1 / 2) :=
        havg_m.trans_lt (havg_W.trans_eq (by dsimp only [thr]; ring))
      linarith [(mul_lt_mul_iff_right₀ hthr_pos).mp hlt_thr]
    have hgood_err : ∀ ρ : Fin n → ZeroStar, Good ρ = true →
        8 * ε' ≤ probEventR (unifDist (Fin n → Bool))
          (fun x => decide (P.evalBool (applyZeroStar ρ x) ≠ 1)) := fun ρ hgood => by
      have hW_lt : (∑ i : Fin t, linFormWeight (restrictLinForm (Ls i) ρ)) <
          (R : ℝ) / ((Nat.log 2 (2 * R * K) : ℕ) : ℝ) ^ 2 := (of_decide_eq_true hgood).trans hsmall_deg
      rcases bhms18_prop4_8_greedy_partition (by omega) hK1
        (fun i => restrictLinForm (Ls i) ρ) hW_lt with ⟨U, S_small, _, hScard, hSsub, hScompl⟩
      let Q1 : (Fin n → Bool) → ℝ := fun x => ∏ i ∈ S_small, (1 - (restrictLinForm (Ls i) ρ).evalBool x)
      let Q2 : (Fin n → Bool) → ℝ := fun x => ∏ i ∈ S_smallᶜ, (1 - (restrictLinForm (Ls i) ρ).evalBool x)
      have hQ1_deg : IsCubeDegLe Q1 R := by
        have hlin_deg : ∀ i : Fin t, IsCubeDegLe (fun x => 1 - (restrictLinForm (Ls i) ρ).evalBool x) 1 := fun i => by
          have heq : (fun x => 1 - (restrictLinForm (Ls i) ρ).evalBool x) =
              (fun x => MvPolynomial.eval (boolVec x) (1 - (restrictLinForm (Ls i) ρ).toMvPoly)) := by
            funext x; rw [map_sub, map_one, (restrictLinForm (Ls i) ρ).toMvPoly_spec.2]; rfl
          rw [heq]
          have hc1 : ((1 : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 0 := by
            change (MvPolynomial.C (1 : ℝ)).totalDegree ≤ 0; simp
          exact (IsCubeDegLe.of_mvPolynomial _).mono ((MvPolynomial.totalDegree_sub _ _).trans
            (max_le (hc1.trans (by omega)) (restrictLinForm (Ls i) ρ).toMvPoly_spec.1))
        refine (IsCubeDegLe.finset_prod S_small _ (fun _ => 1) fun i _ => hlin_deg i).mono ?_
        simp only [Finset.sum_const, smul_eq_mul, mul_one]; omega
      have hAF : 16 * ε' ≤ probEventR (unifDist (Fin n → Bool)) (fun x => decide (Q1 x ≠ 0)) :=
        h16eps.trans (alon_furedi_isCubeDegLe hQ1_deg
          ⟨fun _ => false, by dsimp only [Q1]; simp [LinearForm.evalBool_all_false]⟩)
      have hQ1_onlyU : ∀ (u : ↑U → Bool) (w₁ w₂ : ↑(Uᶜ) → Bool),
          decide (Q1 (mergeFinset U u w₁) ≠ 0) = decide (Q1 (mergeFinset U u w₂) ≠ 0) := fun u w₁ w₂ => by
        suffices h : Q1 (mergeFinset U u w₁) = Q1 (mergeFinset U u w₂) by rw [h]
        dsimp only [Q1]; refine Finset.prod_congr rfl fun i hi => ?_
        congr 1; unfold LinearForm.evalBool LinearForm.eval; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ (restrictLinForm (Ls i) ρ).support
        · have hjU : j ∈ U := hSsub i hi hj
          have hm : mergeFinset U u w₁ j = mergeFinset U u w₂ j := by simp [mergeFinset, hjU]
          rw [show boolVec (mergeFinset U u w₁) j = boolVec (mergeFinset U u w₂) j by
            unfold boolVec; rw [hm]]
        · rw [LinearForm.mem_support_iff, not_not] at hj; simp [hj]
      have hQ2_cond : ∀ u : ↑U → Bool,
          (1 / 2 : ℝ) ≤ probEventR (unifDist (↑(Uᶜ) → Bool))
            (fun w => decide (Q2 (mergeFinset U u w) ≠ 0)) := fun u => by
        have hiff0 : ∀ w : ↑(Uᶜ) → Bool, Q2 (mergeFinset U u w) = 0 ↔
            ∃ i ∈ S_smallᶜ, (restrictLinForm (Ls i) ρ).evalBool (mergeFinset U u w) = 1 := fun w => by
          dsimp only [Q2]; rw [Finset.prod_eq_zero_iff]
          exact ⟨fun ⟨i, hi, h0⟩ => ⟨i, hi, by linarith⟩, fun ⟨i, hi, h1⟩ => ⟨i, hi, by linarith⟩⟩
        have hzero_ub : probEventR (unifDist (↑(Uᶜ) → Bool))
            (fun w => decide (Q2 (mergeFinset U u w) = 0)) ≤ 1 / 2 := by
          refine (probEventR_unifDist_exists_le_sum S_smallᶜ
            (fun w => decide (Q2 (mergeFinset U u w) = 0))
            (fun i w => decide ((restrictLinForm (Ls i) ρ).evalBool (mergeFinset U u w) = 1))
            fun w hw => ?_).trans ?_
          · rcases (hiff0 w).mp (of_decide_eq_true hw) with ⟨i, hi, h1⟩
            exact ⟨i, hi, decide_eq_true h1⟩
          · have hsqrtK : Real.sqrt (K : ℝ) = 2 * (t : ℝ) := by
              dsimp only [K]; push_cast
              rw [show (4 : ℝ) * (t : ℝ) ^ 2 = (2 * (t : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
            have hitem : ∀ i ∈ S_smallᶜ, probEventR (unifDist (↑(Uᶜ) → Bool))
                (fun w => decide ((restrictLinForm (Ls i) ρ).evalBool (mergeFinset U u w) = 1)) ≤
                1 / (2 * (t : ℝ)) := fun i hi => by
              rcases hScompl i (Finset.mem_compl.mp hi) with hemp | hlarge
              · have hall0 : ∀ w, (restrictLinForm (Ls i) ρ).evalBool (mergeFinset U u w) = 0 :=
                  fun _ => LinearForm.eval_eq_zero_of_support_empty hemp _
                rw [show probEventR (unifDist (↑(Uᶜ) → Bool))
                  (fun w => decide ((restrictLinForm (Ls i) ρ).evalBool (mergeFinset U u w) = 1)) = 0 by
                  unfold probEventR probEvent; simp [hall0]]; positivity
              · have hlo := littlewood_offord_bool_conditioned (restrictLinForm (Ls i) ρ) U hK1 hlarge u 1
                rwa [hsqrtK] at hlo
            calc ∑ i ∈ S_smallᶜ, _ ≤ ∑ _i ∈ S_smallᶜ, (1 : ℝ) / (2 * (t : ℝ)) := Finset.sum_le_sum hitem
              _ = (S_smallᶜ.card : ℝ) * (1 / (2 * (t : ℝ))) := by simp
              _ ≤ (t : ℝ) * (1 / (2 * (t : ℝ))) := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.card_le_univ S_smallᶜ).trans (by simp)) (by positivity)
              _ = 1 / 2 := by
                  have : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
                  field_simp
        have hcompl : probEventR (unifDist (↑(Uᶜ) → Bool)) (fun w => decide (Q2 (mergeFinset U u w) ≠ 0)) =
            1 - probEventR (unifDist (↑(Uᶜ) → Bool)) (fun w => decide (Q2 (mergeFinset U u w) = 0)) := by
          rw [show (fun w : ↑(Uᶜ) → Bool => decide (Q2 (mergeFinset U u w) ≠ 0)) =
            (fun w => !decide (Q2 (mergeFinset U u w) = 0)) by
            funext w; by_cases h : Q2 (mergeFinset U u w) = 0 <;> simp [h]]
          unfold probEventR; rw [probEvent_compl]; push_cast; rfl
        linarith
      have hcomb := probEventR_and_ge_of_conditioned_compl U
        (fun x => decide (Q1 x ≠ 0)) (fun x => decide (Q2 x ≠ 0)) hQ1_onlyU hQ2_cond
      have hev_prod : (fun x : Fin n → Bool => decide (Q1 x ≠ 0) && decide (Q2 x ≠ 0)) =
          (fun x => decide (P.evalBool (applyZeroStar ρ x) ≠ 1)) := by
        funext x; rw [← (restrictHCPoly_spec P ρ).2 x]; unfold HCPoly.evalBool HCPoly.eval
        rw [hprod_Ls ρ x, ← Finset.prod_mul_prod_compl S_small]
        change (decide (Q1 x ≠ 0) && decide (Q2 x ≠ 0)) = decide (1 - Q1 x * Q2 x ≠ 1)
        have hiff := (bhms18_e4_thm4_5_parameter_and_complement_refutation).2.2.2 (Q1 x) (Q2 x)
        by_cases h1 : Q1 x ≠ 0 <;> by_cases h2 : Q2 x ≠ 0
        · simp [h1, h2, hiff.mpr ⟨h1, h2⟩]
        · simp [h2, show ¬(1 - Q1 x * Q2 x ≠ 1) from fun h => h2 (hiff.mp h).2]
        · simp [h1, show ¬(1 - Q1 x * Q2 x ≠ 1) from fun h => h1 (hiff.mp h).1]
        · simp [h1, show ¬(1 - Q1 x * Q2 x ≠ 1) from fun h => h1 (hiff.mp h).1]
      rw [← hev_prod]; linarith
    have hD_ne1 : 4 * ε' ≤ probEventR (hardDist n M hM1) (fun x => decide (P.evalBool x ≠ 1)) := by
      rw [probEventR_hardDist_eq_avg_restrict n M hM1 (fun x => decide (P.evalBool x ≠ 1))]
      change 4 * ε' ≤ (1 / (M : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 M,
        expectR (epochRestrictDist n ℓ) (fun ρ => probEventR (unifDist (Fin n → Bool))
          (fun x => decide (P.evalBool (applyZeroStar ρ x) ≠ 1)))
      have hper_ℓ : ∀ ℓ ∈ Finset.Icc 1 M, (8 * ε') * probEventR (epochRestrictDist n ℓ) Good ≤
          expectR (epochRestrictDist n ℓ) (fun ρ => probEventR (unifDist (Fin n → Bool))
            (fun x => decide (P.evalBool (applyZeroStar ρ x) ≠ 1))) := fun ℓ _ => by
        rw [probEventR_eq_expectR]; unfold expectR; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ => ?_
        rw [mul_left_comm (8 * ε')]
        refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast (epochRestrictDist n ℓ).nonneg ρ)
        dsimp only
        cases hg : Good ρ
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
          rw [probEventR_eq_expectR, expectR_unifDist]
          exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
        · simp only [↓reduceIte, mul_one]; exact hgood_err ρ hg
      have hsum := Finset.sum_le_sum hper_ℓ
      rw [← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
      rw [← mul_assoc, mul_comm (1 / (M : ℝ)), mul_assoc] at hmul
      nlinarith only [hmul, hmarkov_good, hε0]
    linarith
/-- **Theorem 1.3 (`bhms18_thm1_3_hcpoly_or_lower_bound`):** For every `n ≥ 1` and `ε ∈ (0, 1 / 3)`, with
`B = Nat.log 2 (binomSum n (log2FloorInv ε))`, `B ≤ 9720 * (Nat.log 2 B + 5)^2 * hcPDeg (orReal n) ε` (and for
`3 ≤ n`, `2 ≤ B` and `B ≤ 349920 * (Nat.log 2 B)^2 * hcPDeg (orReal n) ε`). -/
theorem bhms18_thm1_3_hcpoly_or_lower_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    let k := log2FloorInv ε
    let B := Nat.log 2 (binomSum n k)
    B ≤ 9720 * (Nat.log 2 B + 5) ^ 2 * hcPDeg (orReal n) ε ∧
    (3 ≤ n → 2 ≤ B ∧ B ≤ 349920 * (Nat.log 2 B) ^ 2 * hcPDeg (orReal n) ε) := by
  intro k B
  have hk1 : 1 ≤ k := ((log2CeilInv_and_floor_spec hε0).2 hε3).1
  have hBn : B ≤ n := by
    dsimp only [B]
    have hle : binomSum n k ≤ 2 ^ n := by
      by_cases hnk : n ≤ k
      · rw [(binomSum_basic n).2.2.2 hnk]
      · rw [← (binomSum_basic n).2.2.2 le_rfl]; exact (binomSum_basic n).2.2.1 (by omega)
    exact (Nat.log_mono_right hle).trans (by rw [Nat.log_pow (by norm_num)])
  set ε' : ℝ := ε ^ 4; have hε'0 : 0 < ε' := pow_pos hε0 4
  have hε'81 : ε' < 1 / 81 := (pow_lt_pow_left₀ hε3 hε0.le (by norm_num)).trans_eq (by norm_num)
  set k' := log2FloorInv ε'
  have hk'6 : 6 ≤ k' := by
    have h81 : (64 : ℝ) ≤ 1 / ε' := by rw [le_div_iff₀ hε'0]; linarith
    have hfl64 : 64 ≤ Nat.floor (1 / ε') := by rw [Nat.le_floor_iff (by positivity)]; exact_mod_cast h81
    exact Nat.le_log_of_pow_le (by norm_num) ((by norm_num : 2 ^ 6 ≤ 64).trans hfl64)
  have hk'_bounds : 4 * k ≤ k' ∧ k' ≤ 4 * k + 3 := by
    rcases log2FloorInv_bounds hε0 (by linarith) with ⟨hlo, hhi⟩
    have hlo4 : (2 : ℝ) ^ (4 * k) ≤ 1 / ε' := by
      rw [mul_comm 4 k, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hlo 4).trans_eq (by dsimp only [ε']; ring)
    have hhi4 : 1 / ε' < (2 : ℝ) ^ (4 * k + 4) := by
      calc 1 / ε' = (1 / ε) ^ 4 := by dsimp only [ε']; ring
        _ < ((2 : ℝ) ^ (k + 1)) ^ 4 := pow_lt_pow_left₀ hhi (by positivity) (by norm_num)
        _ = (2 : ℝ) ^ (4 * k + 4) := by rw [← pow_mul]; congr 1; ring
    have hfl_ge : 2 ^ (4 * k) ≤ Nat.floor (1 / ε') := by
      rw [Nat.le_floor_iff (by positivity)]; exact_mod_cast hlo4
    have hfl_lt : Nat.floor (1 / ε') < 2 ^ (4 * k + 4) := by
      exact_mod_cast ((Nat.floor_le (by positivity)).trans_lt hhi4)
    refine ⟨Nat.le_log_of_pow_le (by norm_num) hfl_ge, ?_⟩
    have hlt := (Nat.log_lt_iff_lt_pow (by norm_num)
      (by have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_pow _ _ (by norm_num); omega)).mpr hfl_lt
    dsimp only [k', log2FloorInv] at hlt ⊢; omega
  have hmain : B ≤ 9720 * (Nat.log 2 B + 5) ^ 2 * hcPDeg (orReal n) ε := by
    by_cases hn4 : n < 4 * (k' + 1)
    · have h5k' : n + 1 ≤ 5 * k' := by omega
      have h20 : ε ^ 20 < 1 / (2 : ℝ) ^ n := by
        have hlo' := (log2FloorInv_bounds hε'0 (by linarith)).1
        have heps' : ε' ≤ 1 / (2 : ℝ) ^ k' := by
          rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ hε'0).mp hlo']
        calc ε ^ 20 = ε' ^ 5 := by dsimp only [ε']; ring
          _ ≤ (1 / (2 : ℝ) ^ k') ^ 5 := pow_le_pow_left₀ hε'0.le heps' 5
          _ = 1 / (2 : ℝ) ^ (5 * k') := by rw [one_div_pow, ← pow_mul, mul_comm]
          _ ≤ 1 / (2 : ℝ) ^ (n + 1) :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h5k')
          _ < 1 / (2 : ℝ) ^ n :=
              one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n))
      have h20_lb := bhms18_prop2_3_5_small_eps_linear_lb n 20 hε0.le h20
      have hsq_ge : 20 ≤ 9720 * (Nat.log 2 B + 5) ^ 2 := by
        have h5 : 1 ≤ (Nat.log 2 B + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      exact hBn.trans (h20_lb.trans (Nat.mul_le_mul_right _ hsq_ge))
    · push Not at hn4; have h2k : 2 * k ≤ n := by omega
      rcases bhms18_claim2_7_repaired hk1 h2k with ⟨_, hkB, hdiffB, hBub⟩
      set R : ℕ := k' - 4; set M : ℕ := hardMaxLevel n ε'
      have hM2 : 2 ≤ M := Nat.le_log_of_pow_le (by norm_num)
        (by rw [Nat.le_div_iff_mul_le (by omega)]; norm_num; exact hn4)
      have hk_le_R : k ≤ R := by dsimp only [R]; omega
      have hR_le_4k : R ≤ 4 * k := by dsimp only [R]; omega
      have hM_le_diff : M ≤ Nat.log 2 n - Nat.log 2 k := by
        have hpowM : 2 ^ M ≤ n / (k' + 1) :=
          Nat.pow_log_le_self 2 (by by_contra hz; simp [M, hardMaxLevel, hz] at hM2)
        have hprod_le : 2 ^ (M + Nat.log 2 k) ≤ n := by
          rw [pow_add]
          exact (Nat.mul_le_mul hpowM ((Nat.pow_log_le_self 2 (by omega)).trans (by omega))).trans
            (Nat.div_mul_le_self n (k' + 1))
        have := Nat.le_log_of_pow_le (by norm_num) hprod_le; omega
      have hRM_le_8B : R * M ≤ 8 * B := by
        calc R * M ≤ (4 * k) * (Nat.log 2 n - Nat.log 2 k) := Nat.mul_le_mul hR_le_4k hM_le_diff
          _ = 4 * ((Nat.log 2 n - Nat.log 2 k) * k) := by ring
          _ ≤ 8 * B := by omega
      have hdiff_le_3M : Nat.log 2 n - Nat.log 2 k ≤ 3 * M := by
        have hdiv_lt : n / (k' + 1) + 1 ≤ 2 ^ (M + 1) :=
          Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n / (k' + 1))
        have hn_lt1 : n < 2 ^ (M + 1) * (k' + 1) := by
          have h1 := Nat.div_add_mod n (k' + 1)
          have h2 := Nat.mod_lt n (by omega : 0 < k' + 1)
          calc n = (k' + 1) * (n / (k' + 1)) + n % (k' + 1) := h1.symm
            _ < (k' + 1) * (n / (k' + 1)) + (k' + 1) := Nat.add_lt_add_left h2 _
            _ = (n / (k' + 1) + 1) * (k' + 1) := by ring
            _ ≤ 2 ^ (M + 1) * (k' + 1) := Nat.mul_le_mul_right _ hdiv_lt
        have hk'1_lt : k' + 1 < 2 ^ (Nat.log 2 k + 4) := by
          calc k' + 1 ≤ 8 * k := by omega
            _ < 8 * 2 ^ (Nat.log 2 k + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k) (by norm_num)
            _ = 2 ^ (Nat.log 2 k + 4) := by
                rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add,
                  show 3 + (Nat.log 2 k + 1) = Nat.log 2 k + 4 by omega]
        have hn_lt2 : n < 2 ^ (Nat.log 2 k + M + 5) :=
          (hn_lt1.trans (Nat.mul_lt_mul_of_pos_left hk'1_lt (by positivity))).trans_eq
            (by rw [← pow_add]; congr 1; omega)
        have := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hn_lt2; omega
      have hB_le_15RM : B ≤ 15 * (R * M) := by
        calc B ≤ 5 * (Nat.log 2 n - Nat.log 2 k) * k := hBub
          _ ≤ 5 * (3 * M) * R := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hdiff_le_3M) hk_le_R
          _ = 15 * (R * M) := by ring
      set d' := hcPDeg (orReal n) ε'
      have hd'_amp : d' ≤ 4 * hcPDeg (orReal n) ε := bhms18_prop2_3_4_hcPDeg_amp n 4 hε0.le
      rcases (hasHCDeg_orReal_hcPDeg n hε'0.le).1 with ⟨D, hDdeg, hDerr⟩
      have hM1 : 1 ≤ M := by omega
      let HD := hardDist n M hM1
      have hex_seed : ∃ s : Fin D.numSeeds,
          letI := Classical.decEq ℝ
          probEventR HD (fun x => decide ((D.poly s).evalBool x ≠ orReal n x)) ≤ ε' := by
        classical
        have hyao : (∑ s : Fin D.numSeeds,
            D.weight s * probEventR HD (fun x => decide ((D.poly s).evalBool x ≠ orReal n x))) ≤ ε' := by
          have hswap : (∑ s : Fin D.numSeeds,
              D.weight s * probEventR HD (fun x => decide ((D.poly s).evalBool x ≠ orReal n x))) =
              expectR HD (fun x => D.errProb (orReal n) x) := by
            unfold expectR ProbHCPoly.errProb probEventR probEvent
            simp_rw [Rat.cast_sum, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
            by_cases hne : (D.poly s).evalBool x ≠ orReal n x
            · simp [hne]; ring
            · simp [hne]
          rw [hswap]; unfold expectR
          refine (Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hDerr x) (by exact_mod_cast HD.nonneg x)).trans ?_
          rw [← Finset.sum_mul, show (∑ x : Fin n → Bool, ((HD.p x : ℚ) : ℝ)) = 1 by
            exact_mod_cast HD.sum_one, one_mul]
        by_contra hall; push Not at hall
        have hex_pos : ∃ s : Fin D.numSeeds, 0 < D.weight s := by
          by_contra h0; push Not at h0
          have hs0 : ∑ s : Fin D.numSeeds, D.weight s = 0 :=
            Finset.sum_eq_zero fun s _ => le_antisymm (h0 s) (D.weight_nonneg s)
          linarith [D.weight_sum]
        rcases hex_pos with ⟨s₀, hs₀⟩
        have hstrict := mul_lt_mul_of_pos_left (hall s₀) hs₀
        have hrest : ∑ s ∈ Finset.univ.erase s₀, D.weight s * ε' ≤
            ∑ s ∈ Finset.univ.erase s₀,
              D.weight s * probEventR HD (fun x => decide ((D.poly s).evalBool x ≠ orReal n x)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hall s).le (D.weight_nonneg s)
        have h1 := Finset.add_sum_erase Finset.univ (fun s => D.weight s * ε') (Finset.mem_univ s₀)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun s => D.weight s * probEventR HD (fun x => decide ((D.poly s).evalBool x ≠ orReal n x)))
          (Finset.mem_univ s₀)
        have hsum_w : (∑ s : Fin D.numSeeds, D.weight s * ε') = ε' := by
          rw [← Finset.sum_mul, D.weight_sum, one_mul]
        linarith
      rcases hex_seed with ⟨s₀, hs₀⟩
      let P := D.poly s₀; set t := P.deg
      have ht_le_d' : t ≤ d' := (D.deg_le s₀).trans hDdeg
      have ht1 : 1 ≤ t := by
        by_contra ht0
        rcases bhms18_thm4_5_repaired hε'0 hε'81 hn4 P (Or.inl (by omega)) with ⟨hM', hgt⟩
        have hHD_eq : hardDist n M hM' = HD := rfl
        rw [hHD_eq] at hgt; linarith
      have hRM_le_t : R * M ≤ 162 * (Nat.log 2 B + 5) ^ 2 * t := by
        by_cases ht_big : R * M < t
        · have h162 : 1 ≤ 162 * (Nat.log 2 B + 5) ^ 2 :=
            Nat.mul_le_mul (by norm_num : 1 ≤ 162) (Nat.one_le_pow 2 (Nat.log 2 B + 5) (by omega))
          exact ht_big.le.trans (by simpa only [one_mul] using Nat.mul_le_mul_right t h162)
        · push Not at ht_big
          have hnot_small : ¬((18 * (t : ℝ)) / (M : ℝ) <
              (R : ℝ) / ((Nat.log 2 (2 * R * (4 * t ^ 2)) : ℕ) : ℝ) ^ 2) := fun hsm => by
            rcases bhms18_thm4_5_repaired hε'0 hε'81 hn4 P (Or.inr hsm) with ⟨hM', hgt⟩
            have hHD_eq : hardDist n M hM' = HD := rfl
            rw [hHD_eq] at hgt; linarith
          push Not at hnot_small
          set Llog := Nat.log 2 (2 * R * (4 * t ^ 2))
          have hR2 : 2 ≤ R := by dsimp only [R]; omega
          have harg_ge : 2 ≤ 2 * R * (4 * t ^ 2) := by
            have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht1
            nlinarith only [hR2, ht2]
          have hLlog_pos : 1 ≤ Llog := Nat.le_log_of_pow_le (by norm_num) harg_ge
          have hLlog_le : Llog ≤ 3 * (Nat.log 2 B + 5) := by
            have hB_lt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
            have hR_RM : R ≤ R * M := Nat.le_mul_of_pos_right R (by omega)
            have hcub : 2 * R * (4 * t ^ 2) ≤ 8 * (R * M) ^ 3 := by
              calc 2 * R * (4 * t ^ 2) = 8 * R * (t * t) := by ring
                _ ≤ 8 * (R * M) * ((R * M) * (R * M)) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 8 hR_RM) (Nat.mul_le_mul ht_big ht_big)
                _ = 8 * (R * M) ^ 3 := by ring
            have harg_lt : 2 * R * (4 * t ^ 2) < 2 ^ (3 * (Nat.log 2 B + 5) + 1) := by
              calc 2 * R * (4 * t ^ 2) ≤ 8 * (8 * B) ^ 3 :=
                    hcub.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRM_le_8B 3))
                _ = 2 ^ 12 * B ^ 3 := by ring
                _ < 2 ^ 12 * (2 ^ (Nat.log 2 B + 1)) ^ 3 :=
                    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hB_lt (by norm_num)) (by positivity)
                _ = 2 ^ (3 * Nat.log 2 B + 15) := by rw [← pow_mul, ← pow_add]; congr 1; ring
                _ ≤ 2 ^ (3 * (Nat.log 2 B + 5) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hlt := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr harg_lt
            dsimp only [Llog]; omega
          have hRM_R : (R : ℝ) * (M : ℝ) ≤ 18 * (Llog : ℝ) ^ 2 * (t : ℝ) := by
            have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
            have hL_pos : (0 : ℝ) < (Llog : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (Llog : ℝ) := by exact_mod_cast hLlog_pos
              positivity
            linarith [(div_le_div_iff₀ hL_pos hM_pos).mp hnot_small]
          have hRM_N : R * M ≤ 18 * Llog ^ 2 * t := by exact_mod_cast hRM_R
          calc R * M ≤ 18 * Llog ^ 2 * t := hRM_N
            _ ≤ 18 * (3 * (Nat.log 2 B + 5)) ^ 2 * t :=
                Nat.mul_le_mul_right t (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left hLlog_le 2))
            _ = 162 * (Nat.log 2 B + 5) ^ 2 * t := by ring
      calc B ≤ 15 * (R * M) := hB_le_15RM
        _ ≤ 15 * (162 * (Nat.log 2 B + 5) ^ 2 * t) := Nat.mul_le_mul_left 15 hRM_le_t
        _ = 2430 * (Nat.log 2 B + 5) ^ 2 * t := by ring
        _ ≤ 2430 * (Nat.log 2 B + 5) ^ 2 * (4 * hcPDeg (orReal n) ε) :=
            Nat.mul_le_mul_left _ (ht_le_d'.trans hd'_amp)
        _ = 9720 * (Nat.log 2 B + 5) ^ 2 * hcPDeg (orReal n) ε := by ring
  refine ⟨hmain, fun hn3 => ?_⟩
  have hB2 : 2 ≤ B := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    have h1 := (binomSum_basic n).2.1 (k := 1) le_rfl
    have h2 := (binomSum_basic n).2.2.1 hk1
    rw [Nat.choose_one_right] at h1; omega
  have hlogB1 : 1 ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num) hB2
  refine ⟨hB2, hmain.trans ?_⟩
  calc 9720 * (Nat.log 2 B + 5) ^ 2 * hcPDeg (orReal n) ε
      ≤ 9720 * (6 * Nat.log 2 B) ^ 2 * hcPDeg (orReal n) ε :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9720 (Nat.pow_le_pow_left (by omega) 2))
    _ = 349920 * (Nat.log 2 B) ^ 2 * hcPDeg (orReal n) ε := by ring
end PNP.BHMS18HyperplaneCoveringORLowerTheorem
