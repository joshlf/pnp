/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import PNP.MZ13RegularPTFAndInvarianceCore
import PNP.NisanZuckermanExtractorCore
import PNP.PaturiMinskyPapertSymCore
import PNP.Tarui93ProbIntPolyCore
/-!
# Hyperplane-Covering Polynomials and Improved `OR_n` Probabilistic Degree Upper Bound (`BHMS18`)
Formalizes Sections 1–3 of Siddharth Bhandari, Prahladh Harsha, Tulasimohan Molli, and Srikanth Srinivasan, *"On the
Probabilistic Degree of OR over the Reals"*, *FSTTCS 2018*, LIPIcs 122, 5:1–5:12 (`doi:10.4230/LIPIcs.FSTTCS.2018.5`)
/ *Random Structures & Algorithms* **59**(1):53–67, 2021 (`doi:10.1002/rsa.20991`) / `arXiv:1812.01982v2`
(`doi:10.48550/arXiv.1812.01982`): repaired `Claim 2.7` (`[BHMS18-E5]`), `LinearForm`/`HCPoly`/`ProbHCPoly`/`hcPDeg`,
`Prop 2.1 & 2.3`, `Tarui93` `Thm 3.1`, repaired half-open `Lem 3.3` (`[BHMS18-E1]`), and gapless `Theorem 3.2`.
-/
set_option autoImplicit false
namespace PNP.BHMS18HyperplaneCoveringAndORUpperCore
open scoped BigOperators
open PNP.NisanZuckermanExtractorCore PNP.MZ13RegularPTFAndInvarianceCore PNP.PaturiSymApprox
/-! ## Section 1: Boolean `OR_n`, Binomial Prefix Sums, & Exact Discrete Base-2 Logarithms -/
/-- Real-valued `OR_n : {0, 1}^n → {0, 1} ⊂ ℝ` matching `PaturiSymApprox.orBoolFn`. -/
def orReal (n : ℕ) (x : Fin n → Bool) : ℝ := if orBoolFn n x then 1 else 0
/-- `orReal n x = 0` when every coordinate of `x` is `false`. -/
theorem orReal_eq_zero_of_all_false {n : ℕ} {x : Fin n → Bool} (hx : ∀ i, x i = false) : orReal n x = 0 := by
  unfold orReal; rw [orBoolFn_eq_any]; simp [show ¬∃ i : Fin n, x i = true by rintro ⟨i, hi⟩; rw [hx i] at hi; cases hi]
/-- `orReal n x = 1` whenever at least one coordinate of `x` is `true`. -/
theorem orReal_eq_one_of_exists_true {n : ℕ} {x : Fin n → Bool} (hx : ∃ i, x i = true) : orReal n x = 1 := by
  unfold orReal; rw [orBoolFn_eq_any]; simp [hx]
/-- `orReal n x = 1` iff `1 ≤ hammingWeight x`. -/
theorem orReal_eq_one_iff_pos_weight {n : ℕ} (x : Fin n → Bool) : orReal n x = 1 ↔ 1 ≤ hammingWeight x := by
  unfold orReal orBoolFn evalSym orProfile; by_cases h : 0 < hammingWeight x <;> simp [h] <;> omega
/-- Binomial prefix sum `\binom{n}{\le k} = ∑_{i=0}^k \binom{n}{i}`. -/
def binomSum (n k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), Nat.choose n i
/-- `1 ≤ binomSum n k`, `1 + C(n, k) ≤ binomSum n k` (`k ≥ 1`), monotonicity, and `n ≤ k` saturation. -/
theorem binomSum_basic (n : ℕ) :
    (∀ k, 1 ≤ binomSum n k) ∧ (∀ {k}, 1 ≤ k → 1 + Nat.choose n k ≤ binomSum n k) ∧
    (∀ {k₁ k₂}, k₁ ≤ k₂ → binomSum n k₁ ≤ binomSum n k₂) ∧ (∀ {k}, n ≤ k → binomSum n k = 2 ^ n) := by
  refine ⟨fun k => (Nat.choose_zero_right n).symm.le.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))), fun {k} hk => ?_,
    fun hk => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hk 1)), fun {k} hnk => ?_⟩
  · unfold binomSum
    have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hmem
      · exact Finset.mem_range.mpr (Nat.zero_lt_succ k)
      · rw [Finset.mem_singleton.mp hmem]; exact Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (by rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ k), Nat.choose_zero_right] :
      1 + Nat.choose n k = ∑ i ∈ ({0, k} : Finset ℕ), Nat.choose n i).trans_le (Finset.sum_le_sum_of_subset hsub)
  · unfold binomSum
    rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hnk 1)) fun i _ hni =>
      Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hni; omega), Nat.sum_range_choose]
/-- For `n / 2 < k`, Pascal symmetry ensures `2 ^ (n - 1) ≤ binomSum n k`. -/
theorem two_pow_pred_le_binomSum_of_half_lt {n k : ℕ} (hn : 1 ≤ n) (hk : n / 2 < k) :
    2 ^ (n - 1) ≤ binomSum n k := by
  let S₁ := (Finset.range (n + 1)).filter (· ≤ k); let S₂ := (Finset.range (n + 1)).filter (fun i => ¬i ≤ k)
  have hpart : 2 ^ n = (∑ i ∈ S₁, Nat.choose n i) + (∑ i ∈ S₂, Nat.choose n i) := by
    rw [← Nat.sum_range_choose n]; exact (Finset.sum_filter_add_sum_filter_not _ (· ≤ k) _).symm
  have h1 : ∑ i ∈ S₁, Nat.choose n i ≤ binomSum n k := Finset.sum_le_sum_of_subset fun i hi =>
    Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
  have himg : S₂.image (fun i => n - i) ⊆ Finset.range (k + 1) := fun j hj => by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi; exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun i => n - i) (S₂ : Set ℕ) := fun a ha b hb hab => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; dsimp only at hab; omega
  have h2' : ∑ i ∈ S₂, Nat.choose n i ≤ binomSum n k :=
    (Finset.sum_congr rfl fun i hi => (Nat.choose_symm (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)).symm).trans_le
      ((Finset.sum_image hinj).symm.trans_le (Finset.sum_le_sum_of_subset himg))
  cases n with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ'] at hpart; omega
/-- rational discrete floor base-2 logarithm `⌊log₂(1 / ε)⌋ = Nat.log 2 ⌊1 / ε⌋₊`. -/
noncomputable def log2FloorInv (ε : ℝ) : ℕ := Nat.log 2 (Nat.floor (1 / ε))
/-- rational discrete ceiling base-2 logarithm `⌈log₂(1 / ε)⌉ = Nat.clog 2 ⌈1 / ε⌉₊`. -/
noncomputable def log2CeilInv (ε : ℝ) : ℕ := Nat.clog 2 (Nat.ceil (1 / ε))
/-- For `0 < ε ≤ 1`, `(2 : ℝ) ^ (log2FloorInv ε) ≤ 1 / ε < (2 : ℝ) ^ (log2FloorInv ε + 1)`. -/
theorem log2FloorInv_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((2 : ℝ) ^ log2FloorInv ε ≤ 1 / ε) ∧ (1 / ε < (2 : ℝ) ^ (log2FloorInv ε + 1)) := by
  have hfl : 1 ≤ Nat.floor (1 / ε) := (Nat.one_le_floor_iff (1 / ε)).mpr ((one_le_div hε0).mpr hε1)
  have hlo : 2 ^ log2FloorInv ε ≤ Nat.floor (1 / ε) := Nat.pow_log_le_self 2 (by omega)
  have hhi : Nat.floor (1 / ε) < 2 ^ (log2FloorInv ε + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨(by exact_mod_cast hlo : (2 : ℝ) ^ log2FloorInv ε ≤ _).trans (Nat.floor_le (by positivity)), ?_⟩
  have hleR : (Nat.floor (1 / ε) : ℝ) + 1 ≤ (2 : ℝ) ^ (log2FloorInv ε + 1) := by
    exact_mod_cast (hhi : Nat.floor (1 / ε) + 1 ≤ _)
  linarith [Nat.lt_floor_add_one (1 / ε)]
/-- For `0 < ε`, `(1 / 2 : ℝ) ^ (log2CeilInv ε) ≤ ε`; for `ε < 1 / 3`, `1 ≤ log2FloorInv ε` and
`log2CeilInv ε ≤ log2FloorInv ε + 1`. -/
theorem log2CeilInv_and_floor_spec {ε : ℝ} (hε0 : 0 < ε) :
    ((1 / 2 : ℝ) ^ log2CeilInv ε ≤ ε) ∧
    (ε < 1 / 3 → 1 ≤ log2FloorInv ε ∧ log2CeilInv ε ≤ log2FloorInv ε + 1) := by
  refine ⟨?_, fun hε3 => ?_⟩
  · have hpow : 1 / ε ≤ (2 : ℝ) ^ log2CeilInv ε := (Nat.le_ceil (1 / ε)).trans
      (by exact_mod_cast Nat.le_pow_clog (by norm_num) (Nat.ceil (1 / ε)))
    rw [one_div_pow, div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ hε0).mp hpow]
  · have h3 : (3 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
    have hfl2 : 2 ≤ Nat.floor (1 / ε) := by rw [Nat.le_floor_iff (by positivity)]; push_cast; linarith
    have hceil_le : Nat.ceil (1 / ε) ≤ 2 ^ (log2FloorInv ε + 1) := by
      rw [Nat.ceil_le]; exact_mod_cast (log2FloorInv_bounds hε0 (by linarith)).2.le
    exact ⟨Nat.le_log_of_pow_le (by norm_num) (by simpa using hfl2), Nat.clog_le_of_le_pow hceil_le⟩
/-! ## Section 2: Repaired `Claim 2.7` & `[BHMS18-E5]` Binomial-Logarithm Bounds -/
/-- Elementary product lower bound `n ^ k ≤ k ^ k * Nat.choose n k` for all `k ≤ n`. -/
theorem pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) : n ^ k ≤ k ^ k * Nat.choose n k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hstep := ih (Nat.le_of_succ_le_succ hkn); have hrec := Nat.add_one_mul_choose_eq n k
        have hratio : k ^ k * (n + 1) ^ k ≤ (k + 1) ^ k * n ^ k := by
          rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) k
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero (pow_ne_zero k hk0))
        calc k ^ k * (n + 1) ^ (k + 1) = (n + 1) * (k ^ k * (n + 1) ^ k) := by ring
          _ ≤ (n + 1) * ((k + 1) ^ k * n ^ k) := Nat.mul_le_mul_left _ hratio
          _ = (k + 1) ^ k * ((n + 1) * n ^ k) := by ring
          _ ≤ (k + 1) ^ k * ((n + 1) * (k ^ k * Nat.choose n k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep)
          _ = k ^ k * ((k + 1) ^ (k + 1) * Nat.choose (n + 1) (k + 1)) := by
              rw [show (k + 1) ^ k * ((n + 1) * (k ^ k * Nat.choose n k)) =
                k ^ k * ((k + 1) ^ k * ((n + 1) * Nat.choose n k)) by ring, hrec]; ring
/-- **Repaired `Claim 2.7` (`[BHMS18-E5]`, Discrete Two-Sided Binomial-Logarithm Equivalence):**
For `1 ≤ k` and `2 * k ≤ n`, `Nat.log 2 (binomSum n k)` lies within `[1/2, 5]` of
`(Nat.log 2 n - Nat.log 2 k) * k`, with `Nat.log 2 k + 1 ≤ Nat.log 2 n` and `k ≤ Nat.log 2 (binomSum n k)`. -/
theorem bhms18_claim2_7_repaired {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    Nat.log 2 k + 1 ≤ Nat.log 2 n ∧ k ≤ Nat.log 2 (binomSum n k) ∧
    (Nat.log 2 n - Nat.log 2 k) * k ≤ 2 * Nat.log 2 (binomSum n k) ∧
    Nat.log 2 (binomSum n k) ≤ 5 * (Nat.log 2 n - Nat.log 2 k) * k := by
  have hcmono : ∀ j : ℕ, j ≤ k → Nat.choose n (k - j) ≤ Nat.choose n k := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjk; refine (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (k - (j + 1)))).trans (ih (by omega))
      calc (k - (j + 1) + 1) * Nat.choose n (k - (j + 1))
          ≤ (n - (k - (j + 1))) * Nat.choose n (k - (j + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = (k - (j + 1) + 1) * Nat.choose n (k - j) := by
            rw [Nat.mul_comm (n - _), ← Nat.choose_succ_right_eq n (k - (j + 1)),
              show k - (j + 1) + 1 = k - j by omega, Nat.mul_comm]
  have hlog_step : Nat.log 2 k + 1 ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hkn
    rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) (by omega)] at h1; omega
  have hchoose_lb := pow_le_pow_mul_choose (by omega : k ≤ n)
  have h2k_le : 2 ^ k ≤ binomSum n k := by
    have hmul : k ^ k * 2 ^ k ≤ k ^ k * Nat.choose n k := by
      rw [← Nat.mul_pow, Nat.mul_comm]; exact (Nat.pow_le_pow_left hkn k).trans hchoose_lb
    have := Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (pow_ne_zero k (by omega)))
    have := (binomSum_basic n).2.1 hk1; omega
  have hk_le_B : k ≤ Nat.log 2 (binomSum n k) := Nat.le_log_of_pow_le (by norm_num) h2k_le
  have hdiff_le_B : (Nat.log 2 n - Nat.log 2 k - 1) * k ≤ Nat.log 2 (binomSum n k) := by
    set d := Nat.log 2 n - Nat.log 2 k - 1
    have hbn := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hbk := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    have hmul : 2 ^ ((Nat.log 2 k + 1) * k) * 2 ^ (d * k) ≤ 2 ^ ((Nat.log 2 k + 1) * k) * binomSum n k := by
      calc 2 ^ ((Nat.log 2 k + 1) * k) * 2 ^ (d * k) = (2 ^ Nat.log 2 n) ^ k := by
            rw [← pow_add, ← pow_mul]; congr 1; rw [show Nat.log 2 n = d + (Nat.log 2 k + 1) by omega]; ring
        _ ≤ k ^ k * Nat.choose n k := (Nat.pow_le_pow_left hbn k).trans hchoose_lb
        _ ≤ 2 ^ ((Nat.log 2 k + 1) * k) * binomSum n k := by
            rw [pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hbk.le k)
              (by have := (binomSum_basic n).2.1 hk1; omega)
    exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_of_mul_le_mul_left hmul (by positivity))
  have hlb : (Nat.log 2 n - Nat.log 2 k) * k ≤ 2 * Nat.log 2 (binomSum n k) := by
    have hsplit : (Nat.log 2 n - Nat.log 2 k) * k = (Nat.log 2 n - Nat.log 2 k - 1) * k + k := by
      conv_lhs => rw [show Nat.log 2 n - Nat.log 2 k = (Nat.log 2 n - Nat.log 2 k - 1) + 1 by omega]
      ring
    omega
  have hstirling : k ^ k ≤ 4 ^ k * Nat.factorial k := by
    have hdesc : ∀ m j : ℕ, j ≤ m → (m - j + 1) ^ j ≤ Nat.descFactorial m j := fun m j => by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hjm; rw [Nat.descFactorial_succ, show m - (j + 1) + 1 = m - j by omega, pow_succ']
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans (ih (by omega)))
    have hch : Nat.choose (2 * k) k ≤ 4 ^ k :=
      (Finset.single_le_sum (s := Finset.range (2 * k + 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))).trans (by rw [Nat.sum_range_choose, pow_mul]; norm_num)
    calc k ^ k ≤ Nat.descFactorial (2 * k) k :=
          (Nat.pow_le_pow_left (by omega : k ≤ 2 * k - k + 1) k).trans (hdesc (2 * k) k (by omega))
      _ = Nat.factorial k * Nat.choose (2 * k) k := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ 4 ^ k * Nat.factorial k := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hch
  have hsum_le : binomSum n k ≤ (k + 1) * Nat.choose n k := by
    unfold binomSum
    exact (Finset.sum_le_sum fun i hi => by
      have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simpa [Nat.sub_sub_self hik] using hcmono (k - i) (Nat.sub_le k i)).trans (by simp)
  have h8n_ub : k ^ k * binomSum n k ≤ (8 * n) ^ k := by
    have hch_fac : Nat.factorial k * Nat.choose n k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
    calc Nat.factorial k * (k ^ k * binomSum n k)
        ≤ Nat.factorial k * (k ^ k * (2 ^ k * Nat.choose n k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (hsum_le.trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self))))
      _ = k ^ k * 2 ^ k * (Nat.factorial k * Nat.choose n k) := by ring
      _ ≤ (4 ^ k * Nat.factorial k) * 2 ^ k * n ^ k := Nat.mul_le_mul (Nat.mul_le_mul_right _ hstirling) hch_fac
      _ = Nat.factorial k * (8 * n) ^ k := by rw [show 8 * n = 4 * 2 * n by ring, Nat.mul_pow, Nat.mul_pow]; ring
  have hub : Nat.log 2 (binomSum n k) ≤ 5 * (Nat.log 2 n - Nat.log 2 k) * k := by
    have h8n : 8 * n < 2 ^ (Nat.log 2 n + 4) :=
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n) (by norm_num)).trans_eq
        (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (Nat.log 2 n + 1) = Nat.log 2 n + 4 by omega])
    have hmul : (2 ^ Nat.log 2 k) ^ k * binomSum n k <
        (2 ^ Nat.log 2 k) ^ k * 2 ^ ((Nat.log 2 n - Nat.log 2 k + 4) * k) := by
      calc (2 ^ Nat.log 2 k) ^ k * binomSum n k ≤ (8 * n) ^ k := (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) k)).trans h8n_ub
        _ < (2 ^ (Nat.log 2 n + 4)) ^ k := Nat.pow_lt_pow_left h8n (by omega)
        _ = (2 ^ Nat.log 2 k) ^ k * 2 ^ ((Nat.log 2 n - Nat.log 2 k + 4) * k) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
            have hle : Nat.log 2 k ≤ Nat.log 2 n := by omega
            zify [hle]; ring
    have hlog_lt : Nat.log 2 (binomSum n k) < (Nat.log 2 n - Nat.log 2 k + 4) * k :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by have := (binomSum_basic n).1 k; omega)).mpr
        (Nat.lt_of_mul_lt_mul_left hmul)
    have : (Nat.log 2 n - Nat.log 2 k + 4) * k ≤ 5 * (Nat.log 2 n - Nat.log 2 k) * k := by
      have : 1 ≤ Nat.log 2 n - Nat.log 2 k := by omega
      nlinarith
    omega
  exact ⟨hlog_step, hk_le_B, hlb, hub⟩
/-- **`[BHMS18-E5]` Manuscript Typo Refutation (`Claim 2.7` `\log n - k` vs `\log n - \log k`):** -/
theorem bhms18_e5_claim2_7_typo_refutation :
    ((Nat.log 2 16 : ℤ) - (8 : ℤ) = -4) ∧ (Nat.log 2 16 - Nat.log 2 8 = 1) ∧
    (2 ^ 15 ≤ binomSum 16 8 ∧ binomSum 16 8 < 2 ^ 16) := by
  rw [show Nat.log 2 16 = 4 by decide, show Nat.log 2 8 = 3 by decide,
    show binomSum 16 8 = 39203 by unfold binomSum; decide]; norm_num
/-! ## Section 3: Linear Forms (`Def 2.2`), Hyperplane-Covering Polynomials (`Def 1.2`), & `Claim 2.4` -/
/-- **Definition 2.2 (`LinearForm n`):** Homogeneous linear form `L(x) = ∑_{i=1}^n a_i x_i` over `ℝ`. -/
@[ext]
structure LinearForm (n : ℕ) where
  coeff : Fin n → ℝ
namespace LinearForm
/-- Evaluates `L` on `x : Fin n → ℝ`. -/
def eval {n : ℕ} (L : LinearForm n) (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, L.coeff i * x i
/-- Evaluates `L` on `x : Fin n → Bool` via `boolVec x ∈ {0, 1}^n`. -/
def evalBool {n : ℕ} (L : LinearForm n) (x : Fin n → Bool) : ℝ := L.eval (boolVec x)
/-- Every linear form vanishes at `0^n`. -/
@[simp] theorem eval_zero {n : ℕ} (L : LinearForm n) : L.eval (fun _ => 0) = 0 := by simp [eval]
/-- Every linear form vanishes on `false^n`. -/
@[simp] theorem evalBool_all_false {n : ℕ} (L : LinearForm n) : L.evalBool (fun _ => false) = 0 := by
  simp [evalBool, eval, boolVec]
/-- **Definition 2.2 (`support`):** `supp(L) = {i : Fin n | a_i ≠ 0}`. -/
noncomputable def support {n : ℕ} (L : LinearForm n) : Finset (Fin n) :=
  letI := Classical.decEq ℝ; Finset.univ.filter fun i : Fin n => L.coeff i ≠ 0
/-- Membership in `L.support` is `L.coeff i ≠ 0`. -/
theorem mem_support_iff {n : ℕ} (L : LinearForm n) (i : Fin n) : i ∈ L.support ↔ L.coeff i ≠ 0 := by
  classical change i ∈ Finset.univ.filter (fun j => L.coeff j ≠ 0) ↔ L.coeff i ≠ 0; simp
/-- Zero-support linear form evaluates identically to `0`. -/
theorem eval_eq_zero_of_support_empty {n : ℕ} {L : LinearForm n} (h : L.support = ∅) (x : Fin n → ℝ) :
    L.eval x = 0 := Finset.sum_eq_zero fun i _ => by
  have hni : i ∉ L.support := by simp [h]
  rw [L.mem_support_iff, not_not] at hni; simp [hni]
/-- Subset-sum linear form `L_s(x) = ∑_{s i = true} x_i`. -/
def ofMask {n : ℕ} (s : Fin n → Bool) : LinearForm n := ⟨fun i => if s i then 1 else 0⟩
/-- Integer hit count `|{i : s i && x i}|`. -/
def maskHitCount {n : ℕ} (s x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i : Fin n => s i && x i).card
/-- `ofMask s` on `x : Fin n → Bool` equals `(maskHitCount s x : ℝ)`. -/
theorem evalBool_ofMask {n : ℕ} (s x : Fin n → Bool) : (ofMask s).evalBool x = (maskHitCount s x : ℝ) := by
  unfold evalBool eval ofMask maskHitCount boolVec
  have hterm : ∀ i : Fin n, (if s i = true then (1 : ℝ) else 0) * (if x i = true then 1 else 0) =
      if (s i && x i) = true then 1 else 0 := fun i => by cases s i <;> cases x i <;> simp
  simp_rw [hterm]; rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
/-- Scaled Hamming-weight linear form `(1 / m) ∑_{j=1}^n x_j` from Eq. (1). -/
noncomputable def sliceForm (n m : ℕ) : LinearForm n := ⟨fun _ => 1 / (m : ℝ)⟩
/-- Embeds `L : LinearForm n` as an `MvPolynomial (Fin n) ℝ` of total degree `≤ 1`. -/
noncomputable def toMvPoly {n : ℕ} (L : LinearForm n) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.C (L.coeff i) * MvPolynomial.X i
/-- `L.toMvPoly.totalDegree ≤ 1` and `MvPolynomial.eval x L.toMvPoly = L.eval x`. -/
theorem toMvPoly_spec {n : ℕ} (L : LinearForm n) :
    L.toMvPoly.totalDegree ≤ 1 ∧ ∀ x : Fin n → ℝ, MvPolynomial.eval x L.toMvPoly = L.eval x :=
  ⟨MvPolynomial.totalDegree_finsetSum_le fun _ _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp),
   fun x => by simp [toMvPoly, eval, map_sum]⟩
end LinearForm
/-- **Definition 1.2 (`HCPoly n`):** Hyperplane-covering polynomial `P(x) = 1 - ∏_{i=1}^t (1 - L_i(x))`. -/
structure HCPoly (n : ℕ) where
  forms : List (LinearForm n)
namespace HCPoly
/-- Hyperplane-covering degree `t = P.forms.length`. -/
def deg {n : ℕ} (P : HCPoly n) : ℕ := P.forms.length
/-- Affine complement product `1 - P(x) = ∏_{L ∈ P.forms} (1 - L(x))`. -/
def prodOneMinus {n : ℕ} (P : HCPoly n) (x : Fin n → ℝ) : ℝ := (P.forms.map fun L => 1 - L.eval x).prod
/-- Evaluates `P(x) = 1 - ∏_{L ∈ P.forms} (1 - L(x))` on `x : Fin n → ℝ`. -/
def eval {n : ℕ} (P : HCPoly n) (x : Fin n → ℝ) : ℝ := 1 - P.prodOneMinus x
/-- Evaluates `P` on `x : Fin n → Bool`. -/
def evalBool {n : ℕ} (P : HCPoly n) (x : Fin n → Bool) : ℝ := P.eval (boolVec x)
/-- Every hyperplane-covering polynomial satisfies `P(0^n) = 0`. -/
@[simp] theorem eval_zero {n : ℕ} (P : HCPoly n) : P.eval (fun _ => 0) = 0 := by
  unfold eval prodOneMinus; induction P.forms with | nil => simp | cons _ _ _ => simp [LinearForm.eval_zero]
/-- Every hyperplane-covering polynomial satisfies `P(false^n) = 0`. -/
@[simp] theorem evalBool_all_false {n : ℕ} (P : HCPoly n) : P.evalBool (fun _ => false) = 0 := by
  rw [evalBool, show boolVec (fun _ : Fin n => false) = fun _ => 0 by funext i; simp [boolVec], eval_zero]
/-- **Hyperplane-Covering Characterization (`Definition 1.2`):** `P(x) = 1` iff `∃ L ∈ P.forms, L.eval x = 1`. -/
theorem eval_eq_one_iff {n : ℕ} (P : HCPoly n) (x : Fin n → ℝ) : P.eval x = 1 ↔ ∃ L ∈ P.forms, L.eval x = 1 := by
  unfold eval prodOneMinus
  rw [show (1 - (P.forms.map fun L => 1 - L.eval x).prod = 1) ↔ (P.forms.map fun L => 1 - L.eval x).prod = 0 from
    ⟨fun h => by linarith, fun h => by linarith⟩, List.prod_eq_zero_iff, List.mem_map]
  exact ⟨fun ⟨L, hL, h0⟩ => ⟨L, hL, by linarith⟩, fun ⟨L, hL, h1⟩ => ⟨L, hL, by linarith⟩⟩
/-- Binary composition `1 - (1 - P₁(x))(1 - P₂(x))`. -/
def combine {n : ℕ} (P₁ P₂ : HCPoly n) : HCPoly n := ⟨P₁.forms ++ P₂.forms⟩
/-- `(P₁.combine P₂).deg = P₁.deg + P₂.deg` and evaluation formula. -/
theorem combine_spec {n : ℕ} (P₁ P₂ : HCPoly n) (x : Fin n → ℝ) :
    (P₁.combine P₂).deg = P₁.deg + P₂.deg ∧ (P₁.combine P₂).eval x = 1 - (1 - P₁.eval x) * (1 - P₂.eval x) :=
  ⟨List.length_append, by unfold combine eval prodOneMinus; rw [List.map_append, List.prod_append]; ring⟩
/-- **Claim 2.4 (`combineList`):** `t`-fold composition `1 - ∏_{P ∈ Ps} (1 - P)`. -/
def combineList {n : ℕ} (Ps : List (HCPoly n)) : HCPoly n := ⟨Ps.flatMap HCPoly.forms⟩
/-- **Claim 2.4 (Degree & Evaluation Identity):** `(combineList Ps).deg = ∑ P.deg` and evaluation formula. -/
theorem bhms18_claim2_4_combineList {n : ℕ} (Ps : List (HCPoly n)) (x : Fin n → ℝ) :
    (combineList Ps).deg = (Ps.map HCPoly.deg).sum ∧
    (combineList Ps).eval x = 1 - (Ps.map fun P => 1 - P.eval x).prod := by
  induction Ps with
  | nil => simp [combineList, deg, eval, prodOneMinus]
  | cons P rest ih =>
    refine ⟨by simp [combineList, deg, ← ih.1], ?_⟩; change (P.combine (combineList rest)).eval x = _
    rw [(combine_spec P (combineList rest) x).2, ih.2, List.map_cons, List.prod_cons]; ring
/-- Embeds `P : HCPoly n` as an `MvPolynomial (Fin n) ℝ` of total degree `≤ P.deg`. -/
noncomputable def toMvPoly {n : ℕ} (P : HCPoly n) : MvPolynomial (Fin n) ℝ :=
  1 - (P.forms.map fun L => 1 - L.toMvPoly).prod
/-- `P.toMvPoly.totalDegree ≤ P.deg` and `MvPolynomial.eval x P.toMvPoly = P.eval x`. -/
theorem toMvPoly_spec {n : ℕ} (P : HCPoly n) :
    P.toMvPoly.totalDegree ≤ P.deg ∧ ∀ x : Fin n → ℝ, MvPolynomial.eval x P.toMvPoly = P.eval x := by
  have hc1 : ((1 : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 0 := by
    change (MvPolynomial.C (1 : ℝ)).totalDegree ≤ 0; simp
  refine ⟨?_, fun x => ?_⟩
  · unfold toMvPoly deg
    have hprod : ∀ ls : List (LinearForm n),
        ((ls.map fun L => (1 : MvPolynomial (Fin n) ℝ) - L.toMvPoly).prod).totalDegree ≤ ls.length := fun ls => by
      induction ls with
      | nil => simp
      | cons L rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have h1 : ((1 : MvPolynomial (Fin n) ℝ) - L.toMvPoly).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (hc1.trans (by omega)) L.toMvPoly_spec.1)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hc1.trans (Nat.zero_le _)) (hprod P.forms))
  · unfold toMvPoly eval prodOneMinus; rw [map_sub, map_one, map_list_prod, List.map_map]; congr 1
    exact congrArg List.prod (List.map_congr_left fun L _ => by simp [L.toMvPoly_spec.2 x])
end HCPoly
/-- Exact slice-covering polynomial `P''(x) = 1 - ∏_{i=1}^s (1 - (1/i) ∑_j x_j)` (`Eq. (1)`). -/
noncomputable def exactSliceHCPoly (n s : ℕ) : HCPoly n := ⟨(List.range' 1 s).map (LinearForm.sliceForm n)⟩
/-- `exactSliceHCPoly n s` has degree `s`, vanishes on `0^n`, covers slices `1..s`, and equals `orReal n` at `s = n`. -/
theorem exactSliceHCPoly_spec (n s : ℕ) :
    (exactSliceHCPoly n s).deg = s ∧ (exactSliceHCPoly n s).evalBool (fun _ => false) = 0 ∧
    (∀ x : Fin n → Bool, 1 ≤ hammingWeight x → hammingWeight x ≤ s → (exactSliceHCPoly n s).evalBool x = 1) ∧
    (∀ x : Fin n → Bool, (exactSliceHCPoly n n).evalBool x = orReal n x) := by
  have hcov : ∀ t (x : Fin n → Bool), 1 ≤ hammingWeight x → hammingWeight x ≤ t →
      (exactSliceHCPoly n t).evalBool x = 1 := fun t x h1 ht => by
    unfold HCPoly.evalBool; rw [HCPoly.eval_eq_one_iff]
    refine ⟨LinearForm.sliceForm n (hammingWeight x), ?_, ?_⟩
    · simp only [exactSliceHCPoly, List.mem_map, List.mem_range']
      exact ⟨hammingWeight x, ⟨hammingWeight x - 1, by omega, by omega⟩, rfl⟩
    · unfold LinearForm.eval LinearForm.sliceForm
      rw [← Finset.mul_sum, sum_boolVec, one_div_mul_cancel (by exact_mod_cast (by omega : hammingWeight x ≠ 0))]
  refine ⟨by simp [exactSliceHCPoly, HCPoly.deg], HCPoly.evalBool_all_false _, hcov s, fun x => ?_⟩
  by_cases hx : ∃ i : Fin n, x i = true
  · have hor := orReal_eq_one_of_exists_true hx
    rw [hor]; exact hcov n x ((orReal_eq_one_iff_pos_weight x).mp hor) (hammingWeight_le x)
  · rw [show x = fun _ => false from funext fun i => Bool.eq_false_iff.mpr fun h => hx ⟨i, h⟩,
      HCPoly.evalBool_all_false, orReal_eq_zero_of_all_false (fun _ => rfl)]
/-! ## Section 4: Probabilistic Degree (`Def 1.1–1.2`), `Prop 2.1 & 2.3`, & `[BHMS18-E5]` -/
/-- **Definition 1.1 (`HasProbDegR`):** Finite-support real polynomial distribution of degree `≤ d`, error `≤ ε`. -/
def HasProbDegR {n : ℕ} (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ) : Prop :=
  letI := Classical.decEq ℝ
  ∃ (m : ℕ) (w : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ),
    (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ (∀ s, (P s).totalDegree ≤ d) ∧
    ∀ x : Fin n → Bool, (∑ s, if MvPolynomial.eval (boolVec x) (P s) ≠ f x then w s else 0) ≤ ε
/-- **Definition 1.2 (`ProbHCPoly n`):** Finite-support distribution over `HCPoly n`. -/
structure ProbHCPoly (n : ℕ) where
  numSeeds : ℕ
  weight : Fin numSeeds → ℝ
  weight_nonneg : ∀ s, 0 ≤ weight s
  weight_sum : ∑ s : Fin numSeeds, weight s = 1
  poly : Fin numSeeds → HCPoly n
  degBound : ℕ
  deg_le : ∀ s, (poly s).deg ≤ degBound
/-- Pointwise error probability `Pr_{P ~ D}[P(x) ≠ f(x)]` of `D : ProbHCPoly n`. -/
noncomputable def ProbHCPoly.errProb {n : ℕ} (D : ProbHCPoly n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  letI := Classical.decEq ℝ
  ∑ s : Fin D.numSeeds, if (D.poly s).evalBool x ≠ f x then D.weight s else 0
/-- `0 ≤ D.errProb f x ≤ 1`. -/
theorem ProbHCPoly.errProb_bounds {n : ℕ} (D : ProbHCPoly n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    0 ≤ D.errProb f x ∧ D.errProb f x ≤ 1 :=
  ⟨Finset.sum_nonneg fun s _ => by split_ifs; exact D.weight_nonneg s; norm_num,
   (Finset.sum_le_sum fun s _ => by split_ifs; exact le_rfl; exact D.weight_nonneg s).trans D.weight_sum.le⟩
/-- Deterministic point-mass `ProbHCPoly n` on a single `P : HCPoly n`. -/
noncomputable def ProbHCPoly.point {n : ℕ} (P : HCPoly n) : ProbHCPoly n :=
  { numSeeds := 1, weight := fun _ => 1, weight_nonneg := fun _ => by norm_num
    weight_sum := by simp, poly := fun _ => P, degBound := P.deg, deg_le := fun _ => le_rfl }
/-- Independent binary `HCPoly.combine` product of two `ProbHCPoly n` distributions. -/
noncomputable def ProbHCPoly.combine {n : ℕ} (D₁ D₂ : ProbHCPoly n) : ProbHCPoly n :=
  let e : Fin D₁.numSeeds × Fin D₂.numSeeds ≃ Fin (D₁.numSeeds * D₂.numSeeds) := finProdFinEquiv
  { numSeeds := D₁.numSeeds * D₂.numSeeds
    weight := fun idx => D₁.weight (e.symm idx).1 * D₂.weight (e.symm idx).2
    weight_nonneg := fun _ => mul_nonneg (D₁.weight_nonneg _) (D₂.weight_nonneg _)
    weight_sum := by
      rw [Equiv.sum_comp e.symm (fun ab : Fin D₁.numSeeds × Fin D₂.numSeeds =>
        D₁.weight ab.1 * D₂.weight ab.2), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, D₂.weight_sum, mul_one, D₁.weight_sum]
    poly := fun idx => (D₁.poly (e.symm idx).1).combine (D₂.poly (e.symm idx).2)
    degBound := D₁.degBound + D₂.degBound
    deg_le := fun _ => by
      rw [(HCPoly.combine_spec _ _ (fun _ => 0)).1]; exact Nat.add_le_add (D₁.deg_le _) (D₂.deg_le _) }
/-- Multiplicative `≠ 1` failure factorization under `ProbHCPoly.combine`. -/
theorem ProbHCPoly.errProb_combine_one {n : ℕ} (D₁ D₂ : ProbHCPoly n) (x : Fin n → Bool) :
    (D₁.combine D₂).errProb (fun _ => 1) x = D₁.errProb (fun _ => 1) x * D₂.errProb (fun _ => 1) x := by
  classical
  let e : Fin D₁.numSeeds × Fin D₂.numSeeds ≃ Fin (D₁.numSeeds * D₂.numSeeds) := finProdFinEquiv
  unfold ProbHCPoly.errProb ProbHCPoly.combine; dsimp only
  rw [Equiv.sum_comp e.symm (fun ab : Fin D₁.numSeeds × Fin D₂.numSeeds =>
    if ((D₁.poly ab.1).combine (D₂.poly ab.2)).evalBool x ≠ 1 then D₁.weight ab.1 * D₂.weight ab.2 else 0),
    Fintype.sum_prod_type]
  have hiff : ∀ a b, ((D₁.poly a).combine (D₂.poly b)).evalBool x ≠ 1 ↔
      (D₁.poly a).evalBool x ≠ 1 ∧ (D₂.poly b).evalBool x ≠ 1 := fun a b => by
    unfold HCPoly.evalBool; rw [(HCPoly.combine_spec _ _ _).2]
    refine ⟨fun h => ⟨fun h1 => h (by rw [h1]; ring), fun h2 => h (by rw [h2]; ring)⟩, fun ⟨h1, h2⟩ heq => ?_⟩
    rcases mul_eq_zero.mp (by linarith :
        (1 - (D₁.poly a).eval (boolVec x)) * (1 - (D₂.poly b).eval (boolVec x)) = 0) with ha | hb
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  have hterm : ∀ a b,
      (if ((D₁.poly a).combine (D₂.poly b)).evalBool x ≠ 1 then D₁.weight a * D₂.weight b else 0) =
        (if (D₁.poly a).evalBool x ≠ 1 then D₁.weight a else 0) *
          (if (D₂.poly b).evalBool x ≠ 1 then D₂.weight b else 0) := fun a b => by
    by_cases h1 : (D₁.poly a).evalBool x ≠ 1 <;> by_cases h2 : (D₂.poly b).evalBool x ≠ 1
    · simp [(hiff a b).mpr ⟨h1, h2⟩, h1, h2]
    · simp [show ¬(((D₁.poly a).combine (D₂.poly b)).evalBool x ≠ 1) from fun h => h2 ((hiff a b).mp h).2, h2]
    · simp [show ¬(((D₁.poly a).combine (D₂.poly b)).evalBool x ≠ 1) from fun h => h1 ((hiff a b).mp h).1, h1]
    · simp [show ¬(((D₁.poly a).combine (D₂.poly b)).evalBool x ≠ 1) from fun h => h1 ((hiff a b).mp h).1, h1]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
/-- `k`-fold independent `combine` power `D.powCombine k` of degree bound `k * D.degBound`. -/
noncomputable def ProbHCPoly.powCombine {n : ℕ} (D : ProbHCPoly n) : ℕ → ProbHCPoly n
  | 0 => ProbHCPoly.point ⟨[]⟩
  | k + 1 => D.combine (D.powCombine k)
/-- `(D.powCombine k).degBound = k * D.degBound` and multiplicative failure probability. -/
theorem ProbHCPoly.powCombine_spec {n : ℕ} (D : ProbHCPoly n) (k : ℕ) (x : Fin n → Bool) :
    (D.powCombine k).degBound = k * D.degBound ∧
    (D.powCombine k).errProb (fun _ => 1) x = (D.errProb (fun _ => 1) x) ^ k := by
  induction k with
  | zero =>
    refine ⟨by simp [powCombine, point, HCPoly.deg], ?_⟩
    classical change ProbHCPoly.errProb (ProbHCPoly.point ⟨[]⟩) (fun _ => 1) x = 1
    unfold ProbHCPoly.errProb ProbHCPoly.point; simp [HCPoly.evalBool, HCPoly.eval, HCPoly.prodOneMinus]
  | succ k ih =>
    exact ⟨by change D.degBound + (D.powCombine k).degBound = _; rw [ih.1]; ring,
      by rw [powCombine, errProb_combine_one, ih.2, pow_succ']⟩
/-- Predicate `hcP-deg_ε(f) ≤ d`. -/
def HasHCDeg {n : ℕ} (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ D : ProbHCPoly n, D.degBound ≤ d ∧ ∀ x : Fin n → Bool, D.errProb f x ≤ ε
/-- `HasHCDeg f ε d → HasProbDegR f ε d` (`P-deg_ε(f) ≤ hcP-deg_ε(f)`). -/
theorem hasProbDegR_of_hasHCDeg {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε : ℝ} {d : ℕ} (h : HasHCDeg f ε d) :
    HasProbDegR f ε d := by
  classical
  rcases h with ⟨D, hdeg, herr⟩
  refine ⟨D.numSeeds, D.weight, fun s => (D.poly s).toMvPoly, D.weight_nonneg, D.weight_sum,
    fun s => ((D.poly s).toMvPoly_spec.1.trans (D.deg_le s)).trans hdeg, fun x => ?_⟩
  have heq : (∑ s, if MvPolynomial.eval (boolVec x) (D.poly s).toMvPoly ≠ f x then D.weight s else 0) =
      D.errProb f x := by
    unfold ProbHCPoly.errProb HCPoly.evalBool
    exact Finset.sum_congr rfl fun s _ => by rw [(D.poly s).toMvPoly_spec.2 (boolVec x)]
  rw [heq]; exact herr x
/-- **Definition 1.1 (`pDegR`):** `P-deg_ε(f) = sInf {d | HasProbDegR f ε d}`. -/
noncomputable def pDegR {n : ℕ} (f : (Fin n → Bool) → ℝ) (ε : ℝ) : ℕ := sInf {d : ℕ | HasProbDegR f ε d}
/-- **Definition 1.2 (`hcPDeg`):** `hcP-deg_ε(f) = sInf {d | HasHCDeg f ε d}`. -/
noncomputable def hcPDeg {n : ℕ} (f : (Fin n → Bool) → ℝ) (ε : ℝ) : ℕ := sInf {d : ℕ | HasHCDeg f ε d}
/-- `HasHCDeg (orReal n) ε (hcPDeg (orReal n) ε)` and `pDegR (orReal n) ε ≤ hcPDeg (orReal n) ε ≤ n`. -/
theorem hasHCDeg_orReal_hcPDeg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    HasHCDeg (orReal n) ε (hcPDeg (orReal n) ε) ∧
    pDegR (orReal n) ε ≤ hcPDeg (orReal n) ε ∧ hcPDeg (orReal n) ε ≤ n := by
  have hn_mem : HasHCDeg (orReal n) ε n := by
    refine ⟨ProbHCPoly.point (exactSliceHCPoly n n), (exactSliceHCPoly_spec n n).1.le, fun x => ?_⟩
    classical unfold ProbHCPoly.errProb ProbHCPoly.point; simp [(exactSliceHCPoly_spec n n).2.2.2 x, hε]
  have hmem : HasHCDeg (orReal n) ε (hcPDeg (orReal n) ε) :=
    Nat.sInf_mem (⟨n, hn_mem⟩ : {d | HasHCDeg (orReal n) ε d}.Nonempty)
  exact ⟨hmem, Nat.sInf_le (hasProbDegR_of_hasHCDeg hmem), Nat.sInf_le hn_mem⟩
/-- **Propositions 2.1(1–3) & 2.3(1–3) (`bhms18_prop2_1_and_2_3_exact_and_small_eps`):** -/
theorem bhms18_prop2_1_and_2_3_exact_and_small_eps (n : ℕ) :
    (pDegR (orReal n) 0 = n ∧ hcPDeg (orReal n) 0 = n) ∧
    (∀ {ε ε' : ℝ}, 0 ≤ ε → ε ≤ ε' →
      hcPDeg (orReal n) ε' ≤ hcPDeg (orReal n) ε ∧ pDegR (orReal n) ε' ≤ pDegR (orReal n) ε) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / (2 : ℝ) ^ n → pDegR (orReal n) ε = n ∧ hcPDeg (orReal n) ε = n) := by
  have hexact : ∀ (Q : MvPolynomial (Fin n) ℝ), Q.totalDegree < n →
      ∃ x : Fin n → Bool, MvPolynomial.eval (boolVec x) Q ≠ orReal n x := fun Q hdeg => by
    by_contra hall; push Not at hall
    have hle : exactDeg (orBoolFn n) ≤ Q.totalDegree :=
      Nat.sInf_le ⟨Q, le_rfl, fun x => by rw [hall x]; unfold orReal; simp⟩
    rw [exactDeg_or (by omega)] at hle; omega
  have hsmall : ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / (2 : ℝ) ^ n →
      pDegR (orReal n) ε = n ∧ hcPDeg (orReal n) ε = n := fun {ε} hε0 hεlt => by
    rcases hasHCDeg_orReal_hcPDeg n hε0 with ⟨hmem, hple, hhcle⟩
    have hn_le : n ≤ pDegR (orReal n) ε := by
      have hp : HasProbDegR (orReal n) ε (pDegR (orReal n) ε) :=
        Nat.sInf_mem (⟨_, hasProbDegR_of_hasHCDeg hmem⟩ : {d | HasProbDegR (orReal n) ε d}.Nonempty)
      by_contra hlt; push Not at hlt; classical
      rcases hp with ⟨m, w, P, hwnn, hwsum, hPdeg, hPerr⟩
      have hsum1 : (1 : ℝ) ≤ ∑ x : Fin n → Bool, ∑ s : Fin m,
          if MvPolynomial.eval (boolVec x) (P s) ≠ orReal n x then w s else 0 := by
        rw [Finset.sum_comm, ← hwsum]; refine Finset.sum_le_sum fun s _ => ?_
        rcases hexact (P s) (lt_of_le_of_lt (hPdeg s) hlt) with ⟨x₀, hx₀⟩
        have hle := Finset.single_le_sum (f := fun x : Fin n → Bool =>
          @ite ℝ (MvPolynomial.eval (boolVec x) (P s) ≠ orReal n x) (Classical.dec _) (w s) 0)
          (fun _ _ => by split_ifs; exact hwnn s; norm_num) (Finset.mem_univ x₀)
        have hpos : @ite ℝ (MvPolynomial.eval (boolVec x₀) (P s) ≠ orReal n x₀)
            (Classical.dec _) (w s) 0 = w s := by simp [hx₀]
        rw [hpos] at hle; convert hle
      have hsum2 : (∑ x : Fin n → Bool, ∑ s : Fin m,
          if MvPolynomial.eval (boolVec x) (P s) ≠ orReal n x then w s else 0) ≤ (2 : ℝ) ^ n * ε :=
        (Finset.sum_le_sum fun x _ => hPerr x).trans (by simp [Fintype.card_pi])
      have : (2 : ℝ) ^ n * ε < 1 := by rw [lt_div_iff₀ (by positivity)] at hεlt; linarith
      linarith
    omega
  refine ⟨hsmall le_rfl (by positivity), fun {ε ε'} hε0 hle => ⟨?_, ?_⟩, hsmall⟩
  · rcases (hasHCDeg_orReal_hcPDeg n hε0).1 with ⟨D, hd, he⟩; exact Nat.sInf_le ⟨D, hd, fun x => (he x).trans hle⟩
  · classical
    rcases (Nat.sInf_mem (⟨_, hasProbDegR_of_hasHCDeg (hasHCDeg_orReal_hcPDeg n hε0).1⟩ :
        {d | HasProbDegR (orReal n) ε d}.Nonempty) : HasProbDegR (orReal n) ε (pDegR (orReal n) ε)) with
      ⟨m, w, P, h1, h2, h3, h4⟩
    exact Nat.sInf_le ⟨m, w, P, h1, h2, h3, fun x => (h4 x).trans hle⟩
/-- **Proposition 2.3(4) (`bhms18_prop2_3_4_hcPDeg_amp` — One-Sided Error Amplification):** -/
theorem bhms18_prop2_3_4_hcPDeg_amp (n k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    hcPDeg (orReal n) (ε ^ k) ≤ k * hcPDeg (orReal n) ε := by
  rcases (hasHCDeg_orReal_hcPDeg n hε).1 with ⟨D, hDdeg, hDerr⟩
  refine Nat.sInf_le ⟨D.powCombine k, ?_, fun x => ?_⟩
  · rw [(D.powCombine_spec k (fun _ => false)).1]; exact Nat.mul_le_mul_left k hDdeg
  · by_cases hx : ∃ i, x i = true
    · have hor := orReal_eq_one_of_exists_true hx
      rw [show (D.powCombine k).errProb (orReal n) x = (D.powCombine k).errProb (fun _ => 1) x by
          classical unfold ProbHCPoly.errProb; simp [hor], (D.powCombine_spec k x).2,
        show D.errProb (fun _ => 1) x = D.errProb (orReal n) x by classical unfold ProbHCPoly.errProb; simp [hor]]
      exact pow_le_pow_left₀ (D.errProb_bounds _ x).1 (hDerr x) k
    · classical unfold ProbHCPoly.errProb
      rw [show x = fun _ => false from funext fun i => Bool.eq_false_iff.mpr fun h => hx ⟨i, h⟩,
        orReal_eq_zero_of_all_false (fun _ => rfl)]; simp [HCPoly.evalBool_all_false, pow_nonneg hε k]
/-- **Proposition 2.3(5) (`bhms18_prop2_3_5_small_eps_linear_lb`):** -/
theorem bhms18_prop2_3_5_small_eps_linear_lb (n k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hsmall : ε ^ k < 1 / (2 : ℝ) ^ n) :
    n ≤ k * hcPDeg (orReal n) ε := by
  have := (bhms18_prop2_1_and_2_3_exact_and_small_eps n).2.2 (pow_nonneg hε0 k) hsmall
  have := bhms18_prop2_3_4_hcPDeg_amp n k hε0; omega
/-- **`[BHMS18-E5]` Two-Sided Amplification Refutation (`Prop 2.1(4)` vs `Prop 2.3(4)`):** -/
theorem bhms18_e5_two_sided_or_combine_refutation :
    let p_err : ℚ := 1 / 4
    let combined_err : ℚ := 1 - (1 - p_err) * (1 - p_err)
    combined_err = 7 / 16 ∧ p_err < combined_err ∧ p_err ^ 2 < combined_err := by norm_num
/-! ## Section 5: Tarui '93 Bridge (`Thm 3.1`), Repaired `Lemma 3.3`, & Gapless `Theorem 3.2` -/
section TaruiBridge
open PNP.Tarui93ProbIntPolyCore
/-- `t`-trial Tarui '93 `HCPoly m` of degree `t * (Nat.log 2 m + 1)`. -/
def taruiOrHCPoly (m : ℕ) : ℕ → List Bool → HCPoly m
  | 0, _ => ⟨[]⟩
  | t + 1, w => (⟨(List.range' 2 (Nat.log 2 m + 1)).map fun r =>
      LinearForm.ofMask (indexHit m r (w.take (trialCoins m)))⟩ : HCPoly m).combine
        (taruiOrHCPoly m t (w.drop (trialCoins m)))
/-- Exact pointwise agreement between `taruiOrHCPoly m t w` and `taruiOrPoly m t`. -/
theorem taruiOrHCPoly_eq_taruiOrPoly (m t : ℕ) (w : List Bool) (x : Fin m → Bool) :
    (taruiOrHCPoly m t w).deg = t * (Nat.log 2 m + 1) ∧
    (taruiOrHCPoly m t w).evalBool x = (((taruiOrPoly m t).poly w).eval (boolPt x) : ℝ) := by
  have hlin : ∀ r u, (LinearForm.ofMask (indexHit m r u)).evalBool x =
      ((hashedSumPoly m r u).eval (boolPt x) : ℝ) := fun r u => by
    rw [LinearForm.evalBool_ofMask, eval_hashedSumPoly]
    unfold LinearForm.maskHitCount hitCount supportFinset; push_cast; congr 2; ext i; simp [Bool.and_comm]
  have htrial : ∀ u : List Bool, (⟨(List.range' 2 (Nat.log 2 m + 1)).map fun r =>
      LinearForm.ofMask (indexHit m r u)⟩ : HCPoly m).prodOneMinus (boolVec x) =
      ((trialProdPoly m u).eval (boolPt x) : ℝ) := fun u => by
    unfold HCPoly.prodOneMinus trialProdPoly
    rw [IntPolyExpr.eval_prodList, List.map_map, Int.cast_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun r _ => by
      simp only [Function.comp_apply, IntPolyExpr.eval_oneMinus, Int.cast_sub, Int.cast_one]
      change 1 - (LinearForm.ofMask _).evalBool x = _; rw [hlin r u])
  refine ⟨by induction t generalizing w with
    | zero => simp [taruiOrHCPoly, HCPoly.deg]
    | succ t ih =>
      rw [taruiOrHCPoly, (HCPoly.combine_spec _ _ (fun _ => 0)).1, ih (w.drop _)]; simp [HCPoly.deg]; ring, ?_⟩
  unfold HCPoly.evalBool HCPoly.eval taruiOrPoly; dsimp only
  rw [IntPolyExpr.eval_oneMinus, Int.cast_sub, Int.cast_one]; congr 1
  induction t generalizing w with
  | zero => simp [taruiOrHCPoly, HCPoly.prodOneMinus, multiTrialProdPoly, IntPolyExpr.eval]
  | succ t ih =>
    rw [taruiOrHCPoly]
    have hmul : ∀ (A B : HCPoly m), (A.combine B).prodOneMinus (boolVec x) =
        A.prodOneMinus (boolVec x) * B.prodOneMinus (boolVec x) := fun A B => by
      unfold HCPoly.combine HCPoly.prodOneMinus; rw [List.map_append, List.prod_append]
    rw [hmul, htrial (w.take _), ih (w.drop _)]; simp [multiTrialProdPoly, IntPolyExpr.eval]
/-- **Theorem 3.1 (`bhms18_thm3_1_tarui93_hcpoly_bridge`):** Embeds `tarui93_or_poly` into `ProbHCPoly m`. -/
theorem bhms18_thm3_1_tarui93_hcpoly_bridge (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    hcPDeg (orReal m) ε ≤ (6 * log2CeilInv ε) * (Nat.log 2 m + 1) := by
  classical
  set t := 6 * log2CeilInv ε; set c := (taruiOrPoly m t).coinLen; let words := allWords c
  have hlen : words.length = 2 ^ c := length_allWords c
  let D : ProbHCPoly m :=
    { numSeeds := 2 ^ c, weight := fun _ => 1 / (2 : ℝ) ^ c, weight_nonneg := fun _ => by positivity
      weight_sum := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_one_div_cancel (by positivity : (2 : ℝ) ^ c ≠ 0)
      poly := fun s => taruiOrHCPoly m t (words.get (s.cast hlen.symm)), degBound := t * (Nat.log 2 m + 1)
      deg_le := fun _ => (taruiOrHCPoly_eq_taruiOrPoly m t _ (fun _ => false)).1.le }
  refine Nat.sInf_le ⟨D, le_rfl, fun x => ?_⟩; unfold ProbHCPoly.errProb; dsimp only [D]
  have hor_eq : orReal m x = (((if ∃ i, x i = true then (1 : ℤ) else 0) : ℤ) : ℝ) := by
    by_cases hx : ∃ i, x i = true
    · simp [hx, orReal_eq_one_of_exists_true hx]
    · simp [hx, orReal_eq_zero_of_all_false fun i => Bool.eq_false_iff.mpr fun h => hx ⟨i, h⟩]
  have hcast : ∀ (l : List (List Bool)) (P : List Bool → Bool),
      ((l.map fun w => if P w then (1 : ℕ) else 0).sum : ℝ) / (2 : ℝ) ^ c =
        ∑ idx : Fin l.length, if P (l.get idx) then (1 : ℝ) / (2 : ℝ) ^ c else 0 := fun l P => by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]; change _ = ∑ idx : Fin (tl.length + 1),
        (fun idx : Fin (tl.length + 1) => if P ((hd :: tl).get idx) then (1 : ℝ) / (2 : ℝ) ^ c else 0) idx
      rw [Fin.sum_univ_succ]; congr 1
      change ((if P hd then (1 : ℕ) else 0 : ℕ) : ℝ) / (2 : ℝ) ^ c = if P hd then (1 : ℝ) / (2 : ℝ) ^ c else 0
      cases P hd <;> simp
  let badW : List Bool → Bool := fun w =>
    decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠ if ∃ i, x i = true then (1 : ℤ) else 0)
  have hsum_eq : (∑ s : Fin (2 ^ c), if (taruiOrHCPoly m t (words.get (s.cast hlen.symm))).evalBool x ≠ orReal m x
      then (1 : ℝ) / (2 : ℝ) ^ c else 0) = (wcount c badW : ℝ) / (2 : ℝ) ^ c := by
    rw [wcount_eq_sum, hcast words, ← Equiv.sum_comp (finCongr hlen.symm)
      (fun idx : Fin words.length => if badW (words.get idx) = true then (1 : ℝ) / (2 : ℝ) ^ c else 0)]
    refine Finset.sum_congr rfl fun s _ => ?_
    let w_s := words.get (s.cast hlen.symm)
    let valZ : ℤ := ((taruiOrPoly m t).poly w_s).eval (boolPt x)
    let tgtZ : ℤ := if ∃ i, x i = true then 1 else 0
    change (if (taruiOrHCPoly m t w_s).evalBool x ≠ orReal m x then (1 : ℝ) / (2 : ℝ) ^ c else 0) =
      if decide (valZ ≠ tgtZ) = true then (1 : ℝ) / (2 : ℝ) ^ c else 0
    rw [(taruiOrHCPoly_eq_taruiOrPoly m t w_s x).2, hor_eq]; change (if (valZ : ℝ) ≠ (tgtZ : ℝ) then _ else _) = _
    by_cases hne : valZ = tgtZ <;> [simp [hne]; simp [hne, (by exact_mod_cast hne : (valZ : ℝ) ≠ (tgtZ : ℝ))]]
  rw [hsum_eq]
  have htarR : (8 : ℝ) ^ t * (wcount c badW : ℝ) ≤ (7 : ℝ) ^ t * (2 : ℝ) ^ c := by
    have hZ : 8 ^ t * wcount c badW ≤ 7 ^ t * 2 ^ c := (tarui93_or_poly m t).2.2.2 x
    exact_mod_cast hZ
  have hdiv : (wcount c badW : ℝ) / (2 : ℝ) ^ c ≤ (7 / 8 : ℝ) ^ t := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h78 : (7 / 8 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ log2CeilInv ε := by
    change (7 / 8 : ℝ) ^ (6 * log2CeilInv ε) ≤ _; rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (7 / 8 : ℝ) ^ 6 ≤ 1 / 2) _
  exact hdiv.trans (h78.trans (log2CeilInv_and_floor_spec hε).1)
end TaruiBridge
/-- Independent `p`-random subset distribution on `Fin n → Bool` (`0 ≤ p ≤ 1`). -/
def bernoulliMaskDist (n : ℕ) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Fin n → Bool) where
  p s := ∏ i : Fin n, if s i then p else 1 - p
  nonneg _ := Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
  sum_one := by rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]; simp
/-- Exact zero-hit and single-hit probabilities `Pr[L_s(x) = 0] = (1 - p)^{|x|}` and `Pr[L_s(x) = 1]`. -/
theorem probEvent_bernoulliMask_hit_zero_and_one {n : ℕ} (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    probEvent (bernoulliMaskDist n p hp0 hp1) (fun s => decide (LinearForm.maskHitCount s x = 0)) =
      (1 - p) ^ hammingWeight x ∧
    (1 ≤ hammingWeight x → probEvent (bernoulliMaskDist n p hp0 hp1)
      (fun s => decide (LinearForm.maskHitCount s x = 1)) =
      (hammingWeight x : ℚ) * p * (1 - p) ^ (hammingWeight x - 1)) := by
  induction n with
  | zero =>
    refine ⟨?_, fun h => by simp [hammingWeight] at h⟩
    rw [show hammingWeight x = 0 by simp [hammingWeight], pow_zero]; unfold probEvent
    simpa [show ∀ s : Fin 0 → Bool, LinearForm.maskHitCount s x = 0 from fun _ => rfl]
      using (bernoulliMaskDist 0 p hp0 hp1).sum_one
  | succ n ih =>
    let xt : Fin n → Bool := Fin.tail x; rcases ih xt with ⟨ih0, ih1⟩
    let ec : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun bs => Fin.cons bs.1 bs.2, invFun := fun s => (s 0, Fin.tail s)
        left_inv := fun ⟨b, s⟩ => Prod.ext (Fin.cons_zero (α := fun _ => Bool) b s)
          (funext fun i => Fin.cons_succ (α := fun _ => Bool) b s i)
        right_inv := fun s => Fin.cons_self_tail s }
    have hhw : hammingWeight x = (if x 0 then 1 else 0) + hammingWeight xt := by
      unfold hammingWeight; rw [Fin.card_filter_univ_succ']; cases x 0 <;> simp [xt, Fin.tail]
    have hmc : ∀ b (st : Fin n → Bool), LinearForm.maskHitCount (Fin.cons b st) x =
        (if (b && x 0) then 1 else 0) + LinearForm.maskHitCount st xt := fun b st => by
      unfold LinearForm.maskHitCount; rw [Fin.card_filter_univ_succ']; cases b <;> cases x 0 <;> simp [xt, Fin.tail]
    have hsplit : ∀ k : ℕ, probEvent (bernoulliMaskDist (n + 1) p hp0 hp1)
        (fun s => decide (LinearForm.maskHitCount s x = k)) =
        (1 - p) * probEvent (bernoulliMaskDist n p hp0 hp1)
          (fun st => decide (LinearForm.maskHitCount (Fin.cons false st) x = k)) +
        p * probEvent (bernoulliMaskDist n p hp0 hp1)
          (fun st => decide (LinearForm.maskHitCount (Fin.cons true st) x = k)) := fun k => by
      unfold probEvent bernoulliMaskDist; dsimp only
      rw [← Equiv.sum_comp ec, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [show ∀ b st, ec (b, st) = Fin.cons b st from fun _ _ => rfl,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [Finset.mul_sum, Finset.mul_sum, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun st _ => by
        simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
    cases hx0 : x 0
    · have hhw' : hammingWeight x = hammingWeight xt := by simp [hhw, hx0]
      have h0Eq : ∀ b st, LinearForm.maskHitCount (Fin.cons b st) x = LinearForm.maskHitCount st xt := fun _ _ => by
        simp [hmc, hx0]
      refine ⟨by rw [hsplit 0, hhw']; simp_rw [h0Eq, ih0]; ring, fun h1 => ?_⟩
      rw [hsplit 1, hhw']; rw [hhw'] at h1; simp_rw [h0Eq, ih1 h1]; ring
    · have hhw' : hammingWeight x = hammingWeight xt + 1 := by simp [hhw, hx0]; omega
      have hF : ∀ st, LinearForm.maskHitCount (Fin.cons false st) x = LinearForm.maskHitCount st xt := fun _ => by
        simp [hmc, hx0]
      have hT : ∀ st, LinearForm.maskHitCount (Fin.cons true st) x = LinearForm.maskHitCount st xt + 1 := fun _ => by
        simp [hmc, hx0]; omega
      refine ⟨by rw [hsplit 0, hhw']; simp_rw [hF, hT]; rw [ih0, show probEvent (bernoulliMaskDist n p hp0 hp1)
          (fun st => decide (LinearForm.maskHitCount st xt + 1 = 0)) = 0 by unfold probEvent; simp, pow_succ']; ring,
        fun _ => ?_⟩
      rw [hsplit 1, hhw', Nat.add_sub_cancel]; simp_rw [hF, hT]
      rw [show (fun st : Fin n → Bool => decide (LinearForm.maskHitCount st xt + 1 = 1)) =
        (fun st => decide (LinearForm.maskHitCount st xt = 0)) by funext st; simp, ih0]
      by_cases hxt0 : hammingWeight xt = 0
      · have hno : probEvent (bernoulliMaskDist n p hp0 hp1)
            (fun st => decide (LinearForm.maskHitCount st xt = 1)) = 0 := by
          unfold probEvent; refine Finset.sum_eq_zero fun st _ => ?_
          have hle : LinearForm.maskHitCount st xt ≤ hammingWeight xt :=
            Finset.card_le_card fun _ hi => by have := (Finset.mem_filter.mp hi).2; simp_all
          rw [hxt0] at hle; simp [show LinearForm.maskHitCount st xt ≠ 1 by omega]
        rw [hno, hxt0]; simp
      · rw [ih1 (by omega)]; have hexp : hammingWeight xt = (hammingWeight xt - 1) + 1 := by omega
        conv_rhs => rw [hexp, pow_succ']
        conv_lhs => rw [hexp, pow_succ']
        push_cast; ring
/-- Exact single-hit isolation probability `Pr_{s ~ μ_p}[L_s(x) = 1] = w * p * (1 - p) ^ (w - 1)`. -/
theorem probEvent_bernoulliMask_evalBool_eq_one {n : ℕ} (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x : Fin n → Bool} (hx : 1 ≤ hammingWeight x) :
    (probEvent (bernoulliMaskDist n p hp0 hp1)
      (fun s => decide ((LinearForm.ofMask s).evalBool x = 1)) : ℝ) =
      (hammingWeight x : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (hammingWeight x - 1) := by
  have hev : (fun s : Fin n → Bool => decide ((LinearForm.ofMask s).evalBool x = 1)) =
      (fun s => decide (LinearForm.maskHitCount s x = 1)) := by
    funext s; rw [LinearForm.evalBool_ofMask]; exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
  rw [hev, (probEvent_bernoulliMask_hit_zero_and_one p hp0 hp1 x).2 hx]; push_cast; ring
/-- **`[BHMS18-E1]` Refutation (`ℓ = 0, |x| = 2` gives `Pr = 0` & cutoff `⌊log₂ n⌋ - 1` misses `5` at `n = 5`):** -/
theorem bhms18_e1_closed_epoch_and_cutoff_refutation :
    (∀ {n : ℕ} (x : Fin n → Bool), hammingWeight x = 2 →
      (probEvent (bernoulliMaskDist n 1 (by norm_num) (by norm_num))
        (fun s => decide ((LinearForm.ofMask s).evalBool x = 1)) : ℝ) = 0) ∧
    (Nat.log 2 5 - 1 = 1 ∧ ∀ ℓ ≤ Nat.log 2 5 - 1, ¬(2 ^ ℓ ≤ 5 ∧ 5 ≤ 2 ^ (ℓ + 1))) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [probEvent_bernoulliMask_evalBool_eq_one 1 (by norm_num) (by norm_num) (by omega), hx]; norm_num
  · rw [show Nat.log 2 5 = 2 by decide]; refine ⟨rfl, fun ℓ hℓ => ?_⟩; interval_cases ℓ <;> norm_num
/-- Universal rational constant hit-probability bound `(w / 2^ℓ)(1 - 1/2^ℓ)^{w-1} ≥ 1/4` on `[2^ℓ, 2^{ℓ+1})`. -/
theorem half_open_epoch_hit_prob_ge_quarter (ℓ w : ℕ) (hlo : 2 ^ ℓ ≤ w) (hhi : w < 2 ^ (ℓ + 1)) :
    (1 / 4 : ℝ) ≤ (w : ℝ) * (1 / (2 : ℝ) ^ ℓ) * (1 - 1 / (2 : ℝ) ^ ℓ) ^ (w - 1) := by
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; rw [show w = 1 by norm_num at hlo hhi; omega]; norm_num
  · set M : ℕ := 2 ^ ℓ
    have hM2 : 2 ≤ M := (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (M : ℝ) := by
      rw [sub_nonneg, div_le_one hMR_pos]; exact_mod_cast (by omega : 1 ≤ M)
    let g : ℕ → ℝ := fun u => (u : ℝ) * (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) ^ (u - 1)
    have hanti : ∀ u : ℕ, M ≤ u → g (u + 1) ≤ g u := fun u hu => by
      dsimp only [g]; rw [show u + 1 - 1 = (u - 1) + 1 by omega, pow_succ]
      have hfac : ((u + 1 : ℕ) : ℝ) * (1 - 1 / (M : ℝ)) ≤ (u : ℝ) := by
        have : (M : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        refine le_of_mul_le_mul_right ?_ hMR_pos
        rw [mul_assoc, show (1 - 1 / (M : ℝ)) * (M : ℝ) = (M : ℝ) - 1 by field_simp]; push_cast; linarith
      calc ((u + 1 : ℕ) : ℝ) * (1 / (M : ℝ)) * ((1 - 1 / (M : ℝ)) ^ (u - 1) * (1 - 1 / (M : ℝ)))
          = (((u + 1 : ℕ) : ℝ) * (1 - 1 / (M : ℝ))) * ((1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) ^ (u - 1)) := by ring
        _ ≤ (u : ℝ) * ((1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) ^ (u - 1)) :=
            mul_le_mul_of_nonneg_right hfac (mul_nonneg (by positivity) (pow_nonneg hbase_nn _))
        _ = g u := by dsimp only [g]; ring
    have hg_mono : ∀ {a b : ℕ}, M ≤ a → a ≤ b → g b ≤ g a := fun {a b} hMa hab => by
      induction hab with | refl => exact le_rfl | @step k hak ih => exact (hanti k (hMa.trans hak)).trans ih
    have hw_le : w ≤ 2 * M := by have : 2 ^ (ℓ + 1) = 2 * M := by dsimp only [M]; rw [pow_succ']
                                 omega
    rw [← (by dsimp only [M]; push_cast; rfl : (M : ℝ) = (2 : ℝ) ^ ℓ)]
    suffices h2M : (1 / 4 : ℝ) ≤ g (2 * M) from h2M.trans (hg_mono hlo hw_le)
    by_cases hℓ_small : ℓ ≤ 3
    · have : 1 ≤ ℓ := by omega
      change (1 / 4 : ℝ) ≤ ((2 * 2 ^ ℓ : ℕ) : ℝ) * (1 / ((2 ^ ℓ : ℕ) : ℝ)) *
        (1 - 1 / ((2 ^ ℓ : ℕ) : ℝ)) ^ (2 * 2 ^ ℓ - 1); interval_cases ℓ <;> norm_num
    · set K : ℕ := 2 ^ (ℓ - 4); have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by norm_num)
      have hMK : M = 16 * K := by
        dsimp only [M, K]; conv_lhs => rw [show ℓ = 4 + (ℓ - 4) by omega, pow_add]
        norm_num
      have hbern_gen : ∀ m : ℕ, 1 - (m : ℝ) * (1 / (M : ℝ)) ≤ (1 - 1 / (M : ℝ)) ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]; refine (?_ : _ ≤ (1 - (m : ℝ) * (1 / (M : ℝ))) * (1 - 1 / (M : ℝ))).trans
            (mul_le_mul_of_nonneg_right ih hbase_nn)
          push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (1 / (M : ℝ)))]
      have hbern : (15 / 16 : ℝ) ≤ (1 - 1 / (M : ℝ)) ^ K := by
        have hKM : (K : ℝ) * (1 / (M : ℝ)) = 1 / 16 := by
          rw [hMK]; push_cast; have : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
          field_simp
        linarith [hbern_gen K]
      have hpow32 : (15 / 16 : ℝ) ^ 32 ≤ (1 - 1 / (M : ℝ)) ^ (2 * M - 1) :=
        ((pow_le_pow_left₀ (by norm_num) hbern 32).trans_eq (by rw [← pow_mul, mul_comm])).trans
          (pow_le_pow_of_le_one hbase_nn (by linarith [div_pos one_pos hMR_pos]) (by omega))
      dsimp only [g]; rw [show ((2 * M : ℕ) : ℝ) * (1 / (M : ℝ)) = 2 by push_cast; field_simp]
      exact (by norm_num : (1 / 4 : ℝ) ≤ 2 * (15 / 16 : ℝ) ^ 32).trans (mul_le_mul_of_nonneg_left hpow32 (by norm_num))
/-- Single-draw degree-`1` epoch `ProbHCPoly n` sampling `L_s` with `s ~ μ_{1/2^ℓ}`. -/
noncomputable def singleEpochProbHCPoly (n ℓ : ℕ) : ProbHCPoly n :=
  let D₁ := bernoulliMaskDist n (1 / (2 : ℚ) ^ ℓ) (by positivity)
    (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num))
  let em : (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool)) := Fintype.equivFin (Fin n → Bool)
  { numSeeds := Fintype.card (Fin n → Bool), weight := fun u => (D₁.p (em.symm u) : ℝ)
    weight_nonneg := fun _ => by exact_mod_cast D₁.nonneg _
    weight_sum := by rw [Equiv.sum_comp em.symm (fun s : Fin n → Bool => (D₁.p s : ℝ))]; exact_mod_cast D₁.sum_one
    poly := fun u => ⟨[LinearForm.ofMask (em.symm u)]⟩, degBound := 1, deg_le := fun _ => by simp [HCPoly.deg] }
/-- `t`-sample epoch distribution `P_ℓ = (singleEpochProbHCPoly n ℓ).powCombine t` (`Lemma 3.3`). -/
noncomputable def epochProbHCPoly (n ℓ t : ℕ) : ProbHCPoly n := (singleEpochProbHCPoly n ℓ).powCombine t
/-- **Repaired Half-Open `Lemma 3.3` (`bhms18_lem3_3_repaired_half_open`):** -/
theorem bhms18_lem3_3_repaired_half_open (n ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let t := 3 * log2CeilInv ε
    let D := epochProbHCPoly n ℓ t
    D.degBound = t ∧ (∀ s : Fin D.numSeeds, (D.poly s).evalBool (fun _ => false) = 0) ∧
    (∀ x : Fin n → Bool, 2 ^ ℓ ≤ hammingWeight x → hammingWeight x < 2 ^ (ℓ + 1) →
      D.errProb (fun _ => 1) x ≤ (3 / 4 : ℝ) ^ t ∧ D.errProb (fun _ => 1) x ≤ ε) := by
  classical
  intro t D; let S₁ := singleEpochProbHCPoly n ℓ
  refine ⟨by rw [show D = S₁.powCombine t from rfl, (S₁.powCombine_spec t (fun _ => false)).1]; simp [S₁,
    singleEpochProbHCPoly], fun _ => HCPoly.evalBool_all_false _, fun x hlo hhi => ?_⟩
  set p : ℚ := 1 / (2 : ℚ) ^ ℓ; have hp0 : (0 : ℚ) ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow ℓ 2 (by norm_num)
  let D₁ := bernoulliMaskDist n p hp0 hp1
  let em : (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool)) := Fintype.equivFin (Fin n → Bool)
  have hsingle : S₁.errProb (fun _ => 1) x =
      (probEvent D₁ (fun s => !decide ((LinearForm.ofMask s).evalBool x = 1)) : ℝ) := by
    unfold ProbHCPoly.errProb
    let g1 : (Fin n → Bool) → ℝ := fun s =>
      @ite ℝ ((⟨[LinearForm.ofMask s]⟩ : HCPoly n).evalBool x ≠ 1) (Classical.dec _) (D₁.p s : ℝ) 0
    have h1 : (∑ u : Fin S₁.numSeeds, if (S₁.poly u).evalBool x ≠ 1 then S₁.weight u else 0) =
        ∑ u : Fin (Fintype.card (Fin n → Bool)), g1 (em.symm u) :=
      Finset.sum_congr rfl fun _ _ => by dsimp only [S₁, singleEpochProbHCPoly, g1, D₁, em, p]; congr 1
    rw [h1, Equiv.sum_comp em.symm g1]; unfold probEvent; push_cast
    refine Finset.sum_congr rfl fun s _ => ?_; dsimp only [g1]
    have hev : (⟨[LinearForm.ofMask s]⟩ : HCPoly n).evalBool x = (LinearForm.ofMask s).evalBool x := by
      unfold HCPoly.evalBool HCPoly.eval HCPoly.prodOneMinus LinearForm.evalBool; simp
    by_cases h : (LinearForm.ofMask s).evalBool x = 1
    · simp [h, show ¬((⟨[LinearForm.ofMask s]⟩ : HCPoly n).evalBool x ≠ 1) by rw [hev]; exact not_not.mpr h]
    · simp [h, show (⟨[LinearForm.ofMask s]⟩ : HCPoly n).evalBool x ≠ 1 by rw [hev]; exact h]
  have hhit1 : (1 / 4 : ℝ) ≤ (probEvent D₁ (fun s => decide ((LinearForm.ofMask s).evalBool x = 1)) : ℝ) := by
    rw [probEvent_bernoulliMask_evalBool_eq_one p hp0 hp1 ((Nat.one_le_pow ℓ 2 (by norm_num)).trans hlo),
      show (p : ℝ) = 1 / (2 : ℝ) ^ ℓ by dsimp only [p]; push_cast; rfl]
    exact half_open_epoch_hit_prob_ge_quarter ℓ (hammingWeight x) hlo hhi
  have hmiss1 : S₁.errProb (fun _ => 1) x ≤ 3 / 4 := by rw [hsingle, probEvent_compl]; push_cast; linarith
  have hle_pow : D.errProb (fun _ => 1) x ≤ (3 / 4 : ℝ) ^ t := by
    rw [show D = S₁.powCombine t from rfl, (S₁.powCombine_spec t x).2]
    exact pow_le_pow_left₀ (S₁.errProb_bounds _ x).1 hmiss1 t
  have h34_eps : (3 / 4 : ℝ) ^ t ≤ ε := by
    change (3 / 4 : ℝ) ^ (3 * log2CeilInv ε) ≤ ε; rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2) _).trans
      (log2CeilInv_and_floor_spec hε).1
  exact ⟨hle_pow, hle_pow.trans h34_eps⟩
/-- Independent product of a list of `ProbHCPoly n` distributions via `ProbHCPoly.combine`. -/
noncomputable def combineProbHCPolyList {n : ℕ} (Ds : List (ProbHCPoly n)) : ProbHCPoly n :=
  Ds.foldr ProbHCPoly.combine (ProbHCPoly.point ⟨[]⟩)
/-- Degree and single-factor upper-bound properties of `combineProbHCPolyList`. -/
theorem combineProbHCPolyList_spec {n : ℕ} (Ds : List (ProbHCPoly n)) (x : Fin n → Bool) :
    (combineProbHCPolyList Ds).degBound = (Ds.map ProbHCPoly.degBound).sum ∧
    ∀ {ε : ℝ}, (∃ D ∈ Ds, D.errProb (fun _ => 1) x ≤ ε) →
      (combineProbHCPolyList Ds).errProb (fun _ => 1) x ≤ ε := by
  induction Ds with
  | nil => refine ⟨by simp [combineProbHCPolyList, ProbHCPoly.point, HCPoly.deg], fun ⟨_, h, _⟩ => by cases h⟩
  | cons D rest ih =>
    refine ⟨by change D.degBound + (combineProbHCPolyList rest).degBound = _; simp [ih.1], ?_⟩
    rintro ε ⟨D₀, hmem, hD₀⟩; change (D.combine (combineProbHCPolyList rest)).errProb (fun _ => 1) x ≤ ε
    rw [ProbHCPoly.errProb_combine_one]
    have hD := D.errProb_bounds (fun _ => 1) x; have hR := (combineProbHCPolyList rest).errProb_bounds (fun _ => 1) x
    rcases List.mem_cons.mp hmem with rfl | htail
    · nlinarith
    · have := ih.2 ⟨D₀, htail, hD₀⟩; nlinarith
/-- **Gapless Coverage Lemma (`[BHMS18-E1]` Repair for `Theorem 3.2`):** -/
theorem bhms18_gapless_slice_and_epoch_coverage {n s₀ w : ℕ} (_hw1 : 1 ≤ w) (hwn : w ≤ n) :
    w ≤ s₀ ∨ (Nat.log 2 (s₀ + 1) ≤ Nat.log 2 w ∧ Nat.log 2 w ≤ Nat.log 2 n ∧
      2 ^ Nat.log 2 w ≤ w ∧ w < 2 ^ (Nat.log 2 w + 1)) := by
  by_cases hle : w ≤ s₀
  · exact Or.inl hle
  · exact Or.inr ⟨Nat.log_mono_right (by omega), Nat.log_mono_right hwn,
      Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) w⟩
/-- **Theorem 3.2 (`bhms18_thm3_2_improved_or_upper` — Repaired Gapless Upper Bound):** -/
theorem bhms18_thm3_2_improved_or_upper {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    let k := log2FloorInv ε
    let B := Nat.log 2 (binomSum n k)
    1 ≤ B ∧ pDegR (orReal n) ε ≤ hcPDeg (orReal n) ε ∧
    hcPDeg (orReal n) ε ≤ n ∧ hcPDeg (orReal n) ε ≤ 20 * B := by
  intro k B; rcases (log2CeilInv_and_floor_spec hε0).2 hε3 with ⟨hk1, hceil_le⟩
  have hk_val : k = log2FloorInv ε := rfl
  have hB1 : 1 ≤ B := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_; have h1 := (binomSum_basic n).2.1 hk1
    by_cases hkn : k ≤ n
    · have hp := Nat.choose_pos hkn; rw [← hk_val] at h1; omega
    · rw [(binomSum_basic n).2.2.2 (by omega)]
      exact (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by norm_num) hn)
  rcases hasHCDeg_orReal_hcPDeg n hε0.le with ⟨_, hple, hhcle⟩
  refine ⟨hB1, hple, hhcle, ?_⟩
  have hfl_le_cl : k ≤ log2CeilInv ε := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    ((log2FloorInv_bounds hε0 (by linarith)).1.trans ((Nat.le_ceil (1 / ε)).trans
      (by exact_mod_cast Nat.le_pow_clog (by norm_num) (Nat.ceil (1 / ε)))))
  set s₀ := min n (log2CeilInv ε)
  by_cases hs₀_eq : s₀ = n
  · have hn_le : n ≤ k + 1 := by have := min_eq_left_iff.mp hs₀_eq; omega
    by_cases hnk : n ≤ k
    · have hBn : B = n := by dsimp only [B]; rw [(binomSum_basic n).2.2.2 hnk, Nat.log_pow (by norm_num)]
      omega
    · have hnk1 : n = k + 1 := by dsimp only [k] at hn_le hnk; omega
      by_cases hk_eq1 : k = 1
      · omega
      · have hhalf : n / 2 < k := by rw [hnk1]; dsimp only [k] at hk1 hk_eq1 ⊢; omega
        have := Nat.le_log_of_pow_le (by norm_num) (two_pow_pred_le_binomSum_of_half_lt hn hhalf); omega
  · have hs₀_lt : s₀ < n := lt_of_le_of_ne (Nat.min_le_left n _) hs₀_eq
    have hs₀_val : s₀ = log2CeilInv ε := min_eq_right (by omega)
    set lo := Nat.log 2 (s₀ + 1); set hi := Nat.log 2 n; set numEp := hi - lo + 1; set tEp := 3 * log2CeilInv ε
    let D_slice := ProbHCPoly.point (exactSliceHCPoly n s₀)
    let epList := (List.range' lo numEp).map fun ℓ => epochProbHCPoly n ℓ tEp
    let D_all := combineProbHCPolyList (D_slice :: epList)
    have hD_deg : D_all.degBound = s₀ + numEp * tEp := by
      rw [(combineProbHCPolyList_spec (D_slice :: epList) (fun _ => false)).1]
      simp only [List.map_cons, List.sum_cons, D_slice, ProbHCPoly.point,
        (exactSliceHCPoly_spec n s₀).1, epList, List.map_map]; congr 1
      have hrep : ∀ a b : ℕ, ((List.range' a b).map (ProbHCPoly.degBound ∘ fun ℓ => epochProbHCPoly n ℓ tEp)) =
          List.replicate b tEp := fun a b => by
        induction b generalizing a with
        | zero => rfl
        | succ b ih =>
          rw [List.range'_succ, List.map_cons, ih (a + 1), List.replicate_succ]
          congr 1; exact (bhms18_lem3_3_repaired_half_open n a hε0).1
      rw [hrep, List.sum_replicate, smul_eq_mul]
    have hD_err : ∀ x : Fin n → Bool, D_all.errProb (orReal n) x ≤ ε := fun x => by
      by_cases hx : ∃ i, x i = true
      · have hor1 := orReal_eq_one_of_exists_true hx
        rw [show D_all.errProb (orReal n) x = D_all.errProb (fun _ => 1) x by
          classical unfold ProbHCPoly.errProb; simp [hor1]]
        have hw1 := (orReal_eq_one_iff_pos_weight x).mp hor1
        rcases bhms18_gapless_slice_and_epoch_coverage (s₀ := s₀) hw1 (hammingWeight_le x) with
          hlow | ⟨hℓ_lo, hℓ_hi, h2lo, h2hi⟩
        · refine (combineProbHCPolyList_spec (D_slice :: epList) x).2 ⟨D_slice, List.mem_cons_self, ?_⟩
          classical unfold ProbHCPoly.errProb; dsimp only [D_slice, ProbHCPoly.point]
          simp [(exactSliceHCPoly_spec n s₀).2.2.1 x hw1 hlow, hε0.le]
        · set ℓ := Nat.log 2 (hammingWeight x); have hlo_hi : lo ≤ hi := Nat.log_mono_right (by omega)
          refine (combineProbHCPolyList_spec (D_slice :: epList) x).2
            ⟨epochProbHCPoly n ℓ tEp, List.mem_cons_of_mem _ ?_,
              (bhms18_lem3_3_repaired_half_open n ℓ hε0).2.2 x h2lo h2hi |>.2⟩
          rw [List.mem_map]; exact ⟨ℓ, List.mem_range'.mpr ⟨ℓ - lo, by omega, by omega⟩, rfl⟩
      · classical unfold ProbHCPoly.errProb
        rw [show x = fun _ => false from funext fun i => Bool.eq_false_iff.mpr fun h => hx ⟨i, h⟩,
          orReal_eq_zero_of_all_false (fun _ => rfl)]; simp [HCPoly.evalBool_all_false, hε0.le]
    have hdeg_le : hcPDeg (orReal n) ε ≤ s₀ + numEp * tEp := Nat.sInf_le ⟨D_all, hD_deg.le, hD_err⟩
    by_cases h2k : 2 * k ≤ n
    · rcases bhms18_claim2_7_repaired hk1 h2k with ⟨_, hkB, hdiffB, _⟩
      have hlo_ge_bk : Nat.log 2 k ≤ lo := Nat.log_mono_right (by omega)
      have hnum_le : numEp ≤ (Nat.log 2 n - Nat.log 2 k) + 1 := by dsimp only [numEp, hi]; omega
      calc hcPDeg (orReal n) ε ≤ s₀ + numEp * tEp := hdeg_le
        _ ≤ 2 * k + ((Nat.log 2 n - Nat.log 2 k) + 1) * (6 * k) :=
            Nat.add_le_add (by omega) (Nat.mul_le_mul hnum_le (by dsimp only [tEp]; omega))
        _ = 8 * k + 6 * ((Nat.log 2 n - Nat.log 2 k) * k) := by ring
        _ ≤ 8 * B + 6 * (2 * B) := Nat.add_le_add (Nat.mul_le_mul_left 8 hkB) (Nat.mul_le_mul_left 6 hdiffB)
        _ = 20 * B := by ring
    · have hBn1 : n - 1 ≤ B := Nat.le_log_of_pow_le (by norm_num)
        (two_pow_pred_le_binomSum_of_half_lt hn (by omega))
      have hhi_le : hi ≤ lo + 1 := by
        have h1 : Nat.log 2 n ≤ Nat.log 2 (2 * (s₀ + 1)) := Nat.log_mono_right (by omega)
        rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) (by omega)] at h1; dsimp only [hi, lo]; omega
      calc hcPDeg (orReal n) ε ≤ s₀ + numEp * (3 * s₀) := by
            rw [show 3 * s₀ = tEp by dsimp only [tEp]; rw [hs₀_val]]; exact hdeg_le
        _ ≤ s₀ + 2 * (3 * s₀) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by dsimp only [numEp]; omega)) _
        _ = 7 * s₀ := by ring
        _ ≤ 20 * B := by omega
end PNP.BHMS18HyperplaneCoveringAndORUpperCore
