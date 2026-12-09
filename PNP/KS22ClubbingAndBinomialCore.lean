/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS22NWSetMultilinearCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kush–Saraf '22 Pure-`ℚ` Clubbing, Central Binomial Bounds, and `Claim 11` Concentration

This module proves the pure-`ℕ` and pure-`ℚ` combinatorics and probability bounds for Deepanshu Kush
and Shubhangi Saraf (*Improved Low-Depth Set-Multilinear Circuit Lower Bounds*, *CCC '22*, LIPIcs
Vol. 234, pp. 38:1–38:17, `doi:10.4230/LIPIcs.CCC.2022.38`, preprint `arXiv:2205.00611`,
`doi:10.48550/arXiv.2205.00611`):

1. **Pure-`ℕ` Root Bounds and Central Binomial Inequalities (`Section 1`):**
   - Defines integer floor/ceiling `k`-th roots `rootFloor` and `rootCeil` without real `rpow`.
   - Proves `(Nat.choose (2 * m) m) ^ 2 * (3 * m + 1) ≤ 16 ^ m` (`central_binom_sq_mul_le`) and
     `4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m` (`four_pow_le_choose_central`).
2. **Sign-Word Probabilities and Disjoint-Block Independence (`Section 2`):**
   - Defines uniform `{±1}^d` sign-assignment probability `signProb d P : ℚ` and balanced-word
     lower bound `1 / (2 * n' + 1 : ℚ) ≤ signProb (2 * n') ...`.
   - Evaluates exact zero-weight block probability `signProb d (fun σ => signSum σ B = 0)` and
     deduces `(signProb d (fun σ => signSum σ B = 0)) ^ 2 ≤ 4 / (3 * T : ℚ)` whenever `T / 2 ≤ B.card`.
   - Proves exact factorization of `signProb` across pairwise disjoint coordinate blocks
     (`signProb_forall_disjoint_eq`), plus a self-contained `Finset` Cauchy–Schwarz inequality.
3. **Greedy Clubbing and Unconditional `Claim 11` Concentration (`Section 3`):**
   - Implements greedy two-phase block clubbing `clubPartition` transforming any partition
     `ps` with parts `≤ max 1 T` covering `S` (`T / 2 ≤ S.card`) into pairwise disjoint parts `S'_j`
     satisfying `T / 2 ≤ S'_j.card ≤ max 1 ((3 * T) / 2)` and preserving
     `∑ |w_{S'_j}| ≤ ∑ |w_{S_j}|`.
   - Proves **unconditional pure-`ℚ` `Claim 11` (`ks22_claim11_clubbed_weight_concentration`)** for
     **all `Δ ≥ 1`** and **all `S : Finset (Fin d)` with `2 ≤ S.card`**, using the KS '22 block
     threshold `T = rootCeil (S.card ^ Δ) (Δ + 1)` and `r = rootFloor S.card (Δ + 1)`: avoids the
     `Δ = 1` Stirling bug via `central_binom_sq_mul_le`, subset union bound over
     `Finset.powersetCard` with `K = min ℓ (r / 10)` nonzero blocks, and exact `lemma10_type1_threshold_transfer`.
-/

set_option autoImplicit false

namespace PNP.KS22ClubbingAndBinomialCore

open PNP.LSTSetMultilinearImbalancedCore
open PNP.KS22NWSetMultilinearCore

/-! ## Section 1: Pure-`ℕ` `rootFloor`, `rootCeil`, and Central Binomial Inequalities -/

-- If `0` satisfies `P` and every element of `s : Finset Nat` satisfies `P`, then `s.sup id` does.
private theorem nat_sup_mem_of_forall {P : Nat → Prop} (h0 : P 0) (s : Finset Nat)
    (hs : ∀ x ∈ s, P x) : P (s.sup id) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih =>
      rw [Finset.sup_insert]
      have hPa := hs a (Finset.mem_insert_self a s)
      have hPs := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      change P (max a (s.sup id))
      rcases le_total a (s.sup id) with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]

/-- Integer floor `k`-th root `⌊n^{1/k}⌋` (`0` when `k = 0`). -/
def rootFloor (n k : Nat) : Nat :=
  if k = 0 then 0 else ((Finset.range (n + 1)).filter (fun r => r ^ k ≤ n)).sup id

/-- Upper-bound characterization `(rootFloor n k) ^ k ≤ n` for `1 ≤ k`. -/
theorem rootFloor_pow_le {n k : Nat} (hk : 1 ≤ k) : (rootFloor n k) ^ k ≤ n := by
  unfold rootFloor
  rw [ite_eq_right (by omega : k ≠ 0)]
  exact nat_sup_mem_of_forall (P := fun x => x ^ k ≤ n)
    (show (0 : Nat) ^ k ≤ n by rw [Nat.zero_pow (by omega)]; exact Nat.zero_le n) _
    (fun _ hx => (Finset.mem_filter.mp hx).2)

/-- Characterization `m ≤ rootFloor n k ↔ m ^ k ≤ n` for `1 ≤ k`. -/
theorem le_rootFloor_iff {n k m : Nat} (hk : 1 ≤ k) : m ≤ rootFloor n k ↔ m ^ k ≤ n := by
  constructor
  · intro hm
    exact Nat.le_trans (Nat.pow_le_pow_left hm k) (rootFloor_pow_le hk)
  · intro hmk
    have hm_le_n : m ≤ n := by
      have hm1 : m ^ 1 ≤ m ^ k := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm0) hk
      rw [pow_one] at hm1
      omega
    unfold rootFloor
    rw [ite_eq_right (by omega : k ≠ 0)]
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmk⟩)

/-- Strict successor bound `n < (rootFloor n k + 1) ^ k` for `1 ≤ k`. -/
theorem lt_pow_succ_rootFloor {n k : Nat} (hk : 1 ≤ k) : n < (rootFloor n k + 1) ^ k := by
  by_contra hle
  have hnot := Nat.not_le.mp hle
  have hsucc : rootFloor n k + 1 ≤ rootFloor n k := (le_rootFloor_iff hk).mpr (by omega)
  omega

/-- Monotonicity of `rootFloor` in `n`. -/
theorem rootFloor_mono {n₁ n₂ k : Nat} (hk : 1 ≤ k) (h : n₁ ≤ n₂) :
    rootFloor n₁ k ≤ rootFloor n₂ k :=
  (le_rootFloor_iff hk).mpr (Nat.le_trans (rootFloor_pow_le hk) h)

/-- `rootFloor n k ≤ n` for `1 ≤ k`. -/
theorem rootFloor_le_self (n : Nat) {k : Nat} (hk : 1 ≤ k) : rootFloor n k ≤ n := by
  rcases eq_or_ne (rootFloor n k) 0 with h0 | hpos
  · simp [h0]
  · have h1 : (rootFloor n k) ^ 1 ≤ (rootFloor n k) ^ k :=
      Nat.pow_le_pow_right (Nat.pos_of_ne_zero hpos) hk
    exact Nat.le_trans (by simpa using h1) (rootFloor_pow_le hk)

/-- `1 ≤ rootFloor n k` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem one_le_rootFloor {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ rootFloor n k :=
  (le_rootFloor_iff hk).mpr (by simpa using hn)

/-- Antimonotonicity of `rootFloor` in the exponent `k` for `1 ≤ k₁ ≤ k₂`. -/
theorem rootFloor_anti_exp {n k₁ k₂ : Nat} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    rootFloor n k₂ ≤ rootFloor n k₁ := by
  rcases eq_or_ne (rootFloor n k₂) 0 with h0 | hpos
  · simp [h0]
  · refine (le_rootFloor_iff hk₁).mpr ?_
    have hpow := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hpos) hk
    exact Nat.le_trans hpow (rootFloor_pow_le (Nat.le_trans hk₁ hk))

/-- Integer ceiling `k`-th root `⌈n^{1/k}⌉` (`0` when `k = 0`). -/
def rootCeil (n k : Nat) : Nat :=
  if k = 0 then 0
  else
    let r := rootFloor n k
    if r ^ k = n then r else r + 1

/-- Lower-bound characterization `n ≤ (rootCeil n k) ^ k` for `1 ≤ k`. -/
theorem le_pow_rootCeil {n k : Nat} (hk : 1 ≤ k) : n ≤ (rootCeil n k) ^ k := by
  unfold rootCeil
  rw [ite_eq_right (by omega : k ≠ 0)]
  dsimp only
  split_ifs with heq
  · rw [heq]
  · exact Nat.le_of_lt (lt_pow_succ_rootFloor hk)

/-- Characterization `rootCeil n k ≤ m ↔ n ≤ m ^ k` for `1 ≤ k`. -/
theorem rootCeil_le_iff {n k m : Nat} (hk : 1 ≤ k) : rootCeil n k ≤ m ↔ n ≤ m ^ k := by
  constructor
  · intro hm
    exact Nat.le_trans (le_pow_rootCeil hk) (Nat.pow_le_pow_left hm k)
  · intro hnm
    unfold rootCeil
    rw [ite_eq_right (by omega : k ≠ 0)]
    dsimp only
    split_ifs with heq
    · by_contra hlt
      have hm_lt : m < rootFloor n k := Nat.lt_of_not_ge hlt
      have hpow : m ^ k < (rootFloor n k) ^ k := Nat.pow_lt_pow_left hm_lt (by omega)
      omega
    · have hlt : (rootFloor n k) ^ k < n :=
        Nat.lt_of_le_of_ne (rootFloor_pow_le hk) heq
      have hpow_lt : (rootFloor n k) ^ k < m ^ k := Nat.lt_of_lt_of_le hlt hnm
      by_contra hge
      have hm_le : m ≤ rootFloor n k := by omega
      have hpow_ge : m ^ k ≤ (rootFloor n k) ^ k := Nat.pow_le_pow_left hm_le k
      omega

/-- `1 ≤ rootCeil n k` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem one_le_rootCeil {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ rootCeil n k := by
  have h1 := one_le_rootFloor hn hk
  unfold rootCeil
  rw [ite_eq_right (by omega : k ≠ 0)]
  dsimp only
  split_ifs <;> omega

/-- `rootCeil n k ≤ n` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem rootCeil_le_self {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) : rootCeil n k ≤ n := by
  refine (rootCeil_le_iff hk).mpr ?_
  have h1 : n ^ 1 ≤ n ^ k := Nat.pow_le_pow_right hn hk
  simpa using h1

/-- Strict lower-bound property `(rootCeil n k - 1) ^ k < n` when `1 ≤ n` and `1 ≤ k`. -/
theorem pred_rootCeil_pow_lt {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (rootCeil n k - 1) ^ k < n := by
  unfold rootCeil
  rw [ite_eq_right (by omega : k ≠ 0)]
  dsimp only
  split_ifs with heq
  · have h1 := one_le_rootFloor hn hk
    have hlt : rootFloor n k - 1 < rootFloor n k := by omega
    have hpow := Nat.pow_lt_pow_left hlt (show k ≠ 0 by omega)
    exact Nat.lt_of_lt_of_le hpow (rootFloor_pow_le hk)
  · simp only [Nat.add_sub_cancel]
    exact Nat.lt_of_le_of_ne (rootFloor_pow_le hk) heq

/-- For `1 ≤ r`, `(rootCeil r 2) ^ 2 ≤ 2 * r`. -/
theorem rootCeil_sq_le_two_mul {r : Nat} (hr : 1 ≤ r) : (rootCeil r 2) ^ 2 ≤ 2 * r := by
  set T := rootCeil r 2
  have hT1 : 1 ≤ T := one_le_rootCeil hr (by omega)
  have hlt : (T - 1) ^ 2 < r := pred_rootCeil_pow_lt hr (by omega)
  rcases eq_or_ne T 1 with h1 | hne1
  · rw [h1]; omega
  · have hT2 : 2 ≤ T := by omega
    have hdiff : (T ^ 2 : Int) = ((T - 1 : Nat) : Int) ^ 2 + 2 * ((T - 1 : Nat) : Int) + 1 := by
      zify [hT1]; ring
    have hlt_i : ((T - 1 : Nat) : Int) ^ 2 < (r : Int) := by exact_mod_cast hlt
    zify
    nlinarith

/-- For `9 ≤ r`, `(3 * rootCeil r 2) ^ 2 ≤ 16 * r`. -/
theorem nine_mul_rootCeil_sq_le {r : Nat} (hr : 9 ≤ r) : (3 * rootCeil r 2) ^ 2 ≤ 16 * r := by
  set T := rootCeil r 2
  have hlt : (T - 1) ^ 2 < r := pred_rootCeil_pow_lt (by omega) (by omega)
  have hT3 : 3 ≤ T := by
    by_contra hle
    have hT2 : T ≤ 2 := by omega
    have hle_r := Nat.le_trans (le_pow_rootCeil (n := r) (k := 2) (by omega))
      (Nat.pow_le_pow_left hT2 2)
    omega
  rcases eq_or_ne T 3 with h3 | hne3
  · rw [h3]; omega
  · have hT4 : 4 ≤ T := by omega
    have h16 : (3 * T) ^ 2 ≤ 16 * ((T - 1) ^ 2 + 1) := by
      zify [show 1 ≤ T by omega]
      nlinarith [sq_nonneg ((T : Int) - 4)]
    omega

-- Central binomial recurrence `(m + 1) * C(2*m + 2, m + 1) = 2 * (2 * m + 1) * C(2*m, m)`.
private theorem choose_double_succ (m : Nat) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have hadd : Nat.choose (2 * m + 2) (m + 1) =
      Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ]
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
    Nat.choose_symm_half m
  have hmul := Nat.add_one_mul_choose_eq (2 * m) m
  rw [hadd, hsymm]
  nlinarith

/-- **Pure-`ℕ` Central Binomial Bound:** `(Nat.choose (2 * m) m) ^ 2 * (3 * m + 1) ≤ 16 ^ m`. -/
theorem central_binom_sq_mul_le (m : Nat) :
    (Nat.choose (2 * m) m) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => norm_num
  | @succ m ih =>
      have hrec := choose_double_succ m
      have hstep : ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by ring]
        exact congrArg (· ^ 2) hrec
      have hlhs : (m + 1) ^ 2 * ((Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (3 * (m + 1) + 1)) =
          4 * (2 * m + 1) ^ 2 * (3 * m + 4) * (Nat.choose (2 * m) m) ^ 2 := by
        calc
          (m + 1) ^ 2 * ((Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (3 * (m + 1) + 1))
              = ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (3 * m + 4) := by ring
          _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 * (3 * m + 4) := by rw [hstep]
          _ = 4 * (2 * m + 1) ^ 2 * (3 * m + 4) * (Nat.choose (2 * m) m) ^ 2 := by ring
      have halg : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) := by
        nlinarith [Nat.zero_le m]
      have hmul : 4 * (2 * m + 1) ^ 2 * (3 * m + 4) * (Nat.choose (2 * m) m) ^ 2 ≤
          16 * (m + 1) ^ 2 * ((Nat.choose (2 * m) m) ^ 2 * (3 * m + 1)) := by
        nlinarith [Nat.zero_le ((Nat.choose (2 * m) m) ^ 2)]
      have hrhs : 16 * (m + 1) ^ 2 * ((Nat.choose (2 * m) m) ^ 2 * (3 * m + 1)) ≤
          (m + 1) ^ 2 * 16 ^ (m + 1) := by
        calc
          16 * (m + 1) ^ 2 * ((Nat.choose (2 * m) m) ^ 2 * (3 * m + 1))
              = (m + 1) ^ 2 * (16 * ((Nat.choose (2 * m) m) ^ 2 * (3 * m + 1))) := by ring
          _ ≤ (m + 1) ^ 2 * (16 * 16 ^ m) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 ih)
          _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ']; ring
      have hpos : 0 < (m + 1) ^ 2 := by positivity
      exact Nat.le_of_mul_le_mul_left (hlhs ▸ Nat.le_trans hmul hrhs) hpos

/-- `4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m` for all `m`. -/
theorem four_pow_le_choose_central (m : Nat) :
    4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsum : 4 ^ m = ∑ r ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) r := by
    rw [Nat.sum_range_choose (2 * m)]
    rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
  have hle : ∑ r ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) r ≤
      ∑ _r ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
    refine Finset.sum_le_sum fun r _ => ?_
    simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using Nat.choose_le_middle r (2 * m)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  omega

/-- `Nat.choose n k ≤ n ^ k` for all `n, k`. -/
theorem choose_le_pow (n k : Nat) : Nat.choose n k ≤ n ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow n k)

/-- `Nat.choose n k ≤ 2 ^ n` for all `n, k`. -/
theorem choose_le_two_pow (n k : Nat) : Nat.choose n k ≤ 2 ^ n := by
  rcases le_or_gt k n with hkn | hlt
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun r => Nat.choose n r)
      (fun _ _ => Nat.zero_le _) hmem
    rwa [Nat.sum_range_choose] at hle
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _

-- Helper: `d < 2 ^ k` with `1 ≤ k` implies `Nat.log 2 d < k`.
private theorem log2_lt_of_lt_pow {d k : Nat} (hk : 1 ≤ k) (hd : d < 2 ^ k) :
    Nat.log 2 d < k := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp; omega
  · exact Nat.log_lt_of_lt_pow hd0 hd

/-! ## Section 2: Uniform `{±1}^d` Sign Probabilities, Balanced Lower Bound, and Independence -/

/-- Uniform probability over `{σ : Fin d → Bool}` in `ℚ`. -/
noncomputable def signProb (d : Nat) (P : (Fin d → Bool) → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter P).card : ℚ) / (2 ^ d : ℚ)

-- Decidable-predicate bridge evaluating `signProb` from a filtered cardinality equality.
private theorem signProb_eq_of_card (d : Nat) (P : (Fin d → Bool) → Prop) [DecidablePred P]
    {m : Nat} (hm : (Finset.univ.filter P).card = m) :
    signProb d P = (m : ℚ) / (2 ^ d : ℚ) := by
  classical
  unfold signProb
  convert congrArg (fun k : Nat => (k : ℚ) / (2 ^ d : ℚ)) hm

/-- `signProb` respects pointwise logical equivalence. -/
theorem signProb_congr {d : Nat} {P Q : (Fin d → Bool) → Prop} (h : ∀ σ, P σ ↔ Q σ) :
    signProb d P = signProb d Q := by
  classical
  unfold signProb
  have hfilt : (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    congr 1
    ext σ
    simp [h σ]
  rw [hfilt]

-- If no assignment satisfies `P`, then `signProb d P = 0`.
private theorem signProb_eq_zero_of_empty {d : Nat} {P : (Fin d → Bool) → Prop}
    (hempty : ∀ σ : Fin d → Bool, ¬ P σ) : signProb d P = 0 := by
  classical
  have hcard : (Finset.univ.filter P).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _
    exact hempty σ
  rw [signProb_eq_of_card d P hcard]
  simp

/-- `0 ≤ signProb d P`. -/
theorem signProb_nonneg (d : Nat) (P : (Fin d → Bool) → Prop) : 0 ≤ signProb d P := by
  unfold signProb
  positivity

/-- `signProb d P ≤ 1`. -/
theorem signProb_le_one (d : Nat) (P : (Fin d → Bool) → Prop) : signProb d P ≤ 1 := by
  classical
  unfold signProb
  have hle : (Finset.univ.filter P).card ≤ 2 ^ d := by
    calc
      (Finset.univ.filter P).card ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
        Finset.card_filter_le _ _
      _ = 2 ^ d := by simp
  rw [div_le_one (by positivity)]
  exact_mod_cast hle

/-- Monotonicity of `signProb` under pointwise implication. -/
theorem signProb_mono {d : Nat} {P Q : (Fin d → Bool) → Prop} (h : ∀ σ, P σ → Q σ) :
    signProb d P ≤ signProb d Q := by
  classical
  unfold signProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun σ hσ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h σ (Finset.mem_filter.mp hσ).2⟩

/-- Union bound over a finset of events. -/
theorem signProb_le_sum_finset {ι : Type} (s : Finset ι) {d : Nat}
    (E : ι → (Fin d → Bool) → Prop) (P : (Fin d → Bool) → Prop)
    (hcover : ∀ σ, P σ → ∃ i ∈ s, E i σ) :
    signProb d P ≤ ∑ i ∈ s, signProb d (E i) := by
  classical
  unfold signProb
  have hsub : Finset.univ.filter P ⊆ s.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro σ hσ
    rcases hcover σ (Finset.mem_filter.mp hσ).2 with ⟨i, hi, hEi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEi⟩⟩
  have hcard : (Finset.univ.filter P).card ≤ ∑ i ∈ s, (Finset.univ.filter (E i)).card :=
    Nat.le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hcard

/-- If `signProb d P < signProb d Q`, then there exists `σ` satisfying `Q σ ∧ ¬ P σ`. -/
theorem exists_of_signProb_lt {d : Nat} {P Q : (Fin d → Bool) → Prop}
    (hlt : signProb d P < signProb d Q) : ∃ σ, ¬ P σ ∧ Q σ := by
  by_contra hnone
  have himp : ∀ σ, Q σ → P σ := fun σ hQ => by
    by_contra hnot
    exact hnone ⟨σ, hnot, hQ⟩
  have hle : signProb d Q ≤ signProb d P := signProb_mono himp
  linarith

/-- If `signProb d P = 0`, then `¬ P σ` for every `σ`. -/
theorem not_of_signProb_eq_zero {d : Nat} {P : (Fin d → Bool) → Prop}
    (h0 : signProb d P = 0) (σ : Fin d → Bool) : ¬ P σ := by
  classical
  unfold signProb at h0
  have hpos : (0 : ℚ) < (2 ^ d : ℚ) := by positivity
  have hcard0 : ((Finset.univ.filter P).card : ℚ) = 0 :=
    (div_eq_zero_iff.mp h0).resolve_right hpos.ne'
  have hcard : (Finset.univ.filter P).card = 0 := by exact_mod_cast hcard0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  exact hcard (Finset.mem_univ σ)

-- Canonical bijection `(α → Bool) ≃ Finset α` via `{i | σ i = true}`.
private def boolArrowEquivFinset (α : Type) [Fintype α] [DecidableEq α] :
    (α → Bool) ≃ Finset α where
  toFun σ := Finset.univ.filter (fun i => σ i = true)
  invFun s i := decide (i ∈ s)
  left_inv σ := by
    ext i
    simp
  right_inv s := by
    ext i
    simp

/-- Balanced-word lower bound: at least `1 / (2 * n' + 1)` fraction of `{σ : Fin (2 * n') → Bool}`
have exactly `n'` `true` coordinates. -/
theorem signProb_balanced_ge (n' : Nat) :
    (1 : ℚ) / (2 * n' + 1 : ℚ) ≤
      signProb (2 * n') (fun σ => (Finset.univ.filter (fun i => σ i = true)).card = n') := by
  classical
  have hbij : (Finset.univ.filter fun σ : Fin (2 * n') → Bool =>
      (Finset.univ.filter (fun i => σ i = true)).card = n').card =
      Nat.choose (2 * n') n' := by
    have heq := Finset.card_bij (fun σ _ => (boolArrowEquivFinset (Fin (2 * n')) σ))
      (s := Finset.univ.filter fun σ : Fin (2 * n') → Bool =>
        (Finset.univ.filter (fun i => σ i = true)).card = n')
      (t := Finset.powersetCard n' Finset.univ)
      (fun σ hσ => by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩)
      (fun σ₁ _ σ₂ _ h => (boolArrowEquivFinset (Fin (2 * n'))).injective h)
      (fun s hs => by
        rw [Finset.mem_powersetCard] at hs
        refine ⟨(boolArrowEquivFinset (Fin (2 * n'))).symm s,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (boolArrowEquivFinset (Fin (2 * n'))).apply_symm_apply s⟩
        change (boolArrowEquivFinset (Fin (2 * n'))
          ((boolArrowEquivFinset (Fin (2 * n'))).symm s)).card = n'
        rw [(boolArrowEquivFinset (Fin (2 * n'))).apply_symm_apply s]
        exact hs.2)
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [signProb_eq_of_card (2 * n') _ hbij, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h4 : (2 : ℚ) ^ (2 * n') = (4 ^ n' : ℚ) := by
    rw [pow_mul]
    norm_num
  rw [h4]
  exact_mod_cast (by simpa [mul_comm] using four_pow_le_choose_central n')

/-- Exact link between `bool`-filter cardinality and `posIndices (wordOfSign k σ) univ`. -/
theorem card_posIndices_wordOfSign {d k : Nat} (hk : 1 ≤ k) (σ : Fin d → Bool) :
    (posIndices (wordOfSign k σ) Finset.univ).card =
      (Finset.univ.filter (fun i => σ i = true)).card := by
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  unfold posIndices wordOfSign
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases hσ : σ i with
  | false => simp
  | true => simp; omega

/-- Signed `{±1}` sum of coordinates of `σ` over a finset `B : Finset (Fin d)`. -/
def signSum {d : Nat} (σ : Fin d → Bool) (B : Finset (Fin d)) : Int :=
  ∑ i ∈ B, if σ i then (1 : Int) else (-1 : Int)

/-- `signSum` is additive over disjoint finsets. -/
theorem signSum_union_disjoint {d : Nat} (σ : Fin d → Bool) {A B : Finset (Fin d)}
    (hdisj : Disjoint A B) :
    signSum σ (A ∪ B) = signSum σ A + signSum σ B :=
  Finset.sum_union hdisj

/-- Triangle inequality for `(signSum σ (A ∪ B)).natAbs` over disjoint finsets. -/
theorem signSum_natAbs_union_le {d : Nat} (σ : Fin d → Bool) {A B : Finset (Fin d)}
    (hdisj : Disjoint A B) :
    (signSum σ (A ∪ B)).natAbs ≤ (signSum σ A).natAbs + (signSum σ B).natAbs := by
  rw [signSum_union_disjoint σ hdisj]
  exact Int.natAbs_add_le _ _

/-- `signSum σ B` agrees modulo `2` with `B.card`. -/
theorem signSum_mod_two {d : Nat} (σ : Fin d → Bool) (B : Finset (Fin d)) :
    signSum σ B % 2 = (B.card : Int) % 2 := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [signSum]
  | @insert a B ha ih =>
      unfold signSum
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      change ((if σ a then (1 : Int) else -1) + signSum σ B) % 2 = ((B.card : Int) + 1) % 2
      cases σ a <;> omega

-- Coordinate-splitting bijection `(Fin d → Bool) ≃ (↥A → Bool) × (↥Aᶜ → Bool)`.
private def splitBoolArrow {d : Nat} (A : Finset (Fin d)) :
    (Fin d → Bool) ≃ (↥A → Bool) × (↥Aᶜ → Bool) where
  toFun σ := (fun i => σ i.1, fun i => σ i.1)
  invFun p i := if hi : i ∈ A then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv σ := by
    ext i
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    ext i
    · dsimp only
      rw [dite_eq_left i.2]
    · dsimp only
      have hnot : i.1 ∉ A := Finset.mem_compl.mp i.2
      rw [dite_eq_right hnot]

-- Cardinality factorization under coordinate splitting `A` and `Aᶜ`.
private theorem card_filter_split {d : Nat} (A : Finset (Fin d))
    (P₁ : (↥A → Bool) → Prop) (P₂ : (↥Aᶜ → Bool) → Prop)
    [DecidablePred P₁] [DecidablePred P₂]
    [DecidablePred (fun σ : Fin d → Bool => P₁ (fun i => σ i.1) ∧ P₂ (fun i => σ i.1))] :
    (Finset.univ.filter fun σ : Fin d → Bool =>
      P₁ (fun i => σ i.1) ∧ P₂ (fun i => σ i.1)).card =
      (Finset.univ.filter P₁).card * (Finset.univ.filter P₂).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun σ _ => splitBoolArrow A σ)
    (fun σ hσ => by
      have hm := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩⟩)
    (fun σ₁ _ σ₂ _ h => (splitBoolArrow A).injective h)
    (fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      refine ⟨(splitBoolArrow A).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (splitBoolArrow A).apply_symm_apply p⟩
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have h_eq1 : (fun i : ↥A => ((splitBoolArrow A).symm p) i.1) = p.1 :=
        congrArg Prod.fst ((splitBoolArrow A).apply_symm_apply p)
      have h_eq2 : (fun i : ↥Aᶜ => ((splitBoolArrow A).symm p) i.1) = p.2 :=
        congrArg Prod.snd ((splitBoolArrow A).apply_symm_apply p)
      rw [h_eq1, h_eq2]
      exact ⟨h1, h2⟩)

/-- Exact probability factorization `signProb d (fun σ => P σ ∧ Q σ) = signProb d P * signProb d Q`
whenever `P` depends only on `A` and `Q` depends only on `B` with `Disjoint A B`. -/
theorem signProb_and_disjoint {d : Nat} {A B : Finset (Fin d)} (hdisj : Disjoint A B)
    {P Q : (Fin d → Bool) → Prop}
    (hPA : ∀ σ₁ σ₂, (∀ i ∈ A, σ₁ i = σ₂ i) → (P σ₁ ↔ P σ₂))
    (hQB : ∀ σ₁ σ₂, (∀ i ∈ B, σ₁ i = σ₂ i) → (Q σ₁ ↔ Q σ₂)) :
    signProb d (fun σ => P σ ∧ Q σ) = signProb d P * signProb d Q := by
  classical
  let P₁ : (↥A → Bool) → Prop := fun a =>
    P (fun i => if hi : i ∈ A then a ⟨i, hi⟩ else false)
  let P₂ : (↥Aᶜ → Bool) → Prop := fun b =>
    Q (fun i => if hi : i ∈ Aᶜ then b ⟨i, hi⟩ else false)
  have hP_iff : ∀ σ : Fin d → Bool, P σ ↔ P₁ (fun i => σ i.1) := fun σ => by
    refine hPA σ _ fun i hi => ?_
    simp [hi]
  have hQ_iff : ∀ σ : Fin d → Bool, Q σ ↔ P₂ (fun i => σ i.1) := fun σ => by
    refine hQB σ _ fun i hi => ?_
    have hic : i ∈ Aᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hi)
    simp [hic]
  have hPQ_card : (Finset.univ.filter fun σ => P σ ∧ Q σ).card =
      (Finset.univ.filter P₁).card * (Finset.univ.filter P₂).card := by
    have hfilt : (Finset.univ.filter fun σ => P σ ∧ Q σ) =
        Finset.univ.filter fun σ => P₁ (fun i => σ i.1) ∧ P₂ (fun i => σ i.1) := by
      ext σ
      simp [hP_iff σ, hQ_iff σ]
    rw [hfilt]
    exact card_filter_split A P₁ P₂
  have hP_card : (Finset.univ.filter P).card =
      (Finset.univ.filter P₁).card * 2 ^ Aᶜ.card := by
    have hfilt : (Finset.univ.filter P) =
        Finset.univ.filter fun σ =>
          P₁ (fun i => σ i.1) ∧ (fun _ : ↥Aᶜ → Bool => True) (fun i => σ i.1) := by
      ext σ
      simp [hP_iff σ]
    rw [hfilt, card_filter_split A P₁ (fun _ => True)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
  have hQ_card : (Finset.univ.filter Q).card =
      2 ^ A.card * (Finset.univ.filter P₂).card := by
    have hfilt : (Finset.univ.filter Q) =
        Finset.univ.filter fun σ =>
          (fun _ : ↥A → Bool => True) (fun i => σ i.1) ∧ P₂ (fun i => σ i.1) := by
      ext σ
      simp [hQ_iff σ]
    rw [hfilt, card_filter_split A (fun _ => True) P₂]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
  have hsum_card : A.card + Aᶜ.card = d := by
    have hle : A.card ≤ d := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A
    rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_cancel' hle]
  have hmul : (Finset.univ.filter P).card * (Finset.univ.filter Q).card =
      (Finset.univ.filter fun σ => P σ ∧ Q σ).card * 2 ^ d := by
    rw [hP_card, hQ_card, hPQ_card]
    calc
      ((Finset.univ.filter P₁).card * 2 ^ Aᶜ.card) *
          (2 ^ A.card * (Finset.univ.filter P₂).card)
          = (Finset.univ.filter P₁).card * (Finset.univ.filter P₂).card *
              (2 ^ A.card * 2 ^ Aᶜ.card) := by ring
      _ = (Finset.univ.filter P₁).card * (Finset.univ.filter P₂).card * 2 ^ d := by
          rw [← pow_add, hsum_card]
  have hq : ((Finset.univ.filter P).card : ℚ) * ((Finset.univ.filter Q).card : ℚ) =
      ((Finset.univ.filter fun σ => P σ ∧ Q σ).card : ℚ) * (2 ^ d : ℚ) := by
    exact_mod_cast hmul
  rw [signProb_eq_of_card d _ hPQ_card, signProb_eq_of_card d P hP_card,
    signProb_eq_of_card d Q hQ_card, div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity)]
  have hPQ_q : (↑((Finset.univ.filter P₁).card * (Finset.univ.filter P₂).card) : ℚ) =
      ((Finset.univ.filter fun σ => P σ ∧ Q σ).card : ℚ) := by
    exact_mod_cast hPQ_card.symm
  have hP_q : (↑((Finset.univ.filter P₁).card * 2 ^ Aᶜ.card) : ℚ) =
      ((Finset.univ.filter P).card : ℚ) := by
    exact_mod_cast hP_card.symm
  have hQ_q : (↑(2 ^ A.card * (Finset.univ.filter P₂).card) : ℚ) =
      ((Finset.univ.filter Q).card : ℚ) := by
    exact_mod_cast hQ_card.symm
  rw [hPQ_q, hP_q, hQ_q]
  calc
    ((Finset.univ.filter fun σ => P σ ∧ Q σ).card : ℚ) * ((2 ^ d : ℚ) * (2 ^ d : ℚ))
        = (((Finset.univ.filter fun σ => P σ ∧ Q σ).card : ℚ) * (2 ^ d : ℚ)) * (2 ^ d : ℚ) := by
            ring
    _ = ((Finset.univ.filter P).card : ℚ) * ((Finset.univ.filter Q).card : ℚ) * (2 ^ d : ℚ) := by
            rw [← hq]

/-- Independence across any finset `J : Finset ι` of pairwise disjoint blocks `B : ι → Finset (Fin d)`. -/
theorem signProb_forall_disjoint_eq {ι : Type} [DecidableEq ι] (J : Finset ι) {d : Nat}
    (B : ι → Finset (Fin d)) (hdisj : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (B j) (B j'))
    (E : ι → (Fin d → Bool) → Prop)
    (hloc : ∀ j, ∀ σ₁ σ₂, (∀ i ∈ B j, σ₁ i = σ₂ i) → (E j σ₁ ↔ E j σ₂)) :
    signProb d (fun σ => ∀ j ∈ J, E j σ) = ∏ j ∈ J, signProb d (E j) := by
  classical
  revert hdisj
  induction J using Finset.induction_on with
  | empty =>
      intro _
      have hcard : (Finset.univ.filter fun _ : Fin d → Bool => True).card = 2 ^ d := by
        simp
      have h1 : signProb d (fun σ => ∀ j ∈ (∅ : Finset ι), E j σ) =
          signProb d (fun _ => True) :=
        signProb_congr fun _ => by simp
      rw [h1, signProb_eq_of_card d _ hcard, Finset.prod_empty]
      push_cast
      exact div_self (by positivity)
  | @insert j₀ J hj₀ ih =>
      intro hdisj
      have hiff : ∀ σ, (∀ j ∈ insert j₀ J, E j σ) ↔ (E j₀ σ ∧ ∀ j ∈ J, E j σ) := fun σ =>
        Finset.forall_mem_insert j₀ J (fun j => E j σ)
      have hmono : signProb d (fun σ => ∀ j ∈ insert j₀ J, E j σ) =
          signProb d (fun σ => E j₀ σ ∧ ∀ j ∈ J, E j σ) :=
        signProb_congr hiff
      have hdisj_union : Disjoint (B j₀) (J.biUnion B) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj j₀ (Finset.mem_insert_self j₀ J) j (Finset.mem_insert_of_mem hj)
          (fun heq => hj₀ (heq ▸ hj))
      have hloc_rest : ∀ σ₁ σ₂, (∀ i ∈ J.biUnion B, σ₁ i = σ₂ i) →
          ((∀ j ∈ J, E j σ₁) ↔ (∀ j ∈ J, E j σ₂)) := fun σ₁ σ₂ hag => by
        refine forall₂_congr fun j hj => hloc j σ₁ σ₂ fun i hi => ?_
        exact hag i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
      rw [hmono, signProb_and_disjoint hdisj_union (hloc j₀) hloc_rest,
        Finset.prod_insert hj₀]
      congr 1
      exact ih fun j hj j' hj' hne =>
        hdisj j (Finset.mem_insert_of_mem hj) j' (Finset.mem_insert_of_mem hj') hne

/-- Exact single-block zero-sum probability over `{±1}^d`. -/
theorem signProb_signSum_eq_zero {d : Nat} (B : Finset (Fin d)) :
    signProb d (fun σ => signSum σ B = 0) =
      if Even B.card then (Nat.choose B.card (B.card / 2) : ℚ) / (2 ^ B.card : ℚ) else 0 := by
  classical
  by_cases hev : Even B.card
  · rw [ite_eq_left hev]
    rcases hev with ⟨m, hm⟩
    have hm2 : B.card = 2 * m := by omega
    have hdiv2 : B.card / 2 = m := by omega
    rw [hdiv2]
    let P₁ : (↥B → Bool) → Prop := fun a =>
      (Finset.univ.filter fun i : ↥B => a i = true).card = m
    have hsum_a : ∀ a : ↥B → Bool,
        (∑ i : ↥B, if a i then (1 : Int) else (-1 : Int)) =
          2 * ((Finset.univ.filter fun i : ↥B => a i = true).card : Int) - (B.card : Int) := by
      intro a
      let sT := Finset.univ.filter fun i : ↥B => a i = true
      let sF := Finset.univ.filter fun i : ↥B => a i = false
      have hdisj : Disjoint sT sF := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp_all
      have hunion : sT ∪ sF = Finset.univ := by
        ext i
        by_cases h1 : a i = true
        · simp [sT, sF, h1]
        · have hf : a i = false := Bool.eq_false_iff.mpr h1
          simp [sT, sF, hf]
      have hcard_tf : sT.card + sF.card = B.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
      have hsum_split : (∑ i : ↥B, if a i then (1 : Int) else (-1 : Int)) =
          (∑ i ∈ sT, (1 : Int)) + ∑ i ∈ sF, (-1 : Int) := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [(Finset.mem_filter.mp hi).2]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [(Finset.mem_filter.mp hi).2]
      rw [hsum_split, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hsT_eq : (Finset.univ.filter fun i : ↥B => a i = true).card = sT.card := rfl
      rw [hsT_eq]
      omega
    have hiff : ∀ σ : Fin d → Bool, signSum σ B = 0 ↔ P₁ (fun i => σ i.1) := fun σ => by
      have hcoe : signSum σ B = ∑ i : ↥B, if σ i.1 then (1 : Int) else (-1 : Int) := by
        unfold signSum
        exact (Finset.sum_coe_sort B (fun i => if σ i then (1 : Int) else (-1 : Int))).symm
      rw [hcoe, hsum_a (fun i => σ i.1)]
      dsimp only [P₁]
      omega
    have hcard_P₁ : (Finset.univ.filter P₁).card = Nat.choose B.card m := by
      have heq := Finset.card_bij (fun a _ => (boolArrowEquivFinset ↥B a))
        (s := Finset.univ.filter P₁)
        (t := Finset.powersetCard m Finset.univ)
        (fun a ha => by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp ha).2⟩)
        (fun a₁ _ a₂ _ h => (boolArrowEquivFinset ↥B).injective h)
        (fun s hs => by
          rw [Finset.mem_powersetCard] at hs
          refine ⟨(boolArrowEquivFinset ↥B).symm s,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (boolArrowEquivFinset ↥B).apply_symm_apply s⟩
          change (boolArrowEquivFinset ↥B ((boolArrowEquivFinset ↥B).symm s)).card = m
          rw [(boolArrowEquivFinset ↥B).apply_symm_apply s]
          exact hs.2)
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    have hcard_ev : (Finset.univ.filter fun σ : Fin d → Bool => signSum σ B = 0).card =
        Nat.choose B.card m * 2 ^ Bᶜ.card := by
      have hfilt : (Finset.univ.filter fun σ : Fin d → Bool => signSum σ B = 0) =
          Finset.univ.filter fun σ =>
            P₁ (fun i => σ i.1) ∧ (fun _ : ↥Bᶜ → Bool => True) (fun i => σ i.1) := by
        ext σ
        simp [hiff σ]
      rw [hfilt, card_filter_split B P₁ (fun _ => True), hcard_P₁]
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe]
    have hsum_card : B.card + Bᶜ.card = d := by
      have hle : B.card ≤ d := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ B
      rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_cancel' hle]
    rw [signProb_eq_of_card d _ hcard_ev]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      (Nat.choose B.card m : ℚ) * (2 ^ Bᶜ.card : ℚ) * (2 ^ B.card : ℚ)
          = (Nat.choose B.card m : ℚ) * ((2 ^ B.card : ℚ) * (2 ^ Bᶜ.card : ℚ)) := by ring
      _ = (Nat.choose B.card m : ℚ) * (2 ^ d : ℚ) := by
          norm_cast
          rw [← pow_add, hsum_card]
  · rw [ite_eq_right hev]
    have hodd : B.card % 2 = 1 := Nat.not_even_iff.mp hev
    have hne : ∀ σ : Fin d → Bool, signSum σ B ≠ 0 := fun σ h0 => by
      have hm := signSum_mod_two σ B
      rw [h0] at hm
      omega
    exact signProb_eq_zero_of_empty hne

/-- Central binomial concentration bound on a single block:
if `1 ≤ T`, `1 ≤ B.card`, and `T / 2 ≤ B.card`, then
`(signProb d (fun σ => signSum σ B = 0)) ^ 2 ≤ 4 / (3 * T : ℚ)`. -/
theorem signProb_signSum_sq_le {d T : Nat} (hT : 1 ≤ T) {B : Finset (Fin d)}
    (hB1 : 1 ≤ B.card) (hB2 : T / 2 ≤ B.card) :
    (signProb d (fun σ => signSum σ B = 0)) ^ 2 ≤ 4 / (3 * T : ℚ) := by
  rw [signProb_signSum_eq_zero]
  by_cases hev : Even B.card
  · rw [ite_eq_left hev]
    rcases hev with ⟨m, hm⟩
    have hm2 : B.card = 2 * m := by omega
    have hm_pos : 1 ≤ m := by omega
    have hdiv2 : B.card / 2 = m := by omega
    rw [hdiv2, hm2]
    have h16 : (2 : ℚ) ^ (2 * m) = (4 ^ m : ℚ) := by
      rw [pow_mul]
      norm_num
    rw [div_pow, h16, show ((4 ^ m : ℚ) ^ 2) = (16 ^ m : ℚ) by
      rw [← pow_mul]
      norm_cast
      rw [show (16 : Nat) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm]]
    have hcb : ((Nat.choose (2 * m) m : ℚ) ^ 2) * (3 * m + 1 : ℚ) ≤ (16 ^ m : ℚ) := by
      exact_mod_cast central_binom_sq_mul_le m
    have hstep1 : ((Nat.choose (2 * m) m : ℚ) ^ 2) / (16 ^ m : ℚ) ≤ 1 / (3 * m + 1 : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hcb
    have hnat_ineq : 3 * T ≤ 4 * (3 * m + 1) := by omega
    have hstep2 : 1 / (3 * m + 1 : ℚ) ≤ 4 / (3 * T : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hnat_ineq
    exact le_trans hstep1 hstep2
  · rw [ite_eq_right hev]
    positivity

/-- Self-contained `Finset` Cauchy–Schwarz inequality `(∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2`
over `ℚ`. -/
theorem sq_sum_le_card_mul_sum_sq_rat {α : Type} (s : Finset α) (f : α → ℚ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℚ) * ∑ x ∈ s, f x ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℚ) * (∑ x ∈ s, f x ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℚ) * f x ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, f y ^ 2 := by
      intro x _
      have hexp : ∀ y ∈ s, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y _ => by
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) * ∑ y ∈ s, f y := by
      have hmul2 : ∀ x ∈ s, 2 * f x * ∑ y ∈ s, f y = (2 * ∑ y ∈ s, f y) * f x := fun x _ => by
        ring
      rw [Finset.sum_congr rfl hmul2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hmid, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-! ## Section 3: Greedy Clubbing and Unconditional `Claim 11` Concentration Over `ℚ` -/

-- First pass of greedy clubbing: pairs up consecutive blocks of size `< T / 2`, maintaining at
-- most one pending small block of size `< T / 2`.
private def clubSmallPairs {d : Nat} (T : Nat) :
    List (Finset (Fin d)) → List (Finset (Fin d)) → Option (Finset (Fin d)) →
      List (Finset (Fin d)) × Option (Finset (Fin d))
  | [], acc, pending => (acc.reverse, pending)
  | A :: rest, acc, pending =>
      if T / 2 ≤ A.card then
        clubSmallPairs T rest (A :: acc) pending
      else
        match pending with
        | none => clubSmallPairs T rest acc (some A)
        | some B =>
            let U := B ∪ A
            if T / 2 ≤ U.card then
              clubSmallPairs T rest (U :: acc) none
            else
              clubSmallPairs T rest acc (some U)

-- Second pass of greedy clubbing: merges any leftover `< T / 2` block into the first emitted block.
private def finalizeClub {d : Nat} (acc : List (Finset (Fin d))) :
    Option (Finset (Fin d)) → List (Finset (Fin d))
  | none => acc
  | some P =>
      match acc with
      | [] => [P]
      | X :: rest => (X ∪ P) :: rest

/-- Greedy block clubbing of a partition `ps` of `S` targeting block sizes in
`[T / 2, max 1 ((3 * T) / 2)]`. -/
def clubPartition {d : Nat} (ps : List (Finset (Fin d))) (T : Nat) : List (Finset (Fin d)) :=
  let res := clubSmallPairs T ps [] none
  finalizeClub res.1 res.2

-- Membership in `foldr (· ∪ ·) ∅`.
private theorem mem_foldr_union_iff {α : Type} [DecidableEq α] (l : List (Finset α)) (x : α) :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ l, x ∈ B := by
  induction l with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hy | ⟨B, hB, hx⟩)
        · exact ⟨y, Or.inl rfl, hy⟩
        · exact ⟨B, Or.inr hB, hx⟩
      · rintro ⟨B, rfl | hB, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨B, hB, hx⟩

-- Total cardinality of a pairwise disjoint list of finsets equals the sum of element counts.
private theorem card_foldr_union_eq_sum_card {α : Type} [DecidableEq α] :
    ∀ (l : List (Finset α)), l.Pairwise Disjoint →
      (l.foldr (· ∪ ·) ∅).card = (l.map Finset.card).sum
  | [], _ => by simp
  | B :: rest, hpw => by
      have hp := List.pairwise_cons.mp hpw
      have hdisj : Disjoint B (rest.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro x hx hx_rest
        obtain ⟨C, hC, hxC⟩ := (mem_foldr_union_iff rest x).mp hx_rest
        exact Finset.disjoint_left.mp (hp.1 C hC) hx hxC
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint hdisj, card_foldr_union_eq_sum_card rest hp.2]

-- Unfold `Pairwise Disjoint` across `(X ∪ P) :: rest`.
private theorem pairwise_disjoint_union_cons {d : Nat} {X P : Finset (Fin d)}
    {rest : List (Finset (Fin d))}
    (h1 : (X :: rest).Pairwise Disjoint)
    (h2 : Disjoint P X ∧ ∀ Y ∈ rest, Disjoint P Y) :
    ((X ∪ P) :: rest).Pairwise Disjoint := by
  have hp := List.pairwise_cons.mp h1
  refine List.pairwise_cons.mpr ⟨fun Y hY => ?_, hp.2⟩
  exact Finset.disjoint_union_left.mpr ⟨hp.1 Y hY, h2.2 Y hY⟩

-- Symmetry of `Pairwise Disjoint` under `xs ++ A :: ys` from `A :: (xs ++ ys)`.
private theorem pairwise_disjoint_cons_swap {d : Nat} (A : Finset (Fin d))
    (xs ys : List (Finset (Fin d))) (h : (A :: (xs ++ ys)).Pairwise Disjoint) :
    (xs ++ A :: ys).Pairwise Disjoint := by
  have hp := List.pairwise_cons.mp h
  have hp_xy := List.pairwise_append.mp hp.2
  refine List.pairwise_append.mpr ⟨hp_xy.1, List.pairwise_cons.mpr ⟨fun y hy => ?_, hp_xy.2.1⟩,
    fun x hx y hy => ?_⟩
  · exact hp.1 y (List.mem_append.mpr (Or.inr hy))
  · rcases List.mem_cons.mp hy with rfl | hy'
    · exact (hp.1 x (List.mem_append.mpr (Or.inl hx))).symm
    · exact hp_xy.2.2 x hx y hy'

-- Merging the front block `A` with the trailing pending block `B` preserves `Pairwise Disjoint`.
private theorem pairwise_disjoint_merge_end {d : Nat} (A B : Finset (Fin d))
    (xs : List (Finset (Fin d))) (h : (A :: (xs ++ [B])).Pairwise Disjoint) :
    Disjoint A B ∧ (xs ++ [B ∪ A]).Pairwise Disjoint := by
  have hp := List.pairwise_cons.mp h
  have hp_x := List.pairwise_append.mp hp.2
  have hAB : Disjoint A B := hp.1 B (by simp)
  refine ⟨hAB, List.pairwise_append.mpr ⟨hp_x.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩⟩
  simp only [List.mem_singleton] at hy
  subst hy
  exact Finset.disjoint_union_right.mpr
    ⟨hp_x.2.2 x hx B List.mem_cons_self, (hp.1 x (List.mem_append.mpr (Or.inl hx))).symm⟩

-- Moving a trailing singleton `[U]` across `xs ++ acc` to `xs ++ U :: acc`.
private theorem pairwise_disjoint_end_to_mid {d : Nat} (U : Finset (Fin d))
    (xs acc : List (Finset (Fin d))) (h : ((xs ++ acc) ++ [U]).Pairwise Disjoint) :
    (xs ++ U :: acc).Pairwise Disjoint := by
  have hp := List.pairwise_append.mp h
  have hp_xa := List.pairwise_append.mp hp.1
  refine List.pairwise_append.mpr ⟨hp_xa.1, List.pairwise_cons.mpr ⟨fun a ha => ?_, hp_xa.2.1⟩,
    fun x hx y hy => ?_⟩
  · exact (hp.2.2 a (List.mem_append.mpr (Or.inr ha)) U List.mem_cons_self).symm
  · rcases List.mem_cons.mp hy with hyU | hy'
    · rw [hyU]
      exact hp.2.2 x (List.mem_append.mpr (Or.inl hx)) U List.mem_cons_self
    · exact hp_xa.2.2 x hx y hy'

-- Inductive invariant maintained by `clubSmallPairs`.
private theorem clubSmallPairs_spec {d : Nat} (T : Nat) :
    ∀ (ps acc : List (Finset (Fin d))) (pending : Option (Finset (Fin d))),
      (∀ A ∈ ps, A.Nonempty ∧ A.card ≤ max 1 T) →
      (∀ X ∈ acc, 1 ≤ X.card ∧ T / 2 ≤ X.card ∧ X.card ≤ max 1 T) →
      (∀ P ∈ pending, P.Nonempty ∧ P.card < T / 2) →
      (ps ++ acc ++ pending.toList).Pairwise Disjoint →
      let out := clubSmallPairs T ps acc pending
      (∀ X ∈ out.1, 1 ≤ X.card ∧ T / 2 ≤ X.card ∧ X.card ≤ max 1 T) ∧
      (∀ P ∈ out.2, P.Nonempty ∧ P.card < T / 2) ∧
      (out.1 ++ out.2.toList).Pairwise Disjoint ∧
      (out.1 ++ out.2.toList).foldr (· ∪ ·) ∅ =
        (ps ++ acc ++ pending.toList).foldr (· ∪ ·) ∅ ∧
      (∀ σ : Fin d → Bool,
        (out.1.map fun B => (signSum σ B).natAbs).sum +
          (out.2.toList.map fun B => (signSum σ B).natAbs).sum ≤
        (ps.map fun A => (signSum σ A).natAbs).sum +
          (acc.map fun X => (signSum σ X).natAbs).sum +
          (pending.toList.map fun P => (signSum σ P).natAbs).sum) := by
  intro ps
  induction ps with
  | nil =>
      intro acc pending _ hacc hpend hpw
      simp only [clubSmallPairs]
      have hpw_rev : (acc.reverse ++ pending.toList).Pairwise Disjoint := by
        rw [List.pairwise_append] at hpw ⊢
        refine ⟨List.pairwise_reverse.mpr ?_, hpw.2.1, fun x hx y hy =>
          hpw.2.2 x (List.mem_reverse.mp hx) y hy⟩
        exact List.Pairwise.imp (fun h => h.symm) hpw.1
      have hfold : (acc.reverse ++ pending.toList).foldr (· ∪ ·) ∅ =
          (acc ++ pending.toList).foldr (· ∪ ·) ∅ := by
        ext x
        rw [mem_foldr_union_iff, mem_foldr_union_iff]
        simp
      have hsum : ∀ σ : Fin d → Bool,
          (acc.reverse.map fun B => (signSum σ B).natAbs).sum =
            (acc.map fun X => (signSum σ X).natAbs).sum := fun σ => by
        rw [List.map_reverse, List.sum_reverse]
      exact ⟨fun X hX => hacc X (List.mem_reverse.mp hX), hpend, hpw_rev, hfold, fun σ => by
        rw [hsum σ]
        simp⟩
  | cons A rest ih =>
      intro acc pending hps hacc hpend hpw
      have hA := hps A List.mem_cons_self
      have hrest : ∀ X ∈ rest, X.Nonempty ∧ X.card ≤ max 1 T := fun X hX =>
        hps X (List.mem_cons_of_mem A hX)
      simp only [clubSmallPairs]
      by_cases hbig : T / 2 ≤ A.card
      · rw [ite_eq_left hbig]
        have hpw' : (rest ++ (A :: acc) ++ pending.toList).Pairwise Disjoint := by
          simpa [List.append_assoc] using
            pairwise_disjoint_cons_swap A rest (acc ++ pending.toList)
              (by simpa [List.append_assoc] using hpw)
        have hih := ih (A :: acc) pending hrest (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact ⟨Finset.card_pos.mpr hA.1, hbig, hA.2⟩
          · exact hacc X hX') hpend hpw'
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, fun σ => ?_⟩
        · rw [hih.2.2.2.1]
          ext x
          rw [mem_foldr_union_iff, mem_foldr_union_iff]
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro ⟨C, hC, hxC⟩
            rcases hC with (hCr | hCA | hCa) | hCp
            · exact ⟨C, Or.inl (Or.inl (Or.inr hCr)), hxC⟩
            · rw [hCA] at hxC
              exact ⟨A, Or.inl (Or.inl (Or.inl rfl)), hxC⟩
            · exact ⟨C, Or.inl (Or.inr hCa), hxC⟩
            · exact ⟨C, Or.inr hCp, hxC⟩
          · rintro ⟨C, hC, hxC⟩
            rcases hC with ((hCA | hCr) | hCa) | hCp
            · rw [hCA] at hxC
              exact ⟨A, Or.inl (Or.inr (Or.inl rfl)), hxC⟩
            · exact ⟨C, Or.inl (Or.inl hCr), hxC⟩
            · exact ⟨C, Or.inl (Or.inr (Or.inr hCa)), hxC⟩
            · exact ⟨C, Or.inr hCp, hxC⟩
        · have h5 := hih.2.2.2.2 σ
          simp only [List.map_cons, List.sum_cons] at h5 ⊢
          omega
      · rw [ite_eq_right hbig]
        cases pending with
        | none =>
            simp only [Option.toList_none, List.append_nil] at hpw ⊢
            have hpw' : (rest ++ acc ++ [A]).Pairwise Disjoint := by
              simpa [List.append_assoc] using
                pairwise_disjoint_cons_swap A (rest ++ acc) [] (by simpa [List.append_assoc] using hpw)
            have hih := ih acc (some A) hrest hacc (fun P hP => by
              simp only [Option.mem_def, Option.some.injEq] at hP
              subst hP
              exact ⟨hA.1, by omega⟩) hpw'
            refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, fun σ => ?_⟩
            · rw [hih.2.2.2.1]
              ext x
              rw [mem_foldr_union_iff, mem_foldr_union_iff]
              constructor
              · rintro ⟨C, hC, hxC⟩
                refine ⟨C, ?_, hxC⟩
                simp only [List.mem_append, List.mem_cons, Option.toList_some, List.not_mem_nil,
                  or_false] at hC ⊢
                tauto
              · rintro ⟨C, hC, hxC⟩
                refine ⟨C, ?_, hxC⟩
                simp only [List.mem_append, List.mem_cons, Option.toList_some, List.not_mem_nil,
                  or_false] at hC ⊢
                tauto
            · have h5 := hih.2.2.2.2 σ
              simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, add_zero] at h5
              simp only [List.map_cons, List.sum_cons]
              omega
        | some B =>
            simp only [Option.toList_some] at hpw ⊢
            have hB := hpend B rfl
            obtain ⟨hAB, hpw_merge⟩ :=
              pairwise_disjoint_merge_end A B (rest ++ acc) (by simpa [List.append_assoc] using hpw)
            have hU_card : (B ∪ A).card = B.card + A.card :=
              Finset.card_union_of_disjoint hAB.symm
            have hU_le_T : (B ∪ A).card ≤ max 1 T := by omega
            have hU_ne : (B ∪ A).Nonempty := hB.1.mono Finset.subset_union_left
            by_cases hU : T / 2 ≤ (B ∪ A).card
            · rw [ite_eq_left hU]
              have hpw' : (rest ++ ((B ∪ A) :: acc) ++ []).Pairwise Disjoint := by
                simp only [List.append_nil]
                exact pairwise_disjoint_end_to_mid (B ∪ A) rest acc hpw_merge
              have hih := ih ((B ∪ A) :: acc) none hrest (fun X hX => by
                rcases List.mem_cons.mp hX with rfl | hX'
                · exact ⟨Finset.card_pos.mpr hU_ne, hU, hU_le_T⟩
                · exact hacc X hX') (fun _ hm => nomatch hm) hpw'
              refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, fun σ => ?_⟩
              · rw [hih.2.2.2.1]
                ext x
                rw [mem_foldr_union_iff, mem_foldr_union_iff]
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  Option.toList_none]
                constructor
                · rintro ⟨C, hC, hxC⟩
                  rcases hC with hCr | rfl | hCa
                  · exact ⟨C, Or.inl (Or.inl (Or.inr hCr)), hxC⟩
                  · rcases Finset.mem_union.mp hxC with hxB | hxA
                    · exact ⟨B, Or.inr rfl, hxB⟩
                    · exact ⟨A, Or.inl (Or.inl (Or.inl rfl)), hxA⟩
                  · exact ⟨C, Or.inl (Or.inr hCa), hxC⟩
                · rintro ⟨C, (hCr | hCa) | hCB, hxC⟩
                  · rcases hCr with hCA | hCr'
                    · rw [hCA] at hxC
                      exact ⟨B ∪ A, Or.inr (Or.inl rfl), Finset.mem_union_right _ hxC⟩
                    · exact ⟨C, Or.inl hCr', hxC⟩
                  · exact ⟨C, Or.inr (Or.inr hCa), hxC⟩
                  · rw [hCB] at hxC
                    exact ⟨B ∪ A, Or.inr (Or.inl rfl), Finset.mem_union_left _ hxC⟩
              · have h5 := hih.2.2.2.2 σ
                have htri := signSum_natAbs_union_le σ hAB.symm
                simp only [Option.toList_none, List.map_nil, List.sum_nil, List.map_cons,
                  List.sum_cons, add_zero] at h5
                simp only [List.map_cons, List.sum_cons]
                omega
            · rw [ite_eq_right hU]
              have hih := ih acc (some (B ∪ A)) hrest hacc (fun P hP => by
                simp only [Option.mem_def, Option.some.injEq] at hP
                subst hP
                exact ⟨hU_ne, by omega⟩) (by simpa [List.append_assoc] using hpw_merge)
              refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, fun σ => ?_⟩
              · rw [hih.2.2.2.1]
                ext x
                rw [mem_foldr_union_iff, mem_foldr_union_iff]
                simp only [List.mem_append, List.mem_cons, Option.toList_some, List.not_mem_nil,
                  or_false]
                constructor
                · rintro ⟨C, (hCr | hCa) | hCBA, hxC⟩
                  · exact ⟨C, Or.inl (Or.inl (Or.inr hCr)), hxC⟩
                  · exact ⟨C, Or.inl (Or.inr hCa), hxC⟩
                  · rw [hCBA] at hxC
                    rcases Finset.mem_union.mp hxC with hxB | hxA
                    · exact ⟨B, Or.inr rfl, hxB⟩
                    · exact ⟨A, Or.inl (Or.inl (Or.inl rfl)), hxA⟩
                · rintro ⟨C, (hCr | hCa) | hCB, hxC⟩
                  · rcases hCr with hCA | hCr'
                    · rw [hCA] at hxC
                      exact ⟨B ∪ A, Or.inr rfl, Finset.mem_union_right _ hxC⟩
                    · exact ⟨C, Or.inl (Or.inl hCr'), hxC⟩
                  · exact ⟨C, Or.inl (Or.inr hCa), hxC⟩
                  · rw [hCB] at hxC
                    exact ⟨B ∪ A, Or.inr rfl, Finset.mem_union_left _ hxC⟩
              · have h5 := hih.2.2.2.2 σ
                have htri := signSum_natAbs_union_le σ hAB.symm
                simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, add_zero] at h5
                simp only [List.map_cons, List.sum_cons]
                omega

/-- Complete greedy clubbing specification (`clubPartition_spec`):
given pairwise disjoint nonempty blocks `ps` covering `S` (`T / 2 ≤ S.card`, each part `≤ max 1 T`),
`clubPartition ps T` is pairwise disjoint, covers `S`, has every block in `[T / 2, max 1 ((3 * T) / 2)]`
(with `1 ≤ B.card`), decreases `∑ |signSum σ B|` pointwise for every `σ`, and satisfies
`S.card ≤ (clubPartition ps T).length * max 1 ((3 * T) / 2)`. -/
theorem clubPartition_spec {d : Nat} (ps : List (Finset (Fin d))) (T : Nat)
    (hps : ∀ A ∈ ps, A.Nonempty ∧ A.card ≤ max 1 T)
    (hdisj : ps.Pairwise Disjoint)
    (hS : T / 2 ≤ (ps.foldr (· ∪ ·) ∅).card) :
    let out := clubPartition ps T
    (∀ B ∈ out, 1 ≤ B.card ∧ T / 2 ≤ B.card ∧ B.card ≤ max 1 ((3 * T) / 2)) ∧
    out.Pairwise Disjoint ∧
    out.foldr (· ∪ ·) ∅ = ps.foldr (· ∪ ·) ∅ ∧
    (ps.foldr (· ∪ ·) ∅).card ≤ out.length * max 1 ((3 * T) / 2) ∧
    (∀ σ : Fin d → Bool,
      (out.map fun B => (signSum σ B).natAbs).sum ≤
        (ps.map fun A => (signSum σ A).natAbs).sum) := by
  have hsp := clubSmallPairs_spec T ps [] none hps (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    (by simpa using hdisj)
  set res := clubSmallPairs T ps [] none
  have hmax_le : max 1 T ≤ max 1 ((3 * T) / 2) := max_le_max_left 1 (by omega)
  have hspec_base :
      (∀ B ∈ clubPartition ps T, 1 ≤ B.card ∧ T / 2 ≤ B.card ∧ B.card ≤ max 1 ((3 * T) / 2)) ∧
      (clubPartition ps T).Pairwise Disjoint ∧
      (clubPartition ps T).foldr (· ∪ ·) ∅ = ps.foldr (· ∪ ·) ∅ ∧
      (∀ σ : Fin d → Bool,
        ((clubPartition ps T).map fun B => (signSum σ B).natAbs).sum ≤
          (ps.map fun A => (signSum σ A).natAbs).sum) := by
    unfold clubPartition
    dsimp only
    change (∀ B ∈ finalizeClub res.1 res.2,
        1 ≤ B.card ∧ T / 2 ≤ B.card ∧ B.card ≤ max 1 ((3 * T) / 2)) ∧
      (finalizeClub res.1 res.2).Pairwise Disjoint ∧
      (finalizeClub res.1 res.2).foldr (· ∪ ·) ∅ = ps.foldr (· ∪ ·) ∅ ∧
      (∀ σ : Fin d → Bool,
        ((finalizeClub res.1 res.2).map fun B => (signSum σ B).natAbs).sum ≤
          (ps.map fun A => (signSum σ A).natAbs).sum)
    cases hres2 : res.2 with
    | none =>
        simp only [hres2, finalizeClub, Option.toList_none, List.append_nil, List.map_nil,
          List.sum_nil, add_zero] at hsp ⊢
        refine ⟨fun B hB => ?_, hsp.2.2.1, by simpa using hsp.2.2.2.1, fun σ => by
          simpa using hsp.2.2.2.2 σ⟩
        have hB' := hsp.1 B hB
        exact ⟨hB'.1, hB'.2.1, Nat.le_trans hB'.2.2 hmax_le⟩
    | some P =>
        simp only [hres2, finalizeClub, Option.toList_some, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero] at hsp ⊢
        have hP := hsp.2.1 P rfl
        have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hP.1
        have hT4 : 4 ≤ T := by omega
        cases hres1 : res.1 with
        | nil =>
            exfalso
            have hfold := hsp.2.2.2.1
            simp only [hres1, List.nil_append, List.foldr_cons, List.foldr_nil, Finset.union_empty,
              Option.toList_none, List.append_nil] at hfold
            rw [← hfold] at hS
            omega
        | cons X rest =>
            have hpw_xr : (X :: rest ++ [P]).Pairwise Disjoint := by simpa [hres1] using hsp.2.2.1
            have hp_app := List.pairwise_append.mp hpw_xr
            have hPX : Disjoint P X := (hp_app.2.2 X List.mem_cons_self P List.mem_cons_self).symm
            have hPrest : ∀ Y ∈ rest, Disjoint P Y := fun Y hY =>
              (hp_app.2.2 Y (List.mem_cons_of_mem X hY) P List.mem_cons_self).symm
            have hX := hsp.1 X (by simp [hres1])
            have hXP_card : (X ∪ P).card = X.card + P.card :=
              Finset.card_union_of_disjoint hPX.symm
            refine ⟨fun B hB => ?_, pairwise_disjoint_union_cons hp_app.1 ⟨hPX, hPrest⟩, ?_, fun σ => ?_⟩
            · rcases List.mem_cons.mp hB with rfl | hB'
              · exact ⟨by omega, by omega, by omega⟩
              · have hB0 := hsp.1 B (by simp [hres1, hB'])
                exact ⟨hB0.1, hB0.2.1, Nat.le_trans hB0.2.2 hmax_le⟩
            · have hfold := hsp.2.2.2.1
              rw [hres1] at hfold
              simp only [Option.toList_none, List.append_nil] at hfold
              rw [← hfold]
              ext x
              rw [mem_foldr_union_iff, mem_foldr_union_iff]
              simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨C, hC, hxC⟩
                rcases hC with hCXP | hC
                · rw [hCXP] at hxC
                  rcases Finset.mem_union.mp hxC with hxX | hxP
                  · exact ⟨X, Or.inl (Or.inl rfl), hxX⟩
                  · exact ⟨P, Or.inr rfl, hxP⟩
                · exact ⟨C, Or.inl (Or.inr hC), hxC⟩
              · rintro ⟨C, (hCX | hC) | hCP, hxC⟩
                · rw [hCX] at hxC
                  exact ⟨X ∪ P, Or.inl rfl, Finset.mem_union_left _ hxC⟩
                · exact ⟨C, Or.inr hC, hxC⟩
                · rw [hCP] at hxC
                  exact ⟨X ∪ P, Or.inl rfl, Finset.mem_union_right _ hxC⟩
            · have htri := signSum_natAbs_union_le σ hPX.symm
              have h5 := hsp.2.2.2.2 σ
              rw [hres1] at h5
              simp only [Option.toList_none, List.map_nil, List.sum_nil, add_zero,
                List.map_cons, List.sum_cons] at h5 ⊢
              omega
  refine ⟨hspec_base.1, hspec_base.2.1, hspec_base.2.2.1, ?_, hspec_base.2.2.2⟩
  rw [← hspec_base.2.2.1, card_foldr_union_eq_sum_card _ hspec_base.2.1]
  have hsum_ub : ∀ (l : List (Finset (Fin d))) (M : Nat), (∀ B ∈ l, B.card ≤ M) →
      (l.map Finset.card).sum ≤ l.length * M := by
    intro l M hl
    induction l with
    | nil => simp
    | cons B l ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl B List.mem_cons_self
        have h2 := ihl fun X hX => hl X (List.mem_cons_of_mem B hX)
        nlinarith
  exact hsum_ub (clubPartition ps T) (max 1 ((3 * T) / 2)) fun B hB => (hspec_base.1 B hB).2.2

/-- Threshold transfer for `Lemma 10` Type-1 children: when
`T = rootCeil (d' ^ Δ) (Δ + 1) ≤ d₁` (`1 ≤ Δ`), both `r = rootFloor d' (Δ + 1)` and
`r₁ = rootFloor d₁ Δ` satisfy `r ≤ r₁` and `d' ^ (r * Δ) ≤ d₁ ^ (r₁ * (Δ + 1))`. -/
theorem lemma10_type1_threshold_transfer {d' d₁ Δ : Nat} (hΔ : 1 ≤ Δ)
    (hT : rootCeil (d' ^ Δ) (Δ + 1) ≤ d₁) :
    rootFloor d' (Δ + 1) ≤ rootFloor d₁ Δ ∧
      d' ^ (rootFloor d' (Δ + 1) * Δ) ≤ d₁ ^ (rootFloor d₁ Δ * (Δ + 1)) := by
  set r := rootFloor d' (Δ + 1)
  set r₁ := rootFloor d₁ Δ
  set T := rootCeil (d' ^ Δ) (Δ + 1)
  have hr_pow : r ^ (Δ + 1) ≤ d' := rootFloor_pow_le (by omega)
  have hT_pow : d' ^ Δ ≤ T ^ (Δ + 1) := le_pow_rootCeil (by omega)
  have hTd₁ : T ^ (Δ + 1) ≤ d₁ ^ (Δ + 1) := Nat.pow_le_pow_left hT (Δ + 1)
  have hr_r₁ : r ≤ r₁ := by
    refine (le_rootFloor_iff hΔ).mpr ?_
    have hpow : (r ^ Δ) ^ (Δ + 1) ≤ d₁ ^ (Δ + 1) := by
      calc
        (r ^ Δ) ^ (Δ + 1) = (r ^ (Δ + 1)) ^ Δ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ d' ^ Δ := Nat.pow_le_pow_left hr_pow Δ
        _ ≤ T ^ (Δ + 1) := hT_pow
        _ ≤ d₁ ^ (Δ + 1) := hTd₁
    exact (Nat.pow_le_pow_iff_left (by omega : Δ + 1 ≠ 0)).mp hpow
  refine ⟨hr_r₁, ?_⟩
  rcases eq_or_ne d₁ 0 with rfl | hd₁_ne
  · have hT0 : T = 0 := by omega
    have hd'0 : d' ^ Δ = 0 := by
      have : d' ^ Δ ≤ 0 := by
        calc
          d' ^ Δ ≤ T ^ (Δ + 1) := hT_pow
          _ = 0 ^ (Δ + 1) := by rw [hT0]
          _ = 0 := Nat.zero_pow (by omega)
      omega
    have hd'_eq : d' = 0 := (Nat.pow_eq_zero.mp hd'0).1
    have hr0 : r = 0 := by
      have hpow0 : r ^ (Δ + 1) = 0 := by
        have hle0 : r ^ (Δ + 1) ≤ 0 := hd'_eq ▸ hr_pow
        omega
      exact (Nat.pow_eq_zero.mp hpow0).1
    have hr1_0 : r₁ = 0 := by
      have hpow0 : r₁ ^ Δ = 0 := by
        have hle0 : r₁ ^ Δ ≤ 0 := rootFloor_pow_le hΔ
        omega
      exact (Nat.pow_eq_zero.mp hpow0).1
    simp [hd'_eq, hr0, hr1_0]
  · have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero hd₁_ne
    calc
      d' ^ (r * Δ) = (d' ^ Δ) ^ r := by rw [← pow_mul, mul_comm r Δ]
      _ ≤ (T ^ (Δ + 1)) ^ r := Nat.pow_le_pow_left hT_pow r
      _ ≤ (d₁ ^ (Δ + 1)) ^ r := Nat.pow_le_pow_left hTd₁ r
      _ = d₁ ^ (r * (Δ + 1)) := by rw [← pow_mul, mul_comm (Δ + 1) r]
      _ ≤ d₁ ^ (r₁ * (Δ + 1)) := Nat.pow_le_pow_right hd₁_pos (Nat.mul_le_mul_right _ hr_r₁)

-- Structural bounds linking `r = rootFloor d' (Δ + 1)` and `T = rootCeil (d' ^ Δ) (Δ + 1)`.
private theorem club_threshold_bounds {d' Δ : Nat} (hΔ : 1 ≤ Δ) (hd' : 2 ≤ d') :
    let r := rootFloor d' (Δ + 1)
    let T := rootCeil (d' ^ Δ) (Δ + 1)
    2 ≤ T ∧ r ^ Δ ≤ T ∧ r * (T - 1) < d' ∧ d' ≤ T ^ 2 ∧
      (2 ≤ Δ → d' ^ 2 ≤ T ^ 3) := by
  intro r T
  have hd_pos : 1 ≤ d' ^ Δ := Nat.one_le_pow Δ d' (by omega)
  have hd2_pow : 2 ≤ d' ^ Δ := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ d' ^ 1 := Nat.pow_le_pow_left hd' 1
      _ ≤ d' ^ Δ := Nat.pow_le_pow_right (by omega) hΔ
  have hr_pow : r ^ (Δ + 1) ≤ d' := rootFloor_pow_le (by omega)
  have hT_pow : d' ^ Δ ≤ T ^ (Δ + 1) := le_pow_rootCeil (by omega)
  have hT2 : 2 ≤ T := by
    by_contra hlt
    have hT1 : T ≤ 1 := by omega
    have h1 : 2 ≤ 1 := by
      calc
        2 ≤ d' ^ Δ := hd2_pow
        _ ≤ T ^ (Δ + 1) := hT_pow
        _ ≤ 1 ^ (Δ + 1) := Nat.pow_le_pow_left hT1 _
        _ = 1 := one_pow _
    omega
  have hT1 : 1 ≤ T := by omega
  have hr_T : r ^ Δ ≤ T := by
    have hpow : (r ^ Δ) ^ (Δ + 1) ≤ T ^ (Δ + 1) := by
      calc
        (r ^ Δ) ^ (Δ + 1) = (r ^ (Δ + 1)) ^ Δ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ d' ^ Δ := Nat.pow_le_pow_left hr_pow Δ
        _ ≤ T ^ (Δ + 1) := hT_pow
    exact (Nat.pow_le_pow_iff_left (by omega : Δ + 1 ≠ 0)).mp hpow
  have hr_mul : r * (T - 1) < d' := by
    have hlt_T : (T - 1) ^ (Δ + 1) < d' ^ Δ := pred_rootCeil_pow_lt hd_pos (by omega)
    have hpow_lt : (r * (T - 1)) ^ (Δ + 1) < d' ^ (Δ + 1) := by
      calc
        (r * (T - 1)) ^ (Δ + 1) = r ^ (Δ + 1) * (T - 1) ^ (Δ + 1) := mul_pow _ _ _
        _ ≤ d' * (T - 1) ^ (Δ + 1) := Nat.mul_le_mul_right _ hr_pow
        _ < d' * d' ^ Δ := Nat.mul_lt_mul_of_pos_left hlt_T (by omega)
        _ = d' ^ (Δ + 1) := by rw [pow_succ']
    by_contra hle
    exact not_le_of_gt hpow_lt (Nat.pow_le_pow_left (not_lt.mp hle) (Δ + 1))
  have hd_sq : d' ≤ T ^ 2 := by
    have hpow : d' ^ Δ ≤ (T ^ 2) ^ Δ := by
      calc
        d' ^ Δ ≤ T ^ (Δ + 1) := hT_pow
        _ ≤ T ^ (2 * Δ) := Nat.pow_le_pow_right hT1 (by omega)
        _ = (T ^ 2) ^ Δ := by rw [← pow_mul, mul_comm 2 Δ]
    exact (Nat.pow_le_pow_iff_left (by omega : Δ ≠ 0)).mp hpow
  refine ⟨hT2, hr_T, hr_mul, hd_sq, fun hΔ2 => ?_⟩
  have hpow2 : (d' ^ 2) ^ Δ ≤ (T ^ 3) ^ Δ := by
    calc
      (d' ^ 2) ^ Δ = (d' ^ Δ) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (T ^ (Δ + 1)) ^ 2 := Nat.pow_le_pow_left hT_pow 2
      _ = T ^ (2 * (Δ + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ T ^ (3 * Δ) := Nat.pow_le_pow_right hT1 (by omega)
      _ = (T ^ 3) ^ Δ := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by omega : Δ ≠ 0)).mp hpow2

-- Lower-bound factorial estimate `2 ^ (k - 1) ≤ k !`.
private theorem two_pow_pred_le_factorial (k : Nat) : 2 ^ (k - 1) ≤ Nat.factorial k := by
  induction k with
  | zero => simp
  | @succ k ih =>
      rcases k with rfl | k
      · simp
      · rw [Nat.factorial_succ, show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, pow_succ']
        exact Nat.mul_le_mul (by omega) ih

-- Descending factorial bound `k ! * Nat.choose n k ≤ n ^ k`.
private theorem factorial_mul_choose_le_pow (n k : Nat) :
    Nat.factorial k * Nat.choose n k ≤ n ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact Nat.le_trans (Nat.mul_div_le _ _) (Nat.descFactorial_le_pow n k)

-- Pure-`ℕ` upper bound `(k + 1) ^ k ≤ 3 * k ^ k`.
private theorem nat_succ_pow_le_three_mul_pow (k : Nat) : (k + 1) ^ k ≤ 3 * k ^ k := by
  rcases le_or_gt k 1 with hk1 | hk2
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> norm_num
  · have hgeom : ∀ m : Nat, ∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ i = 2 - 2 * (1 / 2 : ℚ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ']
          ring
    have hsum_half : ∑ m ∈ Finset.range (k + 1), (1 / 2 : ℚ) ^ (m - 1) ≤ 3 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_sub, pow_zero, Nat.add_sub_cancel]
      rw [hgeom k]
      have hp0 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ k := by positivity
      linarith
    have hq : ((k : ℚ) + 1) ^ k ≤ 3 * (k : ℚ) ^ k := by
      have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
      calc
        ((k : ℚ) + 1) ^ k = (1 + (k : ℚ)) ^ k := by ring_nf
        _ = ∑ m ∈ Finset.range (k + 1),
              (1 : ℚ) ^ m * (k : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) := by
            rw [add_pow]
        _ ≤ ∑ m ∈ Finset.range (k + 1), (k : ℚ) ^ k * (1 / 2 : ℚ) ^ (m - 1) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [one_pow, one_mul]
            have hfac_nat : 2 ^ (m - 1) * Nat.choose k m ≤ k ^ m :=
              Nat.le_trans (Nat.mul_le_mul_right _ (two_pow_pred_le_factorial m))
                (factorial_mul_choose_le_pow k m)
            have hfac : (2 : ℚ) ^ (m - 1) * (Nat.choose k m : ℚ) ≤ (k : ℚ) ^ m := by
              exact_mod_cast hfac_nat
            have hmul : (k : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * (2 : ℚ) ^ (m - 1) ≤
                (k : ℚ) ^ k := by
              calc
                (k : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * (2 : ℚ) ^ (m - 1)
                    = (k : ℚ) ^ (k - m) * ((2 : ℚ) ^ (m - 1) * (Nat.choose k m : ℚ)) := by ring
                _ ≤ (k : ℚ) ^ (k - m) * (k : ℚ) ^ m :=
                    mul_le_mul_of_nonneg_left hfac (by positivity)
                _ = (k : ℚ) ^ k := by rw [← pow_add, Nat.sub_add_cancel hm_le]
            calc
              (k : ℚ) ^ (k - m) * (Nat.choose k m : ℚ)
                  = ((k : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * (2 : ℚ) ^ (m - 1)) /
                      (2 : ℚ) ^ (m - 1) := by
                      have hpos : (2 : ℚ) ^ (m - 1) ≠ 0 := by positivity
                      field_simp [hpos]
              _ ≤ (k : ℚ) ^ k / (2 : ℚ) ^ (m - 1) :=
                  div_le_div_of_nonneg_right hmul (by positivity)
              _ = (k : ℚ) ^ k * (1 / 2 : ℚ) ^ (m - 1) := by
                  rw [one_div, inv_pow, div_eq_mul_inv]
        _ = (k : ℚ) ^ k * ∑ m ∈ Finset.range (k + 1), (1 / 2 : ℚ) ^ (m - 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (k : ℚ) ^ k * 3 := mul_le_mul_of_nonneg_left hsum_half (by positivity)
        _ = 3 * (k : ℚ) ^ k := by ring
    exact_mod_cast hq

-- Factorial lower bound `(K : ℚ) ^ K ≤ 3 ^ K * (K ! : ℚ)`.
private theorem pow_le_three_pow_mul_factorial (K : Nat) :
    (K : ℚ) ^ K ≤ 3 ^ K * (Nat.factorial K : ℚ) := by
  induction K with
  | zero => norm_num
  | @succ k ih =>
      have hsucc : ((k : ℚ) + 1) ^ k ≤ 3 * (k : ℚ) ^ k := by
        exact_mod_cast nat_succ_pow_le_three_mul_pow k
      rw [Nat.factorial_succ]
      push_cast
      calc
        ((k : ℚ) + 1) ^ (k + 1) = ((k : ℚ) + 1) * ((k : ℚ) + 1) ^ k := by ring
        _ ≤ ((k : ℚ) + 1) * (3 * (k : ℚ) ^ k) :=
            mul_le_mul_of_nonneg_left hsucc (by positivity)
        _ ≤ ((k : ℚ) + 1) * (3 * (3 ^ k * (Nat.factorial k : ℚ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)
        _ = 3 ^ (k + 1) * ((k + 1 : ℚ) * (Nat.factorial k : ℚ)) := by ring

-- Monotonic step showing `x ↦ x ^ (12 * K) * (4 / (3 * T)) ^ (6 * x)` decreases for `6 * K ≤ x`, `5 ≤ T`.
private theorem club_shifted_step {x K T : Nat} (hx : 6 * K ≤ x) (hT5 : 5 ≤ T) :
    (x + 1 : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (x + 1)) ≤
      (x : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * x) := by
  rcases eq_or_ne x 0 with rfl | hx_ne
  · have hK0 : K = 0 := by omega
    subst hK0
    simp only [mul_zero, pow_zero, one_mul, zero_add]
    exact pow_le_one₀ (by positivity) (by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 4 ≤ 3 * T))
  · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx_ne
    have hnat9 : (x + 1) ^ (12 * K) ≤ 9 * x ^ (12 * K) := by
      have hpow2 : (x + 1) ^ (2 * x) ≤ 9 * x ^ (2 * x) := by
        calc
          (x + 1) ^ (2 * x) = ((x + 1) ^ x) ^ 2 := by rw [← pow_mul, mul_comm x 2]
          _ ≤ (3 * x ^ x) ^ 2 := Nat.pow_le_pow_left (nat_succ_pow_le_three_mul_pow x) 2
          _ = 9 * (x ^ x) ^ 2 := by ring
          _ = 9 * x ^ (2 * x) := by rw [← pow_mul, mul_comm x 2]
      have hmul : (x + 1) ^ (12 * K) * x ^ (2 * x - 12 * K) ≤
          (9 * x ^ (12 * K)) * x ^ (2 * x - 12 * K) := by
        calc
          (x + 1) ^ (12 * K) * x ^ (2 * x - 12 * K)
              ≤ (x + 1) ^ (12 * K) * (x + 1) ^ (2 * x - 12 * K) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = (x + 1) ^ (2 * x) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          _ ≤ 9 * x ^ (2 * x) := hpow2
          _ = 9 * (x ^ (12 * K) * x ^ (2 * x - 12 * K)) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          _ = (9 * x ^ (12 * K)) * x ^ (2 * x - 12 * K) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
    have h4_le : 9 * 4 ^ 6 ≤ (3 * T) ^ 6 := by
      have h15 : 9 * 4 ^ 6 ≤ (3 * 5) ^ 6 := by norm_num
      exact Nat.le_trans h15 (Nat.pow_le_pow_left (by omega) 6)
    have hstep_nat : (x + 1) ^ (12 * K) * 4 ^ 6 ≤ x ^ (12 * K) * (3 * T) ^ 6 := by
      calc
        (x + 1) ^ (12 * K) * 4 ^ 6 ≤ (9 * x ^ (12 * K)) * 4 ^ 6 :=
          Nat.mul_le_mul_right _ hnat9
        _ = x ^ (12 * K) * (9 * 4 ^ 6) := by ring
        _ ≤ x ^ (12 * K) * (3 * T) ^ 6 := Nat.mul_le_mul_left _ h4_le
    have hstep_q : (x + 1 : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ 6 ≤ (x : ℚ) ^ (12 * K) := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      exact_mod_cast hstep_nat
    calc
      (x + 1 : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (x + 1))
          = ((x + 1 : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ 6) * (4 / (3 * T : ℚ)) ^ (6 * x) := by
            rw [show 6 * (x + 1) = 6 + 6 * x by ring, pow_add]
            ring
      _ ≤ (x : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * x) :=
          mul_le_mul_of_nonneg_right hstep_q (by positivity)

-- Multi-step monotonic shift down from `ℓ` to `ℓ₀` (`ℓ₀ ≤ ℓ`, `6 * K ≤ ℓ₀`, `5 ≤ T`).
private theorem club_shifted_le {ℓ₀ ℓ K T : Nat} (hℓ : ℓ₀ ≤ ℓ) (hx : 6 * K ≤ ℓ₀) (hT5 : 5 ≤ T) :
    (ℓ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) ≤
      (ℓ₀ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (ℓ₀ - K)) := by
  have hKℓ₀ : K ≤ ℓ₀ := by omega
  have hKℓ : K ≤ ℓ := by omega
  have hshift_raw : ∀ m, ℓ₀ ≤ m →
      (m : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * m) ≤
        (ℓ₀ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * ℓ₀) := by
    intro m hm
    induction m with
    | zero =>
        have h0 : ℓ₀ = 0 := by omega
        subst h0
        simp
    | @succ m ih =>
        rcases eq_or_lt_of_le hm with hmeq | hmlt
        · rw [← hmeq]
        · simpa [Nat.cast_add, Nat.cast_one] using
            le_trans (club_shifted_step (by omega : 6 * K ≤ m) hT5) (ih (by omega))
  have hraw := hshift_raw ℓ hℓ
  have hmul := mul_le_mul_of_nonneg_right hraw (by positivity : 0 ≤ ((3 * T : ℚ) / 4) ^ (6 * K))
  have hsimp : ∀ a : Nat, K ≤ a →
      (a : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * a) * ((3 * T : ℚ) / 4) ^ (6 * K) =
        (a : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (a - K)) := by
    intro a ha
    have hsplit : 6 * a = 6 * (a - K) + 6 * K := by omega
    rw [hsplit, pow_add]
    have h3T0 : (3 * T : ℚ) ≠ 0 := by positivity
    calc
      (a : ℚ) ^ (12 * K) * ((4 / (3 * T : ℚ)) ^ (6 * (a - K)) * (4 / (3 * T : ℚ)) ^ (6 * K)) *
            ((3 * T : ℚ) / 4) ^ (6 * K)
          = (a : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (a - K)) *
              (((4 / (3 * T : ℚ)) * ((3 * T : ℚ) / 4)) ^ (6 * K)) := by
              rw [mul_pow]; ring
      _ = (a : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (a - K)) := by
          have h1 : (4 / (3 * T : ℚ)) * ((3 * T : ℚ) / 4) = 1 := by field_simp [h3T0]
          rw [h1, one_pow, mul_one]
  rwa [hsimp ℓ hKℓ, hsimp ℓ₀ hKℓ₀] at hmul

-- Finset product monotonicity for non-negative rational functions.
private theorem finset_prod_le_of_nonneg {ι : Type} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℚ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

-- Pure-`ℕ` bound for `1 ≤ r ≤ 9` across all `Δ ≥ 1` (`K = 0`, `z = ℓ`).
private theorem claim11_nat_r_lt_10 {d' Δ r T ℓ : Nat} (hΔ : 1 ≤ Δ) (hd' : 2 ≤ d')
    (hr1 : 1 ≤ r) (hr9 : r ≤ 9) (hr_def : r = rootFloor d' (Δ + 1))
    (hT_def : T = rootCeil (d' ^ Δ) (Δ + 1))
    (hℓ_pos : 1 ≤ ℓ) (hℓ_ub : d' ≤ ℓ * ((3 * T) / 2)) :
    4 ^ (6 * ℓ) * d' ^ r ≤ (3 * T) ^ (6 * ℓ) := by
  obtain ⟨hT2_0, hr_T_0, hr_mul_0, hd_sq_0, _⟩ := club_threshold_bounds (d' := d') (Δ := Δ) hΔ hd'
  have hT2 : 2 ≤ T := by rw [hT_def]; exact hT2_0
  have hr_T : r ^ Δ ≤ T := by rw [hr_def, hT_def]; exact hr_T_0
  have hr_mul : r * (T - 1) < d' := by rw [hr_def, hT_def]; exact hr_mul_0
  have hd_sq : d' ≤ T ^ 2 := by rw [hT_def]; exact hd_sq_0
  have hd_le_T2r : d' ^ r ≤ T ^ (2 * r) := by
    calc
      d' ^ r ≤ (T ^ 2) ^ r := Nat.pow_le_pow_left hd_sq r
      _ = T ^ (2 * r) := by rw [← pow_mul]
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · rcases eq_or_ne T 2 with hT_eq | hT_ne2
    · have hd4 : d' ≤ 4 := by rw [hT_eq] at hd_sq; omega
      have hbase : 4 ^ 6 * 4 ≤ (3 * 2) ^ 6 := by norm_num
      have hsum : 6 * ℓ = 6 * (ℓ - 1) + 6 := by omega
      calc
        4 ^ (6 * ℓ) * d' ^ 1 ≤ 4 ^ (6 * ℓ) * 4 :=
          Nat.mul_le_mul_left _ (by rw [pow_one]; exact hd4)
        _ = 4 ^ (6 * (ℓ - 1)) * (4 ^ 6 * 4) := by rw [hsum, pow_add]; ring
        _ ≤ 6 ^ (6 * (ℓ - 1)) * 6 ^ 6 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hbase
        _ = (3 * T) ^ (6 * ℓ) := by rw [hT_eq, ← pow_add, ← hsum]
    · have hT3 : 3 ≤ T := by omega
      have hbase : 4 ^ 6 * T ^ 2 ≤ (3 * T) ^ 6 := by
        have h46 : 4 ^ 6 ≤ 3 ^ 6 * T ^ 4 :=
          Nat.le_trans (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT3 4))
        calc
          4 ^ 6 * T ^ 2 ≤ (3 ^ 6 * T ^ 4) * T ^ 2 := Nat.mul_le_mul_right _ h46
          _ = 3 ^ 6 * (T ^ 4 * T ^ 2) := by ring
          _ = 3 ^ 6 * T ^ 6 := by rw [← pow_add]
          _ = (3 * T) ^ 6 := by rw [mul_pow]
      have hsum : 6 * ℓ = 6 * (ℓ - 1) + 6 := by omega
      calc
        4 ^ (6 * ℓ) * d' ^ 1 ≤ 4 ^ (6 * ℓ) * T ^ 2 :=
          Nat.mul_le_mul_left _ (by rw [pow_one]; exact hd_sq)
        _ = 4 ^ (6 * (ℓ - 1)) * (4 ^ 6 * T ^ 2) := by rw [hsum, pow_add]; ring
        _ ≤ (3 * T) ^ (6 * (ℓ - 1)) * (3 * T) ^ 6 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hbase
        _ = (3 * T) ^ (6 * ℓ) := by rw [← pow_add, ← hsum]
  · have hr2 : 2 ≤ r := by omega
    rcases eq_or_ne T 2 with hT_eq | hT_ne2
    · have hrΔ_2 : r ^ Δ ≤ 2 := by rwa [hT_eq] at hr_T
      have hr_eq2 : r = 2 := by
        have h1 : r ^ 1 ≤ r ^ Δ := Nat.pow_le_pow_right (by omega) hΔ
        rw [pow_one] at h1
        omega
      have hd4 : d' ≤ 4 := by rw [hT_eq] at hd_sq; omega
      have hdiv3 : (3 * T) / 2 = 3 := by rw [hT_eq]
      have hd4_lo : 4 ≤ d' := by
        have hr_pow : r ^ (Δ + 1) ≤ d' := hr_def ▸ rootFloor_pow_le (by omega)
        have h22 : 2 ^ 2 ≤ r ^ (Δ + 1) := by
          rw [hr_eq2]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hℓ2 : 2 ≤ ℓ := by rw [hdiv3] at hℓ_ub; omega
      have hbase : 4 ^ 12 * 4 ^ 2 ≤ (3 * 2) ^ 12 := by norm_num
      have hsum : 6 * ℓ = 6 * (ℓ - 2) + 12 := by omega
      rw [hr_eq2]
      calc
        4 ^ (6 * ℓ) * d' ^ 2 ≤ 4 ^ (6 * ℓ) * 4 ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd4 2)
        _ = 4 ^ (6 * (ℓ - 2)) * (4 ^ 12 * 4 ^ 2) := by rw [hsum, pow_add]; ring
        _ ≤ 6 ^ (6 * (ℓ - 2)) * 6 ^ 12 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hbase
        _ = (3 * T) ^ (6 * ℓ) := by rw [hT_eq, ← pow_add, ← hsum]
    · have hT3 : 3 ≤ T := by omega
      have hr_2ℓ : r ≤ 2 * ℓ := by
        rcases eq_or_ne T 3 with hT_eq | hT_ne3
        · have hdiv4 : (3 * T) / 2 = 4 := by rw [hT_eq]
          have hr_T3 : r ≤ 3 := by
            have h1 : r ^ 1 ≤ r ^ Δ := Nat.pow_le_pow_right (by omega) hΔ
            rw [pow_one] at h1
            omega
          rcases (by omega : r = 2 ∨ r = 3) with rfl | rfl
          · omega
          · have hr_pow : 3 ^ (Δ + 1) ≤ d' := hr_def ▸ rootFloor_pow_le (by omega)
            have h9 : 9 ≤ d' :=
              Nat.le_trans (by norm_num : 3 ^ 2 ≤ 3 ^ 2)
                (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ Δ + 1)) hr_pow)
            rw [hdiv4] at hℓ_ub
            omega
        · have hT4 : 4 ≤ T := by omega
          have h3T : 3 * r * T ≤ 4 * r * (T - 1) := by
            zify [show 1 ≤ T by omega]
            nlinarith [show (0 : Int) ≤ r by positivity, show (4 : Int) ≤ T by omega]
          have hd_4ℓ : 4 * d' ≤ 4 * ℓ * ((3 * T) / 2) := by nlinarith
          have hdiv2 : 4 * ((3 * T) / 2) ≤ 2 * (3 * T) := by omega
          have h6 : 3 * T * r < 2 * (3 * T) * ℓ := by nlinarith
          have h1 : r < 2 * ℓ := by nlinarith
          omega
      have h4_6 : 4 ^ 6 * T ^ 4 ≤ (3 * T) ^ 6 := by
        have h46 : 4 ^ 6 ≤ 3 ^ 6 * T ^ 2 :=
          Nat.le_trans (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT3 2))
        calc
          4 ^ 6 * T ^ 4 ≤ (3 ^ 6 * T ^ 2) * T ^ 4 := Nat.mul_le_mul_right _ h46
          _ = 3 ^ 6 * (T ^ 2 * T ^ 4) := by ring
          _ = 3 ^ 6 * T ^ 6 := by rw [← pow_add]
          _ = (3 * T) ^ 6 := by rw [mul_pow]
      calc
        4 ^ (6 * ℓ) * d' ^ r ≤ 4 ^ (6 * ℓ) * T ^ (2 * r) := Nat.mul_le_mul_left _ hd_le_T2r
        _ ≤ 4 ^ (6 * ℓ) * T ^ (4 * ℓ) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega : 2 * r ≤ 4 * ℓ))
        _ = (4 ^ 6 * T ^ 4) ^ ℓ := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ ((3 * T) ^ 6) ^ ℓ := Nat.pow_le_pow_left h4_6 ℓ
        _ = (3 * T) ^ (6 * ℓ) := by rw [← pow_mul]

-- Rational bound for `2 ≤ Δ` and `10 ≤ r`.
private theorem claim11_rat_delta_ge2 {d' Δ r T ℓ K : Nat} (hΔ2 : 2 ≤ Δ) (hd' : 2 ≤ d')
    (hr10 : 10 ≤ r) (hr_def : r = rootFloor d' (Δ + 1))
    (hT_def : T = rootCeil (d' ^ Δ) (Δ + 1)) (hK_def : K = min ℓ (r / 10))
    (hℓ_lb : ℓ * (T / 2) ≤ d') (hℓ_ub : d' ≤ ℓ * ((3 * T) / 2)) :
    (Nat.choose ℓ (ℓ - K) : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (d' : ℚ) ^ r ≤ 1 := by
  obtain ⟨_, hr_T_0, hr_mul_0, _, hd2_T3_fn⟩ := club_threshold_bounds (d' := d') (Δ := Δ) (by omega) hd'
  have hr_T : r ^ Δ ≤ T := by rw [hr_def, hT_def]; exact hr_T_0
  have hr_mul : r * (T - 1) < d' := by rw [hr_def, hT_def]; exact hr_mul_0
  have hd2_T3 : d' ^ 2 ≤ T ^ 3 := by rw [hT_def]; exact hd2_T3_fn hΔ2
  have hT100 : 100 ≤ T := by
    have hr2 : 100 ≤ r ^ 2 := by nlinarith
    have hr2_Δ : r ^ 2 ≤ r ^ Δ := Nat.pow_le_pow_right (by omega) hΔ2
    omega
  have hℓ_le_T : ℓ ≤ T := by
    have hT_sq : T ^ 2 ≤ 5 * (T / 2) ^ 2 := by
      have hdiv : T ≤ 2 * (T / 2) + 1 := by omega
      have h50 : 50 ≤ T / 2 := by omega
      nlinarith
    have hpow : (ℓ * T) ^ 2 ≤ (T ^ 2) ^ 2 := by
      calc
        (ℓ * T) ^ 2 = ℓ ^ 2 * T ^ 2 := mul_pow _ _ _
        _ ≤ ℓ ^ 2 * (5 * (T / 2) ^ 2) := Nat.mul_le_mul_left _ hT_sq
        _ = 5 * (ℓ * (T / 2)) ^ 2 := by ring
        _ ≤ 5 * d' ^ 2 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hℓ_lb 2)
        _ ≤ 5 * T ^ 3 := Nat.mul_le_mul_left 5 hd2_T3
        _ ≤ T * T ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (T ^ 2) ^ 2 := by ring
    have hmul : ℓ * T ≤ T ^ 2 := (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hpow
    nlinarith
  have h3r_5ℓ : 3 * r ≤ 5 * ℓ := by
    have h9 : 9 * T * r ≤ 10 * (r * (T - 1)) := by
      zify [show 1 ≤ T by omega]
      nlinarith [show (0 : Int) ≤ r by positivity, show (10 : Int) ≤ T by omega]
    have hdiv : 10 * ((3 * T) / 2) ≤ 15 * T := by omega
    have h10 : 9 * T * r < 15 * T * ℓ := by nlinarith
    have h3 : 3 * r < 5 * ℓ := by nlinarith
    omega
  set z := ℓ - K
  have hK_le_ℓ : K ≤ ℓ := by rw [hK_def]; exact min_le_left _ _
  have hK_le_r : K ≤ r / 10 := by rw [hK_def]; exact min_le_right _ _
  have hexp : 24 * K + 3 * r ≤ 11 * z := by omega
  have hchoose_T : (Nat.choose ℓ z : ℚ) ≤ (T : ℚ) ^ K := by
    have hsymm : Nat.choose ℓ z = Nat.choose ℓ K := Nat.choose_symm hK_le_ℓ
    have hle : Nat.choose ℓ K ≤ T ^ K := Nat.le_trans (choose_le_pow ℓ K) (Nat.pow_le_pow_left hℓ_le_T K)
    exact_mod_cast hsymm ▸ hle
  set L : ℚ := (Nat.choose ℓ z : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * z) * (d' : ℚ) ^ r
  have hL0 : 0 ≤ L := by positivity
  suffices hsq : L ^ 2 ≤ 1 by nlinarith
  have h4_12 : (4 : ℚ) ^ 12 ≤ 3 ^ 12 * (T : ℚ) := by
    exact_mod_cast (by
      calc
        4 ^ 12 ≤ 3 ^ 12 * 32 := by norm_num
        _ ≤ 3 ^ 12 * T := Nat.mul_le_mul_left _ (by omega))
  calc
    L ^ 2 = ((Nat.choose ℓ z : ℚ) ^ 12) ^ 2 * ((4 / (3 * T : ℚ)) ^ (6 * z)) ^ 2 *
          ((d' : ℚ) ^ r) ^ 2 := by
        dsimp only [L]
        rw [mul_pow, mul_pow]
    _ ≤ ((T : ℚ) ^ K) ^ 24 * (4 / (3 * T : ℚ)) ^ (12 * z) * ((d' : ℚ) ^ 2) ^ r := by
        refine mul_le_mul
          (mul_le_mul (by
            rw [← pow_mul]
            exact pow_le_pow_left₀ (by positivity) hchoose_T 24)
            (by rw [← pow_mul, show (6 * z) * 2 = 12 * z by ring])
            (by positivity) (by positivity))
          (by rw [← pow_mul, ← pow_mul, mul_comm r 2])
          (by positivity) (by positivity)
    _ ≤ (T : ℚ) ^ (24 * K) * (4 / (3 * T : ℚ)) ^ (12 * z) * ((T : ℚ) ^ 3) ^ r := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (by rw [← pow_mul, mul_comm K 24]) (by positivity))
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd2_T3) r)
          (by positivity) (by positivity)
    _ = (T : ℚ) ^ (24 * K + 3 * r) * (4 / (3 * T : ℚ)) ^ (12 * z) := by
        rw [← pow_mul, mul_comm 3 r, pow_add]
        ring
    _ ≤ (T : ℚ) ^ (11 * z) * (4 / (3 * T : ℚ)) ^ (12 * z) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ T)) hexp
    _ = ((4 : ℚ) ^ 12 / (3 ^ 12 * (T : ℚ))) ^ z := by
        have hT0 : (T : ℚ) ≠ 0 := by positivity
        have h12z : 12 * z = 11 * z + z := by omega
        rw [div_pow, div_pow, show (3 * T : ℚ) ^ (12 * z) = 3 ^ (12 * z) * (T : ℚ) ^ (12 * z) by
          rw [mul_pow]]
        have hpow_simp :
            (4 : ℚ) ^ (12 * z) / (3 ^ (12 * z) * (T : ℚ) ^ (12 * z)) *
              (T : ℚ) ^ (11 * z) =
            ((4 : ℚ) ^ 12) ^ z / ((3 ^ 12 * (T : ℚ)) ^ z) := by
          have hT12 : (T : ℚ) ^ (12 * z) = (T : ℚ) ^ (11 * z) * (T : ℚ) ^ z := by
            rw [h12z, pow_add]
          rw [hT12, mul_pow, ← pow_mul, ← pow_mul]
          field_simp [hT0]
        rw [mul_comm ((T : ℚ) ^ (11 * z))]
        exact hpow_simp
    _ ≤ 1 ^ z := by
        refine pow_le_pow_left₀ (by positivity) ?_ z
        rw [div_le_one (by positivity)]
        exact h4_12
    _ = 1 := one_pow z

-- Shared box helper for `Δ = 1`, `12 ≤ r ≤ 49`.
private theorem claim11_delta1_box {r r₀ T K ℓ_hi : Nat} (hr0_12 : 12 ≤ r₀)
    (hle : r₀ ≤ r) (hT_r : r ≤ T) (h6K : 6 * K ≤ 2 * r₀ - 2) (h10K : 10 * K ≤ r)
    (hℓ_hi : (2 * r + 1) / 3 ≤ ℓ_hi)
    (hbase : (ℓ_hi : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (4 * r₀ + 2 - 6 * K) ≤
      (Nat.factorial K : ℚ) ^ 12 * (r₀ : ℚ) ^ (2 * r₀ - 2 - 6 * K)) :
    let ℓ₀ := (2 * r + 1) / 3
    (ℓ₀ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (ℓ₀ - K)) * (T : ℚ) ^ (2 * r) ≤
      (Nat.factorial K : ℚ) ^ 12 := by
  intro ℓ₀
  set z₀ := ℓ₀ - K
  have hz₀_lo : 4 * r - 2 - 6 * K ≤ 6 * z₀ := by omega
  have hz₀_hi : 6 * z₀ ≤ 4 * r + 2 - 6 * K := by omega
  have h2r_le : 2 * r ≤ 6 * z₀ := by omega
  set δ := r - r₀
  have hz_hi2 : 6 * z₀ ≤ (4 * r₀ + 2 - 6 * K) + 4 * δ := by omega
  have hz_diff_lo : (2 * r₀ - 2 - 6 * K) + 2 * δ ≤ 6 * z₀ - 2 * r := by omega
  have hstep_43 : (4 / 3 : ℚ) ^ 4 ≤ (r₀ : ℚ) ^ 2 := by
    have hnat : 4 ^ 4 ≤ r₀ ^ 2 * 3 ^ 4 := by
      have h1 : 4 ^ 4 ≤ 12 ^ 2 * 3 ^ 4 := by norm_num
      have h2 : 12 ^ 2 ≤ r₀ ^ 2 := Nat.pow_le_pow_left hr0_12 2
      nlinarith
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hnat
  have hcore :
      (ℓ₀ : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (6 * z₀) ≤
        (Nat.factorial K : ℚ) ^ 12 * (T : ℚ) ^ (6 * z₀ - 2 * r) := by
    calc
      (ℓ₀ : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (6 * z₀)
          ≤ (ℓ_hi : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ ((4 * r₀ + 2 - 6 * K) + 4 * δ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hℓ_hi) _)
              (pow_le_pow_right₀ (by norm_num) hz_hi2) (by positivity) (by positivity)
      _ = ((ℓ_hi : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (4 * r₀ + 2 - 6 * K)) *
            ((4 / 3 : ℚ) ^ 4) ^ δ := by
            rw [pow_add, ← pow_mul, mul_comm 4 δ]
            ring
      _ ≤ ((Nat.factorial K : ℚ) ^ 12 * (r₀ : ℚ) ^ (2 * r₀ - 2 - 6 * K)) *
            ((r₀ : ℚ) ^ 2) ^ δ :=
            mul_le_mul hbase (pow_le_pow_left₀ (by positivity) hstep_43 δ)
              (by positivity) (by positivity)
      _ = (Nat.factorial K : ℚ) ^ 12 * (r₀ : ℚ) ^ ((2 * r₀ - 2 - 6 * K) + 2 * δ) := by
            rw [← pow_mul, mul_comm 2 δ, pow_add]
            ring
      _ ≤ (Nat.factorial K : ℚ) ^ 12 * (r₀ : ℚ) ^ (6 * z₀ - 2 * r) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r₀)) hz_diff_lo)
              (by positivity)
      _ ≤ (Nat.factorial K : ℚ) ^ 12 * (T : ℚ) ^ (6 * z₀ - 2 * r) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : r₀ ≤ T)) _)
              (by positivity)
  have hT0 : (T : ℚ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hz_split : 6 * z₀ = 2 * r + (6 * z₀ - 2 * r) := by omega
  have hTpow : (T : ℚ) ^ (6 * z₀) = (T : ℚ) ^ (2 * r) * (T : ℚ) ^ (6 * z₀ - 2 * r) := by
    rw [← pow_add, ← hz_split]
  calc
    (ℓ₀ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * z₀) * (T : ℚ) ^ (2 * r)
        = ((ℓ₀ : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (6 * z₀)) *
            ((T : ℚ) ^ (2 * r) / (T : ℚ) ^ (6 * z₀)) := by
            rw [div_pow, show (3 * T : ℚ) ^ (6 * z₀) = 3 ^ (6 * z₀) * (T : ℚ) ^ (6 * z₀) by
              rw [mul_pow], div_pow]
            ring
    _ ≤ ((Nat.factorial K : ℚ) ^ 12 * (T : ℚ) ^ (6 * z₀ - 2 * r)) *
          ((T : ℚ) ^ (2 * r) / (T : ℚ) ^ (6 * z₀)) :=
        mul_le_mul_of_nonneg_right hcore (by positivity)
    _ = (Nat.factorial K : ℚ) ^ 12 := by
        rw [hTpow]
        field_simp [hT0]

-- Rational bound for `Δ = 1` and `10 ≤ r`.
private theorem claim11_rat_delta_eq1 {d' r T ℓ K : Nat} (hd' : 2 ≤ d') (hr10 : 10 ≤ r)
    (hr_def : r = rootFloor d' 2) (hT_def : T = rootCeil d' 2)
    (hK_def : K = min ℓ (r / 10)) (hℓ_ub : d' ≤ ℓ * ((3 * T) / 2)) :
    (Nat.choose ℓ (ℓ - K) : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (d' : ℚ) ^ r ≤ 1 := by
  have hT_eq : T = rootCeil (d' ^ 1) (1 + 1) := by rw [hT_def, pow_one]
  obtain ⟨_, _, hr_mul_0, hd_sq_0, _⟩ := club_threshold_bounds (d' := d') (Δ := 1) (by omega) hd'
  have hr_mul : r * (T - 1) < d' := by
    rw [hr_def, hT_eq]
    exact hr_mul_0
  have hd_sq : d' ≤ T ^ 2 := by
    rw [hT_eq]
    exact hd_sq_0
  have hr_pow : r ^ 2 ≤ d' := hr_def ▸ rootFloor_pow_le (n := d') (k := 2) (by omega)
  have hd_lt : d' < (r + 1) ^ 2 := by
    by_contra hge
    have hle : (r + 1) ^ 2 ≤ d' := by omega
    have hr1 : r + 1 ≤ rootFloor d' 2 := (le_rootFloor_iff (n := d') (k := 2) (by omega)).mpr hle
    omega
  have hT_le : T ≤ r + 1 := by
    rw [hT_def, rootCeil_le_iff (by omega)]
    exact Nat.le_of_lt hd_lt
  have hr_le_T : r ≤ T := (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp (Nat.le_trans hr_pow hd_sq)
  have hT10 : 10 ≤ T := by omega
  clear hT_eq hr_def hT_def
  have h3ℓ : 2 * r - 1 ≤ 3 * ℓ := by
    by_contra hlt
    have hle : 3 * ℓ ≤ 2 * r - 2 := by omega
    have h2 : 2 * (r * (T - 1)) < 2 * d' := Nat.mul_lt_mul_of_pos_left hr_mul (by omega)
    have hdiv : 2 * ((3 * T) / 2) ≤ 3 * T := by omega
    have hprod : 2 * d' ≤ 3 * ℓ * T := by
      calc
        2 * d' ≤ 2 * (ℓ * ((3 * T) / 2)) := Nat.mul_le_mul_left 2 hℓ_ub
        _ = ℓ * (2 * ((3 * T) / 2)) := by ring
        _ ≤ ℓ * (3 * T) := Nat.mul_le_mul_left ℓ hdiv
        _ = 3 * ℓ * T := by ring
    have hcmp : 3 * ℓ * T ≤ (2 * r - 2) * T := Nat.mul_le_mul_right T hle
    have hcmp2 : (2 * r - 2) * T ≤ 2 * (r * (T - 1)) := by
      have hr2_le : 2 ≤ 2 * r := by omega
      have hT1_le : 1 ≤ T := by omega
      zify [hr2_le, hT1_le]
      have hsub :
          (2 * ((r : Int) * ((T : Int) - 1))) - ((2 * (r : Int) - 2) * (T : Int)) =
            2 * ((T : Int) - (r : Int)) := by ring
      have hTr : (r : Int) ≤ (T : Int) := by exact_mod_cast hr_le_T
      linarith
    linarith
  have hK_val : K = r / 10 := by
    rw [hK_def]
    exact min_eq_right (by omega)
  have hK_le_ℓ : K ≤ ℓ := by omega
  have hchoose_symm : Nat.choose ℓ (ℓ - K) = Nat.choose ℓ K := Nat.choose_symm hK_le_ℓ
  rw [hchoose_symm]
  have hd_le_T2r : (d' : ℚ) ^ r ≤ (T : ℚ) ^ (2 * r) := by
    exact_mod_cast (by
      calc
        d' ^ r ≤ (T ^ 2) ^ r := Nat.pow_le_pow_left hd_sq r
        _ = T ^ (2 * r) := by rw [← pow_mul])
  have hdrop_d :
      (Nat.choose ℓ K : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (d' : ℚ) ^ r ≤
        (Nat.choose ℓ K : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (T : ℚ) ^ (2 * r) :=
    mul_le_mul_of_nonneg_left hd_le_T2r (by positivity)
  refine le_trans hdrop_d ?_
  have hchoose_fac : (Nat.choose ℓ K : ℚ) ≤ (ℓ : ℚ) ^ K / (Nat.factorial K : ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (by simpa [mul_comm] using factorial_mul_choose_le_pow ℓ K)
  have hfac_red :
      (Nat.choose ℓ K : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (T : ℚ) ^ (2 * r) ≤
        ((ℓ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (T : ℚ) ^ (2 * r)) /
          (Nat.factorial K : ℚ) ^ 12 := by
    have hch12 : (Nat.choose ℓ K : ℚ) ^ 12 ≤ (ℓ : ℚ) ^ (12 * K) / (Nat.factorial K : ℚ) ^ 12 := by
      have h1 := pow_le_pow_left₀ (by positivity) hchoose_fac 12
      rw [div_pow, ← pow_mul] at h1
      simpa [mul_comm K 12] using h1
    calc
      (Nat.choose ℓ K : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (T : ℚ) ^ (2 * r)
          ≤ ((ℓ : ℚ) ^ (12 * K) / (Nat.factorial K : ℚ) ^ 12) *
              (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (T : ℚ) ^ (2 * r) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hch12 (by positivity)) (by positivity)
      _ = ((ℓ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - K)) * (T : ℚ) ^ (2 * r)) /
            (Nat.factorial K : ℚ) ^ 12 := by ring
  rcases eq_or_ne r 10 with rfl | hr_ne10
  · have hK1 : K = 1 := by omega
    subst hK1
    have hℓ7 : 7 ≤ ℓ := by omega
    have hsh := club_shifted_le (K := 1) (T := T) hℓ7 (by omega) (by omega)
    have hnum : (7 : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (7 - 1)) * (T : ℚ) ^ 20 ≤ 1 := by
      rcases (by omega : T = 10 ∨ T = 11) with rfl | rfl <;> norm_num
    refine le_trans hfac_red ?_
    rw [div_le_one (by positivity)]
    have hsh' : (ℓ : ℚ) ^ (12 * 1) * (4 / (3 * T : ℚ)) ^ (6 * (ℓ - 1)) * (T : ℚ) ^ 20 ≤
        (7 : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * (7 - 1)) * (T : ℚ) ^ 20 :=
      mul_le_mul_of_nonneg_right hsh (by positivity)
    exact le_trans hsh' (by simpa [Nat.factorial_one, one_pow] using hnum)
  · rcases eq_or_ne r 11 with rfl | hr_ne11
    · have hK1 : K = 1 := by omega
      subst hK1
      refine le_trans hfac_red ?_
      rw [div_le_one (by positivity)]
      simp only [Nat.factorial_one, Nat.cast_one, one_pow]
      rcases (by omega : T = 11 ∨ T = 12) with rfl | rfl
      · have hd121 : 121 ≤ d' := by simpa using hr_pow
        have hℓ8 : 8 ≤ ℓ := by
          have hdiv16 : (3 * 11) / 2 = 16 := by norm_num
          rw [hdiv16] at hℓ_ub
          omega
        have hsh := club_shifted_le (K := 1) (T := 11) hℓ8 (by omega) (by omega)
        have hnum : (8 : ℚ) ^ 12 * (4 / (3 * 11 : ℚ)) ^ (6 * (8 - 1)) * (11 : ℚ) ^ 22 ≤ 1 := by
          norm_num
        exact le_trans (mul_le_mul_of_nonneg_right hsh (by positivity)) hnum
      · have hℓ7 : 7 ≤ ℓ := by omega
        have hsh := club_shifted_le (K := 1) (T := 12) hℓ7 (by omega) (by omega)
        have hnum : (7 : ℚ) ^ 12 * (4 / (3 * 12 : ℚ)) ^ (6 * (7 - 1)) * (12 : ℚ) ^ 22 ≤ 1 := by
          norm_num
        exact le_trans (mul_le_mul_of_nonneg_right hsh (by positivity)) hnum
    · have hr12 : 12 ≤ r := by omega
      set ℓ₀ := (2 * r + 1) / 3
      have hℓ₀_le : ℓ₀ ≤ ℓ := by omega
      have h6K_ℓ₀ : 6 * K ≤ ℓ₀ := by omega
      have hsh := club_shifted_le hℓ₀_le h6K_ℓ₀ (by omega : 5 ≤ T)
      refine le_trans hfac_red ?_
      rw [div_le_one (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_right hsh (by positivity)) ?_
      rcases le_or_gt r 49 with hr49 | hr50
      · rcases le_or_gt r 14 with hr14 | hr15
        · have hK1 : K = 1 := by omega
          rw [hK1]
          exact claim11_delta1_box (r := r) (r₀ := 12) (T := T) (K := 1) (ℓ_hi := 9)
            (by omega) (by omega) hr_le_T (by omega) (by omega) (by omega) (by norm_num)
        · rcases le_or_gt r 19 with hr19 | hr20
          · have hK1 : K = 1 := by omega
            rw [hK1]
            exact claim11_delta1_box (r := r) (r₀ := 15) (T := T) (K := 1) (ℓ_hi := 13)
              (by omega) hr15 hr_le_T (by omega) (by omega) (by omega) (by norm_num)
          · rcases le_or_gt r 23 with hr23 | hr24
            · have hK2 : K = 2 := by omega
              rw [hK2]
              exact claim11_delta1_box (r := r) (r₀ := 20) (T := T) (K := 2) (ℓ_hi := 15)
                (by omega) hr20 hr_le_T (by omega) (by omega) (by omega) (by norm_num)
            · rcases le_or_gt r 29 with hr29 | hr30
              · have hK2 : K = 2 := by omega
                rw [hK2]
                exact claim11_delta1_box (r := r) (r₀ := 24) (T := T) (K := 2) (ℓ_hi := 19)
                  (by omega) hr24 hr_le_T (by omega) (by omega) (by omega) (by norm_num)
              · rcases le_or_gt r 39 with hr39 | hr40
                · have hK3 : K = 3 := by omega
                  rw [hK3]
                  exact claim11_delta1_box (r := r) (r₀ := 30) (T := T) (K := 3) (ℓ_hi := 26)
                    (by omega) hr30 hr_le_T (by omega) (by omega) (by omega)
                    (by norm_num [Nat.factorial])
                · have hK4 : K = 4 := by omega
                  rw [hK4]
                  exact claim11_delta1_box (r := r) (r₀ := 40) (T := T) (K := 4) (ℓ_hi := 33)
                    (by omega) hr40 hr_le_T (by omega) (by omega) (by omega)
                    (by norm_num [Nat.factorial])
      · have hK5 : 5 ≤ K := by omega
        have hr_hi : r ≤ 10 * K + 9 := by omega
        have h3ℓ₀_24K : 3 * ℓ₀ ≤ 24 * K := by omega
        have hℓ₀_24K : (ℓ₀ : ℚ) ^ K ≤ 24 ^ K * (Nat.factorial K : ℚ) := by
          have hKpos : (0 : ℚ) < (K : ℚ) ^ K := by exact_mod_cast Nat.pow_pos (by omega : 0 < K)
          have hfac := pow_le_three_pow_mul_factorial K
          have hmul : (ℓ₀ : ℚ) ^ K * (K : ℚ) ^ K ≤ (24 ^ K * (Nat.factorial K : ℚ)) * (K : ℚ) ^ K := by
            calc
              (ℓ₀ : ℚ) ^ K * (K : ℚ) ^ K
                  ≤ (ℓ₀ : ℚ) ^ K * (3 ^ K * (Nat.factorial K : ℚ)) :=
                    mul_le_mul_of_nonneg_left hfac (by positivity)
              _ = ((3 * (ℓ₀ : ℚ)) ^ K) * (Nat.factorial K : ℚ) := by rw [mul_pow]; ring
              _ ≤ ((24 * (K : ℚ)) ^ K) * (Nat.factorial K : ℚ) :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h3ℓ₀_24K) K)
                      (by positivity)
              _ = (24 ^ K * (Nat.factorial K : ℚ)) * (K : ℚ) ^ K := by rw [mul_pow]; ring
          exact le_of_mul_le_mul_right hmul hKpos
        have hℓ₀_12K : (ℓ₀ : ℚ) ^ (12 * K) ≤ 24 ^ (12 * K) * (Nat.factorial K : ℚ) ^ 12 := by
          have h1 := pow_le_pow_left₀ (by positivity) hℓ₀_24K 12
          rw [mul_pow, ← pow_mul, ← pow_mul] at h1
          simpa [mul_comm K 12] using h1
        set z₀ := ℓ₀ - K
        have hz₀_lo : 4 * r - 2 - 6 * K ≤ 6 * z₀ := by omega
        have hz₀_hi : 6 * z₀ ≤ 34 * K + 38 := by omega
        have h2r_le : 2 * r ≤ 6 * z₀ := by omega
        have hexp_diff : 14 * K - 2 ≤ 6 * z₀ - 2 * r := by omega
        have hk_split34 : 34 * K + 38 = 208 + 34 * (K - 5) := by omega
        have hk_split14 : 14 * K - 2 = 68 + 14 * (K - 5) := by omega
        have hk_split12 : 12 * K = 60 + 12 * (K - 5) := by omega
        have hbase_num : (24 : ℚ) ^ 60 * (4 / 3 : ℚ) ^ 208 ≤ (50 : ℚ) ^ 68 := by norm_num
        have hstep_num : (24 : ℚ) ^ 12 * (4 / 3 : ℚ) ^ 34 ≤ (50 : ℚ) ^ 14 := by norm_num
        have hcore50 :
            (24 : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (6 * z₀) ≤ (T : ℚ) ^ (6 * z₀ - 2 * r) := by
          calc
            (24 : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (6 * z₀)
                ≤ (24 : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (34 * K + 38) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hz₀_hi) (by positivity)
            _ = ((24 : ℚ) ^ 60 * (4 / 3 : ℚ) ^ 208) *
                  ((24 : ℚ) ^ 12 * (4 / 3 : ℚ) ^ 34) ^ (K - 5) := by
                  rw [hk_split12, hk_split34, pow_add, pow_add,
                    pow_mul (24 : ℚ) 12 (K - 5), pow_mul (4 / 3 : ℚ) 34 (K - 5), mul_pow]
                  ring
            _ ≤ (50 : ℚ) ^ 68 * ((50 : ℚ) ^ 14) ^ (K - 5) :=
                mul_le_mul hbase_num (pow_le_pow_left₀ (by positivity) hstep_num _)
                  (by positivity) (by positivity)
            _ = (50 : ℚ) ^ (14 * K - 2) := by
                rw [hk_split14, pow_add, ← pow_mul]
            _ ≤ (50 : ℚ) ^ (6 * z₀ - 2 * r) := pow_le_pow_right₀ (by norm_num) hexp_diff
            _ ≤ (T : ℚ) ^ (6 * z₀ - 2 * r) :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 50 ≤ T)) _
        have hT0 : (T : ℚ) ≠ 0 := by positivity
        have hz_split : 6 * z₀ = 2 * r + (6 * z₀ - 2 * r) := by omega
        calc
          (ℓ₀ : ℚ) ^ (12 * K) * (4 / (3 * T : ℚ)) ^ (6 * z₀) * (T : ℚ) ^ (2 * r)
              ≤ (24 ^ (12 * K) * (Nat.factorial K : ℚ) ^ 12) *
                  (4 / (3 * T : ℚ)) ^ (6 * z₀) * (T : ℚ) ^ (2 * r) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hℓ₀_12K (by positivity)) (by positivity)
          _ = (Nat.factorial K : ℚ) ^ 12 *
                (((24 : ℚ) ^ (12 * K) * (4 / 3 : ℚ) ^ (6 * z₀)) *
                  ((T : ℚ) ^ (2 * r) / (T : ℚ) ^ (6 * z₀))) := by
                rw [div_pow, show (3 * T : ℚ) ^ (6 * z₀) = 3 ^ (6 * z₀) * (T : ℚ) ^ (6 * z₀) by
                  rw [mul_pow], div_pow]
                ring
          _ ≤ (Nat.factorial K : ℚ) ^ 12 *
                ((T : ℚ) ^ (6 * z₀ - 2 * r) * ((T : ℚ) ^ (2 * r) / (T : ℚ) ^ (6 * z₀))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcore50 (by positivity)) (by positivity)
          _ = (Nat.factorial K : ℚ) ^ 12 := by
                have hTpow : (T : ℚ) ^ (6 * z₀) = (T : ℚ) ^ (2 * r) * (T : ℚ) ^ (6 * z₀ - 2 * r) := by
                  rw [← pow_add, ← hz_split]
                rw [hTpow]
                field_simp [hT0]

-- Relates the sum over a mapped `List` to a `Fin l.length` indexed sum.
private theorem list_sum_map_eq_sum_fin {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = ∑ j : Fin l.length, f l[j] := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      congr 1

/-- **Unconditional Pure-`ℚ` `Claim 11` (`ks22_claim11_clubbed_weight_concentration`):**
Valid for **all** `Δ ≥ 1`, **all** `S : Finset (Fin d)` with `2 ≤ S.card`, and **any** partition
`ps` of `S` into pairwise disjoint nonempty blocks of size `≤ max 1 T`, where
`r = rootFloor S.card (Δ + 1)` and `T = rootCeil (S.card ^ Δ) (Δ + 1)`. Avoids the broken
`Δ = 1` Stirling step via `central_binom_sq_mul_le` and a subset union bound with
`K = min ℓ (r / 10)` nonzero blocks. -/
theorem ks22_claim11_clubbed_weight_concentration {d Δ : Nat} (hΔ : 1 ≤ Δ)
    (S : Finset (Fin d)) (hS : 2 ≤ S.card) (ps : List (Finset (Fin d)))
    (hps : ∀ A ∈ ps, A.Nonempty ∧ A.card ≤ max 1 (rootCeil (S.card ^ Δ) (Δ + 1)))
    (hdisj : ps.Pairwise Disjoint) (hcov : ps.foldr (· ∪ ·) ∅ = S) :
    let r := rootFloor S.card (Δ + 1)
    (signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10)) ^ 12 *
        (S.card : ℚ) ^ r ≤ 1 := by
  classical
  intro r
  set T := rootCeil (S.card ^ Δ) (Δ + 1)
  set d' := S.card
  rcases eq_or_ne r 0 with hr0 | hr_ne0
  · rw [hr0]
    simp only [pow_zero, mul_one]
    exact pow_le_one₀ (signProb_nonneg d _) (signProb_le_one d _)
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
    obtain ⟨hT2_0, _, _, _, _⟩ := club_threshold_bounds (d' := d') (Δ := Δ) hΔ hS
    have hT2 : 2 ≤ T := hT2_0
    have hT_pos : 1 ≤ T := by omega
    have hT_le_d' : T ≤ d' := by
      have hpow : d' ^ Δ ≤ d' ^ (Δ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact (rootCeil_le_iff (by omega)).mpr hpow
    have hS_T : T / 2 ≤ (ps.foldr (· ∪ ·) ∅).card := by
      rw [hcov]
      exact Nat.le_trans (Nat.div_le_self T 2) hT_le_d'
    set cs := clubPartition ps T
    have hclub := clubPartition_spec ps T hps hdisj hS_T
    have hcs_bounds := hclub.1
    have hcs_disj := hclub.2.1
    have hcs_cov : cs.foldr (· ∪ ·) ∅ = S := hclub.2.2.1.trans hcov
    have hmax_3T : max 1 ((3 * T) / 2) = (3 * T) / 2 := max_eq_right (by omega)
    have hcs_len_ub : d' ≤ cs.length * ((3 * T) / 2) := by
      simpa [d', hcov, hmax_3T] using hclub.2.2.2.1
    have hcs_sum := hclub.2.2.2.2
    set ℓ := cs.length
    set K := min ℓ (r / 10)
    set z := ℓ - K
    have hℓ_pos : 1 ≤ ℓ := by
      by_contra h0
      have hz : ℓ = 0 := by omega
      rw [hz, zero_mul] at hcs_len_ub
      omega
    have hℓ_lb : ℓ * (T / 2) ≤ d' := by
      have hsum_lb : ∀ l : List (Finset (Fin d)),
          (∀ B ∈ l, T / 2 ≤ B.card) → l.length * (T / 2) ≤ (l.map Finset.card).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons B xs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have h1 := hl B List.mem_cons_self
            have h2 := ih fun X hX => hl X (List.mem_cons_of_mem B hX)
            nlinarith
      calc
        ℓ * (T / 2) ≤ (cs.map Finset.card).sum := hsum_lb cs fun B hB => (hcs_bounds B hB).2.1
        _ = d' := by rw [← card_foldr_union_eq_sum_card cs hcs_disj, hcs_cov]
    have hprob_mono :
        signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10) ≤
          signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10) :=
      signProb_mono fun σ hσ => Nat.le_trans (hcs_sum σ) hσ
    let Bfn : Fin ℓ → Finset (Fin d) := fun j => cs[j]
    let E : Finset (Fin ℓ) → (Fin d → Bool) → Prop :=
      fun J σ => ∀ j ∈ J, signSum σ (Bfn j) = 0
    let sJ : Finset (Finset (Fin ℓ)) := Finset.powersetCard z Finset.univ
    have hcover : ∀ σ, (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10 →
        ∃ J ∈ sJ, E J σ := by
      intro σ hle
      let nz : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ => signSum σ (Bfn j) ≠ 0
      have hnz_le : nz.card ≤ r / 10 := by
        have h1 : nz.card = ∑ _j ∈ nz, 1 := by simp
        have h2 : ∑ _j ∈ nz, 1 ≤ ∑ j ∈ nz, (signSum σ (Bfn j)).natAbs := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : signSum σ (Bfn j) ≠ 0 := (Finset.mem_filter.mp hj).2
          omega
        have h3 : ∑ j ∈ nz, (signSum σ (Bfn j)).natAbs ≤
            ∑ j : Fin ℓ, (signSum σ (Bfn j)).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        have h4 : ∑ j : Fin ℓ, (signSum σ (Bfn j)).natAbs =
            (cs.map fun B => (signSum σ B).natAbs).sum :=
          (list_sum_map_eq_sum_fin cs fun B => (signSum σ B).natAbs).symm
        omega
      have hz_le_compl : z ≤ (nzᶜ).card := by
        have hc : (nzᶜ).card = ℓ - nz.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hz_le_compl
      refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ_card⟩, fun j hj => ?_⟩
      by_contra hne
      exact (Finset.mem_compl.mp (hJ_sub hj)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    have hunion :
        signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10) ≤
          ∑ J ∈ sJ, signProb d (E J) :=
      signProb_le_sum_finset sJ E _ hcover
    have hpw_get := List.pairwise_iff_getElem.mp hcs_disj
    have hJ_bound : ∀ J ∈ sJ,
        (signProb d (E J)) ^ 2 ≤ (4 / (3 * T : ℚ)) ^ z := by
      intro J hJ
      have hJ_card : J.card = z := (Finset.mem_powersetCard.mp hJ).2
      have hdisj_J : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (Bfn j) (Bfn j') := by
        intro j _ j' _ hne
        rcases lt_trichotomy j.1 j'.1 with hlt | heq | hgt
        · exact hpw_get j.1 j'.1 j.isLt j'.isLt hlt
        · exact False.elim (hne (Fin.ext heq))
        · exact (hpw_get j'.1 j.1 j'.isLt j.isLt hgt).symm
      have hloc : ∀ j : Fin ℓ, ∀ σ₁ σ₂,
          (∀ i ∈ Bfn j, σ₁ i = σ₂ i) →
          (signSum σ₁ (Bfn j) = 0 ↔ signSum σ₂ (Bfn j) = 0) := by
        intro j σ₁ σ₂ hag
        have hsum_eq : signSum σ₁ (Bfn j) = signSum σ₂ (Bfn j) := by
          unfold signSum
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hag i hi]
        rw [hsum_eq]
      have hprod : signProb d (E J) = ∏ j ∈ J, signProb d (fun σ => signSum σ (Bfn j) = 0) :=
        signProb_forall_disjoint_eq J Bfn hdisj_J _ hloc
      rw [hprod, ← Finset.prod_pow]
      calc
        ∏ j ∈ J, (signProb d (fun σ => signSum σ (Bfn j) = 0)) ^ 2
            ≤ ∏ _j ∈ J, (4 / (3 * T : ℚ)) := by
              refine finset_prod_le_of_nonneg J (fun _ _ => sq_nonneg _) fun j _ => ?_
              have hmem : Bfn j ∈ cs := List.getElem_mem j.isLt
              have hBj := hcs_bounds (Bfn j) hmem
              exact signProb_signSum_sq_le hT_pos hBj.1 hBj.2.1
        _ = (4 / (3 * T : ℚ)) ^ z := by
            rw [Finset.prod_const, hJ_card]
    have hsJ_card : (sJ.card : ℚ) = (Nat.choose ℓ z : ℚ) := by
      simp [sJ, Finset.card_powersetCard, Fintype.card_fin]
    have hp_sq :
        (signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10)) ^ 2 ≤
          (Nat.choose ℓ z : ℚ) ^ 2 * (4 / (3 * T : ℚ)) ^ z := by
      have hcsq := sq_sum_le_card_mul_sum_sq_rat sJ (fun J => signProb d (E J))
      have hsum_le : ∑ J ∈ sJ, (signProb d (E J)) ^ 2 ≤
          ∑ _J ∈ sJ, (4 / (3 * T : ℚ)) ^ z :=
        Finset.sum_le_sum fun J hJ => hJ_bound J hJ
      rw [Finset.sum_const, nsmul_eq_mul, hsJ_card] at hsum_le
      rw [hsJ_card] at hcsq
      have hp_sq_le :
          (signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10)) ^ 2 ≤
            (∑ J ∈ sJ, signProb d (E J)) ^ 2 :=
        pow_le_pow_left₀ (signProb_nonneg d _) hunion 2
      calc
        (signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10)) ^ 2
            ≤ (∑ J ∈ sJ, signProb d (E J)) ^ 2 := hp_sq_le
        _ ≤ (Nat.choose ℓ z : ℚ) * ∑ J ∈ sJ, (signProb d (E J)) ^ 2 := hcsq
        _ ≤ (Nat.choose ℓ z : ℚ) * ((Nat.choose ℓ z : ℚ) * (4 / (3 * T : ℚ)) ^ z) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (Nat.choose ℓ z : ℚ) ^ 2 * (4 / (3 * T : ℚ)) ^ z := by ring
    have hp_12 :
        (signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10)) ^ 12 ≤
          (Nat.choose ℓ z : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * z) := by
      have h1 :
          (signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10)) ^ 12 ≤
            (signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10)) ^ 12 :=
        pow_le_pow_left₀ (signProb_nonneg d _) hprob_mono 12
      have h2 :
          (signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10)) ^ 12 =
            ((signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10)) ^ 2) ^ 6 := by
        ring
      have h3 :
          ((signProb d (fun σ => (cs.map fun B => (signSum σ B).natAbs).sum ≤ r / 10)) ^ 2) ^ 6 ≤
            ((Nat.choose ℓ z : ℚ) ^ 2 * (4 / (3 * T : ℚ)) ^ z) ^ 6 :=
        pow_le_pow_left₀ (sq_nonneg _) hp_sq 6
      calc
        (signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10)) ^ 12
            ≤ ((Nat.choose ℓ z : ℚ) ^ 2 * (4 / (3 * T : ℚ)) ^ z) ^ 6 := by linarith
        _ = (Nat.choose ℓ z : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * z) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            ring_nf
    have hmul_12 :
        (signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10)) ^ 12 *
            (d' : ℚ) ^ r ≤
          (Nat.choose ℓ z : ℚ) ^ 12 * (4 / (3 * T : ℚ)) ^ (6 * z) * (d' : ℚ) ^ r :=
      mul_le_mul_of_nonneg_right hp_12 (by positivity)
    refine le_trans hmul_12 ?_
    rcases le_or_gt r 9 with hr9 | hr10
    · have hK0 : K = 0 := by
        have hrdiv : r / 10 = 0 := by omega
        simp [K, hrdiv]
      have hz_eq : z = ℓ := by omega
      rw [hz_eq, Nat.choose_self, Nat.cast_one, one_pow, one_mul]
      have hnat := claim11_nat_r_lt_10 hΔ hS hr_pos hr9 rfl rfl hℓ_pos hcs_len_ub
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast hnat
    · rcases eq_or_ne Δ 1 with rfl | hΔ_ne1
      · exact claim11_rat_delta_eq1 hS hr10 rfl (by dsimp only [T, d']; rw [pow_one]) rfl hcs_len_ub
      · exact claim11_rat_delta_ge2 (by omega) hS hr10 rfl rfl rfl hℓ_lb hcs_len_ub

end PNP.KS22ClubbingAndBinomialCore
