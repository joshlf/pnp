/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache 2.0 or MIT license at your option.
-/

import PNP.KutribMW24UnaryXNFADeterminizationCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log

/-!
# Landau Growth Bounds, Theorem 4 Lower Bound, and `(2M) × (M+1)` Hankel Theorem 6 (KutribMW24)

This module proves the pure-`ℕ` asymptotic bounds on Landau's `F(n)` and `G(n)` (`[KMW24-E4]`),
the `landauG n` lower bound for unary XNFA-to-NFA conversion (Repaired Theorem 4, `[KMW24-E2]`),
and the `landauF n + 1` lower bound for unary NFA-to-XNFA conversion via pure-`ℚ` linear
dependence, state-count vector recurrences, and the repaired `(2M) × (M+1)` Hankel matrix
refutation (`[KMW24-E3]`, Theorem 6) from:
- Martin Kutrib, Andreas Malcher, and Matthias Wendlandt,
  *Complexity of Unary Exclusive Nondeterministic Finite Automata*,
  NCMA 2024, EPTCS 407, pp. 136–149 (`doi:10.4204/EPTCS.407.10`, `arXiv:2409.06967`).

## Main Contents

1. **Pure-`ℕ` Asymptotic Bounds (`Section 1`, `[KMW24-E4]`):**
   Proves `landauF_subexponential`, `landauG_exp_sqrt_lb` (`2^(√(n/4)) ≤ G(n)`), and
   `landauG_superpolynomial` (`n^k ≤ G(n)` for large `n`).
2. **Repaired Theorem 4 (`Section 2`, `[KMW24-E2]`):**
   Defines the `(≤ n + 1)`-state witness XNFA `witnessXNFA n` and proves any Chrobak NFA
   needs `≥ G(n)` states and any `k`-state unary NFA satisfies `G(n) ≤ 2*k^2 + k + 1`.
3. **Pure-`ℚ` Vector Recurrence & Repaired `(2M) × (M+1)` Hankel Refutation (`Section 3`,
   `[KMW24-E3]`):**
   Proves `exists_nontrivial_linear_dep`, derives a length-`(s + 1)` linear recurrence for
   `(M.acceptPathCount z : ℚ)`, and shows the `(2M) × (M+1)` Hankel matrix has trivial right
   kernel for periodic-except-multiples sequences with `2 ≤ M` and `0 ≤ a`.
4. **Theorem 6 (`Section 4`):**
   Constructs the `(≤ n + 1)`-state NFA `nfaWitnessTheorem6 n` and proves every equivalent
   unary XNFA has at least `landauF n + 1` states for all `n ≥ 2`.
-/

namespace PNP.KutribMW24NFAtoXNFAHankelTheorem

open PNP.KutribMW24UnaryXNFACore
open PNP.KutribMW24UnaryXNFADeterminizationCore

/-! ## Section 1: Pure-`ℕ` Asymptotic Bounds on `landauF` and `landauG` (`[KMW24-E4]`) -/

-- Helper: product of pairwise coprime divisors dividing `M` divides `M`.
private theorem coprime_prod_right_h {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (a : ℕ) (hcop : ∀ i ∈ s, Nat.Coprime a (g i)) :
    Nat.Coprime a (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Nat.coprime_mul_iff_right]
      exact ⟨hcop x (Finset.mem_insert_self x s),
        ih fun i hi => hcop i (Finset.mem_insert_of_mem hi)⟩

-- Helper: product of pairwise coprime divisors divides `M`.
private theorem prod_dvd_of_coprime_h {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (M : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ M) : (∏ i ∈ s, g i) ∣ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_cop := coprime_prod_right_h s g (g a) fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          fun heq => ha (heq ▸ hi)
      exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih (fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
          fun i hi => hdvd i (Finset.mem_insert_of_mem hi))

-- Helper: product over nonempty `Finset` of `≥ 2` entries is `≥ 2`.
private theorem two_le_prod_h {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (hne : s.Nonempty) (hg : ∀ x ∈ s, 2 ≤ g x) : 2 ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha2 : 2 ≤ g a := hg a (Finset.mem_insert_self a s)
      by_cases hs : s.Nonempty
      · have := ih hs fun x hx => hg x (Finset.mem_insert_of_mem hx)
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simpa using ha2

-- Helper: in any nonempty `Finset` with entries `≥ 2`, sum ≤ product.
private theorem sum_le_prod_of_two_le_h {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (hne : s.Nonempty) (hg : ∀ x ∈ s, 2 ≤ g x) :
    (∑ x ∈ s, g x) ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      by_cases hs : s.Nonempty
      · have ha2 : 2 ≤ g a := hg a (Finset.mem_insert_self a s)
        have hih := ih hs fun x hx => hg x (Finset.mem_insert_of_mem hx)
        have hp2 := two_le_prod_h s g hs fun x hx => hg x (Finset.mem_insert_of_mem hx)
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simp

-- Helper: if prime `p ∣ s.lcm g` (`g x ≠ 0`), some `x ∈ s` has `p ^ v_p(s.lcm g) ∣ g x`.
private theorem exists_pow_factorization_lcm_dvd_h {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℕ) (hg_ne : ∀ x ∈ s, g x ≠ 0) (p : ℕ) (hp : Nat.Prime p)
    (hpd : p ∣ s.lcm g) : ∃ x ∈ s, p ^ ((s.lcm g).factorization p) ∣ g x := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.lcm_empty] at hpd
      exact False.elim (hp.not_dvd_one hpd)
  | @insert a s ha ih =>
      have ha_ne : g a ≠ 0 := hg_ne a (Finset.mem_insert_self a s)
      have hs_ne : ∀ x ∈ s, g x ≠ 0 := fun x hx => hg_ne x (Finset.mem_insert_of_mem hx)
      have hslcm_ne : s.lcm g ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs_ne
      have hlcm_eq : GCDMonoid.lcm (g a) (s.lcm g) = Nat.lcm (g a) (s.lcm g) := rfl
      rw [Finset.lcm_insert, hlcm_eq] at hpd ⊢
      rw [Nat.factorization_lcm ha_ne hslcm_ne, Finsupp.sup_apply]
      rcases le_total ((g a).factorization p) ((s.lcm g).factorization p) with hle | hlt
      · rw [sup_eq_right.mpr hle]
        have hpos : 1 ≤ (s.lcm g).factorization p := by
          have h0 := hp.factorization_pos_of_dvd (Nat.lcm_ne_zero ha_ne hslcm_ne) hpd
          rwa [Nat.factorization_lcm ha_ne hslcm_ne, Finsupp.sup_apply,
            sup_eq_right.mpr hle] at h0
        have hps : p ∣ s.lcm g := by
          simpa [pow_one] using (hp.pow_dvd_iff_le_factorization hslcm_ne).mpr hpos
        obtain ⟨x, hx, hxd⟩ := ih hs_ne hps
        exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩
      · rw [sup_eq_left.mpr hlt]
        exact ⟨a, Finset.mem_insert_self a s,
          (hp.pow_dvd_iff_le_factorization ha_ne).mpr le_rfl⟩

-- Helper: any subset `Q` of prime factors of an LCM in `landauTupleSet n` satisfies
-- `∑ p ∈ Q, p ^ M.factorization p ≤ n`.
private theorem sum_prime_powers_le_of_lcm_h {n : ℕ} {f : Fin n → Fin (n + 1)}
    (hf : f ∈ landauTupleSet n) :
    let M := Finset.univ.lcm fun i : Fin n => max 1 (f i).val
    ∀ Q ⊆ M.primeFactors, (∑ p ∈ Q, p ^ M.factorization p) ≤ n := by
  intro M Q hQM
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hM1 : M = 1 := by simp [M]
    have hQ0 : Q = ∅ := by simpa [hM1] using hQM
    simp [hQ0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hg_ne : ∀ i : Fin n, max 1 (f i).val ≠ 0 := fun i => by omega
  have hM_ne : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => hg_ne i
  have hpick : ∀ p : Q, ∃ i : Fin n, p.1 ^ M.factorization p.1 ∣ max 1 (f i).val := fun p => by
    have hm := Nat.mem_primeFactors.mp (hQM p.2)
    obtain ⟨i, _, hi⟩ := exists_pow_factorization_lcm_dvd_h Finset.univ (fun i => max 1 (f i).val)
      (fun i _ => hg_ne i) p.1 hm.1 hm.2.1
    exact ⟨i, hi⟩
  let pick : ℕ → Fin n := fun p =>
    if hp : p ∈ Q then Classical.choose (hpick ⟨p, hp⟩) else ⟨0, hn_pos⟩
  have hpick_dvd : ∀ p ∈ Q, p ^ M.factorization p ∣ max 1 (f (pick p)).val := fun p hp => by
    simp only [pick, hp, ↓reduceDIte]
    exact Classical.choose_spec (hpick ⟨p, hp⟩)
  have hfb : (∑ i : Fin n, ∑ p ∈ Q with pick p = i, p ^ M.factorization p) =
      ∑ p ∈ Q, p ^ M.factorization p :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
      (fun p => p ^ M.factorization p)
  rw [← hfb]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (Finset.mem_filter.mp hf).2
  let Qi := Q.filter fun p => pick p = i
  by_cases hne : Qi.Nonempty
  · have hQi_pow2 : ∀ p ∈ Qi, 2 ≤ p ^ M.factorization p := fun p hp => by
      have hpm := Nat.mem_primeFactors.mp (hQM (Finset.mem_filter.mp hp).1)
      have hexp : 1 ≤ M.factorization p := hpm.1.factorization_pos_of_dvd hM_ne hpm.2.1
      exact hpm.1.two_le.trans (Nat.le_self_pow (by omega) p)
    have hQi_cop : ∀ p₁ ∈ Qi, ∀ p₂ ∈ Qi, p₁ ≠ p₂ →
        Nat.Coprime (p₁ ^ M.factorization p₁) (p₂ ^ M.factorization p₂) := by
      intro p₁ hp₁ p₂ hp₂ hne12
      exact Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hQM (Finset.mem_filter.mp hp₁).1))
        (Nat.prime_of_mem_primeFactors (hQM (Finset.mem_filter.mp hp₂).1)) hne12
    have hQi_dvd : (∏ p ∈ Qi, p ^ M.factorization p) ∣ max 1 (f i).val :=
      prod_dvd_of_coprime_h Qi (fun p => p ^ M.factorization p) (max 1 (f i).val) hQi_cop
        fun p hp => by
          have := hpick_dvd p (Finset.mem_filter.mp hp).1
          rwa [(Finset.mem_filter.mp hp).2] at this
    have hfi_ge2 : 2 ≤ max 1 (f i).val := by
      obtain ⟨p₀, hp₀⟩ := hne
      have hd0 := hpick_dvd p₀ (Finset.mem_filter.mp hp₀).1
      rw [(Finset.mem_filter.mp hp₀).2] at hd0
      exact (hQi_pow2 p₀ hp₀).trans (Nat.le_of_dvd (by omega) hd0)
    have hfi_eq : max 1 (f i).val = (f i).val := by omega
    calc
      ∑ p ∈ Qi, p ^ M.factorization p ≤ ∏ p ∈ Qi, p ^ M.factorization p :=
        sum_le_prod_of_two_le_h Qi _ hne hQi_pow2
      _ ≤ max 1 (f i).val := Nat.le_of_dvd (by omega) hQi_dvd
      _ = (f i).val := hfi_eq
  · have h_empty : Qi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [Qi, h_empty]

-- Elementary exponential beats cube bound: for `m ≥ 10`, `m ^ 3 ≤ 2 ^ m`.
private theorem cube_le_two_pow {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hstep : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
      calc
        (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
        _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left hstep _
        _ = 2 * m ^ 3 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']

/-- Pure-`ℕ` subexponential upper bound on Landau's `F(n)`: for every `k`,
`(landauF n) ^ k ≤ 2 ^ n` for all sufficiently large `n`. -/
theorem landauF_subexponential (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → landauF n ^ k ≤ 2 ^ n := by
  by_cases hk0 : k = 0
  · exact ⟨0, fun n _ => by subst hk0; simp [Nat.one_le_pow]⟩
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let C : ℕ := 32 * k ^ 2
  let U : ℕ := max 11 (C + 1)
  refine ⟨2 ^ U, fun n hn => ?_⟩
  have hn_ge2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 11)
    ((Nat.pow_le_pow_right (by decide) (le_max_left 11 _)).trans hn)
  let L : ℕ := Nat.clog 2 n
  have hU_lt_L : U - 1 < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    ((Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : U - 1 < U)).trans_le hn)
  have hCL_lt : C * (L - 1) ^ 2 < n := calc
    C * (L - 1) ^ 2 ≤ (L - 1) * (L - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (L - 1) ^ 3 := by ring
    _ ≤ 2 ^ (L - 1) := cube_le_two_pow (by omega)
    _ < n := Nat.pow_pred_clog_lt_self (by decide) hn_ge2
  have h8kL : 8 * k ^ 2 * L ^ 2 ≤ n := by
    have hL2 : L ≤ 2 * (L - 1) := by omega
    have hmul : 8 * k ^ 2 * L ^ 2 ≤ C * (L - 1) ^ 2 := by
      calc 8 * k ^ 2 * L ^ 2 ≤ 8 * k ^ 2 * (2 * (L - 1)) ^ 2 := by gcongr
        _ = C * (L - 1) ^ 2 := by dsimp only [C]; ring
    exact (hmul.trans_lt hCL_lt).le
  let obj : (Fin n → Fin (n + 1)) → ℕ :=
    fun g => Finset.univ.lcm fun i : Fin n => max 1 (g i).val
  have hf_bd : ∀ f ∈ landauTupleSet n, obj f ^ k ≤ 2 ^ n := by
    intro f hf
    let M := obj f
    have hM_ne : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => by omega
    let B : ℕ := 4 * k * L
    have hL_pos : 1 ≤ L := by omega
    have hB_pos : 1 ≤ B := by dsimp only [B]; nlinarith
    let Q_lo := M.primeFactors.filter (· ≤ B)
    let Q_hi := M.primeFactors.filter (fun p => ¬p ≤ B)
    have hM_split : M = (∏ p ∈ Q_lo, p ^ M.factorization p) *
        (∏ p ∈ Q_hi, p ^ M.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM_ne, Finsupp.prod,
        Nat.support_factorization]
      exact (Finset.prod_filter_mul_prod_filter_not M.primeFactors (· ≤ B) _).symm
    have hn_le_powL : n ≤ 2 ^ L := Nat.le_pow_clog (by decide) n
    have hQlo_card : Q_lo.card ≤ B := by
      have hsub : Q_lo ⊆ Finset.Icc 1 B := fun p hp => by
        rw [Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp.1).pos, hp.2⟩
      exact (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 B)
    have h_le_n : ∀ p ∈ M.primeFactors, p ^ M.factorization p ≤ n := fun p hp => by
      simpa using sum_prime_powers_le_of_lcm_h hf {p} (Finset.singleton_subset_iff.mpr hp)
    have hprod_lo : (∏ p ∈ Q_lo, p ^ M.factorization p) ≤ 2 ^ (4 * k * L ^ 2) := calc
      ∏ p ∈ Q_lo, p ^ M.factorization p ≤ ∏ _p ∈ Q_lo, n :=
        Finset.prod_le_prod fun p hp => h_le_n p (Finset.mem_filter.mp hp).1
      _ = n ^ Q_lo.card := by simp
      _ ≤ n ^ B := Nat.pow_le_pow_right (by omega) hQlo_card
      _ ≤ (2 ^ L) ^ B := Nat.pow_le_pow_left hn_le_powL B
      _ = 2 ^ (4 * k * L ^ 2) := by rw [← pow_mul]; congr 1; dsimp only [B]; ring
    let r : ℕ := Q_hi.card
    have hrB : r * B ≤ n := calc
      r * B = ∑ _p ∈ Q_hi, B := by simp [r]
      _ ≤ ∑ p ∈ Q_hi, p ^ M.factorization p := Finset.sum_le_sum fun p hp => by
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hpm := Nat.mem_primeFactors.mp hp_mem
          have hexp : 1 ≤ M.factorization p := hpm.1.factorization_pos_of_dvd hM_ne hpm.2.1
          have hBp : B ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
          exact hBp.trans (Nat.le_self_pow (by omega) p)
      _ ≤ n := sum_prime_powers_le_of_lcm_h hf Q_hi (Finset.filter_subset _ _)
    have hprod_hi : (∏ p ∈ Q_hi, p ^ M.factorization p) ≤ 2 ^ (L * r) := calc
      ∏ p ∈ Q_hi, p ^ M.factorization p ≤ ∏ _p ∈ Q_hi, n :=
        Finset.prod_le_prod fun p hp => h_le_n p (Finset.mem_filter.mp hp).1
      _ = n ^ r := by simp [r]
      _ ≤ (2 ^ L) ^ r := Nat.pow_le_pow_left hn_le_powL r
      _ = 2 ^ (L * r) := by rw [← pow_mul]
    have hexp_le : k * (4 * k * L ^ 2 + L * r) ≤ n := by
      have h4 : 4 * (k * (4 * k * L ^ 2 + L * r)) ≤ 3 * n := calc
        4 * (k * (4 * k * L ^ 2 + L * r)) = 2 * (8 * k ^ 2 * L ^ 2) + r * B := by
          dsimp only [B]; ring
        _ ≤ 2 * n + n := Nat.add_le_add (Nat.mul_le_mul_left 2 h8kL) hrB
        _ = 3 * n := by ring
      omega
    calc
      M ^ k = (∏ p ∈ Q_lo, p ^ M.factorization p) ^ k *
          (∏ p ∈ Q_hi, p ^ M.factorization p) ^ k := by
        conv_lhs => rw [hM_split, mul_pow]
      _ ≤ (2 ^ (4 * k * L ^ 2)) ^ k * (2 ^ (L * r)) ^ k :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hprod_lo k) (Nat.pow_le_pow_left hprod_hi k)
      _ = 2 ^ (k * (4 * k * L ^ 2 + L * r)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hexp_le
  have hsup_bd : (landauTupleSet n).sup obj ^ k ≤ 2 ^ n := by
    by_cases hne : (landauTupleSet n).Nonempty
    · obtain ⟨f, hf, hsup⟩ := Finset.exists_mem_eq_sup (landauTupleSet n) hne obj
      rw [hsup]
      exact hf_bd f hf
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
      change (0 : ℕ) ^ k ≤ 2 ^ n
      rw [Nat.zero_pow hk_pos]
      exact Nat.zero_le _
  unfold landauF
  change max 1 ((landauTupleSet n).sup obj) ^ k ≤ 2 ^ n
  rcases le_total 1 ((landauTupleSet n).sup obj) with hge | hle
  · rwa [max_eq_right hge]
  · rw [max_eq_left hle]; simp [Nat.one_le_pow]

-- Helper: all primes `< 2 * m + 1` have product `≤ landauG n` whenever `n ≥ 4 * m ^ 2`.
private theorem prod_primes_le_landauG {m n : ℕ} (hm : 1 ≤ m) (hn : 4 * m ^ 2 ≤ n) :
    (∏ p ∈ (Finset.range (2 * m + 1)).filter Nat.Prime, p) ≤ landauG n := by
  let Pm := (Finset.range (2 * m + 1)).filter Nat.Prime
  let k := Nat.count Nat.Prime (2 * m + 1)
  have hk_card : k = Pm.card := Nat.count_eq_card_filter_range (p := Nat.Prime) (2 * m + 1)
  have h_le_2m1 : ∀ i < k, nthPrime i < 2 * m + 1 := fun i hi => by
    by_contra hge
    have hcnt := Nat.count_monotone Nat.Prime (by omega : 2 * m + 1 ≤ nthPrime i)
    rw [show Nat.count Nat.Prime (nthPrime i) = i from
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i] at hcnt
    omega
  have hk_img : Pm = (Finset.range k).image nthPrime := by
    ext p
    simp only [Pm, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hp_lt, hp⟩
      have hp_rng : p ∈ Set.range nthPrime := by
        rw [show Set.range nthPrime = { q | Nat.Prime q } from
          Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
        exact hp
      obtain ⟨i, rfl⟩ := hp_rng
      refine ⟨i, ?_, rfl⟩
      by_contra hge
      have hcnt_p := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
      have hlt : i < k := calc
        i = Nat.count Nat.Prime (nthPrime i) := hcnt_p.symm
        _ < Nat.count Nat.Prime (nthPrime i + 1) :=
          Nat.count_lt_count_succ_iff.mpr (nthPrime_prime i)
        _ ≤ k := Nat.count_monotone Nat.Prime (by omega)
      exact hge hlt
    · rintro ⟨i, hi, rfl⟩
      exact ⟨h_le_2m1 i hi, nthPrime_prime i⟩
  have hPm_card : Pm.card ≤ 2 * m := by
    have hsub : Pm ⊆ Finset.Icc 1 (2 * m) := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.pos, by omega⟩
    exact (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 (2 * m))
  have hsum_k : (∑ i ∈ Finset.range k, nthPrime i) ≤ n := by
    have hsum_eq : (∑ i ∈ Finset.range k, nthPrime i) = ∑ p ∈ Pm, p := by
      rw [hk_img, Finset.sum_image fun i _ j _ hij => nthPrime_strictMono.injective hij]
    rw [hsum_eq]
    calc
      ∑ p ∈ Pm, p ≤ ∑ _p ∈ Pm, (2 * m) := Finset.sum_le_sum fun p hp => by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
      _ = Pm.card * (2 * m) := by simp
      _ ≤ (2 * m) * (2 * m) := Nat.mul_le_mul_right _ hPm_card
      _ = 4 * m ^ 2 := by ring
      _ ≤ n := hn
  have hk_le_n : k ≤ n := by
    have : Pm.card ≤ 4 * m ^ 2 := calc
      Pm.card ≤ 2 * m := hPm_card
      _ ≤ (2 * m) * (2 * m) := Nat.le_mul_of_pos_right _ (by omega)
      _ = 4 * m ^ 2 := by ring
    omega
  have hk_le_pre : k ≤ landauGPrefixLen n := Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_n), hsum_k⟩)
  change (∏ p ∈ Pm, p) ≤ landauG n
  rw [hk_img, Finset.prod_image fun i _ j _ hij => nthPrime_strictMono.injective hij]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hk_le_pre)
    fun i _ _ => (nthPrime_prime i).one_le

/-- Pure-`ℕ` exponential-in-`√n` lower bound on `landauG n`:
for all sufficiently large `n`, `2 ^ (Nat.sqrt (n / 4)) ≤ landauG n`. -/
theorem landauG_exp_sqrt_lb :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ (Nat.sqrt (n / 4)) ≤ landauG n := by
  let M₀ : ℕ := 2 ^ 65
  refine ⟨4 * M₀ ^ 2, fun n hn => ?_⟩
  let m : ℕ := Nat.sqrt (n / 4)
  have hm_ge : M₀ ≤ m := Nat.le_sqrt.mpr (by
    have hsq : 4 * (M₀ * M₀) = 4 * M₀ ^ 2 := by ring
    omega)
  have hm_pos : 1 ≤ m := le_trans (by decide : 1 ≤ 2 ^ 65) hm_ge
  have h4m_le_n : 4 * m ^ 2 ≤ n := by
    have hsq : m ^ 2 ≤ n / 4 := Nat.sqrt_le' (n / 4)
    omega
  have hG_lb := prod_primes_le_landauG hm_pos h4m_le_n
  let Pm := (Finset.range (2 * m + 1)).filter Nat.Prime
  let s : ℕ := Nat.sqrt (2 * m)
  have h_cb := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at h_cb
  have h_split : (2 * m).choose m ≤ (2 * m) ^ s * ∏ p ∈ Pm, p := by
    rw [← Nat.prod_pow_factorization_choose (2 * m) m (by omega),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * m + 1)) (· ≤ s)]
    have h_filt_eq : ∀ Q : Finset ℕ,
        (∏ p ∈ Q, p ^ ((2 * m).choose m).factorization p) =
          ∏ p ∈ Q.filter Nat.Prime, p ^ ((2 * m).choose m).factorization p := fun Q => by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
      have hnp : ¬p.Prime := fun hpr => hpnot (Finset.mem_filter.mpr ⟨hp, hpr⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    let Psmall := ((Finset.range (2 * m + 1)).filter (· ≤ s)).filter Nat.Prime
    let Pbig := ((Finset.range (2 * m + 1)).filter fun p => ¬p ≤ s).filter Nat.Prime
    have h1 : (∏ p ∈ Psmall, p ^ ((2 * m).choose m).factorization p) ≤ (2 * m) ^ s := by
      have hcard : Psmall.card ≤ s := by
        have hsub : Psmall ⊆ Finset.Icc 1 s := fun p hp => by
          have hp1 := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨hp1.2.pos, (Finset.mem_filter.mp hp1.1).2⟩
        exact (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 s)
      calc
        ∏ p ∈ Psmall, p ^ ((2 * m).choose m).factorization p ≤ ∏ _p ∈ Psmall, (2 * m) :=
          Finset.prod_le_prod fun _ _ => Nat.pow_factorization_choose_le (by omega)
        _ = (2 * m) ^ Psmall.card := by simp
        _ ≤ (2 * m) ^ s := Nat.pow_le_pow_right (by omega) hcard
    have h2 : (∏ p ∈ Pbig, p ^ ((2 * m).choose m).factorization p) ≤ ∏ p ∈ Pm, p := by
      have hle_p : (∏ p ∈ Pbig, p ^ ((2 * m).choose m).factorization p) ≤ ∏ p ∈ Pbig, p :=
        Finset.prod_le_prod fun p hp => by
          have hp1 := Finset.mem_filter.mp hp
          have hp_gt : s < p := by have := (Finset.mem_filter.mp hp1.1).2; omega
          have hexp1 : ((2 * m).choose m).factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp_gt)
          calc
            p ^ ((2 * m).choose m).factorization p ≤ p ^ 1 :=
              Nat.pow_le_pow_right hp1.2.pos hexp1
            _ = p := pow_one p
      have hsub : Pbig ⊆ Pm := fun p hp => by
        have hp1 := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1.1).1, hp1.2⟩
      exact hle_p.trans (Finset.prod_le_prod_of_subset_of_one_le hsub
        fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
    rw [h_filt_eq ((Finset.range (2 * m + 1)).filter (· ≤ s)),
      h_filt_eq ((Finset.range (2 * m + 1)).filter fun p => ¬p ≤ s)]
    exact Nat.mul_le_mul h1 h2
  let L : ℕ := Nat.clog 2 (2 * m + 1)
  have h66_lt_L : 66 < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by
    calc 2 ^ 66 = 2 * 2 ^ 65 := by ring
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm_ge
      _ < 2 * m + 1 := Nat.lt_succ_self _)
  have h16L2 : 16 * L ^ 2 ≤ 2 * m := by
    have hpow : 64 * (L - 1) ^ 2 < 2 * m + 1 := calc
      64 * (L - 1) ^ 2 ≤ (L - 1) * (L - 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (L - 1) ^ 3 := by ring
      _ ≤ 2 ^ (L - 1) := cube_le_two_pow (by omega)
      _ < 2 * m + 1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    have hL2 : L ≤ 2 * (L - 1) := by omega
    calc 16 * L ^ 2 ≤ 16 * (2 * (L - 1)) ^ 2 := by gcongr
      _ = 64 * (L - 1) ^ 2 := by ring
      _ ≤ 2 * m := by omega
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : (s + 1) ^ 2 ≤ 8 * m := by
    have h_sqrt : s ^ 2 ≤ 2 * m := Nat.sqrt_le' (2 * m)
    have h4s : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    omega
  have hLs_le_m : L * (s + 1) ≤ m := by
    have hsq : (L * (s + 1)) ^ 2 ≤ m ^ 2 := calc
      (L * (s + 1)) ^ 2 = L ^ 2 * (s + 1) ^ 2 := by ring
      _ ≤ L ^ 2 * (8 * m) := Nat.mul_le_mul_left _ hs_sq
      _ = (8 * L ^ 2) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
      _ = m ^ 2 := by ring
    by_contra hgt
    have hlt : m < L * (s + 1) := by omega
    nlinarith
  have h_small_le_2m : (2 * m + 1) * (2 * m) ^ s ≤ 2 ^ m := by
    have h2L : 2 * m + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide) (2 * m + 1)
    calc
      (2 * m + 1) * (2 * m) ^ s ≤ (2 ^ L) * (2 ^ L) ^ s :=
        Nat.mul_le_mul h2L (Nat.pow_le_pow_left (le_trans (Nat.le_succ _) h2L) s)
      _ = 2 ^ (L * (s + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hLs_le_m
  have h_4m_le : 2 ^ m * 2 ^ m ≤ 2 ^ m * landauG n := calc
    2 ^ m * 2 ^ m = 4 ^ m := by rw [← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]; congr 1; ring
    _ ≤ (2 * m + 1) * (2 * m).choose m := h_cb
    _ ≤ (2 * m + 1) * ((2 * m) ^ s * ∏ p ∈ Pm, p) := Nat.mul_le_mul_left _ h_split
    _ = ((2 * m + 1) * (2 * m) ^ s) * (∏ p ∈ Pm, p) := by ring
    _ ≤ 2 ^ m * landauG n := Nat.mul_le_mul h_small_le_2m hG_lb
  exact Nat.le_of_mul_le_mul_left h_4m_le (pow_pos (by decide) m)

/-- Pure-`ℕ` superpolynomial lower bound on `landauG n`: for every `k`,
`n ^ k ≤ landauG n` for all sufficiently large `n`. -/
theorem landauG_superpolynomial (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ k ≤ landauG n := by
  obtain ⟨N₀, hG_sqrt⟩ := landauG_exp_sqrt_lb
  let U : ℕ := max 10 (8 * k)
  let M : ℕ := 2 ^ (U + 1)
  refine ⟨max N₀ (4 * M ^ 2), fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 4 * M ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  let m : ℕ := Nat.sqrt (n / 4)
  have hm_ge_M : M ≤ m := Nat.le_sqrt.mpr (by
    have hsq : 4 * (M * M) = 4 * M ^ 2 := by ring
    omega)
  have hn_lt : n < 16 * m ^ 2 := by
    have hlt : n / 4 < (m + 1) ^ 2 := Nat.lt_succ_sqrt' (n / 4)
    have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) hm_ge_M
    have hm2 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    omega
  let L : ℕ := Nat.clog 2 m
  let u : ℕ := L - 1
  have hU_lt_L : U < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    ((Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self U)).trans_le hm_ge_M)
  have hm_le_pow : m ≤ 2 ^ (u + 1) := by
    have : L = u + 1 := by omega
    rw [← this]
    exact Nat.le_pow_clog (by decide) m
  have h2u_lt_m : 2 ^ u < m := Nat.pow_pred_clog_lt_self (by decide) (by
    calc 1 < 2 ^ 11 := by decide
      _ ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ m := hm_ge_M)
  have hexp : 6 * k + 2 * k * u ≤ m := by
    have hu_10 : 10 ≤ u := by omega
    have hu_8k : 8 * k ≤ u := by omega
    have h6u : 6 * k ≤ 6 * k * u := Nat.le_mul_of_pos_right _ (by omega)
    have hu2 : 8 * k * u ≤ u ^ 2 := calc
      8 * k * u ≤ u * u := Nat.mul_le_mul_right u hu_8k
      _ = u ^ 2 := by ring
    have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith
    have hcube := (cube_le_two_pow hu_10).trans h2u_lt_m.le
    calc
      6 * k + 2 * k * u ≤ 6 * k * u + 2 * k * u := Nat.add_le_add_right h6u _
      _ = 8 * k * u := by ring
      _ ≤ u ^ 2 := hu2
      _ ≤ u ^ 3 := hu3
      _ ≤ m := hcube
  calc
    n ^ k ≤ (16 * m ^ 2) ^ k := Nat.pow_le_pow_left hn_lt.le k
    _ ≤ (2 ^ 4 * (2 ^ (u + 1)) ^ 2) ^ k := Nat.pow_le_pow_left
      (Nat.mul_le_mul (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hm_le_pow 2)) k
    _ = 2 ^ (6 * k + 2 * k * u) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ landauG n := hG_sqrt n hn0

/-! ## Section 2: Repaired Theorem 4 (`[KMW24-E2]` & `[KMW24-E4]`) -/

/-- Witness `(≤ n + 1)`-state unary XNFA for Repaired Theorem 4: start state `none` branching into
`r = landauGPrefixLen n` disjoint prime cycles `nthPrime i`, accepting `a^z` (`z ≥ 1`) iff `z` is
divisible by a unique `nthPrime i` (`i < r`). -/
noncomputable def witnessXNFA (n : ℕ) :
    UnaryXNFA (Option (Σ i : Fin (landauGPrefixLen n), Fin (nthPrime i.val))) where
  start := none
  step q q' :=
    match q, q' with
    | none, some ⟨_, h⟩ => decide (h.val = 0)
    | some ⟨i, h⟩, some ⟨i', h'⟩ =>
        if _ : i = i' then decide (h'.val = (h.val + 1) % nthPrime i.val) else false
    | _, none => false
  accept q :=
    match q with
    | none => false
    | some ⟨i, h⟩ => decide (h.val + 1 = nthPrime i.val)

/-- State bound for `witnessXNFA n`: at most `n + 1` states. -/
theorem witnessXNFA_card (n : ℕ) :
    Fintype.card (Option (Σ i : Fin (landauGPrefixLen n), Fin (nthPrime i.val))) ≤ n + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  have := (landauGPrefixLen_spec n).2
  omega

-- Helper: unique path inside cycle `i` of `witnessXNFA n`.
private theorem witnessXNFA_pathCount_some (n : ℕ) (i : Fin (landauGPrefixLen n))
    (h : Fin (nthPrime i.val)) (k : ℕ)
    (q' : Option (Σ j : Fin (landauGPrefixLen n), Fin (nthPrime j.val))) :
    (witnessXNFA n).pathCount (some ⟨i, h⟩) k q' =
      if q' = some ⟨i, ⟨(h.val + k) % nthPrime i.val,
          Nat.mod_lt _ (nthPrime_prime i.val).pos⟩⟩ then 1 else 0 := by
  induction k generalizing h with
  | zero =>
      simp only [UnaryXNFA.pathCount_zero, Nat.add_zero, Nat.mod_eq_of_lt h.isLt, Fin.eta]
      by_cases hq : q' = some ⟨i, h⟩
      · subst hq; simp
      · simp [hq, Ne.symm hq]
  | succ k ih =>
      rw [UnaryXNFA.pathCount_succ]
      let nxt : Option (Σ j : Fin (landauGPrefixLen n), Fin (nthPrime j.val)) :=
        some ⟨i, ⟨(h.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_prime i.val).pos⟩⟩
      rw [Finset.sum_eq_single nxt]
      · have hst : (witnessXNFA n).step (some ⟨i, h⟩) nxt = true := by
          simp [nxt, witnessXNFA]
        simp only [hst, ↓reduceIte]
        rw [ih ⟨(h.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_prime i.val).pos⟩]
        have hfin : (⟨((h.val + 1) % nthPrime i.val + k) % nthPrime i.val,
              Nat.mod_lt _ (nthPrime_prime i.val).pos⟩ : Fin (nthPrime i.val)) =
            ⟨(h.val + (k + 1)) % nthPrime i.val,
              Nat.mod_lt _ (nthPrime_prime i.val).pos⟩ := Fin.ext (by
          simp only [Nat.mod_add_mod]
          congr 1
          omega)
        rw [hfin]
      · intro r _ hr
        rcases r with _ | ⟨j, h'⟩
        · simp [witnessXNFA]
        · by_cases hij : i = j
          · subst hij
            have hval : h'.val ≠ (h.val + 1) % nthPrime i.val := fun heq =>
              hr (by congr 1; congr 1; ext; exact heq)
            simp [witnessXNFA, hval]
          · simp [witnessXNFA, hij]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))

-- Helper: for `p ≥ 2`, `k % p + 1 = p ↔ p ∣ k + 1`.
private theorem mod_add_one_eq_iff_dvd {p k : ℕ} (hp : 2 ≤ p) :
    k % p + 1 = p ↔ p ∣ k + 1 := by
  constructor
  · intro h
    have hdiv := Nat.div_add_mod k p
    have hmul : p * (k / p + 1) = p * (k / p) + p := by ring
    exact ⟨k / p + 1, by omega⟩
  · rintro ⟨q, hq⟩
    have hq1 : 1 ≤ q := by nlinarith
    have hk : k = p * (q - 1) + (p - 1) := by
      have hpq : p * q = p * (q - 1) + p := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    omega

/-- Exact accepting path count of `witnessXNFA n` on length `k + 1`:
counts indices `i < landauGPrefixLen n` with `nthPrime i ∣ k + 1`. -/
theorem witnessXNFA_acceptPathCount_succ (n k : ℕ) :
    (witnessXNFA n).acceptPathCount (k + 1) =
      ∑ i : Fin (landauGPrefixLen n), if nthPrime i.val ∣ k + 1 then 1 else 0 := by
  let Q := Option (Σ i : Fin (landauGPrefixLen n), Fin (nthPrime i.val))
  unfold UnaryXNFA.acceptPathCount
  rw [UnaryXNFA.acceptPathCountFrom_succ, show (witnessXNFA n).start = none from rfl,
    Fintype.sum_option]
  have hnone : (if (witnessXNFA n).step none none = true then
      (witnessXNFA n).acceptPathCountFrom none k else 0) = 0 := by simp [witnessXNFA]
  rw [hnone, Nat.zero_add, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  let h₀ : Fin (nthPrime i.val) := ⟨0, (nthPrime_prime i.val).pos⟩
  rw [Finset.sum_eq_single h₀]
  · have hst : (witnessXNFA n).step none (some ⟨i, h₀⟩) = true := by simp [witnessXNFA, h₀]
    simp only [hst, ↓reduceIte]
    unfold UnaryXNFA.acceptPathCountFrom
    let target : Q := some ⟨i, ⟨k % nthPrime i.val, Nat.mod_lt _ (nthPrime_prime i.val).pos⟩⟩
    rw [Finset.sum_eq_single target]
    · rw [witnessXNFA_pathCount_some]
      have hacc_iff : ((witnessXNFA n).accept target = true) ↔ nthPrime i.val ∣ k + 1 := by
        simp [target, witnessXNFA, mod_add_one_eq_iff_dvd (nthPrime_prime i.val).two_le]
      simp only [target, h₀, Nat.zero_add, ↓reduceIte, hacc_iff]
    · intro q' _ hne
      rw [witnessXNFA_pathCount_some]
      have hne' : q' ≠ some ⟨i, ⟨(h₀.val + k) % nthPrime i.val,
          Nat.mod_lt _ (nthPrime_prime i.val).pos⟩⟩ := by
        simpa only [h₀, Nat.zero_add] using hne
      simp [hne']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro h _ hne
    have hv : h.val ≠ 0 := fun heq => hne (Fin.ext heq)
    simp [witnessXNFA, hv]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

-- Helper: `witnessXNFA n` accepts `z ≥ 1` when uniquely divisible by `nthPrime i₀`.
private theorem witnessXNFA_accepts_unique {n k : ℕ} {i₀ : Fin (landauGPrefixLen n)}
    (hd : nthPrime i₀.val ∣ k + 1)
    (huniq : ∀ j : Fin (landauGPrefixLen n), nthPrime j.val ∣ k + 1 → j = i₀) :
    (witnessXNFA n).acceptsLen (k + 1) = true := by
  unfold UnaryXNFA.acceptsLen
  rw [witnessXNFA_acceptPathCount_succ, Finset.sum_eq_single i₀]
  · simp [hd]
  · intro j _ hj
    have hnot : ¬nthPrime j.val ∣ k + 1 := fun h => hj (huniq j h)
    simp [hnot]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

-- Helper: `witnessXNFA n` rejects `z ≥ 1` when divisible by two distinct `nthPrime` factors.
private theorem witnessXNFA_rejects_two {n k : ℕ} {i j : Fin (landauGPrefixLen n)}
    (hij : i ≠ j) (hi : nthPrime i.val ∣ k + 1) (hj : nthPrime j.val ∣ k + 1) :
    (witnessXNFA n).acceptsLen (k + 1) = false := by
  unfold UnaryXNFA.acceptsLen
  rw [witnessXNFA_acceptPathCount_succ, decide_eq_false_iff_not]
  have hge2 : 2 ≤ ∑ t : Fin (landauGPrefixLen n), if nthPrime t.val ∣ k + 1 then 1 else 0 := by
    have hsub : ({i, j} : Finset (Fin (landauGPrefixLen n))) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun t : Fin (landauGPrefixLen n) => if nthPrime t.val ∣ k + 1 then 1 else 0)
      hsub fun _ _ _ => Nat.zero_le _
    rw [Finset.sum_pair hij] at hle
    simp only [hi, hj, ↓reduceIte] at hle
    exact le_trans (by decide : 2 ≤ 1 + 1) hle
  omega

-- Helper: `witnessXNFA n` rejects `z ≥ 1` when divisible by no `nthPrime` factor `< r`.
private theorem witnessXNFA_rejects_none {n k : ℕ}
    (hnone : ∀ i : Fin (landauGPrefixLen n), ¬nthPrime i.val ∣ k + 1) :
    (witnessXNFA n).acceptsLen (k + 1) = false := by
  unfold UnaryXNFA.acceptsLen
  rw [witnessXNFA_acceptPathCount_succ, Finset.sum_eq_zero]
  · decide
  · intro i _; simp [hnone i]

/-- **Repaired Theorem 4 (`[KMW24-E2]` & `[KMW24-E4]`, Chrobak Form):**
Every `ChrobakNormalFormXNFA` whose NFA language matches `witnessXNFA n` has at least
`landauG n` states. -/
theorem theorem4_chrobak_nfa_lb (n : ℕ) (C : ChrobakNormalFormXNFA)
    (heq : ∀ z : ℕ, C.toUnaryXNFA.nfaAcceptsLen z = (witnessXNFA n).acceptsLen z) :
    landauG n ≤ Fintype.card (ChrobakState C.tailLen C.cycles) := by
  by_contra hlt
  push Not at hlt
  rw [chrobakState_card] at hlt
  let r := landauGPrefixLen n
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    have hG1 : landauG n = 1 := by
      dsimp only [r] at hr'
      rw [landauG, hr']
      simp
    omega
  let i₀ : Fin r := ⟨0, hr_pos⟩
  let p₀ := nthPrime 0
  let z₀ := (C.tailLen + 1) * landauG n + p₀
  have hz₀_pos : 1 ≤ z₀ := by
    have : 2 ≤ p₀ := (nthPrime_prime 0).two_le
    omega
  have hz₀_gt : C.tailLen < z₀ := by
    have := landauG_pos n
    dsimp only [z₀]
    nlinarith
  have hp₀_dvd_z₀ : p₀ ∣ z₀ := by
    have hp₀_dvd_G : p₀ ∣ landauG n :=
      Finset.dvd_prod_of_mem nthPrime (Finset.mem_range.mpr hr_pos)
    exact Nat.dvd_add (dvd_mul_of_dvd_right hp₀_dvd_G _) dvd_rfl
  have hother_not_dvd : ∀ j : Fin r, j ≠ i₀ → ¬nthPrime j.val ∣ z₀ := by
    intro j hj hd
    have hpj_dvd_G : nthPrime j.val ∣ landauG n :=
      Finset.dvd_prod_of_mem nthPrime (Finset.mem_range.mpr j.isLt)
    have hpj_dvd_p₀ : nthPrime j.val ∣ p₀ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hpj_dvd_G _)).mp hd
    have heq_p := (Nat.prime_dvd_prime_iff_eq (nthPrime_prime j.val) (nthPrime_prime 0)).mp
      hpj_dvd_p₀
    exact hj (Fin.ext (nthPrime_strictMono.injective heq_p))
  have hw_z₀ : (witnessXNFA n).acceptsLen z₀ = true := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z₀ ≠ 0)
    have hk' : z₀ = k + 1 := hk
    rw [hk']
    exact witnessXNFA_accepts_unique (n := n) (k := k) (i₀ := i₀) (by rwa [← hk']) fun j hj => by
      by_contra hne
      exact hother_not_dvd j hne (by rwa [hk'])
  have hC_z₀ : C.toUnaryXNFA.nfaAcceptsLen z₀ = true := (heq z₀).trans hw_z₀
  unfold UnaryXNFA.nfaAcceptsLen at hC_z₀
  rw [C.acceptPathCount_cycle hz₀_gt, decide_eq_true_eq] at hC_z₀
  have hsum_pos : ∃ idx : Fin C.cycles.length,
      (C.cycles[idx]).accept ⟨(z₀ - (C.tailLen + 1)) % (C.cycles[idx]).len,
        Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ = true := by
    by_contra hno
    push Not at hno
    have h0 : (∑ idx : Fin C.cycles.length, if (C.cycles[idx]).accept
        ⟨(z₀ - (C.tailLen + 1)) % (C.cycles[idx]).len,
          Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ = true then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun idx _ => by simp only [hno idx]; decide
    omega
  obtain ⟨idx, hidx_acc⟩ := hsum_pos
  let c := C.cycles[idx]
  have hc_lt_G : c.len < landauG n := by
    have hc_le_sum : c.len ≤ (C.cycles.map ChrobakCycle.len).sum := by
      rw [← Fin.sum_univ_fun_getElem C.cycles ChrobakCycle.len]
      exact Finset.single_le_sum (f := fun k : Fin C.cycles.length => (C.cycles[k]).len)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
    change c.len ≤ (C.cycles.map (fun x => x.len)).sum at hc_le_sum
    omega
  have hc_not_all : ∃ j : Fin r, ¬nthPrime j.val ∣ c.len := by
    by_contra hall
    push Not at hall
    have hGdvd : landauG n ∣ c.len := by
      change (∏ j ∈ Finset.range r, nthPrime j) ∣ c.len
      exact prod_dvd_of_coprime_h (Finset.range r) nthPrime c.len
        (fun a _ b _ hab => nthPrime_coprime hab) fun j hj =>
          hall ⟨j, Finset.mem_range.mp hj⟩
    have := Nat.le_of_dvd c.len_pos hGdvd
    omega
  have hC_step_acc : ∀ t : ℕ, C.toUnaryXNFA.nfaAcceptsLen (z₀ + t * c.len) = true := by
    intro t
    have hz'_gt : C.tailLen < z₀ + t * c.len := by omega
    unfold UnaryXNFA.nfaAcceptsLen
    rw [C.acceptPathCount_cycle hz'_gt, decide_eq_true_eq]
    have hmod : (z₀ + t * c.len - (C.tailLen + 1)) % c.len =
        (z₀ - (C.tailLen + 1)) % c.len := by
      have : z₀ + t * c.len - (C.tailLen + 1) = (z₀ - (C.tailLen + 1)) + t * c.len := by omega
      rw [this, Nat.add_mul_mod_self_right]
    have hterm1 : 1 ≤ if c.accept ⟨(z₀ + t * c.len - (C.tailLen + 1)) % c.len,
        Nat.mod_lt _ c.len_pos⟩ = true then 1 else 0 := by
      have heq_fin : (⟨(z₀ + t * c.len - (C.tailLen + 1)) % c.len,
          Nat.mod_lt _ c.len_pos⟩ : Fin c.len) =
          ⟨(z₀ - (C.tailLen + 1)) % c.len, Nat.mod_lt _ c.len_pos⟩ := Fin.ext hmod
      rw [heq_fin]
      dsimp only [c]
      simp only [hidx_acc, ↓reduceIte]
      exact le_rfl
    exact lt_of_lt_of_le Nat.zero_lt_one (hterm1.trans (Finset.single_le_sum
      (f := fun k : Fin C.cycles.length => if (C.cycles[k]).accept
        ⟨(z₀ + t * c.len - (C.tailLen + 1)) % (C.cycles[k]).len,
          Nat.mod_lt _ (C.cycles[k]).len_pos⟩ = true then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)))
  by_cases hother : ∃ j : Fin r, j ≠ i₀ ∧ ¬nthPrime j.val ∣ c.len
  · obtain ⟨j, hj_ne, hj_ndvd⟩ := hother
    let pj := nthPrime j.val
    have hpj_prime := nthPrime_prime j.val
    have hpj_pos : 0 < pj := hpj_prime.pos
    have hcop : Nat.Coprime (p₀ * c.len) pj := by
      have hp0_cop : Nat.Coprime p₀ pj := nthPrime_coprime (fun h => hj_ne (Fin.ext h.symm))
      have hcl_cop : Nat.Coprime c.len pj :=
        (hpj_prime.coprime_iff_not_dvd.mpr hj_ndvd).symm
      exact hp0_cop.mul_left hcl_cop
    let φ : Fin pj → Fin pj := fun u => ⟨(z₀ + u.val * (p₀ * c.len)) % pj, Nat.mod_lt _ hpj_pos⟩
    have hφ_inj : Function.Injective φ := by
      intro u₁ u₂ heq_φ
      have hmod_eq : (z₀ + u₁.val * (p₀ * c.len)) % pj =
          (z₀ + u₂.val * (p₀ * c.len)) % pj := Fin.mk.inj heq_φ
      have hmeq : z₀ + u₁.val * (p₀ * c.len) ≡ z₀ + u₂.val * (p₀ * c.len) [MOD pj] :=
        hmod_eq
      have hmul : u₁.val * (p₀ * c.len) ≡ u₂.val * (p₀ * c.len) [MOD pj] :=
        Nat.ModEq.add_left_cancel' z₀ hmeq
      have hu : u₁.val ≡ u₂.val [MOD pj] :=
        Nat.ModEq.cancel_right_of_coprime hcop.symm hmul
      exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hu)
    have himg : Finset.univ.image φ = Finset.univ := Finset.eq_univ_of_card
      (Finset.univ.image φ)
      (by rw [Finset.card_image_of_injective Finset.univ hφ_inj, Finset.card_univ, Fintype.card_fin])
    have h0mem : (⟨0, hpj_pos⟩ : Fin pj) ∈ Finset.univ.image φ := by
      rw [himg]
      exact Finset.mem_univ _
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h0mem
    have hpj_dvd : pj ∣ z₀ + u.val * (p₀ * c.len) := by
      apply Nat.dvd_of_mod_eq_zero
      exact Fin.mk.inj hu
    have hp₀_dvd : p₀ ∣ z₀ + u.val * (p₀ * c.len) := by
      have : z₀ + u.val * (p₀ * c.len) = z₀ + (u.val * c.len) * p₀ := by ring
      rw [this]
      exact Nat.dvd_add hp₀_dvd_z₀ (dvd_mul_left _ _)
    let z' := z₀ + (u.val * p₀) * c.len
    have hz'_eq : z' = z₀ + u.val * (p₀ * c.len) := by dsimp only [z']; ring
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z' ≠ 0)
    have hk' : z' = k + 1 := hk
    have hw_false := witnessXNFA_rejects_two (n := n) (k := k) hj_ne.symm
      (by rw [← hk', hz'_eq]; exact hp₀_dvd) (by rw [← hk', hz'_eq]; exact hpj_dvd)
    have hC_true := hC_step_acc (u.val * p₀)
    have hbad : (true : Bool) = false := hC_true.symm.trans ((heq z').trans (by rw [hk']; exact hw_false))
    cases hbad
  · push Not at hother
    obtain ⟨j₀, hj₀⟩ := hc_not_all
    have hi₀_ndvd : ¬p₀ ∣ c.len := by
      by_cases hj_eq : j₀ = i₀
      · change ¬nthPrime i₀.val ∣ c.len
        rwa [← hj_eq]
      · exact absurd (hother j₀ hj_eq) hj₀
    let z' := z₀ + 1 * c.len
    have hno_dvd : ∀ i : Fin r, ¬nthPrime i.val ∣ z' := by
      intro i hd
      by_cases hi : i = i₀
      · subst hi
        have : p₀ ∣ c.len := (Nat.dvd_add_right hp₀_dvd_z₀).mp (by simpa [z'] using hd)
        exact hi₀_ndvd this
      · have hd_c : nthPrime i.val ∣ c.len := hother i hi
        have hd_z0 : nthPrime i.val ∣ z₀ :=
          (Nat.dvd_add_left (by simpa using hd_c)).mp (by simpa [z'] using hd)
        exact hother_not_dvd i hi hd_z0
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z' ≠ 0)
    have hk' : z' = k + 1 := hk
    have hw_false := witnessXNFA_rejects_none (n := n) (k := k) fun i => by
      rw [← hk']; exact hno_dvd i
    have hC_true := hC_step_acc 1
    have hbad : (true : Bool) = false := hC_true.symm.trans ((heq z').trans (by rw [hk']; exact hw_false))
    cases hbad

/-- **Repaired Theorem 4 (`[KMW24-E2]` & `[KMW24-E4]`, General NFA Form):**
Every `k`-state unary NFA recognizing the language of `witnessXNFA n` satisfies
`landauG n ≤ 2 * k^2 + k + 1`. -/
theorem theorem4_general_nfa_lb (n : ℕ) {Q : Type} [Fintype Q] [DecidableEq Q]
    (N : UnaryXNFA Q) (heq : ∀ z : ℕ, N.nfaAcceptsLen z = (witnessXNFA n).acceptsLen z) :
    landauG n ≤ 2 * Fintype.card Q ^ 2 + Fintype.card Q + 1 := by
  obtain ⟨C, htail, hsum, _, hC_eq⟩ := unaryNFA_to_chrobakNormalForm N
  have hlb := theorem4_chrobak_nfa_lb n C fun z => by
    have heqz : C.toUnaryXNFA.nfaAcceptsLen z = N.nfaAcceptsLen z := by
      simp only [UnaryXNFA.nfaAcceptsLen, decide_eq_decide]
      exact hC_eq z
    exact heqz.trans (heq z)
  rw [chrobakState_card, htail] at hlb
  have hsum' : (List.map (fun x => x.len) C.cycles).sum ≤ Fintype.card Q := hsum
  omega

/-! ## Section 3: Pure-`ℚ` Vector Recurrence & Repaired `(2M) × (M+1)` Hankel Refutation -/

/-- Pure-`ℚ` linear dependence: any `s + 1` vectors in `Fin s → ℚ` admit a nontrivial `ℚ`-linear
relation (`Gaussian elimination`). -/
theorem exists_nontrivial_linear_dep (s : ℕ) (v : Fin (s + 1) → (Fin s → ℚ)) :
    ∃ c : Fin (s + 1) → ℚ, (∃ i : Fin (s + 1), c i ≠ 0) ∧
      ∀ j : Fin s, (∑ i : Fin (s + 1), c i * v i j) = 0 := by
  classical
  induction s with
  | zero =>
      refine ⟨fun _ => 1, ⟨⟨0, Nat.zero_lt_one⟩, by decide⟩, fun j => Fin.elim0 j⟩
  | succ s ih =>
      let lastJ : Fin (s + 1) := Fin.last s
      let l : Fin (s + 2) → ℚ := fun i => v i lastJ
      by_cases hall : ∀ i : Fin (s + 2), l i = 0
      · let v' : Fin (s + 1) → (Fin s → ℚ) := fun i j => v i.castSucc j.castSucc
        obtain ⟨c', ⟨i₀, hi₀⟩, hc'⟩ := ih v'
        let c : Fin (s + 2) → ℚ := Fin.snoc c' 0
        refine ⟨c, ⟨i₀.castSucc, by simp [c, Fin.snoc_castSucc, hi₀]⟩, fun j => ?_⟩
        rw [Fin.sum_univ_castSucc]
        have hlast : c (Fin.last (s + 1)) = 0 := by simp [c]
        rw [hlast, zero_mul, add_zero]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Finset.sum_eq_zero fun i _ => ?_
          have hl : v i.castSucc (Fin.last s) = 0 := hall i.castSucc
          rw [hl, mul_zero]
        · simpa [c, Fin.snoc_castSucc, v'] using hc' j'
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        let w : Fin (s + 1) → (Fin s → ℚ) := fun k j =>
          v (i₀.succAbove k) j.castSucc - (l (i₀.succAbove k) / l i₀) * v i₀ j.castSucc
        obtain ⟨d, ⟨k₀, hk₀⟩, hd⟩ := ih w
        let c0 : ℚ := -∑ k : Fin (s + 1), d k * (l (i₀.succAbove k) / l i₀)
        let c : Fin (s + 2) → ℚ := fun i =>
          if h : i = i₀ then c0 else d (Classical.choose (Fin.exists_succAbove_eq h))
        have hc_i₀ : c i₀ = c0 := by simp [c]
        have hc_succ : ∀ k : Fin (s + 1), c (i₀.succAbove k) = d k := by
          intro k
          have hne : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
          have hc_eq : c (i₀.succAbove k) = d (Classical.choose (Fin.exists_succAbove_eq hne)) := by
            dsimp only [c]
            split_ifs with h
            · exact absurd h hne
            · rfl
          rw [hc_eq]
          have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
          rw [Fin.succAbove_right_injective hspec]
        refine ⟨c, ⟨i₀.succAbove k₀, by rw [hc_succ]; exact hk₀⟩, fun j => ?_⟩
        rw [Fin.sum_univ_succAbove _ i₀]
        simp_rw [hc_i₀, hc_succ]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · change c0 * l i₀ + ∑ k : Fin (s + 1), d k * l (i₀.succAbove k) = 0
          dsimp only [c0]
          rw [neg_mul, Finset.sum_mul]
          have hterm : ∀ k : Fin (s + 1),
              d k * (l (i₀.succAbove k) / l i₀) * l i₀ = d k * l (i₀.succAbove k) := by
            intro k
            rw [mul_assoc, div_mul_cancel₀ _ hi₀]
          simp_rw [hterm]
          ring
        · have hsub := hd j'
          dsimp only [w] at hsub
          have hexp : c0 * v i₀ j'.castSucc + ∑ k : Fin (s + 1), d k * v (i₀.succAbove k) j'.castSucc =
              ∑ k : Fin (s + 1), d k *
                (v (i₀.succAbove k) j'.castSucc -
                  (l (i₀.succAbove k) / l i₀) * v i₀ j'.castSucc) := by
            dsimp only [c0]
            have hassoc : ∀ k : Fin (s + 1),
                d k * ((l (i₀.succAbove k) / l i₀) * v i₀ j'.castSucc) =
                  (d k * (l (i₀.succAbove k) / l i₀)) * v i₀ j'.castSucc := fun k => by ring
            simp_rw [mul_sub, hassoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          rw [hexp, hsub]

/-- Any `s`-state `UnaryXNFA` satisfies a homogeneous linear recurrence of length `s + 1` over `ℚ`
on its accepting path counts `(M.acceptPathCount z : ℚ)`. -/
theorem xnfa_acceptPathCount_linear_dep {Q : Type} [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) :
    ∃ c : Fin (Fintype.card Q + 1) → ℚ,
      (∃ i : Fin (Fintype.card Q + 1), c i ≠ 0) ∧
      ∀ t : ℕ, (∑ i : Fin (Fintype.card Q + 1), c i * (M.acceptPathCount (t + i.val) : ℚ)) = 0 := by
  let s := Fintype.card Q
  let e : Fin s ≃ Q := (Fintype.equivFin Q).symm
  let vVec : ℕ → Fin s → ℚ := fun z j => (M.pathCount M.start z (e j) : ℚ)
  obtain ⟨c, hc_ne, hc0⟩ := exists_nontrivial_linear_dep s (fun i => vVec i.val)
  have hstep : ∀ t : ℕ, (∀ j : Fin s, (∑ i : Fin (s + 1), c i * vVec (t + i.val) j) = 0) →
      ∀ j : Fin s, (∑ i : Fin (s + 1), c i * vVec (t + 1 + i.val) j) = 0 := by
    intro t ht j
    have hv_succ : ∀ z : ℕ, vVec (z + 1) j =
        ∑ r : Fin s, (if M.step (e r) (e j) = true then 1 else 0 : ℚ) * vVec z r := by
      intro z
      dsimp only [vVec]
      rw [UnaryXNFA.pathCount_succ_right, Nat.cast_sum,
        Fintype.sum_equiv e _ (fun q => (if M.step q (e j) = true then 1 else 0 : ℚ) *
          (M.pathCount M.start z q : ℚ)) fun r => by
          by_cases hs : M.step (e r) (e j) = true <;> simp [hs]]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hs : M.step q (e j) = true <;> simp [hs]
    have hrewrite : (∑ i : Fin (s + 1), c i * vVec (t + 1 + i.val) j) =
        ∑ r : Fin s, (if M.step (e r) (e j) = true then 1 else 0 : ℚ) *
          (∑ i : Fin (s + 1), c i * vVec (t + i.val) r) := by
      calc
        ∑ i : Fin (s + 1), c i * vVec (t + 1 + i.val) j
            = ∑ i : Fin (s + 1), c i * vVec ((t + i.val) + 1) j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show t + 1 + i.val = t + i.val + 1 from by omega]
        _ = ∑ i : Fin (s + 1), ∑ r : Fin s,
              (if M.step (e r) (e j) = true then 1 else 0 : ℚ) * (c i * vVec (t + i.val) r) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hv_succ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin s, ∑ i : Fin (s + 1),
              (if M.step (e r) (e j) = true then 1 else 0 : ℚ) * (c i * vVec (t + i.val) r) :=
              Finset.sum_comm
        _ = ∑ r : Fin s, (if M.step (e r) (e j) = true then 1 else 0 : ℚ) *
              (∑ i : Fin (s + 1), c i * vVec (t + i.val) r) :=
              Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hrewrite]
    exact Finset.sum_eq_zero fun r _ => by rw [ht r, mul_zero]
  have hall_t : ∀ t : ℕ, ∀ j : Fin s, (∑ i : Fin (s + 1), c i * vVec (t + i.val) j) = 0 := by
    intro t
    induction t with
    | zero => simpa [Nat.zero_add] using hc0
    | succ t ih => exact hstep t ih
  refine ⟨c, hc_ne, fun t => ?_⟩
  have hacc : ∀ z : ℕ, (M.acceptPathCount z : ℚ) =
      ∑ j : Fin s, (if M.accept (e j) = true then 1 else 0 : ℚ) * vVec z j := by
    intro z
    unfold UnaryXNFA.acceptPathCount UnaryXNFA.acceptPathCountFrom
    rw [Nat.cast_sum, Fintype.sum_equiv e _ (fun q => (if M.accept q = true then 1 else 0 : ℚ) *
      (M.pathCount M.start z q : ℚ)) fun j => by
      by_cases ha : M.accept (e j) = true <;> simp [ha, vVec]]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases ha : M.accept q = true <;> simp [ha]
  calc
    ∑ i : Fin (s + 1), c i * (M.acceptPathCount (t + i.val) : ℚ)
        = ∑ i : Fin (s + 1), ∑ j : Fin s,
            (if M.accept (e j) = true then 1 else 0 : ℚ) * (c i * vVec (t + i.val) j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hacc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin s, (if M.accept (e j) = true then 1 else 0 : ℚ) *
          (∑ i : Fin (s + 1), c i * vVec (t + i.val) j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hall_t t j, mul_zero]

/-- The `(2 * M) × (M + 1)` Hankel matrix `H_{t, j} = a (t + j)` over `ℚ`. -/
def hankelMatrix (a : ℕ → ℚ) (M : ℕ) : Fin (2 * M) → Fin (M + 1) → ℚ :=
  fun t j => a (t.val + j.val)

/-- **Repaired `(2M) × (M+1)` Hankel Refutation (`[KMW24-E3]`):**
If `2 ≤ M` and `a : ℕ → ℚ` satisfies `a 0 = 1`, `a z = 1` whenever `¬ M ∣ z`, `a (r * M) ≠ 1`
for all `r ≥ 1`, and `0 ≤ a z` everywhere, then `hankelMatrix a M` has trivial right kernel:
no nonzero `c : Fin (M + 1) → ℚ` annihilates all `2 * M` rows. -/
theorem hankel_refutes_small_recurrence (a : ℕ → ℚ) (M : ℕ) (hM2 : 2 ≤ M)
    (ha0 : a 0 = 1) (ha_ndvd : ∀ z : ℕ, ¬M ∣ z → a z = 1)
    (ha_mul : ∀ r : ℕ, 1 ≤ r → a (r * M) ≠ 1) (ha_nonneg : ∀ z : ℕ, 0 ≤ a z)
    (c : Fin (M + 1) → ℚ) (hc_ne : ∃ j : Fin (M + 1), c j ≠ 0)
    (hc_ann : ∀ t : Fin (2 * M), (∑ j : Fin (M + 1), hankelMatrix a M t j * c j) = 0) :
    False := by
  let S := Finset.univ.filter fun j : Fin (M + 1) => c j ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hc_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let k : Fin (M + 1) := S.max' hSne
  have hk_mem : k ∈ S := Finset.max'_mem S hSne
  have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hzero_gt : ∀ j : Fin (M + 1), k < j → c j = 0 := fun j hj => by
    by_contra hcj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
    exact absurd (Finset.le_max' S j hjS) (not_le_of_gt hj)
  have hrow_rec : ∀ t : Fin (2 * M),
      a (t.val + k.val) = ∑ j : Fin k.val, -(c ⟨j.val, by omega⟩ / c k) * a (t.val + j.val) := by
    intro t
    have ht := hc_ann t
    let fk : Fin (M + 1) → ℚ := fun j => hankelMatrix a M t j * c j
    have hsplit_erase : ∑ j : Fin (M + 1), fk j = fk k + ∑ j ∈ Finset.univ.erase k, fk j :=
      (Finset.add_sum_erase Finset.univ fk (Finset.mem_univ k)).symm
    have herase_eq : ∑ j ∈ Finset.univ.erase k, fk j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j.val < k.val), fk j := by
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hj, Finset.mem_univ _⟩
      · intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_filter,
          and_true, true_and, not_lt] at hj
        have hklt : k < j := lt_of_le_of_ne hj.2 hj.1.symm
        simp [fk, hzero_gt j hklt]
    have hfilt_bij : ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j.val < k.val), fk j =
        ∑ j : Fin k.val, c ⟨j.val, by omega⟩ * a (t.val + j.val) :=
      Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin k.val => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun j _ => by simp [fk, hankelMatrix, mul_comm])
    have hrow_sum : c k * a (t.val + k.val) +
        ∑ j : Fin k.val, c ⟨j.val, by omega⟩ * a (t.val + j.val) = 0 := by
      have hfk_k : fk k = c k * a (t.val + k.val) := by simp [fk, hankelMatrix, mul_comm]
      rw [hsplit_erase, hfk_k, herase_eq, hfilt_bij] at ht
      exact ht
    have hmul0 : c k * (a (t.val + k.val) +
        ∑ j : Fin k.val, (c ⟨j.val, by omega⟩ / c k) * a (t.val + j.val)) = 0 := by
      rw [mul_add, Finset.mul_sum]
      have hterm : ∀ j : Fin k.val,
          c k * ((c ⟨j.val, by omega⟩ / c k) * a (t.val + j.val)) =
            c ⟨j.val, by omega⟩ * a (t.val + j.val) := fun j => by
        rw [← mul_assoc, mul_div_cancel₀ _ hk_ne]
      simp_rw [hterm]
      exact hrow_sum
    have hadd0 := (mul_eq_zero.mp hmul0).resolve_left hk_ne
    have hneg : a (t.val + k.val) =
        -∑ j : Fin k.val, (c ⟨j.val, by omega⟩ / c k) * a (t.val + j.val) :=
      eq_neg_of_add_eq_zero_left hadd0
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  let d : Fin k.val → ℚ := fun j => -(c ⟨j.val, by omega⟩ / c k)
  have hk_pos : 1 ≤ k.val := by
    by_contra hk0
    have hkz : k.val = 0 := by omega
    have h0 := hrow_rec ⟨0, by omega⟩
    have hsum0 : (∑ j : Fin k.val, -(c ⟨j.val, by omega⟩ / c k) * a (0 + j.val)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hjlt : j.val < 0 := by rw [← hkz]; exact j.isLt
        exact absurd hjlt (Nat.not_lt_zero _)
    have ha_lhs : a (0 + k.val) = 1 := by rw [Nat.zero_add, hkz, ha0]
    rw [ha_lhs, hsum0] at h0
    norm_num at h0
  have ha_lt_M : ∀ z : ℕ, z < M → a z = 1 := fun z hz => by
    by_cases hz0 : z = 0
    · simpa [hz0] using ha0
    · exact ha_ndvd z (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz0) hz)
  let σ : ℚ := ∑ j : Fin k.val, d j
  have ha_k_eq_σ : a k.val = σ := by
    have h0 := hrow_rec ⟨0, by omega⟩
    rw [Nat.zero_add] at h0
    have hones : ∀ j : Fin k.val, -(c ⟨j.val, by omega⟩ / c k) * a (0 + j.val) = d j := fun j => by
      have hjM : j.val < M := by omega
      rw [Nat.zero_add, ha_lt_M j.val hjM, mul_one]
    simp_rw [hones] at h0
    exact h0
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hk_lt | hk_eq
  · have hσ1 : σ = 1 := ha_k_eq_σ.symm.trans (ha_lt_M k.val hk_lt)
    have hM := hrow_rec ⟨M - k.val, by omega⟩
    have hadd_M : (M - k.val) + k.val = 1 * M := by omega
    have hones : ∀ j : Fin k.val, -(c ⟨j.val, by omega⟩ / c k) * a (M - k.val + j.val) = d j :=
        fun j => by
      have hjM : M - k.val + j.val < M := by omega
      rw [ha_lt_M _ hjM, mul_one]
    rw [hadd_M] at hM
    simp_rw [hones] at hM
    have hbad : a (1 * M) = 1 := hM.trans hσ1
    exact ha_mul 1 le_rfl hbad
  · have hσ_eq_aM : σ = a (1 * M) := by rw [← ha_k_eq_σ, hk_eq, one_mul]
    have hσ_ne : σ ≠ 1 := by rw [hσ_eq_aM]; exact ha_mul 1 le_rfl
    have ha_between : ∀ z : ℕ, M < z → z < 2 * M → a z = 1 := fun z hz1 hz2 => by
      refine ha_ndvd z fun hd => ?_
      rcases hd with ⟨q, rfl⟩
      have hq1 : 1 < q := by nlinarith
      have hq2 : q < 2 := by nlinarith
      omega
    have hd_mid : ∀ j : Fin k.val, 1 ≤ j.val → d j = -1 := by
      intro j hj1
      let t : Fin (2 * M) := ⟨M - j.val, by omega⟩
      have ht_rec := hrow_rec t
      have ht_lhs_ndvd : ¬M ∣ t.val + k.val := by
        have hlt1 : M < t.val + k.val := by dsimp [t]; omega
        have hlt2 : t.val + k.val < 2 * M := by dsimp [t]; omega
        intro hd
        exact absurd (ha_between _ hlt1 hlt2) (by
          have : a (t.val + k.val) = 1 := ha_between _ hlt1 hlt2
          rcases hd with ⟨q, hq⟩
          have hq1 : 1 < q := by nlinarith
          have hq2 : q < 2 := by nlinarith
          omega)
      have hlhs1 : a (t.val + k.val) = 1 := ha_ndvd _ ht_lhs_ndvd
      have hsplit_j : (∑ i : Fin k.val, d i * a (t.val + i.val)) =
          d j * σ + ∑ i ∈ Finset.univ.erase j, d i := by
        rw [← Finset.add_sum_erase Finset.univ (fun i : Fin k.val => d i * a (t.val + i.val))
          (Finset.mem_univ j)]
        have hj_term : a (t.val + j.val) = σ := by
          have : t.val + j.val = 1 * M := by dsimp [t]; omega
          rw [this, ← hσ_eq_aM]
        rw [hj_term]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        have hi_lt : t.val + i.val < 2 * M := by dsimp [t]; omega
        have hi_pos : 1 ≤ t.val + i.val := by dsimp [t]; omega
        have hi_ne_M : t.val + i.val ≠ M := by
          intro hM
          exact hne (Fin.ext (by dsimp [t] at hM; omega))
        have hi_ndvd : ¬M ∣ t.val + i.val := by
          rcases lt_or_gt_of_ne hi_ne_M with h1 | h2
          · exact Nat.not_dvd_of_pos_of_lt hi_pos h1
          · rintro ⟨q, hq⟩
            have hq1 : 1 < q := by nlinarith
            have hq2 : q < 2 := by nlinarith
            omega
        rw [ha_ndvd _ hi_ndvd, mul_one]
      have herase_d : ∑ i ∈ Finset.univ.erase j, d i = σ - d j := by
        have hsum_d : σ = d j + ∑ i ∈ Finset.univ.erase j, d i :=
          (Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)).symm
        linarith
      have hrhs_eq : (∑ i : Fin k.val, -(c ⟨i.val, by omega⟩ / c k) * a (t.val + i.val)) =
          d j * σ + (σ - d j) := by
        change (∑ i : Fin k.val, d i * a (t.val + i.val)) = _
        rw [hsplit_j, herase_d]
      rw [hlhs1, hrhs_eq] at ht_rec
      have hfac : (d j + 1) * (σ - 1) = 0 := by linarith
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hσ_ne))
    let j₀ : Fin k.val := ⟨0, by omega⟩
    have hd0_eq : d j₀ = σ + ((M : ℚ) - 1) := by
      have hsplit0 : σ = d j₀ + ∑ i ∈ Finset.univ.erase j₀, d i :=
        (Finset.add_sum_erase Finset.univ d (Finset.mem_univ j₀)).symm
      have herase0 : ∑ i ∈ Finset.univ.erase j₀, d i = ∑ _i ∈ Finset.univ.erase j₀, (-1 : ℚ) :=
        Finset.sum_congr rfl fun i hi => hd_mid i (by
          have hne : i ≠ j₀ := Finset.ne_of_mem_erase hi
          have : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
          omega)
      have hcard0 : (Finset.univ.erase j₀ : Finset (Fin k.val)).card = M - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, hk_eq]
      rw [herase0, Finset.sum_const, nsmul_eq_mul, hcard0] at hsplit0
      have hcast : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [hcast] at hsplit0
      linarith
    have hM_rec := hrow_rec ⟨M, by omega⟩
    have ha_2M_1 : a (2 * M) = (σ + ((M : ℚ) - 1)) * σ - ((M : ℚ) - 1) := by
      have hlhs : M + k.val = 2 * M := by omega
      have hsplit_M : (∑ i : Fin k.val, d i * a (M + i.val)) =
          d j₀ * σ + ∑ i ∈ Finset.univ.erase j₀, (-1 : ℚ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i : Fin k.val => d i * a (M + i.val))
          (Finset.mem_univ j₀)]
        have hj0_term : a (M + j₀.val) = σ := by
          change a (M + 0) = σ
          rw [Nat.add_zero, ← one_mul M, ← hσ_eq_aM]
        rw [hj0_term]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ j₀ := Finset.ne_of_mem_erase hi
        have hi1 : 1 ≤ i.val := by
          have : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
          omega
        rw [hd_mid i hi1, ha_between (M + i.val) (by omega) (by omega), mul_one]
      have hcard0 : (Finset.univ.erase j₀ : Finset (Fin k.val)).card = M - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, hk_eq]
      have hcast : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      change a (M + k.val) = ∑ i : Fin k.val, d i * a (M + i.val) at hM_rec
      rw [hlhs, hsplit_M, Finset.sum_const, nsmul_eq_mul, hcard0, hcast, hd0_eq] at hM_rec
      linarith
    have hM1_rec := hrow_rec ⟨M + 1, by omega⟩
    have ha_2M_2 : a (2 * M) = σ := by
      have hlhs_ndvd : ¬M ∣ (M + 1) + k.val := by
        have : (M + 1) + k.val = 2 * M + 1 := by omega
        rw [this]
        rintro ⟨q, hq⟩
        have hq2 : 2 ≤ q := by nlinarith
        have hq3 : q ≤ 2 := by nlinarith
        have hq_eq : q = 2 := by omega
        rw [hq_eq] at hq
        omega
      have hlhs1 : a ((M + 1) + k.val) = 1 := ha_ndvd _ hlhs_ndvd
      let jLast : Fin k.val := ⟨M - 1, by omega⟩
      have hjLast_1 : 1 ≤ jLast.val := by dsimp [jLast]; omega
      have hsplit_M1 : (∑ i : Fin k.val, d i * a ((M + 1) + i.val)) =
          (-1 : ℚ) * a (2 * M) + ∑ i ∈ Finset.univ.erase jLast, d i := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun i : Fin k.val => d i * a ((M + 1) + i.val)) (Finset.mem_univ jLast)]
        have hjL_idx : (M + 1) + jLast.val = 2 * M := by dsimp [jLast]; omega
        rw [hjL_idx, hd_mid jLast hjLast_1]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ jLast := Finset.ne_of_mem_erase hi
        have hi_lt : i.val < M - 1 := by
          have : i.val ≠ M - 1 := fun heq => hne (Fin.ext heq)
          omega
        rw [ha_between ((M + 1) + i.val) (by omega) (by omega), mul_one]
      have herase_last : ∑ i ∈ Finset.univ.erase jLast, d i = σ + 1 := by
        have hsum_d : σ = d jLast + ∑ i ∈ Finset.univ.erase jLast, d i :=
          (Finset.add_sum_erase Finset.univ d (Finset.mem_univ jLast)).symm
        rw [hd_mid jLast hjLast_1] at hsum_d
        linarith
      change a ((M + 1) + k.val) = ∑ i : Fin k.val, d i * a ((M + 1) + i.val) at hM1_rec
      rw [hlhs1, hsplit_M1, herase_last] at hM1_rec
      linarith
    have hfac : (σ - 1) * (σ + ((M : ℚ) - 1)) = 0 := by
      have hcalc : (σ - 1) * (σ + ((M : ℚ) - 1)) =
          ((σ + ((M : ℚ) - 1)) * σ - ((M : ℚ) - 1)) - σ := by ring
      rw [hcalc, ← ha_2M_1, ha_2M_2, sub_self]
    have hσ_neg : σ + ((M : ℚ) - 1) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hσ_ne)
    have hM_cast : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM2
    have hnonneg : 0 ≤ σ := by rw [hσ_eq_aM]; exact ha_nonneg (1 * M)
    linarith

/-- Any `UnaryXNFA Q` accepting `0`, rejecting every nonzero multiple `r * M` (`r ≥ 1`), and
accepting every non-multiple of `M` (`2 ≤ M`) must have strictly more than `M` states
(`M + 1 ≤ Fintype.card Q`). -/
theorem xnfa_card_gt_of_almost_one_periodic {Q : Type} [Fintype Q] [DecidableEq Q]
    (X : UnaryXNFA Q) (M : ℕ) (hM2 : 2 ≤ M)
    (h0 : X.acceptsLen 0 = true)
    (hndvd : ∀ z : ℕ, ¬M ∣ z → X.acceptsLen z = true)
    (hmul : ∀ r : ℕ, 1 ≤ r → X.acceptsLen (r * M) = false) :
    M + 1 ≤ Fintype.card Q := by
  by_contra hlt
  have hs_le : Fintype.card Q ≤ M := by omega
  obtain ⟨c', ⟨i₀, hi₀⟩, hc'_ann⟩ := xnfa_acceptPathCount_linear_dep X
  let c : Fin (M + 1) → ℚ := fun j =>
    if h : j.val < Fintype.card Q + 1 then c' ⟨j.val, h⟩ else 0
  let a : ℕ → ℚ := fun z => (X.acceptPathCount z : ℚ)
  have ha0 : a 0 = 1 := by
    have h0' : X.acceptPathCount 0 = 1 := by simpa [UnaryXNFA.acceptsLen] using h0
    simp [a, h0']
  have ha_ndvd : ∀ z : ℕ, ¬M ∣ z → a z = 1 := fun z hz => by
    have hz' : X.acceptPathCount z = 1 := by simpa [UnaryXNFA.acceptsLen] using hndvd z hz
    simp [a, hz']
  have ha_mul : ∀ r : ℕ, 1 ≤ r → a (r * M) ≠ 1 := fun r hr h1 => by
    have hacc1 : X.acceptPathCount (r * M) = 1 := (Nat.cast_eq_one).mp h1
    have htrue : X.acceptsLen (r * M) = true := by simp [UnaryXNFA.acceptsLen, hacc1]
    have hfalse := hmul r hr
    rw [htrue] at hfalse
    cases hfalse
  have ha_nonneg : ∀ z : ℕ, 0 ≤ a z := fun z => Nat.cast_nonneg _
  have hc_ne : ∃ j : Fin (M + 1), c j ≠ 0 := by
    refine ⟨⟨i₀.val, by omega⟩, ?_⟩
    dsimp only [c]
    rw [dite_eq_left_of_eq_true (eq_true i₀.isLt)]
    exact hi₀
  have hc_ann : ∀ t : Fin (2 * M), (∑ j : Fin (M + 1), hankelMatrix a M t j * c j) = 0 := by
    intro t
    have hsub : ∑ j : Fin (M + 1), hankelMatrix a M t j * c j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j.val < Fintype.card Q + 1),
          hankelMatrix a M t j * c j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      dsimp only [c]
      rw [dite_eq_right_of_eq_false (eq_false hj), mul_zero]
    rw [hsub]
    have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j.val < Fintype.card Q + 1),
        hankelMatrix a M t j * c j) =
        ∑ i : Fin (Fintype.card Q + 1), c' i * a (t.val + i.val) :=
      Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin (Fintype.card Q + 1) => x.val) h))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        (fun j hj => by
          have hjlt : j.val < Fintype.card Q + 1 := (Finset.mem_filter.mp hj).2
          have hcj : c j = c' ⟨j.val, hjlt⟩ := by
            dsimp only [c]
            exact dite_eq_left_of_eq_true (eq_true hjlt)
          dsimp only [hankelMatrix]
          rw [hcj]
          exact mul_comm _ _)
    rw [hbij]
    exact hc'_ann t.val
  exact hankel_refutes_small_recurrence a M hM2 ha0 ha_ndvd ha_mul ha_nonneg c hc_ne hc_ann

/-! ## Section 4: Theorem 6 — Unary NFA to XNFA Exponential Blowup (`≥ F(n) + 1`) -/

-- Witness coprime factor set from `landauF_attained_coprime n`.
private noncomputable def theorem6Factors (n : ℕ) : Finset ℕ :=
  Classical.choose (landauF_attained_coprime n)

-- Specification of `theorem6Factors n`.
private theorem theorem6Factors_spec (n : ℕ) :
    (∀ a ∈ theorem6Factors n, 2 ≤ a) ∧
      (∀ a ∈ theorem6Factors n, ∀ b ∈ theorem6Factors n, a ≠ b → Nat.Coprime a b) ∧
      (∑ a ∈ theorem6Factors n, a ≤ n) ∧
      (∏ a ∈ theorem6Factors n, a) = landauF n :=
  Classical.choose_spec (landauF_attained_coprime n)

/-- Explicit `(≤ n + 1)`-state witness NFA for Theorem 6: accepts `0` together with every `z ≥ 1`
not divisible by `landauF n`. -/
noncomputable def nfaWitnessTheorem6 (n : ℕ) :
    UnaryXNFA (Option (Σ x : theorem6Factors n, Fin x.1)) where
  start := none
  step q q' :=
    match q, q' with
    | none, some ⟨_, h⟩ => decide (h.val = 0)
    | some ⟨x, h⟩, some ⟨x', h'⟩ =>
        if _ : x = x' then decide (h'.val = (h.val + 1) % x.1) else false
    | _, none => false
  accept q :=
    match q with
    | none => true
    | some ⟨x, h⟩ => decide (h.val + 1 ≠ x.1)

/-- State bound for `nfaWitnessTheorem6 n`: at most `n + 1` states. -/
theorem nfaWitnessTheorem6_card (n : ℕ) :
    Fintype.card (Option (Σ x : theorem6Factors n, Fin x.1)) ≤ n + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hcoe : (∑ x : theorem6Factors n, x.1) = ∑ a ∈ theorem6Factors n, a :=
    Finset.sum_coe_sort (theorem6Factors n) id
  have hsum := (theorem6Factors_spec n).2.2.1
  omega

-- Helper: unique path inside cycle `x` of `nfaWitnessTheorem6 n`.
private theorem nfaWitnessTheorem6_pathCount_some (n : ℕ) (x : theorem6Factors n)
    (h : Fin x.1) (k : ℕ) (q' : Option (Σ y : theorem6Factors n, Fin y.1)) :
    (nfaWitnessTheorem6 n).pathCount (some ⟨x, h⟩) k q' =
      if q' = some ⟨x, ⟨(h.val + k) % x.1,
          Nat.mod_lt _ (by have := (theorem6Factors_spec n).1 x.1 x.2; omega)⟩⟩
      then 1 else 0 := by
  have hx_pos : 0 < x.1 := by have := (theorem6Factors_spec n).1 x.1 x.2; omega
  induction k generalizing h with
  | zero =>
      simp only [UnaryXNFA.pathCount_zero, Nat.add_zero, Nat.mod_eq_of_lt h.isLt, Fin.eta]
      by_cases hq : q' = some ⟨x, h⟩
      · subst hq; simp
      · simp [hq, Ne.symm hq]
  | succ k ih =>
      rw [UnaryXNFA.pathCount_succ]
      let nxt : Option (Σ y : theorem6Factors n, Fin y.1) :=
        some ⟨x, ⟨(h.val + 1) % x.1, Nat.mod_lt _ hx_pos⟩⟩
      rw [Finset.sum_eq_single nxt]
      · have hst : (nfaWitnessTheorem6 n).step (some ⟨x, h⟩) nxt = true := by
          simp [nxt, nfaWitnessTheorem6]
        simp only [hst, ↓reduceIte]
        rw [ih ⟨(h.val + 1) % x.1, Nat.mod_lt _ hx_pos⟩]
        have hfin : (⟨((h.val + 1) % x.1 + k) % x.1, Nat.mod_lt _ hx_pos⟩ : Fin x.1) =
            ⟨(h.val + (k + 1)) % x.1, Nat.mod_lt _ hx_pos⟩ := Fin.ext (by
          simp only [Nat.mod_add_mod]
          congr 1
          omega)
        rw [hfin]
      · intro r _ hr
        rcases r with _ | ⟨y, h'⟩
        · simp [nfaWitnessTheorem6]
        · by_cases hxy : x = y
          · subst hxy
            have hval : h'.val ≠ (h.val + 1) % x.1 := fun heq =>
              hr (by congr 1; congr 1; ext; exact heq)
            simp [nfaWitnessTheorem6, hval]
          · simp [nfaWitnessTheorem6, hxy]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Exact NFA acceptance characterization of `nfaWitnessTheorem6 n`:
accepts `0`, and accepts `z ≥ 1` iff `¬ landauF n ∣ z`. -/
theorem nfaWitnessTheorem6_nfaAcceptsLen (n z : ℕ) :
    (nfaWitnessTheorem6 n).nfaAcceptsLen z = decide (z = 0 ∨ ¬landauF n ∣ z) := by
  let Q := Option (Σ x : theorem6Factors n, Fin x.1)
  cases z with
  | zero =>
      have hacc0 : (nfaWitnessTheorem6 n).acceptPathCount 0 = 1 := by
        unfold UnaryXNFA.acceptPathCount UnaryXNFA.acceptPathCountFrom
        rw [Finset.sum_eq_single (none : Q)]
        · simp [nfaWitnessTheorem6, UnaryXNFA.pathCount_zero]
        · intro q _ hq
          by_cases hacc : (nfaWitnessTheorem6 n).accept q = true
          · simp only [hacc, ↓reduceIte]
            change (if (none : Q) = q then 1 else 0) = 0
            have hqn : (none : Q) ≠ q := fun heq => hq heq.symm
            simp [hqn]
          · simp [hacc]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      simp [UnaryXNFA.nfaAcceptsLen, hacc0]
  | succ k =>
      have hcnt : (nfaWitnessTheorem6 n).acceptPathCount (k + 1) =
          ∑ x : theorem6Factors n, if ¬x.1 ∣ k + 1 then 1 else 0 := by
        unfold UnaryXNFA.acceptPathCount
        rw [UnaryXNFA.acceptPathCountFrom_succ, show (nfaWitnessTheorem6 n).start = none from rfl,
          Fintype.sum_option]
        have hnone : (if (nfaWitnessTheorem6 n).step none none = true then
            (nfaWitnessTheorem6 n).acceptPathCountFrom none k else 0) = 0 := by
          simp [nfaWitnessTheorem6]
        rw [hnone, Nat.zero_add, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx2 : 2 ≤ x.1 := (theorem6Factors_spec n).1 x.1 x.2
        let h₀ : Fin x.1 := ⟨0, by omega⟩
        rw [Finset.sum_eq_single h₀]
        · have hst : (nfaWitnessTheorem6 n).step none (some ⟨x, h₀⟩) = true := by
            simp [nfaWitnessTheorem6, h₀]
          simp only [hst, ↓reduceIte]
          unfold UnaryXNFA.acceptPathCountFrom
          let target : Q := some ⟨x, ⟨k % x.1, Nat.mod_lt _ (by omega)⟩⟩
          rw [Finset.sum_eq_single target]
          · rw [nfaWitnessTheorem6_pathCount_some]
            have hacc_iff : ((nfaWitnessTheorem6 n).accept target = true) ↔ ¬x.1 ∣ k + 1 := by
              simp [target, nfaWitnessTheorem6, not_congr (mod_add_one_eq_iff_dvd hx2)]
            simp only [target, h₀, Nat.zero_add, ↓reduceIte, hacc_iff]
          · intro q' _ hne
            rw [nfaWitnessTheorem6_pathCount_some]
            have hne' : q' ≠ some ⟨x, ⟨(h₀.val + k) % x.1, Nat.mod_lt _ (by omega)⟩⟩ := by
              simpa only [h₀, Nat.zero_add] using hne
            simp [hne']
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro h _ hne
          have hv : h.val ≠ 0 := fun heq => hne (Fin.ext heq)
          simp [nfaWitnessTheorem6, hv]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hiff : 0 < (nfaWitnessTheorem6 n).acceptPathCount (k + 1) ↔ ¬landauF n ∣ k + 1 := by
        rw [hcnt]
        have hpos_iff : (0 < ∑ x : theorem6Factors n, if ¬x.1 ∣ k + 1 then 1 else 0) ↔
            ∃ x : theorem6Factors n, ¬x.1 ∣ k + 1 := by
          rw [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
          push Not
          constructor
          · rintro ⟨x, _, hnx⟩; exact ⟨x, by by_contra hd; simp [hd] at hnx⟩
          · rintro ⟨x, hnx⟩; exact ⟨x, Finset.mem_univ x, by simp [hnx]⟩
        rw [hpos_iff]
        have hprod_eq := (theorem6Factors_spec n).2.2.2
        have hdvd_iff : landauF n ∣ k + 1 ↔ ∀ x : theorem6Factors n, x.1 ∣ k + 1 := by
          constructor
          · intro h x; rw [← hprod_eq] at h; exact (Finset.dvd_prod_of_mem id x.2).trans h
          · intro hall
            rw [← hprod_eq]
            exact prod_dvd_of_coprime_h (theorem6Factors n) id (k + 1)
              (theorem6Factors_spec n).2.1 fun a ha => hall ⟨a, ha⟩
        rw [hdvd_iff]
        push Not
        rfl
      unfold UnaryXNFA.nfaAcceptsLen
      simp only [decide_eq_decide, Nat.succ_ne_zero, false_or]
      exact hiff

/-- **Theorem 6 (`[KMW24-E3]`, NFA to XNFA Exponential Blowup):**
For every `n ≥ 2`, `nfaWitnessTheorem6 n` is an explicit `(≤ n + 1)`-state unary NFA such that
every unary XNFA accepting its language has at least `landauF n + 1` states. -/
theorem kutribMW24_theorem6_nfa_to_xnfa_lb (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (N : UnaryXNFA Q),
      Fintype.card Q ≤ n + 1 ∧
        ∀ (Q' : Type) [Fintype Q'] [DecidableEq Q'] (X : UnaryXNFA Q'),
          (∀ z : ℕ, X.acceptsLen z = N.nfaAcceptsLen z) → landauF n + 1 ≤ Fintype.card Q' := by
  refine ⟨Option (Σ x : theorem6Factors n, Fin x.1), inferInstance, inferInstance,
    nfaWitnessTheorem6 n, nfaWitnessTheorem6_card n, fun Q' _ _ X heq => ?_⟩
  have h2F : 2 ≤ landauF n := by
    have hlcm := finset_lcm_le_landauF n ({()} : Finset Unit) (fun _ => 2)
      (by simp) (by simpa using hn)
    simpa using hlcm
  refine xnfa_card_gt_of_almost_one_periodic X (landauF n) h2F ?_ ?_ ?_
  · rw [heq 0, nfaWitnessTheorem6_nfaAcceptsLen]; simp
  · intro z hz
    rw [heq z, nfaWitnessTheorem6_nfaAcceptsLen, decide_eq_true_iff]
    exact Or.inr hz
  · intro r hr
    rw [heq (r * landauF n), nfaWitnessTheorem6_nfaAcceptsLen, decide_eq_false_iff_not]
    have hmul_pos : 0 < r * landauF n := Nat.mul_pos hr (by omega)
    push Not
    exact ⟨hmul_pos.ne', dvd_mul_left (landauF n) r⟩

end PNP.KutribMW24NFAtoXNFAHankelTheorem