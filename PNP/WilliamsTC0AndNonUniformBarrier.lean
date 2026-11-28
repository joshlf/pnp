/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.

# Level-10 Node E10: Chokepoint 1 — Breaking the `n + G` Wire Barrier & Williams' Method

This module formalizes Phase-2 Level-10 Node `E10` (`WilliamsTC0AndNonUniformBarrier`):
- `E10a`: Multi-layer `ACC^0[m]` (`AND`, `OR`, `NOT`, `MOD_m` gates of arbitrary depth `d`, bounded
  `AND`/`OR` fan-in, unbounded `MOD_m` fan-in, for both prime-power and composite moduli `m ≥ 2`)
  compiled compositionally into `SymPlusCircuit` via Beigel–Tarui top-down layer peeling and
  Toda's modulus-amplification polynomial (`modAmpUnivar`), plus direct closure of
  `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound` (and `O(1)`-advice non-uniformity).
- `E10b`: `fastZetaNat` batch evaluation for `CAPP` (Circuit Acceptance Probability Problem)
  beating `2^n / poly(n)` operations, alongside the exact `NEXP`-vs-`NP` witness-size barrier
  explaining why `CAPP` yields `NEXP` lower bounds rather than `NP ⊄ ACC^0` directly.
- `E10c = BARRIER`: Unconditional `TC^0` barrier showing why Williams' `fastZetaNat` pipeline stalls
  at depth-2 threshold circuits (`MAJ ∘ LTF`), proving the exact `(2W + 1)^s` weight-profile /
  `2^s` sign-vector state-space explosion and linking directly to `G9b` (`ip2_depth2_tc0_exp_lower_bound`)
  and `E9c` (`parity_ptf_requires_degree_n`, `symPlus_degree_monomial_barrier`).

All definitions and proofs in this file are constructive and `Classical.choice`-free (`[propext, Quot.sound]`).
-/

import PNP.WilliamsACC0Bridge
import PNP.ThresholdAndNaturalProofsFrontier

namespace PNP.WilliamsTC0AndNonUniformBarrier

open PNP.WilliamsACC0Bridge
open PNP.EasyWitnessWilliamsBridge
open PNP.WilliamsPolynomialMethod
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.ConstructiveKarpLipton
open PNP.OracleCircuit

/-! ## Section 1: Constructive Preliminaries (`floorLog2`, `ceilLog2`, and Prime-Power Factorization) -/

/-- Binary floor logarithm `⌊log₂ n⌋` (0 for `n ≤ 1`), `Classical.choice`-free. -/
def floorLog2 (n : Nat) : Nat :=
  if _ : n ≤ 1 then 0 else floorLog2 (n / 2) + 1
termination_by n

@[simp]
theorem floorLog2_zero : floorLog2 0 = 0 := by
  simp only [floorLog2, Nat.zero_le, ↓reduceDIte]

@[simp]
theorem floorLog2_one : floorLog2 1 = 0 := by
  simp only [floorLog2, le_rfl, ↓reduceDIte]

theorem floorLog2_step {n : Nat} (hn : 2 ≤ n) :
    floorLog2 n = floorLog2 (n / 2) + 1 := by
  rw [floorLog2]
  have hn' : ¬ n ≤ 1 := by omega
  simp only [hn', ↓reduceDIte]

theorem two_pow_floorLog2_le : ∀ n : Nat, 1 ≤ n → 2 ^ floorLog2 n ≤ n
  | n => fun hn => by
      by_cases h1 : n ≤ 1
      · have heq : n = 1 := by omega
        subst heq
        simp only [floorLog2_one, Nat.pow_zero, le_rfl]
      · have hn2 : 2 ≤ n := by omega
        rw [floorLog2_step hn2, Nat.pow_succ]
        have ih := two_pow_floorLog2_le (n / 2) (by omega)
        omega

theorem nat_pow_lt_pow_right {a : Nat} (ha : 1 < a) : ∀ {m n : Nat}, m < n → a ^ m < a ^ n := by
  intro m n hmn
  have hk : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rcases hk with ⟨k, rfl⟩
  clear hmn
  induction k with
  | zero =>
      calc a ^ m = a ^ m * 1 := (Nat.mul_one _).symm
      _ < a ^ m * a := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by omega))
      _ = a ^ (m + 1) := (Nat.pow_succ _ _).symm
  | succ k ih =>
      have h1 : a ^ (m + (k + 1)) < a ^ (m + (k + 1) + 1) := by
        calc a ^ (m + (k + 1)) = a ^ (m + (k + 1)) * 1 := (Nat.mul_one _).symm
        _ < a ^ (m + (k + 1)) * a := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by omega))
        _ = a ^ (m + (k + 1) + 1) := (Nat.pow_succ _ _).symm
      exact lt_trans ih h1

theorem nat_div_lt_of_lt_mul {a b c : Nat} (_hb : 0 < b) (h : a < b * c) : a / b < c := by
  by_cases hc : c ≤ a / b
  · have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hc
    have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
    omega
  · exact Nat.lt_of_not_le hc

theorem lt_two_pow_floorLog2_succ : ∀ n : Nat, 1 ≤ n → n < 2 ^ (floorLog2 n + 1)
  | n => fun hn => by
      by_cases h1 : n ≤ 1
      · have heq : n = 1 := by omega
        subst heq
        simp only [floorLog2_one, Nat.zero_add, Nat.pow_one]
        exact Nat.lt_succ_self 1
      · have hn2 : 2 ≤ n := by omega
        rw [floorLog2_step hn2, Nat.pow_succ]
        have ih := lt_two_pow_floorLog2_succ (n / 2) (by omega)
        omega

theorem floorLog2_mono : ∀ {a b : Nat}, a ≤ b → floorLog2 a ≤ floorLog2 b
  | a, b => fun hab => by
      by_cases ha : a ≤ 1
      · rw [floorLog2]
        simp only [ha, ↓reduceDIte, Nat.zero_le]
      · have hb : ¬ b ≤ 1 := by omega
        conv_lhs => rw [floorLog2_step (by omega)]
        conv_rhs => rw [floorLog2_step (by omega)]
        exact Nat.succ_le_succ (floorLog2_mono (Nat.div_le_div_right hab))
termination_by a _ => a

theorem floorLog2_pow_two : ∀ k : Nat, floorLog2 (2 ^ k) = k
  | 0 => by simp only [Nat.pow_zero, floorLog2_one]
  | k + 1 => by
      have hk2 : 2 ≤ 2 ^ (k + 1) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      rw [floorLog2_step hk2]
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [Nat.pow_succ]
        exact Nat.mul_div_cancel _ (Nat.succ_pos 1)
      rw [hdiv, floorLog2_pow_two k]

/-- Binary ceiling logarithm `⌈log₂ n⌉` (`0` for `n ≤ 1`). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else floorLog2 (n - 1) + 1

theorem le_two_pow_ceilLog2 (n : Nat) (hn : 1 ≤ n) : n ≤ 2 ^ ceilLog2 n := by
  by_cases h1 : n ≤ 1
  · have : n = 1 := by omega
    subst this
    simp only [ceilLog2, le_rfl, ↓reduceIte, Nat.pow_zero]
  · have hn2 : 2 ≤ n := by omega
    simp only [ceilLog2, show ¬ n ≤ 1 by omega, ↓reduceIte]
    have hlt := lt_two_pow_floorLog2_succ (n - 1) (by omega)
    omega

theorem ceilLog2_mono {a b : Nat} (hab : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  by_cases ha : a ≤ 1
  · simp only [ceilLog2, ha, ↓reduceIte, Nat.zero_le]
  · have hb : ¬ b ≤ 1 := by omega
    simp only [ceilLog2, ha, hb, ↓reduceIte]
    have hfl : floorLog2 (a - 1) ≤ floorLog2 (b - 1) := floorLog2_mono (by omega)
    omega

theorem ceilLog2_le_of_le_pow {n k : Nat} (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  by_cases h1 : n ≤ 1
  · simp only [ceilLog2, h1, ↓reduceIte, Nat.zero_le]
  · simp only [ceilLog2, show ¬ n ≤ 1 by omega, ↓reduceIte]
    cases k with
    | zero =>
        rw [Nat.pow_zero] at h
        omega
    | succ k' =>
        have hlt : n - 1 < 2 ^ (k' + 1) := by omega
        have hfl : floorLog2 (n - 1) ≤ k' := by
          by_cases hle : k' + 1 ≤ floorLog2 (n - 1)
          · have hp : 2 ^ (k' + 1) ≤ 2 ^ floorLog2 (n - 1) :=
              Nat.pow_le_pow_right (Nat.succ_pos 1) hle
            have h2 := two_pow_floorLog2_le (n - 1) (by omega)
            omega
          · omega
        omega

/-- Bounded search helper for the smallest nontrivial divisor of `m`. -/
def leastDivAux (m d fuel : Nat) : Nat :=
  match fuel with
  | 0 => m
  | fuel + 1 =>
      if d * d > m then m
      else if m % d = 0 then d
      else leastDivAux m (d + 1) fuel

theorem leastDivAux_spec (m d fuel : Nat)
    (hm : 2 ≤ m) (hd : 2 ≤ d) (hfuel : m < d + fuel)
    (hnone : ∀ x, 2 ≤ x → x < d → m % x ≠ 0) :
    2 ≤ leastDivAux m d fuel ∧ leastDivAux m d fuel ≤ m ∧
      m % leastDivAux m d fuel = 0 ∧
      (∀ x, 2 ≤ x → x < leastDivAux m d fuel → m % x ≠ 0) := by
  induction fuel generalizing d with
  | zero =>
      exfalso
      have hmd : m < d := by omega
      exact hnone m hm hmd (Nat.mod_self m)
  | succ fuel ih =>
      unfold leastDivAux
      by_cases hsq : d * d > m
      · simp only [hsq, ↓reduceIte]
        refine ⟨hm, le_rfl, Nat.mod_self m, ?_⟩
        intro x hx2 hxm hmod
        have hdiv : x ∣ m := Nat.dvd_of_mod_eq_zero hmod
        have hy_ge2 : 2 ≤ m / x := by
          match hq : m / x with
          | 0 =>
              have hxy0 : x * (m / x) = m := Nat.mul_div_cancel' hdiv
              rw [hq, Nat.mul_zero] at hxy0
              omega
          | 1 =>
              have hxy1 : x * (m / x) = m := Nat.mul_div_cancel' hdiv
              rw [hq, Nat.mul_one] at hxy1
              omega
          | k + 2 => omega
        have hxy : x * (m / x) = m := Nat.mul_div_cancel' hdiv
        have hmody : m % (m / x) = 0 :=
          Nat.mod_eq_zero_of_dvd ⟨x, by rw [Nat.mul_comm]; exact hxy.symm⟩
        by_cases hle : x ≤ m / x
        · have hxx : x * x ≤ m := by
            calc
              x * x ≤ x * (m / x) := Nat.mul_le_mul_left x hle
              _ = m := hxy
          have hxd : x < d := by
            by_cases hdx : d ≤ x
            · have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
              omega
            · omega
          exact hnone x hx2 hxd hmod
        · have hyx : m / x ≤ x := by omega
          have hxy' : (m / x) * x = m := by rw [Nat.mul_comm]; exact hxy
          have hyy : (m / x) * (m / x) ≤ m := by
            calc
              (m / x) * (m / x) ≤ (m / x) * x := Nat.mul_le_mul_left (m / x) hyx
              _ = m := hxy'
          have hyd : m / x < d := by
            by_cases hdy : d ≤ m / x
            · have : d * d ≤ (m / x) * (m / x) := Nat.mul_le_mul hdy hdy
              omega
            · omega
          exact hnone (m / x) hy_ge2 hyd hmody
      · simp only [hsq, ↓reduceIte]
        by_cases hmod : m % d = 0
        · simp only [hmod, ↓reduceIte]
          have hdm : d ≤ m := by
            by_cases hmd : m < d
            · exact absurd (Nat.mod_self m) (hnone m hm hmd)
            · omega
          exact ⟨hd, hdm, trivial, hnone⟩
        · simp only [hmod, ↓reduceIte]
          apply ih (d + 1) (by omega) (by omega)
          intro x hx2 hxd1
          by_cases hxd : x < d
          · exact hnone x hx2 hxd
          · have : x = d := by omega
            subst this
            exact hmod

/-- Smallest divisor `≥ 2` of `m` (returns a prime when `2 ≤ m`). -/
def leastPrimeFactor (m : Nat) : Nat :=
  leastDivAux m 2 m

theorem leastPrimeFactor_spec {m : Nat} (hm : 2 ≤ m) :
    2 ≤ leastPrimeFactor m ∧ leastPrimeFactor m ≤ m ∧
      m % leastPrimeFactor m = 0 ∧
      (∀ x, 2 ≤ x → x < leastPrimeFactor m → m % x ≠ 0) :=
  leastDivAux_spec m 2 m hm (le_rfl) (by omega) (fun _ h2 hd => by omega)

theorem leastPrimeFactor_isPrime {m : Nat} (hm : 2 ≤ m) :
    IsPrimeNat (leastPrimeFactor m) := by
  have ⟨hp2, _, _, hmin⟩ := leastPrimeFactor_spec hm
  refine ⟨hp2, ?_⟩
  intro d hd_dvd
  have hd_le : d ≤ leastPrimeFactor m := Nat.le_of_dvd (by omega) hd_dvd
  rcases Nat.eq_or_lt_of_le hd_le with rfl | hd_lt
  · exact Or.inr rfl
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · exfalso
      have hd0 : d ≠ 0 := by
        intro hz
        rw [hz, zero_dvd_iff] at hd_dvd
        omega
      have hd2 : 2 ≤ d := by omega
      have hp_dvd_m : leastPrimeFactor m ∣ m :=
        Nat.dvd_of_mod_eq_zero (leastPrimeFactor_spec hm).2.2.1
      have hd_dvd_m : d ∣ m := Nat.dvd_trans hd_dvd hp_dvd_m
      exact hmin d hd2 hd_lt (Nat.mod_eq_zero_of_dvd hd_dvd_m)

/-- Strip all factors of `p` out of `m`, returning `(exponent, quotient)`. -/
def stripFactor (m p : Nat) : Nat × Nat :=
  if 2 ≤ p ∧ p ≤ m ∧ m % p = 0 then
    let res := stripFactor (m / p) p
    (res.1 + 1, res.2)
  else (0, m)
termination_by m
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

theorem stripFactor_spec :
    ∀ (m p : Nat), 2 ≤ p → 1 ≤ m →
      m = p ^ (stripFactor m p).1 * (stripFactor m p).2 ∧
        1 ≤ (stripFactor m p).2 ∧
        (stripFactor m p).2 ≤ m ∧
        (m % p = 0 → 1 ≤ (stripFactor m p).1 ∧ (stripFactor m p).2 < m) ∧
        (stripFactor m p).2 % p ≠ 0
  | m, p => fun hp hm => by
      by_cases hcond : 2 ≤ p ∧ p ≤ m ∧ m % p = 0
      · have hstep : stripFactor m p =
            ((stripFactor (m / p) p).1 + 1, (stripFactor (m / p) p).2) := by
          conv_lhs => rw [stripFactor]
          simp [hcond]
        rw [hstep]
        have hm_div : 1 ≤ m / p := by
          have : 0 < m / p := Nat.div_pos hcond.2.1 (by omega)
          omega
        have ih := stripFactor_spec (m / p) p hp hm_div
        have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hcond.2.2
        have hmul : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
        have hlt_m : m / p < m := Nat.div_lt_self (by omega) (by omega)
        refine ⟨?_, ih.2.1, by omega, ?_, ih.2.2.2.2⟩
        · rw [Nat.pow_succ', Nat.mul_assoc, ← ih.1, ← hmul]
        · intro _
          exact ⟨by omega, by omega⟩
      · have hstep : stripFactor m p = (0, m) := by
          conv_lhs => rw [stripFactor]
          simp [hcond]
        rw [hstep]
        have hnotmod : m % p ≠ 0 := by
          intro hm0
          by_cases hpm : p ≤ m
          · exact hcond ⟨hp, hpm, hm0⟩
          · have hlt : m < p := by omega
            have : m % p = m := Nat.mod_eq_of_lt hlt
            omega
        exact ⟨by simp, hm, le_rfl, fun hm0 => absurd hm0 hnotmod, hnotmod⟩
termination_by m _ => m
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- Prime-power decomposition of `m`: list of `(p, e)` with `p` prime, `1 ≤ e`, and product `m`. -/
def primePowerFactors (m : Nat) : List (Nat × Nat) :=
  if _h : 2 ≤ m then
    let p := leastPrimeFactor m
    let sr := stripFactor m p
    (p, sr.1) :: primePowerFactors sr.2
  else []
termination_by m
decreasing_by
  have hspec := leastPrimeFactor_spec (by assumption)
  have hstrip := stripFactor_spec m (leastPrimeFactor m) hspec.1 (by omega)
  exact (hstrip.2.2.2.1 hspec.2.2.1).2

theorem primePowerFactors_cons {m : Nat} (hm : 2 ≤ m) :
    primePowerFactors m =
      (leastPrimeFactor m, (stripFactor m (leastPrimeFactor m)).1) ::
        primePowerFactors (stripFactor m (leastPrimeFactor m)).2 := by
  conv_lhs => rw [primePowerFactors]
  simp [hm]

theorem primePowerFactors_of_le_one {m : Nat} (hm : m ≤ 1) :
    primePowerFactors m = [] := by
  conv_lhs => rw [primePowerFactors]
  have hnot : ¬ 2 ≤ m := by omega
  simp [hnot]

/-- Product of prime powers `∏ (p, e) ∈ fs, p ^ e`. -/
def primePowerProd : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: fs => p ^ e * primePowerProd fs

theorem primePowerFactors_spec :
    ∀ (m : Nat), 1 ≤ m →
      primePowerProd (primePowerFactors m) = m ∧
        (∀ pe ∈ primePowerFactors m, IsPrimeNat pe.1 ∧ 1 ≤ pe.2) ∧
        (primePowerFactors m).length ≤ floorLog2 m
  | m => fun hm => by
      by_cases h2 : 2 ≤ m
      · rw [primePowerFactors_cons h2]
        have hpf := leastPrimeFactor_spec h2
        have hprime := leastPrimeFactor_isPrime h2
        have hs := stripFactor_spec m (leastPrimeFactor m) hpf.1 (by omega)
        have hm0 := (hs.2.2.2.1 hpf.2.2.1).1
        have ih := primePowerFactors_spec (stripFactor m (leastPrimeFactor m)).2 hs.2.1
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [primePowerProd]
          rw [ih.1]
          exact hs.1.symm
        · intro pe hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · exact ⟨hprime, hm0⟩
          · exact ih.2.1 pe hrest
        · have hrest_le : (stripFactor m (leastPrimeFactor m)).2 ≤ m / 2 := by
            have h1 : leastPrimeFactor m ^ 1 ≤
                leastPrimeFactor m ^ (stripFactor m (leastPrimeFactor m)).1 :=
              Nat.pow_le_pow_right (by omega) hm0
            have hp_le : leastPrimeFactor m ≤
                leastPrimeFactor m ^ (stripFactor m (leastPrimeFactor m)).1 := by
              simpa using h1
            have hpow_ge2 : 2 ≤ leastPrimeFactor m ^ (stripFactor m (leastPrimeFactor m)).1 :=
              le_trans hpf.1 hp_le
            have hmul_le : 2 * (stripFactor m (leastPrimeFactor m)).2 ≤ m := by
              calc
                2 * (stripFactor m (leastPrimeFactor m)).2
                    ≤ leastPrimeFactor m ^ (stripFactor m (leastPrimeFactor m)).1 *
                        (stripFactor m (leastPrimeFactor m)).2 :=
                      Nat.mul_le_mul_right _ hpow_ge2
                _ = m := hs.1.symm
            omega
          have hfl : floorLog2 (stripFactor m (leastPrimeFactor m)).2 ≤ floorLog2 (m / 2) :=
            floorLog2_mono hrest_le
          rw [floorLog2_step h2]
          dsimp only [List.length_cons]
          omega
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [primePowerFactors_of_le_one (by omega)]
        simp [primePowerProd]
termination_by m => m
decreasing_by
  have hspec := leastPrimeFactor_spec h2
  have hstrip := stripFactor_spec m (leastPrimeFactor m) hspec.1 (by omega)
  exact (hstrip.2.2.2.1 hspec.2.2.1).2

/-! ## Section 2: `E10a` Part 1 — Prime-Power Binomial Characterization, `SymTerm` Algebra & Beigel–Tarui `ACC^0[m] → SYM⁺` -/

/-! ### Part 2A: Constructive Number Theory for `MOD_{p^e}` (`IsPrimeNat` & Vandermonde) -/

theorem isPrimeNat_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hg_cases := hp.2 (Nat.gcd p a) hg_dvd_p
    have hg1 : Nat.gcd p a = 1 := by
      rcases hg_cases with h1 | hp_eq
      · exact h1
      · exfalso
        have hg_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        rw [hp_eq] at hg_dvd_a
        exact hpa hg_dvd_a
    have hcop : Nat.Coprime p a := hg1
    exact hcop.dvd_of_dvd_mul_left hdvd

theorem isPrimeNat_dvd_pow {p a : Nat} (hp : IsPrimeNat p) :
    ∀ k : Nat, p ∣ a ^ k → p ∣ a
  | 0 => fun h => by
      simp only [Nat.pow_zero] at h
      have hp1 : p ≤ 1 := Nat.le_of_dvd (by decide) h
      have hp2 := hp.1
      omega
  | k + 1 => fun h => by
      rw [Nat.pow_succ'] at h
      rcases isPrimeNat_dvd_mul hp h with hpa | hpk
      · exact hpa
      · exact isPrimeNat_dvd_pow hp k hpk

theorem nat_choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → Nat.choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
      rw [Nat.choose_succ_succ, nat_choose_eq_zero_of_lt h1, nat_choose_eq_zero_of_lt h2]

theorem nat_choose_self : ∀ n : Nat, Nat.choose n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [Nat.choose_succ_succ, nat_choose_self n, nat_choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem nat_choose_one_right : ∀ n : Nat, Nat.choose n 1 = n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.choose_succ_succ, Nat.choose_zero_right, nat_choose_one_right n, Nat.add_comm]

theorem succ_mul_choose_eq : ∀ (n k : Nat),
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
      rw [nat_choose_eq_zero_of_lt (by omega : 1 < k + 2),
        nat_choose_eq_zero_of_lt (by omega : 0 < k + 1), Nat.mul_zero, Nat.mul_zero]
  | n + 1, 0 => by
      rw [Nat.zero_add, Nat.one_mul, Nat.choose_zero_right, Nat.mul_one, nat_choose_one_right]
  | n + 1, k' + 1 => by
      have ih1 := succ_mul_choose_eq n k'
      have ih2 := succ_mul_choose_eq n (k' + 1)
      have hsub1 : k' + 2 = 1 + (k' + 1) := by omega
      have hsub2 : n + 2 = (n + 1) + 1 := by omega
      calc
        (k' + 1 + 1) * Nat.choose (n + 1 + 1) (k' + 1 + 1)
            = (k' + 2) * (Nat.choose (n + 1) (k' + 1) + Nat.choose (n + 1) (k' + 2)) := by
                rw [Nat.choose_succ_succ (n + 1) (k' + 1)]
        _ = (k' + 2) * Nat.choose (n + 1) (k' + 1) +
              (k' + 2) * Nat.choose (n + 1) (k' + 2) := by rw [Nat.mul_add]
        _ = Nat.choose (n + 1) (k' + 1) + (k' + 1) * Nat.choose (n + 1) (k' + 1) +
              (k' + 1 + 1) * Nat.choose (n + 1) (k' + 1 + 1) := by
                rw [hsub1, Nat.add_mul, Nat.one_mul]
        _ = Nat.choose (n + 1) (k' + 1) + (n + 1) * Nat.choose n k' +
              (n + 1) * Nat.choose n (k' + 1) := by
                rw [ih1, ih2]
        _ = Nat.choose (n + 1) (k' + 1) +
              (n + 1) * (Nat.choose n k' + Nat.choose n (k' + 1)) := by
                rw [Nat.add_assoc, ← Nat.mul_add]
        _ = Nat.choose (n + 1) (k' + 1) + (n + 1) * Nat.choose (n + 1) (k' + 1) := by
                rw [← Nat.choose_succ_succ n k']
        _ = (n + 1 + 1) * Nat.choose (n + 1) (k' + 1) := by
                rw [Nat.add_mul (n + 1) 1 (Nat.choose (n + 1) (k' + 1)), Nat.one_mul,
                  Nat.add_comm ((n + 1) * _)]

theorem mul_choose_eq {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
  have hn' : n = (n - 1) + 1 := by omega
  have hk' : k = (k - 1) + 1 := by omega
  rw [hn', hk']
  exact succ_mul_choose_eq (n - 1) (k - 1)

theorem isPrimeNat_dvd_choose_pow {p : Nat} (hp : IsPrimeNat p) :
    ∀ (t j : Nat), 0 < j → j < p ^ t → Nat.choose (p ^ t) j % p = 0
  | 0, j, hj0, hjt => by
      rw [Nat.pow_zero] at hjt
      omega
  | t + 1, j, hj0, hjt => by
      have hp2 : 2 ≤ p := hp.1
      have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp2
      have hp_pow_ge1 : 1 ≤ p ^ (t + 1) := Nat.one_le_pow (t + 1) p hp_pos
      have hmul : j * Nat.choose (p ^ (t + 1)) j =
          p ^ (t + 1) * Nat.choose (p ^ (t + 1) - 1) (j - 1) :=
        mul_choose_eq hp_pow_ge1 hj0
      have hs := stripFactor_spec j p hp2 hj0
      set s := (stripFactor j p).1
      set a := (stripFactor j p).2
      have hja : j = p ^ s * a := hs.1
      have ha_not : ¬ (p ∣ a) := fun hd => hs.2.2.2.2 (Nat.mod_eq_zero_of_dvd hd)
      have hs_lt : s < t + 1 := by
        by_cases hge : t + 1 ≤ s
        · have hp_s : p ^ (t + 1) ≤ p ^ s := Nat.pow_le_pow_right hp_pos hge
          have h1 : p ^ s * 1 ≤ p ^ s * a := Nat.mul_le_mul_left (p ^ s) hs.2.1
          clear * - hja hp_s h1 hjt; omega
        · exact Nat.lt_of_not_le hge
      have hpow_split : p ^ (t + 1) = p ^ s * p ^ (t + 1 - s) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs_lt)]
      have hmul' : p ^ s * (a * Nat.choose (p ^ (t + 1)) j) =
          p ^ s * (p ^ (t + 1 - s) * Nat.choose (p ^ (t + 1) - 1) (j - 1)) := by
        calc
          p ^ s * (a * Nat.choose (p ^ (t + 1)) j)
              = (p ^ s * a) * Nat.choose (p ^ (t + 1)) j := (Nat.mul_assoc _ _ _).symm
          _ = j * Nat.choose (p ^ (t + 1)) j := by rw [← hja]
          _ = p ^ (t + 1) * Nat.choose (p ^ (t + 1) - 1) (j - 1) := hmul
          _ = (p ^ s * p ^ (t + 1 - s)) * Nat.choose (p ^ (t + 1) - 1) (j - 1) := by
                rw [← hpow_split]
          _ = p ^ s * (p ^ (t + 1 - s) * Nat.choose (p ^ (t + 1) - 1) (j - 1)) :=
                Nat.mul_assoc _ _ _
      have hcancel : a * Nat.choose (p ^ (t + 1)) j =
          p ^ (t + 1 - s) * Nat.choose (p ^ (t + 1) - 1) (j - 1) :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp_pos) hmul'
      have hp_dvd_pow : p ∣ p ^ (t + 1 - s) := by
        rw [show t + 1 - s = (t - s) + 1 by clear * - hs_lt; omega, Nat.pow_succ']
        exact Nat.dvd_mul_right p _
      have hp_dvd_prod : p ∣ a * Nat.choose (p ^ (t + 1)) j := by
        rw [hcancel]
        exact Nat.dvd_trans hp_dvd_pow (Nat.dvd_mul_right _ _)
      rcases isPrimeNat_dvd_mul hp hp_dvd_prod with ha_dvd | hch_dvd
      · exact absurd ha_dvd ha_not
      · exact Nat.mod_eq_zero_of_dvd hch_dvd

theorem natSumList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    natSumList (x :: xs) f = f x + natSumList xs f := by
  have hgen : ∀ (acc : Nat) (l : List α),
      List.foldl (fun a y => a + f y) acc l = acc + List.foldl (fun a y => a + f y) 0 l := by
    intro acc l
    induction l generalizing acc with
    | nil => exact (Nat.add_zero acc).symm
    | cons z zs ih =>
        simp only [List.foldl_cons]
        rw [ih (acc + f z), ih (0 + f z), Nat.add_assoc, Nat.zero_add]
  simp only [natSumList, List.foldl_cons, Nat.zero_add]
  exact hgen (f x) xs

theorem natSumList_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natSumList (l₁ ++ l₂) f = natSumList l₁ f + natSumList l₂ f := by
  induction l₁ with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
      rw [List.cons_append, natSumList_cons, natSumList_cons, ih]
      omega

theorem natSumList_mod {α : Type} (l : List α) (f : α → Nat) (M : Nat) :
    natSumList l f % M = natSumList l (fun x => f x % M) % M := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [natSumList_cons, natSumList_cons]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem natSumList_ext_mod {α : Type} (l : List α) (f g : α → Nat) (M : Nat)
    (h : ∀ x ∈ l, f x % M = g x % M) :
    natSumList l f % M = natSumList l g % M := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [natSumList_cons, natSumList_cons]
      have hx : f x % M = g x % M := h x List.mem_cons_self
      have hxs : natSumList xs f % M = natSumList xs g % M :=
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [Nat.add_mod, hx, hxs, ← Nat.add_mod]

theorem natSumList_add {α : Type} (l : List α) (f g : α → Nat) :
    natSumList l (fun x => f x + g x) = natSumList l f + natSumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [natSumList_cons, natSumList_cons, natSumList_cons, ih]
      omega

theorem natSumList_ext {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    natSumList l f = natSumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [natSumList_cons, natSumList_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem vandermonde_choose : ∀ (a b k : Nat),
    Nat.choose (a + b) k =
      natSumList (List.range (k + 1)) (fun j => Nat.choose a j * Nat.choose b (k - j))
  | a, 0, k => by
      have heq : natSumList (List.range (k + 1)) (fun j => Nat.choose a j * Nat.choose 0 (k - j)) =
          Nat.choose a k := by
        induction k with
        | zero =>
            simp only [List.range_succ, List.range_zero, List.nil_append, natSumList,
              List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.sub_self,
              Nat.choose_zero_right, nat_choose_self 0, Nat.mul_one]
        | succ k' _ =>
            rw [List.range_succ, natSumList_append]
            have hzeros : natSumList (List.range (k' + 1))
                (fun j => Nat.choose a j * Nat.choose 0 (k' + 1 - j)) = 0 := by
              have hzero_all : ∀ l : List Nat, (∀ j ∈ l, j ≤ k') →
                  natSumList l (fun j => Nat.choose a j * Nat.choose 0 (k' + 1 - j)) = 0 := by
                intro l hl
                induction l with
                | nil => rfl
                | cons x xs ihx =>
                    rw [natSumList_cons]
                    have hx : x ≤ k' := hl x List.mem_cons_self
                    have hsub : k' + 1 - x = (k' - x) + 1 := by omega
                    rw [hsub, Nat.choose_zero_succ, Nat.mul_zero, Nat.zero_add]
                    exact ihx (fun y hy => hl y (List.mem_cons_of_mem _ hy))
              exact hzero_all (List.range (k' + 1)) (fun j hj => by
                rw [List.mem_range] at hj; omega)
            rw [hzeros, Nat.zero_add]
            simp only [natSumList, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.sub_self,
              nat_choose_self 0, Nat.mul_one]
      rw [Nat.add_zero, heq]
  | a, b + 1, 0 => by
      simp only [List.range_succ, List.range_zero, List.nil_append, natSumList,
        List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.sub_zero,
        Nat.choose_zero_right, Nat.mul_one]
  | a, b + 1, k + 1 => by
      have ih1 := vandermonde_choose a b k
      have ih2 := vandermonde_choose a b (k + 1)
      rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.choose_succ_succ (a + b) k]
      rw [ih1, ih2]
      rw [List.range_succ (n := k + 1), natSumList_append]
      conv_rhs => rw [natSumList_append]
      have htail : natSumList [k + 1] (fun j => Nat.choose a j * Nat.choose b (k + 1 - j)) =
          natSumList [k + 1] (fun j => Nat.choose a j * Nat.choose (b + 1) (k + 1 - j)) := by
        simp only [natSumList, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.sub_self,
          Nat.choose_zero_right]
      have hhead :
          natSumList (List.range (k + 1)) (fun j => Nat.choose a j * Nat.choose b (k - j)) +
            natSumList (List.range (k + 1)) (fun j => Nat.choose a j * Nat.choose b (k + 1 - j)) =
          natSumList (List.range (k + 1))
            (fun j => Nat.choose a j * Nat.choose (b + 1) (k + 1 - j)) := by
        rw [← natSumList_add]
        apply natSumList_ext
        intro j hj
        rw [List.mem_range] at hj
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ b (k - j), Nat.mul_add]
      omega

theorem choose_pow_prime_mul_mod {p : Nat} (hp : IsPrimeNat p) (t : Nat) :
    ∀ q : Nat, Nat.choose (p ^ t * q) (p ^ t) % p = q % p
  | 0 => by
      have hp1 : 1 ≤ p ^ t := Nat.one_le_pow t p (by have := hp.1; omega)
      have h0 : Nat.choose 0 (p ^ t) = 0 := by
        cases hpt : p ^ t with
        | zero => exfalso; omega
        | succ m => exact Nat.choose_zero_succ m
      rw [Nat.mul_zero, h0]
  | q + 1 => by
      have ih := choose_pow_prime_mul_mod hp t q
      rw [Nat.mul_add, Nat.mul_one, vandermonde_choose, natSumList_mod]
      rw [List.range_succ (n := p ^ t), natSumList_append]
      have hsplit0 : ∀ n : Nat, 1 ≤ n → List.range n = 0 :: List.map Nat.succ (List.range (n - 1)) := by
        intro n hn
        cases n with
        | zero => omega
        | succ m =>
            rw [Nat.succ_sub_one, List.range_succ_eq_map]
      have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p (by have := hp.1; omega)
      have hm_zeros : natSumList (List.range (p ^ t))
          (fun j => (Nat.choose (p ^ t * q) j * Nat.choose (p ^ t) (p ^ t - j)) % p) =
          Nat.choose (p ^ t) (p ^ t) % p := by
        rw [hsplit0 (p ^ t) hpt1, natSumList_cons]
        have htail0 : ∀ l : List Nat, (∀ j ∈ l, 1 ≤ j ∧ j < p ^ t) →
            natSumList l (fun j => (Nat.choose (p ^ t * q) j * Nat.choose (p ^ t) (p ^ t - j)) % p) = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ihx =>
              rw [natSumList_cons]
              have hx := hl x List.mem_cons_self
              have hdvd := isPrimeNat_dvd_choose_pow hp t (p ^ t - x) (by omega) (by omega)
              have hterm : (Nat.choose (p ^ t * q) x * Nat.choose (p ^ t) (p ^ t - x)) % p = 0 := by
                rw [Nat.mul_mod, hdvd, Nat.mul_zero, Nat.zero_mod]
              rw [hterm, Nat.zero_add]
              exact ihx (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        have hmap := htail0 (List.map Nat.succ (List.range (p ^ t - 1))) (fun j hj => by
          rw [List.mem_map] at hj
          rcases hj with ⟨j0, hj0, rfl⟩
          rw [List.mem_range] at hj0
          exact ⟨Nat.succ_pos _, by omega⟩)
        rw [hmap, Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.one_mul]
      rw [Nat.add_mod, hm_zeros]
      simp only [natSumList, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.sub_self,
        Nat.choose_zero_right, Nat.mul_one, nat_choose_self]
      rw [Nat.mod_mod, ih, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.add_comm (q % p) (1 % p)]
      simp only [Nat.mod_mod]

theorem dvd_pow_prime_iff_forall_choose {p : Nat} (hp : IsPrimeNat p) :
    ∀ e c : Nat, p ^ e ∣ c ↔ ∀ t : Nat, t < e → Nat.choose c (p ^ t) % p = 0 := by
  intro e c
  have hp2 : 2 ≤ p := hp.1
  constructor
  · intro hdvd t ht
    by_cases hc0 : c = 0
    · subst hc0
      have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
      cases hpt : p ^ t with
      | zero => omega
      | succ k => rw [Nat.choose_zero_succ, Nat.zero_mod]
    · have hc1 : 1 ≤ c := by omega
      have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
      have hmul := mul_choose_eq hc1 hpt1
      have hpt1_dvd : p ^ (t + 1) ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
      have hce : p ^ (t + 1) ∣ c := Nat.dvd_trans hpt1_dvd hdvd
      rcases hce with ⟨q, hq⟩
      have hmul' : p ^ t * Nat.choose c (p ^ t) = p ^ t * (p * q * Nat.choose (c - 1) (p ^ t - 1)) := by
        calc
          p ^ t * Nat.choose c (p ^ t) = c * Nat.choose (c - 1) (p ^ t - 1) := hmul
          _ = (p ^ (t + 1) * q) * Nat.choose (c - 1) (p ^ t - 1) := by rw [hq]
          _ = (p ^ t * p * q) * Nat.choose (c - 1) (p ^ t - 1) := by rw [Nat.pow_succ]
          _ = p ^ t * (p * q * Nat.choose (c - 1) (p ^ t - 1)) := by
            rw [Nat.mul_assoc (p ^ t) p q, Nat.mul_assoc (p ^ t) (p * q)]
      have hpos : 0 < p ^ t := Nat.one_le_pow t p (Nat.lt_of_lt_of_le Nat.zero_lt_two hp2)
      have hcancel := Nat.eq_of_mul_eq_mul_left hpos hmul'
      rw [hcancel, Nat.mul_assoc]
      exact Nat.mul_mod_right p _
  · intro hall
    have hstep : ∀ k : Nat, k ≤ e → p ^ k ∣ c := by
      intro k hk
      induction k with
      | zero => rw [Nat.pow_zero]; exact Nat.one_dvd c
      | succ k' ih =>
          rcases ih (Nat.le_of_succ_le hk) with ⟨q, hq⟩
          have hch := hall k' (by clear * - hk; omega)
          rw [hq, choose_pow_prime_mul_mod hp k' q] at hch
          rcases Nat.dvd_of_mod_eq_zero hch with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          rw [hq, hr, Nat.pow_succ, Nat.mul_assoc]
    exact hstep e le_rfl

/-! ### Part 2B: `SymTerm` Polynomial Bounds, Elementary Symmetric DP & `MOD_{p^e}` Compilation -/

theorem evalTermSumMask_nil (n mask : Nat) :
    evalTermSumMask n [] mask = 0 := rfl

theorem evalTermSumMask_cons (n : Nat) (t : SymTerm) (ts : List SymTerm) (mask : Nat) :
    evalTermSumMask n (t :: ts) mask =
      (if monomialMask n t.mask mask = true then t.weight else 0) +
        evalTermSumMask n ts mask := by
  have hgen : ∀ (acc : Nat) (l : List SymTerm),
      List.foldl (fun a u => a + if monomialMask n u.mask mask = true then u.weight else 0) acc l =
        acc + List.foldl (fun a u => a + if monomialMask n u.mask mask = true then u.weight else 0) 0 l := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons u us ih =>
        simp only [List.foldl_cons]
        rw [ih (acc + _), ih (0 + _)]
        omega
  simp only [evalTermSumMask, List.foldl_cons, Nat.zero_add]
  exact hgen _ ts

theorem evalTermSumMask_polyConstTerms (n c mask : Nat) :
    evalTermSumMask n (polyConstTerms c) mask = c := by
  by_cases hc : c = 0
  · subst hc
    simp only [polyConstTerms, ↓reduceIte, evalTermSumMask_nil]
  · simp only [polyConstTerms, hc, ↓reduceIte, evalTermSumMask_cons, evalTermSumMask_nil,
      Nat.add_zero]
    have hm0 : monomialMask n 0 mask = true := by
      induction n generalizing mask with
      | zero => rfl
      | succ n' ih =>
          have hstep : monomialMask (n' + 1) 0 mask =
              ((!decide (2 ^ n' ≤ 0) || decide (2 ^ n' ≤ mask)) &&
                monomialMask n' (0 % 2 ^ n') (mask % 2 ^ n')) := rfl
          rw [hstep]
          have h0lt : ¬ (2 ^ n' ≤ 0) := Nat.not_le_of_lt Nat.one_le_two_pow
          simp only [h0lt, decide_false, Bool.not_false, Bool.true_or, Bool.true_and, Nat.zero_mod]
          exact ih (mask % 2 ^ n')
    simp only [hm0, ↓reduceIte]

def polyScaleTerms (c : Nat) (ts : List SymTerm) : List SymTerm :=
  ts.map (fun t => ⟨c * t.weight, t.mask⟩)

theorem polyScaleTerms_length (c : Nat) (ts : List SymTerm) :
    (polyScaleTerms c ts).length = ts.length :=
  List.length_map _

theorem evalTermSumMask_polyScaleTerms (n c : Nat) (ts : List SymTerm) (mask : Nat) :
    evalTermSumMask n (polyScaleTerms c ts) mask = c * evalTermSumMask n ts mask := by
  induction ts with
  | nil => simp only [polyScaleTerms, List.map_nil, evalTermSumMask_nil, Nat.mul_zero]
  | cons t ts ih =>
      simp only [polyScaleTerms, List.map_cons, evalTermSumMask_cons]
      have ih' : evalTermSumMask n (List.map (fun t => { weight := c * t.weight, mask := t.mask }) ts) mask =
          c * evalTermSumMask n ts mask := ih
      rw [ih']
      by_cases h : monomialMask n t.mask mask = true
      · simp only [h, ↓reduceIte]
        rw [Nat.mul_add]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem polyAddTerms_length (t₁ t₂ : List SymTerm) :
    (polyAddTerms t₁ t₂).length = t₁.length + t₂.length :=
  List.length_append

theorem evalTermSumMask_polyAddTerms (n : Nat) (t₁ t₂ : List SymTerm) (mask : Nat) :
    evalTermSumMask n (polyAddTerms t₁ t₂) mask =
      evalTermSumMask n t₁ mask + evalTermSumMask n t₂ mask :=
  evalTermSumMask_append n t₁ t₂ mask

theorem polyModTerms_length (M : Nat) (ts : List SymTerm) :
    (polyModTerms M ts).length = ts.length :=
  List.length_map _

theorem polyMulTerms_length (n : Nat) (t₁ t₂ : List SymTerm) :
    (polyMulTerms n t₁ t₂).length = t₁.length * t₂.length := by
  induction t₁ with
  | nil => simp only [polyMulTerms, List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons a as ih =>
      simp only [polyMulTerms, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons] at ih ⊢
      rw [ih, Nat.succ_mul, Nat.add_comm]

theorem popcount_zero (n : Nat) : popcount n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
      have hstep : popcount (n' + 1) 0 =
          (if 2 ^ n' ≤ 0 then 1 else 0) + popcount n' (0 % 2 ^ n') := rfl
      rw [hstep]
      have hnot : ¬ (2 ^ n' ≤ 0) := Nat.not_le_of_lt Nat.one_le_two_pow
      simp only [hnot, ↓reduceIte, Nat.zero_mod, Nat.zero_add]
      exact ih

theorem popcount_pow_two : ∀ n k : Nat, k < n → popcount n (2 ^ k) = 1
  | 0, k, hk => by omega
  | n + 1, k, hk => by
      have hstep : popcount (n + 1) (2 ^ k) =
          (if 2 ^ n ≤ 2 ^ k then 1 else 0) + popcount n (2 ^ k % 2 ^ n) := rfl
      rw [hstep]
      by_cases hkn : k = n
      · subst hkn
        simp only [Nat.mod_self, popcount_zero, le_refl, ↓reduceIte, Nat.add_zero]
      · have hlt : k < n := by clear * - hk hkn; omega
        have hlt_pow : 2 ^ k < 2 ^ n := nat_pow_lt_pow_right (Nat.lt_succ_self 1) hlt
        have hnot : ¬ (2 ^ n ≤ 2 ^ k) := Nat.not_le_of_lt hlt_pow
        have hmod : 2 ^ k % 2 ^ n = 2 ^ k := Nat.mod_eq_of_lt hlt_pow
        simp only [hnot, ↓reduceIte, hmod, popcount_pow_two n k hlt, Nat.zero_add]

theorem varMask_lt {n i : Nat} (hi : i < n) : varMask n i < 2 ^ n := by
  unfold varMask
  exact nat_pow_lt_pow_right (by decide) (by omega)

theorem popcount_varMask {n i : Nat} (hi : i < n) : popcount n (varMask n i) = 1 := by
  unfold varMask
  exact popcount_pow_two n (n - 1 - i) (by omega)

def SymPolyWF (n d W : Nat) (ts : List SymTerm) : Prop :=
  ∀ u ∈ ts, u.mask < 2 ^ n ∧ popcount n u.mask ≤ d ∧ u.weight ≤ W

theorem symPolyWF_mono {n d₁ d₂ W₁ W₂ : Nat} (hd : d₁ ≤ d₂) (hW : W₁ ≤ W₂)
    {ts : List SymTerm} (h : SymPolyWF n d₁ W₁ ts) : SymPolyWF n d₂ W₂ ts := by
  intro u hu
  have hu' := h u hu
  exact ⟨hu'.1, le_trans hu'.2.1 hd, le_trans hu'.2.2 hW⟩

theorem symPolyWF_polyConstTerms (n c : Nat) : SymPolyWF n 0 c (polyConstTerms c) := by
  intro u hu
  by_cases hc : c = 0
  · simp [polyConstTerms, hc] at hu
  · simp only [polyConstTerms, hc, ↓reduceIte, List.mem_singleton] at hu
    subst hu
    exact ⟨Nat.one_le_pow n 2 (by decide), by rw [popcount_zero], le_rfl⟩

theorem symPolyWF_polyAddTerms {n d₁ d₂ W₁ W₂ : Nat} {t₁ t₂ : List SymTerm}
    (h₁ : SymPolyWF n d₁ W₁ t₁) (h₂ : SymPolyWF n d₂ W₂ t₂) :
    SymPolyWF n (max d₁ d₂) (max W₁ W₂) (polyAddTerms t₁ t₂) := by
  intro u hu
  simp only [polyAddTerms, List.mem_append] at hu
  rcases hu with hu₁ | hu₂
  · have h := h₁ u hu₁
    exact ⟨h.1, le_trans h.2.1 (Nat.le_max_left _ _), le_trans h.2.2 (Nat.le_max_left _ _)⟩
  · have h := h₂ u hu₂
    exact ⟨h.1, le_trans h.2.1 (Nat.le_max_right _ _), le_trans h.2.2 (Nat.le_max_right _ _)⟩

theorem symPolyWF_polyScaleTerms {n d W : Nat} (c : Nat) {ts : List SymTerm}
    (h : SymPolyWF n d W ts) : SymPolyWF n d (c * W) (polyScaleTerms c ts) := by
  intro u hu
  simp only [polyScaleTerms, List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  have hv' := h v hv
  exact ⟨hv'.1, hv'.2.1, Nat.mul_le_mul_left c hv'.2.2⟩

theorem symPolyWF_polyModTerms {n d W M : Nat} (hM : 0 < M) {ts : List SymTerm}
    (h : SymPolyWF n d W ts) : SymPolyWF n d (M - 1) (polyModTerms M ts) := by
  intro u hu
  simp only [polyModTerms, List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  have hv' := h v hv
  have hmod : v.weight % M < M := Nat.mod_lt v.weight hM
  dsimp only
  exact ⟨hv'.1, hv'.2.1, by omega⟩

theorem symPolyWF_polyMulTerms {n d₁ d₂ W₁ W₂ : Nat} {t₁ t₂ : List SymTerm}
    (h₁ : SymPolyWF n d₁ W₁ t₁) (h₂ : SymPolyWF n d₂ W₂ t₂) :
    SymPolyWF n (d₁ + d₂) (W₁ * W₂) (polyMulTerms n t₁ t₂) := by
  intro u hu
  simp only [polyMulTerms, List.mem_flatMap, List.mem_map] at hu
  rcases hu with ⟨a, ha, b, hb, rfl⟩
  have ha' := h₁ a ha
  have hb' := h₂ b hb
  refine ⟨maskUnion_lt n a.mask b.mask, ?_, Nat.mul_le_mul ha'.2.2 hb'.2.2⟩
  exact le_trans (popcount_maskUnion_le n a.mask b.mask) (Nat.add_le_add ha'.2.1 hb'.2.1)

theorem symPolyWF_polyEvalUnivar {n M d W : Nat} (hM : 0 < M)
    (coeffs : List Nat) {ts : List SymTerm} (hts : SymPolyWF n d W ts) :
    SymPolyWF n ((coeffs.length - 1) * d) (M - 1) (polyEvalUnivar n M coeffs ts) ∧
      (polyEvalUnivar n M coeffs ts).length ≤ (ts.length + 1) ^ coeffs.length := by
  induction coeffs with
  | nil =>
      refine ⟨(fun u hu => nomatch hu), Nat.zero_le _⟩
  | cons c cs ih =>
      simp only [polyEvalUnivar, List.foldr_cons] at ih ⊢
      have hlen_cs : (List.foldr (fun c acc =>
          polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts acc))) [] cs).length ≤
          (ts.length + 1) ^ cs.length := ih.2
      have hlen_step :
          (polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts
            (List.foldr (fun c acc =>
              polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts acc))) [] cs)))).length ≤
            (ts.length + 1) ^ (c :: cs).length := by
        rw [polyModTerms_length, polyAddTerms_length, polyMulTerms_length, List.length_cons,
          Nat.pow_succ]
        have hconst_len : (polyConstTerms c).length ≤ 1 := by
          by_cases hc : c = 0
          · simp only [polyConstTerms, hc, ↓reduceIte, List.length_nil, Nat.zero_le]
          · simp only [polyConstTerms, hc, ↓reduceIte, List.length_cons, List.length_nil, le_rfl]
        have hpow1 : 1 ≤ (ts.length + 1) ^ cs.length := Nat.one_le_pow _ _ (Nat.succ_pos _)
        calc
          (polyConstTerms c).length +
              ts.length * (List.foldr (fun c acc =>
                polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts acc))) [] cs).length
              ≤ 1 + ts.length * (ts.length + 1) ^ cs.length :=
                  Nat.add_le_add hconst_len (Nat.mul_le_mul_left _ hlen_cs)
          _ ≤ (ts.length + 1) ^ cs.length + ts.length * (ts.length + 1) ^ cs.length :=
              Nat.add_le_add_right hpow1 _
          _ = (ts.length + 1) ^ cs.length * (ts.length + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ts.length _, Nat.add_comm]
      refine ⟨?_, hlen_step⟩
      cases cs with
      | nil =>
          have hmul_nil : polyMulTerms n ts [] = [] :=
            List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
          rw [List.foldr_nil, hmul_nil]
          have hwf0 := symPolyWF_polyAddTerms (symPolyWF_polyConstTerms n c)
            (show SymPolyWF n 0 0 ([] : List SymTerm) from fun _ h => nomatch h)
          rw [Nat.zero_max] at hwf0
          have hdeg0 : SymPolyWF n (((c :: []).length - 1) * d) (max c 0)
              (polyAddTerms (polyConstTerms c) []) :=
            symPolyWF_mono (n := n) (d₁ := 0) (d₂ := ((c :: []).length - 1) * d)
              (W₁ := max c 0) (W₂ := max c 0) (Nat.zero_le _) le_rfl hwf0
          exact symPolyWF_polyModTerms hM hdeg0
      | cons c' cs' =>
          have hmul_wf := symPolyWF_polyMulTerms hts ih.1
          have hadd_wf := symPolyWF_polyAddTerms (symPolyWF_polyConstTerms n c) hmul_wf
          have hdeg_eq : max 0 (d + ((c' :: cs').length - 1) * d) =
              ((c :: c' :: cs').length - 1) * d := by
            simp only [List.length_cons, Nat.succ_sub_one, Nat.zero_max]
            rw [Nat.succ_mul, Nat.add_comm]
          have hsub : SymPolyWF n (((c :: c' :: cs').length - 1) * d) (max c (W * (M - 1)))
              (polyAddTerms (polyConstTerms c) (polyMulTerms n ts
                (List.foldr (fun c acc => polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts acc)))
                  [] (c' :: cs')))) :=
            symPolyWF_mono (Nat.le_of_eq hdeg_eq) le_rfl hadd_wf
          exact symPolyWF_polyModTerms hM hsub

theorem univarNatAdd_length_le : ∀ a b : List Nat,
    (univarNatAdd a b).length ≤ max a.length b.length
  | [], [] => by
      have h : univarNatAdd [] [] = [] := rfl
      rw [h]
      exact Nat.zero_le _
  | [], b :: bs => by
      have h : univarNatAdd [] (b :: bs) = b :: bs := rfl
      rw [h]
      exact Nat.le_max_right _ _
  | a :: as, [] => by
      have h : univarNatAdd (a :: as) [] = a :: as := rfl
      rw [h]
      exact Nat.le_max_left _ _
  | a :: as, b :: bs => by
      have hstep : univarNatAdd (a :: as) (b :: bs) = (a + b) :: univarNatAdd as bs := rfl
      rw [hstep]
      simp only [List.length_cons]
      have ih := univarNatAdd_length_le as bs
      omega

theorem univarNatMul_length_le : ∀ a b : List Nat,
    (univarNatMul a b).length ≤ a.length + max 1 b.length - 1
  | [], bs => by
      have h : univarNatMul [] bs = [] := rfl
      rw [h]
      rw [List.length_nil]
      exact Nat.zero_le _
  | a :: as, bs => by
      have hstep : univarNatMul (a :: as) bs =
          univarNatAdd (univarNatScale a bs) (0 :: univarNatMul as bs) := rfl
      rw [hstep]
      have ih := univarNatMul_length_le as bs
      have hadd := univarNatAdd_length_le (univarNatScale a bs) (0 :: univarNatMul as bs)
      have hsc : (univarNatScale a bs).length = bs.length := by simp [univarNatScale]
      rw [hsc, List.length_cons] at hadd
      simp only [List.length_cons]
      omega

theorem modAmpUnivar_length_le (M : Nat) :
    ∀ t : Nat, (modAmpUnivar M t).length ≤ 3 ^ t + 1
  | 0 => by
      have h0 : modAmpUnivar M 0 = [0, 1 % M] := rfl
      rw [h0]
      simp
  | t + 1 => by
      have ih := modAmpUnivar_length_le M t
      have hstep : modAmpUnivar M (t + 1) =
          univarNatMod M (univarNatAdd
            (univarNatScale (3 % M) (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t)))
            (univarNatScale ((M - 2 % M) % M)
              (univarNatMul (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t))
                (modAmpUnivar M t)))) := rfl
      rw [hstep]
      have hq_max : max 1 (modAmpUnivar M t).length ≤ 3 ^ t + 1 :=
        max_le (by have := Nat.one_le_pow t 3 (by decide); omega) ih
      have hq2_len : (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t)).length ≤
          2 * 3 ^ t + 1 := by
        have h := univarNatMul_length_le (modAmpUnivar M t) (modAmpUnivar M t)
        omega
      have hq2_max : max 1 (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t)).length ≤
          2 * 3 ^ t + 1 :=
        max_le (by have := Nat.one_le_pow t 3 (by decide); omega) hq2_len
      have hq3_len : (univarNatMul (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t))
          (modAmpUnivar M t)).length ≤ 3 ^ (t + 1) + 1 := by
        have h := univarNatMul_length_le
          (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t)) (modAmpUnivar M t)
        have hp3 : 3 ^ (t + 1) = 3 * 3 ^ t := Nat.pow_succ'
        omega
      simp only [univarNatMod, List.length_map]
      have hadd := univarNatAdd_length_le
        (univarNatScale (3 % M) (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t)))
        (univarNatScale ((M - 2 % M) % M)
          (univarNatMul (univarNatMul (modAmpUnivar M t) (modAmpUnivar M t)) (modAmpUnivar M t)))
      simp only [univarNatScale, List.length_map] at hadd
      have hle23 : 2 * 3 ^ t + 1 ≤ 3 ^ (t + 1) + 1 := by
        have hp3 : 3 ^ (t + 1) = 3 * 3 ^ t := Nat.pow_succ'
        omega
      exact le_trans hadd (max_le (le_trans hq2_len hle23) hq3_len)

def polyPowMod (n M : Nat) (ts : List SymTerm) : Nat → List SymTerm
  | 0 => polyConstTerms (1 % M)
  | k + 1 => polyModTerms M (polyMulTerms n ts (polyPowMod n M ts k))

theorem evalTermSumMask_polyPowMod (n M : Nat) (ts : List SymTerm) :
    ∀ k mask : Nat,
      evalTermSumMask n (polyPowMod n M ts k) mask % M =
        (evalTermSumMask n ts mask) ^ k % M
  | 0, mask => by
      simp [polyPowMod]
  | k + 1, mask => by
      simp only [polyPowMod, evalTermSumMask_polyModTerms, evalTermSumMask_polyMulTerms]
      have ih := evalTermSumMask_polyPowMod n M ts k mask
      rw [Nat.mul_mod, ih, ← Nat.mul_mod, Nat.pow_succ']

theorem polyPowMod_wf {n M d W : Nat} (hM : 0 < M) {ts : List SymTerm}
    (hts : SymPolyWF n d W ts) :
    ∀ k : Nat,
      SymPolyWF n (k * d) (M - 1) (polyPowMod n M ts k) ∧
        (polyPowMod n M ts k).length ≤ (ts.length + 1) ^ k
  | 0 => by
      have h0 : SymPolyWF n (0 * d) (M - 1) (polyConstTerms (1 % M)) :=
        symPolyWF_mono (Nat.le_of_eq (Nat.zero_mul d).symm) (Nat.le_sub_one_of_lt (Nat.mod_lt 1 hM))
          (symPolyWF_polyConstTerms n (1 % M))
      refine ⟨h0, ?_⟩
      by_cases h : 1 % M = 0 <;> simp [polyPowMod, polyConstTerms, h]
  | k + 1 => by
      have ih := polyPowMod_wf hM hts k
      refine ⟨?_, ?_⟩
      · have hmul := symPolyWF_polyMulTerms hts ih.1
        have hmod := symPolyWF_polyModTerms hM hmul
        rw [Nat.succ_mul, Nat.add_comm]
        exact hmod
      · simp only [polyPowMod, polyModTerms_length, polyMulTerms_length, Nat.pow_succ]
        have hmul_le : ts.length * (polyPowMod n M ts k).length ≤
            ts.length * (ts.length + 1) ^ k :=
          Nat.mul_le_mul_left _ ih.2
        have hstep : ts.length * (ts.length + 1) ^ k ≤
            (ts.length + 1) ^ k * (ts.length + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ts.length _]
          omega
        exact le_trans hmul_le hstep

theorem representsMod_constBool (n M : Nat) (b : Bool) :
    RepresentsMod n M (polyConstTerms (if b then 1 % M else 0)) (fun _ => b) := by
  intro mask _
  rw [evalTermSumMask_polyConstTerms]
  cases b <;> simp

def inputTerm (n M idx : Nat) : List SymTerm :=
  if idx < n then [{ weight := 1 % M, mask := varMask n idx }] else []

theorem inputTerm_wf {n M : Nat} (hM : 0 < M) (idx : Nat) :
    SymPolyWF n 1 (M - 1) (inputTerm n M idx) ∧ (inputTerm n M idx).length ≤ 1 := by
  by_cases hi : idx < n
  · refine ⟨?_, by simp [inputTerm, hi]⟩
    intro u hu
    simp only [inputTerm, hi, ↓reduceIte, List.mem_singleton] at hu
    subst hu
    have hmod : 1 % M < M := Nat.mod_lt 1 hM
    dsimp only
    exact ⟨varMask_lt hi, by rw [popcount_varMask hi], by omega⟩
  · refine ⟨fun u hu => by simp [inputTerm, hi] at hu, by simp [inputTerm, hi]⟩

theorem maskToWord_length (n mask : Nat) : (maskToWord n mask).length = n := by
  induction n generalizing mask with
  | zero => rfl
  | succ n' ih =>
      have hstep : maskToWord (n' + 1) mask =
          decide (2 ^ n' ≤ mask) :: maskToWord n' (mask % 2 ^ n') := rfl
      rw [hstep, List.length_cons, ih]

theorem lookup_ge_length {xs : List Bool} {i : Nat} (hi : xs.length ≤ i) :
    lookup xs i = false := by
  unfold lookup
  rw [List.getElem?_eq_none hi]
  rfl

theorem representsMod_input (n M idx : Nat) :
    RepresentsMod n M (inputTerm n M idx) (fun mask => lookup (maskToWord n mask) idx) := by
  intro mask _
  by_cases hi : idx < n
  · simp only [inputTerm, hi, ↓reduceIte, evalTermSumMask_cons, evalTermSumMask_nil, Nat.add_zero]
    have hlu := lookup_maskToWord n idx mask hi
    simp only [hlu]
    cases hmon : monomialMask n (varMask n idx) mask <;> simp
  · simp only [inputTerm, hi, ↓reduceIte, evalTermSumMask_nil]
    have hge : (maskToWord n mask).length ≤ idx := by
      rw [maskToWord_length]
      omega
    have hl : lookup (maskToWord n mask) idx = false := lookup_ge_length hge
    simp [hl]

def polyNotTerms (M : Nat) (ts : List SymTerm) : List SymTerm :=
  polyModTerms M (polyAddTerms (polyConstTerms (1 % M)) (polyScaleTerms (M - 1) ts))

theorem polyNotTerms_wf {n M d W : Nat} (hM : 0 < M) {ts : List SymTerm}
    (hts : SymPolyWF n d W ts) :
    SymPolyWF n d (M - 1) (polyNotTerms M ts) ∧
      (polyNotTerms M ts).length ≤ ts.length + 1 := by
  refine ⟨?_, ?_⟩
  · apply symPolyWF_polyModTerms hM
    have h1 := symPolyWF_polyConstTerms n (1 % M)
    have h2 := symPolyWF_polyScaleTerms (M - 1) hts
    exact symPolyWF_mono (by omega : max 0 d ≤ d) le_rfl (symPolyWF_polyAddTerms h1 h2)
  · simp only [polyNotTerms, polyModTerms_length, polyAddTerms_length, polyScaleTerms_length]
    by_cases h1 : 1 % M = 0
    · simp only [polyConstTerms, h1, ↓reduceIte, List.length_nil]
      omega
    · simp only [polyConstTerms, h1, ↓reduceIte, List.length_cons, List.length_nil]
      omega

theorem representsMod_not {n M : Nat} (hM : 1 ≤ M) {ts : List SymTerm} {f : Nat → Bool}
    (h : RepresentsMod n M ts f) :
    RepresentsMod n M (polyNotTerms M ts) (fun mask => !(f mask)) := by
  intro mask hmask
  simp only [polyNotTerms, evalTermSumMask_polyModTerms, evalTermSumMask_polyAddTerms,
    evalTermSumMask_polyConstTerms, evalTermSumMask_polyScaleTerms]
  have hf := h mask hmask
  rw [Nat.add_mod, Nat.mul_mod (M - 1), hf]
  by_cases hfb : f mask = true
  · simp only [hfb, ↓reduceIte, Bool.not_true]
    have hmul1 : ((M - 1) % M * (1 % M)) % M = (M - 1) % M := by
      rw [← Nat.mul_mod, Nat.mul_one]
    rw [hmul1, ← Nat.add_mod]
    have hmod1 : (1 % M + (M - 1)) % M = (1 + (M - 1)) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod1, show 1 + (M - 1) = M by omega, Nat.mod_self]
    simp
  · simp [hfb]

theorem representsMod_mul {n M : Nat} {t₁ t₂ : List SymTerm} {f₁ f₂ : Nat → Bool}
    (h₁ : RepresentsMod n M t₁ f₁) (h₂ : RepresentsMod n M t₂ f₂) :
    RepresentsMod n M (polyModTerms M (polyMulTerms n t₁ t₂))
      (fun mask => f₁ mask && f₂ mask) := by
  intro mask hmask
  simp only [evalTermSumMask_polyModTerms, evalTermSumMask_polyMulTerms]
  rw [Nat.mul_mod, h₁ mask hmask, h₂ mask hmask]
  by_cases hb1 : f₁ mask = true <;> by_cases hb2 : f₂ mask = true <;>
    simp [hb1, hb2]

def polyAndList (n M : Nat) : List (List SymTerm) → List SymTerm
  | [] => polyConstTerms (1 % M)
  | t :: ts => polyModTerms M (polyMulTerms n t (polyAndList n M ts))

theorem polyAndList_wf {n M d W : Nat} (hM : 0 < M) :
    ∀ (l : List (List SymTerm)) (L : Nat),
      (∀ t ∈ l, SymPolyWF n d W t ∧ t.length ≤ L) →
      SymPolyWF n (l.length * d) (M - 1) (polyAndList n M l) ∧
        (polyAndList n M l).length ≤ (L + 1) ^ l.length
  | [], L, _ => by
      refine ⟨?_, ?_⟩
      · have h0 := symPolyWF_polyConstTerms n (1 % M)
        exact symPolyWF_mono (n := n) (d₁ := 0) (d₂ := 0 * d) (W₁ := 1 % M) (W₂ := M - 1)
          (Nat.le_of_eq (Nat.zero_mul d).symm) (Nat.le_sub_one_of_lt (Nat.mod_lt 1 hM)) h0
      · dsimp only [polyAndList, polyConstTerms]; rw [List.length_nil, Nat.pow_zero]; split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
  | t :: ts, L, hl => by
      have ht := hl t List.mem_cons_self
      have ih := polyAndList_wf hM ts L (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      refine ⟨?_, ?_⟩
      · have hmul := symPolyWF_polyMulTerms ht.1 ih.1
        have hmod := symPolyWF_polyModTerms hM hmul
        rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact hmod
      · simp only [polyAndList, polyModTerms_length, polyMulTerms_length, List.length_cons,
          Nat.pow_succ']
        have h1 : t.length * (polyAndList n M ts).length ≤ L * (L + 1) ^ ts.length :=
          Nat.mul_le_mul ht.2 ih.2
        have h2 : L * (L + 1) ^ ts.length ≤ (L + 1) * (L + 1) ^ ts.length :=
          Nat.mul_le_mul_right _ (Nat.le_succ L)
        exact le_trans h1 h2

theorem representsMod_andList (n M : Nat) :
    ∀ pairs : List (List SymTerm × (Nat → Bool)),
      (∀ pr ∈ pairs, RepresentsMod n M pr.1 pr.2) →
      RepresentsMod n M (polyAndList n M (pairs.map Prod.fst))
        (fun mask => pairs.all (fun pr => pr.2 mask))
  | [], _ => by
      intro mask _
      rw [List.map_nil]; dsimp only [polyAndList]
      rw [evalTermSumMask_polyConstTerms, Nat.mod_mod]; rfl
  | pr :: prs, hprs => by
      intro mask hmask
      have hpr := hprs pr List.mem_cons_self mask hmask
      have ih := representsMod_andList n M prs (fun q hq => hprs q (List.mem_cons_of_mem _ hq)) mask hmask
      simp only [List.map_cons, polyAndList, evalTermSumMask_polyModTerms,
        evalTermSumMask_polyMulTerms, List.all_cons]
      rw [Nat.mul_mod, hpr, ih]
      if h1 : pr.2 mask = true then
        if h2 : prs.all (fun q => q.2 mask) = true then
          simp only [h1, h2, Bool.and_self, ↓reduceIte]
          rw [← Nat.mul_mod, Nat.mul_one]
        else
          simp only [h1, Bool.eq_false_iff.mpr h2, Bool.and_false, ↓reduceIte,
            Bool.false_eq_true, Nat.mul_zero, Nat.zero_mod]
      else
        simp only [Bool.eq_false_iff.mpr h1, Bool.false_and, ↓reduceIte,
          Bool.false_eq_true, Nat.zero_mul, Nat.zero_mod]

def polyOrList (n M : Nat) (tsList : List (List SymTerm)) : List SymTerm :=
  polyNotTerms M (polyAndList n M (tsList.map (polyNotTerms M)))

theorem polyOrList_wf {n M d W : Nat} (hM : 0 < M)
    (tsList : List (List SymTerm)) (L : Nat)
    (hl : ∀ t ∈ tsList, SymPolyWF n d W t ∧ t.length ≤ L) :
    SymPolyWF n (tsList.length * d) (M - 1) (polyOrList n M tsList) ∧
      (polyOrList n M tsList).length ≤ (L + 2) ^ tsList.length + 1 := by
  have hmapped : ∀ t ∈ tsList.map (polyNotTerms M), SymPolyWF n d (M - 1) t ∧ t.length ≤ L + 1 := by
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩
    have hs' := hl s hs
    have hnot := polyNotTerms_wf hM hs'.1
    exact ⟨hnot.1, le_trans hnot.2 (Nat.add_le_add_right hs'.2 1)⟩
  have hand := polyAndList_wf hM (tsList.map (polyNotTerms M)) (L + 1) hmapped
  rw [List.length_map] at hand
  have hnot := polyNotTerms_wf hM hand.1
  refine ⟨hnot.1, le_trans hnot.2 ?_⟩
  have heq : (L + 1) + 1 = L + 2 := rfl
  rw [heq]
  exact Nat.add_le_add_right hand.2 1

theorem representsMod_orList {n M : Nat} (hM : 1 ≤ M) :
    ∀ pairs : List (List SymTerm × (Nat → Bool)),
      (∀ pr ∈ pairs, RepresentsMod n M pr.1 pr.2) →
      RepresentsMod n M (polyOrList n M (pairs.map Prod.fst))
        (fun mask => pairs.any (fun pr => pr.2 mask)) := by
  intro pairs hprs
  have hnot_pairs : ∀ pr ∈ pairs.map (fun pr => (polyNotTerms M pr.1, fun m => !(pr.2 m))),
      RepresentsMod n M pr.1 pr.2 := by
    intro pr hpr
    rw [List.mem_map] at hpr
    rcases hpr with ⟨q, hq, rfl⟩
    exact representsMod_not hM (hprs q hq)
  have hand := representsMod_andList n M
    (pairs.map (fun pr => (polyNotTerms M pr.1, fun m => !(pr.2 m)))) hnot_pairs
  have houter := representsMod_not hM hand
  have hmap_eq : (pairs.map (fun pr => (polyNotTerms M pr.1, fun m => !(pr.2 m)))).map Prod.fst =
      (pairs.map Prod.fst).map (polyNotTerms M) := by
    rw [List.map_map, List.map_map]; rfl
  rw [hmap_eq] at houter
  intro mask hmask
  have ho := houter mask hmask
  simp only [polyOrList] at ho ⊢
  rw [ho]
  have hbool :
      ∀ (l : List (List SymTerm × (Nat → Bool))),
        (!(List.all (List.map (fun pr => (polyNotTerms M pr.1, fun m => !pr.2 m)) l)
            fun pr => pr.2 mask)) =
          l.any (fun pr => pr.2 mask) := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ihp =>
        simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_and, Bool.not_not, ihp]
  simp only [hbool pairs]

def elemSymStepAux (n M : Nat) (u prev : List SymTerm) :
    List (List SymTerm) → List (List SymTerm)
  | [] => []
  | d :: ds =>
      polyModTerms M (polyAddTerms d (polyMulTerms n u prev)) :: elemSymStepAux n M u d ds

def elemSymStep (n M : Nat) (u : List SymTerm) :
    List (List SymTerm) → List (List SymTerm)
  | [] => []
  | d0 :: ds => d0 :: elemSymStepAux n M u d0 ds

def elemSymInit (M K : Nat) : List (List SymTerm) :=
  polyConstTerms (1 % M) :: List.replicate K []

def elemSymDP (n M K : Nat) (inputs : List (List SymTerm)) : List (List SymTerm) :=
  inputs.foldr (elemSymStep n M) (elemSymInit M K)

theorem elemSymStepAux_length (n M : Nat) (u prev : List SymTerm) (ds : List (List SymTerm)) :
    (elemSymStepAux n M u prev ds).length = ds.length := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih =>
      simp only [elemSymStepAux, List.length_cons, ih]

theorem elemSymStep_length (n M : Nat) (u : List SymTerm) (dp : List (List SymTerm)) :
    (elemSymStep n M u dp).length = dp.length := by
  cases dp with
  | nil => rfl
  | cons d0 ds => simp [elemSymStep, elemSymStepAux_length]

theorem elemSymDP_length (n M K : Nat) (inputs : List (List SymTerm)) :
    (elemSymDP n M K inputs).length = K + 1 := by
  induction inputs with
  | nil => simp [elemSymDP, elemSymInit]
  | cons u us ih =>
      simp only [elemSymDP, List.foldr_cons] at ih ⊢
      rw [elemSymStep_length, ih]

theorem elemSymStepAux_getD (n M : Nat) (u prev : List SymTerm) (ds : List (List SymTerm))
    (j : Nat) (hj : j < ds.length) :
    (elemSymStepAux n M u prev ds).getD j [] =
      polyModTerms M (polyAddTerms (ds.getD j [])
        (polyMulTerms n u (match j with | 0 => prev | j' + 1 => ds.getD j' []))) := by
  induction ds generalizing prev j with
  | nil => rw [List.length_nil] at hj; omega
  | cons d ds ih =>
      cases j with
      | zero => simp only [elemSymStepAux, List.getD_cons_zero]
      | succ j' =>
          simp only [List.length_cons] at hj
          have ih' := ih d j' (by omega)
          simp only [elemSymStepAux, List.getD_cons_succ]
          rw [ih']
          cases j' <;> simp only [List.getD_cons_zero, List.getD_cons_succ]

theorem elemSymStep_getD_zero (n M : Nat) (u : List SymTerm) (d0 : List SymTerm)
    (ds : List (List SymTerm)) :
    (elemSymStep n M u (d0 :: ds)).getD 0 [] = d0 := by
  simp only [elemSymStep, List.getD_cons_zero]

theorem elemSymStep_getD_succ (n M : Nat) (u : List SymTerm) (dp : List (List SymTerm))
    (j : Nat) (hj : j + 1 < dp.length) :
    (elemSymStep n M u dp).getD (j + 1) [] =
      polyModTerms M (polyAddTerms (dp.getD (j + 1) [])
        (polyMulTerms n u (dp.getD j []))) := by
  cases dp with
  | nil => rw [List.length_nil] at hj; omega
  | cons d0 ds =>
      simp only [List.length_cons] at hj
      simp only [elemSymStep, List.getD_cons_succ]
      rw [elemSymStepAux_getD n M u d0 ds j (by omega)]
      cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ]

theorem list_getD_replicate_default {α : Type} (d : α) :
    ∀ (K j : Nat), (List.replicate K d).getD j d = d
  | 0, _ => rfl
  | K + 1, 0 => rfl
  | K + 1, j + 1 => by
      simp only [List.replicate_succ, List.getD_cons_succ]
      exact list_getD_replicate_default d K j

theorem elemSymDP_spec (n M K : Nat) :
    ∀ (pairs : List (List SymTerm × (Nat → Bool))),
      (∀ pr ∈ pairs, RepresentsMod n M pr.1 pr.2) →
      ∀ j : Nat, j ≤ K →
      ∀ mask < 2 ^ n,
        evalTermSumMask n ((elemSymDP n M K (pairs.map Prod.fst)).getD j []) mask % M =
          Nat.choose (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0)) j % M
  | [], _, j, hj, mask, _ => by
      simp only [List.map_nil, elemSymDP, List.foldr_nil, elemSymInit, natSumList]
      cases j with
      | zero =>
          simp only [List.getD_cons_zero, evalTermSumMask_polyConstTerms, List.foldl_nil,
            Nat.choose_zero_right, Nat.mod_mod]
      | succ j' =>
          simp only [List.getD_cons_succ, list_getD_replicate_default, evalTermSumMask_nil,
            List.foldl_nil, Nat.choose_zero_succ, Nat.zero_mod]
  | pr :: prs, hprs, j, hj, mask, hmask => by
      have ih := elemSymDP_spec n M K prs (fun q hq => hprs q (List.mem_cons_of_mem _ hq))
      have hpr := hprs pr List.mem_cons_self mask hmask
      simp only [List.map_cons, elemSymDP, List.foldr_cons] at ih ⊢
      have hlen : (List.foldr (elemSymStep n M) (elemSymInit M K) (prs.map Prod.fst)).length = K + 1 :=
        elemSymDP_length n M K (prs.map Prod.fst)
      cases j with
      | zero =>
          have hstep0 : ∀ (l : List (List SymTerm)),
              (List.foldr (elemSymStep n M) (elemSymInit M K) l).getD 0 [] =
                polyConstTerms (1 % M) := by
            intro l
            induction l with
            | nil => simp only [List.foldr_nil, elemSymInit, List.getD_cons_zero]
            | cons a as iha =>
                simp only [List.foldr_cons]
                cases hfold : List.foldr (elemSymStep n M) (elemSymInit M K) as with
                | nil =>
                    have hl := elemSymDP_length n M K as
                    simp only [elemSymDP] at hl
                    rw [hfold, List.length_nil] at hl
                    omega
                | cons d0 ds =>
                    rw [hfold] at iha
                    simp only [List.getD_cons_zero] at iha
                    rw [elemSymStep_getD_zero, iha]
          have h0 : (elemSymStep n M pr.1
              (List.foldr (elemSymStep n M) (elemSymInit M K) (prs.map Prod.fst))).getD 0 [] =
              polyConstTerms (1 % M) :=
            hstep0 (pr.1 :: prs.map Prod.fst)
          rw [h0, evalTermSumMask_polyConstTerms, Nat.choose_zero_right, Nat.mod_mod]
      | succ j' =>
          rw [elemSymStep_getD_succ n M pr.1 _ j' (by rw [hlen]; omega)]
          simp only [evalTermSumMask_polyModTerms, evalTermSumMask_polyAddTerms,
            evalTermSumMask_polyMulTerms]
          have ih1 := ih (j' + 1) hj mask hmask
          have ih0 := ih j' (by omega) mask hmask
          rw [natSumList_cons, Nat.add_mod, ih1]
          rw [Nat.mul_mod (evalTermSumMask n pr.1 mask), hpr, ih0]
          cases hbit : pr.2 mask
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_mul,
              Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
          · simp only [↓reduceIte]
            have heq : 1 + natSumList prs (fun q => if q.2 mask = true then 1 else 0) =
                (natSumList prs (fun q => if q.2 mask = true then 1 else 0)).succ := by omega
            rw [heq, Nat.choose_succ_succ]
            rw [← Nat.mul_mod, Nat.one_mul, ← Nat.add_mod, Nat.add_comm]

theorem elemSymDP_wf {n M K d W L : Nat} (hM : 0 < M) :
    ∀ (inputs : List (List SymTerm)),
      (∀ u ∈ inputs, SymPolyWF n d W u ∧ u.length ≤ L) →
      ∀ j : Nat, j ≤ K →
        SymPolyWF n (j * d) (M - 1) ((elemSymDP n M K inputs).getD j []) ∧
          ((elemSymDP n M K inputs).getD j []).length ≤ (inputs.length * L + 1) ^ j
  | [], _, j, hj => by
      simp only [elemSymDP, List.foldr_nil, elemSymInit, List.length_nil, Nat.zero_mul,
        Nat.zero_add, Nat.one_pow]
      cases j with
      | zero =>
          have h0 : SymPolyWF n (0 * d) (M - 1) (polyConstTerms (1 % M)) :=
            symPolyWF_mono (Nat.zero_le _) (by have := Nat.mod_lt 1 hM; omega)
              (symPolyWF_polyConstTerms n (1 % M))
          refine ⟨h0, ?_⟩
          by_cases h1 : 1 % M = 0
          · simp only [List.getD_cons_zero, polyConstTerms, h1, ↓reduceIte, List.length_nil]
            omega
          · simp only [List.getD_cons_zero, polyConstTerms, h1, ↓reduceIte, List.length_cons,
              List.length_nil]
            omega
      | succ j' =>
          simp only [List.getD_cons_succ, list_getD_replicate_default]
          exact ⟨(fun _ hu => nomatch hu),
            by rw [List.length_nil]; exact Nat.zero_le _⟩
  | u :: us, hu_all, j, hj => by
      have hu := hu_all u List.mem_cons_self
      have ih := elemSymDP_wf (K := K) hM us (fun v hv => hu_all v (List.mem_cons_of_mem _ hv))
      have hlen : (List.foldr (elemSymStep n M) (elemSymInit M K) us).length = K + 1 :=
        elemSymDP_length n M K us
      simp only [elemSymDP, List.foldr_cons] at ih ⊢
      cases j with
      | zero =>
          have h0 : (elemSymStep n M u
              (List.foldr (elemSymStep n M) (elemSymInit M K) us)).getD 0 [] =
              (List.foldr (elemSymStep n M) (elemSymInit M K) us).getD 0 [] := by
            cases hdp : List.foldr (elemSymStep n M) (elemSymInit M K) us with
            | nil => rw [hdp, List.length_nil] at hlen; omega
            | cons d0 ds => simp only [elemSymStep, List.getD_cons_zero]
          rw [h0]
          have ih0 := ih 0 (by omega)
          simp only [List.length_cons, Nat.zero_mul, Nat.pow_zero] at ih0 ⊢
          exact ih0
      | succ j' =>
          rw [elemSymStep_getD_succ n M u _ j' (by rw [hlen]; omega)]
          have ih1 := ih (j' + 1) hj
          have ih0 := ih j' (by omega)
          refine ⟨?_, ?_⟩
          · apply symPolyWF_polyModTerms hM
            have hmul := symPolyWF_polyMulTerms hu.1 ih0.1
            have hadd := symPolyWF_polyAddTerms ih1.1 hmul
            have hdeg : max ((j' + 1) * d) (d + j' * d) = (j' + 1) * d := by
              rw [Nat.succ_mul, Nat.add_comm (j' * d) d, Nat.max_self]
            exact symPolyWF_mono (by rw [hdeg]) le_rfl hadd
          · simp only [polyModTerms_length, polyAddTerms_length, polyMulTerms_length,
              List.length_cons]
            have hlen_le :
                ((List.foldr (elemSymStep n M) (elemSymInit M K) us).getD (j' + 1) []).length +
                  u.length *
                    ((List.foldr (elemSymStep n M) (elemSymInit M K) us).getD j' []).length ≤
                  (us.length * L + 1) ^ (j' + 1) + L * (us.length * L + 1) ^ j' :=
              Nat.add_le_add ih1.2 (Nat.mul_le_mul hu.2 ih0.2)
            have halg :
                (us.length * L + 1) ^ (j' + 1) + L * (us.length * L + 1) ^ j' ≤
                  ((us.length + 1) * L + 1) ^ (j' + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ]
              have hleft :
                  (us.length * L + 1) ^ j' * (us.length * L + 1) + L * (us.length * L + 1) ^ j' =
                    (us.length * L + 1) ^ j' * ((us.length + 1) * L + 1) := by
                rw [Nat.succ_mul, Nat.mul_comm L ((us.length * L + 1) ^ j'), ← Nat.mul_add]
                congr 1
                omega
              rw [hleft]
              have hbase_le : us.length * L + 1 ≤ (us.length + 1) * L + 1 := by
                rw [Nat.succ_mul]
                omega
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_le j')
            exact le_trans hlen_le halg

def modPrimePowerEq0 (n p e : Nat) (inputs : List (List SymTerm)) : List SymTerm :=
  let dp := elemSymDP n p (p ^ (e - 1)) inputs
  polyAndList n p ((List.range e).map (fun t =>
    polyNotTerms p (polyPowMod n p (dp.getD (p ^ t) []) (p - 1))))

def modPrimePowerTerms (n p e : Nat) (inputs : List (List SymTerm)) : List SymTerm :=
  polyNotTerms p (modPrimePowerEq0 n p e inputs)

def modPrimePowerAmpTerms (n p e K t_amp : Nat) (inputs : List (List SymTerm)) : List SymTerm :=
  polyEvalUnivar n (p ^ K) (modAmpUnivar (p ^ K) t_amp) (modPrimePowerTerms n p e inputs)

theorem polyAndList_wf_sum {n M W : Nat} (hM : 0 < M) :
    ∀ (l : List (List SymTerm × Nat)) (L : Nat),
      (∀ t ∈ l, SymPolyWF n t.2 W t.1 ∧ t.1.length ≤ L) →
      SymPolyWF n (natSumList l Prod.snd) (M - 1) (polyAndList n M (l.map Prod.fst)) ∧
        (polyAndList n M (l.map Prod.fst)).length ≤ (L + 1) ^ l.length
  | [], L, _ => by
      refine ⟨?_, ?_⟩
      · have h0 := symPolyWF_polyConstTerms n (1 % M)
        exact symPolyWF_mono (n := n) (d₁ := 0) (d₂ := natSumList ([] : List (List SymTerm × Nat)) Prod.snd)
          (W₁ := 1 % M) (W₂ := M - 1) (Nat.le_refl 0) (Nat.le_sub_one_of_lt (Nat.mod_lt 1 hM)) h0
      · rw [List.map_nil, List.length_nil, Nat.pow_zero]; dsimp only [polyAndList, polyConstTerms]; split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
  | t :: ts, L, hl => by
      have ht := hl t List.mem_cons_self
      have ih := polyAndList_wf_sum hM ts L (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      refine ⟨?_, ?_⟩
      · have hmul := symPolyWF_polyMulTerms ht.1 ih.1
        rw [natSumList_cons]; exact symPolyWF_polyModTerms hM hmul
      · simp only [polyAndList, List.map_cons, polyModTerms_length, polyMulTerms_length,
          List.length_cons, Nat.pow_succ']
        have h1 : t.1.length * (polyAndList n M (ts.map Prod.fst)).length ≤
            L * (L + 1) ^ ts.length :=
          Nat.mul_le_mul ht.2 ih.2
        have h2 : L * (L + 1) ^ ts.length ≤ (L + 1) * (L + 1) ^ ts.length :=
          Nat.mul_le_mul_right _ (Nat.le_succ L)
        exact le_trans h1 h2

theorem sum_geom_prime_pow (p : Nat) (hp : 2 ≤ p) :
    ∀ e : Nat, natSumList (List.range e) (fun t => (p - 1) * p ^ t) = p ^ e - 1
  | 0 => by rfl
  | e + 1 => by
      rw [List.range_succ, natSumList_append, sum_geom_prime_pow p hp e]
      have hsingle : natSumList [e] (fun t => (p - 1) * p ^ t) = (p - 1) * p ^ e :=
        Nat.zero_add _
      rw [hsingle]
      have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p (Nat.lt_of_lt_of_le Nat.zero_lt_two hp)
      have hmul : (p - 1) * p ^ e + p ^ e = p * p ^ e := by
        calc
          (p - 1) * p ^ e + p ^ e = (p - 1) * p ^ e + 1 * p ^ e := by rw [Nat.one_mul]
          _ = ((p - 1) + 1) * p ^ e := by rw [← Nat.add_mul]
          _ = p * p ^ e := by rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp)]
      rw [Nat.pow_succ']
      clear * - h1 hmul; omega

theorem pow_succ_add_one_le (a : Nat) : ∀ k : Nat, 1 ≤ k → (a + 1) ^ k + 1 ≤ (a + 2) ^ k
  | 0, hk => absurd hk (Nat.not_le_of_lt Nat.zero_lt_one)
  | 1, _ => by rw [Nat.pow_one, Nat.pow_one]
  | k + 2, _ => by
      have ih := pow_succ_add_one_le a (k + 1) (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hmul : ((a + 1) ^ (k + 1) + 1) * (a + 2) ≤ (a + 2) ^ (k + 1) * (a + 2) :=
        Nat.mul_le_mul_right _ ih
      have hlow : (a + 1) ^ (k + 1) * (a + 1) + 1 ≤ ((a + 1) ^ (k + 1) + 1) * (a + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
        have h1 : (a + 1) ^ (k + 1) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact le_trans hlow hmul

private theorem natSumList_map {α β : Type} (l : List α) (f : α → β) (g : β → Nat) :
    natSumList (l.map f) g = natSumList l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ihx => simp only [List.map_cons, natSumList_cons, ihx]

private theorem natSumList_mul_right (l : List Nat) (f : Nat → Nat) (d : Nat) :
    natSumList l (fun t => f t * d) = natSumList l f * d := by
  induction l with
  | nil => exact (Nat.zero_mul d).symm
  | cons t ts iht => rw [natSumList_cons, natSumList_cons, iht, Nat.add_mul]

private theorem mod_pow_congr {p a b : Nat} (k : Nat) (hab : a % p = b % p) :
    a ^ k % p = b ^ k % p := by
  induction k with
  | zero => rfl
  | succ k' ihk => rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_mod, hab, ihk, ← Nat.mul_mod]

theorem modPrimePowerEq0_wf {n p e d W L : Nat} (hp : IsPrimeNat p) (_he : 1 ≤ e)
    (inputs : List (List SymTerm))
    (hinputs : ∀ u ∈ inputs, SymPolyWF n d W u ∧ u.length ≤ L) :
    SymPolyWF n ((p ^ e - 1) * d) (p - 1) (modPrimePowerEq0 n p e inputs) ∧
      (modPrimePowerEq0 n p e inputs).length ≤ ((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e := by
  have hp2 : 2 ≤ p := hp.1
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_two hp2
  let dp := elemSymDP n p (p ^ (e - 1)) inputs
  let items := (List.range e).map (fun t =>
    (polyNotTerms p (polyPowMod n p (dp.getD (p ^ t) []) (p - 1)), (p - 1) * p ^ t * d))
  have hitems : ∀ item ∈ items,
      SymPolyWF n item.2 (p - 1) item.1 ∧ item.1.length ≤ (inputs.length * L + 2) ^ (p ^ e) + 1 := by
    intro item hitem
    rw [List.mem_map] at hitem
    rcases hitem with ⟨t, ht_mem, rfl⟩
    rw [List.mem_range] at ht_mem
    have hpt_le : p ^ t ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp_pos (by clear * - ht_mem; omega)
    have hdp := elemSymDP_wf hp_pos inputs hinputs (p ^ t) hpt_le
    have hpow := polyPowMod_wf hp_pos hdp.1 (p - 1)
    have hnot := polyNotTerms_wf hp_pos hpow.1
    rw [← Nat.mul_assoc] at hnot
    refine ⟨hnot.1, ?_⟩
    have hlen1 : (polyNotTerms p (polyPowMod n p (dp.getD (p ^ t) []) (p - 1))).length ≤
        ((dp.getD (p ^ t) []).length + 1) ^ (p - 1) + 1 :=
      le_trans hnot.2 (Nat.add_le_add_right hpow.2 1)
    have hbase : (dp.getD (p ^ t) []).length + 1 ≤ (inputs.length * L + 2) ^ (p ^ t) :=
      le_trans (Nat.add_le_add_right hdp.2 1)
        (pow_succ_add_one_le (inputs.length * L) (p ^ t) (Nat.one_le_pow _ _ hp_pos))
    have hpow_exp := Nat.pow_le_pow_left hbase (p - 1)
    rw [← Nat.pow_mul] at hpow_exp
    have hmul_le : p ^ t * (p - 1) ≤ p ^ e := by
      have hpt1_le : p ^ t * p ≤ p ^ e := by
        rw [← Nat.pow_succ]
        exact Nat.pow_le_pow_right hp_pos ht_mem
      exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le p 1)) hpt1_le
    have hpow_pe : (inputs.length * L + 2) ^ (p ^ t * (p - 1)) ≤ (inputs.length * L + 2) ^ (p ^ e) :=
      Nat.pow_le_pow_right (by clear * -; omega) hmul_le
    exact le_trans hlen1 (Nat.add_le_add_right (le_trans hpow_exp hpow_pe) 1)
  have hand := polyAndList_wf_sum hp_pos items ((inputs.length * L + 2) ^ (p ^ e) + 1) hitems
  have hmap_eq : items.map Prod.fst = (List.range e).map (fun t =>
      polyNotTerms p (polyPowMod n p (dp.getD (p ^ t) []) (p - 1))) := by
    dsimp only [items]; rw [List.map_map]; rfl
  have hsum_deg : natSumList items Prod.snd = (p ^ e - 1) * d := by
    rw [show natSumList items Prod.snd = natSumList (List.range e) (fun t => (p - 1) * p ^ t * d) from
      natSumList_map (List.range e) _ Prod.snd]
    rw [natSumList_mul_right _ (fun t => (p - 1) * p ^ t) d, sum_geom_prime_pow p hp2 e]
  have hlen_eq : items.length = e := by dsimp only [items]; rw [List.length_map, List.length_range]
  rw [hmap_eq, hsum_deg, hlen_eq] at hand
  exact hand

theorem modPrimePowerEq0_spec {n p e : Nat} (hp : IsPrimeNat p) (_he : 1 ≤ e)
    (pairs : List (List SymTerm × (Nat → Bool)))
    (hprs : ∀ pr ∈ pairs, RepresentsMod n p pr.1 pr.2) :
    RepresentsMod n p (modPrimePowerEq0 n p e (pairs.map Prod.fst))
      (fun mask => decide (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e = 0)) := by
  have hp2 : 2 ≤ p := hp.1
  have hp1 : 1 ≤ p := Nat.le_trans (Nat.le_succ 1) hp2
  let dp := elemSymDP n p (p ^ (e - 1)) (pairs.map Prod.fst)
  let tPairs := (List.range e).map (fun t =>
    (polyNotTerms p (polyPowMod n p (dp.getD (p ^ t) []) (p - 1)),
      fun mask : Nat =>
        decide (Nat.choose (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0)) (p ^ t) % p = 0)))
  have htPairs : ∀ tp ∈ tPairs, RepresentsMod n p tp.1 tp.2 := by
    intro tp htp
    rw [List.mem_map] at htp
    rcases htp with ⟨t, ht_mem, rfl⟩
    rw [List.mem_range] at ht_mem
    have hpt_le : p ^ t ≤ p ^ (e - 1) := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_two hp2) (by clear * - ht_mem; omega)
    have hdp_spec := elemSymDP_spec n p (p ^ (e - 1)) pairs hprs (p ^ t) hpt_le
    have hpow_rep : RepresentsMod n p (polyPowMod n p (dp.getD (p ^ t) []) (p - 1))
        (fun mask =>
          !decide (Nat.choose (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0)) (p ^ t) % p = 0)) := by
      intro mask hmask
      rw [evalTermSumMask_polyPowMod, mod_pow_congr (p - 1) (hdp_spec mask hmask)]
      have hfermat := fermat_little_nat hp
        (Nat.choose (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0)) (p ^ t))
      if hc : Nat.choose (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0)) (p ^ t) % p = 0 then
        simp only [decide_eq_true hc, Bool.not_true, hfermat.1 hc, Bool.false_eq_true, ↓reduceIte]
      else
        simp only [decide_eq_false hc, Bool.not_false, hfermat.2 hc, Nat.mod_eq_of_lt hp2, ↓reduceIte]
    have hnot := representsMod_not hp1 hpow_rep
    intro mask hmask
    have hn := hnot mask hmask
    simp only [Bool.not_not] at hn
    exact hn
  have hand := representsMod_andList n p tPairs htPairs
  have hfst : tPairs.map Prod.fst = (List.range e).map (fun t =>
      polyNotTerms p (polyPowMod n p (dp.getD (p ^ t) []) (p - 1))) := by
    dsimp only [tPairs]; rw [List.map_map]; rfl
  rw [hfst] at hand
  intro mask hmask
  have ha := hand mask hmask
  simp only [modPrimePowerEq0]
  rw [ha]
  dsimp only
  have hall_iff :
      tPairs.all (fun tp => tp.2 mask) =
        decide (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e = 0) := by
    have hdvd_iff := dvd_pow_prime_iff_forall_choose hp e
      (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0))
    have hrange_iff :
        tPairs.all (fun tp => tp.2 mask) = true ↔
          ∀ t : Nat, t < e →
            Nat.choose (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0)) (p ^ t) % p = 0 := by
      simp only [tPairs, List.all_map, List.all_eq_true, List.mem_range]
      exact ⟨fun hall t ht => of_decide_eq_true (hall t ht), fun hall t ht => decide_eq_true (hall t ht)⟩
    cases hlhs : tPairs.all (fun tp => tp.2 mask) <;>
      cases hrhs : decide (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e = 0)
    · rfl
    · exfalso
      have htrue := hrange_iff.mpr (hdvd_iff.mp (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hrhs)))
      rw [hlhs] at htrue; exact Bool.noConfusion htrue
    · exfalso
      have hmod0 := Nat.mod_eq_zero_of_dvd (hdvd_iff.mpr (hrange_iff.mp hlhs))
      rw [decide_eq_true hmod0] at hrhs; exact Bool.noConfusion hrhs
    · rfl
  have hall_iff' : (tPairs.all fun pr => pr.2 mask) =
      decide (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e = 0) :=
    hall_iff
  simp only [hall_iff']

theorem modPrimePowerTerms_wf {n p e d W L : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e)
    (inputs : List (List SymTerm))
    (hinputs : ∀ u ∈ inputs, SymPolyWF n d W u ∧ u.length ≤ L) :
    SymPolyWF n ((p ^ e - 1) * d) (p - 1) (modPrimePowerTerms n p e inputs) ∧
      (modPrimePowerTerms n p e inputs).length ≤ ((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e + 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have heq0 := modPrimePowerEq0_wf hp he inputs hinputs
  have hnot := polyNotTerms_wf hp_pos heq0.1
  exact ⟨hnot.1, le_trans hnot.2 (Nat.add_le_add_right heq0.2 1)⟩

theorem modPrimePowerTerms_spec {n p e : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e)
    (pairs : List (List SymTerm × (Nat → Bool)))
    (hprs : ∀ pr ∈ pairs, RepresentsMod n p pr.1 pr.2) :
    RepresentsMod n p (modPrimePowerTerms n p e (pairs.map Prod.fst))
      (fun mask => decide (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e ≠ 0)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hnot := representsMod_not hp1 (modPrimePowerEq0_spec hp he pairs hprs)
  intro mask hmask
  have hn := hnot mask hmask
  simp only [modPrimePowerTerms]
  rw [hn]
  by_cases hc : natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e = 0 <;>
    simp [hc]

theorem modPrimePowerAmpTerms_wf {n p e K t_amp d W L : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e)
    (inputs : List (List SymTerm))
    (hinputs : ∀ u ∈ inputs, SymPolyWF n d W u ∧ u.length ≤ L) :
    SymPolyWF n (3 ^ t_amp * ((p ^ e - 1) * d)) (p ^ K - 1)
      (modPrimePowerAmpTerms n p e K t_amp inputs) ∧
      (modPrimePowerAmpTerms n p e K t_amp inputs).length ≤
        (((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e + 2) ^ (3 ^ t_amp + 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hMK_pos : 0 < p ^ K := Nat.pos_of_ne_zero (by
    have := Nat.one_le_pow K p (by omega); omega)
  have hmpp := modPrimePowerTerms_wf hp he inputs hinputs
  have heval := symPolyWF_polyEvalUnivar hMK_pos (modAmpUnivar (p ^ K) t_amp) hmpp.1
  have hamp_len := modAmpUnivar_length_le (p ^ K) t_amp
  refine ⟨?_, ?_⟩
  · have hdeg : (modAmpUnivar (p ^ K) t_amp).length - 1 ≤ 3 ^ t_amp := Nat.sub_le_of_le_add hamp_len
    exact symPolyWF_mono (Nat.mul_le_mul_right ((p ^ e - 1) * d) hdeg) le_rfl heval.1
  · have hbase : (modPrimePowerTerms n p e inputs).length + 1 ≤
        ((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e + 2 := Nat.add_le_add_right hmpp.2 1
    have h1 := Nat.pow_le_pow_left hbase (modAmpUnivar (p ^ K) t_amp).length
    have h2 : (((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e + 2) ^ (modAmpUnivar (p ^ K) t_amp).length ≤
        (((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e + 2) ^ (3 ^ t_amp + 1) :=
      Nat.pow_le_pow_right (by omega) hamp_len
    exact le_trans heval.2 (le_trans h1 h2)

theorem modPrimePowerAmpTerms_spec {n p e K t_amp : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e)
    (hk : K ≤ 2 ^ t_amp) (pairs : List (List SymTerm × (Nat → Bool)))
    (hprs : ∀ pr ∈ pairs, RepresentsMod n p pr.1 pr.2) :
    RepresentsMod n (p ^ K) (modPrimePowerAmpTerms n p e K t_amp (pairs.map Prod.fst))
      (fun mask => decide (natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e ≠ 0)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hmpp := modPrimePowerTerms_spec hp he pairs hprs
  intro mask hmask
  simp only [modPrimePowerAmpTerms, evalTermSumMask_polyEvalUnivar]
  have hspec := modAmpUnivar_spec (m := p) (k := K) (t := t_amp)
    (y := evalTermSumMask n (modPrimePowerTerms n p e (pairs.map Prod.fst)) mask) hp_pos hk
  have hmod := hmpp mask hmask
  by_cases hc : natSumList pairs (fun pr => if pr.2 mask = true then 1 else 0) % p ^ e = 0
  · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
    exact hspec.1 hmod
  · simp only [hc, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hmod ⊢
    exact hspec.2 hmod

/-! ### Part 2C: Bottom-Up Multi-Layer `ACC^0[p^e]` → `SymPlusCircuit` (`RepresentsMod n (p^K)`) -/

/-- Structural fan-in of Boolean (`AND`/`OR`) gates (`1` for unary/nullary/mod gates). -/
def acc0BoolFanIn : ACC0GateOp → Nat
  | .andGate srcs => srcs.length
  | .orGate srcs => srcs.length
  | _ => 1

/-- Maximum Boolean (`AND`/`OR`) fan-in over all gates in an `ACC0Circuit`. -/
def acc0MaxBoolFanIn (gs : List ACC0GateOp) : Nat :=
  gs.foldl (fun mx g => max mx (acc0BoolFanIn g)) 1

theorem acc0MaxBoolFanIn_ge_one (gs : List ACC0GateOp) : 1 ≤ acc0MaxBoolFanIn gs := by
  have hgen : ∀ (acc : Nat) (l : List ACC0GateOp),
      acc ≤ l.foldl (fun mx g => max mx (acc0BoolFanIn g)) acc := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons]
        exact le_trans (Nat.le_max_left _ _) (ih _)
  exact hgen 1 gs

theorem acc0BoolFanIn_le_max (gs : List ACC0GateOp) :
    ∀ g ∈ gs, acc0BoolFanIn g ≤ acc0MaxBoolFanIn gs := by
  have hgen : ∀ (acc : Nat) (l : List ACC0GateOp),
      ∀ g ∈ l, acc0BoolFanIn g ≤ l.foldl (fun mx op => max mx (acc0BoolFanIn op)) acc := by
    intro acc l g hg
    induction l generalizing acc with
    | nil => simp at hg
    | cons x xs ih =>
        simp only [List.mem_cons] at hg
        simp only [List.foldl_cons]
        rcases hg with rfl | hxs
        · have hle : ∀ (a : Nat) (r : List ACC0GateOp),
              a ≤ r.foldl (fun mx op => max mx (acc0BoolFanIn op)) a := by
            intro a r
            induction r generalizing a with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.foldl_cons]
                exact le_trans (Nat.le_max_left _ _) (ihy _)
          exact le_trans (Nat.le_max_right acc (acc0BoolFanIn g)) (hle _ xs)
        · exact ih (max acc (acc0BoolFanIn x)) hxs
  exact hgen 1 gs

def acc0GateDepthStep (ds : List Nat) : ACC0GateOp → Nat
  | .const _ => 0
  | .input _ => 0
  | .neg s => if s < ds.length then ds.getD s 0 + 1 else 0
  | .andGate srcs => (srcs.foldl (fun mx s => max mx (if s < ds.length then ds.getD s 0 + 1 else 0)) 1)
  | .orGate srcs => (srcs.foldl (fun mx s => max mx (if s < ds.length then ds.getD s 0 + 1 else 0)) 1)
  | .modGate srcs => (srcs.foldl (fun mx s => max mx (if s < ds.length then ds.getD s 0 + 1 else 0)) 1)

def acc0GateDepths (gs : List ACC0GateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [acc0GateDepthStep ds g]) []

def acc0Depth (gs : List ACC0GateOp) : Nat :=
  (acc0GateDepths gs).foldl max 0

theorem foldl_max_ge_init (l : List Nat) (a : Nat) :
    a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_elem_le (l : List Nat) (a x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldl_cons]
      rcases hx with rfl | hys
      · exact le_trans (Nat.le_max_right _ _) (foldl_max_ge_init _ _)
      · exact ih (max a y) hys

theorem foldl_max_cond_lt (ds : List Nat) (srcs : List Nat) (init : Nat)
    (hinit : 1 ≤ init) :
    1 ≤ srcs.foldl (fun mx s => max mx (if s < ds.length then ds.getD s 0 + 1 else 0)) init ∧
      ∀ s ∈ srcs, s < ds.length →
        ds.getD s 0 + 1 ≤
          srcs.foldl (fun mx u => max mx (if u < ds.length then ds.getD u 0 + 1 else 0)) init := by
  have hge_init : ∀ (l : List Nat) (a : Nat),
      a ≤ l.foldl (fun mx u => max mx (if u < ds.length then ds.getD u 0 + 1 else 0)) a := by
    intro l a
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons]
        exact le_trans (Nat.le_max_left _ _) (ih _)
  refine ⟨le_trans hinit (hge_init srcs init), ?_⟩
  intro s hs hslt
  induction srcs generalizing init with
  | nil => cases hs
  | cons y ys ih =>
      simp only [List.mem_cons] at hs
      simp only [List.foldl_cons]
      rcases hs with rfl | hys
      · have hle : ds.getD s 0 + 1 ≤
            max init (if s < ds.length then ds.getD s 0 + 1 else 0) := by
          simp only [hslt, ↓reduceIte, Nat.le_max_right]
        exact le_trans hle (hge_init ys _)
      · exact ih (max init (if y < ds.length then ds.getD y 0 + 1 else 0)) (le_trans hinit (Nat.le_max_left _ _)) hys

theorem acc0GateDepths_length (gs : List ACC0GateOp) :
    (acc0GateDepths gs).length = gs.length := by
  have hgen : ∀ (ds : List Nat) (l : List ACC0GateOp),
      (l.foldl (fun acc g => acc ++ [acc0GateDepthStep acc g]) ds).length = ds.length + l.length := by
    intro ds l
    induction l generalizing ds with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons, ih, List.length_append]
        simp
        omega
  simpa [acc0GateDepths] using hgen [] gs

/-- Recursive degree bound for depth-`d` `ACC^0[m]` polynomial compilation (`t_amp = ceilLog2 K`). -/
def acc0DegBase (b m t_amp : Nat) : Nat :=
  max 1 (max b (3 ^ t_amp * (m - 1)))

def acc0DegBound (b m t_amp d : Nat) : Nat :=
  (acc0DegBase b m t_amp) ^ d

/-- Recursive term-count bound for depth-`d` `ACC^0[p^e]` polynomial compilation. -/
def acc0LenStep (S b m e t_amp L : Nat) : Nat :=
  (((S * L + 2) ^ m + 2) ^ e + 2) ^ (3 ^ t_amp + 1) + (L + 2) ^ b + L + 1

def acc0LenBound (S b m e t_amp : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => acc0LenStep S b m e t_amp (acc0LenBound S b m e t_amp d)

theorem acc0LenBound_pos (S b m e t_amp d : Nat) : 1 ≤ acc0LenBound S b m e t_amp d := by
  cases d with
  | zero => exact le_rfl
  | succ d' =>
      dsimp only [acc0LenBound, acc0LenStep]
      omega

theorem acc0LenBound_mono (S b m e t_amp : Nat) :
    ∀ d₁ d₂ : Nat, d₁ ≤ d₂ → acc0LenBound S b m e t_amp d₁ ≤ acc0LenBound S b m e t_amp d₂ := by
  have hsucc : ∀ d : Nat, acc0LenBound S b m e t_amp d ≤ acc0LenBound S b m e t_amp (d + 1) := by
    intro d
    dsimp only [acc0LenBound, acc0LenStep]
    omega
  intro d₁ d₂ hle
  induction d₂ with
  | zero =>
      have : d₁ = 0 := by omega
      subst this; exact le_rfl
  | succ d₂' ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega)) (hsucc d₂')

theorem acc0DegBase_pos (b m t_amp : Nat) : 1 ≤ acc0DegBase b m t_amp :=
  Nat.le_max_left _ _

theorem acc0DegBound_mono (b m t_amp : Nat) {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    acc0DegBound b m t_amp d₁ ≤ acc0DegBound b m t_amp d₂ :=
  Nat.pow_le_pow_right (acc0DegBase_pos b m t_amp) hd

/-- Maximum fan-in over `modGate`s in an `ACC0Circuit` (always `≥ 1`). -/
def acc0ModFanIn : ACC0GateOp → Nat
  | .modGate srcs => srcs.length
  | _ => 1

def acc0MaxModFanIn (gs : List ACC0GateOp) : Nat :=
  gs.foldl (fun mx g => max mx (acc0ModFanIn g)) 1

theorem acc0MaxModFanIn_ge_one (gs : List ACC0GateOp) : 1 ≤ acc0MaxModFanIn gs := by
  have hgen : ∀ (acc : Nat) (l : List ACC0GateOp),
      acc ≤ l.foldl (fun mx g => max mx (acc0ModFanIn g)) acc := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons]
        exact le_trans (Nat.le_max_left _ _) (ih _)
  exact hgen 1 gs

theorem acc0ModFanIn_le_max (gs : List ACC0GateOp) :
    ∀ g ∈ gs, acc0ModFanIn g ≤ acc0MaxModFanIn gs := by
  have hgen : ∀ (acc : Nat) (l : List ACC0GateOp),
      ∀ g ∈ l, acc0ModFanIn g ≤ l.foldl (fun mx op => max mx (acc0ModFanIn op)) acc := by
    intro acc l g hg
    induction l generalizing acc with
    | nil => simp at hg
    | cons x xs ih =>
        simp only [List.mem_cons] at hg
        simp only [List.foldl_cons]
        rcases hg with rfl | hxs
        · have hle : ∀ (a : Nat) (r : List ACC0GateOp),
              a ≤ r.foldl (fun mx op => max mx (acc0ModFanIn op)) a := by
            intro a r
            induction r generalizing a with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.foldl_cons]
                exact le_trans (Nat.le_max_left _ _) (ihy _)
          exact le_trans (Nat.le_max_right acc (acc0ModFanIn g)) (hle _ xs)
        · exact ih (max acc (acc0BoolFanIn x |> fun _ => acc0ModFanIn x)) hxs
  exact hgen 1 gs

theorem list_getD_append_left {α : Type} (l₁ l₂ : List α) (d : α) (i : Nat) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem list_foldl_append_step_len {α β : Type} (step : List β → α → β) :
    ∀ (l : List α) (init : List β),
      (l.foldl (fun acc x => acc ++ [step acc x]) init).length = init.length + l.length
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, List.length_cons]
      rw [list_foldl_append_step_len step xs (init ++ [step init x]),
        List.length_append, List.length_singleton]
      omega

theorem list_foldl_append_step_prefix {α β : Type} (step : List β → α → β) (d : β) :
    ∀ (l : List α) (init : List β) (i : Nat), i < init.length →
      (l.foldl (fun acc x => acc ++ [step acc x]) init).getD i d = init.getD i d
  | [], init, i, _ => rfl
  | x :: xs, init, i, hi => by
      simp only [List.foldl_cons]
      have hhi : i < (init ++ [step init x]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [list_foldl_append_step_prefix step d xs (init ++ [step init x]) i hhi]
      exact list_getD_append_left init [step init x] d i hi

theorem list_getD_eq_default_of_le {α : Type} (l : List α) (d : α) (i : Nat) (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

theorem list_getD_append_right_single {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

theorem list_filter_length_eq_natSumList {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = natSumList l (fun x => if p x = true then 1 else 0)
  | [] => by simp [natSumList]
  | x :: xs => by
      simp only [List.filter_cons, natSumList_cons]
      cases p x <;> simp [list_filter_length_eq_natSumList p xs, Nat.add_comm]

/-- Compile one `ACC0GateOp` modulo `p ^ K` given compiled polynomials for earlier gates. -/
def compileACC0PrimePowerStep (n p e K t_amp : Nat) (polys : List (List SymTerm)) :
    ACC0GateOp → List SymTerm
  | .const b => polyConstTerms (if b then 1 % p ^ K else 0)
  | .input idx => inputTerm n (p ^ K) idx
  | .neg s => polyNotTerms (p ^ K) (polys.getD s [])
  | .andGate srcs => polyAndList n (p ^ K) (srcs.map (fun s => polys.getD s []))
  | .orGate srcs => polyOrList n (p ^ K) (srcs.map (fun s => polys.getD s []))
  | .modGate srcs =>
      modPrimePowerAmpTerms n p e K t_amp
        (srcs.map (fun s => polyModTerms p (polys.getD s [])))

def compileACC0PrimePowerGates (n p e K t_amp : Nat) (gs : List ACC0GateOp) :
    List (List SymTerm) :=
  gs.foldl (fun polys g => polys ++ [compileACC0PrimePowerStep n p e K t_amp polys g]) []

/-- Compile a multi-layer `ACC^0[p^e]` circuit into a `SymPlusCircuit` of modulus `p ^ K`. -/
def compileACC0PrimePower (p e K : Nat) (C : ACC0Circuit (p ^ e)) : SymPlusCircuit C.varCount :=
  let t_amp := ceilLog2 K
  let b := acc0MaxBoolFanIn C.gates
  let d := acc0Depth C.gates
  let terms := (compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).getD C.output []
  { symGate := fun v => decide (v % p ^ K ≠ 0)
    terms := terms.filter (fun u =>
      decide (u.mask < 2 ^ C.varCount ∧ popcount C.varCount u.mask ≤ acc0DegBound b (p ^ e) t_amp d ∧
        u.weight ≤ p ^ K - 1))
    deg := acc0DegBound b (p ^ e) t_amp d
    weightBound := p ^ K - 1
    terms_wf := fun u hu => by
      simp only [List.mem_filter, decide_eq_true_eq] at hu
      exact hu.2 }

theorem representsMod_mod_divisor {n M₁ M₂ : Nat} (hdvd : M₂ ∣ M₁)
    {ts : List SymTerm} {f : Nat → Bool} (h : RepresentsMod n M₁ ts f) :
    RepresentsMod n M₂ (polyModTerms M₂ ts) f := by
  intro mask hmask
  rw [evalTermSumMask_polyModTerms]
  rcases hdvd with ⟨q, rfl⟩
  have hm := h mask hmask
  have hmod : evalTermSumMask n ts mask % M₂ = (evalTermSumMask n ts mask % (M₂ * q)) % M₂ :=
    (Nat.mod_mul_right_mod (evalTermSumMask n ts mask) M₂ q).symm
  rw [hmod, hm]
  cases f mask
  · simp
  · simp only [↓reduceIte]
    exact Nat.mod_mul_right_mod 1 M₂ q

theorem list_filter_eq_self_of_forall {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, h x List.mem_cons_self, ↓reduceIte,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem compileACC0PrimePowerGates_invariant {n p e K S b : Nat}
    (hp : IsPrimeNat p) (he : 1 ≤ e) (hK : 1 ≤ K) :
    let t_amp := ceilLog2 K
    ∀ (gs : List ACC0GateOp) (ds_init : List Nat) (polys_init : List (List SymTerm))
      (evals_init : List Bool → List Bool),
      ds_init.length = polys_init.length →
      (∀ w : List Bool, (evals_init w).length = ds_init.length) →
      (∀ i : Nat, i < ds_init.length →
        SymPolyWF n (acc0DegBound b (p ^ e) t_amp (ds_init.getD i 0)) (p ^ K - 1)
          (polys_init.getD i []) ∧
          (polys_init.getD i []).length ≤
            acc0LenBound S b (p ^ e) e t_amp (ds_init.getD i 0) ∧
          RepresentsMod n (p ^ K) (polys_init.getD i [])
            (fun mask => lookup (evals_init (maskToWord n mask)) i)) →
      (∀ g ∈ gs, acc0BoolFanIn g ≤ b ∧ acc0ModFanIn g ≤ S) →
      let ds_fin := gs.foldl (fun acc g => acc ++ [acc0GateDepthStep acc g]) ds_init
      let polys_fin := gs.foldl (fun acc g => acc ++ [compileACC0PrimePowerStep n p e K t_amp acc g]) polys_init
      let evals_fin := fun w => acc0EvalGates (p ^ e) w gs (evals_init w)
      ds_fin.length = polys_fin.length ∧
        (∀ w : List Bool, (evals_fin w).length = ds_fin.length) ∧
        (∀ i : Nat, i < ds_fin.length →
          SymPolyWF n (acc0DegBound b (p ^ e) t_amp (ds_fin.getD i 0)) (p ^ K - 1)
            (polys_fin.getD i []) ∧
            (polys_fin.getD i []).length ≤
              acc0LenBound S b (p ^ e) e t_amp (ds_fin.getD i 0) ∧
            RepresentsMod n (p ^ K) (polys_fin.getD i [])
              (fun mask => lookup (evals_fin (maskToWord n mask)) i)) := by
  intro t_amp gs
  induction gs with
  | nil =>
      intro ds_init polys_init evals_init hlen hev hinv _
      exact ⟨hlen, hev, hinv⟩
  | cons g gs_rest ih =>
      intro ds_init polys_init evals_init hlen hev hinv hbounds
      have hg_bounds := hbounds g List.mem_cons_self
      have hrest_bounds : ∀ g' ∈ gs_rest, acc0BoolFanIn g' ≤ b ∧ acc0ModFanIn g' ≤ S :=
        fun g' hg' => hbounds g' (List.mem_cons_of_mem _ hg')
      have hp2 : 2 ≤ p := hp.1
      have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp2
      have hMK_pos : 0 < p ^ K := Nat.pow_pos hp_pos
      have hpe_pos : 0 < p ^ e := Nat.pow_pos hp_pos
      set dg := acc0GateDepthStep ds_init g
      set pg := compileACC0PrimePowerStep n p e K t_amp polys_init g
      have hstep_len : (ds_init ++ [dg]).length = (polys_init ++ [pg]).length := by
        rw [List.length_append, List.length_append, List.length_singleton,
          List.length_singleton, hlen]
      have hstep_ev : ∀ w : List Bool,
          (acc0EvalGates (p ^ e) w [g] (evals_init w)).length = (ds_init ++ [dg]).length := by
        intro w
        dsimp only [acc0EvalGates]
        rw [List.foldl_cons, List.foldl_nil, List.length_append, List.length_append,
          List.length_singleton, List.length_singleton, hev w]
      have hstep_inv : ∀ i : Nat, i < (ds_init ++ [dg]).length →
          SymPolyWF n (acc0DegBound b (p ^ e) t_amp ((ds_init ++ [dg]).getD i 0)) (p ^ K - 1)
            ((polys_init ++ [pg]).getD i []) ∧
            ((polys_init ++ [pg]).getD i []).length ≤
              acc0LenBound S b (p ^ e) e t_amp ((ds_init ++ [dg]).getD i 0) ∧
            RepresentsMod n (p ^ K) ((polys_init ++ [pg]).getD i [])
              (fun mask => lookup (acc0EvalGates (p ^ e) (maskToWord n mask) [g] (evals_init (maskToWord n mask))) i) := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < ds_init.length
        · have hil_poly : i < polys_init.length := hlen ▸ hilt
          have hi_w : ∀ w : List Bool, i < (evals_init w).length := fun w => by rw [hev w]; exact hilt
          rw [list_getD_append_left ds_init [dg] 0 i hilt,
            list_getD_append_left polys_init [pg] [] i hil_poly]
          have hold := hinv i hilt
          refine ⟨hold.1, hold.2.1, ?_⟩
          intro mask hmask
          have hm := hold.2.2 mask hmask
          have hlu : lookup (acc0EvalGates (p ^ e) (maskToWord n mask) [g] (evals_init (maskToWord n mask))) i =
              lookup (evals_init (maskToWord n mask)) i := by
            simp only [acc0EvalGates, List.foldl_cons, List.foldl_nil]
            exact list_getD_append_left (evals_init (maskToWord n mask)) _ false i (hi_w _)
          dsimp only
          simp only [hlu]
          exact hm
        · have hieq : i = ds_init.length := by clear * - hi hilt; omega
          subst hieq
          rw [list_getD_append_right_single ds_init dg 0,
            show (polys_init ++ [pg]).getD ds_init.length [] = pg by
              rw [hlen]; exact list_getD_append_right_single polys_init pg []]
          have heval_eq : ∀ w : List Bool,
              lookup (acc0EvalGates (p ^ e) w [g] (evals_init w)) ds_init.length =
                ACC0GateOp.eval (p ^ e) w (evals_init w) g := by
            intro w
            simp only [acc0EvalGates, List.foldl_cons, List.foldl_nil, lookup]
            rw [← hev w]
            exact list_getD_append_right_single (evals_init w) _ false
          have hrep_wrap : RepresentsMod n (p ^ K) pg
              (fun mask => ACC0GateOp.eval (p ^ e) (maskToWord n mask) (evals_init (maskToWord n mask)) g) →
              RepresentsMod n (p ^ K) pg
                (fun mask => lookup (acc0EvalGates (p ^ e) (maskToWord n mask) [g] (evals_init (maskToWord n mask))) ds_init.length) := by
            intro h mask hmask
            dsimp only
            simp only [heval_eq]
            exact h mask hmask
          have hoob_info : ∀ s : Nat, ¬ s < ds_init.length →
              polys_init.getD s [] = [] ∧
              RepresentsMod n (p ^ K) [] (fun mask => lookup (evals_init (maskToWord n mask)) s) := by
            intro s hslt
            have hsp : polys_init.length ≤ s := by rw [← hlen]; exact Nat.le_of_not_lt hslt
            refine ⟨list_getD_eq_default_of_le polys_init [] s hsp, fun mask _ => ?_⟩
            have hsev : (evals_init (maskToWord n mask)).length ≤ s := by
              rw [hev _]; exact Nat.le_of_not_lt hslt
            have hlu : lookup (evals_init (maskToWord n mask)) s = false := lookup_ge_length hsev
            dsimp only
            simp only [hlu, Bool.false_eq_true, ↓reduceIte, evalTermSumMask_nil, Nat.zero_mod]
          have hsrc_info : ∀ (srcs : List Nat) (D : Nat),
              (∀ s ∈ srcs, s < ds_init.length → ds_init.getD s 0 + 1 ≤ D) →
              1 ≤ D →
              ∀ s ∈ srcs,
                SymPolyWF n (acc0DegBound b (p ^ e) t_amp (D - 1)) (p ^ K - 1) (polys_init.getD s []) ∧
                  (polys_init.getD s []).length ≤ acc0LenBound S b (p ^ e) e t_amp (D - 1) ∧
                  RepresentsMod n (p ^ K) (polys_init.getD s [])
                    (fun mask => lookup (evals_init (maskToWord n mask)) s) := by
            intro srcs D hD _ s hs
            by_cases hslt : s < ds_init.length
            · have hsold := hinv s hslt
              have hds : ds_init.getD s 0 ≤ D - 1 := Nat.le_sub_of_add_le (hD s hs hslt)
              refine ⟨symPolyWF_mono (acc0DegBound_mono b (p ^ e) t_amp hds) le_rfl hsold.1,
                le_trans hsold.2.1 (acc0LenBound_mono S b (p ^ e) e t_amp _ _ hds),
                hsold.2.2⟩
            · have ho := hoob_info s hslt
              rw [ho.1]
              exact ⟨(fun _ h => nomatch h), Nat.zero_le _, ho.2⟩
          have hbool_deg : ∀ (m D : Nat), m ≤ b → 1 ≤ D →
              m * acc0DegBound b (p ^ e) t_amp (D - 1) ≤ acc0DegBound b (p ^ e) t_amp D := by
            intro m D hm hD1
            rw [show D = (D - 1) + 1 from (Nat.sub_add_cancel hD1).symm]
            simp only [acc0DegBound, Nat.pow_succ']
            exact Nat.mul_le_mul (le_trans hm (le_trans (Nat.le_max_left b _) (Nat.le_max_right 1 _))) le_rfl
          cases g with
          | const bc =>
              refine ⟨?_, ?_, hrep_wrap (representsMod_constBool n (p ^ K) bc)⟩
              · have hwf := symPolyWF_polyConstTerms n (if bc then 1 % p ^ K else 0)
                have hW : (if bc then 1 % p ^ K else 0) ≤ p ^ K - 1 := by
                  cases bc
                  · exact Nat.zero_le _
                  · have := Nat.mod_lt 1 hMK_pos
                    simp only [↓reduceIte]
                    exact Nat.le_pred_of_lt this
                exact symPolyWF_mono
                  (by simp only [dg, acc0GateDepthStep, acc0DegBound, Nat.pow_zero]; exact Nat.zero_le _)
                  hW hwf
              · simp only [pg, compileACC0PrimePowerStep, dg, acc0GateDepthStep, acc0LenBound]
                cases bc
                · simp only [Bool.false_eq_true, ↓reduceIte, polyConstTerms, List.length_nil]
                  exact Nat.zero_le _
                · by_cases h1 : 1 % p ^ K = 0
                  · simp only [↓reduceIte, polyConstTerms, h1, List.length_nil]
                    exact Nat.zero_le _
                  · simp only [↓reduceIte, polyConstTerms, h1, List.length_cons, List.length_nil]
                    exact le_rfl
          | input idx =>
              have hin := inputTerm_wf (n := n) hMK_pos idx
              refine ⟨?_, ?_, hrep_wrap (representsMod_input n (p ^ K) idx)⟩
              · exact symPolyWF_mono
                  (by simp only [dg, acc0GateDepthStep, acc0DegBound, Nat.pow_zero]; exact le_rfl)
                  le_rfl hin.1
              · simp only [pg, compileACC0PrimePowerStep, dg, acc0GateDepthStep, acc0LenBound]
                exact hin.2
          | neg s =>
              by_cases hslt : s < ds_init.length
              · have hdg : dg = ds_init.getD s 0 + 1 := by
                  simp only [dg, acc0GateDepthStep, hslt, ↓reduceIte]
                have hsold := hinv s hslt
                have hnot := polyNotTerms_wf hMK_pos hsold.1
                have hrep := representsMod_not hMK_pos hsold.2.2
                refine ⟨?_, ?_, hrep_wrap hrep⟩
                · rw [hdg]
                  exact symPolyWF_mono (acc0DegBound_mono b (p ^ e) t_amp (Nat.le_succ _)) le_rfl hnot.1
                · rw [hdg]
                  have hle1 : (polyNotTerms (p ^ K) (polys_init.getD s [])).length ≤
                      acc0LenBound S b (p ^ e) e t_amp (ds_init.getD s 0) + 1 :=
                    le_trans hnot.2 (Nat.add_le_add_right hsold.2.1 1)
                  have hstep_le : acc0LenBound S b (p ^ e) e t_amp (ds_init.getD s 0) + 1 ≤
                      acc0LenBound S b (p ^ e) e t_amp (ds_init.getD s 0 + 1) := by
                    dsimp only [acc0LenBound, acc0LenStep]
                    omega
                  exact le_trans hle1 hstep_le
              · have hdg : dg = 0 := by
                  simp only [dg, acc0GateDepthStep, hslt, ↓reduceIte]
                have ho := hoob_info s hslt
                have hpg_eq : pg = polyNotTerms (p ^ K) [] := by
                  dsimp only [pg, compileACC0PrimePowerStep]; rw [ho.1]
                have hnot := polyNotTerms_wf hMK_pos (fun (_ : SymTerm) h => nomatch h : SymPolyWF n 0 0 [])
                have hrep := representsMod_not hMK_pos ho.2
                refine ⟨?_, ?_, hrep_wrap ?_⟩
                · rw [hpg_eq, hdg]
                  exact symPolyWF_mono
                    (by simp only [acc0DegBound, Nat.pow_zero]; exact Nat.zero_le _) le_rfl hnot.1
                · rw [hpg_eq, hdg]
                  exact le_trans hnot.2 (by dsimp only [acc0LenBound]; rw [List.length_nil])
                · rw [hpg_eq]; exact hrep
          | andGate srcs =>
              have hcond := foldl_max_cond_lt ds_init srcs 1 le_rfl
              have hdg1 : 1 ≤ dg := hcond.1
              have hsrcs := hsrc_info srcs dg hcond.2 hdg1
              have hfan : srcs.length ≤ b := hg_bounds.1
              have hpairs := representsMod_andList n (p ^ K)
                (srcs.map (fun s => (polys_init.getD s [], fun mask => lookup (evals_init (maskToWord n mask)) s)))
                (fun pr hpr => by
                  rw [List.mem_map] at hpr; rcases hpr with ⟨s, hs, rfl⟩; exact (hsrcs s hs).2.2)
              have hwf_all := polyAndList_wf hMK_pos (srcs.map (fun s => polys_init.getD s []))
                (acc0LenBound S b (p ^ e) e t_amp (dg - 1))
                (fun ts hts => by
                  rw [List.mem_map] at hts; rcases hts with ⟨s, hs, rfl⟩; exact ⟨(hsrcs s hs).1, (hsrcs s hs).2.1⟩)
              rw [List.length_map] at hwf_all
              refine ⟨?_, ?_, hrep_wrap ?_⟩
              · dsimp only [pg, compileACC0PrimePowerStep]
                exact symPolyWF_mono (hbool_deg srcs.length dg hfan hdg1) le_rfl hwf_all.1
              · rw [show dg = (dg - 1) + 1 from (Nat.sub_add_cancel hdg1).symm]
                have hlen_le1 : (polyAndList n (p ^ K) (srcs.map (fun s => polys_init.getD s []))).length ≤
                    (acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 1) ^ b :=
                  le_trans hwf_all.2 (Nat.pow_le_pow_right (Nat.succ_pos _) hfan)
                have hlen_le2 : (acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 1) ^ b ≤
                    (acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ b :=
                  Nat.pow_le_pow_left (Nat.le_succ _) b
                have hlen_le3 : (acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ b ≤
                    acc0LenBound S b (p ^ e) e t_amp ((dg - 1) + 1) := by
                  dsimp only [acc0LenBound, acc0LenStep]
                  clear * -; omega
                dsimp only [pg, compileACC0PrimePowerStep]
                exact le_trans hlen_le1 (le_trans hlen_le2 hlen_le3)
              · intro mask hmask
                have hp := hpairs mask hmask
                dsimp only at hp ⊢
                simp only [pg, compileACC0PrimePowerStep, List.map_map, Function.comp_def, List.all_map] at hp ⊢
                exact hp
          | orGate srcs =>
              have hcond := foldl_max_cond_lt ds_init srcs 1 le_rfl
              have hdg1 : 1 ≤ dg := hcond.1
              have hsrcs := hsrc_info srcs dg hcond.2 hdg1
              have hfan : srcs.length ≤ b := hg_bounds.1
              have hpairs := representsMod_orList hMK_pos
                (srcs.map (fun s => (polys_init.getD s [], fun mask => lookup (evals_init (maskToWord n mask)) s)))
                (fun pr hpr => by
                  rw [List.mem_map] at hpr; rcases hpr with ⟨s, hs, rfl⟩; exact (hsrcs s hs).2.2)
              have hwf_all := polyOrList_wf hMK_pos (srcs.map (fun s => polys_init.getD s []))
                (acc0LenBound S b (p ^ e) e t_amp (dg - 1))
                (fun ts hts => by
                  rw [List.mem_map] at hts; rcases hts with ⟨s, hs, rfl⟩; exact ⟨(hsrcs s hs).1, (hsrcs s hs).2.1⟩)
              rw [List.length_map] at hwf_all
              refine ⟨?_, ?_, hrep_wrap ?_⟩
              · dsimp only [pg, compileACC0PrimePowerStep]
                exact symPolyWF_mono (hbool_deg srcs.length dg hfan hdg1) le_rfl hwf_all.1
              · rw [show dg = (dg - 1) + 1 from (Nat.sub_add_cancel hdg1).symm]
                have hlen_le1 : (polyOrList n (p ^ K) (srcs.map (fun s => polys_init.getD s []))).length ≤
                    (acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ b + 1 :=
                  le_trans hwf_all.2 (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _) hfan) 1)
                have hlen_le2 : (acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ b + 1 ≤
                    acc0LenBound S b (p ^ e) e t_amp ((dg - 1) + 1) := by
                  dsimp only [acc0LenBound, acc0LenStep]
                  clear * -; omega
                dsimp only [pg, compileACC0PrimePowerStep]
                exact le_trans hlen_le1 hlen_le2
              · intro mask hmask
                have hp := hpairs mask hmask
                dsimp only at hp ⊢
                simp only [pg, compileACC0PrimePowerStep, List.map_map, Function.comp_def, List.any_map] at hp ⊢
                exact hp
          | modGate srcs =>
              have hcond := foldl_max_cond_lt ds_init srcs 1 le_rfl
              have hdg1 : 1 ≤ dg := hcond.1
              have hsrcs := hsrc_info srcs dg hcond.2 hdg1
              have hmod_fan : srcs.length ≤ S := hg_bounds.2
              have hdvd : p ∣ p ^ K := by
                rw [show K = (K - 1) + 1 from (Nat.sub_add_cancel hK).symm, Nat.pow_succ']
                exact Nat.dvd_mul_right p _
              let in_pairs := srcs.map (fun s =>
                (polyModTerms p (polys_init.getD s []),
                  fun mask => lookup (evals_init (maskToWord n mask)) s))
              have hin_rep : ∀ pr ∈ in_pairs, RepresentsMod n p pr.1 pr.2 := by
                intro pr hpr
                rw [List.mem_map] at hpr; rcases hpr with ⟨s, hs, rfl⟩
                exact representsMod_mod_divisor hdvd (hsrcs s hs).2.2
              have hin_wf : ∀ u ∈ in_pairs.map Prod.fst,
                  SymPolyWF n (acc0DegBound b (p ^ e) t_amp (dg - 1)) (p - 1) u ∧
                    u.length ≤ acc0LenBound S b (p ^ e) e t_amp (dg - 1) := by
                intro u hu
                rw [List.mem_map] at hu; rcases hu with ⟨pr, hpr, rfl⟩
                rw [List.mem_map] at hpr; rcases hpr with ⟨s, hs, rfl⟩
                exact ⟨symPolyWF_polyModTerms hp_pos (hsrcs s hs).1,
                  by rw [polyModTerms_length]; exact (hsrcs s hs).2.1⟩
              have hk_ceil : K ≤ 2 ^ t_amp := le_two_pow_ceilLog2 K hK
              have hamp_spec := modPrimePowerAmpTerms_spec (n := n) hp he hk_ceil in_pairs hin_rep
              have hamp_wf := modPrimePowerAmpTerms_wf (n := n) (K := K) (t_amp := t_amp) hp he
                (in_pairs.map Prod.fst) hin_wf
              have hmap_fst : in_pairs.map Prod.fst =
                  srcs.map (fun s => polyModTerms p (polys_init.getD s [])) := by
                dsimp only [in_pairs]; rw [List.map_map]; rfl
              have hdg_eq : dg = (dg - 1) + 1 := (Nat.sub_add_cancel hdg1).symm
              refine ⟨?_, ?_, hrep_wrap ?_⟩
              · rw [hdg_eq]
                have hdeg_le : 3 ^ t_amp * ((p ^ e - 1) * acc0DegBound b (p ^ e) t_amp (dg - 1)) ≤
                    acc0DegBound b (p ^ e) t_amp ((dg - 1) + 1) := by
                  simp only [acc0DegBound, Nat.pow_succ', ← Nat.mul_assoc]
                  exact Nat.mul_le_mul_right _ (le_trans (Nat.le_max_right _ _) (Nat.le_max_right 1 _))
                dsimp only [pg, compileACC0PrimePowerStep]
                rw [← hmap_fst]
                exact symPolyWF_mono hdeg_le le_rfl hamp_wf.1
              · rw [hdg_eq]
                have hlen_in : (in_pairs.map Prod.fst).length ≤ S := by
                  dsimp only [in_pairs]; rw [List.length_map, List.length_map]; exact hmod_fan
                have hL1 : (((in_pairs.map Prod.fst).length * acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ (p ^ e) + 2) ^ e + 2 ≤
                    (((S * acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ (p ^ e) + 2) ^ e + 2) :=
                  Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen_in) 2) _) 2) _) 2
                have hlen_le1 : (modPrimePowerAmpTerms n p e K t_amp (in_pairs.map Prod.fst)).length ≤
                    (((S * acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ (p ^ e) + 2) ^ e + 2) ^ (3 ^ t_amp + 1) :=
                  le_trans hamp_wf.2 (Nat.pow_le_pow_left hL1 _)
                have hlen_le2 : (((S * acc0LenBound S b (p ^ e) e t_amp (dg - 1) + 2) ^ (p ^ e) + 2) ^ e + 2) ^ (3 ^ t_amp + 1) ≤
                    acc0LenBound S b (p ^ e) e t_amp ((dg - 1) + 1) := by
                  dsimp only [acc0LenBound, acc0LenStep]
                  clear * -; omega
                dsimp only [pg, compileACC0PrimePowerStep]
                rw [← hmap_fst]
                exact le_trans hlen_le1 hlen_le2
              · intro mask hmask
                have ha := hamp_spec mask hmask
                dsimp only [in_pairs] at ha
                have hsum_eq :
                    natSumList (srcs.map (fun s => (polyModTerms p (polys_init.getD s []),
                      fun mask => lookup (evals_init (maskToWord n mask)) s)))
                      (fun pr => if pr.2 mask = true then 1 else 0) =
                      (List.filter (lookup (evals_init (maskToWord n mask))) srcs).length := by
                  rw [list_filter_length_eq_natSumList]
                  have hl_map : ∀ (l : List Nat),
                      natSumList (l.map (fun s => (polyModTerms p (polys_init.getD s []),
                        fun m => lookup (evals_init (maskToWord n m)) s)))
                        (fun pr => if pr.2 mask = true then 1 else 0) =
                        natSumList l (fun s => if lookup (evals_init (maskToWord n mask)) s = true then 1 else 0) := by
                    intro l
                    induction l with
                    | nil => rfl
                    | cons u us ihu => simp only [List.map_cons, natSumList_cons, ihu]
                  exact hl_map srcs
                dsimp only [pg, compileACC0PrimePowerStep]
                rw [hmap_fst] at ha
                simp only [hsum_eq] at ha
                exact ha
      have h_fin := ih (ds_init ++ [dg]) (polys_init ++ [pg])
        (fun w => acc0EvalGates (p ^ e) w [g] (evals_init w))
        hstep_len hstep_ev hstep_inv hrest_bounds
      exact h_fin

/-- Soundness and explicit bounds for prime-power multi-layer `ACC^0[p^e] → SymPlusCircuit` compilation (`E10a`). -/
theorem acc0_primePower_representsMod_sound {p e K : Nat}
    (hp : IsPrimeNat p) (he : 1 ≤ e) (hK : 1 ≤ K) (C : ACC0Circuit (p ^ e)) :
    let S := acc0MaxModFanIn C.gates
    let b := acc0MaxBoolFanIn C.gates
    let d := acc0Depth C.gates
    let t_amp := ceilLog2 K
    let Csym := compileACC0PrimePower p e K C
    Csym.deg = acc0DegBound b (p ^ e) t_amp d ∧
      Csym.weightBound = p ^ K - 1 ∧
      Csym.terms.length ≤ acc0LenBound S b (p ^ e) e t_amp d ∧
      RepresentsMod C.varCount (p ^ K) Csym.terms (fun mask => C.eval (maskToWord C.varCount mask)) ∧
      (∀ mask < 2 ^ C.varCount, Csym.evalMask mask = C.eval (maskToWord C.varCount mask)) := by
  intro S b d t_amp Csym
  have hinv := compileACC0PrimePowerGates_invariant (n := C.varCount) (p := p) (e := e) (K := K)
    (S := S) (b := b) hp he hK C.gates [] [] (fun _ => []) rfl (fun _ => rfl)
    (fun _ hi => nomatch hi)
    (fun g hg => ⟨acc0BoolFanIn_le_max C.gates g hg, acc0ModFanIn_le_max C.gates g hg⟩)
  dsimp only at hinv
  have hds_eq : C.gates.foldl (fun acc g => acc ++ [acc0GateDepthStep acc g]) [] = acc0GateDepths C.gates := rfl
  have hpolys_eq : C.gates.foldl (fun acc g => acc ++ [compileACC0PrimePowerStep C.varCount p e K t_amp acc g]) [] =
      compileACC0PrimePowerGates C.varCount p e K t_amp C.gates := rfl
  rw [hds_eq, hpolys_eq] at hinv
  have hraw :
      SymPolyWF C.varCount (acc0DegBound b (p ^ e) t_amp d) (p ^ K - 1)
        ((compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).getD C.output []) ∧
        ((compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).getD C.output []).length ≤
          acc0LenBound S b (p ^ e) e t_amp d ∧
        RepresentsMod C.varCount (p ^ K)
          ((compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).getD C.output [])
          (fun mask => C.eval (maskToWord C.varCount mask)) := by
    if hout : C.output < (acc0GateDepths C.gates).length then
      have h := hinv.2.2 C.output hout
      have hd_le : (acc0GateDepths C.gates).getD C.output 0 ≤ d := by
        have hmem : (acc0GateDepths C.gates).getD C.output 0 ∈ acc0GateDepths C.gates := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hout, Option.getD_some]
          exact List.getElem_mem hout
        exact foldl_max_elem_le (acc0GateDepths C.gates) 0 _ hmem
      exact ⟨symPolyWF_mono (acc0DegBound_mono b (p ^ e) t_amp hd_le) le_rfl h.1,
        le_trans h.2.1 (acc0LenBound_mono S b (p ^ e) e t_amp _ _ hd_le), h.2.2⟩
    else
      have hout_p : (compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).length ≤ C.output := by
        rw [← hinv.1]; clear * - hout; omega
      rw [list_getD_eq_default_of_le _ [] C.output hout_p]
      refine ⟨(fun _ h => nomatch h), (by rw [List.length_nil]; exact Nat.zero_le _), ?_⟩
      intro mask _
      have hout_ev : (acc0EvalGates (p ^ e) (maskToWord C.varCount mask) C.gates []).length ≤ C.output := by
        rw [hinv.2.1]; clear * - hout; omega
      have hce : C.eval (maskToWord C.varCount mask) = false := lookup_ge_length hout_ev
      dsimp only
      simp [hce]
  have hfilter :
      ((compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).getD C.output []).filter (fun u =>
        decide (u.mask < 2 ^ C.varCount ∧
          popcount C.varCount u.mask ≤ acc0DegBound b (p ^ e) t_amp d ∧ u.weight ≤ p ^ K - 1)) =
        (compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).getD C.output [] :=
    list_filter_eq_self_of_forall _ _ (fun u hu => decide_eq_true (hraw.1 u hu))
  have hterms : Csym.terms = (compileACC0PrimePowerGates C.varCount p e K t_amp C.gates).getD C.output [] := by
    simp only [Csym, compileACC0PrimePower]
    exact hfilter
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [hterms]; exact hraw.2.1
  · rw [hterms]; exact hraw.2.2
  · intro mask hmask
    have hrep := hraw.2.2 mask hmask
    simp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask, Csym, compileACC0PrimePower]
    rw [hfilter, hrep]
    dsimp only
    have hp2 : 2 ≤ p := hp.1
    have hMK_gt1 : 1 < p ^ K := by
      have h1 : p ^ 1 ≤ p ^ K := Nat.pow_le_pow_right (by omega) hK
      simp only [Nat.pow_one] at h1
      omega
    by_cases hce : C.eval (maskToWord C.varCount mask) = true
    · simp [hce, Nat.mod_eq_of_lt hMK_gt1]
    · simp [hce]

/-! ### Part 2D: General Composite `m ≥ 1` Multi-Layer `ACC^0[m] → SYM⁺` (Top-Down Beigel–Tarui) -/

theorem isPrimeNat_coprime_of_not_dvd {p q : Nat} (hp : IsPrimeNat p) (hnd : ¬ (p ∣ q)) :
    ∀ e : Nat, Nat.Coprime (p ^ e) q := by
  have hcop1 : Nat.Coprime p q := by
    have hg_dvd_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
    rcases hp.2 (Nat.gcd p q) hg_dvd_p with h1 | hp_eq
    · exact h1
    · exfalso
      have hg_dvd_q : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
      rw [hp_eq] at hg_dvd_q
      exact hnd hg_dvd_q
  intro e
  exact hcop1.pow_left e

theorem dvd_primePowerFactors_iff :
    ∀ (m c : Nat), 1 ≤ m →
      (m ∣ c ↔ ∀ pe ∈ primePowerFactors m, pe.1 ^ pe.2 ∣ c)
  | m, c => fun hm => by
      by_cases h2 : 2 ≤ m
      · rw [primePowerFactors_cons h2]
        have hpf := leastPrimeFactor_spec h2
        have hprime := leastPrimeFactor_isPrime h2
        have hs := stripFactor_spec m (leastPrimeFactor m) hpf.1 (by omega)
        have hrest_ndvd : ¬ (leastPrimeFactor m ∣ (stripFactor m (leastPrimeFactor m)).2) :=
          fun hd => hs.2.2.2.2 (Nat.mod_eq_zero_of_dvd hd)
        have hcop : Nat.Coprime
            (leastPrimeFactor m ^ (stripFactor m (leastPrimeFactor m)).1)
            (stripFactor m (leastPrimeFactor m)).2 :=
          isPrimeNat_coprime_of_not_dvd hprime hrest_ndvd _
        have ih := dvd_primePowerFactors_iff
          (stripFactor m (leastPrimeFactor m)).2 c hs.2.1
        constructor
        · intro hmc pe hpe
          simp only [List.mem_cons] at hpe
          have hm_eq : m = leastPrimeFactor m ^ (stripFactor m (leastPrimeFactor m)).1 *
              (stripFactor m (leastPrimeFactor m)).2 := hs.1
          rw [hm_eq] at hmc
          rcases hpe with rfl | hrest
          · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hmc
          · exact (ih.mp (Nat.dvd_trans (Nat.dvd_mul_left _ _) hmc)) pe hrest
        · intro hall
          have h1 : leastPrimeFactor m ^ (stripFactor m (leastPrimeFactor m)).1 ∣ c :=
            hall (leastPrimeFactor m, (stripFactor m (leastPrimeFactor m)).1) (by simp)
          have h2' : (stripFactor m (leastPrimeFactor m)).2 ∣ c :=
            ih.mpr (fun pe hpe => hall pe (List.mem_cons_of_mem _ hpe))
          rw [hs.1]
          exact hcop.mul_dvd_of_dvd_of_dvd h1 h2'
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [primePowerFactors_of_le_one (by omega)]
        simp
termination_by m _ => m
decreasing_by
  have hspec := leastPrimeFactor_spec h2
  have hstrip := stripFactor_spec m (leastPrimeFactor m) hspec.1 (by omega)
  exact (hstrip.2.2.2.1 hspec.2.2.1).2

theorem mod_ne_zero_iff_exists_primePowerFactors {m c : Nat} (hm : 1 ≤ m) :
    decide (c % m ≠ 0) = (primePowerFactors m).any (fun pe => decide (c % pe.1 ^ pe.2 ≠ 0)) := by
  have hiff := dvd_primePowerFactors_iff m c hm
  cases hl : decide (c % m ≠ 0) <;> cases hr : (primePowerFactors m).any (fun pe => decide (c % pe.1 ^ pe.2 ≠ 0))
  · rfl
  · exfalso
    have h0 : c % m = 0 := by
      by_cases h : c % m = 0
      · exact h
      · simp [h] at hl
    have hdvd : m ∣ c := Nat.dvd_of_mod_eq_zero h0
    rw [List.any_eq_true] at hr
    rcases hr with ⟨pe, hpe_mem, hpe_ne⟩
    have hpe_dvd := (hiff.mp hdvd) pe hpe_mem
    have hmod0 : c % pe.1 ^ pe.2 = 0 := Nat.mod_eq_zero_of_dvd hpe_dvd
    simp [hmod0] at hpe_ne
  · exfalso
    have hne : c % m ≠ 0 := of_decide_eq_true hl
    have hall : ∀ pe ∈ primePowerFactors m, pe.1 ^ pe.2 ∣ c := by
      intro pe hpe
      by_cases hmod0 : c % pe.1 ^ pe.2 = 0
      · exact Nat.dvd_of_mod_eq_zero hmod0
      · exfalso
        have htrue : (primePowerFactors m).any (fun q => decide (c % q.1 ^ q.2 ≠ 0)) = true := by
          rw [List.any_eq_true]
          exact ⟨pe, hpe, decide_eq_true hmod0⟩
        rw [htrue] at hr
        simp at hr
    exact hne (Nat.mod_eq_zero_of_dvd (hiff.mpr hall))
  · rfl

/-- Layered `ACC^0[m]` gate operation reading circuit inputs `x` or strictly earlier-layer wires `prev`. -/
inductive LayeredACC0Op
  | const (b : Bool)
  | input (idx : Nat)
  | wire (src : Nat)
  | neg (src : Nat)
  | andGate (srcs : List Nat)
  | orGate (srcs : List Nat)
  | modGate (srcs : List Nat)

def LayeredACC0Op.eval (m : Nat) (x prev : List Bool) : LayeredACC0Op → Bool
  | .const b => b
  | .input idx => lookup x idx
  | .wire s => lookup prev s
  | .neg s => !lookup prev s
  | .andGate srcs => srcs.all (lookup prev)
  | .orGate srcs => srcs.any (lookup prev)
  | .modGate srcs => decide ((srcs.filter (lookup prev)).length % m ≠ 0)

def layeredBoolFanIn : LayeredACC0Op → Nat
  | .andGate srcs => srcs.length
  | .orGate srcs => srcs.length
  | _ => 1

def layeredModFanIn : LayeredACC0Op → Nat
  | .modGate srcs => srcs.length
  | _ => 1

/-- Explicitly stratified multi-layer `ACC^0[m]` circuit of depth `layers.length`. -/
structure LayeredACC0Circuit (m : Nat) where
  varCount : Nat
  layers : List (List LayeredACC0Op)
  output : Nat

def evalLayeredACC0Layers (m : Nat) (x : List Bool) (layers : List (List LayeredACC0Op))
    (init : List Bool) : List Bool :=
  layers.foldl (fun prev ops => ops.map (LayeredACC0Op.eval m x prev)) init

def LayeredACC0Circuit.eval {m : Nat} (C : LayeredACC0Circuit m) (x : List Bool) : Bool :=
  lookup (evalLayeredACC0Layers m x C.layers []) C.output

def acc0OpToLayered (j : Nat) : ACC0GateOp → LayeredACC0Op
  | .const b => .const b
  | .input idx => .input idx
  | .neg s => if s < j then .neg s else .const true
  | .andGate srcs => if srcs.all (· < j) then .andGate srcs else .const false
  | .orGate srcs => .orGate (srcs.filter (· < j))
  | .modGate srcs => .modGate (srcs.filter (· < j))

theorem acc0OpToLayered_boolFanIn_le (j : Nat) (g : ACC0GateOp) :
    layeredBoolFanIn (acc0OpToLayered j g) ≤ acc0BoolFanIn g := by
  cases g with
  | const _ => exact le_rfl
  | input _ => exact le_rfl
  | neg s =>
      by_cases hs : s < j
      · simp only [acc0OpToLayered, hs, ↓reduceIte, layeredBoolFanIn, acc0BoolFanIn, le_rfl]
      · simp only [acc0OpToLayered, hs, ↓reduceIte, layeredBoolFanIn, acc0BoolFanIn, le_rfl]
  | andGate srcs =>
      by_cases hall : srcs.all (· < j)
      · simp only [acc0OpToLayered, hall, ↓reduceIte, layeredBoolFanIn, acc0BoolFanIn, le_rfl]
      · cases srcs with
        | nil => exact absurd rfl hall
        | cons a as =>
            have hallf : (a :: as).all (· < j) = false := Bool.eq_false_iff.mpr hall
            simp only [acc0OpToLayered, hallf, Bool.false_eq_true, ↓reduceIte,
              layeredBoolFanIn, acc0BoolFanIn, List.length_cons]
            omega
  | orGate srcs =>
      simp only [acc0OpToLayered, layeredBoolFanIn, acc0BoolFanIn]
      exact List.length_filter_le _ _
  | modGate _ => exact le_rfl

theorem acc0OpToLayered_modFanIn_le (j : Nat) (g : ACC0GateOp) :
    layeredModFanIn (acc0OpToLayered j g) ≤ acc0ModFanIn g := by
  cases g with
  | const _ => simp [acc0OpToLayered, layeredModFanIn, acc0ModFanIn]
  | input _ => simp [acc0OpToLayered, layeredModFanIn, acc0ModFanIn]
  | neg s => by_cases hs : s < j <;> simp [acc0OpToLayered, hs, layeredModFanIn, acc0ModFanIn]
  | andGate srcs =>
      by_cases hall : srcs.all (· < j) <;>
        simp [acc0OpToLayered, hall, layeredModFanIn, acc0ModFanIn]
  | orGate _ => simp [acc0OpToLayered, layeredModFanIn, acc0ModFanIn]
  | modGate srcs =>
      simp only [acc0OpToLayered, layeredModFanIn, acc0ModFanIn]
      exact List.length_filter_le _ _

def acc0GateUsesWire (s : Nat) : ACC0GateOp → Prop
  | .const _ => False
  | .input _ => False
  | .neg u => s = u
  | .andGate srcs => s ∈ srcs
  | .orGate srcs => s ∈ srcs
  | .modGate srcs => s ∈ srcs

theorem acc0OpToLayered_eval (m j : Nat) (x prev₁ prev₂ : List Bool) (g : ACC0GateOp)
    (h1 : prev₁.length = j)
    (hagree : ∀ s : Nat, s < j → acc0GateUsesWire s g → lookup prev₁ s = lookup prev₂ s) :
    LayeredACC0Op.eval m x prev₂ (acc0OpToLayered j g) = ACC0GateOp.eval m x prev₁ g := by
  have hall_false : ∀ (l : List Nat), l.all (· < j) = false → l.all (lookup prev₁) = false := by
    intro l hl
    rw [Bool.eq_false_iff] at hl ⊢
    intro ht
    apply hl
    rw [List.all_eq_true] at ht ⊢
    intro s hs
    have hlu := ht s hs
    by_cases hsj : s < j
    · exact decide_eq_true hsj
    · exfalso
      have hfl := lookup_ge_length (by rw [h1]; omega : prev₁.length ≤ s)
      rw [hfl] at hlu
      simp at hlu
  cases g with
  | const b => rfl
  | input idx => rfl
  | neg s =>
      by_cases hs : s < j
      · simp [acc0OpToLayered, hs, LayeredACC0Op.eval, ACC0GateOp.eval, hagree s hs rfl]
      · have hfl : lookup prev₁ s = false := lookup_ge_length (by rw [h1]; omega)
        simp [acc0OpToLayered, hs, LayeredACC0Op.eval, ACC0GateOp.eval, hfl]
  | andGate srcs =>
      by_cases hall : srcs.all (· < j)
      · simp only [acc0OpToLayered, hall, ↓reduceIte, LayeredACC0Op.eval, ACC0GateOp.eval]
        rw [List.all_eq_true] at hall
        have hrec : ∀ (l : List Nat),
            (∀ s ∈ l, s < j) →
            (∀ s ∈ l, s < j → lookup prev₁ s = lookup prev₂ s) →
            l.all (lookup prev₂) = l.all (lookup prev₁) := by
          intro l hlt hag
          induction l with
          | nil => rfl
          | cons a as iha =>
              simp only [List.all_cons]
              have ha := hlt a List.mem_cons_self
              rw [hag a List.mem_cons_self ha,
                iha (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) (fun u hu => hag u (List.mem_cons_of_mem _ hu))]
        exact hrec srcs (fun s hs => of_decide_eq_true (hall s hs))
          (fun s hs hsj => hagree s hsj hs)
      · have hallf : srcs.all (· < j) = false := Bool.eq_false_iff.mpr hall
        simp [acc0OpToLayered, hallf, LayeredACC0Op.eval, ACC0GateOp.eval, hall_false srcs hallf]
  | orGate srcs =>
      simp only [acc0OpToLayered, LayeredACC0Op.eval, ACC0GateOp.eval]
      have hrec : ∀ (l : List Nat),
          (∀ s ∈ l, s < j → lookup prev₁ s = lookup prev₂ s) →
          (l.filter (· < j)).any (lookup prev₂) = l.any (lookup prev₁) := by
        intro l hag
        induction l with
        | nil => rfl
        | cons a as iha =>
            simp only [List.filter_cons]
            by_cases haj : a < j
            · simp only [decide_eq_true haj, ↓reduceIte, List.any_cons]
              rw [hag a List.mem_cons_self haj, iha (fun u hu => hag u (List.mem_cons_of_mem _ hu))]
            · have hfl : lookup prev₁ a = false := lookup_ge_length (by rw [h1]; omega)
              simp only [decide_eq_false haj, List.any_cons, hfl, Bool.false_or]
              exact iha (fun u hu => hag u (List.mem_cons_of_mem _ hu))
      exact hrec srcs (fun s hs hsj => hagree s hsj hs)
  | modGate srcs =>
      simp only [acc0OpToLayered, LayeredACC0Op.eval, ACC0GateOp.eval]
      have hrec : ∀ (l : List Nat),
          (∀ s ∈ l, s < j → lookup prev₁ s = lookup prev₂ s) →
          (l.filter (· < j)).filter (lookup prev₂) = l.filter (lookup prev₁) := by
        intro l hag
        induction l with
        | nil => rfl
        | cons a as iha =>
            simp only [List.filter_cons]
            by_cases haj : a < j
            · simp only [decide_eq_true haj, ↓reduceIte, List.filter_cons, ← hag a List.mem_cons_self haj]
              cases lookup prev₁ a <;> simp [iha (fun u hu => hag u (List.mem_cons_of_mem _ hu))]
            · have hfl : lookup prev₁ a = false := lookup_ge_length (by rw [h1]; omega)
              simp [haj, hfl, iha (fun u hu => hag u (List.mem_cons_of_mem _ hu))]
      rw [hrec srcs (fun s hs hsj => hagree s hsj hs)]

def acc0LayerAtDepth (gs : List ACC0GateOp) (ds : List Nat) (lvl : Nat) : List LayeredACC0Op :=
  (List.range gs.length).map (fun j =>
    if ds.getD j 0 = lvl then acc0OpToLayered j (gs.getD j (.const false)) else .wire j)

/-- Stratify any `ACC0Circuit m` DAG into an equivalent `LayeredACC0Circuit m` of depth `acc0Depth C.gates + 1`. -/
def acc0ToLayered {m : Nat} (C : ACC0Circuit m) : LayeredACC0Circuit m :=
  let ds := acc0GateDepths C.gates
  let d := acc0Depth C.gates
  { varCount := C.varCount
    layers := (List.range (d + 1)).map (fun lvl => acc0LayerAtDepth C.gates ds lvl)
    output := C.output }

theorem acc0GateDepth_srcs_lt (gs : List ACC0GateOp) :
    let ds := acc0GateDepths gs
    ∀ j : Nat, j < gs.length →
      match gs.getD j (.const false) with
      | .const _ => True
      | .input _ => True
      | .neg s => s < j → ds.getD s 0 < ds.getD j 0
      | .andGate srcs => ∀ s ∈ srcs, s < j → ds.getD s 0 < ds.getD j 0
      | .orGate srcs => ∀ s ∈ srcs, s < j → ds.getD s 0 < ds.getD j 0
      | .modGate srcs => ∀ s ∈ srcs, s < j → ds.getD s 0 < ds.getD j 0 := by
  have hgen : ∀ (l : List ACC0GateOp) (ds_init : List Nat),
      ∀ j : Nat, ds_init.length ≤ j → j < ds_init.length + l.length →
        let ds_fin := l.foldl (fun acc g => acc ++ [acc0GateDepthStep acc g]) ds_init
        match l.getD (j - ds_init.length) (.const false) with
        | .const _ => True
        | .input _ => True
        | .neg s => s < j → ds_fin.getD s 0 < ds_fin.getD j 0
        | .andGate srcs => ∀ s ∈ srcs, s < j → ds_fin.getD s 0 < ds_fin.getD j 0
        | .orGate srcs => ∀ s ∈ srcs, s < j → ds_fin.getD s 0 < ds_fin.getD j 0
        | .modGate srcs => ∀ s ∈ srcs, s < j → ds_fin.getD s 0 < ds_fin.getD j 0 := by
    intro l
    induction l with
    | nil =>
        intro ds_init j hj1 hj2
        rw [List.length_nil, Nat.add_zero] at hj2
        exfalso
        omega
    | cons g gs ih =>
        intro ds_init j hj1 hj2
        simp only [List.foldl_cons]
        by_cases hj_eq : j = ds_init.length
        · subst hj_eq
          simp only [Nat.sub_self, List.getD_cons_zero]
          have hdj : (gs.foldl (fun acc op => acc ++ [acc0GateDepthStep acc op])
              (ds_init ++ [acc0GateDepthStep ds_init g])).getD ds_init.length 0 =
              acc0GateDepthStep ds_init g := by
            rw [list_foldl_append_step_prefix _ 0 gs _ ds_init.length
              (by rw [List.length_append, List.length_singleton]; omega)]
            exact list_getD_append_right_single ds_init _ 0
          have hds : ∀ s : Nat, s < ds_init.length →
              (gs.foldl (fun acc op => acc ++ [acc0GateDepthStep acc op])
                (ds_init ++ [acc0GateDepthStep ds_init g])).getD s 0 = ds_init.getD s 0 := by
            intro s hs
            rw [list_foldl_append_step_prefix _ 0 gs _ s
              (by rw [List.length_append, List.length_singleton]; omega)]
            exact list_getD_append_left ds_init _ 0 s hs
          cases g with
          | const _ => trivial
          | input _ => trivial
          | neg s =>
              intro hs
              rw [hdj, hds s hs]
              simp only [acc0GateDepthStep, hs, ↓reduceIte]
              exact Nat.lt_succ_self _
          | andGate srcs =>
              intro s hsmem hs
              rw [hdj, hds s hs]
              exact (foldl_max_cond_lt ds_init srcs 1 le_rfl).2 s hsmem hs
          | orGate srcs =>
              intro s hsmem hs
              rw [hdj, hds s hs]
              exact (foldl_max_cond_lt ds_init srcs 1 le_rfl).2 s hsmem hs
          | modGate srcs =>
              intro s hsmem hs
              rw [hdj, hds s hs]
              exact (foldl_max_cond_lt ds_init srcs 1 le_rfl).2 s hsmem hs
        · have hj_gt : ds_init.length + 1 ≤ j := by omega
          have hsub : j - ds_init.length = (j - (ds_init.length + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]
          have ih' := ih (ds_init ++ [acc0GateDepthStep ds_init g]) j
            (by rw [List.length_append, List.length_singleton]; omega)
            (by rw [List.length_append, List.length_singleton]; simp only [List.length_cons] at hj2; omega)
          rw [List.length_append, List.length_singleton] at ih'
          exact ih'
  dsimp only [acc0GateDepths]
  intro j hj
  have h0 := hgen gs [] j (Nat.zero_le j) (by rw [List.length_nil, Nat.zero_add]; exact hj)
  rw [List.length_nil, Nat.sub_zero] at h0
  exact h0

theorem acc0EvalGates_prefix_eq (m : Nat) (x : List Bool) :
    ∀ (l : List ACC0GateOp) (init : List Bool) (j : Nat), j < init.length →
      lookup (acc0EvalGates m x l init) j = lookup init j := by
  intro l init j hj
  simp only [acc0EvalGates]
  exact list_foldl_append_step_prefix (fun acc g => ACC0GateOp.eval m x acc g) false l init j hj

theorem acc0EvalGates_at_index (m : Nat) (x : List Bool) :
    ∀ (gs : List ACC0GateOp) (init : List Bool) (j : Nat), j < gs.length →
      lookup (acc0EvalGates m x gs init) (init.length + j) =
        ACC0GateOp.eval m x
          (acc0EvalGates m x (gs.take j) init)
          (gs.getD j (.const false)) := by
  intro gs
  induction gs with
  | nil =>
      intro init j hj
      simp at hj
  | cons g gs_rest ih =>
      intro init j hj
      cases j with
      | zero =>
          simp only [Nat.add_zero, List.take_zero, List.getD_cons_zero, acc0EvalGates,
            List.foldl_cons, List.foldl_nil, lookup, ← List.getD_eq_getElem?_getD]
          rw [list_foldl_append_step_prefix (fun acc op => ACC0GateOp.eval m x acc op)
            false gs_rest (init ++ [ACC0GateOp.eval m x init g]) init.length
            (by rw [List.length_append, List.length_singleton]; omega)]
          exact list_getD_append_right_single init _ false
      | succ j' =>
          simp only [List.length_cons] at hj
          have ih' := ih (init ++ [ACC0GateOp.eval m x init g]) j' (by omega)
          have hlen : (init ++ [ACC0GateOp.eval m x init g]).length + j' = init.length + (j' + 1) := by
            rw [List.length_append, List.length_singleton]; omega
          rw [hlen] at ih'
          simpa [acc0EvalGates, List.foldl_cons, List.take_succ_cons, List.getD_cons_succ] using ih'

theorem acc0ToLayered_eval {m : Nat} (C : ACC0Circuit m) (x : List Bool) :
    (acc0ToLayered C).eval x = C.eval x := by
  let ds := acc0GateDepths C.gates
  let d := acc0Depth C.gates
  let final := acc0EvalGates m x C.gates []
  have hfinal_len : final.length = C.gates.length := by
    dsimp only [final, acc0EvalGates]
    rw [list_foldl_append_step_len (fun acc g => ACC0GateOp.eval m x acc g) C.gates []]
    exact Nat.zero_add _
  have hds_len : ds.length = C.gates.length := acc0GateDepths_length C.gates
  have hsrcs_lt := acc0GateDepth_srcs_lt C.gates
  have htake_eval : ∀ j : Nat, j < C.gates.length →
      ∀ prev : List Bool,
        (∀ s : Nat, s < j → ds.getD s 0 < ds.getD j 0 → lookup prev s = lookup final s) →
        LayeredACC0Op.eval m x prev (acc0OpToLayered j (C.gates.getD j (.const false))) =
          lookup final j := by
    intro j hj prev hprev
    have h1 := acc0EvalGates_at_index m x C.gates [] j hj
    simp only [List.length_nil, Nat.zero_add] at h1
    rw [h1]
    have htake_len : (acc0EvalGates m x (C.gates.take j) []).length = j := by
      dsimp only [acc0EvalGates]
      rw [list_foldl_append_step_len (fun acc g => ACC0GateOp.eval m x acc g) (C.gates.take j) [],
        List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
    have htake_prefix : ∀ s : Nat, s < j →
        lookup (acc0EvalGates m x (C.gates.take j) []) s = lookup final s := by
      intro s hs
      have htake_split : C.gates.take j ++ C.gates.drop j = C.gates := List.take_append_drop j C.gates
      have hfin_split : final = acc0EvalGates m x (C.gates.drop j) (acc0EvalGates m x (C.gates.take j) []) := by
        simp only [final, acc0EvalGates, ← List.foldl_append, htake_split]
      rw [hfin_split]
      exact (acc0EvalGates_prefix_eq m x (C.gates.drop j) _ s (by rw [htake_len]; exact hs)).symm
    have hsrc_lt := hsrcs_lt j hj
    dsimp only [ds] at hprev hsrc_lt
    apply acc0OpToLayered_eval m j x _ prev (C.gates.getD j (.const false)) htake_len
    intro s hsj huse
    rw [htake_prefix s hsj]
    symm
    apply hprev s hsj
    cases hg : C.gates.getD j (.const false) <;> rw [hg] at hsrc_lt huse
    · dsimp only [acc0GateUsesWire] at huse
    · dsimp only [acc0GateUsesWire] at huse
    · simp only [acc0GateUsesWire] at huse
      subst huse
      exact hsrc_lt hsj
    · exact hsrc_lt s huse hsj
    · exact hsrc_lt s huse hsj
    · exact hsrc_lt s huse hsj
  have hlayer_inv : ∀ lvl : Nat,
      let wires := evalLayeredACC0Layers m x ((List.range lvl).map (fun l => acc0LayerAtDepth C.gates ds l)) []
      (lvl = 0 → wires = []) ∧
        (1 ≤ lvl → wires.length = C.gates.length ∧
          ∀ j : Nat, j < C.gates.length → ds.getD j 0 < lvl → lookup wires j = lookup final j) := by
    intro lvl
    induction lvl with
    | zero =>
        refine ⟨fun _ => rfl, fun h => absurd h (Nat.not_le_of_lt Nat.zero_lt_one)⟩
    | succ lvl' ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        simp only [evalLayeredACC0Layers, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨fun h => absurd h (Nat.succ_ne_zero lvl'), fun _ => ?_⟩
        refine ⟨by simp only [acc0LayerAtDepth, List.length_map, List.length_range], fun j hj hjlvl => ?_⟩
        simp only [lookup, acc0LayerAtDepth, List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.getD_some]
        if hdeq : ds.getD j 0 = lvl' then
          simp only [hdeq, ↓reduceIte]
          apply htake_eval j hj
          intro s hsj hds_lt
          have hlt_lvl' : ds.getD s 0 < lvl' := by clear * - hdeq hds_lt; omega
          have h1_lvl' : 1 ≤ lvl' := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_lvl'
          exact (ih.2 h1_lvl').2 s (Nat.lt_trans hsj hj) hlt_lvl'
        else
          simp only [hdeq, ↓reduceIte, LayeredACC0Op.eval]
          have hlt_lvl' : ds.getD j 0 < lvl' := by clear * - hjlvl hdeq; omega
          have h1_lvl' : 1 ≤ lvl' := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_lvl'
          exact (ih.2 h1_lvl').2 j hj hlt_lvl'
  have hfin_layered := (hlayer_inv (d + 1)).2 (Nat.succ_pos d)
  simp only [LayeredACC0Circuit.eval, acc0ToLayered]
  if hout : C.output < C.gates.length then
    have hmem : ds.getD C.output 0 ∈ ds := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hds_len]; exact hout),
        Option.getD_some]
      exact List.getElem_mem (by rw [hds_len]; exact hout)
    have hle : ds.getD C.output 0 ≤ d := foldl_max_elem_le ds 0 _ hmem
    exact hfin_layered.2 C.output hout (Nat.lt_succ_of_le hle)
  else
    have hge1 : (evalLayeredACC0Layers m x ((List.range (d + 1)).map (fun l => acc0LayerAtDepth C.gates ds l)) []).length ≤ C.output := by
      rw [hfin_layered.1]; clear * - hout; omega
    have hge2 : final.length ≤ C.output := by rw [hfinal_len]; clear * - hout; omega
    rw [lookup_ge_length hge1, show C.eval x = lookup final C.output from rfl, lookup_ge_length hge2]

theorem acc0ToLayered_layers_length {m : Nat} (C : ACC0Circuit m) :
    (acc0ToLayered C).layers.length = acc0Depth C.gates + 1 := by
  dsimp only [acc0ToLayered]; rw [List.length_map, List.length_range]

theorem acc0ToLayered_fanIn_le {m : Nat} (C : ACC0Circuit m) :
    ∀ layer ∈ (acc0ToLayered C).layers, ∀ op ∈ layer,
      layeredBoolFanIn op ≤ acc0MaxBoolFanIn C.gates ∧
        layeredModFanIn op ≤ acc0MaxModFanIn C.gates := by
  intro layer hlayer op hop
  simp only [acc0ToLayered, List.mem_map] at hlayer
  rcases hlayer with ⟨lvl, _, rfl⟩
  simp only [acc0LayerAtDepth, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨j, hj, rfl⟩
  by_cases hdeq : (acc0GateDepths C.gates).getD j 0 = lvl
  · simp only [hdeq, ↓reduceIte]
    have hmem : C.gates.getD j (.const false) ∈ C.gates := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    exact ⟨le_trans (acc0OpToLayered_boolFanIn_le j _) (acc0BoolFanIn_le_max C.gates _ hmem),
      le_trans (acc0OpToLayered_modFanIn_le j _) (acc0ModFanIn_le_max C.gates _ hmem)⟩
  · simp only [hdeq, ↓reduceIte, layeredBoolFanIn, layeredModFanIn]
    exact ⟨acc0MaxBoolFanIn_ge_one C.gates, acc0MaxModFanIn_ge_one C.gates⟩

/-! ### Part 2D-2: `WirePoly` Algebra & `wireModPrimePowerAmp` -/

/-- Multivariate wire-polynomial term over arbitrary wire index list `vars`. -/
structure WireTerm where
  weight : Nat
  vars : List Nat

def wireTermEval (vals : List Bool) (t : WireTerm) : Nat :=
  if t.vars.all (lookup vals) then t.weight else 0

def wirePolyEval (vals : List Bool) (P : List WireTerm) : Nat :=
  natSumList P (wireTermEval vals)

def wirePolyWeightSum (P : List WireTerm) : Nat :=
  natSumList P WireTerm.weight

def WirePolyWF (D W : Nat) (P : List WireTerm) : Prop :=
  ∀ t ∈ P, t.vars.length ≤ D ∧ t.weight ≤ W

def WireVarsIn (Q : Nat → Prop) (P : List WireTerm) : Prop :=
  ∀ t ∈ P, ∀ v ∈ t.vars, Q v

theorem wirePolyWF_mono {D₁ D₂ W₁ W₂ : Nat} (hD : D₁ ≤ D₂) (hW : W₁ ≤ W₂)
    {P : List WireTerm} (h : WirePolyWF D₁ W₁ P) : WirePolyWF D₂ W₂ P :=
  fun t ht => ⟨le_trans (h t ht).1 hD, le_trans (h t ht).2 hW⟩

theorem wireVarsIn_mono {Q₁ Q₂ : Nat → Prop} (hQ : ∀ v, Q₁ v → Q₂ v)
    {P : List WireTerm} (h : WireVarsIn Q₁ P) : WireVarsIn Q₂ P :=
  fun t ht v hv => hQ v (h t ht v hv)

theorem wirePolyEval_nil (vals : List Bool) : wirePolyEval vals [] = 0 := rfl

theorem wirePolyEval_cons (vals : List Bool) (t : WireTerm) (P : List WireTerm) :
    wirePolyEval vals (t :: P) = wireTermEval vals t + wirePolyEval vals P :=
  natSumList_cons t P (wireTermEval vals)

theorem wirePolyEval_append (vals : List Bool) (P Q : List WireTerm) :
    wirePolyEval vals (P ++ Q) = wirePolyEval vals P + wirePolyEval vals Q :=
  natSumList_append P Q (wireTermEval vals)

theorem wirePolyEval_flatMap {α : Type} (vals : List Bool) (l : List α) (f : α → List WireTerm) :
    wirePolyEval vals (l.flatMap f) = natSumList l (fun x => wirePolyEval vals (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.flatMap_cons, wirePolyEval_append, natSumList_cons, ih]

theorem wirePolyEval_le_weightSum (vals : List Bool) (P : List WireTerm) :
    wirePolyEval vals P ≤ wirePolyWeightSum P := by
  induction P with
  | nil => rfl
  | cons t ts ih =>
      rw [wirePolyEval_cons, show wirePolyWeightSum (t :: ts) = t.weight + wirePolyWeightSum ts from
        natSumList_cons t ts WireTerm.weight]
      have ht : wireTermEval vals t ≤ t.weight := by
        unfold wireTermEval
        cases t.vars.all (lookup vals)
        · exact Nat.zero_le _
        · exact le_rfl
      exact Nat.add_le_add ht ih

theorem wirePolyWeightSum_le_len_mul {D W : Nat} {P : List WireTerm} (h : WirePolyWF D W P) :
    wirePolyWeightSum P ≤ P.length * W := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
      rw [show wirePolyWeightSum (t :: ts) = t.weight + wirePolyWeightSum ts from
        natSumList_cons t ts WireTerm.weight, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))
        (h t List.mem_cons_self).2

def wireConst (c : Nat) : List WireTerm :=
  if c = 0 then [] else [⟨c, []⟩]

def wireVar (v : Nat) : List WireTerm :=
  [⟨1, [v]⟩]

def wireAdd (P Q : List WireTerm) : List WireTerm := P ++ Q

def wireScale (c : Nat) (P : List WireTerm) : List WireTerm :=
  P.map (fun t => ⟨c * t.weight, t.vars⟩)

def wireMod (M : Nat) (P : List WireTerm) : List WireTerm :=
  P.map (fun t => ⟨t.weight % M, t.vars⟩)

def wireMul (P Q : List WireTerm) : List WireTerm :=
  P.flatMap (fun a => Q.map (fun b => ⟨a.weight * b.weight, a.vars ++ b.vars⟩))

theorem wirePolyEval_wireConst (vals : List Bool) (c : Nat) :
    wirePolyEval vals (wireConst c) = c := by
  by_cases hc : c = 0
  · subst hc; simp only [wireConst, ↓reduceIte, wirePolyEval_nil]
  · simp only [wireConst, hc, ↓reduceIte, wirePolyEval_cons, wirePolyEval_nil,
      Nat.add_zero, wireTermEval, List.all_nil, ↓reduceIte]

theorem wirePolyEval_wireVar (vals : List Bool) (v : Nat) :
    wirePolyEval vals (wireVar v) = if lookup vals v then 1 else 0 := by
  simp only [wireVar, wirePolyEval_cons, wirePolyEval_nil, Nat.add_zero, wireTermEval,
    List.all_cons, List.all_nil, Bool.and_true]

theorem wirePolyEval_wireAdd (vals : List Bool) (P Q : List WireTerm) :
    wirePolyEval vals (wireAdd P Q) = wirePolyEval vals P + wirePolyEval vals Q :=
  wirePolyEval_append vals P Q

theorem wirePolyEval_wireScale (vals : List Bool) (c : Nat) (P : List WireTerm) :
    wirePolyEval vals (wireScale c P) = c * wirePolyEval vals P := by
  induction P with
  | nil => simp only [wireScale, List.map_nil, wirePolyEval_nil, Nat.mul_zero]
  | cons t ts ih =>
      simp only [wireScale, List.map_cons, wirePolyEval_cons] at ih ⊢
      rw [ih]
      unfold wireTermEval
      dsimp only
      cases t.vars.all (lookup vals) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_add]

theorem wirePolyEval_wireMod (vals : List Bool) (M : Nat) (P : List WireTerm) :
    wirePolyEval vals (wireMod M P) % M = wirePolyEval vals P % M := by
  induction P with
  | nil => simp only [wireMod, List.map_nil, wirePolyEval_nil, Nat.zero_mod]
  | cons t ts ih =>
      simp only [wireMod, List.map_cons, wirePolyEval_cons] at ih ⊢
      rw [Nat.add_mod, ih]
      unfold wireTermEval
      dsimp only
      cases t.vars.all (lookup vals)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
      · simp only [↓reduceIte]
        rw [Nat.mod_mod, ← Nat.add_mod]

theorem wirePolyEval_wireMul (vals : List Bool) (P Q : List WireTerm) :
    wirePolyEval vals (wireMul P Q) = wirePolyEval vals P * wirePolyEval vals Q := by
  induction P with
  | nil => simp only [wireMul, List.flatMap_nil, wirePolyEval_nil, Nat.zero_mul]
  | cons a as ih =>
      simp only [wireMul, List.flatMap_cons, wirePolyEval_append, wirePolyEval_cons] at ih ⊢
      rw [ih, Nat.add_mul]
      congr 1
      clear ih
      induction Q with
      | nil => simp only [List.map_nil, wirePolyEval_nil, Nat.mul_zero]
      | cons b bs ihb =>
          simp only [List.map_cons, wirePolyEval_cons]
          rw [ihb]
          unfold wireTermEval
          dsimp only
          rw [List.all_append]
          cases ha : a.vars.all (lookup vals) <;> cases hb : b.vars.all (lookup vals) <;>
            simp only [Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte,
              Nat.zero_add, Nat.zero_mul, Nat.mul_add]

theorem wireConst_wf (c : Nat) :
    WirePolyWF 0 c (wireConst c) ∧ (wireConst c).length ≤ 1 ∧ ∀ Q, WireVarsIn Q (wireConst c) := by
  by_cases hc : c = 0
  · simp only [wireConst, hc, ↓reduceIte]
    exact ⟨(fun _ h => nomatch h), Nat.zero_le _, (fun _ _ h => nomatch h)⟩
  · simp only [wireConst, hc, ↓reduceIte]
    refine ⟨fun t ht => ?_, Nat.le_refl _, fun Q t ht => ?_⟩
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨Nat.zero_le _, Nat.le_refl _⟩
    · rw [List.mem_singleton] at ht; subst ht; exact fun _ h => nomatch h

theorem wireVar_wf (v : Nat) :
    WirePolyWF 1 1 (wireVar v) ∧ (wireVar v).length = 1 :=
  ⟨fun t ht => by
    simp only [wireVar, List.mem_singleton] at ht; subst ht
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩, rfl⟩

theorem wireAdd_wf {D₁ D₂ W₁ W₂ : Nat} {P₁ P₂ : List WireTerm}
    (h₁ : WirePolyWF D₁ W₁ P₁) (h₂ : WirePolyWF D₂ W₂ P₂) :
    WirePolyWF (max D₁ D₂) (max W₁ W₂) (wireAdd P₁ P₂) ∧
      (wireAdd P₁ P₂).length = P₁.length + P₂.length := by
  refine ⟨fun t ht => ?_, List.length_append⟩
  simp only [wireAdd, List.mem_append] at ht
  rcases ht with h | h
  · exact ⟨le_trans (h₁ t h).1 (Nat.le_max_left _ _), le_trans (h₁ t h).2 (Nat.le_max_left _ _)⟩
  · exact ⟨le_trans (h₂ t h).1 (Nat.le_max_right _ _), le_trans (h₂ t h).2 (Nat.le_max_right _ _)⟩

theorem wireScale_wf {D W : Nat} (c : Nat) {P : List WireTerm} (h : WirePolyWF D W P) :
    WirePolyWF D (c * W) (wireScale c P) ∧ (wireScale c P).length = P.length := by
  refine ⟨fun t ht => ?_, List.length_map _⟩
  simp only [wireScale, List.mem_map] at ht
  rcases ht with ⟨a, ha, rfl⟩
  exact ⟨(h a ha).1, Nat.mul_le_mul_left c (h a ha).2⟩

theorem wireMod_wf {D W M : Nat} (hM : 0 < M) {P : List WireTerm} (h : WirePolyWF D W P) :
    WirePolyWF D (M - 1) (wireMod M P) ∧ (wireMod M P).length = P.length := by
  refine ⟨fun t ht => ?_, List.length_map _⟩
  simp only [wireMod, List.mem_map] at ht
  rcases ht with ⟨a, ha, rfl⟩
  have hm := Nat.mod_lt a.weight hM
  exact ⟨(h a ha).1, by dsimp only; clear * - hm; omega⟩

theorem wireMul_wf {D₁ D₂ W₁ W₂ : Nat} {P₁ P₂ : List WireTerm}
    (h₁ : WirePolyWF D₁ W₁ P₁) (h₂ : WirePolyWF D₂ W₂ P₂) :
    WirePolyWF (D₁ + D₂) (W₁ * W₂) (wireMul P₁ P₂) ∧
      (wireMul P₁ P₂).length = P₁.length * P₂.length := by
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [wireMul, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨a, ha, b, hb, rfl⟩
    refine ⟨?_, Nat.mul_le_mul (h₁ a ha).2 (h₂ b hb).2⟩
    simp only [List.length_append]
    exact Nat.add_le_add (h₁ a ha).1 (h₂ b hb).1
  · clear h₁
    induction P₁ with
    | nil => simp only [wireMul, List.flatMap_nil, List.length_nil, Nat.zero_mul]
    | cons a as iha =>
        simp only [wireMul, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at iha ⊢
        rw [iha, Nat.succ_mul, Nat.add_comm]

def WireRepMod (M : Nat) (P : List WireTerm) (vals : List Bool) (f : Bool) : Prop :=
  wirePolyEval vals P % M = if f then 1 % M else 0

def wireNot (M : Nat) (P : List WireTerm) : List WireTerm :=
  wireMod M (wireAdd (wireConst (1 % M)) (wireScale (M - 1) P))

def wireAndList (M : Nat) : List (List WireTerm) → List WireTerm
  | [] => wireConst (1 % M)
  | P :: Ps => wireMod M (wireMul P (wireAndList M Ps))

def wireOrList (M : Nat) (Ps : List (List WireTerm)) : List WireTerm :=
  wireNot M (wireAndList M (Ps.map (wireNot M)))

def wirePowMod (M : Nat) (P : List WireTerm) : Nat → List WireTerm
  | 0 => wireConst (1 % M)
  | k + 1 => wireMod M (wireMul P (wirePowMod M P k))

def wireEvalUnivar (M : Nat) (coeffs : List Nat) (P : List WireTerm) : List WireTerm :=
  coeffs.foldr (fun c acc => wireMod M (wireAdd (wireConst c) (wireMul P acc))) []

theorem wireNot_wf {D W M : Nat} (hM : 0 < M) {P : List WireTerm} (hP : WirePolyWF D W P) :
    WirePolyWF D (M - 1) (wireNot M P) ∧ (wireNot M P).length ≤ P.length + 1 := by
  have h1 := (wireConst_wf (1 % M)).1
  have h2 := wireScale_wf (M - 1) hP
  have hadd := wireAdd_wf h1 h2.1
  have hmod := wireMod_wf hM hadd.1
  refine ⟨show WirePolyWF D (M - 1) (wireNot M P) from hmod.1, ?_⟩
  rw [wireNot, hmod.2, hadd.2, h2.2]
  exact Nat.add_comm 1 P.length ▸ Nat.add_le_add_right (wireConst_wf (1 % M)).2.1 _

theorem wireNot_rep {M : Nat} (hM : 1 ≤ M) {P : List WireTerm} {vals : List Bool} {b : Bool}
    (h : WireRepMod M P vals b) : WireRepMod M (wireNot M P) vals (!b) := by
  unfold WireRepMod at h ⊢
  simp only [wireNot, wirePolyEval_wireMod, wirePolyEval_wireAdd, wirePolyEval_wireConst,
    wirePolyEval_wireScale]
  rw [Nat.add_mod, Nat.mul_mod (M - 1), h]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
      Nat.mod_mod, Bool.not_false]
  · simp only [↓reduceIte, Bool.not_true]
    have hmul1 : ((M - 1) % M * (1 % M)) % M = (M - 1) % M := by
      rw [← Nat.mul_mod, Nat.mul_one]
    rw [hmul1, ← Nat.add_mod]
    have hmod1 : (1 % M + (M - 1)) % M = (1 + (M - 1)) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod1, show 1 + (M - 1) = M by clear * - hM; omega, Nat.mod_self]
    rfl

theorem wireAndList_wf {D W M : Nat} (hM : 0 < M) :
    ∀ (Ps : List (List WireTerm)) (L : Nat),
      (∀ P ∈ Ps, WirePolyWF D W P ∧ P.length ≤ L) →
      WirePolyWF (Ps.length * D) (M - 1) (wireAndList M Ps) ∧
        (wireAndList M Ps).length ≤ (L + 1) ^ Ps.length
  | [], _, _ => by
      have h0 := (wireConst_wf (1 % M)).1
      refine ⟨wirePolyWF_mono (Nat.le_of_eq (Nat.zero_mul _).symm) (Nat.le_sub_one_of_lt (Nat.mod_lt 1 hM)) h0, ?_⟩
      rw [wireAndList, List.length_nil, Nat.pow_zero]
      exact (wireConst_wf (1 % M)).2.1
  | P :: Ps, L, hl => by
      have hP := hl P List.mem_cons_self
      have ih := wireAndList_wf hM Ps L (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      have hmul := wireMul_wf hP.1 ih.1
      have hmod := wireMod_wf hM hmul.1
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact hmod.1
      · simp only [wireAndList, hmod.2, hmul.2, List.length_cons, Nat.pow_succ']
        have h1 : P.length * (wireAndList M Ps).length ≤ L * (L + 1) ^ Ps.length :=
          Nat.mul_le_mul hP.2 ih.2
        exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_succ L))

theorem wireAndList_rep {M : Nat} {vals : List Bool} :
    ∀ (pairs : List (List WireTerm × Bool)),
      (∀ pr ∈ pairs, WireRepMod M pr.1 vals pr.2) →
      WireRepMod M (wireAndList M (pairs.map Prod.fst)) vals (pairs.all Prod.snd)
  | [], _ => by
      simp only [WireRepMod, wireAndList, List.map_nil, wirePolyEval_wireConst, List.all_nil, ↓reduceIte, Nat.mod_mod]
  | pr :: prs, hprs => by
      have hpr := hprs pr List.mem_cons_self
      have ih := wireAndList_rep prs (fun q hq => hprs q (List.mem_cons_of_mem _ hq))
      unfold WireRepMod at hpr ih ⊢
      simp only [List.map_cons, wireAndList, wirePolyEval_wireMod, wirePolyEval_wireMul,
        List.all_cons] at ih ⊢
      rw [Nat.mul_mod, hpr, ih]
      by_cases h1 : pr.2 = true <;> by_cases h2 : prs.all Prod.snd = true <;>
        simp only [h1, h2, Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte,
          Nat.mul_zero, Nat.zero_mul, Nat.zero_mod, ← Nat.mul_mod, Nat.mul_one]

theorem wireOrList_wf {D W M : Nat} (hM : 0 < M)
    (Ps : List (List WireTerm)) (L : Nat)
    (hl : ∀ P ∈ Ps, WirePolyWF D W P ∧ P.length ≤ L) :
    WirePolyWF (Ps.length * D) (M - 1) (wireOrList M Ps) ∧
      (wireOrList M Ps).length ≤ (L + 2) ^ Ps.length + 1 := by
  have hmapped : ∀ P ∈ Ps.map (wireNot M), WirePolyWF D (M - 1) P ∧ P.length ≤ L + 1 := by
    intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨Q, hQ, rfl⟩
    have hQ' := hl Q hQ
    have hn := wireNot_wf hM hQ'.1
    exact ⟨hn.1, le_trans hn.2 (Nat.add_le_add_right hQ'.2 1)⟩
  have hand := wireAndList_wf hM (Ps.map (wireNot M)) (L + 1) hmapped
  rw [List.length_map] at hand
  have hnot := wireNot_wf hM hand.1
  exact ⟨hnot.1, le_trans hnot.2 (Nat.add_le_add_right hand.2 1)⟩

theorem wireOrList_rep {M : Nat} (hM : 1 ≤ M) {vals : List Bool} :
    ∀ (pairs : List (List WireTerm × Bool)),
      (∀ pr ∈ pairs, WireRepMod M pr.1 vals pr.2) →
      WireRepMod M (wireOrList M (pairs.map Prod.fst)) vals (pairs.any Prod.snd) := by
  intro pairs hprs
  have hnot_pairs : ∀ pr ∈ pairs.map (fun pr => (wireNot M pr.1, !pr.2)),
      WireRepMod M pr.1 vals pr.2 := by
    intro pr hpr
    rw [List.mem_map] at hpr
    rcases hpr with ⟨q, hq, rfl⟩
    exact wireNot_rep hM (hprs q hq)
  have hand := wireAndList_rep (M := M) (vals := vals)
    (pairs.map (fun pr => (wireNot M pr.1, !pr.2))) hnot_pairs
  have houter := wireNot_rep hM hand
  have hmap_fst : (pairs.map (fun pr => (wireNot M pr.1, !pr.2))).map Prod.fst =
      (pairs.map Prod.fst).map (wireNot M) := by
    rw [List.map_map, List.map_map]; rfl
  have hbool : (!(pairs.map (fun pr => (wireNot M pr.1, !pr.2))).all Prod.snd) = pairs.any Prod.snd := by
    clear hprs hnot_pairs hand houter hmap_fst
    induction pairs with
    | nil => rfl
    | cons p ps ihp =>
        simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_and, Bool.not_not, ihp]
  rw [hmap_fst, hbool] at houter
  exact houter

theorem wirePowMod_eval (vals : List Bool) (M : Nat) (P : List WireTerm) :
    ∀ k : Nat, wirePolyEval vals (wirePowMod M P k) % M = (wirePolyEval vals P) ^ k % M
  | 0 => by simp only [wirePowMod, wirePolyEval_wireConst, Nat.pow_zero, Nat.mod_mod]
  | k + 1 => by
      simp only [wirePowMod, wirePolyEval_wireMod, wirePolyEval_wireMul]
      rw [Nat.mul_mod, wirePowMod_eval vals M P k, ← Nat.mul_mod, Nat.pow_succ']

theorem wirePowMod_wf {D W M : Nat} (hM : 0 < M) {P : List WireTerm} (hP : WirePolyWF D W P) :
    ∀ k : Nat, WirePolyWF (k * D) (M - 1) (wirePowMod M P k) ∧
      (wirePowMod M P k).length ≤ (P.length + 1) ^ k
  | 0 => by
      have h0 := (wireConst_wf (1 % M)).1
      refine ⟨wirePolyWF_mono (Nat.le_of_eq (Nat.zero_mul D).symm) (Nat.le_sub_one_of_lt (Nat.mod_lt 1 hM)) h0, ?_⟩
      exact (wireConst_wf (1 % M)).2.1
  | k + 1 => by
      have ih := wirePowMod_wf hM hP k
      have hmul := wireMul_wf hP ih.1
      have hmod := wireMod_wf hM hmul.1
      refine ⟨?_, ?_⟩
      · rw [Nat.succ_mul, Nat.add_comm]
        exact hmod.1
      · simp only [wirePowMod, hmod.2, hmul.2, Nat.pow_succ']
        exact le_trans (Nat.mul_le_mul_left _ ih.2)
          (Nat.mul_le_mul_right ((P.length + 1) ^ k) (by clear * -; omega))

theorem wireEvalUnivar_eval (vals : List Bool) (M : Nat) (coeffs : List Nat) (P : List WireTerm) :
    wirePolyEval vals (wireEvalUnivar M coeffs P) % M =
      evalUnivarNat coeffs (wirePolyEval vals P) % M := by
  induction coeffs with
  | nil =>
      have hnil : evalUnivarNat [] (wirePolyEval vals P) = 0 := rfl
      dsimp only [wireEvalUnivar]; rw [List.foldr_nil, hnil, wirePolyEval_nil]
  | cons c cs ih =>
      have hev : evalUnivarNat (c :: cs) (wirePolyEval vals P) =
          c + wirePolyEval vals P * evalUnivarNat cs (wirePolyEval vals P) := rfl
      simp only [wireEvalUnivar, List.foldr_cons, hev, wirePolyEval_wireMod, wirePolyEval_wireAdd,
        wirePolyEval_wireConst, wirePolyEval_wireMul] at ih ⊢
      rw [Nat.add_mod, Nat.mul_mod (wirePolyEval vals P), ih, ← Nat.mul_mod, ← Nat.add_mod]

theorem wireEvalUnivar_wf {D W M : Nat} (hM : 0 < M) (coeffs : List Nat)
    {P : List WireTerm} (hP : WirePolyWF D W P) :
    WirePolyWF ((coeffs.length - 1) * D) (M - 1) (wireEvalUnivar M coeffs P) ∧
      (wireEvalUnivar M coeffs P).length ≤ (P.length + 1) ^ coeffs.length := by
  induction coeffs with
  | nil =>
      refine ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
  | cons c cs ih =>
      simp only [wireEvalUnivar, List.foldr_cons] at ih ⊢
      have hlen_step :
          (wireMod M (wireAdd (wireConst c) (wireMul P
            (cs.foldr (fun c acc => wireMod M (wireAdd (wireConst c) (wireMul P acc))) [])))).length ≤
            (P.length + 1) ^ (c :: cs).length := by
        have hmul := wireMul_wf hP ih.1
        have hadd := wireAdd_wf (wireConst_wf c).1 hmul.1
        have hmod := wireMod_wf hM hadd.1
        rw [hmod.2, hadd.2, hmul.2, List.length_cons, Nat.pow_succ]
        have hc := (wireConst_wf c).2.1
        have hpow1 : 1 ≤ (P.length + 1) ^ cs.length := Nat.one_le_pow _ _ (Nat.succ_pos _)
        calc
          (wireConst c).length + P.length * (cs.foldr _ []).length
              ≤ 1 + P.length * (P.length + 1) ^ cs.length :=
                Nat.add_le_add hc (Nat.mul_le_mul_left _ ih.2)
          _ ≤ (P.length + 1) ^ cs.length + P.length * (P.length + 1) ^ cs.length :=
                Nat.add_le_add_right hpow1 _
          _ = (P.length + 1) ^ cs.length * (P.length + 1) := by
                rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P.length _, Nat.add_comm]
      refine ⟨?_, hlen_step⟩
      cases cs with
      | nil =>
          have hmul_nil : wireMul P [] = [] := List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
          rw [List.foldr_nil, hmul_nil]
          have hadd := (wireAdd_wf (wireConst_wf c).1 (show WirePolyWF 0 0 [] from fun _ h => nomatch h)).1
          exact wirePolyWF_mono (by rw [List.length_singleton, Nat.sub_self, Nat.zero_mul]; exact Nat.zero_le _) le_rfl (wireMod_wf hM hadd).1
      | cons c' cs' =>
          have hmul := wireMul_wf hP ih.1
          have hadd := wireAdd_wf (wireConst_wf c).1 hmul.1
          have hmod := wireMod_wf hM hadd.1
          have hdeg_eq : max 0 (D + ((c' :: cs').length - 1) * D) =
              ((c :: c' :: cs').length - 1) * D := by
            simp only [List.length_cons, Nat.succ_sub_one, Nat.zero_max]
            rw [Nat.succ_mul, Nat.add_comm]
          exact wirePolyWF_mono (Nat.le_of_eq hdeg_eq) le_rfl hmod.1

/-! ### Part 2D-2b: `wireElemSymDP`, `wireModPrimePowerAmp`, and `wireSubst` -/

def wireElemSymStepAux (M : Nat) (u prev : List WireTerm) :
    List (List WireTerm) → List (List WireTerm)
  | [] => []
  | d :: ds => wireMod M (wireAdd d (wireMul u prev)) :: wireElemSymStepAux M u d ds

def wireElemSymStep (M : Nat) (u : List WireTerm) :
    List (List WireTerm) → List (List WireTerm)
  | [] => []
  | d0 :: ds => d0 :: wireElemSymStepAux M u d0 ds

def wireElemSymInit (M K : Nat) : List (List WireTerm) :=
  wireConst (1 % M) :: List.replicate K []

def wireElemSymDP (M K : Nat) (inputs : List (List WireTerm)) : List (List WireTerm) :=
  inputs.foldr (wireElemSymStep M) (wireElemSymInit M K)

theorem wireElemSymStepAux_length (M : Nat) (u prev : List WireTerm) (ds : List (List WireTerm)) :
    (wireElemSymStepAux M u prev ds).length = ds.length := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih => simp only [wireElemSymStepAux, List.length_cons, ih]

theorem wireElemSymStep_length (M : Nat) (u : List WireTerm) (dp : List (List WireTerm)) :
    (wireElemSymStep M u dp).length = dp.length := by
  cases dp with
  | nil => rfl
  | cons d0 ds => simp only [wireElemSymStep, List.length_cons, wireElemSymStepAux_length]

theorem wireElemSymDP_length (M K : Nat) (inputs : List (List WireTerm)) :
    (wireElemSymDP M K inputs).length = K + 1 := by
  induction inputs with
  | nil => simp only [wireElemSymDP, List.foldr_nil, wireElemSymInit, List.length_cons, List.length_replicate]
  | cons u us ih =>
      simp only [wireElemSymDP, List.foldr_cons] at ih ⊢
      rw [wireElemSymStep_length, ih]

theorem wireElemSymStepAux_getD (M : Nat) (u prev : List WireTerm) (ds : List (List WireTerm))
    (j : Nat) (hj : j < ds.length) :
    (wireElemSymStepAux M u prev ds).getD j [] =
      wireMod M (wireAdd (ds.getD j [])
        (wireMul u (match j with | 0 => prev | j' + 1 => ds.getD j' []))) := by
  induction ds generalizing prev j with
  | nil => rw [List.length_nil] at hj; exfalso; omega
  | cons d ds ih =>
      cases j with
      | zero => simp only [wireElemSymStepAux, List.getD_cons_zero]
      | succ j' =>
          simp only [List.length_cons] at hj
          have ih' := ih d j' (by omega)
          simp only [wireElemSymStepAux, List.getD_cons_succ]
          rw [ih']
          cases j' <;> simp only [List.getD_cons_zero, List.getD_cons_succ]

theorem wireElemSymStep_getD_succ (M : Nat) (u : List WireTerm) (dp : List (List WireTerm))
    (j : Nat) (hj : j + 1 < dp.length) :
    (wireElemSymStep M u dp).getD (j + 1) [] =
      wireMod M (wireAdd (dp.getD (j + 1) []) (wireMul u (dp.getD j []))) := by
  cases dp with
  | nil => rw [List.length_nil] at hj; exfalso; omega
  | cons d0 ds =>
      simp only [List.length_cons] at hj
      simp only [wireElemSymStep, List.getD_cons_succ]
      rw [wireElemSymStepAux_getD M u d0 ds j (by omega)]
      cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ]

theorem wireElemSymDP_spec (M K : Nat) (vals : List Bool) :
    ∀ (pairs : List (List WireTerm × Bool)),
      (∀ pr ∈ pairs, WireRepMod M pr.1 vals pr.2) →
      ∀ j : Nat, j ≤ K →
        wirePolyEval vals ((wireElemSymDP M K (pairs.map Prod.fst)).getD j []) % M =
          Nat.choose (natSumList pairs (fun pr => if pr.2 then 1 else 0)) j % M
  | [], _, j, _ => by
      simp only [List.map_nil, wireElemSymDP, List.foldr_nil, wireElemSymInit, natSumList]
      cases j with
      | zero =>
          simp only [List.getD_cons_zero, wirePolyEval_wireConst, List.foldl_nil,
            Nat.choose_zero_right, Nat.mod_mod]
      | succ j' =>
          simp only [List.getD_cons_succ, list_getD_replicate_default, wirePolyEval_nil,
            List.foldl_nil, Nat.choose_zero_succ, Nat.zero_mod]
  | pr :: prs, hprs, j, hj => by
      have ih := wireElemSymDP_spec M K vals prs (fun q hq => hprs q (List.mem_cons_of_mem _ hq))
      have hpr := hprs pr List.mem_cons_self
      simp only [List.map_cons, wireElemSymDP, List.foldr_cons] at ih ⊢
      have hlen : (List.foldr (wireElemSymStep M) (wireElemSymInit M K) (prs.map Prod.fst)).length = K + 1 :=
        wireElemSymDP_length M K (prs.map Prod.fst)
      cases j with
      | zero =>
          have hstep0 : ∀ (l : List (List WireTerm)),
              (List.foldr (wireElemSymStep M) (wireElemSymInit M K) l).getD 0 [] =
                wireConst (1 % M) := by
            intro l
            induction l with
            | nil => simp only [List.foldr_nil, wireElemSymInit, List.getD_cons_zero]
            | cons a as iha =>
                simp only [List.foldr_cons]
                cases hfold : List.foldr (wireElemSymStep M) (wireElemSymInit M K) as with
                | nil =>
                    have hl := wireElemSymDP_length M K as
                    simp only [wireElemSymDP] at hl
                    rw [hfold, List.length_nil] at hl; exfalso; omega
                | cons d0 ds =>
                    rw [hfold] at iha
                    simp only [List.getD_cons_zero] at iha
                    simp only [wireElemSymStep, List.getD_cons_zero, iha]
          have h0 : (wireElemSymStep M pr.1
              (List.foldr (wireElemSymStep M) (wireElemSymInit M K) (prs.map Prod.fst))).getD 0 [] =
              wireConst (1 % M) :=
            hstep0 (pr.1 :: prs.map Prod.fst)
          rw [h0, wirePolyEval_wireConst, Nat.choose_zero_right, Nat.mod_mod]
      | succ j' =>
          rw [wireElemSymStep_getD_succ M pr.1 _ j' (by rw [hlen]; omega)]
          simp only [wirePolyEval_wireMod, wirePolyEval_wireAdd, wirePolyEval_wireMul]
          have ih1 := ih (j' + 1) hj
          have ih0 := ih j' (by omega)
          rw [natSumList_cons, Nat.add_mod, ih1, Nat.mul_mod (wirePolyEval vals pr.1), hpr, ih0]
          cases hbit : pr.2
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.zero_mul,
              Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
          · simp only [↓reduceIte]
            have heq : 1 + natSumList prs (fun q => if q.2 = true then 1 else 0) =
                (natSumList prs (fun q => if q.2 = true then 1 else 0)).succ := by omega
            rw [heq, Nat.choose_succ_succ]
            rw [← Nat.mul_mod, Nat.one_mul, ← Nat.add_mod, Nat.add_comm]

theorem wireElemSymDP_wf {M K D W L : Nat} (hM : 0 < M) :
    ∀ (inputs : List (List WireTerm)),
      (∀ u ∈ inputs, WirePolyWF D W u ∧ u.length ≤ L) →
      ∀ j : Nat, j ≤ K →
        WirePolyWF (j * D) (M - 1) ((wireElemSymDP M K inputs).getD j []) ∧
          ((wireElemSymDP M K inputs).getD j []).length ≤ (inputs.length * L + 1) ^ j
  | [], _, j, _ => by
      simp only [wireElemSymDP, List.foldr_nil, wireElemSymInit, List.length_nil, Nat.zero_mul,
        Nat.zero_add, Nat.one_pow]
      cases j with
      | zero =>
          have h0 := (wireConst_wf (1 % M)).1
          refine ⟨wirePolyWF_mono (Nat.zero_le _)
            (by have := Nat.mod_lt 1 hM; omega) h0, ?_⟩
          have hlen1 := (wireConst_wf (1 % M)).2.1
          simp only [List.getD_cons_zero]
          exact hlen1
      | succ j' =>
          simp only [List.getD_cons_succ, list_getD_replicate_default]
          exact ⟨(fun _ hu => nomatch hu),
            by rw [List.length_nil]; exact Nat.zero_le _⟩
  | u :: us, hu_all, j, hj => by
      have hu := hu_all u List.mem_cons_self
      have ih := wireElemSymDP_wf (K := K) hM us (fun v hv => hu_all v (List.mem_cons_of_mem _ hv))
      have hlen : (List.foldr (wireElemSymStep M) (wireElemSymInit M K) us).length = K + 1 :=
        wireElemSymDP_length M K us
      simp only [wireElemSymDP, List.foldr_cons] at ih ⊢
      cases j with
      | zero =>
          have h0 : (wireElemSymStep M u
              (List.foldr (wireElemSymStep M) (wireElemSymInit M K) us)).getD 0 [] =
              (List.foldr (wireElemSymStep M) (wireElemSymInit M K) us).getD 0 [] := by
            cases hdp : List.foldr (wireElemSymStep M) (wireElemSymInit M K) us with
            | nil => rw [hdp, List.length_nil] at hlen; exfalso; omega
            | cons d0 ds => simp only [wireElemSymStep, List.getD_cons_zero]
          rw [h0]
          have ih0 := ih 0 (by omega)
          simp only [List.length_cons, Nat.zero_mul, Nat.pow_zero] at ih0 ⊢
          exact ih0
      | succ j' =>
          rw [wireElemSymStep_getD_succ M u _ j' (by rw [hlen]; omega)]
          have ih1 := ih (j' + 1) hj
          have ih0 := ih j' (by omega)
          have hmul := wireMul_wf hu.1 ih0.1
          have hadd := wireAdd_wf ih1.1 hmul.1
          have hmod := wireMod_wf hM hadd.1
          refine ⟨?_, ?_⟩
          · have hdeg : max ((j' + 1) * D) (D + j' * D) = (j' + 1) * D := by
              rw [Nat.succ_mul, Nat.add_comm (j' * D) D, Nat.max_self]
            exact wirePolyWF_mono (Nat.le_of_eq hdeg) le_rfl hmod.1
          · rw [hmod.2, hadd.2, hmul.2, List.length_cons]
            have hlen_le :
                ((List.foldr (wireElemSymStep M) (wireElemSymInit M K) us).getD (j' + 1) []).length +
                  u.length * ((List.foldr (wireElemSymStep M) (wireElemSymInit M K) us).getD j' []).length ≤
                  (us.length * L + 1) ^ (j' + 1) + L * (us.length * L + 1) ^ j' :=
              Nat.add_le_add ih1.2 (Nat.mul_le_mul hu.2 ih0.2)
            rw [Nat.pow_succ] at hlen_le
            rw [Nat.pow_succ]
            have hleft :
                (us.length * L + 1) ^ j' * (us.length * L + 1) + L * (us.length * L + 1) ^ j' =
                  (us.length * L + 1) ^ j' * ((us.length + 1) * L + 1) := by
              rw [Nat.succ_mul, Nat.mul_comm L ((us.length * L + 1) ^ j'), ← Nat.mul_add]
              congr 1; omega
            have hbase_le : us.length * L + 1 ≤ (us.length + 1) * L + 1 := by
              rw [Nat.succ_mul]; omega
            exact le_trans hlen_le (by rw [hleft]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_le j'))

def wireModPrimePowerEq0 (p e : Nat) (inputs : List (List WireTerm)) : List WireTerm :=
  let dp := wireElemSymDP p (p ^ (e - 1)) inputs
  wireAndList p ((List.range e).map (fun t =>
    wireNot p (wirePowMod p (dp.getD (p ^ t) []) (p - 1))))

def wireModPrimePower (p e : Nat) (inputs : List (List WireTerm)) : List WireTerm :=
  wireNot p (wireModPrimePowerEq0 p e inputs)

def wireModPrimePowerAmp (p e K t_amp : Nat) (inputs : List (List WireTerm)) : List WireTerm :=
  wireEvalUnivar (p ^ K) (modAmpUnivar (p ^ K) t_amp) (wireModPrimePower p e inputs)

theorem wireAndList_wf_sum {W M : Nat} (hM : 0 < M) :
    ∀ (l : List (List WireTerm × Nat)) (L : Nat),
      (∀ t ∈ l, WirePolyWF t.2 W t.1 ∧ t.1.length ≤ L) →
      WirePolyWF (natSumList l Prod.snd) (M - 1) (wireAndList M (l.map Prod.fst)) ∧
        (wireAndList M (l.map Prod.fst)).length ≤ (L + 1) ^ l.length
  | [], _, _ => by
      have h0 := (wireConst_wf (1 % M)).1
      refine ⟨wirePolyWF_mono (Nat.le_refl 0) (Nat.le_sub_one_of_lt (Nat.mod_lt 1 hM)) h0,
        (wireConst_wf (1 % M)).2.1⟩
  | t :: ts, L, hl => by
      have ht := hl t List.mem_cons_self
      have ih := wireAndList_wf_sum hM ts L (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      have hmul := wireMul_wf ht.1 ih.1
      have hmod := wireMod_wf hM hmul.1
      refine ⟨?_, ?_⟩
      · rw [natSumList_cons]; exact hmod.1
      · simp only [wireAndList, List.map_cons, hmod.2, hmul.2, List.length_cons, Nat.pow_succ']
        exact le_trans (Nat.mul_le_mul ht.2 ih.2)
          (Nat.mul_le_mul_right ((L + 1) ^ ts.length) (Nat.le_succ L))

theorem wireModPrimePowerAmp_wf {p e K t_amp D W L : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e)
    (inputs : List (List WireTerm))
    (hinputs : ∀ u ∈ inputs, WirePolyWF D W u ∧ u.length ≤ L) :
    WirePolyWF (3 ^ t_amp * ((p ^ e - 1) * D)) (p ^ K - 1)
      (wireModPrimePowerAmp p e K t_amp inputs) ∧
      (wireModPrimePowerAmp p e K t_amp inputs).length ≤
        (((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e + 2) ^ (3 ^ t_amp + 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hp_pos : 0 < p := by omega
  have hMK_pos : 0 < p ^ K := Nat.pos_of_ne_zero (by have := Nat.one_le_pow K p hp_pos; omega)
  let dp := wireElemSymDP p (p ^ (e - 1)) inputs
  let items := (List.range e).map (fun t =>
    (wireNot p (wirePowMod p (dp.getD (p ^ t) []) (p - 1)), (p - 1) * p ^ t * D))
  have hitems : ∀ item ∈ items,
      WirePolyWF item.2 (p - 1) item.1 ∧ item.1.length ≤ (inputs.length * L + 2) ^ (p ^ e) + 1 := by
    intro item hitem
    rw [List.mem_map] at hitem
    rcases hitem with ⟨t, ht_mem, rfl⟩
    rw [List.mem_range] at ht_mem
    have hpt_le : p ^ t ≤ p ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hdp := wireElemSymDP_wf hp_pos inputs hinputs (p ^ t) hpt_le
    have hpow := wirePowMod_wf hp_pos hdp.1 (p - 1)
    have hnot := wireNot_wf hp_pos hpow.1
    rw [← Nat.mul_assoc] at hnot
    refine ⟨hnot.1, ?_⟩
    have hlen1 := le_trans hnot.2 (Nat.add_le_add_right hpow.2 1)
    have hbase : (dp.getD (p ^ t) []).length + 1 ≤ (inputs.length * L + 2) ^ (p ^ t) :=
      le_trans (Nat.add_le_add_right hdp.2 1)
        (pow_succ_add_one_le (inputs.length * L) (p ^ t) (Nat.one_le_pow _ _ hp_pos))
    have hpow_exp := Nat.pow_le_pow_left hbase (p - 1)
    rw [← Nat.pow_mul] at hpow_exp
    have hmul_le : p ^ t * (p - 1) ≤ p ^ e := by
      have hpt1_le : p ^ t * p ≤ p ^ e := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) hpt1_le
    have hpow_pe : (inputs.length * L + 2) ^ (p ^ t * (p - 1)) ≤ (inputs.length * L + 2) ^ (p ^ e) :=
      Nat.pow_le_pow_right (by omega) hmul_le
    exact le_trans hlen1 (Nat.add_le_add_right (le_trans hpow_exp hpow_pe) 1)
  have hand := wireAndList_wf_sum hp_pos items ((inputs.length * L + 2) ^ (p ^ e) + 1) hitems
  have hmap_eq : items.map Prod.fst = (List.range e).map (fun t =>
      wireNot p (wirePowMod p (dp.getD (p ^ t) []) (p - 1))) := by
    dsimp only [items]; rw [List.map_map]; rfl
  have hsum_deg : natSumList items Prod.snd = (p ^ e - 1) * D := by
    rw [show natSumList items Prod.snd = natSumList (List.range e) (fun t => (p - 1) * p ^ t * D) from
      natSumList_map (List.range e) _ Prod.snd]
    rw [natSumList_mul_right _ (fun t => (p - 1) * p ^ t) D, sum_geom_prime_pow p hp2 e]
  rw [hmap_eq, hsum_deg, show items.length = e by dsimp only [items]; rw [List.length_map, List.length_range]] at hand
  have hmpp_not := wireNot_wf hp_pos hand.1
  have heval := wireEvalUnivar_wf hMK_pos (modAmpUnivar (p ^ K) t_amp) hmpp_not.1
  have hamp_len := modAmpUnivar_length_le (p ^ K) t_amp
  refine ⟨?_, ?_⟩
  · have hdeg : (modAmpUnivar (p ^ K) t_amp).length - 1 ≤ 3 ^ t_amp := Nat.sub_le_of_le_add hamp_len
    exact wirePolyWF_mono (Nat.mul_le_mul_right ((p ^ e - 1) * D) hdeg) le_rfl heval.1
  · have hbase : (wireModPrimePower p e inputs).length + 1 ≤ ((inputs.length * L + 2) ^ (p ^ e) + 2) ^ e + 2 :=
      Nat.add_le_add_right (le_trans hmpp_not.2 (Nat.add_le_add_right hand.2 1)) 1
    exact le_trans heval.2 (le_trans (Nat.pow_le_pow_left hbase _)
      (Nat.pow_le_pow_right (by omega) hamp_len))

theorem wireModPrimePowerAmp_rep {p e K t_amp : Nat} (hp : IsPrimeNat p) (_he : 1 ≤ e)
    (hk : K ≤ 2 ^ t_amp) {vals : List Bool} (pairs : List (List WireTerm × Bool))
    (hprs : ∀ pr ∈ pairs, WireRepMod p pr.1 vals pr.2) :
    WireRepMod (p ^ K) (wireModPrimePowerAmp p e K t_amp (pairs.map Prod.fst)) vals
      (decide (natSumList pairs (fun pr => if pr.2 then 1 else 0) % p ^ e ≠ 0)) := by
  have hp2 : 2 ≤ p := hp.1
  have hp1 : 1 ≤ p := Nat.le_trans (Nat.le_succ 1) hp2
  let dp := wireElemSymDP p (p ^ (e - 1)) (pairs.map Prod.fst)
  let tPairs := (List.range e).map (fun t =>
    (wireNot p (wirePowMod p (dp.getD (p ^ t) []) (p - 1)),
      decide (Nat.choose (natSumList pairs (fun pr => if pr.2 = true then 1 else 0)) (p ^ t) % p = 0)))
  have htPairs : ∀ tp ∈ tPairs, WireRepMod p tp.1 vals tp.2 := by
    intro tp htp
    rw [List.mem_map] at htp
    rcases htp with ⟨t, ht_mem, rfl⟩
    rw [List.mem_range] at ht_mem
    have hdp_spec := wireElemSymDP_spec p (p ^ (e - 1)) vals pairs hprs (p ^ t)
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_two hp2) (by clear * - ht_mem; omega))
    have hpow_rep : WireRepMod p (wirePowMod p (dp.getD (p ^ t) []) (p - 1)) vals
        (!decide (Nat.choose (natSumList pairs (fun pr => if pr.2 = true then 1 else 0)) (p ^ t) % p = 0)) := by
      unfold WireRepMod
      have hpow_mod := mod_pow_congr (p - 1) hdp_spec
      rw [wirePowMod_eval, hpow_mod]
      have hfermat := fermat_little_nat hp (Nat.choose (natSumList pairs (fun pr => if pr.2 = true then 1 else 0)) (p ^ t))
      if hc : Nat.choose (natSumList pairs (fun pr => if pr.2 = true then 1 else 0)) (p ^ t) % p = 0 then
        simp only [decide_eq_true hc, Bool.not_true, hfermat.1 hc, Bool.false_eq_true, ↓reduceIte]
      else
        simp only [decide_eq_false hc, Bool.not_false, hfermat.2 hc, Nat.mod_eq_of_lt hp2, ↓reduceIte]
    have hnot := wireNot_rep hp1 hpow_rep
    rw [Bool.not_not] at hnot
    exact hnot
  have hand := wireAndList_rep tPairs htPairs
  have hfst : tPairs.map Prod.fst = (List.range e).map (fun t =>
      wireNot p (wirePowMod p (dp.getD (p ^ t) []) (p - 1))) := by
    dsimp only [tPairs]; rw [List.map_map]; rfl
  rw [hfst] at hand
  have hall_iff :
      tPairs.all Prod.snd =
        decide (natSumList pairs (fun pr => if pr.2 = true then 1 else 0) % p ^ e = 0) := by
    have hdvd_iff := dvd_pow_prime_iff_forall_choose hp e
      (natSumList pairs (fun pr => if pr.2 = true then 1 else 0))
    have hrange_iff :
        tPairs.all Prod.snd = true ↔
          ∀ t : Nat, t < e →
            Nat.choose (natSumList pairs (fun pr => if pr.2 = true then 1 else 0)) (p ^ t) % p = 0 := by
      simp only [tPairs, List.all_map, List.all_eq_true, List.mem_range]
      exact ⟨fun hall t ht => of_decide_eq_true (hall t ht), fun hall t ht => decide_eq_true (hall t ht)⟩
    cases hlhs : tPairs.all Prod.snd <;>
      cases hrhs : decide (natSumList pairs (fun pr => if pr.2 = true then 1 else 0) % p ^ e = 0)
    · rfl
    · exfalso
      have htrue := hrange_iff.mpr (hdvd_iff.mp (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hrhs)))
      rw [hlhs] at htrue; exact Bool.noConfusion htrue
    · exfalso
      have hmod0 := Nat.mod_eq_zero_of_dvd (hdvd_iff.mpr (hrange_iff.mp hlhs))
      rw [decide_eq_true hmod0] at hrhs; exact Bool.noConfusion hrhs
    · rfl
  rw [hall_iff] at hand
  have hmpp := wireNot_rep hp1 hand
  have hbnot : (!decide (natSumList pairs (fun pr => if pr.2 = true then 1 else 0) % p ^ e = 0)) =
      decide (natSumList pairs (fun pr => if pr.2 = true then 1 else 0) % p ^ e ≠ 0) := by
    if h : natSumList pairs (fun pr => if pr.2 = true then 1 else 0) % p ^ e = 0 then
      rw [decide_eq_true h, decide_eq_false (fun hne => hne h), Bool.not_true]
    else
      rw [decide_eq_false h, decide_eq_true h, Bool.not_false]
  rw [hbnot] at hmpp
  unfold WireRepMod at hmpp ⊢
  simp only [wireModPrimePowerAmp, wireEvalUnivar_eval]
  have hspec := modAmpUnivar_spec (m := p) (k := K) (t := t_amp)
    (y := wirePolyEval vals (wireModPrimePower p e (pairs.map Prod.fst))) hp1 hk
  if hc : natSumList pairs (fun pr => if pr.2 = true then 1 else 0) % p ^ e ≠ 0 then
    rw [decide_eq_true hc] at hmpp ⊢; simp only [↓reduceIte] at hmpp ⊢; exact hspec.2 hmpp
  else
    rw [decide_eq_false hc] at hmpp ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hmpp ⊢; exact hspec.1 hmpp

/-! ### Part 2D-2c: Substitution (`wireSubst`), Support Invariant & Top-Down Layer Peeling -/

def wireSubstTerm (M : Nat) (sub : Nat → List WireTerm) : List Nat → List WireTerm
  | [] => wireConst (1 % M)
  | v :: vs => wireMod M (wireMul (sub v) (wireSubstTerm M sub vs))

def wireSubst (M : Nat) (sub : Nat → List WireTerm) (P : List WireTerm) : List WireTerm :=
  wireMod M (P.flatMap (fun t => wireScale t.weight (wireSubstTerm M sub t.vars)))

theorem wireSubstTerm_eval (M : Nat) (sub : Nat → List WireTerm) (y w : List Bool)
    (hsub : ∀ v : Nat, WireRepMod M (sub v) y (lookup w v)) :
    ∀ vs : List Nat, WireRepMod M (wireSubstTerm M sub vs) y (vs.all (lookup w))
  | [] => by simp [WireRepMod, wireSubstTerm, wirePolyEval_wireConst]
  | v :: vs => by
      have ih := wireSubstTerm_eval M sub y w hsub vs
      have hv := hsub v
      unfold WireRepMod at hv ih ⊢
      simp only [wireSubstTerm, wirePolyEval_wireMod, wirePolyEval_wireMul, List.all_cons]
      rw [Nat.mul_mod, hv, ih]
      by_cases h1 : lookup w v = true <;> by_cases h2 : vs.all (lookup w) = true <;> simp [h1, h2]

theorem wireSubst_eval (M : Nat) (sub : Nat → List WireTerm) (y w : List Bool)
    (hsub : ∀ v : Nat, WireRepMod M (sub v) y (lookup w v)) (P : List WireTerm) :
    wirePolyEval y (wireSubst M sub P) % M = wirePolyEval w P % M := by
  simp only [wireSubst, wirePolyEval_wireMod, wirePolyEval_flatMap, wirePolyEval_wireScale]
  rw [wirePolyEval, natSumList_mod]
  conv_rhs => rw [natSumList_mod]
  apply natSumList_ext_mod
  intro t _
  have ht := wireSubstTerm_eval M sub y w hsub t.vars
  unfold WireRepMod at ht
  rw [Nat.mul_mod, ht]
  unfold wireTermEval
  by_cases hwt : t.vars.all (lookup w) = true
  · simp [hwt]
  · simp [hwt]

theorem wireSubst_wf {M D_s W_s L_s D_P : Nat} (hM : 0 < M) (sub : Nat → List WireTerm)
    (hsub : ∀ v : Nat, WirePolyWF D_s W_s (sub v) ∧ (sub v).length ≤ L_s)
    {P : List WireTerm} {W_P : Nat} (hP : WirePolyWF D_P W_P P) :
    WirePolyWF (D_P * D_s) (M - 1) (wireSubst M sub P) ∧
      (wireSubst M sub P).length ≤ P.length * (L_s + 1) ^ D_P := by
  have hterm_wf : ∀ vs : List Nat,
      WirePolyWF (vs.length * D_s) (M - 1) (wireSubstTerm M sub vs) ∧
        (wireSubstTerm M sub vs).length ≤ (L_s + 1) ^ vs.length := by
    intro vs
    induction vs with
    | nil =>
        have h0 := (wireConst_wf (1 % M)).1
        refine ⟨wirePolyWF_mono (Nat.le_of_eq (by rw [List.length_nil, Nat.zero_mul])) (Nat.le_sub_one_of_lt (Nat.mod_lt 1 hM)) h0, ?_⟩
        exact (wireConst_wf (1 % M)).2.1
    | cons v vs' ih =>
        have hmul := wireMul_wf (hsub v).1 ih.1
        have hmod := wireMod_wf hM hmul.1
        refine ⟨?_, ?_⟩
        · simp only [wireSubstTerm, List.length_cons, Nat.succ_mul, Nat.add_comm]
          exact hmod.1
        · simp only [wireSubstTerm, hmod.2, hmul.2, List.length_cons, Nat.pow_succ']
          exact le_trans (Nat.mul_le_mul (hsub v).2 ih.2)
            (Nat.mul_le_mul_right ((L_s + 1) ^ vs'.length) (by omega))
  refine ⟨?_, ?_⟩
  · apply (wireMod_wf hM (W := W_P * (M - 1)) (D := D_P * D_s) _).1
    intro u hu
    simp only [List.mem_flatMap] at hu
    rcases hu with ⟨t, ht, hu'⟩
    have htw := hP t ht
    have hsw := wireScale_wf t.weight (hterm_wf t.vars).1
    have hdeg_le : t.vars.length * D_s ≤ D_P * D_s := Nat.mul_le_mul_right D_s htw.1
    have hwt_le : t.weight * (M - 1) ≤ W_P * (M - 1) := Nat.mul_le_mul_right _ htw.2
    exact ⟨le_trans (hsw.1 u hu').1 hdeg_le, le_trans (hsw.1 u hu').2 hwt_le⟩
  · simp only [wireSubst, wireMod, List.length_map]
    clear hM
    induction P with
    | nil => simp
    | cons t ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 : (wireScale t.weight (wireSubstTerm M sub t.vars)).length ≤ (L_s + 1) ^ D_P := by
          rw [(wireScale_wf t.weight (hterm_wf t.vars).1).2]
          exact le_trans (hterm_wf t.vars).2 (Nat.pow_le_pow_right (by omega) (hP t List.mem_cons_self).1)
        have ih' := ih (fun u hu => hP u (List.mem_cons_of_mem _ hu))
        omega

theorem wireVarsIn_add {Q : Nat → Prop} {P₁ P₂ : List WireTerm}
    (h₁ : WireVarsIn Q P₁) (h₂ : WireVarsIn Q P₂) : WireVarsIn Q (wireAdd P₁ P₂) := by
  intro t ht v hv
  simp only [wireAdd, List.mem_append] at ht
  rcases ht with h | h <;> [exact h₁ t h v hv; exact h₂ t h v hv]

theorem wireVarsIn_scale {Q : Nat → Prop} (c : Nat) {P : List WireTerm}
    (h : WireVarsIn Q P) : WireVarsIn Q (wireScale c P) := by
  intro t ht v hv
  simp only [wireScale, List.mem_map] at ht
  rcases ht with ⟨a, ha, rfl⟩
  exact h a ha v hv

theorem wireVarsIn_mod {Q : Nat → Prop} (M : Nat) {P : List WireTerm}
    (h : WireVarsIn Q P) : WireVarsIn Q (wireMod M P) := by
  intro t ht v hv
  simp only [wireMod, List.mem_map] at ht
  rcases ht with ⟨a, ha, rfl⟩
  exact h a ha v hv

theorem wireVarsIn_mul {Q : Nat → Prop} {P₁ P₂ : List WireTerm}
    (h₁ : WireVarsIn Q P₁) (h₂ : WireVarsIn Q P₂) : WireVarsIn Q (wireMul P₁ P₂) := by
  intro t ht v hv
  simp only [wireMul, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨a, ha, b, hb, rfl⟩
  simp only [List.mem_append] at hv
  rcases hv with hva | hvb <;> [exact h₁ a ha v hva; exact h₂ b hb v hvb]

theorem wireVarsIn_not {Q : Nat → Prop} (M : Nat) {P : List WireTerm} (h : WireVarsIn Q P) :
    WireVarsIn Q (wireNot M P) :=
  wireVarsIn_mod M (wireVarsIn_add ((wireConst_wf (1 % M)).2.2 Q) (wireVarsIn_scale (M - 1) h))

theorem wireVarsIn_andList {Q : Nat → Prop} (M : Nat) :
    ∀ Ps : List (List WireTerm), (∀ P ∈ Ps, WireVarsIn Q P) → WireVarsIn Q (wireAndList M Ps)
  | [], _ => (wireConst_wf (1 % M)).2.2 Q
  | P :: Ps, hPs =>
      wireVarsIn_mod M (wireVarsIn_mul (hPs P List.mem_cons_self)
        (wireVarsIn_andList M Ps (fun q hq => hPs q (List.mem_cons_of_mem _ hq))))

theorem wireVarsIn_orList {Q : Nat → Prop} (M : Nat) (Ps : List (List WireTerm))
    (hPs : ∀ P ∈ Ps, WireVarsIn Q P) : WireVarsIn Q (wireOrList M Ps) :=
  wireVarsIn_not M (wireVarsIn_andList M (Ps.map (wireNot M)) (fun P hP => by
    rw [List.mem_map] at hP; rcases hP with ⟨q, hq, rfl⟩; exact wireVarsIn_not M (hPs q hq)))

theorem wireVarsIn_powMod {Q : Nat → Prop} (M : Nat) (P : List WireTerm) (h : WireVarsIn Q P) :
    ∀ k : Nat, WireVarsIn Q (wirePowMod M P k)
  | 0 => (wireConst_wf (1 % M)).2.2 Q
  | k + 1 => wireVarsIn_mod M (wireVarsIn_mul h (wireVarsIn_powMod M P h k))

theorem wireVarsIn_evalUnivar {Q : Nat → Prop} (M : Nat) (coeffs : List Nat)
    (P : List WireTerm) (h : WireVarsIn Q P) : WireVarsIn Q (wireEvalUnivar M coeffs P) := by
  induction coeffs with
  | nil => intro t ht; simp [wireEvalUnivar] at ht
  | cons c cs ih =>
      simp only [wireEvalUnivar, List.foldr_cons] at ih ⊢
      exact wireVarsIn_mod M (wireVarsIn_add ((wireConst_wf c).2.2 Q) (wireVarsIn_mul h ih))

theorem wireVarsIn_elemSymDP {Q : Nat → Prop} (M K : Nat) :
    ∀ (inputs : List (List WireTerm)), (∀ u ∈ inputs, WireVarsIn Q u) →
      ∀ j : Nat, WireVarsIn Q ((wireElemSymDP M K inputs).getD j [])
  | [], _, j => by
      cases j with
      | zero =>
          simp only [wireElemSymDP, List.foldr_nil, wireElemSymInit, List.getD_cons_zero]
          exact (wireConst_wf (1 % M)).2.2 Q
      | succ j' =>
          have hnil : ((wireElemSymDP M K []).getD (j' + 1) []) = [] := by
            simp only [wireElemSymDP, List.foldr_nil, wireElemSymInit, List.getD_cons_succ,
              list_getD_replicate_default]
          rw [hnil]
          intro t ht; cases ht
  | u :: us, hu_all, j => by
      have hrec : ∀ k : Nat, WireVarsIn Q ((wireElemSymDP M K us).getD k []) :=
        wireVarsIn_elemSymDP M K us (fun v hv => hu_all v (List.mem_cons_of_mem _ hv))
      have hlen : (List.foldr (wireElemSymStep M) (wireElemSymInit M K) us).length = K + 1 :=
        wireElemSymDP_length M K us
      simp only [wireElemSymDP, List.foldr_cons]
      cases j with
      | zero =>
          cases hfold : List.foldr (wireElemSymStep M) (wireElemSymInit M K) us with
          | nil => rw [hfold, List.length_nil] at hlen; exfalso; omega
          | cons d0 ds =>
              have h0 := hrec 0
              simp only [wireElemSymDP, hfold, List.getD_cons_zero] at h0
              simp only [wireElemSymStep, List.getD_cons_zero]
              exact h0
      | succ j' =>
          by_cases hj : j' + 1 < K + 1
          · rw [wireElemSymStep_getD_succ M u _ j' (by rw [hlen]; exact hj)]
            exact wireVarsIn_mod M (wireVarsIn_add (hrec (j' + 1)) (wireVarsIn_mul (hu_all u List.mem_cons_self) (hrec j')))
          · have hge : (wireElemSymStep M u (List.foldr (wireElemSymStep M) (wireElemSymInit M K) us)).length ≤ j' + 1 := by
              rw [wireElemSymStep_length, hlen]; omega
            rw [list_getD_eq_default_of_le _ [] (j' + 1) hge]
            intro t ht; cases ht

theorem wireVarsIn_modPrimePowerAmp {Q : Nat → Prop} (p e K t_amp : Nat)
    (inputs : List (List WireTerm)) (hinputs : ∀ u ∈ inputs, WireVarsIn Q u) :
    WireVarsIn Q (wireModPrimePowerAmp p e K t_amp inputs) := by
  apply wireVarsIn_evalUnivar
  apply wireVarsIn_not
  apply wireVarsIn_andList
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨t, _, rfl⟩
  exact wireVarsIn_not p (wireVarsIn_powMod p _ (wireVarsIn_elemSymDP p (p ^ (e - 1)) inputs hinputs _) _)

theorem wireVarsIn_subst {Q₁ Q₂ : Nat → Prop} (M : Nat) (sub : Nat → List WireTerm)
    (hsub : ∀ v : Nat, Q₁ v → WireVarsIn Q₂ (sub v))
    {P : List WireTerm} (hP : WireVarsIn Q₁ P) : WireVarsIn Q₂ (wireSubst M sub P) := by
  apply wireVarsIn_mod
  intro u hu
  simp only [List.mem_flatMap] at hu
  rcases hu with ⟨t, ht, hut⟩
  have hvars : ∀ vs : List Nat, (∀ v ∈ vs, Q₁ v) → WireVarsIn Q₂ (wireSubstTerm M sub vs) := by
    intro vs hvs
    induction vs with
    | nil => exact (wireConst_wf (1 % M)).2.2 Q₂
    | cons a as iha =>
        exact wireVarsIn_mod M (wireVarsIn_mul (hsub a (hvs a List.mem_cons_self))
          (iha (fun b hb => hvs b (List.mem_cons_of_mem _ hb))))
  exact (wireVarsIn_scale t.weight (hvars t.vars (hP t ht))) u hut

/-! ### Part 2D-3: Wire-to-`SymTerm`, Layer Peeling (`peelLayer`) & Composite `acc0_to_symPlus_sound` -/

theorem lookup_append_left (xs ys : List Bool) {i : Nat} (hi : i < xs.length) :
    lookup (xs ++ ys) i = lookup xs i := by
  simp only [lookup, List.getElem?_append_left hi]

theorem lookup_append_right (xs ys : List Bool) (j : Nat) :
    lookup (xs ++ ys) (xs.length + j) = lookup ys j := by
  simp only [lookup, List.getElem?_append_right (Nat.le_add_right xs.length j),
    Nat.add_sub_cancel_left]

theorem list_range_map_getD {α : Type} (N : Nat) (g : Nat → α) (d : α) {i : Nat} (hi : i < N) :
    ((List.range N).map g).getD i d = g i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private theorem monomialMask_zero_local : ∀ (n mask : Nat), monomialMask n 0 mask = true
  | 0, _ => rfl
  | n + 1, mask => by
      have hge : ¬(2 ^ n ≤ 0) := by have := @Nat.one_le_two_pow n; omega
      simp only [monomialMask, decide_eq_false hge, Bool.not_false, Bool.true_or, Bool.true_and,
        Nat.zero_mod, monomialMask_zero_local n]

theorem monomialMask_varMask {n i mask : Nat} (hi : i < n) (hmask : mask < 2 ^ n) :
    monomialMask n (varMask n i) mask = lookup (maskToWord n mask) i := by
  have hrep := representsMod_input n 2 i mask hmask
  simp only [inputTerm, hi, ↓reduceIte] at hrep
  have hev : evalTermSumMask n [{ weight := 1 % 2, mask := varMask n i }] mask =
      if monomialMask n (varMask n i) mask then 1 else 0 := by
    simp only [evalTermSumMask_cons, evalTermSumMask_nil, Nat.add_zero]
  rw [hev] at hrep
  cases hl : monomialMask n (varMask n i) mask <;>
    cases hr : lookup (maskToWord n mask) i <;>
    simp [hl, hr] at hrep ⊢

def wireVarsMask (n : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => maskUnion n (varMask n v) (wireVarsMask n vs)

theorem wireVarsMask_lt {n : Nat} : ∀ vs : List Nat, wireVarsMask n vs < 2 ^ n
  | [] => by simp only [wireVarsMask]; have := @Nat.one_le_two_pow n; omega
  | v :: vs => maskUnion_lt n (varMask n v) (wireVarsMask n vs)

theorem popcount_wireVarsMask_le {n : Nat} :
    ∀ vs : List Nat, (∀ v ∈ vs, v < n) → popcount n (wireVarsMask n vs) ≤ vs.length
  | [], _ => by simp only [wireVarsMask, popcount_zero, List.length_nil, le_rfl]
  | v :: vs, hv => by
      have hpc := popcount_maskUnion_le n (varMask n v) (wireVarsMask n vs)
      have hv1 := popcount_varMask (hv v List.mem_cons_self)
      have ih := popcount_wireVarsMask_le vs (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      simp only [wireVarsMask, List.length_cons, Nat.add_comm vs.length 1]
      exact le_trans hpc (Nat.add_le_add (le_of_eq hv1) ih)

theorem monomialMask_wireVarsMask {n mask : Nat} (hmask : mask < 2 ^ n) :
    ∀ vs : List Nat, (∀ v ∈ vs, v < n) →
      monomialMask n (wireVarsMask n vs) mask = vs.all (lookup (maskToWord n mask))
  | [], _ => monomialMask_zero_local n mask
  | v :: vs, hv => by
      have ih := monomialMask_wireVarsMask hmask vs (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      simp only [wireVarsMask, List.all_cons]
      rw [monomialMask_maskUnion, monomialMask_varMask (hv v List.mem_cons_self) hmask, ih]

def wireToSymTerms (n : Nat) (P : List WireTerm) : List SymTerm :=
  P.map (fun t => { weight := t.weight, mask := wireVarsMask n t.vars })

theorem wireToSymTerms_wf {n D W : Nat} {P : List WireTerm}
    (hWF : WirePolyWF D W P) (hVars : WireVarsIn (· < n) P) :
    (∀ u ∈ wireToSymTerms n P, u.mask < 2 ^ n ∧ popcount n u.mask ≤ D ∧ u.weight ≤ W) ∧
      (wireToSymTerms n P).length = P.length := by
  refine ⟨?_, List.length_map _⟩
  intro u hu
  rw [wireToSymTerms, List.mem_map] at hu
  rcases hu with ⟨t, ht, rfl⟩
  have htw := hWF t ht
  have htv := hVars t ht
  exact ⟨wireVarsMask_lt t.vars, le_trans (popcount_wireVarsMask_le t.vars htv) htw.1, htw.2⟩

theorem evalTermSumMask_wireToSymTerms {n : Nat} {P : List WireTerm}
    (hVars : WireVarsIn (· < n) P) {mask : Nat} (hmask : mask < 2 ^ n) :
    evalTermSumMask n (wireToSymTerms n P) mask = wirePolyEval (maskToWord n mask) P := by
  induction P with
  | nil => rfl
  | cons t ts ih =>
      have ht := hVars t List.mem_cons_self
      have ihts := ih (fun u hu => hVars u (List.mem_cons_of_mem _ hu))
      dsimp only [wireToSymTerms] at ihts ⊢
      simp only [List.map_cons, evalTermSumMask_cons, wirePolyEval_cons,
        ihts, wireTermEval, monomialMask_wireVarsMask hmask t.vars ht]

def wireFilterInputs (n : Nat) (P : List WireTerm) : List WireTerm :=
  P.filter (fun t => t.vars.all (fun v => decide (v < n)))

theorem wireFilterInputs_wf {n D W : Nat} {P : List WireTerm} (h : WirePolyWF D W P) :
    WirePolyWF D W (wireFilterInputs n P) ∧
      (wireFilterInputs n P).length ≤ P.length ∧
      WireVarsIn (· < n) (wireFilterInputs n P) := by
  refine ⟨fun t ht => h t (List.mem_filter.mp ht).1, List.length_filter_le _ _, ?_⟩
  intro t ht v hv
  have hf := (List.mem_filter.mp ht).2
  simp only [List.all_eq_true, decide_eq_true_eq] at hf
  exact hf v hv

theorem wireFilterInputs_eval {n : Nat} {x : List Bool} (hx : x.length = n)
    (P : List WireTerm) : wirePolyEval x (wireFilterInputs n P) = wirePolyEval x P := by
  induction P with
  | nil => rfl
  | cons t ts ih =>
      by_cases hall : t.vars.all (fun v => decide (v < n)) = true
      · simp only [wireFilterInputs, List.filter_cons, hall, ↓reduceIte, wirePolyEval_cons]
        exact congrArg (wireTermEval x t + ·) ih
      · have hnot : t.vars.all (lookup x) = false := by
          cases hb : t.vars.all (lookup x)
          · rfl
          · exfalso
            apply hall
            rw [List.all_eq_true]
            intro v hv
            have hl := (List.all_eq_true.mp hb) v hv
            by_cases hvn : v < n
            · exact decide_eq_true hvn
            · have hfx : lookup x v = false := lookup_ge_length (hx ▸ Nat.le_of_not_lt hvn)
              rw [hfx] at hl
              exact absurd hl Bool.false_ne_true
        dsimp only [wireFilterInputs] at ih ⊢
        simp only [List.filter_cons, hall, Bool.false_eq_true, ↓reduceIte,
          wirePolyEval_cons, wireTermEval, hnot, Nat.zero_add, ih]

def wireShiftDown (n shift : Nat) (P : List WireTerm) : List WireTerm :=
  P.map (fun t => { weight := t.weight, vars := t.vars.map (fun v => if v < n then v else v - shift) })

theorem wireShiftDown_wf {n shift D W : Nat} {P : List WireTerm} (h : WirePolyWF D W P) :
    WirePolyWF D W (wireShiftDown n shift P) ∧ (wireShiftDown n shift P).length = P.length := by
  refine ⟨fun t ht => ?_, List.length_map _⟩
  simp only [wireShiftDown, List.mem_map] at ht
  rcases ht with ⟨a, ha, rfl⟩
  exact ⟨(List.length_map _).symm ▸ (h a ha).1, (h a ha).2⟩

theorem wireShiftDown_eval {n shift : Nat} {x mb prev : List Bool}
    (hx : x.length = n) (hmb : mb.length = shift) {P : List WireTerm}
    (hVars : WireVarsIn (fun v => v < n ∨ n + shift ≤ v) P) :
    wirePolyEval (x ++ prev) (wireShiftDown n shift P) = wirePolyEval (x ++ mb ++ prev) P := by
  induction P with
  | nil => rfl
  | cons t ts ih =>
      have ht := hVars t List.mem_cons_self
      have ih' := ih (fun u hu => hVars u (List.mem_cons_of_mem _ hu))
      dsimp only [wireShiftDown] at ih' ⊢
      simp only [List.map_cons, wirePolyEval_cons, ih']
      congr 1
      unfold wireTermEval
      have hall_aux : ∀ (l : List Nat), (∀ v ∈ l, v < n ∨ n + shift ≤ v) →
          (l.map (fun v => if v < n then v else v - shift)).all (lookup (x ++ prev)) =
            l.all (lookup (x ++ mb ++ prev)) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons v vs ihv =>
            have hv := hl v List.mem_cons_self
            have ihv' := ihv (fun u hu => hl u (List.mem_cons_of_mem _ hu))
            simp only [List.map_cons, List.all_cons, ihv']
            congr 1
            rcases hv with hvn | hvge
            · simp only [hvn, ↓reduceIte]
              rw [lookup_append_left x prev (by omega),
                lookup_append_left (x ++ mb) prev (by rw [List.length_append]; omega),
                lookup_append_left x mb (by omega)]
            · have hnot : ¬ (v < n) := by omega
              simp only [hnot, ↓reduceIte]
              have hv1 : v - shift = x.length + (v - shift - n) := by omega
              have hv2 : v = (x ++ mb).length + (v - shift - n) := by
                rw [List.length_append, hx, hmb]; omega
              conv_lhs => rw [hv1, lookup_append_right x prev]
              conv_rhs => rw [hv2, lookup_append_right (x ++ mb) prev]
      rw [hall_aux t.vars ht]

/-- Polynomial + symmetric decoder pair threaded top-down through `peelLayer`. -/
structure PeelPoly where
  P : List WireTerm
  gate : Nat → Bool

def peelBoolOrModOp (n shift M_A F j : Nat) : LayeredACC0Op → List WireTerm
  | .const b => wireConst (if b then 1 else 0)
  | .input idx => if idx < n then wireVar idx else []
  | .wire s => wireVar (n + shift + s)
  | .neg s => wireNot M_A (wireVar (n + shift + s))
  | .andGate srcs => wireAndList M_A (srcs.map (fun s => wireVar (n + shift + s)))
  | .orGate srcs => wireOrList M_A (srcs.map (fun s => wireVar (n + shift + s)))
  | .modGate _ => wireOrList M_A ((List.range F).map (fun r => wireVar (n + j * F + r)))

def peelLayerStepA (n F : Nat) (ops : List LayeredACC0Op) (st : PeelPoly) : PeelPoly :=
  let M_A := wirePolyWeightSum st.P + 2
  let shift := ops.length * F
  let subA : Nat → List WireTerm := fun v =>
    if v < n then wireVar v
    else if v - n < ops.length then
      peelBoolOrModOp n shift M_A F (v - n) (ops.getD (v - n) (.const false))
    else []
  { P := wireSubst M_A subA st.P
    gate := fun u => st.gate (u % M_A) }

def peelModFactorStep (n shift F : Nat) (ops : List LayeredACC0Op)
    (fs : List (Nat × Nat)) (r : Nat) (st : PeelPoly) : PeelPoly :=
  let pe := fs.getD r (2, 1)
  let K := ceilLog2 (wirePolyWeightSum st.P + 2)
  let t_amp := ceilLog2 K
  let M_r := pe.1 ^ K
  let sub_r : Nat → List WireTerm := fun v =>
    if v < n ∨ n + shift ≤ v then wireVar v
    else if (v - n) % F = r then
      match ops.getD ((v - n) / F) (.const false) with
      | .modGate srcs =>
          wireModPrimePowerAmp pe.1 pe.2 K t_amp (srcs.map (fun s => wireVar (n + shift + s)))
      | _ => []
    else wireVar v
  { P := wireSubst M_r sub_r st.P
    gate := fun u => st.gate (u % M_r) }

def peelModFactors (n shift F : Nat) (ops : List LayeredACC0Op)
    (fs : List (Nat × Nat)) : List Nat → PeelPoly → PeelPoly
  | [], st => st
  | r :: rs, st => peelModFactors n shift F ops fs rs (peelModFactorStep n shift F ops fs r st)

def peelLayer (n m : Nat) (ops : List LayeredACC0Op) (st : PeelPoly) : PeelPoly :=
  let fs := primePowerFactors m
  let F := fs.length
  let shift := ops.length * F
  let stA := peelLayerStepA n F ops st
  let stB := peelModFactors n shift F ops fs (List.range F) stA
  { P := wireShiftDown n shift stB.P
    gate := stB.gate }

def peelLayers (n m : Nat) : List (List LayeredACC0Op) → PeelPoly → PeelPoly
  | [], st => st
  | ops :: rest, st => peelLayers n m rest (peelLayer n m ops st)

theorem peelLayers_append (n m : Nat) (as bs : List (List LayeredACC0Op)) (st : PeelPoly) :
    peelLayers n m (as ++ bs) st = peelLayers n m bs (peelLayers n m as st) := by
  induction as generalizing st with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, peelLayers, ih]

def layerModBits (prev : List Bool) (ops : List LayeredACC0Op) (fs : List (Nat × Nat)) : List Bool :=
  let F := fs.length
  (List.range (ops.length * F)).map (fun q =>
    match ops.getD (q / F) (.const false), fs.getD (q % F) (2, 1) with
    | .modGate srcs, (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0)
    | _, _ => false)

theorem layerModBits_length (prev : List Bool) (ops : List LayeredACC0Op) (fs : List (Nat × Nat)) :
    (layerModBits prev ops fs).length = ops.length * fs.length := by
  dsimp only [layerModBits]; rw [List.length_map, List.length_range]

theorem layerModBits_getD (prev : List Bool) (ops : List LayeredACC0Op) (fs : List (Nat × Nat))
    {j r : Nat} (hj : j < ops.length) (hr : r < fs.length) :
    (layerModBits prev ops fs).getD (j * fs.length + r) false =
      match ops.getD j (.const false), fs.getD r (2, 1) with
      | .modGate srcs, (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0)
      | _, _ => false := by
  have hF : 0 < fs.length := by omega
  have hlt : j * fs.length + r < ops.length * fs.length := by
    calc
      j * fs.length + r < j * fs.length + fs.length := by omega
      _ = (j + 1) * fs.length := by rw [Nat.succ_mul]
      _ ≤ ops.length * fs.length := Nat.mul_le_mul_right fs.length hj
  have hdiv : (j * fs.length + r) / fs.length = j := by
    rw [Nat.mul_comm j fs.length, Nat.mul_add_div hF, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (j * fs.length + r) % fs.length = r := by
    rw [Nat.mul_comm j fs.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  dsimp only [layerModBits]
  rw [list_range_map_getD _ _ false hlt, hdiv, hmod]

theorem mem_primePowerFactors_pow_le {m p e : Nat} (hm : 1 ≤ m)
    (hmem : (p, e) ∈ primePowerFactors m) :
    IsPrimeNat p ∧ 1 ≤ e ∧ p ^ e ≤ m ∧ e ≤ floorLog2 m := by
  have hspec := primePowerFactors_spec m hm
  have hpe := hspec.2.1 (p, e) hmem
  have hprod_pos : ∀ (l : List (Nat × Nat)),
      (∀ pe ∈ l, 1 ≤ pe.1) → 1 ≤ primePowerProd l := by
    intro l hl
    induction l with
    | nil => exact Nat.le_refl 1
    | cons b bs ihb =>
        have hb1 : 1 ≤ b.1 ^ b.2 := Nat.one_le_pow _ _ (hl b List.mem_cons_self)
        have hbs1 := ihb (fun u hu => hl u (List.mem_cons_of_mem _ hu))
        dsimp only [primePowerProd]
        exact Nat.mul_pos hb1 hbs1
  have hprod_le : ∀ (fs : List (Nat × Nat)),
      (∀ pe ∈ fs, 1 ≤ pe.1) → (p, e) ∈ fs → p ^ e ≤ primePowerProd fs := by
    intro fs hpos
    induction fs with
    | nil => intro h; cases h
    | cons a as ih =>
        intro hmem'
        have ha1 : 1 ≤ a.1 ^ a.2 := Nat.one_le_pow _ _ (hpos a List.mem_cons_self)
        have has1 : 1 ≤ primePowerProd as := hprod_pos as (fun u hu => hpos u (List.mem_cons_of_mem _ hu))
        rcases List.mem_cons.mp hmem' with rfl | htail
        · dsimp only [primePowerProd]
          exact Nat.le_mul_of_pos_right _ has1
        · have ih' := ih (fun u hu => hpos u (List.mem_cons_of_mem _ hu)) htail
          dsimp only [primePowerProd]
          exact le_trans ih' (Nat.le_mul_of_pos_left _ ha1)
  have hpow_le : p ^ e ≤ m := by
    rw [← hspec.1]
    exact hprod_le (primePowerFactors m) (fun pe hpe' => by have := (hspec.2.1 pe hpe').1.1; omega) hmem
  have hp2 : 2 ≤ p := hpe.1.1
  have h2pow : 2 ^ e ≤ m := le_trans (Nat.pow_le_pow_left hp2 e) hpow_le
  have he_le : e ≤ floorLog2 m := by
    rw [← floorLog2_pow_two e]
    exact floorLog2_mono h2pow
  exact ⟨hpe.1, hpe.2, hpow_le, he_le⟩

theorem ceilLog2_pos_of_two_le {x : Nat} (hx : 2 ≤ x) : 1 ≤ ceilLog2 x := by
  simp only [ceilLog2, show ¬ (x ≤ 1) by omega, ↓reduceIte]
  omega

private theorem mod_ite_bool (M : Nat) (b : Bool) :
    (if b = true then 1 else 0) % M = if b = true then 1 % M else 0 := by
  cases b
  · exact Nat.zero_mod M
  · rfl

private theorem wireVar_map_wf (k : Nat) (srcs : List Nat) :
    ∀ u ∈ srcs.map (fun s => wireVar (k + s)), WirePolyWF 1 1 u ∧ u.length ≤ 1 := by
  intro u hu
  rw [List.mem_map] at hu
  rcases hu with ⟨s, _, rfl⟩
  exact ⟨(wireVar_wf _).1, le_of_eq (wireVar_wf _).2⟩

theorem peelLayerStepA_eval {n m : Nat} (hm : 1 ≤ m) {x prev : List Bool} (hx : x.length = n)
    (ops : List LayeredACC0Op) (st : PeelPoly) :
    let fs := primePowerFactors m
    let valsA := x ++ layerModBits prev ops fs ++ prev
    let valsNext := x ++ ops.map (LayeredACC0Op.eval m x prev)
    let stA := peelLayerStepA n fs.length ops st
    stA.gate (wirePolyEval valsA stA.P) = st.gate (wirePolyEval valsNext st.P) := by
  intro fs valsA valsNext stA
  let F := fs.length
  let shift := ops.length * F
  let M_A := wirePolyWeightSum st.P + 2
  have hMA2 : 2 ≤ M_A := Nat.le_add_left 2 _
  have hMA1 : 1 ≤ M_A := Nat.le_trans (Nat.le_succ 1) hMA2
  have hmb_len : (layerModBits prev ops fs).length = shift := layerModBits_length prev ops fs
  have hsubA : ∀ v : Nat, WireRepMod M_A
      (if v < n then wireVar v
       else if v - n < ops.length then
         peelBoolOrModOp n shift M_A F (v - n) (ops.getD (v - n) (.const false))
       else []) valsA (lookup valsNext v) := by
    intro v
    if hvn : v < n then
      simp only [hvn, ↓reduceIte]
      have hl : lookup valsA v = lookup x v := by
        simp only [valsA, List.append_assoc]
        exact lookup_append_left x _ (hx ▸ hvn)
      have hr : lookup valsNext v = lookup x v := lookup_append_left x _ (hx ▸ hvn)
      unfold WireRepMod
      rw [wirePolyEval_wireVar, hl, hr]
      exact mod_ite_bool M_A _
    else
      simp only [hvn, ↓reduceIte]
      have hv_next : lookup valsNext v = lookup (ops.map (LayeredACC0Op.eval m x prev)) (v - n) := by
        have hv_eq : v = x.length + (v - n) := by
          rw [hx]; exact (Nat.add_sub_of_le (Nat.le_of_not_lt hvn)).symm
        conv_lhs => rw [hv_eq, lookup_append_right x _]
      if hvop : v - n < ops.length then
        simp only [hvop, ↓reduceIte]
        have hop_eval : lookup (ops.map (LayeredACC0Op.eval m x prev)) (v - n) =
            (ops.getD (v - n) (.const false)).eval m x prev := by
          have hvop_m : v - n < (ops.map (LayeredACC0Op.eval m x prev)).length := by
            rw [List.length_map]; exact hvop
          simp only [lookup, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hvop_m,
            Option.getD_some, List.getElem_map, List.getElem?_eq_getElem hvop]
        rw [hv_next, hop_eval]
        have hprev_wire : ∀ s : Nat,
            WireRepMod M_A (wireVar (n + shift + s)) valsA (lookup prev s) := by
          intro s
          have hlu : lookup valsA (n + shift + s) = lookup prev s := by
            have hidx : n + shift + s = (x ++ layerModBits prev ops fs).length + s := by
              rw [List.length_append, hx, hmb_len]
            dsimp only [valsA]
            rw [hidx, lookup_append_right]
          unfold WireRepMod
          rw [wirePolyEval_wireVar, hlu]
          exact mod_ite_bool M_A _
        cases hop : ops.getD (v - n) (.const false) with
        | const c =>
            simp only [peelBoolOrModOp, LayeredACC0Op.eval, WireRepMod, wirePolyEval_wireConst]
            cases c
            · exact Nat.zero_mod M_A
            · exact Nat.mod_eq_of_lt hMA2
        | input idx =>
            simp only [peelBoolOrModOp, LayeredACC0Op.eval, WireRepMod]
            if hidx : idx < n then
              simp only [hidx, ↓reduceIte, wirePolyEval_wireVar]
              have hlu : lookup valsA idx = lookup x idx := by
                simp only [valsA, List.append_assoc]
                exact lookup_append_left x _ (hx ▸ hidx)
              rw [hlu]
              exact mod_ite_bool M_A _
            else
              have hfx : lookup x idx = false := lookup_ge_length (hx ▸ Nat.le_of_not_lt hidx)
              simp only [hidx, ↓reduceIte, hfx, Bool.false_eq_true, wirePolyEval_nil, Nat.zero_mod]
        | wire s =>
            exact hprev_wire s
        | neg s =>
            exact wireNot_rep hMA1 (hprev_wire s)
        | andGate srcs =>
            have hpairs := wireAndList_rep (M := M_A) (vals := valsA)
              (srcs.map (fun s => (wireVar (n + shift + s), lookup prev s)))
              (fun pr hpr => by
                rw [List.mem_map] at hpr; rcases hpr with ⟨s, _, rfl⟩; exact hprev_wire s)
            simp only [peelBoolOrModOp, LayeredACC0Op.eval, List.map_map, Function.comp_def, List.all_map] at hpairs ⊢
            exact hpairs
        | orGate srcs =>
            have hpairs := wireOrList_rep hMA1 (vals := valsA)
              (srcs.map (fun s => (wireVar (n + shift + s), lookup prev s)))
              (fun pr hpr => by
                rw [List.mem_map] at hpr; rcases hpr with ⟨s, _, rfl⟩; exact hprev_wire s)
            simp only [peelBoolOrModOp, LayeredACC0Op.eval, List.map_map, Function.comp_def, List.any_map] at hpairs ⊢
            exact hpairs
        | modGate srcs =>
            have hpairs : ∀ pr ∈ (List.range F).map (fun r =>
                (wireVar (n + (v - n) * F + r),
                  match fs.getD r (2, 1) with
                  | (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0))),
                WireRepMod M_A pr.1 valsA pr.2 := by
              intro pr hpr
              rw [List.mem_map] at hpr
              rcases hpr with ⟨r, hr_mem, rfl⟩
              have hr_lt : r < fs.length := List.mem_range.mp hr_mem
              have hmb_at : lookup valsA (n + (v - n) * F + r) =
                  match fs.getD r (2, 1) with
                  | (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0) := by
                have hidx : n + (v - n) * F + r = x.length + ((v - n) * F + r) := by
                  rw [hx, Nat.add_assoc]
                have hmb_lt : (v - n) * F + r < (layerModBits prev ops fs).length := by
                  rw [hmb_len]
                  calc
                    (v - n) * F + r < (v - n) * F + F := Nat.add_lt_add_left hr_lt _
                    _ = (v - n + 1) * F := by rw [Nat.succ_mul]
                    _ ≤ ops.length * F := Nat.mul_le_mul_right F hvop
                dsimp only [valsA]
                rw [List.append_assoc, hidx, lookup_append_right x _,
                  lookup_append_left (layerModBits prev ops fs) prev hmb_lt]
                have hget := layerModBits_getD prev ops fs hvop hr_lt
                rw [hop] at hget
                exact hget
              unfold WireRepMod
              rw [wirePolyEval_wireVar, hmb_at]
              cases hbit : (match fs.getD r (2, 1) with
                | (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0)) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hMA2, Nat.zero_mod]
            have hor := wireOrList_rep hMA1 (vals := valsA) _ hpairs
            have hfst : ((List.range F).map (fun r =>
                (wireVar (n + (v - n) * F + r),
                  match fs.getD r (2, 1) with
                  | (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0)))).map Prod.fst =
                (List.range F).map (fun r => wireVar (n + (v - n) * F + r)) := by
              simp only [List.map_map, Function.comp_def]
            have hany : ((List.range F).map (fun r =>
                (wireVar (n + (v - n) * F + r),
                  match fs.getD r (2, 1) with
                  | (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0)))).any Prod.snd =
                (LayeredACC0Op.modGate srcs).eval m x prev := by
              rw [LayeredACC0Op.eval, mod_ne_zero_iff_exists_primePowerFactors hm]
              let f := fun pe : Nat × Nat => decide ((srcs.filter (lookup prev)).length % pe.1 ^ pe.2 ≠ 0)
              have hleft : ((List.range F).map (fun r =>
                  (wireVar (n + (v - n) * F + r),
                    match fs.getD r (2, 1) with
                    | (p, e) => decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0)))).any Prod.snd =
                  (List.range F).any (fun r => f (fs.getD r (2, 1))) := by
                rw [List.any_map]; rfl
              have hright : fs.any f = (List.range F).any (fun r => f (fs.getD r (2, 1))) := by
                have hfs_eq : fs = (List.range F).map (fun r => fs.getD r (2, 1)) := by
                  apply List.ext_getElem
                  · rw [List.length_map, List.length_range]
                  · intro i hi1 _
                    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hi1, Option.getD_some]
                conv_lhs => rw [hfs_eq]
                simp only [List.any_map, Function.comp_def]
              rw [hleft, ← hright]
            rw [hfst, hany] at hor
            exact hor
      else
        simp only [hvop, ↓reduceIte]
        have hfalse : lookup (ops.map (LayeredACC0Op.eval m x prev)) (v - n) = false :=
          lookup_ge_length (by rw [List.length_map]; exact Nat.le_of_not_lt hvop)
        rw [hv_next, hfalse]
        simp only [WireRepMod, wirePolyEval_nil, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
  have hev_subst := wireSubst_eval M_A _ valsA valsNext hsubA st.P
  have hlt_eval : wirePolyEval valsNext st.P < M_A :=
    Nat.lt_of_le_of_lt (wirePolyEval_le_weightSum valsNext st.P) (by omega)
  dsimp only [stA, peelLayerStepA]
  rw [hev_subst, Nat.mod_eq_of_lt hlt_eval]

theorem peelModFactorStep_eval {n m r : Nat} (hm : 1 ≤ m) {x prev : List Bool}
    (hx : x.length = n) (ops : List LayeredACC0Op) (hr : r < (primePowerFactors m).length)
    (st : PeelPoly) :
    let fs := primePowerFactors m
    let valsA := x ++ layerModBits prev ops fs ++ prev
    let st' := peelModFactorStep n (ops.length * fs.length) fs.length ops fs r st
    st'.gate (wirePolyEval valsA st'.P) = st.gate (wirePolyEval valsA st.P) := by
  intro fs valsA st'
  let F := fs.length
  let shift := ops.length * F
  have hmb_len : (layerModBits prev ops fs).length = shift := layerModBits_length prev ops fs
  have hpe_mem : fs.getD r (2, 1) ∈ fs := by
    dsimp only [fs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact List.getElem_mem hr
  have hpe := mem_primePowerFactors_pow_le hm hpe_mem
  set p := (fs.getD r (2, 1)).1
  set e := (fs.getD r (2, 1)).2
  have hp_prime : IsPrimeNat p := hpe.1
  have hp2 : 2 ≤ p := hp_prime.1
  have he1 : 1 ≤ e := hpe.2.1
  let K := ceilLog2 (wirePolyWeightSum st.P + 2)
  let t_amp := ceilLog2 K
  let M_r := p ^ K
  have hK1 : 1 ≤ K := ceilLog2_pos_of_two_le (Nat.le_add_left 2 _)
  have hK_le : K ≤ 2 ^ t_amp := le_two_pow_ceilLog2 K hK1
  have h2K : wirePolyWeightSum st.P + 2 ≤ 2 ^ K := le_two_pow_ceilLog2 _ (Nat.succ_pos _)
  have hMr_ge : wirePolyWeightSum st.P + 2 ≤ M_r :=
    le_trans h2K (Nat.pow_le_pow_left hp2 K)
  have hMr2 : 2 ≤ M_r := le_trans hp2 (Nat.le_self_pow (Nat.ne_of_gt hK1) p)
  have hsub : ∀ v : Nat, WireRepMod M_r
      (if v < n ∨ n + shift ≤ v then wireVar v
       else if (v - n) % F = r then
         match ops.getD ((v - n) / F) (.const false) with
         | .modGate srcs =>
             wireModPrimePowerAmp p e K t_amp (srcs.map (fun s => wireVar (n + shift + s)))
         | _ => []
       else wireVar v) valsA (lookup valsA v) := by
    intro v
    if hout : v < n ∨ n + shift ≤ v then
      simp only [hout, ↓reduceIte, WireRepMod, wirePolyEval_wireVar]
      exact mod_ite_bool M_r _
    else
      simp only [hout, ↓reduceIte]
      have hv_lt : v - n < shift := by clear * - hout; omega
      have hF_pos : 0 < F := lt_of_le_of_lt (Nat.zero_le r) hr
      have hj_lt : (v - n) / F < ops.length :=
        nat_div_lt_of_lt_mul hF_pos (by rw [Nat.mul_comm]; exact hv_lt)
      have hv_eq : (v - n) = ((v - n) / F) * F + (v - n) % F := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod (v - n) F).symm
      if hrem : (v - n) % F = r then
        simp only [hrem, ↓reduceIte]
        have hmb_at : lookup valsA v =
            match ops.getD ((v - n) / F) (.const false), fs.getD r (2, 1) with
            | .modGate srcs, (p', e') => decide ((srcs.filter (lookup prev)).length % p' ^ e' ≠ 0)
            | _, _ => false := by
          have hvidx : v = x.length + (v - n) := by
            rw [hx]; exact (Nat.add_sub_of_le (by clear * - hout; omega)).symm
          have hvmb : v - n < (layerModBits prev ops fs).length := by rw [hmb_len]; exact hv_lt
          dsimp only [valsA]
          conv_lhs =>
            rw [List.append_assoc, hvidx, lookup_append_right x _,
              lookup_append_left (layerModBits prev ops fs) prev hvmb, hv_eq, hrem]
          exact layerModBits_getD prev ops fs hj_lt hr
        cases hop : ops.getD ((v - n) / F) (.const false) with
        | modGate srcs =>
            have hpairs : ∀ pr ∈ srcs.map (fun s => (wireVar (n + shift + s), lookup prev s)),
                WireRepMod p pr.1 valsA pr.2 := by
              intro pr hpr
              rw [List.mem_map] at hpr
              rcases hpr with ⟨s, _, rfl⟩
              have hlu : lookup valsA (n + shift + s) = lookup prev s := by
                have hidx : n + shift + s = (x ++ layerModBits prev ops fs).length + s := by
                  rw [List.length_append, hx, hmb_len]
                dsimp only [valsA]
                rw [hidx, lookup_append_right]
              unfold WireRepMod
              rw [wirePolyEval_wireVar, hlu]
              exact mod_ite_bool p _
            have hamp := wireModPrimePowerAmp_rep hp_prime he1 hK_le _ hpairs
            have hfst : (srcs.map (fun s => (wireVar (n + shift + s), lookup prev s))).map Prod.fst =
                srcs.map (fun s => wireVar (n + shift + s)) := by
              simp only [List.map_map, Function.comp_def]
            have hsum : natSumList (srcs.map (fun s => (wireVar (n + shift + s), lookup prev s)))
                (fun pr => if pr.2 = true then 1 else 0) = (srcs.filter (lookup prev)).length := by
              clear hpairs hamp hfst hop
              induction srcs with
              | nil => rfl
              | cons s ss ihs =>
                  rw [List.map_cons, natSumList_cons, List.filter_cons, ihs]
                  cases lookup prev s
                  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  · simp only [↓reduceIte, List.length_cons, Nat.add_comm]
            rw [hfst, hsum] at hamp
            have hbit : lookup valsA v = decide ((srcs.filter (lookup prev)).length % p ^ e ≠ 0) := by
              rw [hmb_at, hop]
            rw [hbit]
            exact hamp
        | const _ | input _ | wire _ | neg _ | andGate _ | orGate _ =>
            have hfalse : lookup valsA v = false := by rw [hmb_at, hop]
            rw [hfalse]
            simp only [WireRepMod, wirePolyEval_nil, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
      else
        simp only [hrem, ↓reduceIte, WireRepMod, wirePolyEval_wireVar]
        exact mod_ite_bool M_r _
  have hev_subst := wireSubst_eval M_r _ valsA valsA hsub st.P
  have hlt_eval : wirePolyEval valsA st.P < M_r :=
    Nat.lt_of_le_of_lt (wirePolyEval_le_weightSum valsA st.P) (by omega)
  dsimp only [st', peelModFactorStep]
  rw [hev_subst, Nat.mod_eq_of_lt hlt_eval]

theorem wireVarsIn_var {Q : Nat → Prop} {v : Nat} (hv : Q v) : WireVarsIn Q (wireVar v) :=
  fun _ ht u hu => by
    simp only [wireVar, List.mem_singleton] at ht
    subst ht
    simp only [List.mem_singleton] at hu
    subst hu
    exact hv

theorem peelModFactorStep_varsIn {n shift F : Nat} (ops : List LayeredACC0Op)
    (fs : List (Nat × Nat)) (r : Nat) (rs : List Nat) {st : PeelPoly}
    (hVars : WireVarsIn (fun v => v < n ∨ n + shift ≤ v ∨ (v - n) % F ∈ r :: rs) st.P) :
    WireVarsIn (fun v => v < n ∨ n + shift ≤ v ∨ (v - n) % F ∈ rs)
      (peelModFactorStep n shift F ops fs r st).P := by
  dsimp only [peelModFactorStep]
  refine wireVarsIn_subst (Q₂ := fun v => v < n ∨ n + shift ≤ v ∨ (v - n) % F ∈ rs) _ _ ?_ hVars
  intro v hv
  by_cases hout : v < n ∨ n + shift ≤ v
  · simp only [hout, ↓reduceIte]
    exact wireVarsIn_var (hout.elim Or.inl (fun h => Or.inr (Or.inl h)))
  · simp only [hout, ↓reduceIte]
    have hrem_in : (v - n) % F ∈ r :: rs := by
      rcases hv with h | h | h
      · exact absurd (Or.inl h) hout
      · exact absurd (Or.inr h) hout
      · exact h
    by_cases hrem : (v - n) % F = r
    · simp only [hrem, ↓reduceIte]
      cases hop : ops.getD ((v - n) / F) (.const false) with
      | modGate srcs =>
          apply wireVarsIn_modPrimePowerAmp
          intro u hu
          rw [List.mem_map] at hu
          rcases hu with ⟨s, _, rfl⟩
          exact wireVarsIn_var (Or.inr (Or.inl (by omega)))
      | const _ | input _ | wire _ | neg _ | andGate _ | orGate _ =>
          intro t ht; simp at ht
    · simp only [hrem, ↓reduceIte]
      have hrem_rs : (v - n) % F ∈ rs := by
        rcases List.mem_cons.mp hrem_in with heq | hmem
        · exact absurd heq hrem
        · exact hmem
      exact wireVarsIn_var (Or.inr (Or.inr hrem_rs))

theorem peelModFactors_eval_varsIn {n m : Nat} (hm : 1 ≤ m) {x prev : List Bool}
    (hx : x.length = n) (ops : List LayeredACC0Op) :
    ∀ (rs : List Nat) (st : PeelPoly),
      (∀ r ∈ rs, r < (primePowerFactors m).length) →
      WireVarsIn (fun v => v < n ∨ n + ops.length * (primePowerFactors m).length ≤ v ∨
        (v - n) % (primePowerFactors m).length ∈ rs) st.P →
      let fs := primePowerFactors m
      let valsA := x ++ layerModBits prev ops fs ++ prev
      let st' := peelModFactors n (ops.length * fs.length) fs.length ops fs rs st
      st'.gate (wirePolyEval valsA st'.P) = st.gate (wirePolyEval valsA st.P) ∧
        WireVarsIn (fun v => v < n ∨ n + ops.length * fs.length ≤ v) st'.P
  | [], st, _, hVars => ⟨rfl, fun t ht v hv => by
      rcases hVars t ht v hv with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp at h⟩
  | r :: rs, st, hrs, hVars => by
      have hr := hrs r List.mem_cons_self
      have hev1 := peelModFactorStep_eval (prev := prev) hm hx ops hr st
      have hvars1 := peelModFactorStep_varsIn ops (primePowerFactors m) r rs hVars
      have ih := peelModFactors_eval_varsIn (prev := prev) hm hx ops rs
        (peelModFactorStep n (ops.length * (primePowerFactors m).length)
          (primePowerFactors m).length ops (primePowerFactors m) r st)
        (fun q hq => hrs q (List.mem_cons_of_mem _ hq)) hvars1
      dsimp only [peelModFactors]
      exact ⟨by rw [ih.1, hev1], ih.2⟩

theorem peelLayer_eval {n m : Nat} (hm : 1 ≤ m) {x prev : List Bool} (hx : x.length = n)
    (ops : List LayeredACC0Op) (st : PeelPoly) :
    let st' := peelLayer n m ops st
    st'.gate (wirePolyEval (x ++ prev) st'.P) =
      st.gate (wirePolyEval (x ++ ops.map (LayeredACC0Op.eval m x prev)) st.P) := by
  let fs := primePowerFactors m
  let F := fs.length
  let shift := ops.length * F
  let stA := peelLayerStepA n F ops st
  have hevA := peelLayerStepA_eval (prev := prev) hm hx ops st
  have hvarsA : WireVarsIn (fun v => v < n ∨ n + shift ≤ v ∨ (v - n) % F ∈ List.range F) stA.P := by
    intro t _ v _
    by_cases hout : v < n ∨ n + shift ≤ v
    · rcases hout with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
    · have hlt : v - n < ops.length * F := by omega
      have hF : 0 < F := by
        by_contra hF0
        have hF0' : F = 0 := by omega
        rw [hF0', Nat.mul_zero] at hlt
        omega
      exact Or.inr (Or.inr (List.mem_range.mpr (Nat.mod_lt _ hF)))
  have hB := peelModFactors_eval_varsIn (prev := prev) hm hx ops (List.range F) stA
    (fun r hr => List.mem_range.mp hr) hvarsA
  have hmb_len := layerModBits_length prev ops fs
  have hevC := wireShiftDown_eval (prev := prev) (shift := shift) hx hmb_len hB.2
  dsimp only [peelLayer]
  rw [hevC, hB.1, hevA]

theorem peelLayers_reverse_eval {n m : Nat} (hm : 1 ≤ m) {x : List Bool} (hx : x.length = n) :
    ∀ (layers : List (List LayeredACC0Op)) (init : List Bool) (st : PeelPoly),
      (peelLayers n m layers.reverse st).gate
          (wirePolyEval (x ++ init) (peelLayers n m layers.reverse st).P) =
        st.gate (wirePolyEval (x ++ evalLayeredACC0Layers m x layers init) st.P)
  | [], _, _ => rfl
  | ops :: ls, init, st => by
      simp only [List.reverse_cons, peelLayers_append, peelLayers]
      have h1 := peelLayer_eval (prev := init) hm hx ops (peelLayers n m ls.reverse st)
      have ih := peelLayers_reverse_eval hm hx ls (ops.map (LayeredACC0Op.eval m x init)) st
      simpa [evalLayeredACC0Layers] using h1.trans ih

/-! #### Explicit Computable Bounds for Composite `ACC^0[m]` Peeling -/

structure PeelBound where
  deg : Nat
  wt : Nat
  len : Nat

def peelStepABound (b F : Nat) (B : PeelBound) : PeelBound :=
  let bEff := max 1 (max b F)
  { deg := B.deg * bEff
    wt := B.len * B.wt + 1
    len := B.len * (3 ^ bEff + 2) ^ B.deg }

def peelModFactorBound (m eMax S : Nat) (B : PeelBound) : PeelBound :=
  let K := ceilLog2 (B.len * B.wt + 2)
  let t_amp := ceilLog2 K
  let D_s := max 1 (3 ^ t_amp * (m - 1))
  let L_s := max 1 ((((S + 2) ^ m + 2) ^ eMax + 2) ^ (3 ^ t_amp + 1))
  { deg := B.deg * D_s
    wt := m ^ K - 1
    len := B.len * (L_s + 1) ^ B.deg }

def peelLayerBound (m b S : Nat) (B : PeelBound) : PeelBound :=
  let F := (primePowerFactors m).length
  let B_A := peelStepABound b F B
  (List.range F).foldl (fun acc _ => peelModFactorBound m (floorLog2 m) S acc) B_A

def acc0CompositeBound (m b S : Nat) (d : Nat) : PeelBound :=
  Nat.repeat (peelLayerBound m b S) (d + 1) { deg := 1, wt := 1, len := 1 }

theorem peelStepABound_wf {n b F : Nat} (ops : List LayeredACC0Op)
    (hops : ∀ op ∈ ops, layeredBoolFanIn op ≤ b)
    {B : PeelBound} {st : PeelPoly}
    (hWF : WirePolyWF B.deg B.wt st.P) (hlen : st.P.length ≤ B.len) :
    let stA := peelLayerStepA n F ops st
    let BA := peelStepABound b F B
    WirePolyWF BA.deg BA.wt stA.P ∧ stA.P.length ≤ BA.len := by
  intro stA BA
  let bEff := max 1 (max b F)
  let M_A := wirePolyWeightSum st.P + 2
  have hM_A_pos : 0 < M_A := by omega
  have hMA_le : M_A - 1 ≤ B.len * B.wt + 1 := by
    have hs := wirePolyWeightSum_le_len_mul hWF
    have hmw : st.P.length * B.wt ≤ B.len * B.wt := Nat.mul_le_mul_right B.wt hlen
    omega
  let shift := ops.length * F
  have hsub_wf : ∀ v : Nat,
      WirePolyWF bEff (M_A - 1)
        (if v < n then wireVar v
         else if v - n < ops.length then
           peelBoolOrModOp n shift M_A F (v - n) (ops.getD (v - n) (.const false))
         else []) ∧
        (if v < n then wireVar v
         else if v - n < ops.length then
           peelBoolOrModOp n shift M_A F (v - n) (ops.getD (v - n) (.const false))
         else []).length ≤ 3 ^ bEff + 1 := by
    have h1_MA : 1 ≤ M_A - 1 := Nat.le_add_left 1 _
    have h1_bEff : 1 ≤ bEff := Nat.le_max_left 1 _
    have h1_pow3 : 1 ≤ 3 ^ bEff := Nat.one_le_pow _ _ (Nat.succ_pos 2)
    have h2_3pow : 2 ≤ 3 ^ bEff + 1 := Nat.add_le_add_right h1_pow3 1
    have hvar_ok : ∀ w : Nat, WirePolyWF bEff (M_A - 1) (wireVar w) ∧ (wireVar w).length ≤ 3 ^ bEff + 1 :=
      fun w => let hw := wireVar_wf w; ⟨wirePolyWF_mono h1_bEff h1_MA hw.1, hw.2 ▸ Nat.le_trans (Nat.le_succ 1) h2_3pow⟩
    have hnil_ok : WirePolyWF bEff (M_A - 1) [] ∧ ([] : List WireTerm).length ≤ 3 ^ bEff + 1 :=
      ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
    have hF_bEff : F ≤ bEff := le_trans (Nat.le_max_right b F) (Nat.le_max_right 1 _)
    intro v
    by_cases hvn : v < n
    · simp only [hvn, ↓reduceIte]
      exact hvar_ok v
    · simp only [hvn, ↓reduceIte]
      by_cases hvop : v - n < ops.length
      · simp only [hvop, ↓reduceIte]
        have hop_mem : ops.getD (v - n) (.const false) ∈ ops := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvop, Option.getD_some]
          exact List.getElem_mem hvop
        have hbf := hops _ hop_mem
        cases hop : ops.getD (v - n) (.const false) with
        | const c =>
            simp only [peelBoolOrModOp]
            have hc := wireConst_wf (if c then 1 else 0)
            have hc1 : (if c then 1 else 0) ≤ M_A - 1 := by
              cases c
              · exact Nat.zero_le _
              · exact h1_MA
            exact ⟨wirePolyWF_mono (Nat.zero_le _) hc1 hc.1, le_trans hc.2.1 (Nat.le_trans (Nat.le_succ 1) h2_3pow)⟩
        | input idx =>
            simp only [peelBoolOrModOp]
            by_cases hidx : idx < n
            · simp only [hidx, ↓reduceIte]; exact hvar_ok idx
            · simp only [hidx, ↓reduceIte]; exact hnil_ok
        | wire s =>
            simp only [peelBoolOrModOp]
            exact hvar_ok (n + shift + s)
        | neg s =>
            simp only [peelBoolOrModOp]
            have hw := wireVar_wf (n + shift + s)
            have hnot := wireNot_wf hM_A_pos hw.1
            exact ⟨wirePolyWF_mono h1_bEff le_rfl hnot.1, le_trans hnot.2 (hw.2 ▸ h2_3pow)⟩
        | andGate srcs =>
            simp only [peelBoolOrModOp]
            rw [hop] at hbf
            simp only [layeredBoolFanIn] at hbf
            have hand := wireAndList_wf hM_A_pos (srcs.map (fun s => wireVar (n + shift + s))) 1 (wireVar_map_wf (n + shift) srcs)
            rw [List.length_map, Nat.mul_one, show (1 + 1 : Nat) = 2 from rfl] at hand
            have hs_bEff : srcs.length ≤ bEff := le_trans hbf (le_trans (Nat.le_max_left b F) (Nat.le_max_right 1 _))
            have hpow23 : 2 ^ srcs.length ≤ 3 ^ bEff :=
              le_trans (Nat.pow_le_pow_left (Nat.le_succ 2) srcs.length) (Nat.pow_le_pow_right (Nat.succ_pos 2) hs_bEff)
            exact ⟨wirePolyWF_mono hs_bEff le_rfl hand.1,
              le_trans hand.2 (le_trans hpow23 (Nat.le_add_right _ 1))⟩
        | orGate srcs =>
            simp only [peelBoolOrModOp]
            rw [hop] at hbf
            simp only [layeredBoolFanIn] at hbf
            have hor := wireOrList_wf hM_A_pos (srcs.map (fun s => wireVar (n + shift + s))) 1 (wireVar_map_wf (n + shift) srcs)
            rw [List.length_map, Nat.mul_one, show (1 + 2 : Nat) = 3 from rfl] at hor
            have hs_bEff : srcs.length ≤ bEff := le_trans hbf (le_trans (Nat.le_max_left b F) (Nat.le_max_right 1 _))
            have hpow3 : 3 ^ srcs.length ≤ 3 ^ bEff := Nat.pow_le_pow_right (Nat.succ_pos 2) hs_bEff
            exact ⟨wirePolyWF_mono hs_bEff le_rfl hor.1, le_trans hor.2 (Nat.add_le_add_right hpow3 1)⟩
        | modGate _ =>
            simp only [peelBoolOrModOp]
            have hinp : ∀ u ∈ (List.range F).map (fun r => wireVar (n + (v - n) * F + r)),
                WirePolyWF 1 1 u ∧ u.length ≤ 1 := by
              intro u hu
              rw [List.mem_map] at hu
              rcases hu with ⟨r, _, rfl⟩
              exact ⟨(wireVar_wf _).1, le_of_eq (wireVar_wf _).2⟩
            have hor := wireOrList_wf hM_A_pos _ 1 hinp
            rw [List.length_map, List.length_range, Nat.mul_one, show (1 + 2 : Nat) = 3 from rfl] at hor
            have hpow3 : 3 ^ F ≤ 3 ^ bEff := Nat.pow_le_pow_right (Nat.succ_pos 2) hF_bEff
            exact ⟨wirePolyWF_mono hF_bEff le_rfl hor.1, le_trans hor.2 (Nat.add_le_add_right hpow3 1)⟩
      · simp only [hvop, ↓reduceIte]; exact hnil_ok
  have hs := wireSubst_wf hM_A_pos _ hsub_wf hWF
  refine ⟨wirePolyWF_mono le_rfl hMA_le hs.1, ?_⟩
  exact le_trans hs.2 (Nat.mul_le_mul_right _ hlen)

theorem peelModFactorBound_wf {n m r S : Nat} (hm : 1 ≤ m)
    (ops : List LayeredACC0Op) (hops : ∀ op ∈ ops, layeredModFanIn op ≤ S)
    (hr : r < (primePowerFactors m).length)
    {B : PeelBound} {st : PeelPoly}
    (hWF : WirePolyWF B.deg B.wt st.P) (hlen : st.P.length ≤ B.len) :
    let fs := primePowerFactors m
    let st' := peelModFactorStep n (ops.length * fs.length) fs.length ops fs r st
    let B' := peelModFactorBound m (floorLog2 m) S B
    WirePolyWF B'.deg B'.wt st'.P ∧ st'.P.length ≤ B'.len := by
  intro fs st' B'
  let F := fs.length
  let shift := ops.length * F
  have hpe_mem : fs.getD r (2, 1) ∈ fs := by
    dsimp only [fs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact List.getElem_mem hr
  have hpe := mem_primePowerFactors_pow_le hm hpe_mem
  set p := (fs.getD r (2, 1)).1
  set e := (fs.getD r (2, 1)).2
  have hp_prime : IsPrimeNat p := hpe.1
  have hp2 : 2 ≤ p := hp_prime.1
  have he1 : 1 ≤ e := hpe.2.1
  have hpe_le_m : p ^ e ≤ m := hpe.2.2.1
  have he_le_log : e ≤ floorLog2 m := hpe.2.2.2
  have hp_le_m : p ≤ m := le_trans (Nat.le_self_pow (by omega : e ≠ 0) p) hpe_le_m
  let K := ceilLog2 (wirePolyWeightSum st.P + 2)
  let K_B := ceilLog2 (B.len * B.wt + 2)
  have hwsum_le : wirePolyWeightSum st.P ≤ B.len * B.wt :=
    le_trans (wirePolyWeightSum_le_len_mul hWF) (Nat.mul_le_mul_right B.wt hlen)
  have hK_le_KB : K ≤ K_B := ceilLog2_mono (by omega)
  have hK1 : 1 ≤ K := ceilLog2_pos_of_two_le (Nat.le_add_left 2 _)
  have hKB1 : 1 ≤ K_B := Nat.le_trans hK1 hK_le_KB
  let t_amp := ceilLog2 K
  let t_B := ceilLog2 K_B
  have ht_le_tB : t_amp ≤ t_B := ceilLog2_mono hK_le_KB
  let M_r := p ^ K
  have hMr_pos : 0 < M_r := Nat.pow_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp2)
  have hMr_le : M_r ≤ m ^ K_B :=
    le_trans (Nat.pow_le_pow_left hp_le_m K) (Nat.pow_le_pow_right hm hK_le_KB)
  have h2Mr : 2 ≤ M_r := le_trans hp2 (Nat.le_self_pow (Nat.ne_of_gt hK1) p)
  let D_s := max 1 (3 ^ t_B * (m - 1))
  let L_s := max 1 ((((S + 2) ^ m + 2) ^ floorLog2 m + 2) ^ (3 ^ t_B + 1))
  have hsub_wf : ∀ v : Nat,
      WirePolyWF D_s (m ^ K_B - 1)
        (if v < n ∨ n + shift ≤ v then wireVar v
         else if (v - n) % F = r then
           match ops.getD ((v - n) / F) (.const false) with
           | .modGate srcs =>
               wireModPrimePowerAmp p e K t_amp (srcs.map (fun s => wireVar (n + shift + s)))
           | _ => []
         else wireVar v) ∧
        (if v < n ∨ n + shift ≤ v then wireVar v
         else if (v - n) % F = r then
           match ops.getD ((v - n) / F) (.const false) with
           | .modGate srcs =>
               wireModPrimePowerAmp p e K t_amp (srcs.map (fun s => wireVar (n + shift + s)))
           | _ => []
         else wireVar v).length ≤ L_s := by
    have hm2 : 2 ≤ m := le_trans hp2 hp_le_m
    have hmK2 : 2 ≤ m ^ K_B := le_trans hm2 (Nat.le_self_pow (Nat.ne_of_gt hKB1) m)
    have h1_w : 1 ≤ m ^ K_B - 1 := Nat.le_sub_of_add_le hmK2
    have hvar_ok : ∀ w : Nat, WirePolyWF D_s (m ^ K_B - 1) (wireVar w) ∧ (wireVar w).length ≤ L_s :=
      fun w => let hw := wireVar_wf w
        ⟨wirePolyWF_mono (Nat.le_max_left _ _) h1_w hw.1, hw.2 ▸ Nat.le_max_left _ _⟩
    intro v
    by_cases hout : v < n ∨ n + shift ≤ v
    · simp only [hout, ↓reduceIte]; exact hvar_ok v
    · simp only [hout, ↓reduceIte]
      by_cases hrem : (v - n) % F = r
      · simp only [hrem, ↓reduceIte]
        have hv_lt : v - n < ops.length * F := by clear * - hout; omega
        have hF_pos : 0 < F := lt_of_le_of_lt (Nat.zero_le r) hr
        have hj_lt : (v - n) / F < ops.length :=
          nat_div_lt_of_lt_mul hF_pos (by rw [Nat.mul_comm]; exact hv_lt)
        have hop_mem : ops.getD ((v - n) / F) (.const false) ∈ ops := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
          exact List.getElem_mem hj_lt
        have hmf := hops _ hop_mem
        cases hop : ops.getD ((v - n) / F) (.const false) with
        | modGate srcs =>
            rw [hop] at hmf
            simp only [layeredModFanIn] at hmf
            have hamp := wireModPrimePowerAmp_wf (K := K) (t_amp := t_amp) hp_prime he1 _ (wireVar_map_wf (n + shift) srcs)
            rw [List.length_map, Nat.mul_one, Nat.mul_one] at hamp
            have hdeg_le : 3 ^ t_amp * (p ^ e - 1) ≤ D_s :=
              le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos 2) ht_le_tB) (Nat.sub_le_sub_right hpe_le_m 1))
                (Nat.le_max_right _ _)
            have hwt_le : M_r - 1 ≤ m ^ K_B - 1 := Nat.sub_le_sub_right hMr_le 1
            have hbase1 : (srcs.length + 2) ^ (p ^ e) ≤ (S + 2) ^ m :=
              le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hmf 2) (p ^ e))
                (Nat.pow_le_pow_right (Nat.succ_pos _) hpe_le_m)
            have hbase2 : ((srcs.length + 2) ^ (p ^ e) + 2) ^ e ≤ ((S + 2) ^ m + 2) ^ floorLog2 m :=
              le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hbase1 2) e)
                (Nat.pow_le_pow_right (Nat.succ_pos _) he_le_log)
            have hlen_le : (((srcs.length + 2) ^ (p ^ e) + 2) ^ e + 2) ^ (3 ^ t_amp + 1) ≤ L_s :=
              le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hbase2 2) (3 ^ t_amp + 1))
                (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _)
                    (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos 2) ht_le_tB) 1))
                  (Nat.le_max_right _ _))
            exact ⟨wirePolyWF_mono hdeg_le hwt_le hamp.1, le_trans hamp.2 hlen_le⟩
        | const _ | input _ | wire _ | neg _ | andGate _ | orGate _ =>
            exact ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
      · simp only [hrem, ↓reduceIte]; exact hvar_ok v
  have hs := wireSubst_wf hMr_pos _ hsub_wf hWF
  exact ⟨wirePolyWF_mono le_rfl (Nat.sub_le_sub_right hMr_le 1) hs.1,
    le_trans hs.2 (Nat.mul_le_mul_right _ hlen)⟩

theorem peelLayerBound_wf {n m b S : Nat} (hm : 1 ≤ m) (ops : List LayeredACC0Op)
    (hops : ∀ op ∈ ops, layeredBoolFanIn op ≤ b ∧ layeredModFanIn op ≤ S)
    {B : PeelBound} {st : PeelPoly}
    (hWF : WirePolyWF B.deg B.wt st.P) (hlen : st.P.length ≤ B.len) :
    let st' := peelLayer n m ops st
    let B' := peelLayerBound m b S B
    WirePolyWF B'.deg B'.wt st'.P ∧ st'.P.length ≤ B'.len := by
  let fs := primePowerFactors m
  let F := fs.length
  have hA := peelStepABound_wf (n := n) (F := F) ops (fun op hop => (hops op hop).1) hWF hlen
  have hloop : ∀ (rs : List Nat) (st0 : PeelPoly) (B0 : PeelBound),
      (∀ r ∈ rs, r < F) →
      WirePolyWF B0.deg B0.wt st0.P → st0.P.length ≤ B0.len →
      let st1 := peelModFactors n (ops.length * F) F ops fs rs st0
      let B1 := rs.foldl (fun acc _ => peelModFactorBound m (floorLog2 m) S acc) B0
      WirePolyWF B1.deg B1.wt st1.P ∧ st1.P.length ≤ B1.len := by
    intro rs
    induction rs with
    | nil =>
        intro st0 B0 _ h0 l0
        exact ⟨h0, l0⟩
    | cons r rs ih =>
        intro st0 B0 hrs h0 l0
        have hr := peelModFactorBound_wf (n := n) (ops := ops) hm
          (fun op hop => (hops op hop).2) (hrs r List.mem_cons_self) h0 l0
        exact ih _ _ (fun q hq => hrs q (List.mem_cons_of_mem _ hq)) hr.1 hr.2
  have hB := hloop (List.range F) _ _ (fun r hr => List.mem_range.mp hr) hA.1 hA.2
  have hC := wireShiftDown_wf (n := n) (shift := ops.length * F) hB.1
  refine ⟨hC.1, ?_⟩
  dsimp only [peelLayer]
  rw [hC.2]
  exact hB.2

/-- Compile an arbitrary multi-layer `ACC^0[m]` circuit (`m ≥ 1`, prime-power or composite)
via Beigel-Tarui / Toda layer peeling into an equivalent `SymPlusCircuit C.varCount`. -/
def compileACC0Composite (m : Nat) (C : ACC0Circuit m) : SymPlusCircuit C.varCount :=
  let Lc := acc0ToLayered C
  let b := acc0MaxBoolFanIn C.gates
  let S := acc0MaxModFanIn C.gates
  let d := acc0Depth C.gates
  let B := acc0CompositeBound m b S d
  let st0 : PeelPoly :=
    { P := wireVar (C.varCount + C.output)
      gate := fun v => decide (v ≠ 0) }
  let stEnd := peelLayers C.varCount m Lc.layers.reverse st0
  let wireFinal := wireFilterInputs C.varCount stEnd.P
  let symTerms := wireToSymTerms C.varCount wireFinal
  { symGate := stEnd.gate
    terms := symTerms.filter (fun u =>
      decide (u.mask < 2 ^ C.varCount ∧ popcount C.varCount u.mask ≤ B.deg ∧ u.weight ≤ B.wt))
    deg := B.deg
    weightBound := B.wt
    terms_wf := fun u hu => by
      simp only [List.mem_filter, decide_eq_true_eq] at hu
      exact hu.2 }

/-- **Node `E10a` (Beigel-Tarui / Toda Multi-Layer `ACC^0[m]` → `SYM⁺` Compilation Soundness)**:
For every modulus `m ≥ 1` (prime-power or composite) and every multi-layer `ACC0Circuit m`,
`compileACC0Composite m C` produces a `SymPlusCircuit C.varCount` computing `C.eval` identically
on all inputs `maskToWord C.varCount mask` (`mask < 2 ^ C.varCount`), with explicit computable bounds
on degree, weight, and term count in terms of `(m, acc0MaxBoolFanIn, acc0MaxModFanIn, acc0Depth)`. -/
theorem acc0_to_symPlus_sound {m : Nat} (hm : 1 ≤ m) (C : ACC0Circuit m) :
    let b := acc0MaxBoolFanIn C.gates
    let S := acc0MaxModFanIn C.gates
    let d := acc0Depth C.gates
    let B := acc0CompositeBound m b S d
    let Csym := compileACC0Composite m C
    Csym.deg = B.deg ∧
      Csym.weightBound = B.wt ∧
      Csym.terms.length ≤ B.len ∧
      (∀ mask < 2 ^ C.varCount, Csym.evalMask mask = C.eval (maskToWord C.varCount mask)) := by
  intro b S d B Csym
  let Lc := acc0ToLayered C
  let st0 : PeelPoly :=
    { P := wireVar (C.varCount + C.output)
      gate := fun v => decide (v ≠ 0) }
  have hwf0 : WirePolyWF 1 1 st0.P ∧ st0.P.length ≤ 1 :=
    ⟨(wireVar_wf _).1, le_of_eq (wireVar_wf _).2⟩
  have hfan := acc0ToLayered_fanIn_le C
  have hlayers_wf : ∀ (ls : List (List LayeredACC0Op)) (k : Nat) (st : PeelPoly),
      (∀ ops ∈ ls, ∀ op ∈ ops, layeredBoolFanIn op ≤ b ∧ layeredModFanIn op ≤ S) →
      WirePolyWF (Nat.repeat (peelLayerBound m b S) k { deg := 1, wt := 1, len := 1 }).deg
          (Nat.repeat (peelLayerBound m b S) k { deg := 1, wt := 1, len := 1 }).wt st.P →
      st.P.length ≤ (Nat.repeat (peelLayerBound m b S) k { deg := 1, wt := 1, len := 1 }).len →
      WirePolyWF (Nat.repeat (peelLayerBound m b S) (ls.length + k) { deg := 1, wt := 1, len := 1 }).deg
          (Nat.repeat (peelLayerBound m b S) (ls.length + k) { deg := 1, wt := 1, len := 1 }).wt
          (peelLayers C.varCount m ls st).P ∧
        (peelLayers C.varCount m ls st).P.length ≤
          (Nat.repeat (peelLayerBound m b S) (ls.length + k) { deg := 1, wt := 1, len := 1 }).len := by
    intro ls
    induction ls with
    | nil =>
        intro k st _ hwf hlen
        simpa [peelLayers] using ⟨hwf, hlen⟩
    | cons ops rest ih =>
        intro k st hls hwf hlen
        have hstep := peelLayerBound_wf (n := C.varCount) hm ops
          (hls ops List.mem_cons_self) hwf hlen
        have hrec := ih (k + 1) (peelLayer C.varCount m ops st)
          (fun l hl => hls l (List.mem_cons_of_mem _ hl)) hstep.1 hstep.2
        have heq_len : rest.length + (k + 1) = (ops :: rest).length + k := by
          simp only [List.length_cons]; omega
        rw [heq_len] at hrec
        exact hrec
  have hrev_mem : ∀ ops ∈ Lc.layers.reverse, ∀ op ∈ ops,
      layeredBoolFanIn op ≤ b ∧ layeredModFanIn op ≤ S := by
    intro ops hops
    exact hfan ops (List.mem_reverse.mp hops)
  have hfin := hlayers_wf Lc.layers.reverse 0 st0 hrev_mem hwf0.1 hwf0.2
  have hB_eq : Nat.repeat (peelLayerBound m b S) (Lc.layers.reverse.length + 0)
      { deg := 1, wt := 1, len := 1 } = B := by
    rw [Nat.add_zero, List.length_reverse]
    have hlen_L : Lc.layers.length = d + 1 := acc0ToLayered_layers_length C
    rw [hlen_L]
    rfl
  rw [hB_eq] at hfin
  have hfilt := wireFilterInputs_wf (n := C.varCount) hfin.1
  have hsym := wireToSymTerms_wf hfilt.1 hfilt.2.2
  have hself :
      (wireToSymTerms C.varCount (wireFilterInputs C.varCount
        (peelLayers C.varCount m Lc.layers.reverse st0).P)).filter
        (fun u => decide (u.mask < 2 ^ C.varCount ∧ popcount C.varCount u.mask ≤ B.deg ∧
          u.weight ≤ B.wt)) =
      wireToSymTerms C.varCount (wireFilterInputs C.varCount
        (peelLayers C.varCount m Lc.layers.reverse st0).P) := by
    apply list_filter_eq_self_of_forall
    intro u hu
    exact decide_eq_true (hsym.1 u hu)
  refine ⟨rfl, rfl, ?_, ?_⟩
  · dsimp only [Csym, compileACC0Composite]
    rw [hself, hsym.2]
    exact le_trans hfilt.2.1 hfin.2
  · intro mask hmask
    let x := maskToWord C.varCount mask
    have hx : x.length = C.varCount := maskToWord_length C.varCount mask
    dsimp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask, Csym, compileACC0Composite]
    rw [hself, evalTermSumMask_wireToSymTerms hfilt.2.2 hmask, wireFilterInputs_eval hx]
    have hpeel := peelLayers_reverse_eval hm hx Lc.layers [] st0
    have hev_top :
        st0.gate (wirePolyEval (x ++ evalLayeredACC0Layers m x Lc.layers []) st0.P) = Lc.eval x := by
      dsimp only [st0, LayeredACC0Circuit.eval]
      rw [wirePolyEval_wireVar, show C.varCount + C.output = x.length + C.output from by rw [hx],
        lookup_append_right x _]
      have hout_eq : Lc.output = C.output := rfl
      rw [hout_eq]
      by_cases hb : lookup (evalLayeredACC0Layers m x Lc.layers []) C.output = true
      · simp [hb]
      · simp [hb]
    rw [List.append_nil] at hpeel
    rw [hpeel, hev_top]
    exact acc0ToLayered_eval C x

/-! ## Section 3 (`E10a` Part 2): Full Williams `NEXP ⊄ ACC^0[p^e]` Pipeline & `O(1)`-Advice Extension -/

/-! ### 3.1 Constructive Polylogarithmic-vs-Exponential Domination (`[propext, Quot.sound]`) -/

theorem lt_two_pow_nat : ∀ k : Nat, k < 2 ^ k
  | 0 => by decide
  | k + 1 => by
      have ih := lt_two_pow_nat k
      rw [Nat.pow_succ]
      omega

theorem sq_add_two_le_two_pow : ∀ r : Nat, 10 ≤ r → (r + 2) * (r + 2) ≤ 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hstep : (k + 1 + 2) * (k + 1 + 2) = (k + 2) * (k + 2) + (2 * k + 5) := by
        simp only [Nat.add_mul, Nat.mul_add]; clear * -; omega
      have h5 : 2 * k + 5 ≤ (k + 2) * (k + 2) := by
        have hk2 : 10 * k ≤ k * k := Nat.mul_le_mul_right k hk
        have hexp : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
          simp only [Nat.add_mul, Nat.mul_add]; clear * -; omega
        clear * - hk hk2 hexp; omega
      rw [hstep, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add ih (le_trans h5 ih)

theorem poly_lt_two_pow (C E : Nat) :
    ∃ m₀ : Nat, ∀ m ≥ m₀, C * (m + 2) ^ E < 2 ^ m := by
  if hE : E = 0 then
    subst hE
    refine ⟨C + 1, fun m hm => ?_⟩
    have hlt := lt_two_pow_nat m
    simp only [Nat.pow_zero, Nat.mul_one]
    omega
  else
    have hE1 : 1 ≤ E := Nat.pos_of_ne_zero hE
    let r₀ := max 10 (2 * E + 2)
    let m₀ := max (2 * (C + 1)) (2 * E * r₀)
    refine ⟨m₀, fun m hm => ?_⟩
    have hm_c : 2 * (C + 1) ≤ m := le_trans (Nat.le_max_left _ _) hm
    have hm_r : 2 * E * r₀ ≤ m := le_trans (Nat.le_max_right _ _) hm
    let r := m / (2 * E)
    have h2E_pos : 0 < 2 * E := by clear * - hE1; omega
    have hr0_le : r₀ ≤ r := (Nat.le_div_iff_mul_le h2E_pos).mpr (by rw [Nat.mul_comm]; exact hm_r)
    have h10_le : 10 ≤ r := le_trans (Nat.le_max_left _ _) hr0_le
    have h2E_le : 2 * E + 2 ≤ r + 2 :=
      le_trans (Nat.le_max_right 10 (2 * E + 2)) (le_trans hr0_le (Nat.le_add_right r 2))
    have hmul_le : (2 * E + 2) * (r + 2) ≤ 2 ^ r :=
      le_trans (Nat.mul_le_mul_right (r + 2) h2E_le) (sq_add_two_le_two_pow r h10_le)
    have hdiv_mod : 2 * E * r + m % (2 * E) = m := Nat.div_add_mod m (2 * E)
    have hmod_lt := Nat.mod_lt m h2E_pos
    have hr_mul : 2 * E * r ≤ m := by clear * - hdiv_mod; omega
    have hm2_le : m + 2 ≤ (2 * E + 2) * (r + 2) := by
      have hexp : (2 * E + 2) * (r + 2) = 2 * E * r + 4 * E + 2 * r + 4 := by
        simp only [Nat.add_mul, Nat.mul_add]; clear * -; omega
      clear * - hdiv_mod hmod_lt hexp; omega
    have hpow_le : (m + 2) ^ E ≤ 2 ^ (m / 2) := by
      have h1 : (m + 2) ^ E ≤ ((2 * E + 2) * (r + 2)) ^ E := Nat.pow_le_pow_left hm2_le E
      have h2 : ((2 * E + 2) * (r + 2)) ^ E ≤ (2 ^ r) ^ E := Nat.pow_le_pow_left hmul_le E
      have h3 : (2 ^ r) ^ E = 2 ^ (r * E) := (Nat.pow_mul 2 r E).symm
      have h2rE : r * E * 2 ≤ m := by
        calc
          r * E * 2 = 2 * E * r := by
              simp only [Nat.mul_assoc]
              rw [Nat.mul_comm r (E * 2), Nat.mul_comm E 2, Nat.mul_assoc]
          _ ≤ m := hr_mul
      have hrE_le : r * E ≤ m / 2 := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr h2rE
      exact le_trans h1 (le_trans h2 (h3 ▸ Nat.pow_le_pow_right Nat.zero_lt_two hrE_le))
    have hC_lt : C < 2 ^ (m / 2) := by
      have h2m := Nat.div_add_mod m 2
      have h2mod := Nat.mod_lt m Nat.zero_lt_two
      have hc1 : C < m / 2 := by clear * - hm_c h2m h2mod; omega
      exact lt_of_lt_of_le hc1 (le_of_lt (lt_two_pow_nat (m / 2)))
    have hmul_lt : C * (m + 2) ^ E < 2 ^ (m / 2) * 2 ^ (m / 2) :=
      Nat.mul_lt_mul_of_lt_of_le hC_lt hpow_le (Nat.one_le_pow _ _ Nat.zero_lt_two)
    have hsum_le : 2 ^ (m / 2) * 2 ^ (m / 2) ≤ 2 ^ m := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by clear * -; omega)
    exact lt_of_lt_of_le hmul_lt hsum_le

theorem polylog_lt_div (C E d_div : Nat) (hd : 1 ≤ d_div) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * (floorLog2 (n + 2) + 2) ^ E ≤ n / d_div := by
  rcases poly_lt_two_pow (4 * d_div * (C + 1)) E with ⟨m₀, hm₀⟩
  let m₁ := max 4 m₀
  refine ⟨2 ^ (m₁ + 2), fun n hn => ?_⟩
  let m := floorLog2 (n + 2)
  have hlt_succ := lt_two_pow_floorLog2_succ (n + 2) (Nat.succ_pos _)
  have hm_lt : m₁ + 2 < m + 1 := by
    by_contra hge
    have h1 : m + 1 ≤ m₁ + 2 := by clear * - hge; omega
    have h2 : 2 ^ (m + 1) ≤ 2 ^ (m₁ + 2) := Nat.pow_le_pow_right Nat.zero_lt_two h1
    dsimp only [m] at h2
    clear * - hn hlt_succ h2; omega
  have hm_ge : m₀ ≤ m := by dsimp only [m₁] at hm_lt; clear * - hm_lt; omega
  have h4_le : 4 ≤ m := by dsimp only [m₁] at hm_lt; clear * - hm_lt; omega
  have hpoly := hm₀ m hm_ge
  have h2m_le : 2 ^ m ≤ n + 2 := two_pow_floorLog2_le (n + 2) (Nat.succ_pos _)
  have h16_le : 16 ≤ 2 ^ m := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right Nat.zero_lt_two h4_le)
  have hpow_pos : 1 ≤ (m + 2) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hmul_le : d_div * (C * (m + 2) ^ E) ≤ n := by
    have hcalc : 4 * (d_div * ((C + 1) * (m + 2) ^ E)) ≤ n + 1 := by
      have heq : 4 * (d_div * ((C + 1) * (m + 2) ^ E)) = 4 * d_div * (C + 1) * (m + 2) ^ E := by
        simp only [Nat.mul_assoc]
      clear * - hpoly h2m_le h16_le heq; omega
    have hle2 : d_div * (C * (m + 2) ^ E) + 1 ≤ d_div * ((C + 1) * (m + 2) ^ E) := by
      have heq : d_div * ((C + 1) * (m + 2) ^ E) =
          d_div * (C * (m + 2) ^ E) + d_div * (m + 2) ^ E := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      have hd1 : 1 ≤ d_div * (m + 2) ^ E := Nat.mul_pos hd hpow_pos
      clear * - heq hd1; omega
    clear * - hcalc hle2; omega
  exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hmul_le)

theorem pow_polylog_lt_two_pow_half (C_poly K_poly A E : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      C_poly * (n + 2) ^ K_poly * 2 ^ (A * (floorLog2 (n + 2) + 2) ^ E) < 2 ^ (n / 2) := by
  let A_tot := C_poly + K_poly + A + 1
  let E_tot := E + 1
  rcases polylog_lt_div (A_tot + 1) E_tot 2 (Nat.le_succ 1) with ⟨n₀, hn₀⟩
  refine ⟨max 4 n₀, fun n hn => ?_⟩
  have hdiv := hn₀ n (le_trans (Nat.le_max_right _ _) hn)
  have hn_lt : n + 2 < 2 ^ (floorLog2 (n + 2) + 1) := lt_two_pow_floorLog2_succ (n + 2) (Nat.succ_pos _)
  have hlog_ge : 1 ≤ floorLog2 (n + 2) + 2 := Nat.succ_pos _
  have hC_le : C_poly ≤ 2 ^ C_poly := le_of_lt (lt_two_pow_nat C_poly)
  have hK_le : (n + 2) ^ K_poly ≤ 2 ^ (K_poly * (floorLog2 (n + 2) + 2)) := by
    have hbase : n + 2 ≤ 2 ^ (floorLog2 (n + 2) + 2) :=
      le_trans (le_of_lt hn_lt) (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ _))
    have hpow := Nat.pow_le_pow_left hbase K_poly
    rw [← Nat.pow_mul, Nat.mul_comm (floorLog2 (n + 2) + 2) K_poly] at hpow
    exact hpow
  have h_pow_E : (floorLog2 (n + 2) + 2) ^ E ≤ (floorLog2 (n + 2) + 2) ^ E_tot :=
    Nat.pow_le_pow_right hlog_ge (Nat.le_succ E)
  have h_pow_1 : floorLog2 (n + 2) + 2 ≤ (floorLog2 (n + 2) + 2) ^ E_tot := by
    have h := Nat.pow_le_pow_right hlog_ge (Nat.succ_pos E : 1 ≤ E_tot)
    rw [Nat.pow_one] at h; exact h
  have h_exp_sum : C_poly + K_poly * (floorLog2 (n + 2) + 2) + A * (floorLog2 (n + 2) + 2) ^ E <
      (A_tot + 1) * (floorLog2 (n + 2) + 2) ^ E_tot := by
    have h1 : C_poly ≤ C_poly * (floorLog2 (n + 2) + 2) ^ E_tot :=
      Nat.le_mul_of_pos_right C_poly (Nat.one_le_pow _ _ hlog_ge)
    have h2 : K_poly * (floorLog2 (n + 2) + 2) ≤ K_poly * (floorLog2 (n + 2) + 2) ^ E_tot :=
      Nat.mul_le_mul_left K_poly h_pow_1
    have h3 : A * (floorLog2 (n + 2) + 2) ^ E ≤ A * (floorLog2 (n + 2) + 2) ^ E_tot :=
      Nat.mul_le_mul_left A h_pow_E
    have h4 : 1 ≤ (floorLog2 (n + 2) + 2) ^ E_tot := Nat.one_le_pow E_tot _ hlog_ge
    have hsum_eq : (A_tot + 1) * (floorLog2 (n + 2) + 2) ^ E_tot =
        C_poly * (floorLog2 (n + 2) + 2) ^ E_tot + K_poly * (floorLog2 (n + 2) + 2) ^ E_tot +
          A * (floorLog2 (n + 2) + 2) ^ E_tot + 2 * (floorLog2 (n + 2) + 2) ^ E_tot := by
      simp only [A_tot, Nat.add_mul, Nat.one_mul]; clear * -; omega
    clear * - h1 h2 h3 h4 hsum_eq; omega
  have hprod : C_poly * (n + 2) ^ K_poly * 2 ^ (A * (floorLog2 (n + 2) + 2) ^ E) ≤
      2 ^ (C_poly + K_poly * (floorLog2 (n + 2) + 2) + A * (floorLog2 (n + 2) + 2) ^ E) := by
    have hmul1 := Nat.mul_le_mul hC_le hK_le
    rw [← Nat.pow_add] at hmul1
    have hmul2 := Nat.mul_le_mul_right (2 ^ (A * (floorLog2 (n + 2) + 2) ^ E)) hmul1
    rwa [← Nat.pow_add] at hmul2
  exact lt_of_le_of_lt hprod
    (nat_pow_lt_pow_right Nat.one_lt_two (lt_of_lt_of_le h_exp_sum hdiv))

/-! ### 3.2 `acc0LenBound` Quasipolynomial Upper Bound & `AdmitsSymPlusBatchSAT` Closure -/

theorem acc0LenStep_pow_le {S b m e t_amp L : Nat} (_hm : 1 ≤ m) (_he : 1 ≤ e) (hb : 1 ≤ b) (hL : 1 ≤ L) :
    acc0LenStep S b m e t_amp L ≤
      ((S + 4) * L) ^ (((m + 1) * e + 1) * (3 ^ t_amp + 1) + b + 2) := by
  let B := S + 4
  let M := B * L
  have hB4 : 4 ≤ B := Nat.le_add_left 4 S
  have hM4 : 4 ≤ M := le_trans hB4 (Nat.le_mul_of_pos_right B hL)
  have hM2 : 2 ≤ M := le_trans (Nat.le_add_left 2 2) hM4
  have hadd2 : ∀ k : Nat, M ^ k + 2 ≤ M ^ (k + 1) := by
    intro k
    cases k with
    | zero =>
        rw [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
        exact Nat.le_trans (Nat.le_succ 3) hM4
    | succ k' =>
        have h2pow : 2 ≤ M ^ (k' + 1) := le_trans hM2 (Nat.le_self_pow (Nat.succ_ne_zero k') M)
        have h1 : M ^ (k' + 1) + 2 ≤ 2 * M ^ (k' + 1) := (Nat.two_mul _).symm ▸ Nat.add_le_add_left h2pow _
        have h2 : 2 * M ^ (k' + 1) ≤ M * M ^ (k' + 1) := Nat.mul_le_mul_right _ hM2
        conv_rhs => rw [Nat.pow_succ']
        exact le_trans h1 h2
  have hSL : S * L + 2 ≤ M := by
    have h1 : S * L + 2 ≤ (S + 2) * L := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hL) _
    exact le_trans h1 (Nat.mul_le_mul_right L (Nat.add_le_add_left (Nat.le_add_left 2 2) S))
  have h1 : (S * L + 2) ^ m + 2 ≤ M ^ (m + 1) :=
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left hSL m) 2) (hadd2 m)
  have h2 : ((S * L + 2) ^ m + 2) ^ e + 2 ≤ M ^ ((m + 1) * e + 1) := by
    have hp := Nat.pow_le_pow_left h1 e
    rw [← Nat.pow_mul] at hp
    exact le_trans (Nat.add_le_add_right hp 2) (hadd2 ((m + 1) * e))
  have h3 : (((S * L + 2) ^ m + 2) ^ e + 2) ^ (3 ^ t_amp + 1) ≤
      M ^ (((m + 1) * e + 1) * (3 ^ t_amp + 1)) := by
    have hp := Nat.pow_le_pow_left h2 (3 ^ t_amp + 1)
    rwa [← Nat.pow_mul] at hp
  have hL2 : L + 2 ≤ M :=
    calc L + 2 ≤ L + 2 * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hL) L
    _ = 1 * L + 2 * L := by rw [Nat.one_mul]
    _ = 3 * L := (Nat.add_mul 1 2 L).symm
    _ ≤ M := Nat.mul_le_mul_right L (Nat.le_trans (Nat.le_succ 3) hB4)
  have hb_term : (L + 2) ^ b + L + 1 ≤ M ^ (b + 1) := by
    have hpowb := Nat.pow_le_pow_left hL2 b
    have hL1_le : L + 1 ≤ M := by
      have h2L : 2 * L ≤ M := Nat.mul_le_mul_right L (Nat.le_trans (Nat.le_add_left 2 2) hB4)
      clear * - hL h2L; omega
    have hM_le_Mb : M ≤ M ^ b := Nat.le_self_pow (Nat.ne_of_gt hb) M
    have h1 : (L + 2) ^ b + L + 1 ≤ 2 * M ^ b := by clear * - hpowb hL1_le hM_le_Mb; omega
    have h2 : 2 * M ^ b ≤ M * M ^ b := Nat.mul_le_mul_right _ hM2
    rw [Nat.pow_succ']
    exact le_trans h1 h2
  let E := ((m + 1) * e + 1) * (3 ^ t_amp + 1) + b + 1
  have hM1 : 1 ≤ M := Nat.le_trans (Nat.le_succ 1) hM2
  have hstep1 : (((S * L + 2) ^ m + 2) ^ e + 2) ^ (3 ^ t_amp + 1) ≤ M ^ E :=
    le_trans h3 (Nat.pow_le_pow_right hM1 (Nat.le_trans (Nat.le_add_right _ b) (Nat.le_add_right _ 1)))
  have hstep2 : (L + 2) ^ b + L + 1 ≤ M ^ E :=
    le_trans hb_term (Nat.pow_le_pow_right hM1 (Nat.le_add_left (b + 1) _))
  have hsum : acc0LenStep S b m e t_amp L ≤ 2 * M ^ E := by
    dsimp only [acc0LenStep]
    clear * - hstep1 hstep2; omega
  rw [show ((m + 1) * e + 1) * (3 ^ t_amp + 1) + b + 2 = E + 1 from rfl, Nat.pow_succ']
  exact le_trans hsum (Nat.mul_le_mul_right _ hM2)

theorem acc0LenBound_pow_le (S b m e t_amp d : Nat) (hm : 1 ≤ m) (he : 1 ≤ e) (hb : 1 ≤ b) :
    let Q := ((m + 1) * e + 1) * (3 ^ t_amp + 1) + b + 2
    acc0LenBound S b m e t_amp d ≤ (S + 4) ^ ((2 * Q) ^ d) := by
  intro Q
  have hQ1 : 1 ≤ Q := by omega
  induction d with
  | zero =>
      simp only [acc0LenBound, Nat.pow_zero, Nat.pow_one]
      omega
  | succ d' ih =>
      have hpos : 1 ≤ acc0LenBound S b m e t_amp d' := acc0LenBound_pos S b m e t_amp d'
      have hstep := acc0LenStep_pow_le (S := S) (b := b) (m := m) (e := e) (t_amp := t_amp) hm he hb hpos
      have h1 : ((S + 4) * acc0LenBound S b m e t_amp d') ^ Q ≤
          ((S + 4) * (S + 4) ^ ((2 * Q) ^ d')) ^ Q :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left (S + 4) ih) Q
      have h2 : (S + 4) * (S + 4) ^ ((2 * Q) ^ d') = (S + 4) ^ ((2 * Q) ^ d' + 1) := by
        rw [Nat.pow_succ']
      rw [h2, ← Nat.pow_mul] at h1
      have hpow_pos : 1 ≤ (2 * Q) ^ d' := Nat.one_le_pow _ _ (by omega)
      have hexp : ((2 * Q) ^ d' + 1) * Q ≤ (2 * Q) ^ (d' + 1) := by
        calc
          ((2 * Q) ^ d' + 1) * Q ≤ (2 * (2 * Q) ^ d') * Q :=
            Nat.mul_le_mul_right Q (by omega)
          _ = (2 * Q) ^ d' * (2 * Q) := by simp only [Nat.mul_assoc, Nat.mul_comm 2]
          _ = (2 * Q) ^ (d' + 1) := (Nat.pow_succ _ _).symm
      exact le_trans hstep (le_trans h1 (Nat.pow_le_pow_right (by omega) hexp))

theorem three_pow_ceilLog2_le (K : Nat) (hK : 1 ≤ K) : 3 ^ ceilLog2 K ≤ 4 * K ^ 2 := by
  have h4 : 3 ^ ceilLog2 K ≤ 4 ^ ceilLog2 K := Nat.pow_le_pow_left (by decide) _
  have h2pow : 4 ^ ceilLog2 K = (2 ^ ceilLog2 K) ^ 2 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm 2 _, Nat.pow_mul]
  have h2K : 2 ^ ceilLog2 K ≤ 2 * K := by
    by_cases h1 : K ≤ 1
    · have : K = 1 := by omega
      subst this; decide
    · simp only [ceilLog2, h1, ↓reduceIte, Nat.pow_succ, Nat.mul_two]
      have hle := two_pow_floorLog2_le (K - 1) (by omega)
      omega
  have hsq : (2 ^ ceilLog2 K) ^ 2 ≤ (2 * K) ^ 2 := Nat.pow_le_pow_left h2K 2
  have h4sq : (2 * K) ^ 2 = 4 * K ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    calc
      (2 * K) * (2 * K) = 2 * (K * (2 * K)) := Nat.mul_assoc 2 K _
      _ = 2 * ((2 * K) * K) := by rw [Nat.mul_comm K (2 * K)]
      _ = 2 * (2 * (K * K)) := by rw [Nat.mul_assoc 2 K K]
      _ = 4 * (K * K) := by rw [← Nat.mul_assoc 2 2 (K * K)]
  exact le_trans h4 (le_trans (by rw [h2pow]; exact hsq) (le_of_eq h4sq))

/-- Multi-layer `ACC^0[p^e]` simulation specification for `n`-input circuits of encoded size `≤ D_bound n`:
a uniform compiler `accOf n D` into depth-`≤ d_cap`, `AND`/`OR`-fanin-`≤ b_cap`, `MOD`-fanin-`≤ S_acc n`
multi-layer `ACC0Circuit (p ^ e)` circuits evaluating identically to `evalPure D`. -/
structure MultiLayerACC0SimSpec (p e : Nat) (D_bound S_acc : Nat → Nat) (d_cap b_cap : Nat) where
  accOf : Nat → OracleCircuit.Circuit → ACC0Circuit (p ^ e)
  varCount_eq : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    (accOf n D).varCount = n
  depth_le : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    acc0Depth (accOf n D).gates ≤ d_cap
  boolFanIn_le : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    acc0MaxBoolFanIn (accOf n D).gates ≤ b_cap
  modFanIn_le : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    acc0MaxModFanIn (accOf n D).gates ≤ S_acc n
  eval_eq : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    ∀ x : OracleCircuit.Word, x.length = n → (accOf n D).eval x = evalPure D x

def castSymPlusCircuit {n₁ n₂ : Nat} (h : n₁ = n₂) (C : SymPlusCircuit n₁) : SymPlusCircuit n₂ :=
  h ▸ C

theorem castSymPlusCircuit_terms_len {n₁ n₂ : Nat} (h : n₁ = n₂) (C : SymPlusCircuit n₁) :
    (castSymPlusCircuit h C).terms.length = C.terms.length := by
  cases h; rfl

theorem castSymPlusCircuit_evalPolyMask {n₁ n₂ : Nat} (h : n₁ = n₂) (C : SymPlusCircuit n₁)
    (x : Nat) : (castSymPlusCircuit h C).evalPolyMask x = C.evalPolyMask x := by
  cases h; rfl

/-- **Node `E10a` (Full `ACC^0[p^e] → SYM⁺ → AdmitsSymPlusBatchSAT → FasterThanBruteForceSAT → NEXP ⊄ ACC^0[p^e]` Pipeline)**:
Under the Easy Witness (`HasEasyWitnesses V S`) and defect-circuit (`DefectCircuitSpec V D_bound`) hypotheses
for polynomial/quasipolynomial-bounded `S`, `D_bound`, and a multi-layer `ACC^0[p^e]` simulation of bounded depth
`d_cap`, `AND`/`OR` fan-in `b_cap`, and polynomial `MOD_{p^e}` fan-in `S_acc`, wiring `acc0_primePower_representsMod_sound`
into `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound` yields `False`. -/
theorem williams_multiLayer_acc0_implies_nexp_lower_bound
    (sys : WilliamsComplexitySystem)
    {p e d_cap b_cap c_S k_S c_D k_D c_acc k_acc c_T k_T : Nat}
    (hp : IsPrimeNat p) (he : 1 ≤ e)
    {S D_bound S_acc T_compile : Nat → Nat}
    (hS_le : ∀ n, S n ≤ c_S * (n + 2) ^ k_S)
    (hD_le : ∀ n, D_bound n ≤ c_D * (n + 2) ^ k_D)
    (hAcc_le : ∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc)
    (hT_le : ∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (sim : MultiLayerACC0SimSpec p e D_bound S_acc d_cap b_cap) :
    False := by
  let splitK : Nat → Nat := fun n => min n (4 * (floorLog2 (n + 2) + 2))
  let K_of : Nat → Nat := fun n => splitK n + 1
  let bEff := max 1 b_cap
  let dEff := d_cap
  let M_bound : Nat → Nat := fun n =>
    acc0LenBound (max 1 (S_acc n)) bEff (p ^ e) e (ceilLog2 (K_of n)) dEff
  have hp2 : 2 ≤ p := hp.1
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp2)
  have hBatch : AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile :=
    { splitK_le := fun n => Nat.min_le_left _ _
      modBase := fun n _ => p ^ (K_of n)
      compileSymPlus := fun n D =>
        if hvc : (sim.accOf n D).varCount = n then
          castSymPlusCircuit hvc (compileACC0PrimePower p e (K_of n) (sim.accOf n D))
        else
          { symGate := fun _ => false, terms := [], deg := 0, weightBound := 0,
            terms_wf := fun _ hu => nomatch hu }
      modBase_gt := fun n _ _ _ _ =>
        lt_of_lt_of_le (nat_pow_lt_pow_right (Nat.lt_succ_self 1) (Nat.lt_succ_self (splitK n)))
          (Nat.pow_le_pow_left hp2 (K_of n))
      terms_length_le := fun n D hWf hVar hLen => by
        have hvc := sim.varCount_eq n D hWf hVar hLen
        simp only [hvc, ↓reduceDIte, castSymPlusCircuit_terms_len]
        have hsnd := acc0_primePower_representsMod_sound hp he (Nat.succ_pos (splitK n) : 1 ≤ K_of n) (sim.accOf n D)
        dsimp only at hsnd
        have hS_mono : acc0MaxModFanIn (sim.accOf n D).gates ≤ max 1 (S_acc n) :=
          le_trans (sim.modFanIn_le n D hWf hVar hLen) (Nat.le_max_right _ _)
        have hb_mono : acc0MaxBoolFanIn (sim.accOf n D).gates ≤ bEff :=
          le_trans (sim.boolFanIn_le n D hWf hVar hLen) (Nat.le_max_right _ _)
        have hstep_mono : ∀ (S₁ S₂ b₁ b₂ m e_p t L₁ L₂ : Nat),
            S₁ ≤ S₂ → b₁ ≤ b₂ → L₁ ≤ L₂ →
            acc0LenStep S₁ b₁ m e_p t L₁ ≤ acc0LenStep S₂ b₂ m e_p t L₂ := by
          intro S₁ S₂ b₁ b₂ m e_p t L₁ L₂ hS hb hL
          dsimp only [acc0LenStep]
          have h1 : S₁ * L₁ + 2 ≤ S₂ * L₂ + 2 := Nat.add_le_add_right (Nat.mul_le_mul hS hL) 2
          have h2 : ((S₁ * L₁ + 2) ^ m + 2) ^ e_p + 2 ≤ ((S₂ * L₂ + 2) ^ m + 2) ^ e_p + 2 :=
            Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left h1 m) 2) e_p) 2
          have hb1 : (L₁ + 2) ^ b₁ ≤ (L₂ + 2) ^ b₂ :=
            le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) b₁)
              (Nat.pow_le_pow_right (Nat.succ_pos _) hb)
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left h2 (3 ^ t + 1)) hb1) hL) le_rfl
        have hsame : ∀ d, acc0LenBound (acc0MaxModFanIn (sim.accOf n D).gates)
            (acc0MaxBoolFanIn (sim.accOf n D).gates) (p ^ e) e (ceilLog2 (K_of n)) d ≤
            acc0LenBound (max 1 (S_acc n)) bEff (p ^ e) e (ceilLog2 (K_of n)) d := by
          intro d
          induction d with
          | zero => exact le_rfl
          | succ d ihd => exact hstep_mono _ _ _ _ _ _ _ _ _ hS_mono hb_mono ihd
        exact le_trans hsnd.2.2.1 (le_trans (hsame _)
          (acc0LenBound_mono _ _ _ _ _ _ _ (sim.depth_le n D hWf hVar hLen)))
      represents_eval := fun n D hWf hVar hLen x hx => by
        have hvc := sim.varCount_eq n D hWf hVar hLen
        simp only [hvc, ↓reduceDIte, castSymPlusCircuit_evalPolyMask]
        have hsnd := acc0_primePower_representsMod_sound hp he (Nat.succ_pos (splitK n) : 1 ≤ K_of n) (sim.accOf n D)
        dsimp only at hsnd
        have hx' : x < 2 ^ (sim.accOf n D).varCount := by rw [hvc]; exact hx
        have hr := hsnd.2.2.2.1 x hx'
        have hev := sim.eval_eq n D hWf hVar hLen (maskToWord n x) (maskToWord_length n x)
        have heq_b : (sim.accOf n D).eval (maskToWord (sim.accOf n D).varCount x) =
            evalPure D (maskToWord n x) :=
          (congrArg (sim.accOf n D).eval (by rw [hvc])).trans hev
        dsimp only [SymPlusCircuit.evalPolyMask]
        rw [hr]
        simp only [heq_b]
        have h2le : 2 ≤ p ^ (splitK n).succ :=
          le_trans (Nat.le_self_pow (Nat.succ_ne_zero _) 2) (Nat.pow_le_pow_left hp2 _)
        rw [Nat.mod_eq_of_lt (by clear * - h2le; omega)] }
  -- Bound `M_bound n` by `2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1))`
  let K_upper : Nat → Nat := fun n => 4 * (floorLog2 (n + 2) + 2) + 1
  have hK_le_up : ∀ n, K_of n ≤ K_upper n := fun n =>
    Nat.add_le_add_right (Nat.min_le_right _ _) 1
  have h3_le : ∀ n, 3 ^ ceilLog2 (K_of n) ≤ 4 * (K_upper n) ^ 2 := fun n =>
    le_trans (three_pow_ceilLog2_le (K_of n) (Nat.succ_pos _))
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (hK_le_up n) 2))
  let C_Q := ((p ^ e + 1) * e + 1) * 101 + bEff + 2
  have hQ_bound : ∀ n,
      2 * (((p ^ e + 1) * e + 1) * (3 ^ ceilLog2 (K_of n) + 1) + bEff + 2) ≤
        2 * C_Q * (floorLog2 (n + 2) + 2) ^ 2 := fun n => by
    let lg := floorLog2 (n + 2) + 2
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hK_sq : (4 * lg + 1) ^ 2 ≤ 25 * lg ^ 2 := by
      have h1 : 4 * lg + 1 ≤ 5 * lg := by clear * - hlg1; omega
      have h2 := Nat.pow_le_pow_left h1 2
      have h3 : (5 * lg) ^ 2 = 25 * lg ^ 2 := by rw [Nat.mul_pow]
      exact le_trans h2 (le_of_eq h3)
    have hlg_sq1 : 1 ≤ lg ^ 2 := Nat.one_le_pow _ _ hlg1
    have h3_sq : 3 ^ ceilLog2 (K_of n) + 1 ≤ 101 * lg ^ 2 := by
      have h1 := h3_le n
      dsimp only [K_upper] at h1
      dsimp only [lg] at hK_sq hlg_sq1 ⊢
      clear * - h1 hK_sq hlg_sq1; omega
    have hmult : ((p ^ e + 1) * e + 1) * (3 ^ ceilLog2 (K_of n) + 1) + bEff + 2 ≤ C_Q * lg ^ 2 := by
      have h1 := Nat.mul_le_mul_left ((p ^ e + 1) * e + 1) h3_sq
      have h2 : bEff + 2 ≤ (bEff + 2) * lg ^ 2 := Nat.le_mul_of_pos_right _ hlg_sq1
      have hsum := Nat.add_le_add h1 h2
      dsimp only [C_Q]
      rw [Nat.add_mul (((p ^ e + 1) * e + 1) * 101 + bEff) 2 (lg ^ 2),
        Nat.add_mul (((p ^ e + 1) * e + 1) * 101) bEff (lg ^ 2),
        Nat.mul_assoc ((p ^ e + 1) * e + 1) 101 (lg ^ 2), Nat.add_assoc]
      conv_rhs => rw [Nat.add_assoc, ← Nat.add_mul bEff 2 (lg ^ 2)]
      exact hsum
    dsimp only [lg] at hmult
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hmult
  let A_S := c_acc + k_acc + 4
  have hS_pow : ∀ n, max 1 (S_acc n) + 4 ≤ 2 ^ (A_S * (floorLog2 (n + 2) + 2)) := fun n => by
    let lg := floorLog2 (n + 2) + 2
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hacc := hAcc_le n
    have hn_lt : n + 2 ≤ 2 ^ lg :=
      le_trans (le_of_lt (lt_two_pow_floorLog2_succ (n + 2) (Nat.succ_pos _)))
        (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_succ _))
    have hnk : (n + 2) ^ k_acc ≤ 2 ^ (k_acc * lg) := by
      have hp := Nat.pow_le_pow_left hn_lt k_acc
      rw [← Nat.pow_mul, Nat.mul_comm lg k_acc] at hp
      exact hp
    have hprod : c_acc * (n + 2) ^ k_acc ≤ 2 ^ (c_acc + k_acc * lg) := by
      have hm := Nat.mul_le_mul (le_of_lt (lt_two_pow_nat c_acc)) hnk
      rwa [← Nat.pow_add] at hm
    have h5_le : max 1 (S_acc n) + 4 ≤ 2 ^ (c_acc + k_acc * lg) + 5 := by
      clear * - hacc hprod; omega
    have hexp_le : c_acc + k_acc * lg + 3 ≤ A_S * lg := by
      have h1 : c_acc ≤ c_acc * lg := Nat.le_mul_of_pos_right _ hlg1
      have hsum : A_S * lg = c_acc * lg + k_acc * lg + 4 * lg := by
        dsimp only [A_S]; rw [Nat.add_mul, Nat.add_mul]
      clear * - h1 hlg1 hsum; omega
    have hpow3 : 2 ^ (c_acc + k_acc * lg) + 5 ≤ 2 ^ (c_acc + k_acc * lg + 3) := by
      rw [Nat.pow_add 2 _ 3, show (2 ^ 3 : Nat) = 8 from rfl]
      have h1 := @Nat.one_le_two_pow (c_acc + k_acc * lg)
      clear * - h1; omega
    exact le_trans h5_le (le_trans hpow3 (Nat.pow_le_pow_right (Nat.succ_pos 1) hexp_le))
  let A_M := A_S * (2 * C_Q) ^ dEff + 4
  have hM_bound_pow : ∀ n, 2 ^ splitK n * M_bound n ≤ 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) := fun n => by
    let lg := floorLog2 (n + 2) + 2
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hM_exp := acc0LenBound_pow_le (max 1 (S_acc n)) bEff (p ^ e) e (ceilLog2 (K_of n)) dEff hpe_pos he (Nat.le_max_left 1 _)
    dsimp only at hM_exp
    have hQ_rhs : (2 * C_Q * lg ^ 2) ^ dEff = (2 * C_Q) ^ dEff * lg ^ (2 * dEff) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 dEff]
    have hpow_M : M_bound n ≤ 2 ^ (A_S * lg * ((2 * C_Q) ^ dEff * lg ^ (2 * dEff))) := by
      rw [Nat.pow_mul]
      exact le_trans (le_trans hM_exp (Nat.pow_le_pow_left (hS_pow n) _))
        (Nat.pow_le_pow_right Nat.one_le_two_pow
          (le_trans (Nat.pow_le_pow_left (hQ_bound n) dEff) (le_of_eq hQ_rhs)))
    have hexp_eq : A_S * lg * ((2 * C_Q) ^ dEff * lg ^ (2 * dEff)) =
        A_S * (2 * C_Q) ^ dEff * lg ^ (2 * dEff + 1) := by
      calc
        A_S * lg * ((2 * C_Q) ^ dEff * lg ^ (2 * dEff))
            = A_S * (2 * C_Q) ^ dEff * (lg ^ (2 * dEff) * lg) := by
                simp only [Nat.mul_assoc]
                rw [Nat.mul_comm lg ((2 * C_Q) ^ dEff * lg ^ (2 * dEff)), Nat.mul_assoc]
        _ = A_S * (2 * C_Q) ^ dEff * lg ^ (2 * dEff + 1) := by rw [← Nat.pow_succ]
    rw [hexp_eq] at hpow_M
    have hsk_le : splitK n ≤ 4 * lg ^ (2 * dEff + 1) := by
      have hlg_p : lg ≤ lg ^ (2 * dEff + 1) := by
        calc lg = lg ^ 1 := (Nat.pow_one lg).symm
        _ ≤ lg ^ (2 * dEff + 1) := Nat.pow_le_pow_right hlg1 (Nat.le_add_left 1 _)
      exact le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left 4 hlg_p)
    have htot := Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.le_succ 1) hsk_le) hpow_M
    rw [← Nat.pow_add] at htot
    have hA_eq : A_M * lg ^ (2 * dEff + 1) =
        4 * lg ^ (2 * dEff + 1) + A_S * (2 * C_Q) ^ dEff * lg ^ (2 * dEff + 1) := by
      dsimp only [A_M]; rw [Nat.add_mul, Nat.add_comm]
    rwa [← hA_eq] at htot
  -- Now prove hFaster using `pow_polylog_lt_two_pow_half` and `symPlus_general_beats_brute_force`!
  let C_all := c_S + c_D + c_T + 11
  let K_all := max k_S (max k_D (max k_T 2))
  rcases pow_polylog_lt_two_pow_half C_all K_all A_M (2 * dEff + 1) with ⟨n₁, hn₁⟩
  rcases polylog_lt_div 4 1 2 (Nat.le_succ 1) with ⟨n₂, hn₂⟩
  have hFaster : ∃ n₀ : Nat, ∀ n ≥ n₀,
      (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
        (n + 1) * (n + 1) < 2 ^ n := by
    refine ⟨max 16 (max n₁ n₂), fun n hn => ?_⟩
    have hn16 : 16 ≤ n := le_trans (Nat.le_max_left _ _) hn
    have hn_n1 : n₁ ≤ n := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hn)
    have hn_n2 : n₂ ≤ n := le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hn)
    have hsplit_le := hn₂ n hn_n2
    rw [Nat.pow_one] at hsplit_le
    have hsplit_eq : splitK n = 4 * (floorLog2 (n + 2) + 2) :=
      Nat.min_eq_right (by clear * - hsplit_le; omega)
    have h1 : (n + 1) * (n + 1) * (n + 1) * 2 < 2 ^ splitK n := by
      have hnl : n + 2 ≤ 2 ^ (floorLog2 (n + 2) + 1) :=
        le_of_lt (lt_two_pow_floorLog2_succ (n + 2) (Nat.succ_pos _))
      have hlg : n + 2 ≤ 2 ^ (floorLog2 (n + 2) + 2) :=
        le_trans hnl (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_succ _))
      have hpow4 : (n + 2) ^ 4 ≤ 2 ^ splitK n := by
        rw [hsplit_eq, Nat.mul_comm 4 _, Nat.pow_mul]
        exact Nat.pow_le_pow_left hlg 4
      have hcube : (n + 1) * (n + 1) * (n + 1) * 2 < (n + 2) ^ 4 := by
        have hlt1 : n + 1 < n + 2 := Nat.lt_succ_self _
        have h2 : 2 < n + 2 := by clear * - hn16; omega
        have hc1 : (n + 1) * (n + 1) < (n + 2) * (n + 2) :=
          Nat.mul_lt_mul_of_lt_of_le hlt1 (le_of_lt hlt1) (Nat.succ_pos _)
        have hc2 : (n + 1) * (n + 1) * (n + 1) < (n + 2) * (n + 2) * (n + 2) :=
          Nat.mul_lt_mul_of_lt_of_le hc1 (le_of_lt hlt1) (Nat.succ_pos _)
        have hc3 : (n + 1) * (n + 1) * (n + 1) * 2 < (n + 2) * (n + 2) * (n + 2) * (n + 2) :=
          Nat.mul_lt_mul_of_lt_of_le hc2 (Nat.le_of_lt h2) (Nat.succ_pos _)
        exact lt_of_lt_of_eq hc3 (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one])
      exact lt_of_lt_of_le hcube hpow4
    have h2_dom := hn₁ n hn_n1
    have hpow_half : 2 ^ (n / 2) ≤ 2 ^ (n - splitK n) :=
      Nat.pow_le_pow_right (Nat.succ_pos 1) (by rw [hsplit_eq]; clear * - hsplit_le; omega)
    have h2 : S n + T_compile n + 2 ^ splitK n * M_bound n + D_bound n + n + 1 ≤ 2 ^ (n - splitK n) := by
      have hS1 : S n ≤ c_S * (n + 2) ^ K_all :=
        le_trans (hS_le n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)))
      have hD1 : D_bound n ≤ c_D * (n + 2) ^ K_all :=
        le_trans (hD_le n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      have hT1 : T_compile n ≤ c_T * (n + 2) ^ K_all :=
        le_trans (hT_le n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
      have hn1_le : n + 1 ≤ 10 * (n + 2) ^ K_all := by
        have hK2 : 2 ≤ K_all := le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hn_k : n + 2 ≤ (n + 2) ^ K_all := Nat.le_self_pow (by clear * - hK2; omega) (n + 2)
        clear * - hn_k; omega
      have h1pow : 1 ≤ 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) := Nat.one_le_two_pow
      have hsum_pre : S n + T_compile n + 2 ^ splitK n * M_bound n + D_bound n + n + 1 ≤
          C_all * (n + 2) ^ K_all * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) := by
        have hpoly_part : S n + T_compile n + D_bound n + n + 1 ≤
            (C_all - 1) * (n + 2) ^ K_all := by
          have hC_eq : c_S + c_D + c_T + 10 = C_all - 1 := by dsimp only [C_all]; clear * -; omega
          rw [← hC_eq, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          clear * - hS1 hD1 hT1 hn1_le; omega
        have hpoly_lift : (C_all - 1) * (n + 2) ^ K_all ≤
            (C_all - 1) * (n + 2) ^ K_all * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) :=
          Nat.le_mul_of_pos_right _ h1pow
        have hM_lift : 2 ^ splitK n * M_bound n ≤
            1 * (n + 2) ^ K_all * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) := by
          rw [Nat.one_mul]
          exact le_trans (hM_bound_pow n) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
        have hC_split : C_all * (n + 2) ^ K_all * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) =
            (C_all - 1) * (n + 2) ^ K_all * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) +
              1 * (n + 2) ^ K_all * 2 ^ (A_M * (floorLog2 (n + 2) + 2) ^ (2 * dEff + 1)) := by
          have : C_all = (C_all - 1) + 1 := by dsimp only [C_all]; clear * -; omega
          conv_lhs => rw [this, Nat.add_mul, Nat.add_mul]
        clear * - hpoly_part hpoly_lift hM_lift hC_split; omega
      exact le_trans hsum_pre (le_trans (le_of_lt h2_dom) hpow_half)
    exact symPlus_general_beats_brute_force n (Nat.min_le_left _ _) h1 h2
  exact williams_symPlus_implies_nexp_lower_bound sys hEasyAll hDefectAll hBatch hFaster

/-! ### 3.3 `O(1)`-Advice Non-Uniformity Extension (`hardwireACC0Advice`) -/

def hardwireACC0Op (n : Nat) (advice : OracleCircuit.Word) : ACC0GateOp → ACC0GateOp
  | .input idx => if idx < n then .input idx else .const (lookup advice (idx - n))
  | g => g

def hardwireACC0Advice {m : Nat} (n : Nat) (advice : OracleCircuit.Word) (C : ACC0Circuit m) :
    ACC0Circuit m :=
  { varCount := n
    gates := C.gates.map (hardwireACC0Op n advice)
    output := C.output }

theorem hardwireACC0Op_boolFanIn (n : Nat) (advice : OracleCircuit.Word) (g : ACC0GateOp) :
    acc0BoolFanIn (hardwireACC0Op n advice g) = acc0BoolFanIn g := by
  cases g with
  | input idx => by_cases h : idx < n <;> simp only [hardwireACC0Op, h, ↓reduceIte, acc0BoolFanIn]
  | _ => rfl

theorem hardwireACC0Op_modFanIn (n : Nat) (advice : OracleCircuit.Word) (g : ACC0GateOp) :
    acc0ModFanIn (hardwireACC0Op n advice g) = acc0ModFanIn g := by
  cases g with
  | input idx => by_cases h : idx < n <;> simp only [hardwireACC0Op, h, ↓reduceIte, acc0ModFanIn]
  | _ => rfl

theorem hardwireACC0Advice_maxBoolFanIn {m : Nat} (n : Nat) (advice : OracleCircuit.Word)
    (C : ACC0Circuit m) :
    acc0MaxBoolFanIn (hardwireACC0Advice n advice C).gates = acc0MaxBoolFanIn C.gates := by
  have hgen : ∀ (gs : List ACC0GateOp) (acc : Nat),
      (gs.map (hardwireACC0Op n advice)).foldl (fun mx g => max mx (acc0BoolFanIn g)) acc =
        gs.foldl (fun mx g => max mx (acc0BoolFanIn g)) acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, hardwireACC0Op_boolFanIn, ih]
  exact hgen C.gates 1

theorem hardwireACC0Advice_maxModFanIn {m : Nat} (n : Nat) (advice : OracleCircuit.Word)
    (C : ACC0Circuit m) :
    acc0MaxModFanIn (hardwireACC0Advice n advice C).gates = acc0MaxModFanIn C.gates := by
  have hgen : ∀ (gs : List ACC0GateOp) (acc : Nat),
      (gs.map (hardwireACC0Op n advice)).foldl (fun mx g => max mx (acc0ModFanIn g)) acc =
        gs.foldl (fun mx g => max mx (acc0ModFanIn g)) acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, hardwireACC0Op_modFanIn, ih]
  exact hgen C.gates 1

theorem hardwireACC0Advice_depth {m : Nat} (n : Nat) (advice : OracleCircuit.Word)
    (C : ACC0Circuit m) :
    acc0Depth (hardwireACC0Advice n advice C).gates = acc0Depth C.gates := by
  have hds : ∀ (gs : List ACC0GateOp) (ds : List Nat),
      (gs.map (hardwireACC0Op n advice)).foldl (fun acc g => acc ++ [acc0GateDepthStep acc g]) ds =
        gs.foldl (fun acc g => acc ++ [acc0GateDepthStep acc g]) ds := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro ds
        have hstep : acc0GateDepthStep ds (hardwireACC0Op n advice g) = acc0GateDepthStep ds g := by
          cases g with
          | input idx => by_cases h : idx < n <;> simp only [hardwireACC0Op, h, ↓reduceIte, acc0GateDepthStep]
          | _ => rfl
        simp only [List.map_cons, List.foldl_cons, hstep, ih]
  dsimp only [acc0Depth, hardwireACC0Advice, acc0GateDepths]
  rw [hds C.gates []]

theorem hardwireACC0Advice_eval {m : Nat} (n : Nat) (advice : OracleCircuit.Word)
    (C : ACC0Circuit m) {x : OracleCircuit.Word} (hx : x.length = n) :
    (hardwireACC0Advice n advice C).eval x = C.eval (x ++ advice) := by
  have hgen : ∀ (gs : List ACC0GateOp) (prev : List Bool),
      acc0EvalGates m x (gs.map (hardwireACC0Op n advice)) prev =
        acc0EvalGates m (x ++ advice) gs prev := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro prev
        have hop : (hardwireACC0Op n advice g).eval m x prev = g.eval m (x ++ advice) prev := by
          cases g with
          | input idx =>
              by_cases hidx : idx < n
              · simp only [hardwireACC0Op, hidx, ↓reduceIte, ACC0GateOp.eval]
                exact (lookup_append_left x advice (by omega)).symm
              · simp only [hardwireACC0Op, hidx, ↓reduceIte, ACC0GateOp.eval]
                have heq : idx = x.length + (idx - n) := by omega
                conv_rhs => rw [heq, lookup_append_right x advice]
          | const _ | neg _ | andGate _ | orGate _ | modGate _ => rfl
        simp only [acc0EvalGates, List.map_cons, List.foldl_cons, hop]
        exact ih _
  dsimp only [ACC0Circuit.eval, hardwireACC0Advice]
  rw [show acc0EvalGates m x (C.gates.map (hardwireACC0Op n advice)) [] =
      acc0EvalGates m (x ++ advice) C.gates [] from hgen C.gates []]

/-- `O(1)`-advice non-uniform multi-layer `ACC^0[p^e]` simulation specification:
there exists a per-input-length advice family `adv : Nat → Word` of constant bounded length `≤ advCap`
such that `accOf n D` on `(x ++ adv n)` simulates `evalPure D x`. -/
def MultiLayerACC0WithAdviceSimSpec (p e : Nat) (D_bound S_acc : Nat → Nat)
    (d_cap b_cap advCap : Nat) : Prop :=
  ∃ (adv : Nat → OracleCircuit.Word) (accOf : Nat → OracleCircuit.Circuit → ACC0Circuit (p ^ e)),
    (∀ n, (adv n).length ≤ advCap) ∧
    (∀ (n : Nat) (D : OracleCircuit.Circuit),
      D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
      acc0Depth (accOf n D).gates ≤ d_cap ∧
        acc0MaxBoolFanIn (accOf n D).gates ≤ b_cap ∧
        acc0MaxModFanIn (accOf n D).gates ≤ S_acc n ∧
        ∀ x : OracleCircuit.Word, x.length = n → (accOf n D).eval (x ++ adv n) = evalPure D x)

/-- **Node `E10a` (`O(1)`-Advice Non-Uniformity Extension)**:
Adding `O(1)` non-uniform advice bits `(adv n).length ≤ advCap` to multi-layer `ACC^0[p^e]` circuits
does not break Williams' `NEXP` lower bound: `hardwireACC0Advice` collapses the advice into constant
gates without increasing depth, `AND`/`OR` fan-in, or `MOD` fan-in, triggering `williams_multiLayer_acc0_implies_nexp_lower_bound`. -/
theorem williams_multiLayer_acc0_advice_implies_nexp_lower_bound
    (sys : WilliamsComplexitySystem)
    {p e d_cap b_cap advCap c_S k_S c_D k_D c_acc k_acc c_T k_T : Nat}
    (hp : IsPrimeNat p) (he : 1 ≤ e)
    {S D_bound S_acc T_compile : Nat → Nat}
    (hS_le : ∀ n, S n ≤ c_S * (n + 2) ^ k_S)
    (hD_le : ∀ n, D_bound n ≤ c_D * (n + 2) ^ k_D)
    (hAcc_le : ∀ n, S_acc n ≤ c_acc * (n + 2) ^ k_acc)
    (hT_le : ∀ n, T_compile n ≤ c_T * (n + 2) ^ k_T)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (hSimAdv : MultiLayerACC0WithAdviceSimSpec p e D_bound S_acc d_cap b_cap advCap) :
    False := by
  rcases hSimAdv with ⟨adv, accOf, _, hspec⟩
  let sim : MultiLayerACC0SimSpec p e D_bound S_acc d_cap b_cap :=
    { accOf := fun n D => hardwireACC0Advice n (adv n) (accOf n D)
      varCount_eq := fun _ _ _ _ _ => rfl
      depth_le := fun n D hWf hVar hLen => by
        rw [hardwireACC0Advice_depth]
        exact (hspec n D hWf hVar hLen).1
      boolFanIn_le := fun n D hWf hVar hLen => by
        rw [hardwireACC0Advice_maxBoolFanIn]
        exact (hspec n D hWf hVar hLen).2.1
      modFanIn_le := fun n D hWf hVar hLen => by
        rw [hardwireACC0Advice_maxModFanIn]
        exact (hspec n D hWf hVar hLen).2.2.1
      eval_eq := fun n D hWf hVar hLen x hx => by
        rw [hardwireACC0Advice_eval n (adv n) (accOf n D) hx]
        exact (hspec n D hWf hVar hLen).2.2.2 x hx }
  exact williams_multiLayer_acc0_implies_nexp_lower_bound sys hp he
    hS_le hD_le hAcc_le hT_le hEasyAll hDefectAll sim

/-! ## Section 4 (`E10b`): `fastZetaNat` Batch `CAPP` Bridge & Exact `NEXP`-vs-`NP` Witness-Size Gap -/

/-! ### 4.1 Exact `wordsOfLen` / `maskToWord` Count Equivalence & `symPlusBatchCAPP` -/

private theorem natSumList_map_local {α β : Type} (l : List α) (f : α → β) (g : β → Nat) :
    natSumList (l.map f) g = natSumList l (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, natSumList_cons, ih]

private theorem natSumList_congr_local {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : natSumList l f = natSumList l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [natSumList_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem natSumList_add_local {α : Type} (l : List α) (f g : α → Nat) :
    natSumList l (fun a => f a + g a) = natSumList l f + natSumList l g := by
  induction l with
  | nil => simp [natSumList]
  | cons a as ih =>
      simp only [natSumList_cons, ih]
      omega

private theorem natSumList_append_local {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natSumList (l₁ ++ l₂) f = natSumList l₁ f + natSumList l₂ f := by
  induction l₁ with
  | nil => simp [natSumList]
  | cons a as ih =>
      simp only [List.cons_append, natSumList_cons, ih]
      omega

theorem maskToWord_range_eq_wordsOfLen :
    ∀ n : Nat, (List.range (2 ^ n)).map (maskToWord n) = wordsOfLen n
  | 0 => rfl
  | n + 1 => by
      have ih := maskToWord_range_eq_wordsOfLen n
      rw [Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append]
      have hleft : (List.range (2 ^ n)).map (maskToWord (n + 1)) =
          ((List.range (2 ^ n)).map (maskToWord n)).map (false :: ·) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x hx
        have hlt : x < 2 ^ n := List.mem_range.mp hx
        have hnge : ¬ (2 ^ n ≤ x) := by omega
        simp only [Function.comp_def, maskToWord, decide_eq_false hnge, Nat.mod_eq_of_lt hlt]
      have hright : ((List.range (2 ^ n)).map (2 ^ n + ·)).map (maskToWord (n + 1)) =
          ((List.range (2 ^ n)).map (maskToWord n)).map (true :: ·) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro x hx
        have hge : 2 ^ n ≤ 2 ^ n + x := Nat.le_add_right _ _
        have hlt : x < 2 ^ n := List.mem_range.mp hx
        simp only [Function.comp_def, maskToWord, decide_eq_true hge, Nat.add_mod_left,
          Nat.mod_eq_of_lt hlt]
      rw [hleft, hright, ih]
      rfl

theorem acceptanceCount_eq_natSumList (n : Nat) (D : OracleCircuit.Circuit) :
    acceptanceCount n D =
      natSumList (List.range (2 ^ n)) (fun x => if evalPure D (maskToWord n x) = true then 1 else 0) := by
  unfold acceptanceCount
  rw [list_filter_length_eq_natSumList (evalPure D) (wordsOfLen n), ← maskToWord_range_eq_wordsOfLen n,
    natSumList_map_local]

theorem natSumList_range_mul (A B : Nat) (g : Nat → Nat) :
    natSumList (List.range B) (fun b => natSumList (List.range A) (fun a => g (a * B + b))) =
      natSumList (List.range (A * B)) g := by
  induction A with
  | zero =>
      simp only [List.range_zero, Nat.zero_mul]
      have h0 : ∀ b ∈ List.range B, natSumList ([] : List Nat) (fun a => g (a * B + b)) = 0 :=
        fun _ _ => rfl
      rw [natSumList_congr_local h0]
      clear * -
      induction (List.range B) <;> simp [natSumList, *]
  | succ A ih =>
      have hstep : ∀ b ∈ List.range B,
          natSumList (List.range (A + 1)) (fun a => g (a * B + b)) =
            natSumList (List.range A) (fun a => g (a * B + b)) + g (A * B + b) := by
        intro b _
        rw [List.range_succ, natSumList_append_local]
        simp [natSumList]
      rw [natSumList_congr_local hstep, natSumList_add_local, ih, Nat.succ_mul, List.range_add,
        natSumList_append_local, natSumList_map_local]

/-- Exact `fastZetaNat` batch counter summing prefix-reduced counts across `2 ^ (n - k)` suffixes. -/
def symPlusBatchCount {n : Nat} (k M_mod : Nat) (C : SymPlusCircuit n) : Nat :=
  let z := fastZetaNat (n - k) (batchPrefixCoeffTable n k C.terms)
  natSumList (List.range (2 ^ (n - k))) (fun mβ => z[mβ]?.getD 0 % M_mod)

theorem symPlusBatchCount_eq_acceptanceCount {n k M_mod : Nat} (hk : k ≤ n)
    (hM_gt : 2 ^ k < M_mod) (C : SymPlusCircuit n) (D : OracleCircuit.Circuit)
    (hrep : ∀ x < 2 ^ n,
      C.evalPolyMask x % M_mod = if evalPure D (maskToWord n x) = true then 1 else 0) :
    symPlusBatchCount k M_mod C = acceptanceCount n D := by
  have hspec := symPlus_batch_eval_spec C k hk
  let z := fastZetaNat (n - k) (batchPrefixCoeffTable n k C.terms)
  have hterm : ∀ mβ ∈ List.range (2 ^ (n - k)),
      z[mβ]?.getD 0 % M_mod =
        natSumList (List.range (2 ^ k))
          (fun mα => if evalPure D (maskToWord n (mα * 2 ^ (n - k) + mβ)) = true then 1 else 0) := by
    intro mβ hmβ_mem
    have hmβ : mβ < 2 ^ (n - k) := List.mem_range.mp hmβ_mem
    have hz := hspec.2.2.1 mβ hmβ
    dsimp only [z]
    rw [hz, Option.getD_some, natSumList_mod]
    have hcongr : natSumList (List.range (2 ^ k)) (fun mα => C.evalPolyMask (mα * 2 ^ (n - k) + mβ) % M_mod) =
        natSumList (List.range (2 ^ k))
          (fun mα => if evalPure D (maskToWord n (mα * 2 ^ (n - k) + mβ)) = true then 1 else 0) := by
      apply natSumList_congr_local
      intro mα hmα_mem
      have hmα : mα < 2 ^ k := List.mem_range.mp hmα_mem
      have hlt_n : mα * 2 ^ (n - k) + mβ < 2 ^ n := by
        have h1 : mα * 2 ^ (n - k) + mβ < (mα + 1) * 2 ^ (n - k) := by
          rw [Nat.succ_mul]; omega
        have h2 : (mα + 1) * 2 ^ (n - k) ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_right _ hmα
        have h3 : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
          rw [← Nat.pow_add, show k + (n - k) = n from by omega]
        omega
      exact hrep (mα * 2 ^ (n - k) + mβ) hlt_n
    rw [hcongr]
    have hle_sum : natSumList (List.range (2 ^ k))
        (fun mα => if evalPure D (maskToWord n (mα * 2 ^ (n - k) + mβ)) = true then 1 else 0) ≤ 2 ^ k := by
      have hgen : ∀ (l : List Nat) (f : Nat → Nat), (∀ a ∈ l, f a ≤ 1) → natSumList l f ≤ l.length := by
        intro l f hf
        induction l with
        | nil => exact Nat.zero_le _
        | cons a as iha =>
            simp only [natSumList_cons, List.length_cons]
            rw [Nat.add_comm as.length 1]
            exact Nat.add_le_add (hf a List.mem_cons_self)
              (iha (fun b hb => hf b (List.mem_cons_of_mem _ hb)))
      refine le_trans (hgen (List.range (2 ^ k))
        (fun mα => if evalPure D (maskToWord n (mα * 2 ^ (n - k) + mβ)) = true then 1 else 0)
        (fun a _ => by
          cases evalPure D (maskToWord n (a * 2 ^ (n - k) + mβ))
          · exact Nat.zero_le _
          · exact le_rfl)) (le_of_eq List.length_range)
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hle_sum hM_gt)
  dsimp only [z] at hterm
  dsimp only [symPlusBatchCount]
  rw [natSumList_congr_local hterm,
    natSumList_range_mul (2 ^ k) (2 ^ (n - k))
      (fun x => if evalPure D (maskToWord n x) = true then 1 else 0),
    show 2 ^ k * 2 ^ (n - k) = 2 ^ n from by rw [← Nat.pow_add, show k + (n - k) = n from by omega],
    ← acceptanceCount_eq_natSumList n D]

/-- Boolean `CAPP` decision procedure built on `symPlusBatchCount`: distinguishes tautological circuits
(`acceptanceCount = 2^n`) from `≤ 2^(n-1)`-accepting circuits. -/
def symPlusBatchCAPP (splitK : Nat → Nat) (modBase : Nat → OracleCircuit.Circuit → Nat)
    (compileSymPlus : (n : Nat) → OracleCircuit.Circuit → SymPlusCircuit n)
    (n : Nat) (D : OracleCircuit.Circuit) : Bool :=
  decide (2 ^ (n - 1) < symPlusBatchCount (splitK n) (modBase n D) (compileSymPlus n D))

/-- Specification of a sub-brute-force (`< 2 ^ n / poly(n)`) `CAPP` solver distinguishing
`acceptanceCount n D = 2 ^ n` (`IsCircuitTautology`) from `acceptanceCount n D ≤ 2 ^ (n - 1)`. -/
structure FasterThanBruteForceCAPP (D_bound T_capp : Nat → Nat) where
  approx : Nat → OracleCircuit.Circuit → Nat
  decideCAPP : Nat → OracleCircuit.Circuit → Bool
  time_le_subexp : ∃ n₀ : Nat, ∀ n ≥ n₀, T_capp n * (n + 1) * (n + 1) < 2 ^ n
  accurate_exact : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    approx n D = acceptanceCount n D
  tautology_accepts : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    1 ≤ n → D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    IsCircuitTautology n D → decideCAPP n D = true
  half_rejects : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    1 ≤ n → D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    acceptanceCount n D ≤ 2 ^ (n - 1) → decideCAPP n D = false

/-- **Node `E10b` (`fastZetaNat` Batch Evaluation → Sub-Brute-Force `CAPP`)**:
Any `SYM⁺` batch compilation scheme (`AdmitsSymPlusBatchSAT`) beating `2 ^ n / poly(n)` time
yields a deterministic `FasterThanBruteForceCAPP` solver distinguishing `acceptanceCount = 2 ^ n`
from `acceptanceCount ≤ 2 ^ (n - 1)` in `< 2 ^ n / (n + 1) ^ 2` operations. -/
theorem symPlus_batch_implies_fasterThanBruteForceCAPP
    {S D_bound splitK M_bound T_compile : Nat → Nat}
    (hBatch : AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile)
    (hFaster : ∃ n₀ : Nat, ∀ n ≥ n₀,
      (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
        (n + 1) * (n + 1) < 2 ^ n) :
    Nonempty (FasterThanBruteForceCAPP D_bound (symPlusSatTime splitK M_bound T_compile)) := by
  refine ⟨⟨fun n D => symPlusBatchCount (splitK n) (hBatch.modBase n D) (hBatch.compileSymPlus n D),
    symPlusBatchCAPP splitK hBatch.modBase hBatch.compileSymPlus, ?_, ?_, ?_, ?_⟩⟩
  · rcases hFaster with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn => ?_⟩
    have h1 := hn₀ n hn
    have hmul : symPlusSatTime splitK M_bound T_compile n * (n + 1) * (n + 1) ≤
        (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) * (n + 1) * (n + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact lt_of_le_of_lt hmul h1
  · intro n D hWf hVar hLen
    exact symPlusBatchCount_eq_acceptanceCount (hBatch.splitK_le n)
      (hBatch.modBase_gt n D hWf hVar hLen) (hBatch.compileSymPlus n D) D
      (hBatch.represents_eval n D hWf hVar hLen)
  · intro n D hn1 hWf hVar hLen hTaut
    dsimp only [symPlusBatchCAPP]
    rw [symPlusBatchCount_eq_acceptanceCount (hBatch.splitK_le n)
      (hBatch.modBase_gt n D hWf hVar hLen) (hBatch.compileSymPlus n D) D
      (hBatch.represents_eval n D hWf hVar hLen)]
    rw [hTaut]
    have hlt : 2 ^ (n - 1) < 2 ^ n := nat_pow_lt_pow_right (by decide) (by omega)
    exact decide_eq_true hlt
  · intro n D hn1 hWf hVar hLen hHalf
    dsimp only [symPlusBatchCAPP]
    rw [symPlusBatchCount_eq_acceptanceCount (hBatch.splitK_le n)
      (hBatch.modBase_gt n D hWf hVar hLen) (hBatch.compileSymPlus n D) D
      (hBatch.represents_eval n D hWf hVar hLen)]
    exact decide_eq_false (by omega)

/-- Constructive (`[propext, Quot.sound]`) `1/6`-additive `CAPP` approximator specification
(matching `EasyWitnessWilliamsBridge.CAPPAlgorithm.accurate` without machine-encoding `Classical.choice`). -/
structure AdditiveCAPPApproximator where
  approx : Nat → OracleCircuit.Circuit → Nat
  accurate : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n →
      6 * approx n D ≤ 6 * acceptanceCount n D + 2 ^ n ∧
      6 * acceptanceCount n D ≤ 6 * approx n D + 2 ^ n

/-- Any `1/6`-additive `CAPP` approximator cleanly separates `IsCircuitTautology` (`= 2 ^ n`) from
`acceptanceCount n D ≤ 2 ^ (n - 1)` at threshold `3 * 2 ^ n / 4`. -/
theorem cappApproximator_distinguishes_tautology_vs_half (A : AdditiveCAPPApproximator) (n : Nat)
    (hn1 : 1 ≤ n) (D : OracleCircuit.Circuit) (hWf : D.WellFormed) (hVar : D.varCount = n) :
    (IsCircuitTautology n D → 3 * 2 ^ n < 4 * A.approx n D) ∧
      (acceptanceCount n D ≤ 2 ^ (n - 1) → 4 * A.approx n D ≤ 3 * 2 ^ n) := by
  have hacc := A.accurate n D hWf hVar
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨fun hTaut => ?_, fun hHalf => ?_⟩
  · rw [hTaut] at hacc
    omega
  · have h2 : 2 * acceptanceCount n D ≤ 2 ^ n := by
      calc
        2 * acceptanceCount n D ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 hHalf
        _ = 2 ^ n := by
            cases n with
            | zero => omega
            | succ n' => rw [Nat.succ_sub_one, Nat.pow_succ']
    omega

/-! ### 4.2 Exact `NEXP`-vs-`NP` Nondeterministic Witness-Size Gap -/

private theorem wordPos_lt_and_getElem?_of_mem :
    ∀ (ws : List OracleCircuit.Word) (z : OracleCircuit.Word), z ∈ ws →
      wordPos ws z < ws.length ∧ ws[wordPos ws z]? = some z
  | [], _, hz => by cases hz
  | w :: ws, z, hz => by
      by_cases hzw : z = w
      · subst hzw
        simp only [wordPos, ↓reduceIte, List.length_cons, List.getElem?_cons_zero,
          Nat.zero_lt_succ, true_and]
      · have hzs : z ∈ ws := by
          rcases List.mem_cons.mp hz with heq | hmem
          · exact absurd heq hzw
          · exact hmem
        have ih := wordPos_lt_and_getElem?_of_mem ws z hzs
        simp only [wordPos, hzw, ↓reduceIte, List.length_cons, List.getElem?_cons_succ]
        exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

theorem wordIndex_inj_on_wordsOfLen (n : Nat) {q₁ q₂ : OracleCircuit.Word}
    (hq₁ : q₁.length = n) (hq₂ : q₂.length = n) (heq : wordIndex n q₁ = wordIndex n q₂) :
    q₁ = q₂ := by
  have hm₁ := (mem_wordsOfLen_iff n q₁).mpr hq₁
  have hm₂ := (mem_wordsOfLen_iff n q₂).mpr hq₂
  have h1 := (wordPos_lt_and_getElem?_of_mem (wordsOfLen n) q₁ hm₁).2
  have h2 := (wordPos_lt_and_getElem?_of_mem (wordsOfLen n) q₂ hm₂).2
  dsimp only [wordIndex] at heq
  rw [heq] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- **Node `E10b` (`NEXP` vs. `NP` Witness-Size & Query-Blindspot Barrier)**:
Formalizes the exact structural barrier explaining why `CAPP` yields `NEXP` lower bounds
(via `WilliamsComplexitySystem` + `AcceptsTable` over `2^n`-bit succinct witnesses)
rather than `NP ⊄ ACC^0` directly:
1. *(Exponential-vs-Polynomial Witness Separation)*: Every `InNP` verifier's witness cap
   `cw * (n + 1) ^ kw` is strictly smaller than `2 ^ n` (the `AcceptsTable` witness length)
   for all sufficiently large `n`.
2. *(Sub-Brute-Force `CAPP` Exceeds `NP` Time)*: Any `CAPP` algorithm running in `T_capp n ≥ 2 ^ (n / 2)`
   (such as `fastZetaNat` batch evaluation with `splitK n ≤ n / 2`) runs asymptotically slower
   than `NP`'s polynomial witness + verification time `cw * (n + 1) ^ kw + ct * (n + 1) ^ kt`,
   providing no diagonalization gap over `NP` while still giving `2 ^ (n - O(log n)) < 2 ^ n` over `NEXP`.
3. *(Adversarial Blindspot Under `poly(n)` Queries)*: Any `NP`-bounded query budget
   `Q.length ≤ cw * (n + 1) ^ kw` inspects strictly fewer than `2 ^ n` points of `wordsOfLen n`,
   leaving an uninspected `n`-bit word `q₀ ∉ Q` whose table bit in `W` (`W.length = 2 ^ n`) can be
   flipped to `W'` without changing a single oracle lookup on `Q`. -/
theorem nexp_vs_np_witness_size_barrier (cw kw ct kt : Nat) :
    (∃ n₀ : Nat, ∀ n ≥ n₀, cw * (n + 1) ^ kw < 2 ^ n) ∧
    (∀ (T_capp : Nat → Nat), (∀ n, 2 ^ (n / 2) ≤ T_capp n) →
      ∃ n₁ : Nat, ∀ n ≥ n₁, cw * (n + 1) ^ kw + ct * (n + 1) ^ kt < T_capp n) ∧
    (∃ n₂ : Nat, ∀ n ≥ n₂,
      ∀ (Q : List OracleCircuit.Word) (W : OracleCircuit.Word),
        Q.length ≤ cw * (n + 1) ^ kw → W.length = 2 ^ n →
        ∃ q₀ ∈ wordsOfLen n, q₀ ∉ Q ∧
          ∃ W' : OracleCircuit.Word, W'.length = 2 ^ n ∧
            (∀ q ∈ Q, q.length = n →
              OracleCircuit.lookup W' (wordIndex n q) = OracleCircuit.lookup W (wordIndex n q)) ∧
            OracleCircuit.lookup W' (wordIndex n q₀) ≠ OracleCircuit.lookup W (wordIndex n q₀)) := by
  have hpoly : ∀ (C K : Nat), ∃ n₀ : Nat, ∀ n ≥ n₀, C * (n + 1) ^ K < 2 ^ n := by
    intro C K
    rcases poly_lt_two_pow (4 * (C + 1)) (K + 1) with ⟨m₀, hm₀⟩
    refine ⟨max 4 m₀, fun n hn => ?_⟩
    have hm1 := hm₀ n (le_trans (Nat.le_max_right _ _) hn)
    have hpow : (n + 1) ^ K ≤ (n + 2) ^ (K + 1) :=
      le_trans (Nat.pow_le_pow_left (Nat.le_succ _) K)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ K))
    have hmul : C * (n + 1) ^ K ≤ 4 * (C + 1) * (n + 2) ^ (K + 1) :=
      Nat.mul_le_mul (by clear * -; omega) hpow
    exact lt_of_le_of_lt hmul hm1
  rcases hpoly cw kw with ⟨n₀, hn₀⟩
  refine ⟨⟨n₀, hn₀⟩, fun T_capp hTc => ?_, ?_⟩
  · let C_np := cw + ct + 1
    let K_np := max kw kt
    rcases poly_lt_two_pow (C_np * 4 ^ K_np + 1) K_np with ⟨m₂, hm₂⟩
    refine ⟨2 * m₂ + 2, fun n hn => ?_⟩
    have hm_le : m₂ ≤ n / 2 := by clear * - hn; omega
    have hhalf := hm₂ (n / 2) hm_le
    have hn_le : n + 1 ≤ 4 * (n / 2 + 2) := by clear * -; omega
    have hpow_k : (n + 1) ^ K_np ≤ 4 ^ K_np * (n / 2 + 2) ^ K_np := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hn_le K_np
    have hsum_np : cw * (n + 1) ^ kw + ct * (n + 1) ^ kt ≤ C_np * (n + 1) ^ K_np := by
      have h1 : (n + 1) ^ kw ≤ (n + 1) ^ K_np := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
      have h2 : (n + 1) ^ kt ≤ (n + 1) ^ K_np := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
      have hmul1 : cw * (n + 1) ^ kw ≤ cw * (n + 1) ^ K_np := Nat.mul_le_mul_left cw h1
      have hmul2 : ct * (n + 1) ^ kt ≤ ct * (n + 1) ^ K_np := Nat.mul_le_mul_left ct h2
      dsimp only [C_np]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right_of_le (Nat.add_le_add hmul1 hmul2)
    have hfin : cw * (n + 1) ^ kw + ct * (n + 1) ^ kt < 2 ^ (n / 2) := by
      have hmul := Nat.mul_le_mul_left C_np hpow_k
      have h1 : C_np * (4 ^ K_np * (n / 2 + 2) ^ K_np) ≤
          (C_np * 4 ^ K_np + 1) * (n / 2 + 2) ^ K_np := by
        rw [← Nat.mul_assoc C_np]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact lt_of_le_of_lt (le_trans hsum_np (le_trans hmul h1)) hhalf
    exact lt_of_lt_of_le hfin (hTc n)
  · refine ⟨n₀, fun n hn Q W hQ hW => ?_⟩
    have hlt_len : Q.length < (wordsOfLen n).length := by
      rw [wordsOfLen_length]
      exact lt_of_le_of_lt hQ (hn₀ n hn)
    rcases exists_not_mem_of_nodup_length_lt (wordsOfLen_nodup n) hlt_len with ⟨q₀, hq₀_mem, hq₀_nmem⟩
    have hq₀_len : q₀.length = n := (mem_wordsOfLen_iff n q₀).mp hq₀_mem
    let idx₀ := wordIndex n q₀
    have hidx₀_lt : idx₀ < W.length := by
      rw [hW, ← wordsOfLen_length n]
      exact (wordPos_lt_and_getElem?_of_mem (wordsOfLen n) q₀ hq₀_mem).1
    let W' := W.set idx₀ (!OracleCircuit.lookup W idx₀)
    refine ⟨q₀, hq₀_mem, hq₀_nmem, W', by simp only [W', List.length_set, hW], ?_, ?_⟩
    · intro q hqQ hq_len
      have hne_q : q ≠ q₀ := fun heq => hq₀_nmem (heq ▸ hqQ)
      have hne_idx : wordIndex n q ≠ idx₀ := fun heq =>
        hne_q (wordIndex_inj_on_wordsOfLen n hq_len hq₀_len heq)
      dsimp only [OracleCircuit.lookup, W']
      rw [List.getElem?_set_ne hne_idx.symm]
    · dsimp only [OracleCircuit.lookup, W']
      rw [show wordIndex n q₀ = idx₀ from rfl, List.getElem?_set_self hidx₀_lt, Option.getD_some]
      intro h
      cases hval : W[idx₀]?.getD false <;> simp only [hval, Bool.not_false, Bool.not_true] at h <;> cases h

/-- Constructive (`[propext, Quot.sound]`) polynomial-witness verifier predicate (matching
`WilliamsComplexitySystem`'s abstract machine model without `BinaryMachine.evaluate` choice axioms). -/
def HasPolyWitnessVerifier (eval : OracleCircuit.Word → OracleCircuit.Word → Nat → Option Bool)
    (L : OracleCircuit.Word → Bool) : Prop :=
  ∃ cw kw ct kt : Nat, ∀ x : OracleCircuit.Word,
    L x = true ↔ ∃ w : OracleCircuit.Word,
      w.length = cw * (x.length + 1) ^ kw ∧
        eval x w (ct * (x.length + 1) ^ kt) = some true

/-- Any language `L` decided by a polynomial-witness verifier has witness and runtime bounds
strictly below the `2 ^ |x|` table witness size of `AcceptsTable` and strictly below any `2 ^ (|x| / 2)`
`CAPP` solver. -/
theorem polyWitnessVerifier_gap
    {eval : OracleCircuit.Word → OracleCircuit.Word → Nat → Option Bool}
    {L : OracleCircuit.Word → Bool} (hNP : HasPolyWitnessVerifier eval L)
    (T_capp : Nat → Nat) (hTc : ∀ n, 2 ^ (n / 2) ≤ T_capp n) :
    ∃ cw kw ct kt n₀ : Nat,
      (∀ x : OracleCircuit.Word, L x = true ↔ ∃ w : OracleCircuit.Word,
        w.length = cw * (x.length + 1) ^ kw ∧
          eval x w (ct * (x.length + 1) ^ kt) = some true) ∧
      (∀ n ≥ n₀, cw * (n + 1) ^ kw < 2 ^ n ∧
        cw * (n + 1) ^ kw + ct * (n + 1) ^ kt < T_capp n) := by
  rcases hNP with ⟨cw, kw, ct, kt, hp⟩
  rcases (nexp_vs_np_witness_size_barrier cw kw ct kt).1 with ⟨n₀, hn₀⟩
  rcases (nexp_vs_np_witness_size_barrier cw kw ct kt).2.1 T_capp hTc with ⟨n₁, hn₁⟩
  exact ⟨cw, kw, ct, kt, max n₀ n₁, hp, fun n hn =>
    ⟨hn₀ n (le_trans (Nat.le_max_left _ _) hn), hn₁ n (le_trans (Nat.le_max_right _ _) hn)⟩⟩

/-! ## Section 5 (`E10c = BARRIER`): Exact `TC^0` Polynomial-vs-Exponential Weight & `(2W+1)^s` State-Space Wall -/

/-! ### 5.1 Single `LTFGate` → Degree-1 `IntPTF` & Weight-Sum Linear Bounds -/

private theorem evalIntTermSumMask_cons_local (n : Nat) (t : IntSymTerm) (ts : List IntSymTerm)
    (mask : Nat) :
    evalIntTermSumMask n (t :: ts) mask =
      (if monomialMask n t.mask mask then t.weight else 0) + evalIntTermSumMask n ts mask := by
  have hsh : ∀ (us : List IntSymTerm) (init : Int),
      us.foldl (fun acc u => acc + if monomialMask n u.mask mask then u.weight else 0) init =
        init + evalIntTermSumMask n us mask := by
    intro us init
    induction us generalizing init with
    | nil => simp only [evalIntTermSumMask, List.foldl_nil, Int.add_zero]
    | cons u us ih =>
        unfold evalIntTermSumMask at ih ⊢
        rw [List.foldl_cons, ih (init + if monomialMask n u.mask mask then u.weight else 0),
          List.foldl_cons, Int.zero_add,
          ih (if monomialMask n u.mask mask then u.weight else 0), Int.add_assoc]
  unfold evalIntTermSumMask
  rw [List.foldl_cons, Int.zero_add]
  exact hsh ts _

private theorem evalIntTermSumMask_map_local {α : Type} (n : Nat) (l : List α)
    (f : α → IntSymTerm) (mask : Nat) :
    evalIntTermSumMask n (l.map f) mask =
      intSum l (fun a => if monomialMask n (f a).mask mask then (f a).weight else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, evalIntTermSumMask_cons_local, intSum_cons, ih]

/-- Compile a single `LTFGate n` into an equivalent degree-`1` `IntPTF n`. -/
def ltfToIntPTF {n : Nat} (g : LTFGate n) : IntPTF n where
  threshold := g.threshold
  terms := (List.finRange n).map (fun i => ⟨g.weights i, varMask n i.1⟩)
  deg := 1
  terms_wf := fun t ht => by
    rw [List.mem_map] at ht
    rcases ht with ⟨i, _, rfl⟩
    exact ⟨varMask_lt i.2, by rw [popcount_varMask i.2]⟩

/-- **Node `E10c` (Single `LTFGate` → Degree-1 `IntPTF`)**:
Any single linear threshold gate `g : LTFGate n` (arbitrary integer weights) compiles directly
to a degree-`1`, `n`-term `IntPTF n` computing `g.evalWord` on every `n`-bit input `mask < 2 ^ n`. -/
theorem ltfGate_to_intPTF_deg1 {n : Nat} (g : LTFGate n) :
    (ltfToIntPTF g).deg = 1 ∧
      (ltfToIntPTF g).terms.length = n ∧
      ∀ mask < 2 ^ n, (ltfToIntPTF g).evalMask mask = g.evalWord (maskToWord n mask) := by
  refine ⟨rfl, by rw [ltfToIntPTF, List.length_map, List.length_finRange], fun mask hmask => ?_⟩
  dsimp only [IntPTF.evalMask, ltfToIntPTF, LTFGate.evalWord, LTFGate.eval, LTFGate.weightedSum]
  rw [evalIntTermSumMask_map_local]
  have hcongr : intSum (List.finRange n)
      (fun a => if monomialMask n (varMask n a.1) mask then g.weights a else 0) =
      intSum (List.finRange n)
      (fun i => if wordAssignment (m := n) (maskToWord n mask) i then g.weights i else 0) := by
    apply intSum_congr
    intro i _
    have hm := monomialMask_varMask i.2 hmask
    have hwa : wordAssignment (m := n) (maskToWord n mask) i =
        OracleCircuit.lookup (maskToWord n mask) i.1 := rfl
    rw [hm, ← hwa]
  exact congrArg (fun v : Int => decide (g.threshold ≤ v)) hcongr

theorem ltfGate_weightedSum_abs_bound {n : Nat} (g : LTFGate n) (x : Fin n → Bool) :
    -(g.weightSum : Int) ≤ g.weightedSum x ∧ g.weightedSum x ≤ (g.weightSum : Int) := by
  dsimp only [LTFGate.weightedSum, LTFGate.weightSum]
  rw [← intSum_natCast, ← intSum_neg]
  refine ⟨intSum_le_intSum fun i _ => ?_, intSum_le_intSum fun i _ => ?_⟩
  · cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
    · simp only [↓reduceIte]
      cases hw : g.weights i with
      | ofNat k =>
          change -((k : Nat) : Int) ≤ ((k : Nat) : Int)
          omega
      | negSucc k =>
          change -(((k + 1 : Nat) : Int)) ≤ -(((k + 1 : Nat) : Int))
          omega
  · cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.natCast_nonneg _
    · simp only [↓reduceIte]
      cases hw : g.weights i with
      | ofNat k =>
          change ((k : Nat) : Int) ≤ ((k : Nat) : Int)
          omega
      | negSucc k =>
          change -(((k + 1 : Nat) : Int)) ≤ ((k + 1 : Nat) : Int)
          omega

/-! ### 5.2 `(2W + 1)^s` Weight-Profile & `2^s` Sign-Vector State Spaces (`boundedNatTuples`) -/

def boundedNatTuples (B : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s + 1 => (List.range B).flatMap (fun a => (boundedNatTuples B s).map (a :: ·))

private theorem list_flatMap_const_len {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [hf a List.mem_cons_self, ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)), Nat.add_comm]

theorem boundedNatTuples_length (B s : Nat) : (boundedNatTuples B s).length = B ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
      simp only [boundedNatTuples, Nat.pow_succ']
      rw [list_flatMap_const_len _ _ (B ^ s) (fun _ _ => by rw [List.length_map, ih]), List.length_range]

theorem mem_boundedNatTuples_iff (B : Nat) :
    ∀ (s : Nat) (t : List Nat), t ∈ boundedNatTuples B s ↔ t.length = s ∧ ∀ a ∈ t, a < B
  | 0, t => by
      simp only [boundedNatTuples, List.mem_singleton]
      constructor
      · intro h; subst h; exact ⟨rfl, fun _ h => nomatch h⟩
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | s + 1, t => by
      simp only [boundedNatTuples, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨a, ha, u, hu, rfl⟩
        have ih := (mem_boundedNatTuples_iff B s u).mp hu
        refine ⟨by rw [List.length_cons, ih.1], fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hbu
        · exact ha
        · exact ih.2 b hbu
      · rintro ⟨hlen, hlt⟩
        cases t with
        | nil => rw [List.length_nil] at hlen; omega
        | cons a u =>
            simp only [List.length_cons] at hlen
            have ha : a < B := hlt a List.mem_cons_self
            have hu := (mem_boundedNatTuples_iff B s u).mpr
              ⟨by omega, fun b hb => hlt b (List.mem_cons_of_mem _ hb)⟩
            exact ⟨a, ha, u, hu, rfl⟩

private theorem list_nodup_range_local : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      rw [List.range_succ]
      exact List.nodup_append.mpr
        ⟨list_nodup_range_local n, List.nodup_singleton n, fun x hx y hy hxy => by
          subst hxy
          have hx' : x < n := List.mem_range.mp hx
          have hy' : x = n := List.mem_singleton.mp hy
          omega⟩

private theorem list_nodup_flatMap_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ y, y ∈ f a₁ → y ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      obtain ⟨ha_nmem, has_nodup⟩ := List.nodup_cons.mp hl
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨hf a List.mem_cons_self, ih has_nodup (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun b₁ hb₁ b₂ hb₂ => hdisj b₁ (List.mem_cons_of_mem _ hb₁) b₂ (List.mem_cons_of_mem _ hb₂)), ?_⟩
      intro y hy₁ y' hy₂ heq
      subst heq
      rw [List.mem_flatMap] at hy₂
      rcases hy₂ with ⟨b, hb, hyb⟩
      have hne : a ≠ b := fun heq => ha_nmem (heq ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne y hy₁ hyb

theorem boundedNatTuples_nodup (B : Nat) : ∀ s : Nat, (boundedNatTuples B s).Nodup
  | 0 => List.nodup_singleton []
  | s + 1 => by
      apply list_nodup_flatMap_disjoint _ _ (list_nodup_range_local B)
      · intro a _
        exact (boundedNatTuples_nodup B s).map (fun _ _ h => List.cons.inj h |>.2)
      · intro a₁ _ a₂ _ hne y hy₁ hy₂
        rw [List.mem_map] at hy₁ hy₂
        rcases hy₁ with ⟨u₁, _, rfl⟩
        rcases hy₂ with ⟨u₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

def encodeTuple (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + B * encodeTuple B as

theorem encodeTuple_lt (B : Nat) :
    ∀ t : List Nat, (∀ a ∈ t, a < B) → encodeTuple B t < B ^ t.length
  | [], _ => Nat.zero_lt_one
  | a :: as, hlt => by
      have ha : a < B := hlt a List.mem_cons_self
      have ih := encodeTuple_lt B as (fun b hb => hlt b (List.mem_cons_of_mem _ hb))
      have hk1 : encodeTuple B as + 1 ≤ B ^ as.length := ih
      simp only [encodeTuple, List.length_cons, Nat.pow_succ']
      calc
        a + B * encodeTuple B as < B + B * encodeTuple B as := by omega
        _ = B * (encodeTuple B as + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ B * B ^ as.length := Nat.mul_le_mul_left B hk1

theorem encodeTuple_inj (B : Nat) :
    ∀ t₁ t₂ : List Nat, t₁.length = t₂.length →
      (∀ a ∈ t₁, a < B) → (∀ a ∈ t₂, a < B) →
      encodeTuple B t₁ = encodeTuple B t₂ → t₁ = t₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hlen, _, _, _ => by simp only [List.length_nil, List.length_cons] at hlen; omega
  | _ :: _, [], hlen, _, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | a₁ :: t₁, a₂ :: t₂, hlen, h₁, h₂, heq => by
      have ha₁ : a₁ < B := h₁ a₁ List.mem_cons_self
      have ha₂ : a₂ < B := h₂ a₂ List.mem_cons_self
      have hB : 0 < B := by omega
      simp only [encodeTuple] at heq
      have hmod : a₁ = a₂ := by
        have hm1 : (a₁ + B * encodeTuple B t₁) % B = a₁ := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁]
        have hm2 : (a₂ + B * encodeTuple B t₂) % B = a₂ := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₂]
        rw [← hm1, ← hm2, heq]
      subst hmod
      have htail_eq : encodeTuple B t₁ = encodeTuple B t₂ := by
        have hmul : B * encodeTuple B t₁ = B * encodeTuple B t₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hB hmul
      have ih := encodeTuple_inj B t₁ t₂ (by simp only [List.length_cons] at hlen; omega)
        (fun b hb => h₁ b (List.mem_cons_of_mem _ hb))
        (fun b hb => h₂ b (List.mem_cons_of_mem _ hb)) htail_eq
      rw [ih]

/-- Shifted integer weight-profile vector of `s` bottom-layer `LTFGate`s with `weightSum ≤ W`. -/
def ltfWeightProfile {n : Nat} (W : Nat) (gs : List (LTFGate n)) (w : OracleCircuit.Word) :
    List Nat :=
  gs.map (fun g => (g.weightedSum (wordAssignment (m := n) w) + (W : Int)).toNat)

/-- Binary sign-vector output profile of `s` bottom-layer `LTFGate`s. -/
def ltfSignVector {n : Nat} (gs : List (LTFGate n)) (w : OracleCircuit.Word) :
    OracleCircuit.Word :=
  gs.map (fun g => g.evalWord w)

theorem depth2_ltf_state_space_spec {n W : Nat} (C : Depth2MAJLTFCircuit n)
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W) :
    (boundedNatTuples (2 * W + 1) C.gates.length).length = (2 * W + 1) ^ C.gates.length ∧
      (wordsOfLen C.gates.length).length = 2 ^ C.gates.length ∧
      (∀ w : OracleCircuit.Word,
        ltfWeightProfile W C.gates w ∈ boundedNatTuples (2 * W + 1) C.gates.length ∧
          ltfSignVector C.gates w ∈ wordsOfLen C.gates.length ∧
          encodeTuple (2 * W + 1) (ltfWeightProfile W C.gates w) < (2 * W + 1) ^ C.gates.length) := by
  refine ⟨boundedNatTuples_length (2 * W + 1) C.gates.length, wordsOfLen_length C.gates.length,
    fun w => ?_⟩
  have hmem_wt : ltfWeightProfile W C.gates w ∈ boundedNatTuples (2 * W + 1) C.gates.length := by
    rw [mem_boundedNatTuples_iff]
    refine ⟨by simp [ltfWeightProfile], fun a ha => ?_⟩
    rw [ltfWeightProfile, List.mem_map] at ha
    rcases ha with ⟨g, hg, rfl⟩
    have hbd := ltfGate_weightedSum_abs_bound g (wordAssignment (m := n) w)
    have hWg := hW g hg
    omega
  have hmem_sgn : ltfSignVector C.gates w ∈ wordsOfLen C.gates.length := by
    rw [mem_wordsOfLen_iff]
    simp [ltfSignVector]
  have henc_lt : encodeTuple (2 * W + 1) (ltfWeightProfile W C.gates w) <
      (2 * W + 1) ^ C.gates.length := by
    have hprops := (mem_boundedNatTuples_iff (2 * W + 1) C.gates.length _).mp hmem_wt
    rw [← hprops.1]
    exact encodeTuple_lt (2 * W + 1) _ hprops.2
  exact ⟨hmem_wt, hmem_sgn, henc_lt⟩

/-! ### 5.3 Unconditional `TC^0` Barrier (`tc0_batch_eval_state_space_barrier`) & `G9b`/`E9c` Synthesis -/

/-- **Node `E10c = BARRIER` (Unconditional `TC^0` Polynomial-vs-Exponential Weight & `(2W+1)^s` Batch-Eval Wall)**:
Proves constructively (`[propext, Quot.sound]`) why Williams' `fastZetaNat` pipeline stalls at `TC^0`:
1. *(State-Space Explosion Past `2^n`)*: When `s` threshold gates of weights `≤ W` have
   `n ≤ s * floorLog2 (2 * W + 1)`, the exact weight-profile space size `(2 * W + 1) ^ s`
   is at least `2 ^ n` (and when `n ≤ s * ceilLog2 (2 * W + 1)`, `(2 * (2 * W + 1)) ^ s ≥ 2 ^ n`).
2. *(Injective Encoding Lower Bound)*: No injective encoding `enc : List Nat → Nat` of all
   `(2 * W + 1) ^ s` weight profiles (nor any `encSgn : OracleCircuit.Word → Nat` on the `2 ^ s`
   sign vectors) can map into `List.range K` for any `K < (2 * W + 1) ^ s` (resp. `K < 2 ^ s`).
3. *(`fastZetaNat` Speedup Wall)*: Any `AdmitsSymPlusBatchSAT` compilation whose monomial table
   size reaches the state-space wall `2 ^ n ≤ 2 ^ splitK n * M_bound n` fails `symPlusSatTime < 2 ^ n`
   (`symPlus_degree_monomial_barrier`).
4. *(`E9c` Parity Degree & Weight Wall)*: Single `LTFGate`s have degree `1`, whereas depth-2
   `Depth2MAJLTFCircuit` (`majMajParity n`) forces `IntPTF` degree `≥ n` (`parity_ptf_requires_degree_n`),
   unlocking all `sumChoose n n = 2 ^ n` monomials and triggering `symPlus_degree_monomial_barrier`.
5. *(`G9b` Depth-2 `TC^0` `IP_2` Size-Weight Exponential Wall)*: Every `Depth2MAJLTFCircuit (2 * n)`
   computing `ip2` with weights `≤ W` satisfies `2 ^ n ≤ (s + 1) ^ 2 * (2 * W + 1) ^ 2` and
   `2 ^ (n / 2) ≤ (s + 1) * (2 * W + 1)` (`ip2_depth2_tc0_exp_lower_bound`). -/
private theorem list_nodup_map_on_local {α β : Type} :
    ∀ (l : List α) (f : α → β), l.Nodup → (∀ x₁ ∈ l, ∀ x₂ ∈ l, f x₁ = f x₂ → x₁ = x₂) →
      (l.map f).Nodup
  | [], _, _, _ => by simp
  | a :: as, f, hnd, hinj => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, list_nodup_map_on_local as f has (fun x₁ hx₁ x₂ hx₂ =>
        hinj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂))⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hfab⟩
      exact ha ((hinj b (List.mem_cons_of_mem _ hb) a (by simp) hfab) ▸ hb)

private theorem list_length_le_of_inj_mem_local {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β) (hnd : xs.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys) (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  by_contra hlt
  have hlt' : ys.length < (xs.map f).length := by simp only [List.length_map]; omega
  rcases exists_not_mem_of_nodup_length_lt (list_nodup_map_on_local xs f hnd hinj) hlt' with
    ⟨z, hz_map, hz_nmem⟩
  rw [List.mem_map] at hz_map
  rcases hz_map with ⟨x, hx, rfl⟩
  exact hz_nmem (hmem x hx)

theorem tc0_batch_eval_state_space_barrier (n s W : Nat) :
    -- (1) State-space explosion thresholds past `2 ^ n`
    ((n ≤ s * floorLog2 (2 * W + 1) → 2 ^ n ≤ (2 * W + 1) ^ s) ∧
      (1 ≤ W → n ≤ s * ceilLog2 (2 * W + 1) → 2 ^ n ≤ (2 * (2 * W + 1)) ^ s) ∧
      (n ≤ s → 2 ^ n ≤ 2 ^ s)) ∧
    -- (2) Injectivity / pigeonhole lower bound on weight-profile & sign-vector encodings
    ((∀ (enc : List Nat → Nat) (K : Nat),
        (∀ t₁ ∈ boundedNatTuples (2 * W + 1) s, ∀ t₂ ∈ boundedNatTuples (2 * W + 1) s,
          enc t₁ = enc t₂ → t₁ = t₂) →
        (∀ t ∈ boundedNatTuples (2 * W + 1) s, enc t < K) →
        (2 * W + 1) ^ s ≤ K) ∧
      (∀ (encSgn : OracleCircuit.Word → Nat) (K : Nat),
        (∀ u₁ ∈ wordsOfLen s, ∀ u₂ ∈ wordsOfLen s, encSgn u₁ = encSgn u₂ → u₁ = u₂) →
        (∀ u ∈ wordsOfLen s, encSgn u < K) →
        2 ^ s ≤ K)) ∧
    -- (3) Naive `fastZetaNat` batch evaluator fails `< 2^n` once `2^n ≤ 2^(splitK n) * M_bound n`
    (∀ (splitK M_bound T_compile : Nat → Nat),
      2 ^ n ≤ 2 ^ splitK n * M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n) ∧
    -- (4) `E9c`: Single `LTFGate` = deg-1 `IntPTF`, vs depth-2 `MAJ ∘ LTF` parity degree-`n` & monomial/weight wall
    ((∀ g : LTFGate n, (ltfToIntPTF g).deg = 1) ∧
      ((majMajParity n).level1.length ≤ n + 1 ∧
        (∀ x : OracleCircuit.Word, x.length = n →
          (majMajParity n).eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
        (∀ P : IntPTF n,
          (∀ x : OracleCircuit.Word, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) →
          n ≤ P.deg)) ∧
      (PNP.AC0ParityLowerBound.sumChoose n n = 2 ^ n) ∧
      (∀ (M W_b b : Nat), W_b < 2 ^ b → M * (n + b) + (M * W_b + 1) < 2 ^ n →
        ∃ T ∈ wordsOfLen (2 ^ n),
          ¬∃ C : SymPlusCircuit n, C.terms.length ≤ M ∧ C.weightBound ≤ W_b ∧
            (List.range (2 ^ n)).map C.evalMask = T)) ∧
    -- (5) `G9b`: Depth-2 `TC^0` `IP_2` exponential `(s + 1) * (2W + 1)` wall
    (∀ C : Depth2MAJLTFCircuit (2 * n), (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
      2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro hn
    have h2 : 2 ^ floorLog2 (2 * W + 1) ≤ 2 * W + 1 :=
      two_pow_floorLog2_le (2 * W + 1) (Nat.succ_pos _)
    have hpow := Nat.pow_le_pow_left h2 s
    rw [← Nat.pow_mul, Nat.mul_comm _ s] at hpow
    exact le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) hn) hpow
  · intro hW hn
    have hceil : 2 ^ ceilLog2 (2 * W + 1) ≤ 2 * (2 * W + 1) := by
      have hne : ¬ (2 * W + 1 ≤ 1) := by clear * - hW; omega
      simp only [ceilLog2, hne, ↓reduceIte, Nat.pow_succ, Nat.mul_two]
      have h2 := two_pow_floorLog2_le (2 * W + 1 - 1) (by clear * - hW; omega)
      clear * - h2; omega
    have hpow := Nat.pow_le_pow_left hceil s
    rw [← Nat.pow_mul, Nat.mul_comm _ s] at hpow
    exact le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) hn) hpow
  · intro hn
    exact Nat.pow_le_pow_right (Nat.succ_pos 1) hn
  · intro enc K hinj hlt
    rw [← boundedNatTuples_length (2 * W + 1) s]
    have hlen := list_length_le_of_inj_mem_local enc (boundedNatTuples_nodup (2 * W + 1) s)
      (fun t ht => List.mem_range.mpr (hlt t ht)) hinj
    rwa [List.length_range] at hlen
  · intro encSgn K hinj hlt
    rw [← wordsOfLen_length s]
    have hlen := list_length_le_of_inj_mem_local encSgn (wordsOfLen_nodup s)
      (fun u hu => List.mem_range.mpr (hlt u hu)) hinj
    rwa [List.length_range] at hlen
  · intro splitK M_bound T_compile hle
    exact ((symPlus_degree_monomial_barrier n).2.2.2.2.2 (fun _ => 0) (fun _ => 0) splitK M_bound T_compile hle).1
  · intro g
    exact (ltfGate_to_intPTF_deg1 g).1
  · exact (symPlus_degree_monomial_barrier n).2.2.1
  · exact (symPlus_degree_monomial_barrier n).2.1
  · exact (symPlus_degree_monomial_barrier n).2.2.2.1
  · intro C hW hcomp
    exact ip2_depth2_tc0_exp_lower_bound n W C hW hcomp

/-! ### 5.4 Top-Level Level-10 Node `E10` Chokepoint-1 Synthesis (`e10_chokepoint1_acc0_vs_tc0_synthesis`) -/

/-- **Top-Level Level-10 Node `E10` Synthesis Theorem (`e10_chokepoint1_acc0_vs_tc0_synthesis`)**:
Synthesizes all three falsifiable pillars of Chokepoint 1 (`[propext, Quot.sound]`):
- **`E10a`**: Multi-layer `ACC^0[m]` (`m ≥ 1`, composite or prime-power, arbitrary depth `d`) compiles
  constructively to `SymPlusCircuit` (`acc0_to_symPlus_sound` and `acc0_primePower_representsMod_sound`),
  directly closing `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound` (and its `O(1)`-advice extension).
- **`E10b`**: `fastZetaNat` batch evaluation yields exact `< 2^n / poly(n)`-time `CAPP`
  (`symPlus_batch_implies_fasterThanBruteForceCAPP`), alongside the `NEXP`-vs-`NP` witness-size and
  query-blindspot barrier (`nexp_vs_np_witness_size_barrier`).
- **`E10c = BARRIER`**: Unconditional `TC^0` barrier (`tc0_batch_eval_state_space_barrier`) showing
  single `LTFGate`s are degree-1 `IntPTF`s while depth-2 `MAJ ∘ LTF` induces a `(2 * W + 1) ^ s`
  weight-profile and `2 ^ s` sign-vector state-space wall hitting `E9c` (`parity_ptf_requires_degree_n`,
  `symPlus_degree_monomial_barrier`) and `G9b` (`ip2_depth2_tc0_exp_lower_bound`). -/
theorem e10_chokepoint1_acc0_vs_tc0_synthesis (n s W : Nat) :
    -- E10a: Composite & prime-power multi-layer ACC^0[m] -> SYM^+ compilation + Williams NEXP closure
    ((∀ {m : Nat}, 1 ≤ m → ∀ C : ACC0Circuit m,
        let Csym := compileACC0Composite m C
        Csym.deg = (acc0CompositeBound m (acc0MaxBoolFanIn C.gates) (acc0MaxModFanIn C.gates) (acc0Depth C.gates)).deg ∧
        Csym.terms.length ≤ (acc0CompositeBound m (acc0MaxBoolFanIn C.gates) (acc0MaxModFanIn C.gates) (acc0Depth C.gates)).len ∧
        (∀ mask < 2 ^ C.varCount, Csym.evalMask mask = C.eval (maskToWord C.varCount mask))) ∧
      (WilliamsComplexitySystem →
        ∀ {p e d_cap b_cap c_S k_S c_D k_D c_acc k_acc c_T k_T : Nat},
        IsPrimeNat p → 1 ≤ e →
        ∀ {S D_bound S_acc T_compile : Nat → Nat},
        (∀ k, S k ≤ c_S * (k + 2) ^ k_S) →
        (∀ k, D_bound k ≤ c_D * (k + 2) ^ k_D) →
        (∀ k, S_acc k ≤ c_acc * (k + 2) ^ k_acc) →
        (∀ k, T_compile k ≤ c_T * (k + 2) ^ k_T) →
        (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) →
        (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
        MultiLayerACC0SimSpec p e D_bound S_acc d_cap b_cap → False)) ∧
    -- E10b: fastZetaNat -> FasterThanBruteForceCAPP + NEXP-vs-NP witness-size barrier
    ((∀ {S D_bound splitK M_bound T_compile : Nat → Nat},
        AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
        (∃ n₀ : Nat, ∀ k ≥ n₀,
          (S k + symPlusSatTime splitK M_bound T_compile k + D_bound k + k + 1) *
            (k + 1) * (k + 1) < 2 ^ k) →
        Nonempty (FasterThanBruteForceCAPP D_bound (symPlusSatTime splitK M_bound T_compile))) ∧
      (∀ cw kw ct kt : Nat,
        (∃ n₀ : Nat, ∀ k ≥ n₀, cw * (k + 1) ^ kw < 2 ^ k) ∧
        (∀ T_capp : Nat → Nat, (∀ k, 2 ^ (k / 2) ≤ T_capp k) →
          ∃ n₁ : Nat, ∀ k ≥ n₁, cw * (k + 1) ^ kw + ct * (k + 1) ^ kt < T_capp k))) ∧
    -- E10c = BARRIER: Unconditional TC^0 (2W+1)^s state-space wall, E9c & G9b
    ((n ≤ s * floorLog2 (2 * W + 1) → 2 ^ n ≤ (2 * W + 1) ^ s) ∧
      (∀ C : Depth2MAJLTFCircuit (2 * n), (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      (∀ P : IntPTF n,
        (∀ x : OracleCircuit.Word, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) →
        n ≤ P.deg)) := by
  refine ⟨⟨fun hm C => ?_, fun sys {p e _ _ _ _ _ _ _ _ _ _} hp he {S D_bound S_acc T_compile} hS hD hAcc hT hEasy hDef sim => ?_⟩,
    ⟨fun hBatch hFast => symPlus_batch_implies_fasterThanBruteForceCAPP hBatch hFast,
      fun cw kw ct kt => ⟨(nexp_vs_np_witness_size_barrier cw kw ct kt).1,
        (nexp_vs_np_witness_size_barrier cw kw ct kt).2.1⟩⟩,
    ⟨(tc0_batch_eval_state_space_barrier n s W).1.1,
      fun C hW hcomp => ((tc0_batch_eval_state_space_barrier n s W).2.2.2.2 C hW hcomp).2,
      (tc0_batch_eval_state_space_barrier n s W).2.2.2.1.2.1.2.2⟩⟩
  · have hsnd := acc0_to_symPlus_sound hm C
    exact ⟨hsnd.1, hsnd.2.2.1, hsnd.2.2.2⟩
  · exact williams_multiLayer_acc0_implies_nexp_lower_bound sys hp he hS hD hAcc hT hEasy hDef sim

end PNP.WilliamsTC0AndNonUniformBarrier
