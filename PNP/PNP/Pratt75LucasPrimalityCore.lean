/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Lucas Primality Criterion and Binary Modular Exponentiation (Pratt 1975, Core I)

This module formalizes the number-theoretic foundation of Vaughan R. Pratt,
*"Every Prime Has a Succinct Certificate"*, *SIAM Journal on Computing* 4(3):214–220 (1975),
`doi:10.1137/0204018`.

## Contents

1. **Computable Binary Repeated-Squaring Modular Exponentiation (`modPowMod`)**:
   - Exact functional correctness `modPowMod a e m = a ^ e % m`.
   - Exact modular-multiplication counter `modPowMults e ≤ 2 * (Nat.log 2 e + 1)`.
   - Schoolbook bit-operation cost model `modPowBitOps e m`.
2. **Lucas Converse of Fermat's Little Theorem (`pratt75_lucas_primality_criterion`)**:
   - Soundness (`pratt75_lucas_sound`): any `p ≥ 2` admitting a Lucas witness `a` with
     `a^(p - 1) ≡ 1 [MOD p]` and `a^((p - 1) / q) ≢ 1 [MOD p]` for all primes `q ∣ (p - 1)`
     has multiplicative unit order `p - 1` in `(ZMod p)ˣ`, hence `φ(p) = p - 1`, hence
     `Nat.Prime p`.
   - Completeness (`pratt75_lucas_complete`): every prime `p` has cyclic unit group `(ZMod p)ˣ`
     of order `p - 1`, whose generator provides a valid Lucas witness `1 ≤ a < p`.
3. **Factorization-List Reduction & Pocklington Partial-Factorization Criterion**:
   - Checking only the prime bases appearing in a prime factorization `p - 1 = ∏ qᵢ^{eᵢ}`
     suffices for Lucas soundness.
   - Pocklington's partial-factorization theorem (`pratt75_pocklington_core`): factoring
     `p - 1 = F · R` with `p ≤ F²` already certifies `Nat.Prime p`.
-/

namespace PNP.Pratt75

/-! ## Section 1: Binary Repeated-Squaring Modular Exponentiation -/

/-- Computes `a ^ e % m` by binary repeated squaring. -/
def modPowMod (a e m : ℕ) : ℕ :=
  if e = 0 then
    1 % m
  else
    let half := modPowMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- Exact number of modular multiplications executed by `modPowMod a e m`. -/
def modPowMults (e : ℕ) : ℕ :=
  if e = 0 then
    0
  else
    modPowMults (e / 2) + if e % 2 = 0 then 1 else 2

/-- Schoolbook bit-operation count for `modPowMod a e m`, charging `(⌊log₂ m⌋ + 2)²`
bit operations per modular multiplication. -/
def modPowBitOps (e m : ℕ) : ℕ :=
  modPowMults e * (Nat.log 2 m + 2) ^ 2

/-- `modPowMod a e m` computes `a ^ e % m` for all natural numbers `a`, `e`, `m`. -/
theorem modPowMod_eq (a e m : ℕ) : modPowMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold modPowMod
    split_ifs with he0 hpar
    · subst he0
      simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have hih := ih (e / 2) hlt
      rw [hih]
      have heq : 2 * (e / 2) = e := by omega
      calc
        (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m
            = (a ^ (e / 2) * a ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = a ^ (2 * (e / 2)) % m := by rw [two_mul, pow_add]
        _ = a ^ e % m := by rw [heq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have hih := ih (e / 2) hlt
      rw [hih]
      have heq : 2 * (e / 2) + 1 = e := by omega
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (e / 2) * a ^ (e / 2) % m := by
        rw [← Nat.mul_mod]
      calc
        ((a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m * (a % m)) % m
            = (a ^ (e / 2) * a ^ (e / 2) % m * (a % m)) % m := by rw [hsq]
        _ = (a ^ (e / 2) * a ^ (e / 2) * a) % m := by rw [← Nat.mul_mod]
        _ = a ^ (2 * (e / 2) + 1) % m := by rw [pow_succ, two_mul, pow_add]
        _ = a ^ e % m := by rw [heq]

/-- Repeated squaring uses at most `2 * (Nat.log 2 e + 1)` modular multiplications. -/
theorem modPowMults_le (e : ℕ) : modPowMults e ≤ 2 * (Nat.log 2 e + 1) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold modPowMults
    split_ifs with he0 hpar
    · omega
    · by_cases he1 : e = 1
      · omega
      · have hge2 : 2 ≤ e := by omega
        have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by decide)
        have hih := ih (e / 2) hlt
        have hlog : Nat.log 2 e = Nat.log 2 (e / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hge2
        omega
    · by_cases he1 : e = 1
      · subst he1
        simp [modPowMults]
      · have hge2 : 2 ≤ e := by omega
        have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by decide)
        have hih := ih (e / 2) hlt
        have hlog : Nat.log 2 e = Nat.log 2 (e / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hge2
        omega

/-- `modPowMults` is monotone on powers of two / bounded by `2 * (Nat.log 2 B + 1)` when `e ≤ B`. -/
theorem modPowMults_le_of_le {e B : ℕ} (h : e ≤ B) :
    modPowMults e ≤ 2 * (Nat.log 2 B + 1) := by
  have h1 := modPowMults_le e
  have h2 : Nat.log 2 e ≤ Nat.log 2 B := Nat.log_mono_right h
  omega

/-- Bit-operation upper bound for `modPowBitOps e m`. -/
theorem modPowBitOps_le (e m : ℕ) :
    modPowBitOps e m ≤ 2 * (Nat.log 2 e + 1) * (Nat.log 2 m + 2) ^ 2 := by
  unfold modPowBitOps
  exact Nat.mul_le_mul_right _ (modPowMults_le e)

/-- For modulus `m > 1`, `modPowMod a e m = 1` holds iff `a ^ e ≡ 1 [MOD m]`. -/
theorem modPowMod_eq_one_iff {a e m : ℕ} (hm : 1 < m) :
    modPowMod a e m = 1 ↔ a ^ e ≡ 1 [MOD m] := by
  rw [modPowMod_eq, Nat.ModEq, Nat.mod_eq_of_lt hm]

/-! ## Section 2: Lucas Primality Criterion (Converse of Fermat's Little Theorem) -/

/-- A Lucas primality witness for `p` is an integer `a` with `1 ≤ a < p` such that
`a^(p - 1) ≡ 1 [MOD p]` and `a^((p - 1) / q) ≢ 1 [MOD p]` for every prime divisor `q` of `p - 1`. -/
def IsLucasWitness (p a : ℕ) : Prop :=
  1 ≤ a ∧ a < p ∧ a ^ (p - 1) ≡ 1 [MOD p] ∧
    ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → ¬ (a ^ ((p - 1) / q) ≡ 1 [MOD p])

/-- If `a ^ k ≡ 1 [MOD p]` with `k ≥ 1`, then `a` and `p` are coprime. -/
theorem coprime_of_pow_modEq_one {p a k : ℕ} (hk : 1 ≤ k) (hpow : a ^ k ≡ 1 [MOD p]) :
    Nat.Coprime a p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd_a : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
  have hd_p : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  have hd_pow : Nat.gcd a p ∣ a ^ k := dvd_pow hd_a (by omega)
  have hmod : a ^ k ≡ 1 [MOD Nat.gcd a p] := hpow.of_dvd hd_p
  have h1 : 1 % Nat.gcd a p = 0 := by
    rw [← hmod, Nat.dvd_iff_mod_eq_zero.mp hd_pow]
  exact Nat.dvd_one.mp (Nat.dvd_iff_mod_eq_zero.mpr h1)

/-- For `p ≥ 2`, a natural number satisfies `φ(p) = p - 1` iff `p` is prime. -/
theorem prime_iff_totient_eq_pred {p : ℕ} (hp : 2 ≤ p) :
    Nat.Prime p ↔ Nat.totient p = p - 1 := by
  constructor
  · exact Nat.totient_prime
  · intro htot
    by_contra hnp
    have hge : 1 < p := by omega
    obtain ⟨d, hd_dvd, hd_gt1, hd_lt⟩ : ∃ d, d ∣ p ∧ 1 < d ∧ d < p := by
      have hmin := Nat.minFac_dvd p
      have hmin_prime := Nat.minFac_prime (by omega : p ≠ 1)
      have hmin_ne : p.minFac ≠ p := fun heq => hnp (heq ▸ hmin_prime)
      have hmin_le : p.minFac ≤ p := Nat.le_of_dvd (by omega) hmin
      exact ⟨p.minFac, hmin, hmin_prime.one_lt, lt_of_le_of_ne hmin_le hmin_ne⟩
    have hnotcop_d : ¬ Nat.Coprime p d := by
      intro hcop
      have := hcop.gcd_eq_one
      rw [Nat.gcd_eq_right hd_dvd] at this
      omega
    have hnotcop_0 : ¬ Nat.Coprime p 0 := by
      simp [Nat.coprime_zero_right]
      omega
    have hsub : (Finset.filter (Nat.Coprime p) (Finset.range p)) ⊆
        ((Finset.range p).erase 0).erase d := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_erase, Finset.mem_range]
      refine ⟨?_, ?_, hx.1⟩
      · intro hxd; exact hnotcop_d (hxd ▸ hx.2)
      · intro hx0; exact hnotcop_0 (hx0 ▸ hx.2)
    have hcard_le := Finset.card_le_card hsub
    have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hd_mem : d ∈ (Finset.range p).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hd_lt⟩
    rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard_le
    change Nat.totient p ≤ p - 1 - 1 at hcard_le
    omega

/-- Any Lucas witness `a` for `p ≥ 2` yields a unit in `(ZMod p)ˣ` of exact order `p - 1`. -/
theorem pratt75_lucas_orderOf_eq {p a : ℕ} (hp : 2 ≤ p) (hw : IsLucasWitness p a) :
    ∃ hcop : Nat.Coprime a p, orderOf (ZMod.unitOfCoprime a hcop) = p - 1 := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨_, _, hfermat, hno_sub⟩ := hw
  have hcop : Nat.Coprime a p := coprime_of_pow_modEq_one (by omega) hfermat
  refine ⟨hcop, ?_⟩
  set u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow_iff : ∀ k : ℕ, u ^ k = 1 ↔ a ^ k ≡ 1 [MOD p] := by
    intro k
    constructor
    · intro h
      have hcast : ((u ^ k : (ZMod p)ˣ) : ZMod p) = (1 : ZMod p) := by rw [h]; rfl
      simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime] at hcast
      rw [← Nat.cast_pow, ← Nat.cast_one] at hcast
      exact (ZMod.natCast_eq_natCast_iff (a ^ k) 1 p).mp hcast
    · intro h
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime]
      rw [← Nat.cast_pow, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff (a ^ k) 1 p).mpr h
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one ((hu_pow_iff (p - 1)).mpr hfermat)
  have hle : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hlt : orderOf u < p - 1 := lt_of_le_of_ne hle hne
  have hpos_ord : 0 < orderOf u := orderOf_pos u
  obtain ⟨m, hm⟩ := hdvd
  have hm_gt1 : 1 < m := by nlinarith
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd ⟨orderOf u, by rw [hm, mul_comm]⟩
  obtain ⟨r, hr⟩ := hq_dvd
  have hord_dvd_div : orderOf u ∣ (p - 1) / q := by
    have hmul : (p - 1) / q = orderOf u * r := by
      rw [hm, hr]
      have : orderOf u * (q * r) = q * (orderOf u * r) := by ring
      rw [this, Nat.mul_div_cancel_left _ hq_prime.pos]
    exact ⟨r, hmul⟩
  have hpow_one : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
  exact hno_sub q hq_prime hq_dvd_pm1 ((hu_pow_iff ((p - 1) / q)).mp hpow_one)

/-- **Lucas Primality Soundness (`pratt75_lucas_sound`)**: If `p ≥ 2` has a Lucas witness `a`,
then `p` is prime. -/
theorem pratt75_lucas_sound {p a : ℕ} (hp : 2 ≤ p) (hw : IsLucasWitness p a) :
    Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hcop, hord⟩ := pratt75_lucas_orderOf_eq hp hw
  set u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient] at hdvd_card
  have htot_pos : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
  have hge : p - 1 ≤ Nat.totient p := Nat.le_of_dvd htot_pos hdvd_card
  have hle : Nat.totient p ≤ p - 1 := by
    have hlt := Nat.totient_lt p (by omega)
    omega
  exact (prime_iff_totient_eq_pred hp).mpr (le_antisymm hle hge)

/-- **Lucas Primality Completeness (`pratt75_lucas_complete`)**: Every prime `p` admits a Lucas
witness `a` (namely, a primitive root modulo `p` from the cyclicity of `(ZMod p)ˣ`). -/
theorem pratt75_lucas_complete {p : ℕ} (hp : Nat.Prime p) :
    ∃ a : ℕ, IsLucasWitness p a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set a : ℕ := ((g : ZMod p)).val
  have ha_lt : a < p := ZMod.val_lt _
  have ha_ne0 : (g : ZMod p) ≠ 0 := Units.ne_zero g
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    apply ha_ne0
    have hcast : ((a : ℕ) : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
    rw [ha0, Nat.cast_zero] at hcast
    exact hcast.symm
  have hpow_iff : ∀ k : ℕ, a ^ k ≡ 1 [MOD p] ↔ (p - 1) ∣ k := by
    intro k
    rw [← hord, orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      have hcast : ((a : ℕ) : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
      rw [← hcast, ← Nat.cast_pow, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff (a ^ k) 1 p).mpr h
    · intro h
      have hcast : ((g ^ k : (ZMod p)ˣ) : ZMod p) = (1 : ZMod p) := by rw [h]; rfl
      simp only [Units.val_pow_eq_pow_val] at hcast
      have hag : ((a : ℕ) : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
      rw [← hag, ← Nat.cast_pow, ← Nat.cast_one] at hcast
      exact (ZMod.natCast_eq_natCast_iff (a ^ k) 1 p).mp hcast
  refine ⟨a, ha_pos, ha_lt, (hpow_iff (p - 1)).mpr (dvd_refl _), ?_⟩
  intro q hq hqdvd hcontra
  have hdvd : (p - 1) ∣ (p - 1) / q := (hpow_iff ((p - 1) / q)).mp hcontra
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hdiv_pos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hpm1_pos hqdvd) hq.pos
  have hdiv_lt : (p - 1) / q < p - 1 := Nat.div_lt_self hpm1_pos hq.one_lt
  exact absurd (Nat.le_of_dvd hdiv_pos hdvd) (not_le_of_gt hdiv_lt)

/-- **Pratt (1975) Lucas Primality Criterion**: An integer `p ≥ 2` is prime if and only if it
admits a Lucas witness `a`. -/
theorem pratt75_lucas_primality_criterion {p : ℕ} (hp : 2 ≤ p) :
    Nat.Prime p ↔ ∃ a : ℕ, IsLucasWitness p a :=
  ⟨pratt75_lucas_complete, fun ⟨_, hw⟩ => pratt75_lucas_sound hp hw⟩

/-! ## Section 3: Factorization-List Reduction & Pocklington Partial-Factorization Criterion -/

/-- Product `∏ (q, e) ∈ fs, q ^ e` of a list of `(base, exponent)` pairs. -/
def factorProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * factorProd rest

/-- Every prime dividing `factorProd fs`, when all bases in `fs` are prime, appears as a base
in `fs`. -/
theorem prime_mem_of_dvd_factorProd {fs : List (ℕ × ℕ)} {q : ℕ}
    (hall : ∀ qe ∈ fs, Nat.Prime qe.1) (hq : Nat.Prime q) (hdvd : q ∣ factorProd fs) :
    ∃ e : ℕ, (q, e) ∈ fs := by
  induction fs with
  | nil =>
    simp [factorProd] at hdvd
    exact absurd hdvd hq.ne_one
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩
    simp only [factorProd] at hdvd
    rcases hq.dvd_mul.mp hdvd with hpow | htl
    · have hb_prime : Nat.Prime b := hall (b, e) (by simp)
      have hqb : q ∣ b := hq.dvd_of_dvd_pow hpow
      have heq : q = b := (Nat.prime_dvd_prime_iff_eq hq hb_prime).mp hqb
      exact ⟨e, by simp [heq]⟩
    · have hall_tl : ∀ qe ∈ tl, Nat.Prime qe.1 := fun qe hmem => hall qe (by simp [hmem])
      obtain ⟨e', he'⟩ := ih hall_tl htl
      exact ⟨e', by simp [he']⟩

/-- Soundness from a certified prime factorization list of `p - 1`: it suffices to test
`a ^ ((p - 1) / q) ≢ 1 [MOD p]` only on the bases `q` listed in `fs`. -/
theorem pratt75_lucas_sound_of_factorList {p a : ℕ} {fs : List (ℕ × ℕ)}
    (hp : 2 ≤ p) (ha1 : 1 ≤ a) (hal : a < p)
    (hprod : factorProd fs = p - 1)
    (hprimes : ∀ qe ∈ fs, Nat.Prime qe.1)
    (hfermat : a ^ (p - 1) ≡ 1 [MOD p])
    (hchecks : ∀ qe ∈ fs, ¬ (a ^ ((p - 1) / qe.1) ≡ 1 [MOD p])) :
    Nat.Prime p := by
  apply pratt75_lucas_sound hp
  refine ⟨ha1, hal, hfermat, ?_⟩
  intro q hq hqdvd
  rw [← hprod] at hqdvd
  obtain ⟨e, hmem⟩ := prime_mem_of_dvd_factorProd hprimes hq hqdvd
  exact hchecks (q, e) hmem

/-- **Pocklington's Partial-Factorization Criterion (`pratt75_pocklington_core`)**:
If `p ≥ 2`, `F ∣ (p - 1)` with `p ≤ F ^ 2`, and `a` satisfies `a ^ (p - 1) ≡ 1 [MOD p]` together
with `Nat.Coprime (a ^ ((p - 1) / q) - 1) p` for every prime `q ∣ F`, then `p` is prime. -/
theorem pratt75_pocklington_core {p F a : ℕ}
    (hp : 2 ≤ p) (hF_pos : 1 ≤ F) (hF_dvd : F ∣ p - 1) (hF_sq : p ≤ F ^ 2)
    (hfermat : a ^ (p - 1) ≡ 1 [MOD p])
    (hcop_sub : ∀ q : ℕ, Nat.Prime q → q ∣ F → Nat.Coprime (a ^ ((p - 1) / q) - 1) p) :
    Nat.Prime p := by
  -- Step 1: Every prime divisor `r` of `p` satisfies `F ∣ r - 1`, hence `F < r`.
  have hprime_dvd_gt : ∀ r : ℕ, Nat.Prime r → r ∣ p → F < r := by
    intro r hr hr_dvd
    have : Fact r.Prime := ⟨hr⟩
    have hfermat_r : a ^ (p - 1) ≡ 1 [MOD r] := hfermat.of_dvd hr_dvd
    have hcop_ar : Nat.Coprime a r := coprime_of_pow_modEq_one (by omega) hfermat_r
    set u : (ZMod r)ˣ := ZMod.unitOfCoprime a hcop_ar
    have hu_pow_iff : ∀ k : ℕ, u ^ k = 1 ↔ a ^ k ≡ 1 [MOD r] := by
      intro k
      constructor
      · intro h
        have hcast : ((u ^ k : (ZMod r)ˣ) : ZMod r) = (1 : ZMod r) := by rw [h]; rfl
        simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime] at hcast
        rw [← Nat.cast_pow, ← Nat.cast_one] at hcast
        exact (ZMod.natCast_eq_natCast_iff (a ^ k) 1 r).mp hcast
      · intro h
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime]
        rw [← Nat.cast_pow, ← Nat.cast_one]
        exact (ZMod.natCast_eq_natCast_iff (a ^ k) 1 r).mpr h
    have hdvd_pm1 : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one ((hu_pow_iff (p - 1)).mpr hfermat_r)
    have hdvd_rm1 : orderOf u ∣ r - 1 := by
      have h := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hr] at h
    -- Show `F ∣ orderOf u` by comparing prime-power valuations `q ^ k`.
    have hF_dvd_ord : F ∣ orderOf u := by
      have hord_ne : orderOf u ≠ 0 := (orderOf_pos u).ne'
      have hF_ne : F ≠ 0 := by omega
      rw [← Nat.factorization_le_iff_dvd hF_ne hord_ne]
      intro q
      by_cases hq_dvd_F : q ∣ F
      · by_cases hq_prime : Nat.Prime q
        · by_contra hlt_val
          have hlt : (orderOf u).factorization q < F.factorization q := by omega
          have hF_le_pm1 : F.factorization q ≤ (p - 1).factorization q :=
            (Nat.factorization_le_iff_dvd hF_ne (by omega)).mpr hF_dvd q
          -- Hence `orderOf u ∣ (p - 1) / q`.
          have hord_dvd_div : orderOf u ∣ (p - 1) / q := by
            have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd_F hF_dvd
            have hdiv_ne : (p - 1) / q ≠ 0 := by
              have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq_dvd_pm1
              exact (Nat.div_pos hle hq_prime.pos).ne'
            rw [← Nat.factorization_le_iff_dvd hord_ne hdiv_ne]
            intro s
            rw [Nat.factorization_div hq_dvd_pm1, Finsupp.tsub_apply,
              Nat.Prime.factorization hq_prime, Finsupp.single_apply]
            have hle_s := (Nat.factorization_le_iff_dvd hord_ne (by omega)).mpr hdvd_pm1 s
            split_ifs with hsq
            · subst hsq; omega
            · omega
          have hu_sub : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
          have ha_sub : a ^ ((p - 1) / q) ≡ 1 [MOD r] := (hu_pow_iff ((p - 1) / q)).mp hu_sub
          have ha_pos : 1 ≤ a ^ ((p - 1) / q) := by
            have ha0 : a ≠ 0 := by
              intro h0
              have hg := hcop_ar.gcd_eq_one
              rw [h0, Nat.gcd_zero_left] at hg
              exact hr.ne_one hg
            exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero ha0)
          have hr_dvd_sub : r ∣ a ^ ((p - 1) / q) - 1 :=
            (Nat.modEq_iff_dvd' ha_pos).mp ha_sub.symm
          have hcop_q : Nat.Coprime (a ^ ((p - 1) / q) - 1) p := hcop_sub q hq_prime hq_dvd_F
          have hr_dvd_1 : r ∣ 1 := by
            have h := Nat.dvd_gcd hr_dvd_sub hr_dvd
            rwa [hcop_q.gcd_eq_one] at h
          exact hr.not_dvd_one hr_dvd_1
        · simp [Nat.factorization_eq_zero_of_not_prime _ hq_prime]
      · simp [Nat.factorization_eq_zero_of_not_dvd hq_dvd_F]
    have hF_dvd_rm1 : F ∣ r - 1 := dvd_trans hF_dvd_ord hdvd_rm1
    have hrm1_pos : 0 < r - 1 := by have := hr.two_le; omega
    have hF_le : F ≤ r - 1 := Nat.le_of_dvd hrm1_pos hF_dvd_rm1
    omega
  -- Step 2: If `p` is composite, its smallest prime factor satisfies `r² ≤ p ≤ F²`, contradiction.
  by_contra hnp
  have hr_prime : Nat.Prime p.minFac := Nat.minFac_prime (by omega)
  have hr_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hr_gt : F < p.minFac := hprime_dvd_gt p.minFac hr_prime hr_dvd
  have hr_sq_le : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : F ^ 2 < p.minFac ^ 2 := Nat.pow_lt_pow_left hr_gt (by decide)
  omega

end PNP.Pratt75
