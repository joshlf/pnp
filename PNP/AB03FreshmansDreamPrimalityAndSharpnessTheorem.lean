/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AB03SmallFieldCRTPITCore
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agrawal–Biswas (2003): Polynomial Freshman's Dream Primality, CRT Witness Bound, and Sharpness

This module formalizes the primality-testing half of Manindra Agrawal and Somenath Biswas,
*"Primality and Identity Testing via Chinese Remaindering"*, *Journal of the ACM* **50**(4):429–443
(2003), `doi:10.1145/792538.792540` (conference version: FOCS '99,
`doi:10.1109/sffcs.1999.814592`), together with a proved computable dense modular polynomial
engine, sharpness separations, and kernel-checked `decide` witnesses.

## Main Components

1. **Exact Polynomial Freshman's Dream Primality Characterization (`Section 1`).** Proves
   **Flagship Theorem 2 (`ab03_freshmans_dream_iff_prime`)**: for every `n ≥ 2`,
   `Nat.Prime n ↔ (Polynomial.X + 1 : Polynomial (ZMod n)) ^ n = Polynomial.X ^ n + 1`.
   The forward direction uses `Nat.Prime.dvd_choose_self`; the converse proves via descending
   factorials and `Nat.add_one_mul_choose_eq` that for any composite `n ≥ 2` with smallest prime
   factor `p = n.minFac` and exact exponent `a = n.factorization p`, `p ^ a ∤ Nat.choose n p`, so
   the `X ^ p` coefficient is nonzero in `(ZMod n)[X]` (ruling out all Carmichael numbers).
2. **Unconditional Agrawal–Biswas CRT Modular Primality Bound (`Section 2`).** Proves the
   primitive-content lifting lemma `ab03_primitive_content_lift` over `ℤ[X]` (handling both
   non-prime-power composites and prime powers `p ^ a` uniformly) and deduces
   `ab03_composite_crt_primality_witness`: for every composite `n ≥ 2` with `p = n.minFac`, across
   any family of monic integer polynomials `Q_j ∈ ℤ[X]` whose reductions mod `p` are pairwise
   coprime of degree `≥ r`, at most `(n - 1) / r` satisfy `(X + 1)^n ≡ X^n + 1 (mod n, Q_j(X))`.
   Also proves the direct mod-`p` non-vanishing theorem for non-prime-power composites and lifts
   `primeDegIrreducibles p r` to monic integer polynomials yielding `< 1/2` error at degree
   `r = O(log n)`.
3. **Computable Modular Polynomial Engine (`Section 3`).** Implements canonical dense coefficient
   lists `List ℕ` over `ℤ / nℤ` with Horner monic reduction `dpModMonic` and structurally recursive
   binary repeated squaring `dpPowMod`, proving exact homomorphism soundness to
   `Polynomial (ZMod n)` via `dpToZModPoly`.
4. **Sharpness Separations and `decide` Witnesses (`Section 4`).**
   - `zmod2_fermat_vanishes_identically_vs_ab03`: over `ZMod 2`, `x_0^2 + x_0 ≠ 0` vanishes on
     100% of `(ZMod 2)^1`, yet modular reduction modulo `X^2 + X + 1` catches `1 ≠ 0`.
   - `carmichael_561_passes_fermat_fails_ab03`: `561 = 3 · 11 · 17` satisfies `a ^ 561 = a` for
     every `a : ZMod 561`, yet fails both full Freshman's Dream (`C(561, 3) % 561 = 187 ≠ 0`) and
     modular testing modulo `X^2 + X + 1`.
   - `kronecker_base_collision_sharpness`: at base `D = 2`, `x_0^2 - x_1 ≠ 0` collides to `0`,
     whereas at `D = 3 > 2` it stays nonzero.
   - Kernel-checked `decide` witnesses for `ZMod 2` PIT, primes `5, 7`, and composites/Carmichael
     `4, 6, 9, 15, 561`.
-/

namespace PNP.AB03

open Polynomial
open scoped BigOperators

/-! ## Section 1: Exact Polynomial Freshman's Dream Primality Characterization -/

/-- The `k`-th coefficient of `(X + 1 : Polynomial R) ^ n` equals `(Nat.choose n k : R)` over any
commutative ring `R`. -/
theorem coeff_X_add_one_pow {R : Type} [CommRing R] (n k : ℕ) :
    ((Polynomial.X + 1 : Polynomial R) ^ n).coeff k = (Nat.choose n k : R) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (Polynomial.X ^ m * (1 : Polynomial R) ^ (n - m) * (Nat.choose n m : Polynomial R)).coeff k =
        if m = k then (Nat.choose n m : R) else 0 := by
    intro m _
    rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hmk : m = k
    · subst hmk
      simp
    · have hkm : k ≠ m := fun h => hmk h.symm
      simp [hmk, hkm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
    simp [Finset.sum_ite_eq', hmem]
  · have hnot : k ∉ Finset.range (n + 1) := by
      simp only [Finset.mem_range]
      omega
    simp only [Finset.sum_ite_eq', hnot, ↓reduceIte]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- If `p` is prime and `p ∣ n` with `0 < n`, then for every `m ≤ p - 1`, `p` does not divide the
descending factorial `(n - 1).descFactorial m`. -/
theorem not_dvd_descFactorial_of_dvd {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hn : 0 < n) :
    ∀ m : ℕ, m ≤ p - 1 → ¬ p ∣ (n - 1).descFactorial m := by
  intro m
  induction m with
  | zero =>
    intro _ h1
    rw [Nat.descFactorial_zero] at h1
    exact hp.not_dvd_one h1
  | succ m ih =>
    intro hle hmul
    rw [Nat.descFactorial_succ] at hmul
    rcases hp.dvd_mul.mp hmul with hfac | hrest
    · have hp_le_n : p ≤ n := Nat.le_of_dvd hn hdvd
      have hmlt : m + 1 < p := by
        have := hp.two_le
        omega
      have hsub : n - 1 - m = n - (m + 1) := by omega
      rw [hsub] at hfac
      have hdvd_m1 : p ∣ m + 1 := (Nat.dvd_sub_iff_right (by omega) hdvd).mp hfac
      have hge : p ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd_m1
      omega
    · exact ih (by omega) hrest

/-- If `p` is prime and `p ∣ n` with `0 < n`, then `p` does not divide `Nat.choose (n - 1) (p - 1)`. -/
theorem not_dvd_choose_pred_of_dvd {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hn : 0 < n) :
    ¬ p ∣ Nat.choose (n - 1) (p - 1) := by
  intro hch
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n - 1) (p - 1)
  have hdvd_desc : p ∣ (n - 1).descFactorial (p - 1) := by
    rw [hdesc]
    exact dvd_mul_of_dvd_right hch _
  exact not_dvd_descFactorial_of_dvd hp hdvd hn (p - 1) (le_refl _) hdvd_desc

/-- **Exact `p`-adic non-divisibility witness for composite numbers:**
If `n ≥ 2` is composite, let `p = n.minFac` and `a = n.factorization p`. Then `p.Prime`,
`1 ≤ a`, `p < n`, `p ^ a ∣ n`, and **`¬ (p ^ a ∣ Nat.choose n p)`** (hence
**`¬ (n ∣ Nat.choose n p)`**). -/
theorem ab03_composite_minFac_not_dvd_choose {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime) :
    let p := n.minFac
    let a := n.factorization p
    p.Prime ∧ 1 ≤ a ∧ p < n ∧ p ^ a ∣ n ∧ ¬ p ^ a ∣ Nat.choose n p ∧ ¬ n ∣ Nat.choose n p := by
  dsimp only
  set p := n.minFac
  set a := n.factorization p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hn_ne : n ≠ 0 := by omega
  have hp_lt : p < n := by
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hp
      exact hcomp hp
  have ha_pos : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn_ne).mp hp_dvd
  have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hnot_pa : ¬ p ^ a ∣ Nat.choose n p := by
    intro hch
    have hpa1_mul : p ^ (a + 1) ∣ Nat.choose n p * p := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul hch (dvd_refl p)
    have hident : n * Nat.choose (n - 1) (p - 1) = Nat.choose n p * p := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hp1 : p - 1 + 1 = p := by
        have := hp.two_le
        omega
      rw [hn1, hp1] at h
      exact h
    rw [← hident] at hpa1_mul
    have hcop_p : Nat.Coprime p (Nat.choose (n - 1) (p - 1)) :=
      hp.coprime_iff_not_dvd.mpr (not_dvd_choose_pred_of_dvd hp hp_dvd (by omega))
    have hcop_pow : Nat.Coprime (p ^ (a + 1)) (Nat.choose (n - 1) (p - 1)) :=
      hcop_p.pow_left (a + 1)
    have hpa1_dvd_n : p ^ (a + 1) ∣ n := hcop_pow.dvd_of_dvd_mul_right hpa1_mul
    exact Nat.pow_succ_factorization_not_dvd hn_ne hp hpa1_dvd_n
  have hnot_n : ¬ n ∣ Nat.choose n p := fun hd => hnot_pa (dvd_trans hpa_dvd hd)
  exact ⟨hp, ha_pos, hp_lt, hpa_dvd, hnot_pa, hnot_n⟩

/-- **Flagship Theorem 2 — Agrawal–Biswas Polynomial Freshman's Dream Primality Characterization
(`ab03_freshmans_dream_iff_prime`):**
For every natural number `n ≥ 2`, `n` is prime if and only if
`(X + 1)^n = X^n + 1` in the polynomial ring `(ZMod n)[X]`. -/
theorem ab03_freshmans_dream_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔
      (Polynomial.X + 1 : Polynomial (ZMod n)) ^ n = Polynomial.X ^ n + 1 := by
  constructor
  · intro hprime
    ext k
    rw [coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0
      have hn0 : (0 : ℕ) ≠ n := by omega
      simp [hn0]
    · by_cases hkn : k = n
      · subst hkn
        simp [hk0]
      · by_cases hklt : k < n
        · have hdvd : n ∣ Nat.choose n k := hprime.dvd_choose_self hk0 hklt
          have hcast : (Nat.choose n k : ZMod n) = 0 :=
            (ZMod.natCast_eq_zero_iff (Nat.choose n k) n).mpr hdvd
          have hnk : k ≠ n := hkn
          simp [hk0, hnk, hcast]
        · have hgt : n < k := by omega
          rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
          simp [hk0, hkn]
  · intro heq
    by_contra hcomp
    obtain ⟨hp, _, hp_lt, _, _, hnot_dvd⟩ := ab03_composite_minFac_not_dvd_choose hn hcomp
    set p := n.minFac
    have hcoeff := congrArg (fun f : Polynomial (ZMod n) => f.coeff p) heq
    rw [coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      at hcoeff
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpn : p ≠ n := ne_of_lt hp_lt
    simp only [hpn, hp0, ↓reduceIte, add_zero] at hcoeff
    exact hnot_dvd ((ZMod.natCast_eq_zero_iff (Nat.choose n p) n).mp hcoeff)

/-- Difference form of `ab03_freshmans_dream_iff_prime`: for every `n ≥ 2`, `n` is prime iff
`(X + 1)^n - (X^n + 1) = 0` in `(ZMod n)[X]`. -/
theorem ab03_freshmans_dream_sub_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔
      (Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1) = 0 := by
  rw [sub_eq_zero]
  exact ab03_freshmans_dream_iff_prime hn

/-! ## Section 2: Unconditional Agrawal–Biswas CRT Modular Primality Bound -/

/-- Helper: extracts the maximum power `p ^ b` dividing all coefficients of `g : Polynomial ℤ`
below a failing ceiling `p ^ a`. -/
theorem exists_max_prime_pow_dvd_coeffs (p : ℕ) :
    ∀ (a : ℕ) (g : Polynomial ℤ),
      (∃ k : ℕ, ¬ ((p : ℤ) ^ a ∣ g.coeff k)) →
      ∃ (b : ℕ) (h : Polynomial ℤ),
        b < a ∧
        g = Polynomial.C ((p : ℤ) ^ b) * h ∧
        (∃ k : ℕ, ¬ ((p : ℤ) ∣ h.coeff k)) := by
  intro a
  induction a with
  | zero =>
    intro g ⟨k, hk⟩
    exfalso
    exact hk (by simp)
  | succ a ih =>
    intro g hfail
    by_cases hdivp : ∀ k : ℕ, (p : ℤ) ∣ g.coeff k
    · let g' : Polynomial ℤ :=
        ∑ k ∈ g.support, Polynomial.monomial k (g.coeff k / (p : ℤ))
      have hg_eq : g = Polynomial.C (p : ℤ) * g' := by
        ext k
        rw [Polynomial.coeff_C_mul]
        have hg'_coeff : g'.coeff k = g.coeff k / (p : ℤ) := by
          unfold g'
          rw [Polynomial.finsetSum_coeff]
          have hterm : ∀ m ∈ g.support,
              (Polynomial.monomial m (g.coeff m / (p : ℤ))).coeff k =
                if m = k then g.coeff m / (p : ℤ) else 0 := by
            intro m _
            rw [Polynomial.coeff_monomial]
          rw [Finset.sum_congr rfl hterm]
          by_cases hmem : k ∈ g.support
          · simp [Finset.sum_ite_eq', hmem]
          · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
            rw [Polynomial.notMem_support_iff.mp hmem, Int.zero_ediv]
        rw [hg'_coeff]
        exact (Int.mul_ediv_cancel' (hdivp k)).symm
      have hfail' : ∃ k : ℕ, ¬ ((p : ℤ) ^ a ∣ g'.coeff k) := by
        rcases hfail with ⟨k, hk⟩
        refine ⟨k, fun hpa => hk ?_⟩
        rw [hg_eq, Polynomial.coeff_C_mul, pow_succ']
        exact mul_dvd_mul_left (p : ℤ) hpa
      obtain ⟨b, h, hb_lt, hg'_eq, hprim⟩ := ih g' hfail'
      refine ⟨b + 1, h, Nat.succ_lt_succ hb_lt, ?_, hprim⟩
      rw [hg_eq, hg'_eq, pow_succ', map_mul, mul_assoc]
    · push Not at hdivp
      refine ⟨0, g, Nat.succ_pos a, ?_, hdivp⟩
      simp

/-- **Primitive-Content Lifting Lemma (`ab03_primitive_content_lift`):**
Let `p` be prime, `a ≥ 1`, `p ^ a ∣ n`, and `g : Polynomial ℤ` such that some coefficient of `g` is
not divisible by `p ^ a`. Then there exists `h : Polynomial ℤ` whose reduction modulo `p` is
nonzero of degree `≤ g.natDegree`, and such that for *every* monic `Q : Polynomial ℤ`,
divisibility `(Q mod n) ∣ (g mod n)` in `(ZMod n)[X]` implies `(Q mod p) ∣ (h mod p)` in
`(ZMod p)[X]`. This handles both prime powers `n = p ^ a` and non-prime-power composites uniformly. -/
theorem ab03_primitive_content_lift {p a n : ℕ} (hp : p.Prime) (hpa_dvd : p ^ a ∣ n)
    (g : Polynomial ℤ) (hfail : ∃ k : ℕ, ¬ ((p : ℤ) ^ a ∣ g.coeff k)) :
    ∃ h : Polynomial ℤ,
      h.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (h.map (Int.castRingHom (ZMod p))).natDegree ≤ g.natDegree ∧
      ∀ Q : Polynomial ℤ, Q.Monic →
        Q.map (Int.castRingHom (ZMod n)) ∣ g.map (Int.castRingHom (ZMod n)) →
        Q.map (Int.castRingHom (ZMod p)) ∣ h.map (Int.castRingHom (ZMod p)) := by
  obtain ⟨b, h, hb_lt, hg_eq, ⟨k₀, hk₀⟩⟩ := exists_max_prime_pow_dvd_coeffs p a g hfail
  have hmap_ne : h.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff k₀) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hk₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd (h.coeff k₀) p).mp hc)
  have hdeg_le : (h.map (Int.castRingHom (ZMod p))).natDegree ≤ g.natDegree := by
    have h1 : (h.map (Int.castRingHom (ZMod p))).natDegree ≤ h.natDegree :=
      Polynomial.natDegree_map_le
    have h2 : h.natDegree ≤ g.natDegree := by
      have hpz_ne : (p : ℤ) ^ b ≠ 0 := pow_ne_zero b (Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [hg_eq, Polynomial.natDegree_C_mul hpz_ne]
    exact le_trans h1 h2
  refine ⟨h, hmap_ne, hdeg_le, ?_⟩
  intro Q hQmon hdvd_n
  have hQn_mon : (Q.map (Int.castRingHom (ZMod n))).Monic := hQmon.map _
  have hQp_mon : (Q.map (Int.castRingHom (ZMod p))).Monic := hQmon.map _
  have hrem_n : (g %ₘ Q).map (Int.castRingHom (ZMod n)) = 0 := by
    rw [Polynomial.map_modByMonic (Int.castRingHom (ZMod n)) hQmon]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQn_mon).mpr hdvd_n
  have hrem_p : (h %ₘ Q).map (Int.castRingHom (ZMod p)) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((h %ₘ Q).coeff k) p).mpr ?_
    have hcn := congrArg (fun f : Polynomial (ZMod n) => f.coeff k) hrem_n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcn
    have hn_dvd : (n : ℤ) ∣ (g %ₘ Q).coeff k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((g %ₘ Q).coeff k) n).mp hcn
    have hpa_z : (p : ℤ) ^ a ∣ (n : ℤ) := by
      exact_mod_cast hpa_dvd
    have hpa_rem : (p : ℤ) ^ a ∣ (g %ₘ Q).coeff k := dvd_trans hpa_z hn_dvd
    rw [hg_eq, modByMonic_C_mul _ h Q hQmon, Polynomial.coeff_C_mul] at hpa_rem
    have ha_split : (p : ℤ) ^ a = (p : ℤ) ^ b * (p : ℤ) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hb_lt)]
    rw [ha_split] at hpa_rem
    have hpz_ne : (p : ℤ) ^ b ≠ 0 := pow_ne_zero b (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hpab_dvd : (p : ℤ) ^ (a - b) ∣ (h %ₘ Q).coeff k :=
      (mul_dvd_mul_iff_left hpz_ne).mp hpa_rem
    have hp_dvd_pab : (p : ℤ) ∣ (p : ℤ) ^ (a - b) := dvd_pow_self (p : ℤ) (by omega)
    exact dvd_trans hp_dvd_pab hpab_dvd
  rw [Polynomial.map_modByMonic (Int.castRingHom (ZMod p)) hQmon] at hrem_p
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hQp_mon).mp hrem_p

/-- The integer Freshman's Dream difference polynomial `(X + 1)^n - (X^n + 1)` in `ℤ[X]`. -/
noncomputable def intFreshmanDiff (n : ℕ) : Polynomial ℤ :=
  (Polynomial.X + 1 : Polynomial ℤ) ^ n - (Polynomial.X ^ n + 1)

/-- Reduction of `intFreshmanDiff n` modulo `m` yields `(X + 1)^n - (X^n + 1)` in `(ZMod m)[X]`. -/
theorem map_intFreshmanDiff (n m : ℕ) :
    (intFreshmanDiff n).map (Int.castRingHom (ZMod m)) =
      (Polynomial.X + 1 : Polynomial (ZMod m)) ^ n - (Polynomial.X ^ n + 1) := by
  unfold intFreshmanDiff
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow]

/-- Degree bound for `intFreshmanDiff n`: for `n ≥ 1`, the `X^n` terms cancel in `ℤ[X]`, so
`(intFreshmanDiff n).natDegree ≤ n - 1`. -/
theorem natDegree_intFreshmanDiff_le {n : ℕ} (hn : 1 ≤ n) :
    (intFreshmanDiff n).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  unfold intFreshmanDiff
  rw [Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
  by_cases hkn : k = n
  · rw [hkn]
    have hn0 : n ≠ 0 := by omega
    simp [hn0]
  · have hgt : n < k := by omega
    have hk0 : k ≠ 0 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp [hkn, hk0]

/-- **Agrawal–Biswas Unconditional Composite CRT Modular Witness Bound
(`ab03_composite_crt_primality_witness`):**
For *every* composite integer `n ≥ 2` (including both prime powers `p ^ a` and Carmichael
numbers!), let `p = n.minFac`. Across any finite family `Q : ι → Polynomial ℤ` of monic integer
polynomials whose reductions mod `p` are pairwise coprime in `(ZMod p)[X]` and each have degree
`≥ r`, at most `(n - 1) / r` moduli satisfy
`(X + 1)^n ≡ X^n + 1 (mod n, Q_j(X))` (`card * r ≤ n - 1`). -/
theorem ab03_composite_crt_primality_witness {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (Q : ι → Polynomial ℤ) (r : ℕ)
    [DecidablePred (fun i =>
      (Q i).map (Int.castRingHom (ZMod n)) ∣
        ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))]
    (hmon : ∀ i ∈ S, (Q i).Monic)
    (hcop : Set.Pairwise (S : Set ι) (fun i j =>
      IsCoprime ((Q i).map (Int.castRingHom (ZMod n.minFac)))
        ((Q j).map (Int.castRingHom (ZMod n.minFac)))))
    (hdeg : ∀ i ∈ S, r ≤ (Q i).natDegree) :
    (S.filter (fun i =>
      (Q i).map (Int.castRingHom (ZMod n)) ∣
        ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))).card * r ≤
      n - 1 := by
  classical
  obtain ⟨hp, _, hp_lt, hpa_dvd, hnot_pa, _⟩ := ab03_composite_minFac_not_dvd_choose hn hcomp
  set p := n.minFac
  set a := n.factorization p
  have _instP : Fact p.Prime := ⟨hp⟩
  have hfail : ∃ k : ℕ, ¬ ((p : ℤ) ^ a ∣ (intFreshmanDiff n).coeff k) := by
    refine ⟨p, ?_⟩
    unfold intFreshmanDiff
    rw [Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpn : p ≠ n := ne_of_lt hp_lt
    simp only [hpn, hp0, ↓reduceIte, add_zero, sub_zero]
    intro hdvd
    exact hnot_pa (by exact_mod_cast hdvd)
  obtain ⟨h, hmap_ne, hdeg_le, hlift⟩ :=
    ab03_primitive_content_lift hp hpa_dvd (intFreshmanDiff n) hfail
  have hsub :
      S.filter (fun i =>
        (Q i).map (Int.castRingHom (ZMod n)) ∣
          ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1))) ⊆
      S.filter (fun i =>
        (Q i).map (Int.castRingHom (ZMod p)) ∣ h.map (Int.castRingHom (ZMod p))) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiS, hdvd_n⟩
    refine Finset.mem_filter.mpr ⟨hiS, hlift (Q i) (hmon i hiS) ?_⟩
    rwa [map_intFreshmanDiff]
  have hcard :
      (S.filter (fun i =>
        (Q i).map (Int.castRingHom (ZMod n)) ∣
          ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))).card ≤
      (S.filter (fun i =>
        (Q i).map (Int.castRingHom (ZMod p)) ∣ h.map (Int.castRingHom (ZMod p)))).card :=
    Finset.card_le_card hsub
  have hQne : ∀ i ∈ S, (Q i).map (Int.castRingHom (ZMod p)) ≠ 0 :=
    fun i hi => ((hmon i hi).map _).ne_zero
  have hQdeg : ∀ i ∈ S, r ≤ ((Q i).map (Int.castRingHom (ZMod p))).natDegree := by
    intro i hi
    rw [Polynomial.Monic.natDegree_map (hmon i hi)]
    exact hdeg i hi
  have hbound := ab03_poly_crt_bad_moduli_bound (h.map (Int.castRingHom (ZMod p))) hmap_ne
    S (fun i => (Q i).map (Int.castRingHom (ZMod p))) r hcop hQne hQdeg
  exact le_trans (Nat.mul_le_mul_right r hcard)
    (le_trans hbound (le_trans hdeg_le (natDegree_intFreshmanDiff_le (by omega))))

/-- Direct mod-`p` non-vanishing for every composite `n = p^a * m` that is not a prime power
(`p ∤ m`, `1 < m`): the Freshman's Dream difference `(X + 1)^n - (X^n + 1)` is already nonzero in
`(ZMod p)[X]` without any content division. -/
theorem ab03_non_prime_power_nonzero_mod_p {p a m : ℕ} [hp : Fact p.Prime]
    (hcop : ¬ p ∣ m) (hm : 1 < m) :
    ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ a * m) -
      (Polynomial.X ^ (p ^ a * m) + 1)) ≠ 0 := by
  intro h0
  have heq : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ a * m) =
      Polynomial.X ^ (p ^ a * m) + 1 := sub_eq_zero.mp h0
  have hpow : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ a * m) =
      (Polynomial.X ^ (p ^ a) + 1) ^ m := by
    rw [pow_mul, add_pow_char_pow (R := (ZMod p)[X]) Polynomial.X 1 p a, one_pow]
  rw [hpow] at heq
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff (p ^ a)) heq
  have hlhs : ((Polynomial.X ^ (p ^ a) + 1 : Polynomial (ZMod p)) ^ m).coeff (p ^ a) =
      (m : ZMod p) := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((Polynomial.X ^ (p ^ a)) ^ k * (1 : Polynomial (ZMod p)) ^ (m - k) *
          (Nat.choose m k : Polynomial (ZMod p))).coeff (p ^ a) =
          if 1 = k then (m : ZMod p) else 0 := by
      intro k _
      rw [one_pow, mul_one, ← pow_mul, mul_comm, ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk1 : 1 = k
      · subst hk1
        simp
      · have hpa_pos : 0 < p ^ a := pow_pos hp.out.pos a
        have hne : p ^ a ≠ p ^ a * k := by
          intro he
          have h1 : p ^ a * 1 = p ^ a * k := by simpa using he
          exact hk1 (Nat.eq_of_mul_eq_mul_left hpa_pos h1)
        simp [hk1, hne]
    rw [Finset.sum_congr rfl hterm]
    have hmem : (1 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    simp [Finset.sum_ite_eq, hmem]
  have hrhs : (Polynomial.X ^ (p ^ a * m) + 1 : Polynomial (ZMod p)).coeff (p ^ a) = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hpa_pos : 0 < p ^ a := pow_pos hp.out.pos a
    have hne1 : p ^ a ≠ p ^ a * m := by
      intro he
      have h1 : p ^ a * 1 = p ^ a * m := by simpa using he
      have hm1 : 1 = m := Nat.eq_of_mul_eq_mul_left hpa_pos h1
      omega
    simp [hne1, hp.out.ne_zero]
  rw [hlhs, hrhs] at hcoeff
  exact hcop ((ZMod.natCast_eq_zero_iff m p).mp hcoeff)

/-- Lifts any monic polynomial `Q : Polynomial (ZMod p)` of degree `d` to a monic integer
polynomial `liftMonicPoly Q : Polynomial ℤ` of the same degree whose reduction mod `p` equals `Q`. -/
noncomputable def liftMonicPoly {p : ℕ} [Fact p.Prime] (Q : Polynomial (ZMod p)) : Polynomial ℤ :=
  Polynomial.X ^ Q.natDegree +
    ∑ k ∈ Finset.range Q.natDegree, Polynomial.monomial k ((Q.coeff k).val : ℤ)

/-- Helper: every finite sum of monomials of index `< d` in `ℤ[X]` has degree strictly below `d`. -/
theorem degree_sum_range_monomial_lt (d : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range d, Polynomial.monomial k (f k)).degree < (d : WithBot ℕ) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ ?_
    · exact lt_trans ih (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    · exact lt_of_le_of_lt (Polynomial.degree_monomial_le d _)
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))

/-- `liftMonicPoly Q` is monic of degree `Q.natDegree` whenever `Q.Monic`. -/
theorem monic_and_natDegree_liftMonicPoly {p : ℕ} [Fact p.Prime] {Q : Polynomial (ZMod p)}
    (_hQ : Q.Monic) :
    (liftMonicPoly Q).Monic ∧ (liftMonicPoly Q).natDegree = Q.natDegree := by
  unfold liftMonicPoly
  have hsum_deg :
      (∑ k ∈ Finset.range Q.natDegree,
        Polynomial.monomial k ((Q.coeff k).val : ℤ)).degree <
      (Polynomial.X ^ Q.natDegree : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_sum_range_monomial_lt Q.natDegree (fun k => ((Q.coeff k).val : ℤ))
  have hmon : (Polynomial.X ^ Q.natDegree +
      ∑ k ∈ Finset.range Q.natDegree,
        Polynomial.monomial k ((Q.coeff k).val : ℤ)).Monic :=
    (Polynomial.monic_X_pow Q.natDegree).add_of_left hsum_deg
  have hdeg : (Polynomial.X ^ Q.natDegree +
      ∑ k ∈ Finset.range Q.natDegree,
        Polynomial.monomial k ((Q.coeff k).val : ℤ)).natDegree = Q.natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsum_deg, Polynomial.natDegree_X_pow]
  exact ⟨hmon, hdeg⟩

/-- Reducing `liftMonicPoly Q` modulo `p` recovers `Q` identically whenever `Q.Monic`. -/
theorem map_liftMonicPoly {p : ℕ} [Fact p.Prime] {Q : Polynomial (ZMod p)} (hQ : Q.Monic) :
    (liftMonicPoly Q).map (Int.castRingHom (ZMod p)) = Q := by
  unfold liftMonicPoly
  ext k
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range Q.natDegree,
      ((Polynomial.monomial m ((Q.coeff m).val : ℤ)).map (Int.castRingHom (ZMod p))).coeff k =
        if m = k then Q.coeff m else 0 := by
    intro m _
    rw [Polynomial.map_monomial, Polynomial.coeff_monomial]
    simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hlt : k < Q.natDegree
  · have hmem : k ∈ Finset.range Q.natDegree := Finset.mem_range.mpr hlt
    have hne : k ≠ Q.natDegree := ne_of_lt hlt
    simp [hne, Finset.sum_ite_eq', hmem]
  · have hnot : k ∉ Finset.range Q.natDegree := by
      simp only [Finset.mem_range]
      omega
    simp only [Finset.sum_ite_eq', hnot, ↓reduceIte, add_zero]
    by_cases hkeq : k = Q.natDegree
    · subst hkeq
      simpa using hQ.leadingCoeff.symm
    · have hgt : Q.natDegree < k := by omega
      simp [hkeq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- **Completeness + Unconditional `< 1/2`-Error CRT Primality Witness Theorem
(`ab03_crt_primality_coRP_bound`):**
For every integer `n ≥ 2`:
1. If `n` is **prime**, then `(X + 1)^n ≡ X^n + 1 (mod n, Q(X))` holds for *every* monic integer
   polynomial `Q : Polynomial ℤ`.
2. If `n` is **composite**, there exists a prime degree `r ≤ 2 * (Nat.log p (2 * n + p) + 1)`
   (`O(log n)`) and a nonempty finite family `S` of monic integer polynomials of degree `r`
   (the integer lifts of `primeDegIrreducibles n.minFac r`) such that **strictly fewer than half**
   of the moduli in `S` satisfy `(X + 1)^n ≡ X^n + 1 (mod n, Q(X))`. -/
theorem ab03_crt_primality_coRP_bound {n : ℕ} (hn : 2 ≤ n) :
    (Nat.Prime n → ∀ Q : Polynomial ℤ,
      Q.map (Int.castRingHom (ZMod n)) ∣
        ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1))) ∧
    (¬ Nat.Prime n →
      ∃ (r : ℕ) (S : Finset (Polynomial ℤ)),
        r.Prime ∧
        r ≤ 2 * (Nat.log n.minFac (2 * n + n.minFac) + 1) ∧
        0 < S.card ∧
        (∀ Q ∈ S, Q.Monic ∧ Q.natDegree = r) ∧
        ∀ [DecidablePred (fun Q : Polynomial ℤ =>
          Q.map (Int.castRingHom (ZMod n)) ∣
            ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))],
        2 * (S.filter (fun Q =>
          Q.map (Int.castRingHom (ZMod n)) ∣
            ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))).card <
          S.card) := by
  refine ⟨?_, ?_⟩
  · intro hprime Q
    rw [(ab03_freshmans_dream_sub_eq_zero_iff hn).mp hprime]
    exact dvd_zero _
  · intro hcomp
    classical
    obtain ⟨hp, _, _, _, _, _⟩ := ab03_composite_minFac_not_dvd_choose hn hcomp
    set p := n.minFac
    have _instP : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr, hr_le, hthresh⟩ := ab03_exists_small_prime_degree p n
    let fam := irreducibleModulusFamily p r hr
    let S : Finset (Polynomial ℤ) := fam.moduli.image liftMonicPoly
    have hinj : Set.InjOn liftMonicPoly (fam.moduli : Set (Polynomial (ZMod p))) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      have h1 := map_liftMonicPoly (fam.monic Q₁ (Finset.mem_coe.mp hQ₁))
      have h2 := map_liftMonicPoly (fam.monic Q₂ (Finset.mem_coe.mp hQ₂))
      rw [← h1, ← h2, heq]
    have hS_card : S.card = fam.moduli.card := Finset.card_image_of_injOn hinj
    have hS_pos : 0 < S.card := by
      rw [hS_card]
      by_contra h0
      have hzero : fam.moduli.card = 0 := by omega
      have : (primeDegIrreducibles p r).card * r = 0 := by
        change fam.moduli.card * r = 0
        rw [hzero, zero_mul]
      omega
    have hS_props : ∀ Q ∈ S, Q.Monic ∧ Q.natDegree = r := by
      intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨Q₀, hQ₀, rfl⟩
      obtain ⟨hmon₀, _, hdeg₀⟩ := mem_primeDegIrreducibles_props p r hr hQ₀
      obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_liftMonicPoly hmon₀
      exact ⟨hmon, hdeg.trans hdeg₀⟩
    have hS_cop : Set.Pairwise (S : Set (Polynomial ℤ)) (fun Q₁ Q₂ =>
        IsCoprime (Q₁.map (Int.castRingHom (ZMod p))) (Q₂.map (Int.castRingHom (ZMod p)))) := by
      intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hQ₁) with ⟨P₁, hP₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hQ₂) with ⟨P₂, hP₂, rfl⟩
      rw [map_liftMonicPoly (fam.monic P₁ hP₁), map_liftMonicPoly (fam.monic P₂ hP₂)]
      have hPne : P₁ ≠ P₂ := fun h => hne (by rw [h])
      exact fam.pairwise_coprime (Finset.mem_coe.mpr hP₁) (Finset.mem_coe.mpr hP₂) hPne
    refine ⟨r, S, hr, hr_le, hS_pos, hS_props, ?_⟩
    intro _
    have hbad := ab03_composite_crt_primality_witness hn hcomp S id r
      (fun Q hQ => (hS_props Q hQ).1) hS_cop (fun Q hQ => le_of_eq (hS_props Q hQ).2.symm)
    have hmul :
        2 * (S.filter (fun Q =>
          Q.map (Int.castRingHom (ZMod n)) ∣
            ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))).card * r <
          S.card * r := by
      calc
        2 * (S.filter (fun Q =>
          Q.map (Int.castRingHom (ZMod n)) ∣
            ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))).card * r
            = 2 * ((S.filter (fun Q =>
                Q.map (Int.castRingHom (ZMod n)) ∣
                  ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n -
                    (Polynomial.X ^ n + 1)))).card * r) := by ring
        _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 hbad
        _ ≤ 2 * n := by omega
        _ < (primeDegIrreducibles p r).card * r := hthresh
        _ = S.card * r := by rw [hS_card]; rfl
    exact Nat.lt_of_mul_lt_mul_right hmul

/-! ## Section 3: Computable Dense Modular Polynomial Engine over `ℤ / nℤ` -/

/-- Interprets a dense little-endian coefficient list `[c₀, c₁, …, c_k]` as a polynomial in
`(ZMod n)[X]`. -/
noncomputable def dpToZModPoly (n : ℕ) : List ℕ → Polynomial (ZMod n)
  | [] => 0
  | c :: rest => Polynomial.C (c : ZMod n) + Polynomial.X * dpToZModPoly n rest

/-- Interprets a tail list `qTail` of length `d` as the monic polynomial
`X^d + dpToZModPoly n qTail` in `(ZMod n)[X]`. -/
noncomputable def dpMonicPoly (n : ℕ) (qTail : List ℕ) : Polynomial (ZMod n) :=
  Polynomial.X ^ qTail.length + dpToZModPoly n qTail

/-- Every `dpToZModPoly n l` has degree strictly below `l.length` in `WithBot ℕ`. -/
theorem degree_dpToZModPoly_lt (n : ℕ) (l : List ℕ) :
    (dpToZModPoly n l).degree < (l.length : WithBot ℕ) := by
  induction l with
  | nil =>
    simp [dpToZModPoly]
  | cons c rest ih =>
    simp only [dpToZModPoly, List.length_cons]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ ?_
    · exact lt_of_le_of_lt Polynomial.degree_C_le
        (WithBot.coe_lt_coe.mpr (Nat.succ_pos rest.length))
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hX : (Polynomial.X : Polynomial (ZMod n)).degree ≤ (1 : WithBot ℕ) :=
        Polynomial.degree_X_le
      have h1 : (Polynomial.X : Polynomial (ZMod n)).degree + (dpToZModPoly n rest).degree <
          (1 : WithBot ℕ) + (rest.length : WithBot ℕ) := by
        cases hdeg : (dpToZModPoly n rest).degree with
        | bot =>
          simp
        | coe m =>
          rw [hdeg] at ih
          have hm : m < rest.length := WithBot.coe_lt_coe.mp ih
          calc
            (Polynomial.X : Polynomial (ZMod n)).degree + (m : WithBot ℕ)
                ≤ (1 : WithBot ℕ) + (m : WithBot ℕ) := add_le_add_left hX _
            _ < (1 : WithBot ℕ) + (rest.length : WithBot ℕ) := by
              exact_mod_cast Nat.add_lt_add_left hm 1
      have hcast : (1 : WithBot ℕ) + (rest.length : WithBot ℕ) =
          ((rest.length + 1 : ℕ) : WithBot ℕ) := by
        rw [add_comm]
        rfl
      rwa [hcast] at h1

/-- `dpMonicPoly n qTail` is monic in `(ZMod n)[X]` for every `n ≥ 2`. -/
theorem monic_dpMonicPoly_of_two_le {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ) :
    (dpMonicPoly n qTail).Monic := by
  have _instNe : NeZero n := ⟨by omega⟩
  have _instNt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  unfold dpMonicPoly
  have hlt : (dpToZModPoly n qTail).degree <
      (Polynomial.X ^ qTail.length : Polynomial (ZMod n)).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_dpToZModPoly_lt n qTail
  exact (Polynomial.monic_X_pow qTail.length).add_of_left hlt

/-- Removes trailing zeros (modulo `n`) from a dense coefficient list. -/
def dpTrim (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: rest =>
      let r := dpTrim n rest
      if r.isEmpty ∧ c % n = 0 then [] else (c % n) :: r

/-- `dpTrim` preserves polynomial semantics in `(ZMod n)[X]`. -/
theorem dpToZModPoly_trim (n : ℕ) (p : List ℕ) :
    dpToZModPoly n (dpTrim n p) = dpToZModPoly n p := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [dpTrim]
    split_ifs with h
    · rcases h with ⟨hemp, hmod⟩
      have hr : dpTrim n rest = [] := List.isEmpty_iff.mp hemp
      rw [hr] at ih
      simp only [dpToZModPoly] at ih ⊢
      rw [← ih, mul_zero, add_zero]
      have hc : (c : ZMod n) = 0 := by
        rw [← ZMod.natCast_mod c n, hmod, Nat.cast_zero]
      rw [hc, map_zero]
    · simp only [dpToZModPoly, ih, ZMod.natCast_mod]

/-- Coefficient-wise addition of dense polynomials modulo `n`. -/
def dpAdd (n : ℕ) : List ℕ → List ℕ → List ℕ
  | [], q => q.map (· % n)
  | p, [] => p.map (· % n)
  | a :: p, b :: q => ((a + b) % n) :: dpAdd n p q

/-- Coefficient-wise subtraction of dense polynomials modulo `n`. -/
def dpSub (n : ℕ) : List ℕ → List ℕ → List ℕ
  | [], q => q.map (fun b => (n - b % n) % n)
  | p, [] => p.map (· % n)
  | a :: p, b :: q => ((a % n + (n - b % n)) % n) :: dpSub n p q

/-- Scalar multiplication of a dense polynomial by `c` modulo `n`. -/
def dpScale (n c : ℕ) (p : List ℕ) : List ℕ :=
  p.map (fun a => (c * a) % n)

/-- Multiplication of dense polynomials modulo `n`. -/
def dpMul (n : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => dpAdd n (dpScale n a q) (0 :: dpMul n p q)

/-- Semantic soundness of `List.map (· % n)` on dense polynomials. -/
theorem dpToZModPoly_map_mod (n : ℕ) (p : List ℕ) :
    dpToZModPoly n (p.map (· % n)) = dpToZModPoly n p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp [dpToZModPoly, ih, ZMod.natCast_mod]

/-- Semantic soundness of `dpAdd`. -/
theorem dpToZModPoly_add (n : ℕ) (p q : List ℕ) :
    dpToZModPoly n (dpAdd n p q) = dpToZModPoly n p + dpToZModPoly n q := by
  induction p generalizing q with
  | nil =>
    simp [dpAdd, dpToZModPoly, dpToZModPoly_map_mod]
  | cons a p ih =>
    cases q with
    | nil =>
      simp [dpAdd, dpToZModPoly, dpToZModPoly_map_mod]
    | cons b q =>
      simp only [dpAdd, dpToZModPoly, ih, ZMod.natCast_mod, Nat.cast_add, map_add]
      ring

/-- Helper: `((n - b % n : ℕ) : ZMod n) = -(b : ZMod n)` for all `n ≥ 1`. -/
theorem natCast_sub_mod_eq_neg {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    ((n - b % n : ℕ) : ZMod n) = -(b : ZMod n) := by
  have hle : b % n ≤ n := le_of_lt (Nat.mod_lt b (by omega))
  have hadd : ((n - b % n : ℕ) : ZMod n) + ((b % n : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle, ZMod.natCast_self]
  rw [ZMod.natCast_mod] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

/-- Semantic soundness of `dpSub` for all `n ≥ 1`. -/
theorem dpToZModPoly_sub {n : ℕ} (hn : 1 ≤ n) (p q : List ℕ) :
    dpToZModPoly n (dpSub n p q) = dpToZModPoly n p - dpToZModPoly n q := by
  induction p generalizing q with
  | nil =>
    simp only [dpSub, dpToZModPoly, zero_sub]
    induction q with
    | nil => simp [dpToZModPoly]
    | cons b q ihq =>
      simp only [List.map_cons, dpToZModPoly, ihq, ZMod.natCast_mod, natCast_sub_mod_eq_neg hn,
        map_neg]
      ring
  | cons a p ih =>
    cases q with
    | nil =>
      simp [dpSub, dpToZModPoly, dpToZModPoly_map_mod]
    | cons b q =>
      simp only [dpSub, dpToZModPoly, ih, ZMod.natCast_mod, Nat.cast_add,
        natCast_sub_mod_eq_neg hn, map_add, map_neg]
      ring

/-- Semantic soundness of `dpScale`. -/
theorem dpToZModPoly_scale (n c : ℕ) (p : List ℕ) :
    dpToZModPoly n (dpScale n c p) = Polynomial.C (c : ZMod n) * dpToZModPoly n p := by
  induction p with
  | nil => simp [dpScale, dpToZModPoly]
  | cons a p ih =>
    simp only [dpScale, List.map_cons, dpToZModPoly, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    rw [← dpScale, ih]
    ring

/-- Semantic soundness of `dpMul`. -/
theorem dpToZModPoly_mul (n : ℕ) (p q : List ℕ) :
    dpToZModPoly n (dpMul n p q) = dpToZModPoly n p * dpToZModPoly n q := by
  induction p with
  | nil => simp [dpMul, dpToZModPoly]
  | cons a p ih =>
    simp only [dpMul, dpToZModPoly_add, dpToZModPoly_scale, dpToZModPoly, ih, Nat.cast_zero,
      map_zero, zero_add]
    ring

/-- Exact polynomial decomposition separating the low `d` entries from the degree-`d` entry for
any list of length `≤ d + 1`. -/
theorem dpToZModPoly_splitAt (n d : ℕ) (l : List ℕ) (hlen : l.length ≤ d + 1) :
    dpToZModPoly n l =
      dpToZModPoly n (l.take d) + Polynomial.C (l.getD d 0 : ZMod n) * Polynomial.X ^ d := by
  induction d generalizing l with
  | zero =>
    cases l with
    | nil => simp [dpToZModPoly]
    | cons a rest =>
      cases rest with
      | nil => simp [dpToZModPoly]
      | cons _ _ =>
        simp only [List.length_cons] at hlen
        omega
  | succ d ih =>
    cases l with
    | nil => simp [dpToZModPoly]
    | cons a rest =>
      have hrest : rest.length ≤ d + 1 := by
        simp only [List.length_cons] at hlen
        omega
      simp only [List.take_succ_cons, List.getD_cons_succ, dpToZModPoly, ih rest hrest, pow_succ']
      ring

/-- One Horner modular reduction step: given `acc` of length `≤ qTail.length` and constant `c`,
computes `(C c + X * acc) mod (X^d + qTail)` of length `≤ qTail.length`. -/
def dpHornerStep (n : ℕ) (qTail acc : List ℕ) (c : ℕ) : List ℕ :=
  let shifted := (c % n) :: acc
  let d := qTail.length
  if shifted.length ≤ d then shifted
  else
    let low := shifted.take d
    let lead := shifted.getD d 0
    (dpSub n low (dpScale n lead qTail)).take d

/-- Length invariant of `dpHornerStep`: output length is always `≤ qTail.length`. -/
theorem length_dpHornerStep_le (n : ℕ) (qTail acc : List ℕ) (c : ℕ) :
    (dpHornerStep n qTail acc c).length ≤ qTail.length := by
  unfold dpHornerStep
  dsimp only
  split_ifs with h
  · exact h
  · exact List.length_take_le _ _

/-- Length of `dpSub n p q` is bounded by `max p.length q.length`. -/
theorem length_dpSub_le (n : ℕ) (p q : List ℕ) :
    (dpSub n p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [dpSub]
  | cons a p ih =>
    cases q with
    | nil => simp [dpSub]
    | cons b q =>
      simp only [dpSub, List.length_cons]
      have h := ih q
      omega

/-- Exact congruence invariant of `dpHornerStep`:
`dpToZModPoly n (dpHornerStep n qTail acc c) = (C c + X * dpToZModPoly n acc) %ₘ dpMonicPoly n qTail`
whenever `2 ≤ n` and `acc.length ≤ qTail.length`. -/
theorem dpToZModPoly_hornerStep {n : ℕ} (hn : 2 ≤ n) (qTail acc : List ℕ) (c : ℕ)
    (hacc : acc.length ≤ qTail.length) :
    dpToZModPoly n (dpHornerStep n qTail acc c) =
      (Polynomial.C (c : ZMod n) + Polynomial.X * dpToZModPoly n acc) %ₘ dpMonicPoly n qTail := by
  have _instNe : NeZero n := ⟨by omega⟩
  have _instNt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hQmon : (dpMonicPoly n qTail).Monic := monic_dpMonicPoly_of_two_le hn qTail
  have hQdeg : (dpMonicPoly n qTail).degree = (qTail.length : WithBot ℕ) := by
    unfold dpMonicPoly
    have hlt : (dpToZModPoly n qTail).degree <
        (Polynomial.X ^ qTail.length : Polynomial (ZMod n)).degree := by
      rw [Polynomial.degree_X_pow]
      exact degree_dpToZModPoly_lt n qTail
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  have hstep_deg : (dpToZModPoly n (dpHornerStep n qTail acc c)).degree <
      (dpMonicPoly n qTail).degree := by
    rw [hQdeg]
    exact lt_of_lt_of_le (degree_dpToZModPoly_lt n _)
      (WithBot.coe_le_coe.mpr (length_dpHornerStep_le n qTail acc c))
  have hdvd : dpMonicPoly n qTail ∣
      (Polynomial.C (c : ZMod n) + Polynomial.X * dpToZModPoly n acc) -
        dpToZModPoly n (dpHornerStep n qTail acc c) := by
    unfold dpHornerStep
    dsimp only
    split_ifs with hlen
    · simp only [dpToZModPoly, ZMod.natCast_mod, sub_self, dvd_zero]
    · set shifted := (c % n) :: acc
      set d := qTail.length
      have hsh_len : shifted.length ≤ d + 1 := by
        simp only [shifted, List.length_cons]
        omega
      have hsub_len : (dpSub n (shifted.take d) (dpScale n (shifted.getD d 0) qTail)).length ≤ d := by
        have h1 := length_dpSub_le n (shifted.take d) (dpScale n (shifted.getD d 0) qTail)
        have h2 : (shifted.take d).length ≤ d := List.length_take_le _ _
        have h3 : (dpScale n (shifted.getD d 0) qTail).length = d := by
          simp [dpScale, d]
        omega
      rw [List.take_of_length_le hsub_len, dpToZModPoly_sub (by omega), dpToZModPoly_scale]
      have hsplit := dpToZModPoly_splitAt n d shifted hsh_len
      have hsh_poly : dpToZModPoly n shifted =
          Polynomial.C (c : ZMod n) + Polynomial.X * dpToZModPoly n acc := by
        simp [shifted, dpToZModPoly, ZMod.natCast_mod]
      rw [← hsh_poly, hsplit]
      refine ⟨Polynomial.C (shifted.getD d 0 : ZMod n), ?_⟩
      unfold dpMonicPoly
      change _ = (Polynomial.X ^ d + dpToZModPoly n qTail) *
        Polynomial.C (shifted.getD d 0 : ZMod n)
      ring
  have heq := modByMonic_eq_of_dvd_sub hQmon hdvd
  rw [Polynomial.modByMonic_eq_self_iff hQmon |>.mpr hstep_deg] at heq
  exact heq.symm

/-- Horner monic polynomial remainder: reduces `p` modulo `X^d + qTail` over `ℤ / nℤ`, always
returning a list of length `≤ qTail.length`. -/
def dpModMonic (n : ℕ) (qTail : List ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: rest => dpHornerStep n qTail (dpModMonic n qTail rest) c

/-- Length invariant of `dpModMonic`: output length is always `≤ qTail.length`. -/
theorem length_dpModMonic_le (n : ℕ) (qTail p : List ℕ) :
    (dpModMonic n qTail p).length ≤ qTail.length := by
  cases p with
  | nil => simp [dpModMonic]
  | cons c rest => exact length_dpHornerStep_le n qTail _ c

/-- **Exact soundness of computable Horner monic reduction (`dpToZModPoly_modMonic`):**
For every `n ≥ 2`, monic modulus tail `qTail`, and dense polynomial `p`,
`dpToZModPoly n (dpModMonic n qTail p) = (dpToZModPoly n p) %ₘ dpMonicPoly n qTail`. -/
theorem dpToZModPoly_modMonic {n : ℕ} (hn : 2 ≤ n) (qTail p : List ℕ) :
    dpToZModPoly n (dpModMonic n qTail p) =
      (dpToZModPoly n p) %ₘ dpMonicPoly n qTail := by
  have hQmon : (dpMonicPoly n qTail).Monic := monic_dpMonicPoly_of_two_le hn qTail
  induction p with
  | nil =>
    simp [dpModMonic, dpToZModPoly]
  | cons c rest ih =>
    simp only [dpModMonic]
    rw [dpToZModPoly_hornerStep hn qTail _ c (length_dpModMonic_le n qTail rest), ih]
    simp only [dpToZModPoly]
    rw [modByMonic_add_eq hQmon, modByMonic_mul_eq hQmon, modByMonic_modByMonic hQmon,
      ← modByMonic_mul_eq hQmon, ← modByMonic_add_eq hQmon]

/-- Structurally recursive fuel-bounded binary repeated squaring on dense polynomials modulo
`X^d + qTail`, halting as soon as `e = 0` so kernel `decide` executes in `O(log e)` steps. -/
def dpPowModFuel (n : ℕ) (qTail : List ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => dpModMonic n qTail [1]
  | fuel + 1, base, e =>
      if e = 0 then dpModMonic n qTail [1]
      else
        let baseSq := dpModMonic n qTail (dpMul n base base)
        let rest := dpPowModFuel n qTail fuel baseSq (e / 2)
        if e % 2 = 0 then rest else dpModMonic n qTail (dpMul n rest base)

/-- Soundness invariant of `dpPowModFuel` whenever `e < 2 ^ fuel`. -/
theorem dpToZModPoly_powModFuel {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ) :
    ∀ (fuel : ℕ) (base : List ℕ) (e : ℕ), e < 2 ^ fuel →
      dpToZModPoly n (dpPowModFuel n qTail fuel base e) =
        ((dpToZModPoly n base) ^ e) %ₘ dpMonicPoly n qTail := by
  have hQmon : (dpMonicPoly n qTail).Monic := monic_dpMonicPoly_of_two_le hn qTail
  intro fuel
  induction fuel with
  | zero =>
    intro base e he
    have he0 : e = 0 := by
      simp only [pow_zero] at he
      omega
    subst he0
    simp [dpPowModFuel, dpToZModPoly_modMonic hn, dpToZModPoly]
  | succ fuel ih =>
    intro base e he
    simp only [dpPowModFuel]
    split_ifs with he0 heven
    · subst he0
      simp [dpToZModPoly_modMonic hn, dpToZModPoly]
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [ih _ (e / 2) hhalf, dpToZModPoly_modMonic hn, dpToZModPoly_mul,
        ← modByMonic_pow_eq hQmon, ← sq, ← pow_mul]
      have h2 : 2 * (e / 2) = e := by omega
      rw [h2]
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [dpToZModPoly_modMonic hn, dpToZModPoly_mul, ih _ (e / 2) hhalf,
        dpToZModPoly_modMonic hn, dpToZModPoly_mul, ← modByMonic_pow_eq hQmon, ← sq, ← pow_mul,
        modByMonic_mul_eq hQmon, modByMonic_modByMonic hQmon, ← modByMonic_mul_eq hQmon,
        ← pow_succ]
      have h2 : 2 * (e / 2) + 1 = e := by omega
      rw [h2]

/-- Computable binary repeated-squaring modular exponentiation on dense polynomials over `ℤ / nℤ`
modulo `X^d + qTail`, terminating in `⌊log₂ e⌋ + 1` squaring steps. -/
def dpPowMod (n : ℕ) (qTail base : List ℕ) (e : ℕ) : List ℕ :=
  dpPowModFuel n qTail e base e

/-- **Exact soundness of computable repeated squaring (`dpToZModPoly_powMod`):**
For every `n ≥ 2`, monic modulus tail `qTail`, dense polynomial `base`, and exponent `e`,
`dpToZModPoly n (dpPowMod n qTail base e) = ((dpToZModPoly n base) ^ e) %ₘ dpMonicPoly n qTail`. -/
theorem dpToZModPoly_powMod {n : ℕ} (hn : 2 ≤ n) (qTail base : List ℕ) (e : ℕ) :
    dpToZModPoly n (dpPowMod n qTail base e) =
      ((dpToZModPoly n base) ^ e) %ₘ dpMonicPoly n qTail :=
  dpToZModPoly_powModFuel hn qTail e base e Nat.lt_two_pow_self

/-- Untrimmed computable Agrawal–Biswas modular Freshman's Dream difference modulo
`(n, X^d + qTail)`. -/
def dpFreshmanDiffModRaw (n : ℕ) (qTail : List ℕ) : List ℕ :=
  let lhs := dpPowMod n qTail [1, 1] n
  let xn := dpPowMod n qTail [0, 1] n
  let rhs := dpModMonic n qTail (dpAdd n xn [1])
  dpModMonic n qTail (dpSub n lhs rhs)

/-- Canonical trimmed computable Agrawal–Biswas modular Freshman's Dream difference
`((X + 1)^n - (X^n + 1)) mod (n, X^d + qTail)` (`[]` iff congruent to `0`). Runs in
`O(log n · d^2)` arithmetic operations. -/
def dpFreshmanDiffMod (n : ℕ) (qTail : List ℕ) : List ℕ :=
  dpTrim n (dpFreshmanDiffModRaw n qTail)

/-- Exact soundness of `dpFreshmanDiffMod`: it computes
`((X + 1)^n - (X^n + 1)) %ₘ dpMonicPoly n qTail` in `(ZMod n)[X]`. -/
theorem dpToZModPoly_freshmanDiffMod {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ) :
    dpToZModPoly n (dpFreshmanDiffMod n qTail) =
      ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)) %ₘ
        dpMonicPoly n qTail := by
  have hQmon : (dpMonicPoly n qTail).Monic := monic_dpMonicPoly_of_two_le hn qTail
  unfold dpFreshmanDiffMod dpFreshmanDiffModRaw
  rw [dpToZModPoly_trim, dpToZModPoly_modMonic hn, dpToZModPoly_sub (by omega),
    dpToZModPoly_powMod hn, dpToZModPoly_modMonic hn, dpToZModPoly_add,
    dpToZModPoly_powMod hn]
  have hX1 : dpToZModPoly n [1, 1] = Polynomial.X + 1 := by
    simp [dpToZModPoly, add_comm]
  have hX : dpToZModPoly n [0, 1] = Polynomial.X := by
    simp [dpToZModPoly]
  have h1 : dpToZModPoly n [1] = 1 := by
    simp [dpToZModPoly]
  rw [hX1, hX, h1]
  rw [modByMonic_sub_eq hQmon, modByMonic_modByMonic hQmon, modByMonic_modByMonic hQmon,
    modByMonic_add_eq hQmon, modByMonic_modByMonic hQmon, ← modByMonic_add_eq hQmon,
    ← modByMonic_sub_eq hQmon]

/-- If `dpTrim n l` is nonempty (with `n ≥ 2`), then `dpToZModPoly n l ≠ 0`. -/
theorem dpToZModPoly_ne_zero_of_trim_ne_nil {n : ℕ} (hn : 2 ≤ n) (l : List ℕ)
    (hne : dpTrim n l ≠ []) : dpToZModPoly n l ≠ 0 := by
  rw [← dpToZModPoly_trim n l]
  have haux : ∀ p : List ℕ, dpTrim n p ≠ [] → dpToZModPoly n (dpTrim n p) ≠ 0 := by
    intro p
    induction p with
    | nil =>
      intro h
      exact absurd rfl h
    | cons c rest ih =>
      intro hne'
      simp only [dpTrim] at hne' ⊢
      split_ifs at hne' with h
      · exact absurd rfl hne'
      · simp only [h, ↓reduceIte, dpToZModPoly]
        intro hzero
        by_cases hr : dpTrim n rest = []
        · rw [hr, dpToZModPoly, mul_zero, add_zero] at hzero
          have h0 := congrArg (fun f : Polynomial (ZMod n) => f.coeff 0) hzero
          simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero, ZMod.natCast_mod] at h0
          have hc0 : c % n = 0 := by
            have hd := (ZMod.natCast_eq_zero_iff c n).mp h0
            exact Nat.mod_eq_zero_of_dvd hd
          exact h ⟨List.isEmpty_iff.mpr hr, hc0⟩
        · have hrest_ne : dpToZModPoly n (dpTrim n rest) ≠ 0 := ih hr
          have hdeg_pos : 0 < (Polynomial.X * dpToZModPoly n (dpTrim n rest)).natDegree := by
            have _instNt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
            rw [Polynomial.natDegree_X_mul hrest_ne]
            exact Nat.succ_pos _
          have hlead := congrArg (fun f : Polynomial (ZMod n) =>
            f.coeff (Polynomial.X * dpToZModPoly n (dpTrim n rest)).natDegree) hzero
          rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_zero,
            ite_eq_right_iff.mpr (fun h0 => absurd h0 hdeg_pos.ne'), zero_add,
            Polynomial.coeff_natDegree] at hlead
          have hXmul_ne : Polynomial.X * dpToZModPoly n (dpTrim n rest) ≠ 0 := by
            intro hx0
            have hx := congrArg (fun f : Polynomial (ZMod n) =>
              f.coeff ((dpToZModPoly n (dpTrim n rest)).natDegree + 1)) hx0
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hx
            exact Polynomial.leadingCoeff_ne_zero.mpr hrest_ne hx
          exact Polynomial.leadingCoeff_ne_zero.mpr hXmul_ne hlead
  exact haux l hne

/-- Soundness bridge from a computable nonzero `dpFreshmanDiffMod` witness directly to
compositeness `¬ Nat.Prime n`. -/
theorem not_prime_of_dpFreshmanDiffMod_ne_nil {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ)
    (hwit : dpFreshmanDiffMod n qTail ≠ []) : ¬ Nat.Prime n := by
  intro hprime
  have hzero := (ab03_freshmans_dream_sub_eq_zero_iff hn).mp hprime
  have hne : dpToZModPoly n (dpFreshmanDiffModRaw n qTail) ≠ 0 :=
    dpToZModPoly_ne_zero_of_trim_ne_nil hn (dpFreshmanDiffModRaw n qTail) hwit
  have heq : dpToZModPoly n (dpFreshmanDiffMod n qTail) =
      dpToZModPoly n (dpFreshmanDiffModRaw n qTail) :=
    dpToZModPoly_trim n _
  rw [← heq, dpToZModPoly_freshmanDiffMod hn qTail, hzero, Polynomial.zero_modByMonic] at hne
  exact hne rfl

/-! ## Section 4: Sharpness Separations and Kernel-Checked `decide` Witnesses -/

/-- Concrete `ZMod 2` arithmetic circuit computing the Frobenius polynomial `x_0^2 + x_0`. -/
def zmod2FermatCircuit : ArithCircuit (ZMod 2) 1 :=
  (ArithCircuit.input 0).mul (ArithCircuit.input 0) |>.add (ArithCircuit.input 0)

/-- The formal polynomial of `zmod2FermatCircuit` is `X 0 ^ 2 + X 0`. -/
theorem evalPoly_zmod2FermatCircuit :
    evalPoly zmod2FermatCircuit = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 := by
  unfold zmod2FermatCircuit
  rw [evalPoly_add, evalPoly_mul, evalPoly_input, sq]

/-- The quadratic polynomial `X^2 + X + 1` over `ZMod 2` is monic and irreducible. -/
theorem monic_and_irreducible_zmod2_quad :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).Monic ∧
      Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) := by
  set Q : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hQ_dp : Q = dpMonicPoly 2 [1, 1] := by
    simp [Q, dpMonicPoly, dpToZModPoly, add_assoc, add_comm]
  have hmon : Q.Monic := by
    rw [hQ_dp]
    exact monic_dpMonicPoly_of_two_le (by decide) [1, 1]
  have hdeg : Q.natDegree = 2 := by
    have hlt : (Polynomial.X + 1 : (ZMod 2)[X]).degree <
        (Polynomial.X ^ 2 : (ZMod 2)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      refine max_lt ?_ ?_
      · rw [Polynomial.degree_X]; decide
      · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
    change (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 2
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hno_root : ∀ x : ZMod 2, Q.eval x ≠ 0 := by
    intro x
    simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have hnot_unit : ¬ IsUnit Q := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hirr : Irreducible Q := by
    refine ⟨hnot_unit, ?_⟩
    intro a b hab
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_mul] at hab
      exact hmon.ne_zero hab
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero] at hab
      exact hmon.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      have hc_ne : a.coeff 0 ≠ 0 := by
        intro hc0
        apply ha_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc0, map_zero]
      exact (isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        have hc_ne : b.coeff 0 ≠ 0 := by
          intro hc0
          apply hb_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc0, map_zero]
        exact (isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have ha_le : a.degree ≤ 1 := by
          rw [Polynomial.degree_eq_natDegree ha_ne, ha1]
          exact le_refl _
        have ha_form := Polynomial.eq_X_add_C_of_degree_le_one ha_le
        have hlc1 : a.coeff 1 = 1 := by
          have hne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
          rw [Polynomial.leadingCoeff, ha1] at hne
          generalize a.coeff 1 = c at hne
          fin_cases c
          · exact absurd rfl hne
          · rfl
        set c : ZMod 2 := a.coeff 0
        have hroot_a : a.eval c = 0 := by
          conv_lhs => rw [ha_form]
          rw [hlc1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C, one_mul]
          have htwo : ∀ z : ZMod 2, z + z = 0 := by
            intro z
            fin_cases z <;> decide
          exact htwo c
        have hroot_Q : Q.eval c = 0 := by
          rw [hab, Polynomial.eval_mul, hroot_a, zero_mul]
        exact hno_root c hroot_Q
  exact ⟨hmon, hirr⟩

/-- **Sharpness 1 (`zmod2_fermat_vanishes_identically_vs_ab03`):**
Over `ZMod 2`, `zmod2FermatCircuit` computes the nonzero formal polynomial `x_0^2 + x_0`, yet
vanishes on **100%** of `(ZMod 2)^1` (so base-field Schwartz–Zippel has 100% error), whereas
Agrawal–Biswas modular reduction modulo the irreducible `Q(X) = X^2 + X + 1` outputs `1 ≠ 0`. -/
theorem zmod2_fermat_vanishes_identically_vs_ab03 :
    evalPoly zmod2FermatCircuit ≠ 0 ∧
    (∀ a : Fin 1 → ZMod 2, MvPolynomial.eval a (evalPoly zmod2FermatCircuit) = 0) ∧
    evalModPoly zmod2FermatCircuit 3 (Polynomial.X ^ 2 + Polynomial.X + 1) = 1 ∧
    evalModPoly zmod2FermatCircuit 3 (Polynomial.X ^ 2 + Polynomial.X + 1) ≠ 0 := by
  have hQmon : (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).Monic :=
    monic_and_irreducible_zmod2_quad.1
  have hne : evalPoly zmod2FermatCircuit ≠ 0 := by
    rw [evalPoly_zmod2FermatCircuit]
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 1) (ZMod 2) =>
      f.coeff (Finsupp.single 0 2)) h0
    have hX2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) =
        MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
    have hX1 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
    have h12 : (Finsupp.single (0 : Fin 1) 1) ≠ Finsupp.single (0 : Fin 1) 2 := by
      intro h
      have h0' := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
      simp at h0'
    rw [hX2, hX1] at hc
    change (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 2) (1 : ZMod 2)).coeff
        (Finsupp.single 0 2) +
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) (1 : ZMod 2)).coeff
        (Finsupp.single 0 2) = 0 at hc
    simp [MvPolynomial.coeff_monomial, h12] at hc
  have hvan : ∀ a : Fin 1 → ZMod 2, MvPolynomial.eval a (evalPoly zmod2FermatCircuit) = 0 := by
    intro a
    rw [evalPoly_zmod2FermatCircuit, map_add, map_pow, MvPolynomial.eval_X]
    generalize a 0 = x
    fin_cases x <;> decide
  have hev : evalModPoly zmod2FermatCircuit 3 (Polynomial.X ^ 2 + Polynomial.X + 1) = 1 := by
    rw [ab03_evalModPoly_correct _ 3 _ hQmon, evalPoly_zmod2FermatCircuit, map_add, map_pow]
    simp only [kroneckerMap, MvPolynomial.eval₂Hom_X', Fin.val_zero, pow_zero, pow_one]
    have h1deg : (1 : (ZMod 2)[X]).degree <
        (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).degree := by
      have hQdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).degree = (2 : WithBot ℕ) := by
        have hlt : (Polynomial.X + 1 : (ZMod 2)[X]).degree <
            (Polynomial.X ^ 2 : (ZMod 2)[X]).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
            (max_lt (by rw [Polynomial.degree_X]; decide)
              (lt_of_le_of_lt Polynomial.degree_one_le (by decide)))
        rw [add_assoc, Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
        rfl
      rw [hQdeg]
      exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
    have hdvd : (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) ∣
        (Polynomial.X ^ 2 + Polynomial.X) - 1 := by
      refine ⟨1, ?_⟩
      have h2 : (-1 : (ZMod 2)[X]) = 1 := by
        ext k
        simp only [Polynomial.coeff_neg, Polynomial.coeff_one]
        split_ifs <;> decide
      calc
        Polynomial.X ^ 2 + Polynomial.X - 1
            = Polynomial.X ^ 2 + Polynomial.X + (-1) := sub_eq_add_neg _ _
        _ = Polynomial.X ^ 2 + Polynomial.X + 1 := by rw [h2]
        _ = (Polynomial.X ^ 2 + Polynomial.X + 1) * 1 := (mul_one _).symm
    have hmod := modByMonic_eq_of_dvd_sub hQmon hdvd
    rwa [(Polynomial.modByMonic_eq_self_iff hQmon).mpr h1deg] at hmod
  exact ⟨hne, hvan, hev, by rw [hev]; exact one_ne_zero⟩

/-- Helper: `a ^ (k * (p - 1) + 1) = a` in `ZMod p` for every prime `p`, every `k : ℕ`, and every
`a : ZMod p`. -/
theorem zmod_pow_mul_pred_add_one {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (a : ZMod p) :
    a ^ (k * (p - 1) + 1) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (k + 1) * (p - 1) + 1 = (k * (p - 1) + 1) + (p - 1) := by ring
    rw [hsplit, pow_add, ih, ← pow_succ', Nat.sub_add_cancel hp.out.pos, ZMod.pow_card]

/-- Helper: `561 ∣ a ^ 561 - a` in `ℤ` for every `a : ℕ`, via Korselt's criterion on
`561 = 3 · 11 · 17`. -/
theorem carmichael_561_dvd_pow_sub (a : ℕ) :
    (561 : ℤ) ∣ (a : ℤ) ^ 561 - (a : ℤ) := by
  have h3 : ((3 : ℕ) : ℤ) ∣ (a : ℤ) ^ 561 - (a : ℤ) := by
    have _inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using sub_eq_zero.mpr (zmod_pow_mul_pred_add_one (p := 3) 280 (a : ZMod 3))
  have h11 : ((11 : ℕ) : ℤ) ∣ (a : ℤ) ^ 561 - (a : ℤ) := by
    have _inst11 : Fact (Nat.Prime 11) := ⟨by decide⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using sub_eq_zero.mpr (zmod_pow_mul_pred_add_one (p := 11) 56 (a : ZMod 11))
  have h17 : ((17 : ℕ) : ℤ) ∣ (a : ℤ) ^ 561 - (a : ℤ) := by
    have _inst17 : Fact (Nat.Prime 17) := ⟨by decide⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using sub_eq_zero.mpr (zmod_pow_mul_pred_add_one (p := 17) 35 (a : ZMod 17))
  have h33 : (33 : ℤ) ∣ (a : ℤ) ^ 561 - (a : ℤ) := by
    have hcop : IsCoprime (3 : ℤ) 11 := ⟨4, -1, by norm_num⟩
    simpa using hcop.mul_dvd (by exact_mod_cast h3) (by exact_mod_cast h11)
  have h561 : (561 : ℤ) ∣ (a : ℤ) ^ 561 - (a : ℤ) := by
    have hcop : IsCoprime (33 : ℤ) 17 := ⟨-1, 2, by norm_num⟩
    simpa using hcop.mul_dvd h33 (by exact_mod_cast h17)
  exact h561

/-- Explicit evaluation `Nat.choose 561 3 = 29269240` (congruent to `187 ≠ 0` modulo `561`). -/
theorem choose_561_3_eq : Nat.choose 561 3 = 29269240 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 561 3
  have hdesc : Nat.descFactorial 561 3 = 175615440 := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hdesc, hfac] at h
  omega

/-- **Sharpness 2 (`carmichael_561_passes_fermat_fails_ab03`):**
The smallest Carmichael number `561 = 3 · 11 · 17` is composite, passes scalar Fermat
`a ^ 561 = a` for **100%** of `a : ZMod 561`, yet is caught by Agrawal–Biswas both in the full
polynomial ring `(X + 1)^561 ≠ X^561 + 1` (with explicit `Nat.choose 561 3 % 561 = 187 ≠ 0`) and
modulo the degree-2 polynomial `Q(X) = X^2 + X + 1`. -/
theorem carmichael_561_passes_fermat_fails_ab03 :
    ¬ Nat.Prime 561 ∧
    (∀ a : ZMod 561, a ^ 561 = a) ∧
    (Nat.choose 561 3 : ZMod 561) ≠ 0 ∧
    (Polynomial.X + 1 : Polynomial (ZMod 561)) ^ 561 ≠ Polynomial.X ^ 561 + 1 ∧
    ((Polynomial.X + 1 : Polynomial (ZMod 561)) ^ 561 - (Polynomial.X ^ 561 + 1)) %ₘ
      (Polynomial.X ^ 2 + Polynomial.X + 1) ≠ 0 := by
  have hcomp : ¬ Nat.Prime 561 := by
    intro h
    rcases h.eq_one_or_self_of_dvd 3 ⟨187, rfl⟩ with h1 | h2 <;> omega
  have hfermat : ∀ a : ZMod 561, a ^ 561 = a := by
    intro a
    have hdvd := carmichael_561_dvd_pow_sub a.val
    have h0 : (((a.val : ℤ) ^ 561 - (a.val : ℤ) : ℤ) : ZMod 561) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 561).mpr hdvd
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.mp h0
  have hch : (Nat.choose 561 3 : ZMod 561) ≠ 0 := by
    rw [choose_561_3_eq]
    intro h0
    have hdvd : 561 ∣ 29269240 := (ZMod.natCast_eq_zero_iff 29269240 561).mp h0
    have hmod : 29269240 % 561 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod 561)) ^ 561 ≠ Polynomial.X ^ 561 + 1 := by
    intro heq
    exact hcomp ((ab03_freshmans_dream_iff_prime (by omega)).mpr heq)
  have hmod :
      ((Polynomial.X + 1 : Polynomial (ZMod 561)) ^ 561 - (Polynomial.X ^ 561 + 1)) %ₘ
        (Polynomial.X ^ 2 + Polynomial.X + 1) ≠ 0 := by
    have hQ : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 561)) =
        dpMonicPoly 561 [1, 1] := by
      simp [dpMonicPoly, dpToZModPoly, add_assoc, add_comm]
    rw [hQ, ← dpToZModPoly_freshmanDiffMod (by omega) [1, 1]]
    have hwit : dpFreshmanDiffMod 561 [1, 1] ≠ [] := by decide
    have heq : dpToZModPoly 561 (dpFreshmanDiffMod 561 [1, 1]) =
        dpToZModPoly 561 (dpFreshmanDiffModRaw 561 [1, 1]) := dpToZModPoly_trim 561 _
    rw [heq]
    exact dpToZModPoly_ne_zero_of_trim_ne_nil (by omega) (dpFreshmanDiffModRaw 561 [1, 1]) hwit
  exact ⟨hcomp, hfermat, hch, hpoly, hmod⟩

/-- **Sharpness 3 (`kronecker_base_collision_sharpness`):**
If the Kronecker base `D` does not strictly exceed individual variable degrees (`D ≤ deg`),
distinct monomials collide: over any nontrivial commutative ring `R`, `P = x_0^2 - x_1 ≠ 0`
satisfies `kroneckerMap 2 P = 0` at `D = 2`, whereas at `D = 3 > 2`, `kroneckerMap 3 P ≠ 0`. -/
theorem kronecker_base_collision_sharpness {R : Type} [CommRing R] [Nontrivial R] :
    let P : MvPolynomial (Fin 2) R := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    P ≠ 0 ∧ kroneckerMap 2 P = 0 ∧ kroneckerMap 3 P ≠ 0 := by
  dsimp only
  set P : MvPolynomial (Fin 2) R := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 2) R => f.coeff (Finsupp.single 1 1)) h0
    have hX2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) R) =
        MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
    have h01 : (Finsupp.single (0 : Fin 2) 2) ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp at h1
    rw [show P = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 from rfl, hX2, hX1] at hc
    change (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (1 : R)).coeff
        (Finsupp.single 1 1) -
      (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : R)).coeff
        (Finsupp.single 1 1) = 0 at hc
    simp [MvPolynomial.coeff_monomial, h01] at hc
  have hcol : kroneckerMap 2 P = 0 := by
    simp [P, kroneckerMap]
  have hsep : kroneckerMap 3 P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial R => f.coeff 2) h0
    simp only [P, kroneckerMap, map_sub, map_pow, MvPolynomial.eval₂Hom_X', Fin.val_zero,
      pow_zero, pow_one, Fin.val_one, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    norm_num at hc
  exact ⟨hPne, hcol, hsep⟩

/-- **Executable `decide` Witness 1 (`decide_zmod2_pit_witness`):**
Computable Horner modular reduction verifies `X^2 + X mod (X^2 + X + 1) = 1` over `ZMod 2`. -/
theorem decide_zmod2_pit_witness :
    dpTrim 2 (dpModMonic 2 [1, 1] [0, 1, 1]) = [1] := by
  decide

/-- **Executable `decide` Witness 2 (`decide_prime_freshman_witnesses`):**
Computable modular Freshman's Dream evaluation passes identically for primes `n = 5` and `n = 7`
modulo `X^2 + X + 1`, and also passes modulo `X^3 + X + 1`. -/
theorem decide_prime_freshman_witnesses :
    dpFreshmanDiffMod 5 [1, 1] = [] ∧
    dpFreshmanDiffMod 7 [1, 1] = [] ∧
    dpFreshmanDiffMod 5 [1, 1, 0] = [] ∧
    dpFreshmanDiffMod 7 [1, 1, 0] = [] := by
  decide

/-- **Executable `decide` Witness 3 (`decide_composite_carmichael_rejection_witnesses`):**
Computable modular Freshman's Dream evaluation modulo `X^2 + X + 1` rejects composites
`n = 4, 6, 9, 15` and the Carmichael number `n = 561` in milliseconds of kernel reduction. -/
theorem decide_composite_carmichael_rejection_witnesses :
    dpFreshmanDiffMod 4 [1, 1] ≠ [] ∧
    dpFreshmanDiffMod 6 [1, 1] ≠ [] ∧
    dpFreshmanDiffMod 9 [1, 1] ≠ [] ∧
    dpFreshmanDiffMod 15 [1, 1] ≠ [] ∧
    dpFreshmanDiffMod 561 [1, 1] ≠ [] := by
  decide

/-- Combined soundness corollary of `decide_composite_carmichael_rejection_witnesses`: each of
`4, 6, 9, 15, 561` is proved composite purely via the computable modular polynomial witness. -/
theorem composite_from_decide_witnesses :
    ¬ Nat.Prime 4 ∧ ¬ Nat.Prime 6 ∧ ¬ Nat.Prime 9 ∧ ¬ Nat.Prime 15 ∧ ¬ Nat.Prime 561 := by
  have hw := decide_composite_carmichael_rejection_witnesses
  exact ⟨not_prime_of_dpFreshmanDiffMod_ne_nil (by omega) [1, 1] hw.1,
    not_prime_of_dpFreshmanDiffMod_ne_nil (by omega) [1, 1] hw.2.1,
    not_prime_of_dpFreshmanDiffMod_ne_nil (by omega) [1, 1] hw.2.2.1,
    not_prime_of_dpFreshmanDiffMod_ne_nil (by omega) [1, 1] hw.2.2.2.1,
    not_prime_of_dpFreshmanDiffMod_ne_nil (by omega) [1, 1] hw.2.2.2.2⟩

end PNP.AB03
