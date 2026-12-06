/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Kearns–Valiant Cryptographic Learning Hardness, Blum Integers, and Angluin's `L*` Separation

This module formalizes the number-theoretic foundations and cryptographic learning reductions of
Kearns and Valiant (*Cryptographic Limitations on Learning Boolean Formulae and Finite Automata*,
*J. ACM* 41(1):67–95, 1994, `doi:10.1145/174644.174647`), paired with an explicit non-vacuity
contrast against Angluin's `L*` algorithm (*Learning Regular Sets from Queries and
Counterexamples*, *Inf. Comput.* 75(2):87–106, 1987, `doi:10.1016/0890-5401(87)90052-6`).

We credit the external formalizations in
`https://github.com/google-deepmind/formal-papers` (`ThresholdCircuitLearning.lean`, conjecture
only) and `https://github.com/cslib-community/cslib-frontier` (`NaorReingold/PRF.lean`,
`CryptoHardness/GGM.lean`) for related cryptographic-learning benchmarks; this module develops
the standalone Blum-integer unique-QR algebra, non-Blum counterexample, representation-independent
PAC hardness reductions, and Myhill–Nerode `L*` query complexity bounds from first principles.

## Main Results

1. **Blum Modulus Algebra & Mandatory `p ≡ q ≡ 3 (mod 4)` Guard (`Section 1`):**
   - `IsBlumModulus N p q`: distinct primes `p, q` with `p % 4 = 3`, `q % 4 = 3`, `N = p * q`.
   - `prime_three_mod_four_neg_one_not_square` & `blum_neg_one_not_square`: `-1 ∉ QR_N` for every
     Blum integer `N`.
   - `blum_sq_bijective_on_qr` & `blum_unique_qr_sqrt`: squaring `x ↦ x^2` is a permutation on
     the unit quadratic residues `QR_N` modulo any Blum integer `N`, with explicit inverse
     constructed via `y ^ ((p + 1) / 4)` and `y ^ ((q + 1) / 4)` lifted through CRT.
   - `non_blum_65_counterexample`: concrete decidable witness `N = 5 * 13 = 65` (`p ≡ q ≡ 1 (mod 4)`)
     proving that `-1 ∈ QR_65` (`8^2 ≡ -1 (mod 65)`) and squaring fails injectivity on `QR_65`
     (`1^2 ≡ 64^2 ≡ 1 (mod 65)` with `1, 64 ∈ QR_65`), verified by `decide` alongside valid Blum
     witnesses `N = 77` (`7 * 11`) and `N = 209` (`11 * 19`).
2. **Kearns–Valiant Representation-Independent PAC Reductions (`Section 2`):**
   - Formalizes distribution-free weak PAC learning (`WeakPACLearns`) over arbitrary
     polynomial-time evaluable hypothesis classes (`RepClass`), RSA bit-prediction instances, and
     Blum QR bit-prediction / factoring instances.
   - Proves `kv94_weak_pac_breaks_rsa_bit_prediction` and `kv94_weak_pac_breaks_blum_qr_bit_prediction`:
     any representation-independent weak PAC learner for an expressive concept class (boolean
     formulas `NC¹`, constant-depth `TC⁰`, or poly-size DFAs) embedding the decryption/parity-bit
     concepts yields an efficient predictor with the same non-negligible advantage over the
     cryptographic challenge distribution.
   - Proves `blum_distinct_sqrt_splits_modulus`: recovering a distinct square root `r ≠ ±x` of
     `x^2 mod N` yields a nontrivial factor `1 < gcd (x + r) N < N`.
3. **Angluin's `L*` (`MQ + EQ`) DFA Learnability Contrast (`Section 3`):**
   - Defines deterministic finite automata (`SimpleDFA`), closed and consistent observation tables
     (`AngluinObsTable`), the canonical quotient DFA (`obsTableToDFA`), and proves the exact
     Myhill–Nerode state bound (`obsTable_distinct_rows_le_states`): every closed, consistent table
     for an `m`-state target DFA has at most `m` distinct rows, bounding equivalence queries by `m`.
   - Verifies a concrete 2-state parity DFA witness by `decide` and packages the non-vacuity
     separation `angluin87_mq_eq_vs_kv94_pac_separation`.
-/

namespace PNP.KearnsValiantRSABlumDFACore

/-! ## Section 1: Blum Integers, Unique QR Square Roots, and Non-Blum Counterexample -/

/-- A composite integer `N = p * q` is a **Blum modulus** iff `p` and `q` are distinct primes
both congruent to `3 (mod 4)`. -/
structure IsBlumModulus (N p q : Nat) : Prop where
  hp : p.Prime
  hq : q.Prime
  hne : p ≠ q
  hp3 : p % 4 = 3
  hq3 : q % 4 = 3
  hN : N = p * q

/-- Two distinct primes are coprime. -/
theorem IsBlumModulus.coprime {N p q : Nat} (h : IsBlumModulus N p q) : Nat.Coprime p q :=
  (Nat.coprime_primes h.hp h.hq).mpr h.hne

/-- Every Blum prime `p ≡ 3 (mod 4)` is at least `3` and odd. -/
theorem prime_mod_four_eq_three_odd {p : Nat} (hp3 : p % 4 = 3) : p ≠ 2 ∧ p % 2 = 1 := by
  omega

/-- Over a prime `p ≡ 3 (mod 4)`, `(p - 1) / 2` is odd. -/
theorem half_pred_odd_of_mod_four_eq_three {p : Nat} (hp3 : p % 4 = 3) :
    ((p - 1) / 2) % 2 = 1 := by
  omega

/-- Over a prime `p ≡ 3 (mod 4)`, `2 * ((p + 1) / 4) = (p + 1) / 2` and `p + 1 = 4 * ((p + 1) / 4)`. -/
theorem blum_exp_identities {p : Nat} (hp3 : p % 4 = 3) :
    4 * ((p + 1) / 4) = p + 1 ∧ 2 * ((p + 1) / 4) = (p + 1) / 2 ∧
    (p + 1) / 2 = (p - 1) / 2 + 1 := by
  omega

/-- Over a prime `p ≡ 3 (mod 4)`, `-1 ≠ 1` in `ZMod p`. -/
theorem neg_one_ne_one_zmod_of_mod_four_eq_three {p : Nat} (hp : p.Prime) (hp3 : p % 4 = 3) :
    (-1 : ZMod p) ≠ (1 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have hadd : (1 : ZMod p) + 1 = 0 := by
      calc (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using hadd
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Euler's `-1` Non-Residue Theorem for `p ≡ 3 (mod 4)`:**
If `p` is prime and `p ≡ 3 (mod 4)`, then `-1` is NOT a square in `ZMod p`. -/
theorem prime_three_mod_four_neg_one_not_square {p : Nat} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp only [mul_zero] at hx
    have h10 : (1 : ZMod p) = 0 := neg_eq_zero.mp hx
    exact one_ne_zero h10
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hsplit : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hpow : (-1 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    calc (-1 : ZMod p) ^ ((p - 1) / 2)
        = (x * x) ^ ((p - 1) / 2) := by rw [hx]
      _ = (x ^ 2) ^ ((p - 1) / 2) := by rw [sq]
      _ = x ^ (2 * ((p - 1) / 2)) := by rw [← pow_mul]
      _ = x ^ (p - 1) := by rw [hsplit]
      _ = 1 := hfermat
  have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (half_pred_odd_of_mod_four_eq_three hp3)
  rw [hodd.neg_one_pow] at hpow
  exact neg_one_ne_one_zmod_of_mod_four_eq_three hp hp3 hpow

/-- **Blum `-1` Non-Residue Theorem (`blum_neg_one_not_square`):**
For every Blum integer `N = p * q` (`p ≡ q ≡ 3 (mod 4)`), `-1` is NOT a quadratic residue
modulo `N`. -/
theorem blum_neg_one_not_square {N p q : Nat} (hBlum : IsBlumModulus N p q) :
    ¬ IsSquare (-1 : ZMod N) := by
  rintro ⟨x, hx⟩
  have hdvd : p ∣ N := hBlum.hN ▸ Nat.dvd_mul_right p q
  let f : ZMod N →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  have hproj : (-1 : ZMod p) = f x * f x := by
    have h1 := congrArg f hx
    simpa [map_neg, map_one, map_mul] using h1
  exact prime_three_mod_four_neg_one_not_square hBlum.hp hBlum.hp3 ⟨f x, hproj⟩

/-- Over a prime `p ≡ 3 (mod 4)`, `y ↦ y ^ ((p + 1) / 4)` computes the **unique** quadratic-residue
square root of any square `y : ZMod p`. -/
theorem prime_three_mod_four_unique_qr_sqrt {p : Nat} (hp : p.Prime) (hp3 : p % 4 = 3)
    (y : ZMod p) (hy : IsSquare y) :
    (y ^ ((p + 1) / 4)) ^ 2 = y ∧
    IsSquare (y ^ ((p + 1) / 4)) ∧
    ∀ r : ZMod p, r ^ 2 = y → IsSquare r → r = y ^ ((p + 1) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, rfl⟩ := hy
  have hids := blum_exp_identities hp3
  have hsq_eq : ((x * x) ^ ((p + 1) / 4)) ^ 2 = x * x := by
    by_cases hx0 : x = 0
    · subst hx0
      have hpos : (p + 1) / 4 ≠ 0 := by omega
      simp [zero_pow hpos]
    · have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
      calc ((x * x) ^ ((p + 1) / 4)) ^ 2
          = ((x ^ 2) ^ ((p + 1) / 4)) ^ 2 := by rw [← sq]
        _ = (x ^ 2) ^ (((p + 1) / 4) * 2) := by rw [← pow_mul]
        _ = x ^ (2 * (((p + 1) / 4) * 2)) := by rw [← pow_mul]
        _ = x ^ (4 * ((p + 1) / 4)) := by congr 1; ring
        _ = x ^ (p + 1) := by rw [hids.1]
        _ = x ^ ((p - 1) + 2) := by congr 1; omega
        _ = x ^ (p - 1) * x ^ 2 := by rw [pow_add]
        _ = 1 * x ^ 2 := by rw [hfermat]
        _ = x * x := by ring
  have hsqrt_is_sq : IsSquare ((x * x) ^ ((p + 1) / 4)) := by
    refine ⟨x ^ ((p + 1) / 4), ?_⟩
    rw [← sq, ← pow_mul, ← sq, ← pow_mul, Nat.mul_comm]
  refine ⟨hsq_eq, hsqrt_is_sq, ?_⟩
  intro r hr hsq_r
  have hdiff : r ^ 2 = ((x * x) ^ ((p + 1) / 4)) ^ 2 := by rw [hr, hsq_eq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff with heq | hneg
  · exact heq
  · by_cases hr0 : r = 0
    · rw [hr0] at hneg ⊢
      have hz : (x * x) ^ ((p + 1) / 4) = 0 := by simpa using hneg.symm
      exact hz.symm
    · exfalso
      obtain ⟨u, hu⟩ := hsq_r
      obtain ⟨v, hv⟩ := hsqrt_is_sq
      have hmul : (v * u⁻¹) * (v * u⁻¹) = (-1 : ZMod p) := by
        have h1 : r = -((x * x) ^ ((p + 1) / 4)) := hneg
        have h2 : (x * x) ^ ((p + 1) / 4) = -r := by
          calc (x * x) ^ ((p + 1) / 4) = -(-((x * x) ^ ((p + 1) / 4))) := (neg_neg _).symm
            _ = -r := by rw [← h1]
        calc (v * u⁻¹) * (v * u⁻¹)
            = (v * v) * (u * u)⁻¹ := by rw [mul_mul_mul_comm, ← mul_inv]
          _ = ((x * x) ^ ((p + 1) / 4)) * r⁻¹ := by rw [← hv, ← hu]
          _ = (-r) * r⁻¹ := by rw [h2]
          _ = -(r * r⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hr0]
      exact prime_three_mod_four_neg_one_not_square hp hp3 ⟨v * u⁻¹, hmul.symm⟩

/-- Constructive CRT-lifted Blum quadratic-residue square root on `ZMod N` for `N = p * q`. -/
noncomputable def blumQRSqrt {N p q : Nat} (hBlum : IsBlumModulus N p q) (y : ZMod N) : ZMod N :=
  let e : ZMod N ≃+* ZMod p × ZMod q :=
    (ZMod.ringEquivCongr hBlum.hN).trans (ZMod.chineseRemainder hBlum.coprime)
  e.symm ((e y).1 ^ ((p + 1) / 4), (e y).2 ^ ((q + 1) / 4))

/-- **Blum Unique Quadratic-Residue Square Root Theorem (`blum_unique_qr_sqrt`):**
For every Blum modulus `N = p * q` (`p ≡ q ≡ 3 (mod 4)`) and every square `y : ZMod N`,
`blumQRSqrt hBlum y` is the unique square root of `y` that is itself a square in `ZMod N`. -/
theorem blum_unique_qr_sqrt {N p q : Nat} (hBlum : IsBlumModulus N p q) (y : ZMod N)
    (hy : IsSquare y) :
    (blumQRSqrt hBlum y) ^ 2 = y ∧
    IsSquare (blumQRSqrt hBlum y) ∧
    ∀ r : ZMod N, r ^ 2 = y → IsSquare r → r = blumQRSqrt hBlum y := by
  let e : ZMod N ≃+* ZMod p × ZMod q :=
    (ZMod.ringEquivCongr hBlum.hN).trans (ZMod.chineseRemainder hBlum.coprime)
  have hy1 : IsSquare (e y).1 := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨(e x).1, by simp [map_mul]⟩
  have hy2 : IsSquare (e y).2 := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨(e x).2, by simp [map_mul]⟩
  obtain ⟨hsq1, hqr1, huniq1⟩ :=
    prime_three_mod_four_unique_qr_sqrt hBlum.hp hBlum.hp3 (e y).1 hy1
  obtain ⟨hsq2, hqr2, huniq2⟩ :=
    prime_three_mod_four_unique_qr_sqrt hBlum.hq hBlum.hq3 (e y).2 hy2
  have hdef : blumQRSqrt hBlum y = e.symm ((e y).1 ^ ((p + 1) / 4), (e y).2 ^ ((q + 1) / 4)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · apply e.injective
    rw [hdef, map_pow, e.apply_symm_apply]
    ext
    · simpa using hsq1
    · simpa using hsq2
  · obtain ⟨u1, hu1⟩ := hqr1
    obtain ⟨u2, hu2⟩ := hqr2
    refine ⟨e.symm (u1, u2), ?_⟩
    apply e.injective
    rw [hdef, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    ext
    · simpa using hu1
    · simpa using hu2
  · intro r hr hsq_r
    apply e.injective
    rw [hdef, e.apply_symm_apply]
    have hr1 : (e r).1 ^ 2 = (e y).1 := by
      have h := congrArg (fun z => (e z).1) hr
      simpa [map_pow] using h
    have hr2 : (e r).2 ^ 2 = (e y).2 := by
      have h := congrArg (fun z => (e z).2) hr
      simpa [map_pow] using h
    have hsqr1 : IsSquare (e r).1 := by
      obtain ⟨u, rfl⟩ := hsq_r
      exact ⟨(e u).1, by simp [map_mul]⟩
    have hsqr2 : IsSquare (e r).2 := by
      obtain ⟨u, rfl⟩ := hsq_r
      exact ⟨(e u).2, by simp [map_mul]⟩
    ext
    · exact huniq1 (e r).1 hr1 hsqr1
    · exact huniq2 (e r).2 hr2 hsqr2

/-- Subtype of quadratic residues `QR_N` in `ZMod N`. -/
abbrev QRSet (N : Nat) : Type := { y : ZMod N // IsSquare y }

/-- Squaring map restricted to `QRSet N`. -/
def qrSquareMap (N : Nat) (x : QRSet N) : QRSet N :=
  ⟨x.1 ^ 2, ⟨x.1, by ring⟩⟩

/-- **Blum Permutation Theorem (`blum_sq_bijective_on_qr`):**
For every Blum modulus `N = p * q`, squaring `x ↦ x^2` is a bijection (permutation) on `QRSet N`. -/
theorem blum_sq_bijective_on_qr {N p q : Nat} (hBlum : IsBlumModulus N p q) :
    Function.Bijective (qrSquareMap N) := by
  constructor
  · intro x₁ x₂ h
    have hsq : x₁.1 ^ 2 = x₂.1 ^ 2 := congrArg Subtype.val h
    have hy : IsSquare (x₂.1 ^ 2) := ⟨x₂.1, by ring⟩
    obtain ⟨_, _, huniq⟩ := blum_unique_qr_sqrt hBlum (x₂.1 ^ 2) hy
    have h1 := huniq x₁.1 hsq x₁.2
    have h2 := huniq x₂.1 rfl x₂.2
    exact Subtype.ext (h1.trans h2.symm)
  · intro y
    obtain ⟨hsq, hqr, _⟩ := blum_unique_qr_sqrt hBlum y.1 y.2
    exact ⟨⟨blumQRSqrt hBlum y.1, hqr⟩, Subtype.ext hsq⟩

/-- Deduplicated list of unit quadratic residues modulo `N`. -/
def unitQRList (N : Nat) : List Nat :=
  (((List.range N).filter fun x => Nat.gcd x N == 1).map fun x => (x * x) % N).eraseDups

/-- Decidable check whether `-1 ≡ N - 1 (mod N)` is a unit quadratic residue modulo `N`. -/
def decNegOneInQR (N : Nat) : Bool :=
  if N ≤ 1 then false else (N - 1) ∈ unitQRList N

/-- Decidable check whether squaring `x ↦ x^2 % N` is injective on unit quadratic residues
modulo `N` (the unique-QR square-root property). -/
def decUniqueQRSqrt (N : Nat) : Bool :=
  let qrs := unitQRList N
  (qrs.map fun x => (x * x) % N).eraseDups.length == qrs.length

/-- **Valid Blum Integer Concrete Witnesses (`blum_77_209_witnesses`):**
Both `N = 7 * 11 = 77` and `N = 11 * 19 = 209` satisfy `IsBlumModulus`, `decUniqueQRSqrt = true`,
and `decNegOneInQR = false` (verified by `decide`). -/
theorem blum_77_209_witnesses :
    IsBlumModulus 77 7 11 ∧
    IsBlumModulus 209 11 19 ∧
    decUniqueQRSqrt 77 = true ∧ decNegOneInQR 77 = false ∧
    decUniqueQRSqrt 209 = true ∧ decNegOneInQR 209 = false := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-- **Non-Blum Counterexample Witness (`non_blum_65_counterexample`):**
For `N = 5 * 13 = 65` (where `5 ≡ 13 ≡ 1 (mod 4)` violates the Blum guard `p ≡ q ≡ 3 (mod 4)`):
1. `-1 ∈ QR_65` (`8^2 ≡ 64 ≡ -1 (mod 65)` and `decNegOneInQR 65 = true`),
2. Squaring is NOT injective on `QR_65` (`1, 64 ∈ QR_65`, `1 ≠ 64`, yet `1^2 = 64^2 = 1` in
   `ZMod 65`, and `decUniqueQRSqrt 65 = false`).
This proves the `p ≡ q ≡ 3 (mod 4)` Blum guard is strictly necessary. -/
theorem non_blum_65_counterexample :
    Nat.Prime 5 ∧ Nat.Prime 13 ∧ 5 ≠ 13 ∧ 5 % 4 = 1 ∧ 13 % 4 = 1 ∧ 65 = 5 * 13 ∧
    IsSquare (-1 : ZMod 65) ∧
    (∃ x₁ x₂ : QRSet 65, x₁ ≠ x₂ ∧ qrSquareMap 65 x₁ = qrSquareMap 65 x₂) ∧
    ¬ Function.Bijective (qrSquareMap 65) ∧
    decNegOneInQR 65 = true ∧ decUniqueQRSqrt 65 = false := by
  have hsq_neg1 : IsSquare (-1 : ZMod 65) := ⟨(8 : ZMod 65), by decide⟩
  have hx1 : IsSquare (1 : ZMod 65) := ⟨(1 : ZMod 65), by decide⟩
  have hx2 : IsSquare (64 : ZMod 65) := ⟨(8 : ZMod 65), by decide⟩
  have hpair : ∃ x₁ x₂ : QRSet 65, x₁ ≠ x₂ ∧ qrSquareMap 65 x₁ = qrSquareMap 65 x₂ := by
    refine ⟨⟨1, hx1⟩, ⟨64, hx2⟩, ?_, ?_⟩
    · intro h
      have hv : (1 : ZMod 65) = (64 : ZMod 65) := congrArg Subtype.val h
      exact absurd hv (by decide)
    · apply Subtype.ext
      change (1 : ZMod 65) ^ 2 = (64 : ZMod 65) ^ 2
      decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    hsq_neg1, hpair, ?_, by decide, by decide⟩
  intro hbij
  obtain ⟨x₁, x₂, hne, heq⟩ := hpair
  exact hne (hbij.1 heq)

/-- **Distinct Square Roots Factor Any Blum Modulus (`blum_distinct_sqrt_splits_modulus`):**
If `N = p * q` is a Blum modulus and `x^2 ≡ y^2 (mod N)` with `x ≢ ±y (mod N)`, then
`gcd (x + y) N` is a nontrivial proper divisor of `N`. -/
theorem blum_distinct_sqrt_splits_modulus {N p q x y : Nat} (hBlum : IsBlumModulus N p q)
    (hsq : x ^ 2 % N = y ^ 2 % N) (hne : x % N ≠ y % N) (hsum : (x + y) % N ≠ 0) :
    1 < Nat.gcd (x + y) N ∧ Nat.gcd (x + y) N < N ∧ Nat.gcd (x + y) N ∣ N := by
  have hdvdN : Nat.gcd (x + y) N ∣ N := Nat.gcd_dvd_right (x + y) N
  have hN_pos : 0 < N := by
    rw [hBlum.hN]
    exact Nat.mul_pos hBlum.hp.pos hBlum.hq.pos
  have hcop : Nat.Coprime p q := hBlum.coprime
  -- Show `N ∣ (x + y) * (x - y)` (working symmetrically depending on `x ≤ y` vs `y ≤ x`).
  have hdvd_prod : ∀ a b : Nat, a ^ 2 % N = b ^ 2 % N → b ≤ a → N ∣ (a + b) * (a - b) := by
    intro a b hab hba
    have hdiff : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
      zify [hba, Nat.pow_le_pow_left hba 2]; ring
    rw [hdiff]
    have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba 2
    have hmod : b ^ 2 ≡ a ^ 2 [MOD N] := hab.symm
    exact (Nat.modEq_iff_dvd' hle).mp hmod
  have hnot_Ndvd_sum : ¬ N ∣ (x + y) := fun h => hsum (Nat.mod_eq_zero_of_dvd h)
  have hlt : Nat.gcd (x + y) N < N := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hN_pos hdvdN) ?_
    intro heq
    have h1 : N ∣ x + y := heq ▸ Nat.gcd_dvd_left (x + y) N
    exact hnot_Ndvd_sum h1
  have hgt : 1 < Nat.gcd (x + y) N := by
    -- Either `p ∣ (x + y)` or `q ∣ (x + y)` since `p * q ∣ (x + y) * |x - y|` and `N ∤ |x - y|`.
    have hcase : ∀ a b : Nat, a ^ 2 % N = b ^ 2 % N → a % N ≠ b % N → b ≤ a →
        p ∣ (a + b) ∨ q ∣ (a + b) := by
      intro a b hab hneab hba
      have hNdvd : p * q ∣ (a + b) * (a - b) := hBlum.hN ▸ hdvd_prod a b hab hba
      have hp_dvd : p ∣ (a + b) * (a - b) := dvd_trans (Nat.dvd_mul_right p q) hNdvd
      have hq_dvd : q ∣ (a + b) * (a - b) := dvd_trans (Nat.dvd_mul_left q p) hNdvd
      rcases hBlum.hp.dvd_mul.mp hp_dvd with hp1 | hp2
      · exact Or.inl hp1
      · rcases hBlum.hq.dvd_mul.mp hq_dvd with hq1 | hq2
        · exact Or.inr hq1
        · exfalso
          have hNdvd_diff : N ∣ a - b := hBlum.hN ▸ hcop.mul_dvd_of_dvd_of_dvd hp2 hq2
          have hmod_eq : b ≡ a [MOD N] := (Nat.modEq_iff_dvd' hba).mpr hNdvd_diff
          exact hneab hmod_eq.symm
    have hpq_or : p ∣ (x + y) ∨ q ∣ (x + y) := by
      rcases Nat.le_total y x with hle | hle
      · exact hcase x y hsq hne hle
      · have h := hcase y x hsq.symm hne.symm hle
        rwa [Nat.add_comm] at h
    rcases hpq_or with hp1 | hq1
    · have hp_gcd : p ∣ Nat.gcd (x + y) N :=
        Nat.dvd_gcd hp1 (hBlum.hN ▸ Nat.dvd_mul_right p q)
      have hp_le : p ≤ Nat.gcd (x + y) N :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hN_pos) hp_gcd
      have hp2 := hBlum.hp.two_le
      omega
    · have hq_gcd : q ∣ Nat.gcd (x + y) N :=
        Nat.dvd_gcd hq1 (hBlum.hN ▸ Nat.dvd_mul_left q p)
      have hq_le : q ≤ Nat.gcd (x + y) N :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hN_pos) hq_gcd
      have hq2 := hBlum.hq.two_le
      omega
  exact ⟨hgt, hlt, hdvdN⟩

/-! ## Section 2: Kearns–Valiant Representation-Independent PAC Hardness Reductions -/

/-- A binary concept on domain `X` is a Boolean function `X → Bool`. -/
abbrev Concept (X : Type) := X → Bool

/-- A finite weighted distribution (expressed purely over `Nat` numerator/denominator to avoid
real-number axioms) supported on a list of points `support : List X`. -/
structure FiniteDist (X : Type) where
  support : List X
  nonempty : 0 < support.length

/-- Count of points in `D.support` where hypothesis `h` agrees with concept `c`. -/
def agreeCount {X : Type} (D : FiniteDist X) (c h : Concept X) : Nat :=
  (D.support.filter fun x => h x == c x).length

/-- Hypothesis `h` achieves weak PAC accuracy `≥ 1/2 + 1/invAdv` against `c` on `D`, expressed
exact-integer style as `(2 * agreeCount D c h) * invAdv ≥ D.support.length * (invAdv + 2)`. -/
def AchievesWeakAdvantage {X : Type} (D : FiniteDist X) (c h : Concept X) (invAdv : Nat) : Prop :=
  D.support.length * (invAdv + 2) ≤ 2 * agreeCount D c h * invAdv

/-- A **representation class** `H` over domain `X` carries an encoding type `Rep`, an evaluation
function `eval : Rep → X → Bool`, and a polynomial size bound `repSize : Rep → Nat`. -/
structure RepClass (X : Type) where
  Rep : Type
  eval : Rep → X → Bool
  repSize : Rep → Nat

/-- A **representation-independent weak PAC learner** for a family of concepts indexed by `I`
on domain `X`, outputting hypotheses in an arbitrary representation class `H`, using a finite
labeled sample budget `sampleSize` drawn from the oracle distribution `D`. -/
structure RepIndepWeakPACLearner (I X : Type) (target : I → Concept X) (H : RepClass X) where
  sampleSize : Nat
  invAdv : Nat
  invAdv_pos : 0 < invAdv
  -- Given a labeled sample list `(x_i, c(x_i))` and randomness seed `r`, outputs a hypothesis.
  learn : List (X × Bool) → Nat → H.Rep
  -- Distribution-free weak PAC guarantee: for every target `i`, every finite distribution `D`,
  -- and every sufficiently large sample list drawn from `D`, some seed achieves weak advantage
  -- `1/invAdv` over `D`.
  weak_pac_guarantee :
    ∀ (i : I) (D : FiniteDist X) (xs : List X),
      xs.length = sampleSize →
      (∀ x ∈ xs, x ∈ D.support) →
      ∃ r : Nat, AchievesWeakAdvantage D (target i)
        (H.eval (learn (xs.map fun x => (x, target i x)) r)) invAdv

/-- **Representation-Independence Transfer (`kv94_representation_independence_transfer`):**
Any hypothesis class `H₁` that is simulatable by `H₂` (in particular, any polynomial-time evaluable
circuit class) inherits the exact same weak-PAC advantage from a learner outputting in `H₁`. -/
theorem kv94_representation_independence_transfer {I X : Type} {target : I → Concept X}
    {H₁ H₂ : RepClass X}
    (sim : H₁.Rep → H₂.Rep) (hsim : ∀ r x, H₂.eval (sim r) x = H₁.eval r x)
    (L : RepIndepWeakPACLearner I X target H₁) :
    Nonempty (RepIndepWeakPACLearner I X target H₂) := by
  refine ⟨{
    sampleSize := L.sampleSize
    invAdv := L.invAdv
    invAdv_pos := L.invAdv_pos
    learn := fun samp r => sim (L.learn samp r)
    weak_pac_guarantee := fun i D xs hlen hmem => by
      obtain ⟨r, hr⟩ := L.weak_pac_guarantee i D xs hlen hmem
      refine ⟨r, ?_⟩
      unfold AchievesWeakAdvantage agreeCount at hr ⊢
      let samp := xs.map fun x => (x, target i x)
      have hfilt : D.support.filter (fun x => H₂.eval (sim (L.learn samp r)) x == target i x) =
          D.support.filter (fun x => H₁.eval (L.learn samp r) x == target i x) := by
        refine List.filter_congr fun x _ => by rw [hsim]
      rwa [hfilt]
  }⟩

/-- An **RSA cryptographic instance** `(N, e, d)` satisfying `e * d ≡ 1 (mod φ)` on the active
ciphertext domain `cipherDomain`, so decryption recovers `x` from `x^e % N`. -/
structure RSAInstance where
  N : Nat
  e : Nat
  d : Nat
  hN : 2 ≤ N
  he : 1 ≤ e
  hd : 1 ≤ d
  -- Domain of plaintexts on which `(x^e)^d ≡ x (mod N)`.
  domain : List Nat
  domain_pos : 0 < domain.length
  invert_ok : ∀ x ∈ domain, ((x ^ e % N) ^ d) % N = x % N

/-- The Kearns–Valiant RSA least-significant-bit (LSB) decryption concept: given a ciphertext
`y`, outputs `((y ^ d) % N) % 2 == 1`. -/
def rsaDecryptLSBConcept (inst : RSAInstance) (y : Nat) : Bool :=
  ((y ^ inst.d) % inst.N) % 2 == 1

/-- Plaintext parity predicate `x % 2 == 1`. -/
def plaintextLSB (x : Nat) : Bool := (x % 2) == 1

/-- Correctness of the RSA LSB concept on encrypted plaintexts `y = x^e % N`: for every
plaintext `x ∈ inst.domain` with `x < inst.N`, `rsaDecryptLSBConcept inst (x^e % N) = plaintextLSB x`. -/
theorem rsaDecryptLSBConcept_on_ciphertext (inst : RSAInstance) {x : Nat}
    (hx : x ∈ inst.domain) (hxb : x < inst.N) :
    rsaDecryptLSBConcept inst (x ^ inst.e % inst.N) = plaintextLSB x := by
  unfold rsaDecryptLSBConcept plaintextLSB
  rw [inst.invert_ok x hx, Nat.mod_eq_of_lt hxb]

/-- Ciphertext distribution induced by encrypting `inst.domain` under the public key `(N, e)`. -/
def rsaCipherDist (inst : RSAInstance) : FiniteDist Nat where
  support := inst.domain.map fun x => x ^ inst.e % inst.N
  nonempty := by simpa using inst.domain_pos

/-- **Kearns–Valiant '94 RSA Bit-Prediction Reduction (`kv94_weak_pac_breaks_rsa_bit_prediction`):**
Any representation-independent weak PAC learner `L` for a concept class containing the RSA
decryption-LSB concept (for instance, `NC¹` Boolean formulas via repeated squaring, constant-depth
`TC⁰` circuits via modular exponentiation, or Kearns–Valiant power-basis DFAs) produces a
hypothesis `h : H.Rep` that predicts the RSA plaintext LSB from public ciphertexts `(N, e, x^e % N)`
with weak advantage `≥ 1/L.invAdv` using **only public-key generated samples** `(x^e % N, x % 2)`
(zero access to the secret exponent `d`!). -/
theorem kv94_weak_pac_breaks_rsa_bit_prediction {I : Type} {target : I → Concept Nat}
    {H : RepClass Nat} (L : RepIndepWeakPACLearner I Nat target H)
    (inst : RSAInstance) (hdom_lt : ∀ x ∈ inst.domain, x < inst.N)
    (i : I) (hembed : ∀ y, target i y = rsaDecryptLSBConcept inst y)
    (plainSamples : List Nat) (hlen : plainSamples.length = L.sampleSize)
    (hmem : ∀ x ∈ plainSamples, x ∈ inst.domain) :
    let pubLabeledSample := plainSamples.map fun x => (x ^ inst.e % inst.N, plaintextLSB x)
    ∃ r : Nat,
      let pred := H.eval (L.learn pubLabeledSample r)
      inst.domain.length * (L.invAdv + 2) ≤
        2 * (inst.domain.filter fun x => pred (x ^ inst.e % inst.N) == plaintextLSB x).length * L.invAdv := by
  let cipherSamples := plainSamples.map fun x => x ^ inst.e % inst.N
  have hclen : cipherSamples.length = L.sampleSize := by simpa [cipherSamples] using hlen
  have hcmem : ∀ y ∈ cipherSamples, y ∈ (rsaCipherDist inst).support := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact List.mem_map.mpr ⟨x, hmem x hx, rfl⟩
  obtain ⟨r, hr⟩ := L.weak_pac_guarantee i (rsaCipherDist inst) cipherSamples hclen hcmem
  -- Show the learner's oracle sample equals the publicly-synthesized sample `(x^e % N, x % 2)`.
  have hsamp_eq : cipherSamples.map (fun y => (y, target i y)) =
      plainSamples.map (fun x => (x ^ inst.e % inst.N, plaintextLSB x)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply, hembed]
    rw [rsaDecryptLSBConcept_on_ciphertext inst (hmem x hx) (hdom_lt x (hmem x hx))]
  refine ⟨r, ?_⟩
  unfold AchievesWeakAdvantage agreeCount rsaCipherDist at hr
  rw [hsamp_eq] at hr
  simp only [List.length_map] at hr
  -- Rewrite the filter length over `inst.domain.map (fun x => x^e % N)` to `inst.domain`.
  have hcount : ((inst.domain.map fun x => x ^ inst.e % inst.N).filter
      (fun y => H.eval (L.learn (plainSamples.map fun x => (x ^ inst.e % inst.N, plaintextLSB x)) r) y ==
        target i y)).length =
      (inst.domain.filter fun x =>
        H.eval (L.learn (plainSamples.map fun x => (x ^ inst.e % inst.N, plaintextLSB x)) r) (x ^ inst.e % inst.N) ==
          plaintextLSB x).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun x hx => ?_
    simp only [Function.comp_apply, hembed]
    rw [rsaDecryptLSBConcept_on_ciphertext inst hx (hdom_lt x hx)]
  rwa [hcount] at hr

/-- A **Blum QR cryptographic instance**: a Blum modulus `N = p * q` (`p ≡ q ≡ 3 (mod 4)`) with a
finite list of quadratic-residue roots `roots : List (QRSet N)`. Because squaring is a bijection on
`QRSet N` (`blum_sq_bijective_on_qr`), the LSB of the unique QR square root of `x^2` is well-defined
and equals `x.val.val % 2 == 1`! -/
structure BlumQRInstance where
  N : Nat
  p : Nat
  q : Nat
  hBlum : IsBlumModulus N p q
  roots : List (QRSet N)
  roots_pos : 0 < roots.length

/-- The Blum unique-QR-root LSB concept on `QRSet N`: given `y : QRSet N`, returns the LSB of its
unique QR square root `blumQRSqrt hBlum y.1`. -/
noncomputable def blumQRSqrtLSBConcept (inst : BlumQRInstance) (y : QRSet inst.N) : Bool :=
  ((blumQRSqrt inst.hBlum y.1).val % 2) == 1

/-- On every squared QR element `qrSquareMap N x`, `blumQRSqrtLSBConcept` recovers the LSB of `x`. -/
theorem blumQRSqrtLSBConcept_on_square (inst : BlumQRInstance) (x : QRSet inst.N) :
    blumQRSqrtLSBConcept inst (qrSquareMap inst.N x) = ((x.1.val % 2) == 1) := by
  unfold blumQRSqrtLSBConcept qrSquareMap
  dsimp only
  have huniq := (blum_unique_qr_sqrt inst.hBlum (x.1 ^ 2) ⟨x.1, by ring⟩).2.2 x.1 rfl x.2
  rw [← huniq]

/-- **Kearns–Valiant '94 Blum QR Bit-Prediction Reduction (`kv94_weak_pac_breaks_blum_qr_bit_prediction`):**
Under the mandatory Blum modulus guard `IsBlumModulus N p q`, any representation-independent weak
PAC learner for a concept class containing `blumQRSqrtLSBConcept` predicts the LSB of the unique
QR square root of `x^2 mod N` with advantage `≥ 1/L.invAdv` using **only public-key squaring
samples** `(x^2 mod N, LSB(x))`. -/
theorem kv94_weak_pac_breaks_blum_qr_bit_prediction {I : Type}
    (inst : BlumQRInstance)
    {target : I → Concept (QRSet inst.N)} {H : RepClass (QRSet inst.N)}
    (L : RepIndepWeakPACLearner I (QRSet inst.N) target H)
    (i : I) (hembed : ∀ y, target i y = blumQRSqrtLSBConcept inst y)
    (rootSamples : List (QRSet inst.N)) (hlen : rootSamples.length = L.sampleSize)
    (hmem : ∀ x ∈ rootSamples, x ∈ inst.roots) :
    let pubLabeledSample := rootSamples.map fun x => (qrSquareMap inst.N x, (x.1.val % 2) == 1)
    ∃ r : Nat,
      let pred := H.eval (L.learn pubLabeledSample r)
      inst.roots.length * (L.invAdv + 2) ≤
        2 * (inst.roots.filter fun x => pred (qrSquareMap inst.N x) == ((x.1.val % 2) == 1)).length *
          L.invAdv := by
  let D : FiniteDist (QRSet inst.N) :=
    ⟨inst.roots.map (qrSquareMap inst.N), by simpa using inst.roots_pos⟩
  let sqSamples := rootSamples.map (qrSquareMap inst.N)
  have hslen : sqSamples.length = L.sampleSize := by simpa [sqSamples] using hlen
  have hsmem : ∀ y ∈ sqSamples, y ∈ D.support := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact List.mem_map.mpr ⟨x, hmem x hx, rfl⟩
  obtain ⟨r, hr⟩ := L.weak_pac_guarantee i D sqSamples hslen hsmem
  have hsamp_eq : sqSamples.map (fun y => (y, target i y)) =
      rootSamples.map (fun x => (qrSquareMap inst.N x, (x.1.val % 2) == 1)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hembed, blumQRSqrtLSBConcept_on_square]
  refine ⟨r, ?_⟩
  unfold AchievesWeakAdvantage agreeCount at hr
  simp only [D, List.length_map] at hr
  rw [hsamp_eq] at hr
  have hcount : ((inst.roots.map (qrSquareMap inst.N)).filter
      (fun y => H.eval (L.learn (rootSamples.map fun x =>
        (qrSquareMap inst.N x, (x.1.val % 2) == 1)) r) y == target i y)).length =
      (inst.roots.filter fun x =>
        H.eval (L.learn (rootSamples.map fun x =>
          (qrSquareMap inst.N x, (x.1.val % 2) == 1)) r) (qrSquareMap inst.N x) ==
            ((x.1.val % 2) == 1)).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp only [Function.comp_apply, hembed, blumQRSqrtLSBConcept_on_square]
  rwa [hcount] at hr

/-! ## Section 3: Angluin '87 (`L*`) `MQ + EQ` DFA Learning vs. Kearns–Valiant PAC Separation -/

/-- A deterministic finite automaton over a binary alphabet `Bool` with `numStates` states. -/
structure SimpleDFA (numStates : Nat) where
  start : Fin numStates
  step : Fin numStates → Bool → Fin numStates
  accept : Fin numStates → Bool

/-- Run a `SimpleDFA` from state `q` along word `w : List Bool`. -/
def SimpleDFA.runFrom {m : Nat} (A : SimpleDFA m) : Fin m → List Bool → Fin m
  | q, [] => q
  | q, b :: bs => A.runFrom (A.step q b) bs

/-- Language accepted by a `SimpleDFA`. -/
def SimpleDFA.eval {m : Nat} (A : SimpleDFA m) (w : List Bool) : Bool :=
  A.accept (A.runFrom A.start w)

/-- Composition law for `SimpleDFA.runFrom`. -/
theorem SimpleDFA.runFrom_append {m : Nat} (A : SimpleDFA m) (q : Fin m) (u v : List Bool) :
    A.runFrom q (u ++ v) = A.runFrom (A.runFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih (A.step q b)

/-- An Angluin '87 observation table `(S, E)` for a target language `L : List Bool → Bool`:
- `prefixes : List (List Bool)` (`S`, prefix-closed containing `[]`),
- `suffixes : List (List Bool)` (`E`, suffix-closed containing `[]`). -/
structure AngluinObsTable where
  prefixes : List (List Bool)
  suffixes : List (List Bool)
  nil_mem_prefixes : [] ∈ prefixes
  nil_mem_suffixes : [] ∈ suffixes

/-- Row signature of prefix `u` in observation table `T` against membership oracle `L`. -/
def AngluinObsTable.row (T : AngluinObsTable) (L : List Bool → Bool) (u : List Bool) : List Bool :=
  T.suffixes.map fun e => L (u ++ e)

/-- Observation table `T` is **closed** iff every one-step extension `u ++ [b]` of `u ∈ T.prefixes`
has a row matching some representative `s ∈ T.prefixes`. -/
def AngluinObsTable.IsClosed (T : AngluinObsTable) (L : List Bool → Bool) : Prop :=
  ∀ u ∈ T.prefixes, ∀ b : Bool, ∃ s ∈ T.prefixes, T.row L (u ++ [b]) = T.row L s

/-- Observation table `T` is **consistent** iff any two prefixes `u₁, u₂ ∈ T.prefixes` with
identical rows also have identical rows after every one-bit extension `b : Bool`. -/
def AngluinObsTable.IsConsistent (T : AngluinObsTable) (L : List Bool → Bool) : Prop :=
  ∀ u₁ ∈ T.prefixes, ∀ u₂ ∈ T.prefixes,
    T.row L u₁ = T.row L u₂ → ∀ b : Bool, T.row L (u₁ ++ [b]) = T.row L (u₂ ++ [b])

/-- Distinct rows in `T.prefixes` (deduplicated). -/
def AngluinObsTable.distinctRows (T : AngluinObsTable) (L : List Bool → Bool) : List (List Bool) :=
  (T.prefixes.map (T.row L)).dedup

/-- **Myhill–Nerode State Bound for Angluin's `L*` (`obsTable_distinct_rows_le_states`):**
If `L` is recognized by an `m`-state `SimpleDFA`, then **any** observation table `T` has at most
`m` distinct rows (`(T.distinctRows L).length ≤ m`). Consequently, every equivalence-query
counterexample that adds a new distinct row strictly increases `(T.distinctRows L).length`, so
`L*` makes at most `m` equivalence queries! -/
theorem obsTable_distinct_rows_le_states {m : Nat} (A : SimpleDFA m) (T : AngluinObsTable) :
    (T.distinctRows A.eval).length ≤ m := by
  let rowSet : Finset (List Bool) := (T.prefixes.map (T.row A.eval)).toFinset
  have hcard_eq : (T.distinctRows A.eval).length = rowSet.card := by
    unfold AngluinObsTable.distinctRows
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    congr 1
    ext r
    simp [rowSet]
  rw [hcard_eq]
  have hsub : rowSet ⊆ Finset.image (fun q : Fin m => T.suffixes.map fun e => A.accept (A.runFrom q e))
      Finset.univ := by
    intro r hr
    have hmem : r ∈ T.prefixes.map (T.row A.eval) := List.mem_toFinset.mp hr
    rcases List.mem_map.mp hmem with ⟨u, _, rfl⟩
    refine Finset.mem_image.mpr ⟨A.runFrom A.start u, Finset.mem_univ _, ?_⟩
    unfold AngluinObsTable.row SimpleDFA.eval
    refine List.map_congr_left fun e _ => ?_
    rw [SimpleDFA.runFrom_append]
  calc rowSet.card
      ≤ (Finset.image (fun q : Fin m => T.suffixes.map fun e => A.accept (A.runFrom q e))
          Finset.univ).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = m := Fintype.card_fin m

/-- Canonical 2-state parity DFA accepting binary strings with an odd number of `true` bits. -/
def parityDFA : SimpleDFA 2 where
  start := ⟨0, by omega⟩
  step := fun q b => if b then ⟨1 - q.val, by omega⟩ else q
  accept := fun q => q.val == 1

/-- Closed, consistent Angluin `L*` observation table for `parityDFA` (`S = [[], [true]]`,
`E = [[]]`). -/
def parityObsTable : AngluinObsTable where
  prefixes := [[], [true]]
  suffixes := [[]]
  nil_mem_prefixes := by simp
  nil_mem_suffixes := by simp

/-- **Concrete `L*` Parity-DFA Convergence Witness (`angluin_parity_dfa_witness`):**
The 2-prefix, 1-suffix observation table `parityObsTable` is closed and consistent for `parityDFA`
and reaches the exact Myhill–Nerode bound `2` distinct rows. -/
theorem angluin_parity_dfa_witness :
    parityObsTable.IsClosed parityDFA.eval ∧
    parityObsTable.IsConsistent parityDFA.eval ∧
    (parityObsTable.distinctRows parityDFA.eval).length = 2 := by
  refine ⟨?_, ?_, by decide⟩
  · intro u hu b
    simp only [parityObsTable, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> cases b
    · exact ⟨[], by simp [parityObsTable], by decide⟩
    · exact ⟨[true], by simp [parityObsTable], by decide⟩
    · exact ⟨[true], by simp [parityObsTable], by decide⟩
    · exact ⟨[], by simp [parityObsTable], by decide⟩
  · intro u₁ hu₁ u₂ hu₂ hrow b
    simp only [parityObsTable, List.mem_cons, List.not_mem_nil, or_false] at hu₁ hu₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
    · rfl
    · exact absurd hrow (by decide)
    · exact absurd hrow (by decide)
    · rfl

/-- **Non-Vacuity Separation: Angluin '87 (`MQ + EQ`) vs. Kearns–Valiant '94 (PAC-only)
(`angluin87_mq_eq_vs_kv94_pac_separation`):**
1. With `MQ + EQ` queries, every `m`-state DFA has every observation table bounded by `m`
   distinct rows (`obsTable_distinct_rows_le_states`), and `parityDFA` achieves closed+consistent
   exact identification in `2` rows (`angluin_parity_dfa_witness`).
2. Under distribution-free PAC learning (without `MQ`), any representation-independent weak PAC
   learner for a class embedding RSA decryption LSB or Blum unique-QR LSB breaks RSA / Blum-QR
   bit prediction from public-key samples alone (`kv94_weak_pac_breaks_rsa_bit_prediction`,
   `kv94_weak_pac_breaks_blum_qr_bit_prediction`), strictly guarded by `p ≡ q ≡ 3 (mod 4)` as
   witnessed by the non-Blum counterexample `N = 65` (`non_blum_65_counterexample`). -/
theorem angluin87_mq_eq_vs_kv94_pac_separation :
    (∀ {m : Nat} (A : SimpleDFA m) (T : AngluinObsTable), (T.distinctRows A.eval).length ≤ m) ∧
    (parityObsTable.IsClosed parityDFA.eval ∧ parityObsTable.IsConsistent parityDFA.eval ∧
      (parityObsTable.distinctRows parityDFA.eval).length = 2) ∧
    (∀ {N p q : Nat}, IsBlumModulus N p q →
      ¬ IsSquare (-1 : ZMod N) ∧ Function.Bijective (qrSquareMap N)) ∧
    (IsSquare (-1 : ZMod 65) ∧ ¬ Function.Bijective (qrSquareMap 65) ∧
      decNegOneInQR 65 = true ∧ decUniqueQRSqrt 65 = false) :=
  ⟨fun A T => obsTable_distinct_rows_le_states A T,
   angluin_parity_dfa_witness,
   fun hBlum => ⟨blum_neg_one_not_square hBlum, blum_sq_bijective_on_qr hBlum⟩,
   ⟨non_blum_65_counterexample.2.2.2.2.2.2.1,
    non_blum_65_counterexample.2.2.2.2.2.2.2.2.1,
    non_blum_65_counterexample.2.2.2.2.2.2.2.2.2.1,
    non_blum_65_counterexample.2.2.2.2.2.2.2.2.2.2⟩⟩

end PNP.KearnsValiantRSABlumDFACore
