/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Noisy `(1/2 + ε)` RSA Hard-Core Bit Inversion Core (`BCS '83` & `ACGS '88`)

This module formalizes the foundational odd-modulus RSA single-bit equivalence of Ben-Or, Chor, and
Shamir (*STOC* '83) together with the genuinely noisy `(1/2 + ε)` pairwise-independent majority
recovery framework of Alexi, Chor, Goldreich, and Schnorr (*SIAM J. Comput.* **17**(2):194–209,
1988).

## Main Results

1. **Odd-Modulus RSA Blinding, Parity-Quotient Identity & `LSB ↔ Half` Equivalence (`Section 1`):**
   - `RSAParams`, multiplicative blinding homomorphism (`rsaEnc_mul_hom`), exact odd-modulus
     parity-quotient identity (`odd_mod_parity_quotient_identity`), and exact `LSB ↔ Half`
     equivalence (`bcs83_lsb_double_iff_half`, `bcs83_half_invTwo_iff_lsb`).
   - Exact binary-search interval halving recurrence (`bcsIntervalLow`, `bcsIntervalLow_bounds`,
     `bcs83_exact_recovery_of_half_bits`) recovering any `x < N` in `k` steps once `N ≤ 2 ^ k`.
2. **Pairwise-Independent Affine Probing over `ZMod N` (`Section 2`):**
   - `affineProbe N a b i := a + i * b` over `ZMod N × ZMod N`.
   - Exact marginal uniformity (`affineProbe_marginal_card`) and exact pairwise uniformity
     (`affineProbe_pairwise_card`, `affineProbe_isPairwiseUniform`) whenever `Nat.Coprime (j - i) N`
     for all `0 ≤ i < j < m` (in particular for any prime `p > m` or RSA modulus `N = P * Q` with
     `P, Q > m`).
3. **Genuine Noisy `(1/2 + ε)` Pairwise-Independent Majority Recovery (`Section 3`):**
   - Exact first moment (`pairwise_first_moment`), cross moment (`pairwise_cross_moment`), and
     pairwise-independent variance identity (`pairwise_variance_exact`).
   - `acgs88_pairwise_majority_error_bound`: for any noisy oracle with accuracy `acc = 1/2 + ε`
     (`ε > 0`) and `m ≥ 1` pairwise-independent probes, the majority-vote failure rate is at most
     `acc * (1 - acc) / (m * ε ^ 2) ≤ 1 / (4 * m * ε ^ 2)`.
   - `acgs88_noisy_multistep_union_bound`: combining `L` amplified binary-search steps yields total
     failure probability `≤ L / (4 * m * ε ^ 2)` (strictly `< 1` for `m > L / (4 * ε ^ 2)` even
     when the unamplified union bound `L * (1 - acc) > 1` is completely vacuous).
4. **Two-Point Approximation & Exact Wraparound Quotient Determination (`Section 4`):**
   - `acgs88_approx_floor_exact`: when an approximate rational value `A + i * B` stays at distance
     strictly greater than the approximation radius `δ₁ + i * δ₂` from every integer boundary,
     the modular wraparound quotient `⌊((a + i * b) * x : ℚ) / N⌋` is determined with zero error,
     yielding exact parity-mask recovery (`acgs88_masked_vote_correct_iff`).
5. **Concrete Verified Witnesses (`Section 5`):**
   - Concrete RSA modulus `N = 143 = 11 * 13` (`e = 7`, `d = 103`): verified `RSAParams`,
     multiplicative blinding, global `LSB ↔ Half` equivalence, and 8-step recovery of `x = 85`.
   - Concrete genuine noisy `(1/2 + ε)` witness on `p = 71` with `acc = 48 / 71` (`23` errors,
     `ε = 25 / 142`) and `m = 35` affine probes: the 8-bit unamplified union bound
     `8 * (23 / 71) = 184 / 71 > 1` (and `8 * (47 / 143) = 376 / 143 > 1`) is vacuous, while
     pairwise-independent majority voting achieves exact failure rate `81 / 5041` over all
     `(a, b) ∈ ZMod 71 × ZMod 71` (and `29 / 2485` over non-degenerate `b ≠ 0`), strictly below
     the Chebyshev bound `4416 / 21875` and yielding non-vacuous 8-step recovery (`> 87%` / `> 90%`).

## Prior-Art Credit & Explicit Deductions

Error-free and naive union-bound RSA half-predicate and LSB inversion are explicitly credited to
prior Lean formalizations in `facebookresearch/atlas-lean` (`HalfPredicate.lean`,
`BitwiseSubroutine.lean`, `SecureKDF.lean`) and `cslib-community/complexitylib`
(`RSAHalfPredicate.lean`, `RSALeastSignificantBit/Concrete.lean`, `DiffieHellman/*`), as well as
Goldreich–Levin list decoding (`PNP.YaoXORAndImpagliazzoHardcore`). This module targets the
genuinely noisy `(1/2 + ε)` pairwise-independent oracle recovery regime beyond error-free and
union-bound reductions.

## References

* M. Ben-Or, B. Chor, and A. Shamir, *On the Cryptographic Security of Single RSA Bits*,
  *Proceedings of the 15th Annual ACM Symposium on Theory of Computing (STOC '83)*, pp. 421–430
  (1983), `doi:10.1145/800061.808773`.
* W. Alexi, B. Chor, O. Goldreich, and C. P. Schnorr, *RSA and Rabin Functions: Certain Parts Are
  as Hard as the Whole*, *SIAM Journal on Computing* **17**(2):194–209 (1988),
  `doi:10.1137/0217013`.
-/

set_option autoImplicit false

namespace PNP.ACGS88NoisyRSABitInversionCore

open Finset

/-! ## Section 1: Odd-Modulus RSA Arithmetic, Blinding & `LSB ↔ Half` Equivalence (`BCS '83`) -/

/-- An odd-modulus RSA key instance `(N, e, d)` with verified inversion `(x ^ e % N) ^ d % N = x`
for every canonical plaintext `x < N`. -/
structure RSAParams where
  -- Odd RSA modulus `N ≥ 3`.
  N : Nat
  -- Public encryption exponent `e ≥ 1`.
  e : Nat
  -- Private decryption exponent `d ≥ 1`.
  d : Nat
  -- Oddness of the modulus (`N % 2 = 1`), required for `LSB ↔ Half` equivalence.
  hOdd : N % 2 = 1
  -- Nontrivial modulus bound `3 ≤ N`.
  hN : 3 ≤ N
  -- Positive encryption exponent.
  he : 1 ≤ e
  -- Positive decryption exponent.
  hd : 1 ≤ d
  -- Exact inversion on canonical representatives `0 ≤ x < N`.
  invert_ok : ∀ x < N, ((x ^ e % N) ^ d) % N = x

/-- RSA encryption map `x ↦ x ^ e % N`. -/
def rsaEnc (P : RSAParams) (x : Nat) : Nat := x ^ P.e % P.N

/-- RSA decryption map `y ↦ y ^ d % N`. -/
def rsaDec (P : RSAParams) (y : Nat) : Nat := y ^ P.d % P.N

/-- RSA decryption inverts encryption on every canonical plaintext `x < P.N`. -/
theorem rsaDec_rsaEnc (P : RSAParams) {x : Nat} (hx : x < P.N) :
    rsaDec P (rsaEnc P x) = x :=
  P.invert_ok x hx

/-- Multiplicative blinding homomorphism of RSA encryption: encrypting a blinded plaintext
`(a * x) % N` equals the modular product of ciphertexts `(E(a) * E(x)) % N`. -/
theorem rsaEnc_mul_hom (P : RSAParams) (a x : Nat) :
    rsaEnc P ((a * x) % P.N) = (rsaEnc P a * rsaEnc P x) % P.N := by
  unfold rsaEnc
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]

/-- Plaintext least-significant-bit predicate (`x % 2 == 1`). -/
def rsaLSB (x : Nat) : Bool := (x % 2 == 1)

/-- Plaintext half-location predicate (`true` iff `x` lies in the upper half `(N / 2, N)`). -/
def rsaHalf (N x : Nat) : Bool := decide (N < 2 * x)

/-- For odd `N` and `x < N`, `rsaHalf N x = true` iff `N ≤ 2 * x` (equality `2 * x = N` is
impossible because `N` is odd). -/
theorem rsaHalf_eq_true_iff_le {N x : Nat} (hOdd : N % 2 = 1) :
    rsaHalf N x = true ↔ N ≤ 2 * x := by
  unfold rsaHalf
  simp only [decide_eq_true_eq]
  constructor
  · intro h; omega
  · intro h; omega

/-- **Fundamental Odd-Modulus Parity-Quotient Identity:**
for any odd modulus `N` and natural number `a`, reducing `a` modulo `N` flips its least significant
bit iff the Euclidean quotient `a / N` is odd. -/
theorem odd_mod_parity_quotient_identity {N : Nat} (hOdd : N % 2 = 1) (a : Nat) :
    rsaLSB (a % N) = xor (rsaLSB a) (rsaLSB (a / N)) := by
  unfold rsaLSB
  have hdiv : N * (a / N) + a % N = a := Nat.div_add_mod a N
  have hmod2 : (a % N) % 2 = (a % 2 + (a / N) % 2) % 2 := by
    have h1 : (N * (a / N) + a % N) % 2 = a % 2 := congrArg (· % 2) hdiv
    have h2 : (N * (a / N)) % 2 = (a / N) % 2 := by
      rw [Nat.mul_mod, hOdd, one_mul, Nat.mod_mod]
    have h3 : ((a / N) % 2 + (a % N) % 2) % 2 = a % 2 := by
      rw [← h2, ← Nat.add_mod, h1]
    omega
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hq : (a / N) % 2 = 0 ∨ (a / N) % 2 = 1 := Nat.mod_two_eq_zero_or_one (a / N)
  rcases ha with ha | ha <;> rcases hq with hq | hq <;> simp [hmod2, ha, hq]

/-- **Odd-Modulus Modular Sum Parity Identity:**
for odd `N` and `a, b < N`, the parity of `(a + b) % N` equals `lsb(a) ⊕ lsb(b) ⊕ [a + b ≥ N]`. -/
theorem odd_add_mod_parity_identity {N a b : Nat} (hOdd : N % 2 = 1) (ha : a < N) (hb : b < N) :
    rsaLSB ((a + b) % N) = xor (xor (rsaLSB a) (rsaLSB b)) (decide (N ≤ a + b)) := by
  have hq := odd_mod_parity_quotient_identity hOdd (a + b)
  have hquot : (a + b) / N = if N ≤ a + b then 1 else 0 := by
    by_cases h : N ≤ a + b
    · simp only [h, ↓reduceIte]
      have hlt : a + b < 2 * N := by omega
      have hpos : 0 < N := by omega
      have h1 : 1 ≤ (a + b) / N := (Nat.le_div_iff_mul_le hpos).2 (by omega)
      have h2 : (a + b) / N < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
      omega
    · simp only [h, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  have haddLSB : rsaLSB (a + b) = xor (rsaLSB a) (rsaLSB b) := by
    unfold rsaLSB
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
    rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [hab, ha2, hb2]
  rw [hq, haddLSB, hquot]
  by_cases h : N ≤ a + b <;> simp [h, rsaLSB]

/-- **Ben-Or–Chor–Shamir (1983) `LSB ↔ Half` Equivalence (Forward):**
for any odd modulus `N` and `x < N`, the least significant bit of `(2 * x) % N` equals the
half-location predicate `rsaHalf N x`. -/
theorem bcs83_lsb_double_iff_half {N x : Nat} (hOdd : N % 2 = 1) (hx : x < N) :
    rsaLSB ((2 * x) % N) = rsaHalf N x := by
  have h := odd_add_mod_parity_identity hOdd hx hx
  have h2 : x + x = 2 * x := by omega
  rw [h2] at h
  have hxor : xor (rsaLSB x) (rsaLSB x) = false := by cases rsaLSB x <;> rfl
  rw [hxor, Bool.false_xor] at h
  rw [h]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  exact (rsaHalf_eq_true_iff_le hOdd).symm

/-- Multiplicative inverse of `2` modulo an odd integer `N`: `(N + 1) / 2`. -/
def oddInvTwo (N : Nat) : Nat := (N + 1) / 2

/-- `2 * oddInvTwo N ≡ 1 (mod N)` for every odd `N ≥ 3`. -/
theorem two_mul_oddInvTwo_mod {N : Nat} (hOdd : N % 2 = 1) (hN : 3 ≤ N) :
    (2 * oddInvTwo N) % N = 1 := by
  unfold oddInvTwo
  have h : 2 * ((N + 1) / 2) = N + 1 := by omega
  rw [h, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- **Ben-Or–Chor–Shamir (1983) `Half ↔ LSB` Equivalence (Reverse):**
for any odd modulus `N ≥ 3` and `x < N`, the half-location predicate at `(oddInvTwo N * x) % N`
equals `rsaLSB x`. -/
theorem bcs83_half_invTwo_iff_lsb {N x : Nat} (hOdd : N % 2 = 1) (hN : 3 ≤ N) (hx : x < N) :
    rsaHalf N ((oddInvTwo N * x) % N) = rsaLSB x := by
  have hlt : (oddInvTwo N * x) % N < N := Nat.mod_lt _ (by omega)
  rw [← bcs83_lsb_double_iff_half hOdd hlt]
  have hmul : (2 * ((oddInvTwo N * x) % N)) % N = x := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod (2 * oddInvTwo N),
      two_mul_oddInvTwo_mod hOdd hN, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  rw [hmul]

/-- Lower numerator `lo_k` produced by `k` steps of Ben-Or–Chor–Shamir binary-search interval
halving from bit stream `bits : Nat → Bool`, maintaining `lo_k * N ≤ 2^k * x < (lo_k + 1) * N`. -/
def bcsIntervalLow (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * bcsIntervalLow bits k + if bits k then 1 else 0

/-- Exact interval invariant for `bcsIntervalLow`: when `bits j = rsaHalf N ((2^j * x) % N)` for
every `j < k`, the plaintext satisfies `lo_k * N ≤ 2^k * x < (lo_k + 1) * N`. -/
theorem bcsIntervalLow_bounds {N x : Nat} (hOdd : N % 2 = 1) (hx : x < N)
    (bits : Nat → Bool) :
    ∀ k : Nat, (∀ j < k, bits j = rsaHalf N ((2 ^ j * x) % N)) →
      bcsIntervalLow bits k * N ≤ 2 ^ k * x ∧ 2 ^ k * x < (bcsIntervalLow bits k + 1) * N
  | 0, _ => by
      simp [bcsIntervalLow]
      omega
  | k + 1, hbits => by
      have ih := bcsIntervalLow_bounds hOdd hx bits k (fun j hj => hbits j (by omega))
      set lo := bcsIntervalLow bits k
      have hposN : 0 < N := by omega
      have hquot : (2 ^ k * x) / N = lo := by
        have h1 : lo ≤ (2 ^ k * x) / N := (Nat.le_div_iff_mul_le hposN).2 (by linarith)
        have h2 : (2 ^ k * x) / N < lo + 1 := (Nat.div_lt_iff_lt_mul hposN).2 (by linarith)
        omega
      have hrem : (2 ^ k * x) % N = 2 ^ k * x - lo * N := by
        have hdm := Nat.div_add_mod (2 ^ k * x) N
        rw [hquot, mul_comm] at hdm
        omega
      have hstep : bits k = rsaHalf N ((2 ^ k * x) % N) := hbits k (by omega)
      have hpow : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by ring
      have h2lo : (2 * lo) * N = 2 * (lo * N) := by ring
      have h2lo1 : (2 * lo + 1) * N = 2 * (lo * N) + N := by ring
      have h2lo2 : (2 * lo + 1 + 1) * N = 2 * ((lo + 1) * N) := by ring
      have hlo_le : lo * N ≤ 2 ^ k * x := ih.1
      have hlo_lt : 2 ^ k * x < (lo + 1) * N := ih.2
      simp only [bcsIntervalLow, hstep, hpow]
      cases hbit : rsaHalf N ((2 ^ k * x) % N)
      · have hlt : ¬ N ≤ 2 * ((2 ^ k * x) % N) := by
          intro hle
          have ht := (rsaHalf_eq_true_iff_le hOdd).2 hle
          rw [hbit] at ht
          exact Bool.noConfusion ht
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        change (2 * lo) * N ≤ 2 * (2 ^ k * x) ∧ 2 * (2 ^ k * x) < (2 * lo + 1) * N
        rw [h2lo, h2lo1]
        omega
      · have hle : N ≤ 2 * ((2 ^ k * x) % N) := (rsaHalf_eq_true_iff_le hOdd).1 hbit
        simp only [↓reduceIte]
        change (2 * lo + 1) * N ≤ 2 * (2 ^ k * x) ∧ 2 * (2 ^ k * x) < (2 * lo + 1 + 1) * N
        rw [h2lo1, h2lo2]
        omega

/-- **Exact BCS '83 Binary-Search Plaintext Recovery (`bcs83_exact_recovery_of_half_bits`):**
given `k` exact half-location bits `bits j = rsaHalf N ((2^j * x) % N)` (equivalently LSB bits of
`(2^(j+1) * x) % N`) with `N ≤ 2 ^ k`, the integer formula `(lo_k * N + 2 ^ k - 1) / 2 ^ k`
recovers `x` identically. -/
theorem bcs83_exact_recovery_of_half_bits {N x k : Nat} (hOdd : N % 2 = 1) (hx : x < N)
    (hk : N ≤ 2 ^ k) (bits : Nat → Bool)
    (hbits : ∀ j < k, bits j = rsaHalf N ((2 ^ j * x) % N)) :
    (bcsIntervalLow bits k * N + 2 ^ k - 1) / 2 ^ k = x := by
  have ⟨hlo, hhi⟩ := bcsIntervalLow_bounds hOdd hx bits k hbits
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hcomm : x * 2 ^ k = 2 ^ k * x := mul_comm x (2 ^ k)
  have h1 : x ≤ (bcsIntervalLow bits k * N + 2 ^ k - 1) / 2 ^ k := by
    refine (Nat.le_div_iff_mul_le hpowPos).2 ?_
    have hhi' : 2 ^ k * x + 1 ≤ bcsIntervalLow bits k * N + N := by linarith
    omega
  have h2 : (bcsIntervalLow bits k * N + 2 ^ k - 1) / 2 ^ k < x + 1 := by
    refine (Nat.div_lt_iff_lt_mul hpowPos).2 ?_
    have : (x + 1) * 2 ^ k = 2 ^ k * x + 2 ^ k := by ring
    omega
  omega

/-! ## Section 2: Pairwise-Independent Sampling & Affine Probing over `ZMod N` (`ACGS '88`) -/

/-- A family of `m` probes `X : Fin m → Ω → α` over finite sample space `Ω` into finite domain `α`
is **pairwise uniform** if both `α` and `Ω` are nonempty, each marginal `X i` is exactly uniform
over `α`, and every distinct pair `(X i, X j)` (`i ≠ j`) is exactly uniform over `α × α`. -/
structure IsPairwiseUniform {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq α]
    (m : Nat) (X : Fin m → Ω → α) : Prop where
  -- Nonempty target domain.
  card_α_pos : 0 < Fintype.card α
  -- Nonempty sample space.
  card_Ω_pos : 0 < Fintype.card Ω
  -- Exact marginal uniformity for every probe index `i`.
  marginal_uniform : ∀ (i : Fin m) (x : α),
    (Finset.univ.filter fun ω : Ω => X i ω = x).card * Fintype.card α = Fintype.card Ω
  -- Exact pairwise uniformity for every pair of distinct indices `i ≠ j`.
  pairwise_uniform : ∀ (i j : Fin m), i ≠ j → ∀ (x y : α),
    (Finset.univ.filter fun ω : Ω => X i ω = x ∧ X j ω = y).card * (Fintype.card α) ^ 2 =
      Fintype.card Ω

/-- Affine probe `affineProbe N ab i := ab.1 + i * ab.2` on `ZMod N × ZMod N`. -/
def affineProbe (N : Nat) (i : Nat) (ab : ZMod N × ZMod N) : ZMod N :=
  ab.1 + (i : ZMod N) * ab.2

/-- Exact marginal uniformity of `affineProbe N i` over `ZMod N × ZMod N` for every `N ≥ 1`. -/
theorem affineProbe_marginal_card (N : Nat) [NeZero N] (i : Nat) (x : ZMod N) :
    (Finset.univ.filter fun ab : ZMod N × ZMod N => affineProbe N i ab = x).card = N := by
  have hbij : (Finset.univ.filter fun ab : ZMod N × ZMod N => affineProbe N i ab = x).card =
      (Finset.univ : Finset (ZMod N)).card := by
    refine Finset.card_bij (fun ab _ => ab.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ab₁ h₁ ab₂ h₂ heq
      have hp₁ : ab₁.1 + (i : ZMod N) * ab₁.2 = x := (Finset.mem_filter.mp h₁).2
      have hp₂ : ab₂.1 + (i : ZMod N) * ab₂.2 = x := (Finset.mem_filter.mp h₂).2
      apply Prod.ext
      · rw [heq] at hp₁
        exact add_right_cancel (hp₁.trans hp₂.symm)
      · exact heq
    · intro b _
      refine ⟨(x - (i : ZMod N) * b, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp [affineProbe]
  rw [hbij, Finset.card_univ, ZMod.card]

/-- Exact pairwise uniformity of `affineProbe N` for two indices `i < j` whose difference `j - i`
is coprime to `N`: every pair `(x, y) ∈ ZMod N × ZMod N` is hit by a unique seed `(a, b)`. -/
theorem affineProbe_pairwise_card {N i j : Nat} [NeZero N] (hij : i < j)
    (hcop : Nat.Coprime (j - i) N) (x y : ZMod N) :
    (Finset.univ.filter fun ab : ZMod N × ZMod N =>
      affineProbe N i ab = x ∧ affineProbe N j ab = y).card = 1 := by
  have hunit : IsUnit (((j - i : Nat) : ZMod N)) := (ZMod.isUnit_iff_coprime (j - i) N).2 hcop
  obtain ⟨u, hu⟩ := hunit
  have hdiff : ((j : ZMod N) - (i : ZMod N)) = (u : ZMod N) := by
    rw [hu]
    have hle : i ≤ j := le_of_lt hij
    have hcast : ((j - i : Nat) : ZMod N) + (i : ZMod N) = (j : ZMod N) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hle]
    exact (eq_sub_of_add_eq hcast).symm
  let b₀ : ZMod N := (u⁻¹ : (ZMod N)ˣ) * (y - x)
  let a₀ : ZMod N := x - (i : ZMod N) * b₀
  have hmem : (a₀, b₀) ∈ Finset.univ.filter fun ab : ZMod N × ZMod N =>
      affineProbe N i ab = x ∧ affineProbe N j ab = y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [affineProbe, a₀]
    · simp only [affineProbe, a₀]
      have h1 : x - (i : ZMod N) * b₀ + (j : ZMod N) * b₀ =
          x + ((j : ZMod N) - (i : ZMod N)) * b₀ := by ring
      rw [h1, hdiff]
      have h2 : (u : ZMod N) * b₀ = y - x := by
        simp only [b₀, ← mul_assoc, Units.mul_inv, one_mul]
      rw [h2]
      ring
  have huniq : ∀ ab ∈ Finset.univ.filter (fun ab : ZMod N × ZMod N =>
      affineProbe N i ab = x ∧ affineProbe N j ab = y), ab = (a₀, b₀) := by
    intro ab hab
    rcases (Finset.mem_filter.mp hab).2 with ⟨h₁, h₂⟩
    simp only [affineProbe] at h₁ h₂
    have hsub : ((j : ZMod N) - (i : ZMod N)) * ab.2 = y - x := by
      rw [← h₁, ← h₂]
      ring
    rw [hdiff] at hsub
    have hb : ab.2 = b₀ := by
      have := congrArg (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) hsub
      simpa [b₀, ← mul_assoc, Units.inv_mul] using this
    have ha : ab.1 = a₀ := by
      rw [hb] at h₁
      exact eq_sub_of_add_eq h₁
    exact Prod.ext ha hb
  have hset : (Finset.univ.filter fun ab : ZMod N × ZMod N =>
      affineProbe N i ab = x ∧ affineProbe N j ab = y) = {(a₀, b₀)} := by
    ext ab
    simp only [Finset.mem_singleton]
    exact ⟨huniq ab, fun h => h ▸ hmem⟩
  rw [hset, Finset.card_singleton]

/-- **ACGS '88 Affine Probe Family Is Pairwise Uniform (`affineProbe_isPairwiseUniform`):**
for any modulus `N ≥ 1` and `m` probes indexed by `k : Fin m` (evaluating at `k.1 + 1`), if
`Nat.Coprime (j - i) N` for all `i < j < m` (in particular, if `N` is prime `> m` or an RSA
modulus `P * Q` with primes `P, Q > m`), then `fun k ab => affineProbe N (k.1 + 1) ab` satisfies
`IsPairwiseUniform`. -/
theorem affineProbe_isPairwiseUniform {N m : Nat} [NeZero N]
    (hcop : ∀ i j : Fin m, i.1 < j.1 → Nat.Coprime (j.1 - i.1) N) :
    IsPairwiseUniform m (fun (k : Fin m) (ab : ZMod N × ZMod N) => affineProbe N (k.1 + 1) ab) where
  card_α_pos := by rw [ZMod.card]; exact NeZero.pos N
  card_Ω_pos := by
    rw [Fintype.card_prod, ZMod.card]
    exact Nat.mul_pos (NeZero.pos N) (NeZero.pos N)
  marginal_uniform := fun k x => by
    rw [affineProbe_marginal_card, Fintype.card_prod, ZMod.card]
  pairwise_uniform := fun i j hij x y => by
    rw [Fintype.card_prod, ZMod.card]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hc : Nat.Coprime ((j.1 + 1) - (i.1 + 1)) N := by
        simpa [Nat.add_sub_add_right] using hcop i j hlt
      have hcard := affineProbe_pairwise_card (N := N) (by omega : i.1 + 1 < j.1 + 1) hc x y
      rw [hcard, one_mul, sq]
    · have hc : Nat.Coprime ((i.1 + 1) - (j.1 + 1)) N := by
        simpa [Nat.add_sub_add_right] using hcop j i hgt
      have hcard := affineProbe_pairwise_card (N := N) (by omega : j.1 + 1 < i.1 + 1) hc y x
      have hcomm : (Finset.univ.filter fun ab : ZMod N × ZMod N =>
          affineProbe N (i.1 + 1) ab = x ∧ affineProbe N (j.1 + 1) ab = y) =
          (Finset.univ.filter fun ab : ZMod N × ZMod N =>
          affineProbe N (j.1 + 1) ab = y ∧ affineProbe N (i.1 + 1) ab = x) := by
        ext ab; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
      rw [hcomm, hcard, one_mul, sq]

/-- Specialization of `affineProbe_isPairwiseUniform` to any prime modulus `p` with `m ≤ p`. -/
theorem affineProbe_isPairwiseUniform_prime {p m : Nat} [Fact p.Prime] (hm : m ≤ p) :
    IsPairwiseUniform m
      (fun (k : Fin m) (ab : ZMod p × ZMod p) => affineProbe p (k.1 + 1) ab) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine affineProbe_isPairwiseUniform fun i j hij => ?_
  have hlt : j.1 - i.1 < p := by omega
  have hpos : 0 < j.1 - i.1 := by omega
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.2
    (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm

/-- Specialization of `affineProbe_isPairwiseUniform` to any odd RSA composite `N = P * Q` whose
prime factors `P, Q` both satisfy `m ≤ P` and `m ≤ Q`. -/
theorem affineProbe_isPairwiseUniform_rsa {P Q m : Nat} (hP : P.Prime) (hQ : Q.Prime)
    (hmP : m ≤ P) (hmQ : m ≤ Q) :
    letI : NeZero (P * Q) := ⟨Nat.mul_ne_zero hP.ne_zero hQ.ne_zero⟩
    IsPairwiseUniform m
      (fun (k : Fin m) (ab : ZMod (P * Q) × ZMod (P * Q)) => affineProbe (P * Q) (k.1 + 1) ab) := by
  have : NeZero (P * Q) := ⟨Nat.mul_ne_zero hP.ne_zero hQ.ne_zero⟩
  refine affineProbe_isPairwiseUniform fun i j hij => ?_
  have hpos : 0 < j.1 - i.1 := by omega
  have hPcop : Nat.Coprime (j.1 - i.1) P :=
    (hP.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hpos (by omega))).symm
  have hQcop : Nat.Coprime (j.1 - i.1) Q :=
    (hQ.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hpos (by omega))).symm
  exact hPcop.mul_right hQcop

/-! ## Section 3: Genuine Noisy `(1/2 + ε)` Pairwise-Independent Majority Recovery (`ACGS '88`) -/

/-- Exact rational agreement rate (`accuracy`) of a noisy oracle `O` against ground truth `truth`
over a finite domain `α`. -/
def oracleAccuracy {α : Type*} [Fintype α] (O truth : α → Bool) : ℚ :=
  ((Finset.univ.filter fun x : α => O x = truth x).card : ℚ) / (Fintype.card α : ℚ)

/-- Indicator (`1` if oracle `O` agrees with `truth` at `X i ω`, else `0`) over `ℚ`. -/
def probeAgreeInd {α Ω : Type*} {m : Nat} (X : Fin m → Ω → α) (O truth : α → Bool)
    (i : Fin m) (ω : Ω) : ℚ :=
  if O (X i ω) = truth (X i ω) then 1 else 0

/-- Total number of correct oracle votes across `m` probes at seed `ω`. -/
def probeAgreeSum {α Ω : Type*} {m : Nat} (X : Fin m → Ω → α) (O truth : α → Bool) (ω : Ω) : ℚ :=
  ∑ i : Fin m, probeAgreeInd X O truth i ω

/-- Exact single-probe sum of agreement indicators equals `|Ω| * acc`. -/
theorem pairwise_single_probe_sum {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq α]
    [DecidableEq Ω] {m : Nat} {X : Fin m → Ω → α} (hPW : IsPairwiseUniform m X)
    (O truth : α → Bool) (i : Fin m) :
    ∑ ω : Ω, probeAgreeInd X O truth i ω = (Fintype.card Ω : ℚ) * oracleAccuracy O truth := by
  have hαPos : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast hPW.card_α_pos.ne'
  have hfiber : ∀ x : α,
      ((Finset.univ.filter fun ω : Ω => X i ω = x).card : ℚ) =
        (Fintype.card Ω : ℚ) / (Fintype.card α : ℚ) := by
    intro x
    have h := hPW.marginal_uniform i x
    have hq : ((Finset.univ.filter fun ω : Ω => X i ω = x).card : ℚ) * (Fintype.card α : ℚ) =
        (Fintype.card Ω : ℚ) := by exact_mod_cast h
    field_simp [hαPos]
    linarith
  have hpart : ∑ ω : Ω, probeAgreeInd X O truth i ω =
      ∑ x ∈ Finset.univ.filter (fun x : α => O x = truth x),
        ((Finset.univ.filter fun ω : Ω => X i ω = x).card : ℚ) := by
    unfold probeAgreeInd
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun ω : Ω => O (X i ω) = truth (X i ω)).card =
        ∑ x ∈ Finset.univ.filter (fun x : α => O x = truth x),
          (Finset.univ.filter fun ω : Ω => X i ω = x).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨X i ω, h, rfl⟩, fun ⟨x, hx, hEq⟩ => hEq ▸ hx⟩
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ω h₁ h₂
        exact hxy (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2)
    exact_mod_cast hcard
  rw [hpart]
  simp only [hfiber, Finset.sum_const, nsmul_eq_mul]
  unfold oracleAccuracy
  ring

/-- **Exact First Moment of Pairwise-Independent Probe Votes (`pairwise_first_moment`):**
`∑_ω S(ω) = |Ω| * m * acc`. -/
theorem pairwise_first_moment {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq α] [DecidableEq Ω]
    {m : Nat} {X : Fin m → Ω → α} (hPW : IsPairwiseUniform m X)
    (O truth : α → Bool) :
    ∑ ω : Ω, probeAgreeSum X O truth ω =
      (Fintype.card Ω : ℚ) * (m : ℚ) * oracleAccuracy O truth := by
  unfold probeAgreeSum
  rw [Finset.sum_comm]
  simp only [pairwise_single_probe_sum hPW O truth, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact cross-moment identity for distinct probes `i ≠ j`:
`∑_ω Z_i(ω) * Z_j(ω) = |Ω| * acc ^ 2`. -/
theorem pairwise_cross_moment {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq α] [DecidableEq Ω]
    {m : Nat} {X : Fin m → Ω → α} (hPW : IsPairwiseUniform m X)
    (O truth : α → Bool) {i j : Fin m} (hij : i ≠ j) :
    ∑ ω : Ω, probeAgreeInd X O truth i ω * probeAgreeInd X O truth j ω =
      (Fintype.card Ω : ℚ) * (oracleAccuracy O truth) ^ 2 := by
  have hαPos : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast hPW.card_α_pos.ne'
  let G : Finset α := Finset.univ.filter fun x : α => O x = truth x
  have hfiber : ∀ x y : α,
      ((Finset.univ.filter fun ω : Ω => X i ω = x ∧ X j ω = y).card : ℚ) =
        (Fintype.card Ω : ℚ) / (Fintype.card α : ℚ) ^ 2 := by
    intro x y
    have h := hPW.pairwise_uniform i j hij x y
    have hq : ((Finset.univ.filter fun ω : Ω => X i ω = x ∧ X j ω = y).card : ℚ) *
        (Fintype.card α : ℚ) ^ 2 = (Fintype.card Ω : ℚ) := by exact_mod_cast h
    have hα2 : (Fintype.card α : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hαPos
    field_simp [hα2]
    linarith
  have hprod : ∀ ω : Ω,
      probeAgreeInd X O truth i ω * probeAgreeInd X O truth j ω =
        if O (X i ω) = truth (X i ω) ∧ O (X j ω) = truth (X j ω) then (1 : ℚ) else 0 := by
    intro ω
    unfold probeAgreeInd
    by_cases h₁ : O (X i ω) = truth (X i ω) <;> by_cases h₂ : O (X j ω) = truth (X j ω) <;>
      simp [h₁, h₂]
  simp only [hprod, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun ω : Ω =>
        O (X i ω) = truth (X i ω) ∧ O (X j ω) = truth (X j ω)).card =
      ∑ p ∈ G ×ˢ G, (Finset.univ.filter fun ω : Ω => X i ω = p.1 ∧ X j ω = p.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, G]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨(X i ω, X j ω), ⟨h₁, h₂⟩, rfl, rfl⟩,
        fun ⟨p, ⟨h₁, h₂⟩, hp₁, hp₂⟩ => ⟨hp₁ ▸ h₁, hp₂ ▸ h₂⟩⟩
    · intro p _ q _ hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      rcases (Finset.mem_filter.mp h₁).2 with ⟨hp1, hp2⟩
      rcases (Finset.mem_filter.mp h₂).2 with ⟨hq1, hq2⟩
      exact hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))
  have hcast : ((Finset.univ.filter fun ω : Ω =>
        O (X i ω) = truth (X i ω) ∧ O (X j ω) = truth (X j ω)).card : ℚ) =
      ∑ p ∈ G ×ˢ G, ((Finset.univ.filter fun ω : Ω => X i ω = p.1 ∧ X j ω = p.2).card : ℚ) := by
    exact_mod_cast hcard
  rw [hcast]
  have hconst : ∑ p ∈ G ×ˢ G,
        ((Finset.univ.filter fun ω : Ω => X i ω = p.1 ∧ X j ω = p.2).card : ℚ) =
      ∑ _p ∈ G ×ˢ G, (Fintype.card Ω : ℚ) / (Fintype.card α : ℚ) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => hfiber p.1 p.2
  rw [hconst, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
  unfold oracleAccuracy
  simp only [Nat.cast_mul, G]
  ring

/-- **Exact Pairwise-Independent Second-Moment / Variance Identity (`pairwise_variance_exact`):**
because all off-diagonal covariances vanish under pairwise uniformity,
`∑_ω (S(ω) - m * acc)^2 = |Ω| * m * acc * (1 - acc)`. -/
theorem pairwise_variance_exact {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq α] [DecidableEq Ω]
    {m : Nat} {X : Fin m → Ω → α} (hPW : IsPairwiseUniform m X)
    (O truth : α → Bool) :
    let acc := oracleAccuracy O truth
    ∑ ω : Ω, (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 =
      (Fintype.card Ω : ℚ) * (m : ℚ) * acc * (1 - acc) := by
  intro acc
  have hsq : ∑ ω : Ω, (probeAgreeSum X O truth ω) ^ 2 =
      (Fintype.card Ω : ℚ) * ((m : ℚ) * acc + (m : ℚ) * ((m : ℚ) - 1) * acc ^ 2) := by
    have hexpand : ∀ ω : Ω, (probeAgreeSum X O truth ω) ^ 2 =
        ∑ i : Fin m, probeAgreeInd X O truth i ω +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          probeAgreeInd X O truth i ω * probeAgreeInd X O truth j ω := by
      intro ω
      unfold probeAgreeSum
      rw [sq, Finset.sum_mul]
      have h1 : ∀ i : Fin m, probeAgreeInd X O truth i ω * (∑ j : Fin m, probeAgreeInd X O truth j ω) =
          probeAgreeInd X O truth i ω +
          ∑ j ∈ Finset.univ.erase i,
            probeAgreeInd X O truth i ω * probeAgreeInd X O truth j ω := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hself : probeAgreeInd X O truth i ω * probeAgreeInd X O truth i ω =
            probeAgreeInd X O truth i ω := by
          unfold probeAgreeInd
          by_cases h : O (X i ω) = truth (X i ω) <;> simp [h]
        rw [hself]
      simp only [h1, Finset.sum_add_distrib]
    simp only [hexpand, Finset.sum_add_distrib]
    have hdiag : ∑ ω : Ω, ∑ i : Fin m, probeAgreeInd X O truth i ω =
        (Fintype.card Ω : ℚ) * (m : ℚ) * acc := pairwise_first_moment hPW O truth
    have hoff : ∑ ω : Ω, ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        probeAgreeInd X O truth i ω * probeAgreeInd X O truth j ω =
        (Fintype.card Ω : ℚ) * ((m : ℚ) * ((m : ℚ) - 1) * acc ^ 2) := by
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin m,
          ∑ ω : Ω, ∑ j ∈ Finset.univ.erase i,
            probeAgreeInd X O truth i ω * probeAgreeInd X O truth j ω =
          ((m : ℚ) - 1) * ((Fintype.card Ω : ℚ) * acc ^ 2) := by
        intro i
        rw [Finset.sum_comm]
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ∑ ω : Ω, probeAgreeInd X O truth i ω * probeAgreeInd X O truth j ω =
              (Fintype.card Ω : ℚ) * acc ^ 2 := by
          intro j hj
          exact pairwise_cross_moment hPW O truth (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hm1 : 1 ≤ m := by exact Nat.pos_of_ne_zero (Fin.pos i).ne'
        have hsub : ((m - 1 : Nat) : ℚ) = (m : ℚ) - 1 := by
          simpa using Nat.cast_sub (R := ℚ) hm1
        rw [hsub]
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hdiag, hoff]
    ring
  have hlin : ∑ ω : Ω, (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 =
      (∑ ω : Ω, (probeAgreeSum X O truth ω) ^ 2) -
      2 * ((m : ℚ) * acc) * (∑ ω : Ω, probeAgreeSum X O truth ω) +
      (Fintype.card Ω : ℚ) * ((m : ℚ) * acc) ^ 2 := by
    have hpt : ∀ ω : Ω, (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 =
        (probeAgreeSum X O truth ω) ^ 2 -
        2 * ((m : ℚ) * acc) * probeAgreeSum X O truth ω + ((m : ℚ) * acc) ^ 2 := fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hlin, hsq, pairwise_first_moment hPW O truth]
  ring

/-- Every rational `q` satisfies `q * (1 - q) ≤ 1 / 4`. -/
theorem mul_one_sub_le_quarter (q : ℚ) : q * (1 - q) ≤ 1 / 4 := by
  have h : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg (q - 1 / 2)
  linarith

/-- **ACGS '88 Genuine Noisy `(1/2 + ε)` Pairwise-Independent Majority Recovery Theorem
(`acgs88_pairwise_majority_error_bound`):**
for any noisy oracle `O` with accuracy `acc = 1/2 + ε` (`ε > 0`) and any `m ≥ 1` pairwise-uniform
probes `X`, the fraction of seeds `ω : Ω` where strict majority fails (`2 * S(ω) ≤ m`) is bounded
by both the sharp Chebyshev variance bound `acc * (1 - acc) / (m * ε ^ 2)` and the universal
`1 / (4 * m * ε ^ 2)` bound. -/
theorem acgs88_pairwise_majority_error_bound {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq α]
    [DecidableEq Ω] {m : Nat} (hm : 1 ≤ m) {X : Fin m → Ω → α} (hPW : IsPairwiseUniform m X)
    (O truth : α → Bool) {ε : ℚ} (hε : 0 < ε)
    (hacc : oracleAccuracy O truth = 1 / 2 + ε) :
    let bad := Finset.univ.filter fun ω : Ω => 2 * probeAgreeSum X O truth ω ≤ (m : ℚ)
    let acc := oracleAccuracy O truth
    (bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤ acc * (1 - acc) / ((m : ℚ) * ε ^ 2) ∧
    (bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤ 1 / (4 * (m : ℚ) * ε ^ 2) := by
  intro bad acc
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast hPW.card_Ω_pos
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hε2pos : (0 : ℚ) < ε ^ 2 := sq_pos_of_pos hε
  have hmarkov : ((bad.card : ℚ) * ((m : ℚ) * ε) ^ 2) ≤
      ∑ ω : Ω, (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 := by
    have hsub : ∑ ω ∈ bad, ((m : ℚ) * ε) ^ 2 ≤
        ∑ ω ∈ bad, (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 := by
      refine Finset.sum_le_sum fun ω hω => ?_
      have hbad : 2 * probeAgreeSum X O truth ω ≤ (m : ℚ) := (Finset.mem_filter.mp hω).2
      have hdiff : (m : ℚ) * ε ≤ (m : ℚ) * acc - probeAgreeSum X O truth ω := by
        have hacc' : acc = 1 / 2 + ε := hacc
        rw [hacc']
        linarith
      have hnonneg : (0 : ℚ) ≤ (m : ℚ) * ε := mul_nonneg hmpos.le hε.le
      have hsq1 : ((m : ℚ) * ε) ^ 2 ≤ ((m : ℚ) * acc - probeAgreeSum X O truth ω) ^ 2 := by
        nlinarith
      have hsq2 : ((m : ℚ) * acc - probeAgreeSum X O truth ω) ^ 2 =
          (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 := by ring
      linarith
    have htot : ∑ ω ∈ bad, (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 ≤
        ∑ ω : Ω, (probeAgreeSum X O truth ω - (m : ℚ) * acc) ^ 2 := by
      refine Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at hsub
    exact le_trans hsub htot
  have hvar := pairwise_variance_exact hPW O truth
  have hcomb : (bad.card : ℚ) * ((m : ℚ) * ε) ^ 2 ≤
      (Fintype.card Ω : ℚ) * (m : ℚ) * acc * (1 - acc) := by
    simpa [acc] using le_trans hmarkov (le_of_eq hvar)
  have hbound1 : (bad.card : ℚ) / (Fintype.card Ω : ℚ) ≤ acc * (1 - acc) / ((m : ℚ) * ε ^ 2) := by
    rw [div_le_div_iff₀ hΩpos (mul_pos hmpos hε2pos)]
    have hmul : (bad.card : ℚ) * ((m : ℚ) * ε ^ 2) * (m : ℚ) =
        (bad.card : ℚ) * ((m : ℚ) * ε) ^ 2 := by ring
    have hrhs : acc * (1 - acc) * (Fintype.card Ω : ℚ) * (m : ℚ) =
        (Fintype.card Ω : ℚ) * (m : ℚ) * acc * (1 - acc) := by ring
    nlinarith
  have hbound2 : acc * (1 - acc) / ((m : ℚ) * ε ^ 2) ≤ 1 / (4 * (m : ℚ) * ε ^ 2) := by
    have hq := mul_one_sub_le_quarter acc
    have hd : (0 : ℚ) < (m : ℚ) * ε ^ 2 := mul_pos hmpos hε2pos
    have h4d : (0 : ℚ) < 4 * (m : ℚ) * ε ^ 2 := by linarith
    rw [div_le_div_iff₀ hd h4d]
    nlinarith
  exact ⟨hbound1, le_trans hbound1 hbound2⟩

/-- **ACGS '88 Multi-Step Amplified Binary-Search Union Bound (`acgs88_noisy_multistep_union_bound`):**
combining `L` binary-search steps, each failing on at most fraction `p_step ≤ 1 / (4 * m * ε ^ 2)`,
yields total recovery failure probability at most `L / (4 * m * ε ^ 2)`, which is strictly `≤ δ`
whenever `L ≤ 4 * δ * m * ε ^ 2`. -/
theorem acgs88_noisy_multistep_union_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {L m : Nat} (hΩ : 0 < Fintype.card Ω) (hm : 1 ≤ m) {ε δ : ℚ}
    (hε : 0 < ε) (_hδ : 0 < δ)
    (badStep : Fin L → Finset Ω)
    (hstep : ∀ j : Fin L, ((badStep j).card : ℚ) / (Fintype.card Ω : ℚ) ≤
      1 / (4 * (m : ℚ) * ε ^ 2))
    (hm_large : (L : ℚ) ≤ 4 * δ * (m : ℚ) * ε ^ 2) :
    (((Finset.univ.biUnion badStep).card : ℚ) / (Fintype.card Ω : ℚ)) ≤ δ := by
  have hΩpos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast hΩ
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have h4pos : (0 : ℚ) < 4 * (m : ℚ) * ε ^ 2 := by
    have hε2 : (0 : ℚ) < ε ^ 2 := sq_pos_of_pos hε
    positivity
  have hunion : ((Finset.univ.biUnion badStep).card : ℚ) ≤
      ∑ j : Fin L, ((badStep j).card : ℚ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hsum : ∑ j : Fin L, ((badStep j).card : ℚ) ≤
      (L : ℚ) * ((Fintype.card Ω : ℚ) / (4 * (m : ℚ) * ε ^ 2)) := by
    have hpt : ∀ j : Fin L, ((badStep j).card : ℚ) ≤
        (Fintype.card Ω : ℚ) / (4 * (m : ℚ) * ε ^ 2) := by
      intro j
      have hj := hstep j
      rw [div_le_iff₀ hΩpos] at hj
      simpa [one_div, mul_comm, div_eq_mul_inv] using hj
    calc
      ∑ j : Fin L, ((badStep j).card : ℚ)
          ≤ ∑ _j : Fin L, (Fintype.card Ω : ℚ) / (4 * (m : ℚ) * ε ^ 2) :=
        Finset.sum_le_sum fun j _ => hpt j
      _ = (L : ℚ) * ((Fintype.card Ω : ℚ) / (4 * (m : ℚ) * ε ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot : ((Finset.univ.biUnion badStep).card : ℚ) / (Fintype.card Ω : ℚ) ≤
      (L : ℚ) / (4 * (m : ℚ) * ε ^ 2) := by
    rw [div_le_iff₀ hΩpos]
    have hmul : (L : ℚ) / (4 * (m : ℚ) * ε ^ 2) * (Fintype.card Ω : ℚ) =
        (L : ℚ) * ((Fintype.card Ω : ℚ) / (4 * (m : ℚ) * ε ^ 2)) := by ring
    linarith
  have hLδ : (L : ℚ) / (4 * (m : ℚ) * ε ^ 2) ≤ δ := by
    rw [div_le_iff₀ h4pos]
    linarith
  exact le_trans htot hLδ

/-! ## Section 4: Two-Point Rational Approximation & Exact Wraparound Quotient (`ACGS '88`) -/

/-- **ACGS '88 Safe-Interval Quotient Determination (`acgs88_approx_quotient_exact`):**
if rational approximations `A, B` satisfy `|A - (a * x : ℚ) / N| ≤ δ₁` and
`|B - (b * x : ℚ) / N| ≤ δ₂`, and the combined estimate `A + i * B` lies strictly inside the safe
interior `(q + δ₁ + i * δ₂, q + 1 - (δ₁ + i * δ₂))` for integer `q : Nat`, then the exact modular
wraparound quotient `((a + i * b) * x) / N` equals `q`. -/
theorem acgs88_approx_quotient_exact {N a b x i q : Nat} (hN : 0 < N)
    {A B δ₁ δ₂ : ℚ}
    (hA : |A - ((a * x : Nat) : ℚ) / (N : ℚ)| ≤ δ₁)
    (hB : |B - ((b * x : Nat) : ℚ) / (N : ℚ)| ≤ δ₂)
    (hlo : (q : ℚ) + (δ₁ + (i : ℚ) * δ₂) ≤ A + (i : ℚ) * B)
    (hhi : A + (i : ℚ) * B + (δ₁ + (i : ℚ) * δ₂) < (q : ℚ) + 1) :
    ((a + i * b) * x) / N = q := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hi0 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
  have hBi_lo : -((i : ℚ) * δ₂) ≤ (i : ℚ) * (B - ((b * x : Nat) : ℚ) / (N : ℚ)) := by
    nlinarith [hB'.1]
  have hBi_hi : (i : ℚ) * (B - ((b * x : Nat) : ℚ) / (N : ℚ)) ≤ (i : ℚ) * δ₂ := by
    nlinarith [hB'.2]
  have hcomb_eq : ((a * x : Nat) : ℚ) / (N : ℚ) + (i : ℚ) * (((b * x : Nat) : ℚ) / (N : ℚ)) =
      (((a + i * b) * x : Nat) : ℚ) / (N : ℚ) := by
    push_cast
    ring
  have hval_lo : (q : ℚ) ≤ (((a + i * b) * x : Nat) : ℚ) / (N : ℚ) := by
    linarith [hA'.2, hBi_hi, hlo, hcomb_eq]
  have hval_hi : (((a + i * b) * x : Nat) : ℚ) / (N : ℚ) < (q : ℚ) + 1 := by
    linarith [hA'.1, hBi_lo, hhi, hcomb_eq]
  have hmul_lo : (q : ℚ) * (N : ℚ) ≤ (((a + i * b) * x : Nat) : ℚ) :=
    (le_div_iff₀ hNpos).mp hval_lo
  have hmul_hi : (((a + i * b) * x : Nat) : ℚ) < ((q : ℚ) + 1) * (N : ℚ) :=
    (div_lt_iff₀ hNpos).mp hval_hi
  have hnat_lo : q * N ≤ (a + i * b) * x := by exact_mod_cast hmul_lo
  have hnat_hi : (a + i * b) * x < (q + 1) * N := by
    have hqN : (((q + 1) * N : Nat) : ℚ) = ((q : ℚ) + 1) * (N : ℚ) := by push_cast; ring
    have hltq : (((a + i * b) * x : Nat) : ℚ) < (((q + 1) * N : Nat) : ℚ) := by
      rw [hqN]; exact hmul_hi
    exact_mod_cast hltq
  have h1 : q ≤ ((a + i * b) * x) / N := (Nat.le_div_iff_mul_le hN).2 hnat_lo
  have h2 : ((a + i * b) * x) / N < q + 1 := (Nat.div_lt_iff_lt_mul hN).2 hnat_hi
  omega

/-- **Exact Parity-Mask Recovery from Known Wraparound Quotient (`acgs88_masked_vote_correct_iff`):**
once `q = ((a + i * b) * x) / N` is known for an odd modulus `N`, unmasking any noisy LSB oracle
vote `O (((a + i * b) * x) % N)` by `xor · (rsaLSB q)` recovers the true unreduced parity
`rsaLSB ((a + i * b) * x)` if and only if `O` agrees with `rsaLSB` on `((a + i * b) * x) % N`. -/
theorem acgs88_masked_vote_correct_iff {N a b x : Nat} (hOdd : N % 2 = 1) (O : Nat → Bool) :
    let z := (a + b) * x
    (xor (O (z % N)) (rsaLSB (z / N)) = rsaLSB z) ↔ (O (z % N) = rsaLSB (z % N)) := by
  intro z
  rw [odd_mod_parity_quotient_identity hOdd z]
  cases O (z % N) <;> cases rsaLSB z <;> cases rsaLSB (z / N) <;> simp

/-! ## Section 5: Concrete Verified Witnesses (`N = 143` RSA & `p = 71` Noisy Pairwise Majority) -/

/-- Concrete RSA key instance for the 8-bit composite modulus `N = 143 = 11 * 13` with public
exponent `e = 7` and private exponent `d = 103` (`7 * 103 = 721 ≡ 1 (mod 120)`). -/
def rsa143 : RSAParams where
  N := 143
  e := 7
  d := 103
  hOdd := by decide
  hN := by decide
  he := by decide
  hd := by decide
  invert_ok := by
    have hall : ∀ x : Fin 143, ((x.1 ^ 7 % 143) ^ 103) % 143 = x.1 := by decide
    intro x hx
    exact hall ⟨x, hx⟩

/-- Concrete BCS '83 verification on `N = 143`: global `LSB ↔ Half` equivalence for all `x < 143`,
multiplicative blinding on `(a, x) = (17, 85)`, and exact 8-step binary-search recovery of `x = 85`
from its 8 half-location bits (`2^8 = 256 ≥ 143`). -/
theorem rsa143_bcs83_witness :
    (∀ x : Fin 143, rsaLSB ((2 * x.1) % 143) = rsaHalf 143 x.1) ∧
    rsaEnc rsa143 ((17 * 85) % 143) = (rsaEnc rsa143 17 * rsaEnc rsa143 85) % 143 ∧
    (bcsIntervalLow (fun j => rsaHalf 143 ((2 ^ j * 85) % 143)) 8 * 143 + 2 ^ 8 - 1) / 2 ^ 8 =
      85 := by
  refine ⟨fun x => bcs83_lsb_double_iff_half rsa143.hOdd x.2, rsaEnc_mul_hom rsa143 17 85, ?_⟩
  exact bcs83_exact_recovery_of_half_bits rsa143.hOdd (by omega : 85 < 143)
    (by omega : 143 ≤ 2 ^ 8) _ (fun _ _ => rfl)

/-- Prime fact instance for `p = 71`. -/
instance instFactPrime71 : Fact (Nat.Prime 71) := ⟨by decide⟩

/-- Explicit ground-truth predicate on `ZMod 71` (`z.val % 2 == 1`). -/
def truth71 (z : ZMod 71) : Bool := rsaLSB z.val

/-- Explicit genuinely noisy `(1/2 + ε)` oracle on `ZMod 71` that flips the true bit on the `23`
residues `{0, 1, …, 22}` and agrees on the remaining `48` residues (`acc = 48 / 71`,
`ε = 25 / 142`). -/
def noisyOracle71 (z : ZMod 71) : Bool :=
  if z.val < 23 then !truth71 z else truth71 z

/-- Exact agreement characterization for `noisyOracle71`: it agrees with `truth71` at `z` iff
`23 ≤ z.val`. -/
theorem noisyOracle71_agree_iff (z : ZMod 71) :
    (noisyOracle71 z = truth71 z) ↔ 23 ≤ z.val := by
  unfold noisyOracle71
  by_cases h : z.val < 23
  · simp only [h, ↓reduceIte]
    cases truth71 z <;> simp <;> omega
  · simp only [h, ↓reduceIte, true_iff]
    omega

/-- Exact accuracy of `noisyOracle71` on `ZMod 71` is `48 / 71 = 1 / 2 + 25 / 142`. -/
theorem noisyOracle71_accuracy :
    oracleAccuracy noisyOracle71 truth71 = 48 / 71 := by
  unfold oracleAccuracy
  have hcard : (Finset.univ.filter fun z : ZMod 71 => noisyOracle71 z = truth71 z).card = 48 := by
    have hbij : (Finset.univ.filter fun z : ZMod 71 => noisyOracle71 z = truth71 z).card =
        (Finset.univ : Finset (Fin 48)).card := by
      refine Finset.card_bij
        (fun z hz => ⟨z.val - 23, by
          have hge : 23 ≤ z.val := (noisyOracle71_agree_iff z).mp (Finset.mem_filter.mp hz).2
          have hlt : z.val < 71 := ZMod.val_lt z
          omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro z₁ h₁ z₂ h₂ heq
        have hg₁ : 23 ≤ z₁.val := (noisyOracle71_agree_iff z₁).mp (Finset.mem_filter.mp h₁).2
        have hg₂ : 23 ≤ z₂.val := (noisyOracle71_agree_iff z₂).mp (Finset.mem_filter.mp h₂).2
        have hv : z₁.val - 23 = z₂.val - 23 := congrArg Fin.val heq
        exact ZMod.val_injective 71 (by omega)
      · intro i _
        refine ⟨((i.1 + 23 : Nat) : ZMod 71),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (noisyOracle71_agree_iff _).mpr ?_⟩, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        · apply Fin.ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ZMod.card]
  norm_num

/-- Fast exact `Nat` count of correct votes among `35` affine probes `(a + (i + 1) * b) % 71`
for `noisyOracle71`. -/
def goodVotes71 (a b : Nat) : Nat :=
  (List.range 35).countP (fun i => decide (23 ≤ (a + (i + 1) * b) % 71))

/-- Helper: `List.range n` equals `(List.finRange n).map Fin.val`. -/
private theorem range_eq_map_finRange (n : Nat) :
    List.range n = (List.finRange n).map Fin.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ_eq_map, List.finRange_succ, List.map_cons, Fin.val_zero,
        List.map_map, ih, List.map_map]
      rfl

/-- Bridge between the `ℚ`-valued `probeAgreeSum` and the `Nat`-valued `goodVotes71`. -/
theorem probeAgreeSum71_eq_goodVotes71 (ab : ZMod 71 × ZMod 71) :
    probeAgreeSum (fun (k : Fin 35) (p : ZMod 71 × ZMod 71) => affineProbe 71 (k.1 + 1) p)
      noisyOracle71 truth71 ab = (goodVotes71 ab.1.val ab.2.val : ℚ) := by
  unfold probeAgreeSum probeAgreeInd goodVotes71
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun k : Fin 35 =>
      noisyOracle71 (affineProbe 71 (k.1 + 1) ab) = truth71 (affineProbe 71 (k.1 + 1) ab)).card =
      (List.range 35).countP (fun i => decide (23 ≤ (ab.1.val + (i + 1) * ab.2.val) % 71)) := by
    have hpred : ∀ k : Fin 35,
        (noisyOracle71 (affineProbe 71 (k.1 + 1) ab) = truth71 (affineProbe 71 (k.1 + 1) ab)) ↔
        (23 ≤ (ab.1.val + (k.1 + 1) * ab.2.val) % 71) := by
      intro k
      rw [noisyOracle71_agree_iff]
      simp only [affineProbe, ZMod.val_add, ZMod.val_mul, ZMod.val_natCast,
        Nat.add_mod_mod, Nat.mod_mul_mod]
    have h1 : (Finset.univ.filter fun k : Fin 35 =>
        noisyOracle71 (affineProbe 71 (k.1 + 1) ab) = truth71 (affineProbe 71 (k.1 + 1) ab)).card =
        (Finset.univ.filter fun k : Fin 35 =>
          23 ≤ (ab.1.val + (k.1 + 1) * ab.2.val) % 71).card := by
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpred k
    rw [h1]
    have hfin : (Finset.univ.filter fun k : Fin 35 =>
        23 ≤ (ab.1.val + (k.1 + 1) * ab.2.val) % 71).card =
        (List.finRange 35).countP (fun k => decide (23 ≤ (ab.1.val + (k.1 + 1) * ab.2.val) % 71)) := by
      rw [List.countP_eq_length_filter]
      have hnd : (List.finRange 35).Nodup := List.nodup_finRange 35
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext k
      simp
    rw [hfin, range_eq_map_finRange 35, List.countP_map]
    rfl
  exact_mod_cast hcard

/-- Direct failure count across all `71` starts `a ∈ {0..70}` for fixed step `b`: each `a` is
evaluated independently with zero accumulator duplication in kernel reduction. -/
private def failCount71 (b : Nat) : Nat :=
  (List.range 71).countP (fun a => decide (2 * goodVotes71 a b ≤ 35))

/-- Exact equality between `failCount71 b.val` and the `Finset` cardinality over `ZMod 71`. -/
private theorem failCount71_eq_card (b : ZMod 71) :
    (Finset.univ.filter fun a : ZMod 71 => 2 * goodVotes71 a.val b.val ≤ 35).card =
      failCount71 b.val := by
  unfold failCount71
  have hfin : (Finset.univ.filter fun a : ZMod 71 => 2 * goodVotes71 a.val b.val ≤ 35).card =
      (List.finRange 71).countP (fun a => decide (2 * goodVotes71 a.1 b.val ≤ 35)) := by
    have hbij : (Finset.univ.filter fun a : ZMod 71 => 2 * goodVotes71 a.val b.val ≤ 35).card =
        (Finset.univ.filter fun a : Fin 71 => 2 * goodVotes71 a.1 b.val ≤ 35).card := by
      refine Finset.card_bij (fun a _ => ⟨a.val, ZMod.val_lt a⟩) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ _, ha.2⟩
      · intro a₁ _ a₂ _ heq
        exact ZMod.val_injective 71 (congrArg Fin.val heq)
      · intro a ha
        rw [Finset.mem_filter] at ha
        refine ⟨(a.1 : ZMod 71), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.2] using ha.2
        · apply Fin.ext
          dsimp
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.2]
    rw [hbij, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 71).filter _)]
    congr 1; ext a; simp
  rw [hfin, range_eq_map_finRange 71, List.countP_map]
  rfl

/-- Symmetry `goodVotes71 ((71 - a) % 71) (71 - b) = goodVotes71 ...`: even simpler, direct
7-element chunk sums of `failCount71` over `b ∈ {1..70}` (`10` chunks of `7`). -/
private def failChunk7 (s : Nat) : Nat :=
  failCount71 s + failCount71 (s + 1) + failCount71 (s + 2) + failCount71 (s + 3) +
  failCount71 (s + 4) + failCount71 (s + 5) + failCount71 (s + 6)

private theorem failChunk7_1 : failChunk7 1 = 23 := by rfl
private theorem failChunk7_8 : failChunk7 8 = 0 := by rfl
private theorem failChunk7_15 : failChunk7 15 = 0 := by rfl
private theorem failChunk7_22 : failChunk7 22 = 0 := by rfl
private theorem failChunk7_29 : failChunk7 29 = 6 := by rfl
private theorem failChunk7_36 : failChunk7 36 = 6 := by rfl
private theorem failChunk7_43 : failChunk7 43 = 0 := by rfl
private theorem failChunk7_50 : failChunk7 50 = 0 := by rfl
private theorem failChunk7_57 : failChunk7 57 = 0 := by rfl
private theorem failChunk7_64 : failChunk7 64 = 23 := by rfl

/-- Total failure count across all `70` nonzero steps `b ∈ {1..70}` equals `58`. -/
private theorem sum_failCount71_eq_58 :
    ∑ i : Fin 70, failCount71 (i.1 + 1) = 58 := by
  have hbij : ∑ i : Fin 70, failCount71 (i.1 + 1) =
      ∑ blk : Fin 10, ∑ off : Fin 7, failCount71 (7 * blk.1 + 1 + off.1) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun i _ => (⟨i.1 / 7, by omega⟩, ⟨i.1 % 7, Nat.mod_lt _ (by omega)⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ heq
      have hq : i₁.1 / 7 = i₂.1 / 7 := congrArg (fun p : Fin 10 × Fin 7 => p.1.1) heq
      have hr : i₁.1 % 7 = i₂.1 % 7 := congrArg (fun p : Fin 10 × Fin 7 => p.2.1) heq
      apply Fin.ext
      omega
    · intro p _
      refine ⟨⟨7 * p.1.1 + p.2.1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · intro i _
      dsimp
      congr 1
      omega
  have hinner : ∀ blk : Fin 10,
      ∑ off : Fin 7, failCount71 (7 * blk.1 + 1 + off.1) = failChunk7 (7 * blk.1 + 1) := by
    intro blk
    unfold failChunk7
    rw [Fin.sum_univ_seven]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    rfl
  rw [hbij]
  simp only [hinner]
  have h10 : ∀ f : Nat → Nat, ∑ blk : Fin 10, f (7 * blk.1 + 1) =
      f 1 + f 8 + f 15 + f 22 + f 29 + f 36 + f 43 + f 50 + f 57 + f 64 := by
    intro f
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    ring
  rw [h10 failChunk7, failChunk7_1, failChunk7_8, failChunk7_15, failChunk7_22, failChunk7_29,
    failChunk7_36, failChunk7_43, failChunk7_50, failChunk7_57, failChunk7_64]

/-- Exact characterization of `goodVotes71 a 0` for `a < 71`: `0` when `a < 23` and `35` when
`23 ≤ a < 71`. -/
private theorem goodVotes71_zero_iff (a : Nat) (ha : a < 71) :
    (2 * goodVotes71 a 0 ≤ 35) ↔ a < 23 := by
  unfold goodVotes71
  by_cases h : a < 23
  · have hzero : (List.range 35).countP (fun i => decide (23 ≤ (a + (i + 1) * 0) % 71)) = 0 := by
      have : (List.range 35).countP (fun i => decide (23 ≤ (a + (i + 1) * 0) % 71)) =
          (List.range 35).countP (fun _ => false) := by
        refine List.countP_congr fun i _ => ?_
        have hlt : ¬ 23 ≤ a := by omega
        simp [Nat.mod_eq_of_lt ha, hlt]
      rw [this]
      simp [List.countP_false]
    rw [hzero]
    simp [h]
  · have hall : (List.range 35).countP (fun i => decide (23 ≤ (a + (i + 1) * 0) % 71)) = 35 := by
      have hge : 23 ≤ a := by omega
      have : (List.range 35).countP (fun i => decide (23 ≤ (a + (i + 1) * 0) % 71)) =
          (List.range 35).countP (fun _ => true) := by
        refine List.countP_congr fun i _ => ?_
        simp [Nat.mod_eq_of_lt ha, hge]
      rw [this, List.countP_true, List.length_range]
    rw [hall]
    simp [h]

/-- Exact count of failing degenerate pairs `(a, 0)` on `ZMod 71 × ZMod 71` equals `23`. -/
private theorem badZero71_card :
    (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
      ab.2 = 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35).card = 23 := by
  have hzero_val : (0 : ZMod 71).val = 0 := rfl
  let emb0 : ZMod 71 ↪ ZMod 71 × ZMod 71 :=
    ⟨fun a => (a, 0), fun _ _ h => (Prod.mk.inj h).1⟩
  have hset : (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
        ab.2 = 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35) =
      (Finset.univ.filter fun a : ZMod 71 => a.val < 23).map emb0 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb0]
    constructor
    · rintro ⟨rfl, hg⟩
      rw [hzero_val] at hg
      exact ⟨a, (goodVotes71_zero_iff a.val (ZMod.val_lt a)).mp hg, rfl⟩
    · rintro ⟨a', ha', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [hzero_val]
      exact (goodVotes71_zero_iff a'.val (ZMod.val_lt a')).mpr ha'
  rw [hset, Finset.card_map]
  have hbi : (Finset.univ.filter fun a : ZMod 71 => a.val < 23).card =
      (Finset.univ : Finset (Fin 23)).card := by
    refine Finset.card_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a₁ _ a₂ _ heq
      exact ZMod.val_injective 71 (congrArg (fun x : Fin 23 => x.1) heq)
    · intro i _
      refine ⟨(i.1 : ZMod 71), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact i.2
      · apply Fin.ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hbi, Finset.card_univ, Fintype.card_fin]

/-- Exact count of failing non-degenerate pairs `(a, b)` with `b ≠ 0` on `ZMod 71 × ZMod 71`
equals `58`. -/
private theorem badNZ71_card :
    (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
      ab.2 ≠ 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35).card = 58 := by
  have hsplit : (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
        ab.2 ≠ 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35).card =
      ∑ b ∈ (Finset.univ.filter fun b : ZMod 71 => b ≠ 0),
        (Finset.univ.filter fun a : ZMod 71 => 2 * goodVotes71 a.val b.val ≤ 35).card := by
    let mkEmb : ZMod 71 → ZMod 71 ↪ ZMod 71 × ZMod 71 := fun b =>
      ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩
    have hbi : (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
          ab.2 ≠ 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35) =
        (Finset.univ.filter fun b : ZMod 71 => b ≠ 0).biUnion fun b =>
          (Finset.univ.filter fun a : ZMod 71 => 2 * goodVotes71 a.val b.val ≤ 35).map
            (mkEmb b) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, mkEmb]
      constructor
      · rintro ⟨hb, hle⟩
        exact ⟨b, hb, a, hle, rfl⟩
      · rintro ⟨b', hb', a', hle, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hb', hle⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => Finset.card_map _
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  rw [hsplit]
  have hcongr : ∑ b ∈ (Finset.univ.filter fun b : ZMod 71 => b ≠ 0),
      (Finset.univ.filter fun a : ZMod 71 => 2 * goodVotes71 a.val b.val ≤ 35).card =
      ∑ b ∈ (Finset.univ.filter fun b : ZMod 71 => b ≠ 0), failCount71 b.val := by
    refine Finset.sum_congr rfl fun b _ => failCount71_eq_card b
  rw [hcongr]
  have hsum_eq : ∑ b ∈ (Finset.univ.filter fun b : ZMod 71 => b ≠ 0), failCount71 b.val =
      ∑ i : Fin 70, failCount71 (i.1 + 1) := by
    refine Finset.sum_bij (fun b hb => ⟨b.val - 1, by
        have hlt : b.val < 71 := ZMod.val_lt b
        have hne : b.val ≠ 0 := fun h0 =>
          (Finset.mem_filter.mp hb).2 ((ZMod.val_eq_zero b).mp h0)
        omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ h₁ b₂ h₂ heq
      have hne₁ : b₁.val ≠ 0 := fun h0 =>
        (Finset.mem_filter.mp h₁).2 ((ZMod.val_eq_zero b₁).mp h0)
      have hne₂ : b₂.val ≠ 0 := fun h0 =>
        (Finset.mem_filter.mp h₂).2 ((ZMod.val_eq_zero b₂).mp h0)
      have hval : b₁.val = b₂.val := by
        have := congrArg (fun x : Fin 70 => x.1) heq
        dsimp at this
        omega
      exact ZMod.val_injective 71 hval
    · intro i _
      refine ⟨((i.1 + 1 : Nat) : ZMod 71), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro h0
        have hv : (((i.1 + 1 : Nat) : ZMod 71)).val = 0 := by rw [h0]; rfl
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · apply Fin.ext
        dsimp
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
    · intro b hb
      dsimp
      have hne : b.val ≠ 0 := fun h0 =>
        (Finset.mem_filter.mp hb).2 ((ZMod.val_eq_zero b).mp h0)
      have : b.val - 1 + 1 = b.val := by omega
      rw [this]
  rw [hsum_eq, sum_failCount71_eq_58]

/-- Exact count of all failing pairs `(a, b) ∈ ZMod 71 × ZMod 71` equals `58 + 23 = 81`. -/
private theorem badAll71_card :
    (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
      2 * goodVotes71 ab.1.val ab.2.val ≤ 35).card = 81 := by
  have hsum :
      (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
        2 * goodVotes71 ab.1.val ab.2.val ≤ 35).card =
      (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
        ab.2 ≠ 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35).card +
      (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
        ab.2 = 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases hb : ab.2 = 0 <;> by_cases hg : 2 * goodVotes71 ab.1.val ab.2.val ≤ 35 <;>
      simp [hb, hg]
  rw [hsum, badNZ71_card, badZero71_card]

/-- **Mandatory Concrete Genuine Noisy `(1/2 + ε)` Recovery Witness (`acgs88_p71_noisy_witness`):**
on `p = 71` with `noisyOracle71` (`acc = 48 / 71`, `ε = 25 / 142`) and `m = 35` affine probes:
1. The unamplified 8-step union bound `8 * (1 - 48 / 71) = 184 / 71 > 1` (and for an 8-bit modulus
   `N = 143` with `47 / 143` error rate, `8 * (47 / 143) = 376 / 143 > 1`) is **vacuous** (`> 1`);
2. Over **all `5041`** seeds `(a, b) ∈ ZMod 71 × ZMod 71`, pairwise-independent majority voting
   fails on **exact `81`** seeds (`81 / 5041 ≈ 1.61%`), strictly below the ACGS '88 Chebyshev bound
   `4416 / 21875 ≈ 20.19%`, making the 8-step amplified union bound `8 * (81 / 5041) = 648 / 5041 < 1/7`;
3. Over the **`4970`** non-degenerate seeds with `b ≠ 0`, majority voting fails on **exact `58`**
   seeds, giving exact error rate **`29 / 2485`** (`≈ 1.17%`) and 8-step amplified union bound
   `8 * (29 / 2485) = 232 / 2485 < 1 / 10`. -/
theorem acgs88_p71_noisy_witness :
    let X : Fin 35 → ZMod 71 × ZMod 71 → ZMod 71 :=
      fun k ab => affineProbe 71 (k.1 + 1) ab
    let badAll := Finset.univ.filter fun ab : ZMod 71 × ZMod 71 =>
      2 * probeAgreeSum X noisyOracle71 truth71 ab ≤ (35 : ℚ)
    let badNonZero := (Finset.univ.filter fun ab : ZMod 71 × ZMod 71 => ab.2 ≠ 0).filter
      fun ab => 2 * probeAgreeSum X noisyOracle71 truth71 ab ≤ (35 : ℚ)
    -- (1) Exact noisy accuracy & vacuous 8-bit union bounds:
    oracleAccuracy noisyOracle71 truth71 = 48 / 71 ∧
    (1 : ℚ) < 8 * (1 - oracleAccuracy noisyOracle71 truth71) ∧
    (1 : ℚ) < 8 * (47 / 143 : ℚ) ∧
    -- (2) Exact pairwise-independent majority error over all 5041 pairs (beating Chebyshev):
    badAll.card = 81 ∧
    (badAll.card : ℚ) / (Fintype.card (ZMod 71 × ZMod 71) : ℚ) = 81 / 5041 ∧
    (81 / 5041 : ℚ) < (48 / 71 : ℚ) * (1 - 48 / 71) / (35 * (25 / 142) ^ 2) ∧
    8 * ((badAll.card : ℚ) / (Fintype.card (ZMod 71 × ZMod 71) : ℚ)) < 1 / 7 ∧
    -- (3) Exact majority error over 4970 non-degenerate (b ≠ 0) pairs = 29 / 2485:
    badNonZero.card = 58 ∧
    (badNonZero.card : ℚ) / (4970 : ℚ) = 29 / 2485 ∧
    8 * ((badNonZero.card : ℚ) / (4970 : ℚ)) < 1 / 10 := by
  intro X badAll badNonZero
  have hacc := noisyOracle71_accuracy
  have hrew : ∀ ab : ZMod 71 × ZMod 71,
      (2 * probeAgreeSum X noisyOracle71 truth71 ab ≤ (35 : ℚ)) ↔
        (2 * goodVotes71 ab.1.val ab.2.val ≤ 35) := by
    intro ab
    rw [probeAgreeSum71_eq_goodVotes71]
    exact_mod_cast Iff.rfl
  have hall_card : badAll.card = 81 := by
    have heq : badAll =
        Finset.univ.filter (fun ab : ZMod 71 × ZMod 71 => 2 * goodVotes71 ab.1.val ab.2.val ≤ 35) := by
      ext ab; simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrew ab
    rw [heq, badAll71_card]
  have hnz_final : badNonZero.card = 58 := by
    have heq : badNonZero =
        Finset.univ.filter (fun ab : ZMod 71 × ZMod 71 =>
          ab.2 ≠ 0 ∧ 2 * goodVotes71 ab.1.val ab.2.val ≤ 35) := by
      ext ab; simp only [badNonZero, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hb, hle⟩ => ⟨hb, (hrew ab).mp hle⟩, fun ⟨hb, hle⟩ => ⟨hb, (hrew ab).mpr hle⟩⟩
    rw [heq, badNZ71_card]
  have hcard_prod : Fintype.card (ZMod 71 × ZMod 71) = 5041 := by
    rw [Fintype.card_prod, ZMod.card]
  refine ⟨hacc, ?_, by norm_num, hall_card, ?_, by norm_num, ?_, hnz_final, ?_, ?_⟩
  · rw [hacc]; norm_num
  · rw [hall_card, hcard_prod]; norm_num
  · rw [hall_card, hcard_prod]; norm_num
  · rw [hnz_final]; norm_num
  · rw [hnz_final]; norm_num

end PNP.ACGS88NoisyRSABitInversionCore
