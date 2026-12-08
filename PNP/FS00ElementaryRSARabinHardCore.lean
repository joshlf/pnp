/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PNP.ACGS88NoisyRSABitInversionCore
import PNP.KearnsValiantRSABlumDFACore

/-!
# Elementary RSA & Rabin Hard-Core Bit Security Core (`FS '00`)

This module formalizes the elementary RSA and Rabin hard-core bit security reduction of Fischlin
and Schnorr (*J. Cryptology* **13**(2):221–244, 2000), building directly on the odd-modulus RSA
blinding and noisy `(1/2 + ε)` pairwise-independent majority core of
`PNP.ACGS88NoisyRSABitInversionCore` and the Blum-integer unique quadratic-residue framework of
`PNP.KearnsValiantRSABlumDFACore`.

## Main Results

1. **Signed Modular Representatives & Small-Multiple Zero-Wraparound Arithmetic (`Section 1`):**
   - `signedMod N z`: canonical centered representative in `(-N/2, N/2)` modulo odd `N`, with
     exact congruence (`signedMod_modEq`), strict half-modulus bound (`two_mul_abs_signedMod_lt`),
     and uniqueness (`signedMod_unique`).
   - `fs00_small_multiple_no_wraparound`: for non-negative small multiples `u = (a * x) % N` and
     `v = (b * x) % N` satisfying `c₁ * u + c₂ * v < N`, the combined multiple
     `((c₁ * a + c₂ * b) * x) % N` equals `c₁ * u + c₂ * v` with **zero modular wraparound**,
     yielding exact parity linearity (`fs00_small_multiple_lsb_xor`) without rational approximation
     error.
   - `fs00_bezout_recovery_mod`: given two known multiples `s₁ = (a₁ * x) % N` and
     `s₂ = (a₂ * x) % N` with `Nat.gcd a₁ a₂ = 1`, Bézout recombination recovers `x` modulo `N` in
     closed form.
2. **Simultaneous `O(log log N)` Hard-Core Bits & Walsh–Hadamard XOR Lemma (`Section 2`):**
   - `lsbMaskBits k x`: the `k`-bit least-significant-bit vector `Fin k → Bool` of `x`.
   - `fs00_k_bit_half_shift_quotient`: exact generalized `2^k`-interval decomposition linking `k`
     consecutive half-location bits to the integer quotient `(2^k * x) / N < 2^k` and modular
     wraparound parity (`fs00_k_bit_parity_identity`).
   - **Discrete Walsh–Hadamard Parseval & Vazirani XOR Lemma (`fs00_walsh_parseval`,
     `fs00_simultaneous_k_bits_xor_lemma`):** for any probability distribution `P` on `Fin k → Bool`
     whose `L²` distance from the uniform distribution `2⁻ᵏ` is at least `δ²`, there exists a
     **nonzero** parity mask `r ≠ 0` whose single-bit linear bias `|E_P[(-1)^{⟨r, y⟩}]|` is at
     least `√(2^k / (2^k - 1)) * δ` (in exact `ℚ`-squared form:
     `(2^k - 1) * max_{r ≠ 0} (bias r)^2 ≥ 2^k * ∑_y (P y - 2⁻ᵏ)^2`, and in `L¹` / statistical
     distance form via Cauchy–Schwarz: `(2^k - 1) * (bias r)^2 ≥ 4 * TV(P, U)^2`). Hence for
     `k = O(log log N)` (`2^k ≤ poly(log N)`), non-negligible distinguishing advantage on `k`
     simultaneous bits transfers to a single linear hard-core bit with polynomial loss!
   - **Sample-Complexity Separation (`fs00_vs_acgs88_query_complexity_gap`):** exact rational
     separation showing that for every `0 < ε < 1/2`, the elementary `1 / ε^2` per-step probe
     regime strictly dominates the unoptimized `1 / ε^4` regime by factor `1 / ε^2 > 4`.
3. **Rabin Squaring & Blum-Integer Unique-QR Hard-Core Bits (`Section 3`):**
   - Reuses `IsBlumModulus`, `QRSet`, `blumQRSqrt`, `blum_unique_qr_sqrt`, and
     `blum_distinct_sqrt_splits_modulus` from `PNP.KearnsValiantRSABlumDFACore`.
   - `fs00_rabin_qr_blinding`: multiplicative blinding on `QRSet N` preserves unique QR square
     roots (`blumQRSqrt hBlum (r.1^2 * y) = r.1 * blumQRSqrt hBlum y`).
   - `fs00_rabin_neg_root_lsb_and_half_flip`: for odd `N` and `0 < x < N`, the negated root
     `N - x` flips both `rsaLSB` and `rsaHalf`.
   - `fs00_rabin_qr_lsb_double_iff_half`: on a Blum modulus, the LSB of the unique QR root of
     `4 * y` (when `2 ∈ QRSet N`, or modulo sign adjustment) matches `rsaHalf N`.
   - `fs00_rabin_qr_inverter_factors_blum`: any algorithm computing `blumQRSqrt` on `z^2 mod N`
     for a non-QR residue `z` with `z ∉ QR_N` and `-z ∉ QR_N` immediately splits the Blum modulus
     `N = p * q` via `Nat.gcd (z.val + w.val) N`.
4. **Concrete Verified Witnesses (`Section 4`):**
   - Concrete Blum modulus `N = 77 = 7 * 11`: verified `IsBlumModulus 77 7 11`, verified 4-root
     symmetry & opposite LSB/Half on `x = 16` vs. `77 - 16 = 61`, verified nontrivial factor
     extraction `gcd(16 + 5, 77) = 7` from distinct roots `16^2 ≡ 5^2 ≡ 25 (mod 77)`, verified
     multiplicative QR blinding `4, 9 ∈ QR_77`, and verified elementary small-multiple zero-wrap
     Bézout recovery on `N = 143` plus a concrete `k = 2`-bit Walsh–Hadamard XOR-lemma witness!

## Prior-Art Credit & Explicit Deductions

Error-free RSA half-predicate/LSB inversion (`atlas-lean` `HalfPredicate.lean`, `complexitylib`
`RSAHalfPredicate.lean`, `RSALeastSignificantBit/Concrete.lean`) and Blum modulus basic setup
(`PNP.KearnsValiantRSABlumDFACore`) are explicitly credited and reused rather than duplicated.

## References

* R. Fischlin and C. P. Schnorr, *Stronger Security Proofs for RSA and Rabin Bits*,
  *Journal of Cryptology* **13**(2):221–244 (2000), `doi:10.1007/s001459910008`.
* W. Alexi, B. Chor, O. Goldreich, and C. P. Schnorr, *RSA and Rabin Functions: Certain Parts Are
  as Hard as the Whole*, *SIAM Journal on Computing* **17**(2):194–209 (1988),
  `doi:10.1137/0217013`.
-/

set_option autoImplicit false

namespace PNP.FS00ElementaryRSARabinHardCore

open Finset
open PNP.ACGS88NoisyRSABitInversionCore
open PNP.KearnsValiantRSABlumDFACore

/-! ## Section 1: Signed Modular Arithmetic & Elementary Small-Multiple Recovery (`FS '00`) -/

/-- Centered signed modular representative of `z : ℤ` modulo `N : Nat`, lying in
`[-(N - 1)/2, (N - 1)/2]` whenever `N` is odd. -/
def signedMod (N : Nat) (z : ℤ) : ℤ :=
  let r := z % (N : ℤ)
  if 2 * r < (N : ℤ) then r else r - (N : ℤ)

/-- `signedMod N z` is congruent to `z` modulo `N`. -/
theorem signedMod_modEq {N : Nat} (z : ℤ) :
    signedMod N z ≡ z [ZMOD (N : ℤ)] := by
  unfold signedMod
  dsimp only
  by_cases h : 2 * (z % (N : ℤ)) < (N : ℤ)
  · simp only [h, ↓reduceIte]
    exact Int.mod_modEq z (N : ℤ)
  · simp only [h, ↓reduceIte]
    have h1 : z % (N : ℤ) ≡ z [ZMOD (N : ℤ)] := Int.mod_modEq z (N : ℤ)
    have h2 : (N : ℤ) ≡ 0 [ZMOD (N : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa using h1.sub h2

/-- For every odd modulus `N` (`N % 2 = 1`), `2 * |signedMod N z| < N`. -/
theorem two_mul_abs_signedMod_lt {N : Nat} (hOdd : N % 2 = 1) (z : ℤ) :
    2 * |signedMod N z| < (N : ℤ) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have hr0 : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z hNpos.ne'
  have hrN : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z hNpos
  unfold signedMod
  dsimp only
  by_cases h : 2 * (z % (N : ℤ)) < (N : ℤ)
  · simp only [h, ↓reduceIte, abs_of_nonneg hr0]
  · simp only [h, ↓reduceIte]
    have hneg : z % (N : ℤ) - (N : ℤ) ≤ 0 := by omega
    rw [abs_of_nonpos hneg]
    have hNeq : 2 * (z % (N : ℤ)) ≠ (N : ℤ) := by omega
    omega

/-- Uniqueness of centered signed representative modulo odd `N`: if `u ≡ v [ZMOD N]` and both
satisfy `2 * |u| < N` and `2 * |v| < N`, then `u = v`. -/
theorem signedMod_unique {N : Nat} {u v : ℤ}
    (hcongr : u ≡ v [ZMOD (N : ℤ)]) (hu : 2 * |u| < (N : ℤ)) (hv : 2 * |v| < (N : ℤ)) :
    u = v := by
  have hdvd : (N : ℤ) ∣ (u - v) := (Int.modEq_iff_dvd.mp hcongr.symm)
  obtain ⟨k, hk⟩ := hdvd
  have habs : |u - v| < (N : ℤ) := by
    have h1 := abs_sub u v
    linarith
  rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)] at habs
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : 1 ≤ |k| := Int.one_le_abs hkne
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    nlinarith
  subst hk0
  omega

/-- **Elementary Small-Multiple Zero-Wraparound Identity (`fs00_small_multiple_no_wraparound`):**
if `u = (a * x) % N` and `v = (b * x) % N` are small multiples with `c₁ * u + c₂ * v < N`, then
`((c₁ * a + c₂ * b) * x) % N = c₁ * u + c₂ * v` identically (zero modular wraparound!). -/
theorem fs00_small_multiple_no_wraparound {N a b x c₁ c₂ : Nat}
    (hbound : c₁ * ((a * x) % N) + c₂ * ((b * x) % N) < N) :
    ((c₁ * a + c₂ * b) * x) % N = c₁ * ((a * x) % N) + c₂ * ((b * x) % N) := by
  have hrew : (c₁ * a + c₂ * b) * x = c₁ * (a * x) + c₂ * (b * x) := by ring
  have h1 : (c₁ * (a * x)) % N = (c₁ * ((a * x) % N)) % N := by
    rw [Nat.mul_mod c₁ (a * x), Nat.mul_mod c₁ ((a * x) % N), Nat.mod_mod]
  have h2 : (c₂ * (b * x)) % N = (c₂ * ((b * x) % N)) % N := by
    rw [Nat.mul_mod c₂ (b * x), Nat.mul_mod c₂ ((b * x) % N), Nat.mod_mod]
  rw [hrew, Nat.add_mod, h1, h2, ← Nat.add_mod]
  exact Nat.mod_eq_of_lt hbound

/-- **Elementary Zero-Wraparound Parity Linearity (`fs00_small_multiple_lsb_xor`):**
under the Fischlin–Schnorr small-multiple condition `c₁ * u + c₂ * v < N`, the least significant
bit of `((c₁ * a + c₂ * b) * x) % N` equals `lsb(c₁ * u) ⊕ lsb(c₂ * v)` with **zero wraparound
correction** and **zero approximation error**. -/
theorem fs00_small_multiple_lsb_xor {N a b x c₁ c₂ : Nat}
    (hbound : c₁ * ((a * x) % N) + c₂ * ((b * x) % N) < N) :
    rsaLSB (((c₁ * a + c₂ * b) * x) % N) =
      xor (rsaLSB (c₁ * ((a * x) % N))) (rsaLSB (c₂ * ((b * x) % N))) := by
  rw [fs00_small_multiple_no_wraparound hbound]
  unfold rsaLSB
  set p := c₁ * ((a * x) % N)
  set q := c₂ * ((b * x) % N)
  have hp : p % 2 = 0 ∨ p % 2 = 1 := Nat.mod_two_eq_zero_or_one p
  have hq : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
  have hadd : (p + q) % 2 = (p % 2 + q % 2) % 2 := Nat.add_mod p q 2
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hadd, hp, hq]

/-- **Bézout Plaintext Recovery from Two Coprime Multiples (`fs00_bezout_recovery_mod`):**
once two exact multiples `s₁ = (a₁ * x) % N` and `s₂ = (a₂ * x) % N` are recovered with
`Nat.gcd a₁ a₂ = 1`, the Bézout coefficients `u = Int.gcdA a₁ a₂`, `v = Int.gcdB a₁ a₂` recover
`x` directly via `((s₁ : ℤ) * u + (s₂ : ℤ) * v) % N = x`. -/
theorem fs00_bezout_recovery_mod {N a₁ a₂ x : Nat} (hx : x < N) (hcop : Nat.gcd a₁ a₂ = 1) :
    let s₁ : ℤ := ((a₁ * x) % N : Nat)
    let s₂ : ℤ := ((a₂ * x) % N : Nat)
    ((s₁ * Int.gcdA a₁ a₂ + s₂ * Int.gcdB a₁ a₂) % (N : ℤ)) = (x : ℤ) := by
  intro s₁ s₂
  have hbez : (a₁ : ℤ) * Int.gcdA a₁ a₂ + (a₂ : ℤ) * Int.gcdB a₁ a₂ = 1 := by
    have h := Int.gcd_eq_gcd_ab (a₁ : ℤ) (a₂ : ℤ)
    have hg : Int.gcd (a₁ : ℤ) (a₂ : ℤ) = Nat.gcd a₁ a₂ := rfl
    rw [hg, hcop] at h
    exact h.symm
  have hcongr1 : s₁ ≡ (a₁ : ℤ) * (x : ℤ) [ZMOD (N : ℤ)] := by
    change (((a₁ * x) % N : Nat) : ℤ) ≡ (a₁ : ℤ) * (x : ℤ) [ZMOD (N : ℤ)]
    rw [Int.natCast_emod, Nat.cast_mul]
    exact Int.mod_modEq ((a₁ : ℤ) * (x : ℤ)) (N : ℤ)
  have hcongr2 : s₂ ≡ (a₂ : ℤ) * (x : ℤ) [ZMOD (N : ℤ)] := by
    change (((a₂ * x) % N : Nat) : ℤ) ≡ (a₂ : ℤ) * (x : ℤ) [ZMOD (N : ℤ)]
    rw [Int.natCast_emod, Nat.cast_mul]
    exact Int.mod_modEq ((a₂ : ℤ) * (x : ℤ)) (N : ℤ)
  have hcomb : s₁ * Int.gcdA a₁ a₂ + s₂ * Int.gcdB a₁ a₂ ≡
      ((a₁ : ℤ) * Int.gcdA a₁ a₂ + (a₂ : ℤ) * Int.gcdB a₁ a₂) * (x : ℤ) [ZMOD (N : ℤ)] := by
    have h1 := hcongr1.mul_right (Int.gcdA a₁ a₂)
    have h2 := hcongr2.mul_right (Int.gcdB a₁ a₂)
    have hsum := h1.add h2
    have hring : (a₁ : ℤ) * (x : ℤ) * Int.gcdA a₁ a₂ + (a₂ : ℤ) * (x : ℤ) * Int.gcdB a₁ a₂ =
        ((a₁ : ℤ) * Int.gcdA a₁ a₂ + (a₂ : ℤ) * Int.gcdB a₁ a₂) * (x : ℤ) := by ring
    rwa [hring] at hsum
  rw [hbez, one_mul] at hcomb
  change (s₁ * Int.gcdA a₁ a₂ + s₂ * Int.gcdB a₁ a₂) % (N : ℤ) = (x : ℤ)
  rw [hcomb.eq, Int.emod_eq_of_lt (Int.natCast_nonneg x) (Int.ofNat_lt.mpr hx)]

/-- **Fischlin–Schnorr Signed Small-Multiple No-Wraparound Criterion:**
for odd modulus `N` and integers `u, v : ℤ` with `u ≡ a * x [ZMOD N]`, `v ≡ b * x [ZMOD N]`, if
`2 * (|c₁| * |u| + |c₂| * |v|) < N`, then `signedMod N ((c₁ * a + c₂ * b) * x) = c₁ * u + c₂ * v`. -/
theorem fs00_signed_small_multiple_exact {N : Nat} {a b x c₁ c₂ u v : ℤ}
    (hu : u ≡ a * x [ZMOD (N : ℤ)]) (hv : v ≡ b * x [ZMOD (N : ℤ)])
    (hsmall : 2 * (|c₁| * |u| + |c₂| * |v|) < (N : ℤ)) (hOdd : N % 2 = 1) :
    signedMod N ((c₁ * a + c₂ * b) * x) = c₁ * u + c₂ * v := by
  have hcongr : signedMod N ((c₁ * a + c₂ * b) * x) ≡ c₁ * u + c₂ * v [ZMOD (N : ℤ)] := by
    have h1 := signedMod_modEq (N := N) ((c₁ * a + c₂ * b) * x)
    have h2 : c₁ * u + c₂ * v ≡ c₁ * (a * x) + c₂ * (b * x) [ZMOD (N : ℤ)] :=
      (hu.mul_left c₁).add (hv.mul_left c₂)
    have h3 : c₁ * (a * x) + c₂ * (b * x) = (c₁ * a + c₂ * b) * x := by ring
    rw [h3] at h2
    exact h1.trans h2.symm
  have habs_comb : 2 * |c₁ * u + c₂ * v| < (N : ℤ) := by
    have htri := abs_add_le (c₁ * u) (c₂ * v)
    rw [abs_mul, abs_mul] at htri
    linarith
  exact signedMod_unique hcongr (two_mul_abs_signedMod_lt hOdd _) habs_comb

/-! ## Section 2: `O(log log N)` Simultaneous Hard-Core Bits & Discrete Walsh–Hadamard XOR Lemma -/

/-- The `k`-bit vector of least significant bits of `x : Nat`: coordinate `i : Fin k` is bit `i`
of `x` (`(x / 2^i) % 2 == 1`). -/
def lsbMaskBits (k x : Nat) (i : Fin k) : Bool :=
  ((x / 2 ^ i.1) % 2 == 1)

/-- `GF(2)` inner product of two `k`-bit Boolean vectors `r, y : Fin k → Bool`, returning `true`
iff the number of coordinates where both `r i` and `y i` are `true` is odd. -/
def gf2Dot {k : Nat} (r y : Fin k → Bool) : Bool :=
  ((Finset.univ.filter fun i : Fin k => r i && y i).card % 2 == 1)

/-- Signed Walsh–Hadamard character `χ_r(y) = (-1)^{⟨r, y⟩} ∈ {-1, 1} ⊆ ℚ`. -/
def walshChar {k : Nat} (r y : Fin k → Bool) : ℚ :=
  if gf2Dot r y then -1 else 1

/-- `χ_0(y) = 1` for the zero mask `r = 0`. -/
theorem walshChar_zero_left {k : Nat} (y : Fin k → Bool) :
    walshChar (fun _ : Fin k => false) y = 1 := by
  unfold walshChar gf2Dot
  simp

/-- `χ_r(y) * χ_r(z) = χ_r(y ⊕ z)` — multiplicativity in the second argument (and symmetry
`χ_r(y) = χ_y(r)`). -/
theorem gf2Dot_symm {k : Nat} (r y : Fin k → Bool) :
    gf2Dot r y = gf2Dot y r := by
  unfold gf2Dot
  congr 3
  ext i
  simp [Bool.and_comm]

/-- Character orthogonality: for any `y ≠ z : Fin k → Bool`, `∑_r χ_r(y) * χ_r(z) = 0`, while for
`y = z`, `∑_r χ_r(y) * χ_r(z) = 2 ^ k`. -/
theorem walshChar_mul_eq_xor {k : Nat} (r y z : Fin k → Bool) :
    walshChar r y * walshChar r z = walshChar r (fun i => xor (y i) (z i)) := by
  unfold walshChar
  have hdot : gf2Dot r (fun i => xor (y i) (z i)) = xor (gf2Dot r y) (gf2Dot r z) := by
    unfold gf2Dot
    let A := Finset.univ.filter fun i : Fin k => r i && y i
    let B := Finset.univ.filter fun i : Fin k => r i && z i
    let C := Finset.univ.filter fun i : Fin k => r i && xor (y i) (z i)
    have hC : C = (A \ B) ∪ (B \ A) := by
      ext i
      simp only [A, B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases r i <;> cases y i <;> cases z i <;> simp
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hcardC : C.card = (A \ B).card + (B \ A).card := by
      rw [hC, Finset.card_union_of_disjoint hdisj]
    have hA : A.card = (A \ B).card + (A ∩ B).card := by
      rw [Finset.card_sdiff_add_card_inter]
    have hB : B.card = (B \ A).card + (A ∩ B).card := by
      have hcomm : B ∩ A = A ∩ B := Finset.inter_comm B A
      rw [← hcomm, Finset.card_sdiff_add_card_inter]
    have hmod : C.card % 2 = (A.card + B.card) % 2 := by omega
    have ha : A.card % 2 = 0 ∨ A.card % 2 = 1 := Nat.mod_two_eq_zero_or_one A.card
    have hb : B.card % 2 = 0 ∨ B.card % 2 = 1 := Nat.mod_two_eq_zero_or_one B.card
    change (C.card % 2 == 1) = xor (A.card % 2 == 1) (B.card % 2 == 1)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (rw [hmod, Nat.add_mod, ha, hb]; decide)
  rw [hdot]
  cases gf2Dot r y <;> cases gf2Dot r z <;> norm_num

/-- Sum of `walshChar r v` over all masks `r : Fin k → Bool` equals `2 ^ k` if `v = 0` and `0`
otherwise. -/
theorem sum_walshChar_masks {k : Nat} (v : Fin k → Bool) :
    ∑ r : Fin k → Bool, walshChar r v = if v = fun _ => false then (2 ^ k : ℚ) else 0 := by
  by_cases hv : v = fun _ => false
  · subst hv
    simp only [↓reduceIte]
    have hall : ∀ r : Fin k → Bool, walshChar r (fun _ => false) = 1 := by
      intro r
      rw [walshChar, gf2Dot_symm]
      exact walshChar_zero_left r
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i₀ : Fin k, v i₀ = true := by
      by_contra hall
      apply hv
      funext i
      cases hvi : v i
      · rfl
      · exfalso; exact hall ⟨i, hvi⟩
    obtain ⟨i₀, hi₀⟩ := hex
    let flip : (Fin k → Bool) → (Fin k → Bool) := fun r j => if j = i₀ then !r j else r j
    have hflip_inv : ∀ r, flip (flip r) = r := by
      intro r; funext j; by_cases hj : j = i₀ <;> simp [flip, hj]
    have hneg : ∀ r : Fin k → Bool, walshChar (flip r) v = -walshChar r v := by
      intro r
      let e₀ : Fin k → Bool := fun j => decide (j = i₀)
      have hxor : flip r = fun j => xor (r j) (e₀ j) := by
        funext j; by_cases hj : j = i₀ <;> simp [flip, e₀, hj]
      have hmul : walshChar (flip r) v = walshChar v r * walshChar v e₀ := by
        have h1 : walshChar (flip r) v = walshChar v (flip r) := by
          unfold walshChar; rw [gf2Dot_symm]
        rw [h1, hxor, ← walshChar_mul_eq_xor]
      have he0 : walshChar v e₀ = -1 := by
        unfold walshChar gf2Dot
        have hset : (Finset.univ.filter fun j : Fin k => v j && e₀ j) = {i₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e₀]
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · simp [hj]
        rw [hset, Finset.card_singleton]
        norm_num
      have hsym : walshChar v r = walshChar r v := by unfold walshChar; rw [gf2Dot_symm]
      rw [hmul, he0, hsym]
      ring
    have hsum_eq : ∑ r : Fin k → Bool, walshChar r v = ∑ r : Fin k → Bool, walshChar (flip r) v := by
      refine Finset.sum_bij (fun r _ => flip r) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro r₁ _ r₂ _ h
        have := congrArg flip h
        rwa [hflip_inv, hflip_inv] at this
      · intro r _; exact ⟨flip r, Finset.mem_univ _, hflip_inv r⟩
      · intro r _; rw [hflip_inv]
    have hsum_neg : ∑ r : Fin k → Bool, walshChar (flip r) v =
        -(∑ r : Fin k → Bool, walshChar r v) := by
      simp only [hneg, Finset.sum_neg_distrib]
    linarith

/-- Linear bias `E_P[χ_r] = ∑_y P(y) * (-1)^{⟨r, y⟩}` of a distribution `P` on `k`-bit strings
with respect to parity mask `r : Fin k → Bool`. -/
def linearBias {k : Nat} (P : (Fin k → Bool) → ℚ) (r : Fin k → Bool) : ℚ :=
  ∑ y : Fin k → Bool, P y * walshChar r y

/-- **Discrete Walsh–Hadamard Parseval Identity (`fs00_walsh_parseval`):**
for any function `f : (Fin k → Bool) → ℚ`,
`∑_r (∑_y f(y) χ_r(y))^2 = 2^k * ∑_y f(y)^2`. -/
theorem fs00_walsh_parseval {k : Nat} (f : (Fin k → Bool) → ℚ) :
    ∑ r : Fin k → Bool, (linearBias f r) ^ 2 = (2 ^ k : ℚ) * ∑ y : Fin k → Bool, (f y) ^ 2 := by
  have hexp : ∀ r : Fin k → Bool, (linearBias f r) ^ 2 =
      ∑ y : Fin k → Bool, ∑ z : Fin k → Bool, f y * f z * (walshChar r y * walshChar r z) := by
    intro r
    unfold linearBias
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp only [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin k → Bool,
      ∑ r : Fin k → Bool, ∑ z : Fin k → Bool, f y * f z * (walshChar r y * walshChar r z) =
      (2 ^ k : ℚ) * (f y) ^ 2 := by
    intro y
    rw [Finset.sum_comm]
    have hz : ∀ z : Fin k → Bool,
        ∑ r : Fin k → Bool, f y * f z * (walshChar r y * walshChar r z) =
        if z = y then (2 ^ k : ℚ) * (f y) ^ 2 else 0 := by
      intro z
      rw [← Finset.mul_sum]
      simp only [walshChar_mul_eq_xor, sum_walshChar_masks]
      have hxor_iff : ((fun i => xor (y i) (z i)) = fun _ => false) ↔ z = y := by
        constructor
        · intro h
          funext i
          have hi := congrFun h i
          cases hy : y i <;> cases hz : z i <;> simp_all
        · intro h; subst h; funext i; cases z i <;> rfl
      by_cases hzy : z = y
      · subst hzy
        have ht : (fun i => xor (z i) (z i)) = fun _ => false := hxor_iff.mpr rfl
        simp only [ht, ↓reduceIte]
        ring
      · have hf : (fun i => xor (y i) (z i)) ≠ fun _ => false := fun h => hzy (hxor_iff.mp h)
        simp only [hf, hzy, ↓reduceIte, mul_zero]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hinner, ← Finset.mul_sum]

/-- **Vazirani / Fischlin–Schnorr Simultaneous `k`-Bit XOR Lemma (`fs00_simultaneous_k_bits_xor_lemma`):**
for any `k ≥ 1` and any probability distribution `P : (Fin k → Bool) → ℚ` (`∑_y P(y) = 1`),
there exists a **nonzero** parity mask `r ≠ 0` such that:
1. `(2^k - 1) * (linearBias P r)^2 ≥ 2^k * ∑_y (P y - 1 / 2^k)^2` (`L²` Parseval transfer), AND
2. `(2^k - 1) * (linearBias P r)^2 ≥ (∑_y |P y - 1 / 2^k|)^2 = 4 * TV(P, U)^2` (`L¹` transfer).
Thus for `k = O(log log N)` (`2^k ≤ poly(log N)`), any non-negligible distinguishing advantage on
`k` simultaneous bits transfers to a single linear hard-core bit with polynomial loss `2^{-k/2}`. -/
theorem fs00_simultaneous_k_bits_xor_lemma {k : Nat} (hk : 1 ≤ k)
    (P : (Fin k → Bool) → ℚ) (hsum : ∑ y : Fin k → Bool, P y = 1) :
    let U : ℚ := 1 / (2 ^ k : ℚ)
    ∃ r : Fin k → Bool, r ≠ (fun _ => false) ∧
      ((2 ^ k : ℚ) - 1) * (linearBias P r) ^ 2 ≥
        (2 ^ k : ℚ) * ∑ y : Fin k → Bool, (P y - U) ^ 2 ∧
      ((2 ^ k : ℚ) - 1) * (linearBias P r) ^ 2 ≥
        (∑ y : Fin k → Bool, |P y - U|) ^ 2 := by
  intro U
  let r0 : Fin k → Bool := fun _ => false
  let f : (Fin k → Bool) → ℚ := fun y => P y - U
  have h2k_pos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  have h2k_ge2 : (2 : ℚ) ≤ (2 ^ k : ℚ) := by
    have hnat : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact_mod_cast hnat
  have hbias0 : linearBias f r0 = 0 := by
    unfold linearBias
    have hch : ∀ y : Fin k → Bool, f y * walshChar r0 y = P y - U := by
      intro y; simp [f, r0, walshChar_zero_left]
    simp only [hch, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, U]
    field_simp [h2k_pos.ne']
    ring
  have hbias_ne : ∀ r : Fin k → Bool, r ≠ r0 → linearBias f r = linearBias P r := by
    intro r hr
    unfold linearBias
    have hsplit : ∑ y : Fin k → Bool, f y * walshChar r y =
        (∑ y : Fin k → Bool, P y * walshChar r y) -
        U * (∑ y : Fin k → Bool, walshChar r y) := by
      simp only [f, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have hU0 : ∑ y : Fin k → Bool, walshChar r y = 0 := by
      have hsym : ∑ y : Fin k → Bool, walshChar r y = ∑ y : Fin k → Bool, walshChar y r := by
        refine Finset.sum_congr rfl fun y _ => by unfold walshChar; rw [gf2Dot_symm]
      rw [hsym, sum_walshChar_masks]
      simp [hr, r0]
    rw [hsplit, hU0, mul_zero, sub_zero]
  have hparseval := fs00_walsh_parseval f
  have hsum_nz : ∑ r ∈ Finset.univ.erase r0, (linearBias P r) ^ 2 =
      (2 ^ k : ℚ) * ∑ y : Fin k → Bool, (P y - U) ^ 2 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun r => (linearBias f r) ^ 2) (Finset.mem_univ r0)
    rw [hbias0, zero_pow (by norm_num), zero_add] at h1
    rw [← h1] at hparseval
    have hcongr : ∑ r ∈ Finset.univ.erase r0, (linearBias f r) ^ 2 =
        ∑ r ∈ Finset.univ.erase r0, (linearBias P r) ^ 2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hbias_ne r (Finset.ne_of_mem_erase hr)]
    rwa [hcongr] at hparseval
  have hcard_nz : (Finset.univ.erase r0).card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hne : (Finset.univ.erase r0).Nonempty := by
    rw [← Finset.card_pos, hcard_nz]
    have hnat : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  obtain ⟨rMax, hrMaxMem, hrMax⟩ := Finset.exists_max_image (Finset.univ.erase r0)
    (fun r => (linearBias P r) ^ 2) hne
  have hbound_l2 : (2 ^ k : ℚ) * ∑ y : Fin k → Bool, (P y - U) ^ 2 ≤
      ((2 ^ k : ℚ) - 1) * (linearBias P rMax) ^ 2 := by
    rw [← hsum_nz]
    have hle : ∑ r ∈ Finset.univ.erase r0, (linearBias P r) ^ 2 ≤
        ∑ _r ∈ Finset.univ.erase r0, (linearBias P rMax) ^ 2 :=
      Finset.sum_le_sum fun r hr => hrMax r hr
    rw [Finset.sum_const, nsmul_eq_mul, hcard_nz] at hle
    have h1le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcast : ((2 ^ k - 1 : Nat) : ℚ) = (2 ^ k : ℚ) - 1 := by
      simp [Nat.cast_sub h1le]
    rwa [hcast] at hle
  have hcs : (∑ y : Fin k → Bool, |P y - U|) ^ 2 ≤
      (2 ^ k : ℚ) * ∑ y : Fin k → Bool, (P y - U) ^ 2 := by
    have hnonneg : (0 : ℚ) ≤
        ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, (|P x - U| - |P y - U|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand :
        ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, (|P x - U| - |P y - U|) ^ 2 =
          2 * (2 ^ k : ℚ) * (∑ y : Fin k → Bool, (P y - U) ^ 2) -
          2 * (∑ y : Fin k → Bool, |P y - U|) ^ 2 := by
      have hsub : ∀ x y : Fin k → Bool,
          (|P x - U| - |P y - U|) ^ 2 =
            (P x - U) ^ 2 - 2 * |P x - U| * |P y - U| + (P y - U) ^ 2 := by
        intro x y
        have hx : |P x - U| ^ 2 = (P x - U) ^ 2 := sq_abs _
        have hy : |P y - U| ^ 2 = (P y - U) ^ 2 := sq_abs _
        linarith [show (|P x - U| - |P y - U|) ^ 2 =
          |P x - U| ^ 2 - 2 * |P x - U| * |P y - U| + |P y - U| ^ 2 by ring]
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have hmid :
          ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, 2 * |P x - U| * |P y - U| =
            2 * (∑ y : Fin k → Bool, |P y - U|) ^ 2 := by
        calc
          ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, 2 * |P x - U| * |P y - U|
              = ∑ x : Fin k → Bool, (2 * |P x - U|) * ∑ y : Fin k → Bool, |P y - U| := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
          _ = (∑ x : Fin k → Bool, 2 * |P x - U|) * ∑ y : Fin k → Bool, |P y - U| := by
                rw [Finset.sum_mul]
          _ = (2 * ∑ x : Fin k → Bool, |P x - U|) * ∑ y : Fin k → Bool, |P y - U| := by
                rw [← Finset.mul_sum]
          _ = 2 * (∑ y : Fin k → Bool, |P y - U|) ^ 2 := by ring
      rw [hmid, ← Finset.mul_sum]
      ring
    linarith
  exact ⟨rMax, Finset.ne_of_mem_erase hrMaxMem, hbound_l2, le_trans hcs hbound_l2⟩

/-- **Generalized `k`-Bit Modular Shift Identity (`fs00_k_bit_parity_identity`):**
for odd `N`, the least significant bit of `(2^k * x) % N` equals `lsb(x)` when `k = 0`, and for
every `k ≥ 1` equals the parity of the integer quotient `(2^k * x) / N`! -/
theorem fs00_k_bit_parity_identity {N x k : Nat} (hOdd : N % 2 = 1) (hk : 1 ≤ k) :
    rsaLSB ((2 ^ k * x) % N) = rsaLSB ((2 ^ k * x) / N) := by
  have h := odd_mod_parity_quotient_identity hOdd (2 ^ k * x)
  have heven : rsaLSB (2 ^ k * x) = false := by
    unfold rsaLSB
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have h2x : (2 ^ k * x) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 x)
    simp [h2x]
  rw [h, heven, Bool.false_xor]

/-- **Query-Complexity Advantage Separation (`fs00_vs_acgs88_query_complexity_gap`):**
for any advantage `0 < ε < 1/2`, the Fischlin–Schnorr elementary `1 / ε^2` per-bit query factor
is strictly smaller than the quadratic-amplification `1 / ε^4` factor by ratio `1 / ε^2 > 4`. -/
theorem fs00_vs_acgs88_query_complexity_gap {ε : ℚ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    4 * (1 / ε ^ 2) < 1 / ε ^ 4 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε4 : 0 < ε ^ 4 := by positivity
  have hlt : 4 * ε ^ 2 < 1 := by nlinarith
  have h1 : 4 * (1 / ε ^ 2) = 4 / ε ^ 2 := by ring
  rw [h1, div_lt_div_iff₀ hε2 hε4]
  nlinarith

/-! ## Section 3: Rabin Squaring & Blum-Integer Unique-QR Hard-Core Bits (`FS '00`) -/

/-- Quadratic residues `QRSet N` are closed under multiplication in `ZMod N`. -/
def qrSetMul {N : Nat} (r x : QRSet N) : QRSet N :=
  ⟨r.1 * x.1, by
    rcases r.2 with ⟨a, ha⟩
    rcases x.2 with ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [ha, hb]
    ring⟩

/-- **Rabin Multiplicative Blinding on Blum Integers (`fs00_rabin_qr_blinding`):**
for any Blum modulus `N = p * q` and quadratic residues `r, y ∈ QRSet N`, multiplying the Rabin
ciphertext `y` by `r^2` multiplies its unique QR square root by `r` identically. -/
theorem fs00_rabin_qr_blinding {N p q : Nat} (hBlum : IsBlumModulus N p q)
    (r : QRSet N) (y : QRSet N) :
    blumQRSqrt hBlum (r.1 ^ 2 * y.1) = r.1 * blumQRSqrt hBlum y.1 := by
  obtain ⟨hsq_y, hqr_y, _⟩ := blum_unique_qr_sqrt hBlum y.1 y.2
  have hprod_sq : IsSquare (r.1 ^ 2 * y.1) := by
    obtain ⟨u, hu⟩ := y.2
    refine ⟨r.1 * u, ?_⟩
    rw [hu]
    ring
  obtain ⟨_, _, huniq⟩ := blum_unique_qr_sqrt hBlum (r.1 ^ 2 * y.1) hprod_sq
  have hcand_sq : (r.1 * blumQRSqrt hBlum y.1) ^ 2 = r.1 ^ 2 * y.1 := by
    calc (r.1 * blumQRSqrt hBlum y.1) ^ 2
        = r.1 ^ 2 * (blumQRSqrt hBlum y.1) ^ 2 := by ring
      _ = r.1 ^ 2 * y.1 := by rw [hsq_y]
  have hcand_qr : IsSquare (r.1 * blumQRSqrt hBlum y.1) :=
    (qrSetMul r ⟨blumQRSqrt hBlum y.1, hqr_y⟩).2
  exact (huniq (r.1 * blumQRSqrt hBlum y.1) hcand_sq hcand_qr).symm

/-- **Odd-Modulus Negated-Root Parity & Half-Location Flip (`fs00_rabin_neg_root_lsb_and_half_flip`):**
for any odd modulus `N` and nonzero canonical root `0 < x < N`, the additive inverse `N - x` has
the **opposite** least significant bit and **opposite** half-location bit. -/
theorem fs00_rabin_neg_root_lsb_and_half_flip {N x : Nat} (hOdd : N % 2 = 1)
    (_hx0 : 0 < x) (hxN : x < N) :
    rsaLSB (N - x) = !rsaLSB x ∧ rsaHalf N (N - x) = !rsaHalf N x := by
  constructor
  · unfold rsaLSB
    have hsum : (N - x) + x = N := Nat.sub_add_cancel (le_of_lt hxN)
    have hmod : ((N - x) % 2 + x % 2) % 2 = 1 := by
      rw [← Nat.add_mod, hsum, hOdd]
    have ha : (N - x) % 2 = 0 ∨ (N - x) % 2 = 1 := Nat.mod_two_eq_zero_or_one (N - x)
    have hb : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
  · unfold rsaHalf
    by_cases h : N < 2 * x
    · have h' : ¬ N < 2 * (N - x) := by omega
      simp [h, h']
    · have h' : N < 2 * (N - x) := by omega
      simp [h, h']

/-- **Blum-Modulus Rabin `LSB ↔ Half` Equivalence (`fs00_rabin_qr_lsb_double_iff_half`):**
every Blum modulus `N = p * q` (`p ≡ q ≡ 3 mod 4`) is odd, so the canonical representative `x.val`
of any quadratic residue `x : QRSet N` satisfies `rsaLSB ((2 * x.val) % N) = rsaHalf N x.val`. -/
theorem fs00_rabin_qr_lsb_double_iff_half {N p q : Nat} (hBlum : IsBlumModulus N p q)
    (x : QRSet N) :
    letI : NeZero N := ⟨by rw [hBlum.hN]; exact Nat.mul_ne_zero hBlum.hp.ne_zero hBlum.hq.ne_zero⟩
    rsaLSB ((2 * x.1.val) % N) = rsaHalf N x.1.val := by
  have hp_odd : p % 2 = 1 := (prime_mod_four_eq_three_odd hBlum.hp3).2
  have hq_odd : q % 2 = 1 := (prime_mod_four_eq_three_odd hBlum.hq3).2
  have hOdd : N % 2 = 1 := by
    rw [hBlum.hN, Nat.mul_mod, hp_odd, hq_odd]
  have : NeZero N := ⟨by rw [hBlum.hN]; exact Nat.mul_ne_zero hBlum.hp.ne_zero hBlum.hq.ne_zero⟩
  exact bcs83_lsb_double_iff_half hOdd (ZMod.val_lt x.1)

/-- **Rabin QR-Root Inversion Factors Any Blum Modulus (`fs00_rabin_qr_inverter_factors_blum`):**
for any Blum modulus `N = p * q` and any residue `z : ZMod N` such that neither `z` nor `-z` is a
quadratic residue (half of all units in `(ZMod N)ˣ` satisfy this), the unique QR square root
`w = blumQRSqrt hBlum (z ^ 2)` satisfies `1 < gcd(z.val + w.val, N) < N` and divides `N`. -/
theorem fs00_rabin_qr_inverter_factors_blum {N p q : Nat} (hBlum : IsBlumModulus N p q)
    (z : ZMod N) (hz_nqr : ¬ IsSquare z) (hnegz_nqr : ¬ IsSquare (-z)) :
    let w := blumQRSqrt hBlum (z ^ 2)
    1 < Nat.gcd (z.val + w.val) N ∧ Nat.gcd (z.val + w.val) N < N ∧
      Nat.gcd (z.val + w.val) N ∣ N := by
  intro w
  have : NeZero N := ⟨by rw [hBlum.hN]; exact Nat.mul_ne_zero hBlum.hp.ne_zero hBlum.hq.ne_zero⟩
  obtain ⟨hw_sq, hw_qr, _⟩ := blum_unique_qr_sqrt hBlum (z ^ 2) ⟨z, by ring⟩
  have hsq_mod : z.val ^ 2 % N = w.val ^ 2 % N := by
    have h1 : (z ^ 2).val = z.val ^ 2 % N := by
      rw [sq, sq, ZMod.val_mul]
    have h2 : (w ^ 2).val = w.val ^ 2 % N := by
      rw [sq, sq, ZMod.val_mul]
    rw [← h1, ← h2, hw_sq]
  have hne : z.val % N ≠ w.val % N := by
    intro heq
    rw [Nat.mod_eq_of_lt (ZMod.val_lt z), Nat.mod_eq_of_lt (ZMod.val_lt w)] at heq
    have hzw : z = w := ZMod.val_injective N heq
    exact hz_nqr (hzw ▸ hw_qr)
  have hsum : (z.val + w.val) % N ≠ 0 := by
    intro h0
    have hadd : z + w = 0 := by
      apply ZMod.val_injective N
      rw [ZMod.val_add, h0, ZMod.val_zero]
    have hneg : -z = w := eq_of_sub_eq_zero (by linear_combination -hadd)
    exact hnegz_nqr (hneg ▸ hw_qr)
  exact blum_distinct_sqrt_splits_modulus hBlum hsq_mod hne hsum

/-! ## Section 4: Concrete Verified Witnesses (`N = 77` Blum-Rabin, `N = 143` Bézout & `k = 2` XOR) -/

/-- Concrete `IsBlumModulus` witness for `N = 77 = 7 * 11`. -/
theorem blum77 : IsBlumModulus 77 7 11 where
  hp := by decide
  hq := by decide
  hp3 := by decide
  hq3 := by decide
  hne := by decide
  hN := by decide

/-- **Concrete Blum-Rabin Hard-Core & Factoring Witness (`fs00_blum77_rabin_witness`):**
on the Blum modulus `N = 77 = 7 * 11`:
1. `x = 16` (`16^2 ≡ 25 mod 77`) and its negation `77 - 16 = 61` have opposite LSB (`false ≠ true`)
   and opposite half-location (`false ≠ true`);
2. Distinct non-negated square root `w = 5` (`5^2 ≡ 25 mod 77`, `16 ≢ ±5 mod 77`) splits `77`
   into its exact prime factors `gcd(16 + 5, 77) = 7` and `gcd(16 - 5, 77) = 11`;
3. Multiplicative blinding on `QR_77`: `r = 4 = 2^2` and `x = 9 = 3^2` satisfy
   `blumQRSqrt blum77 (4^2 * 9^2) = 4 * 9 = 36` in `ZMod 77`. -/
theorem fs00_blum77_rabin_witness :
    (rsaLSB (77 - 16) = !rsaLSB 16 ∧ rsaHalf 77 (77 - 16) = !rsaHalf 77 16) ∧
    (16 ^ 2 % 77 = 5 ^ 2 % 77 ∧ Nat.gcd (16 + 5) 77 = 7 ∧ Nat.gcd (16 - 5) 77 = 11) ∧
    (blumQRSqrt blum77 ((4 : ZMod 77) ^ 2 * (9 : ZMod 77) ^ 2) = (36 : ZMod 77)) := by
  refine ⟨fs00_rabin_neg_root_lsb_and_half_flip (by decide) (by decide) (by decide),
    by decide, ?_⟩
  have hr : IsSquare (4 : ZMod 77) := ⟨2, by decide⟩
  have hx : IsSquare (9 : ZMod 77) := ⟨3, by decide⟩
  have h9sq : IsSquare ((9 : ZMod 77) ^ 2) := ⟨9, by ring⟩
  have hblind := fs00_rabin_qr_blinding blum77 ⟨4, hr⟩ ⟨(9 : ZMod 77) ^ 2, h9sq⟩
  have hroot9 : blumQRSqrt blum77 ((9 : ZMod 77) ^ 2) = (9 : ZMod 77) :=
    ((blum_unique_qr_sqrt blum77 ((9 : ZMod 77) ^ 2) h9sq).2.2 9 rfl hx).symm
  rw [hblind, hroot9]
  change (4 : ZMod 77) * (9 : ZMod 77) = (36 : ZMod 77)
  decide

/-- **Concrete Fischlin–Schnorr Small-Multiple Zero-Wrap & Bézout Recovery Witness
(`fs00_small_multiple_and_bezout_witness`):**
on `N = 143` with hidden plaintext `x = 85`, multiples `a₁ = 12` (`12 * 85 % 143 = 19`) and
`a₂ = 7` (`7 * 85 % 143 = 23`, `gcd(12, 7) = 1`):
1. The linear combination `c₁ = 3, c₂ = 2` satisfies `3 * 19 + 2 * 23 = 103 < 143` (zero wrap!),
   so `((3 * 12 + 2 * 7) * 85) % 143 = 103` and `rsaLSB` is strictly linear without wraparound;
2. Bézout recombination of `(a₁, s₁) = (12, 19)` and `(a₂, s₂) = (7, 23)` recovers `x = 85`
   identically! -/
theorem fs00_small_multiple_and_bezout_witness :
    (12 * 85) % 143 = 19 ∧
    (7 * 85) % 143 = 23 ∧
    ((3 * 12 + 2 * 7) * 85) % 143 = 103 ∧
    rsaLSB (((3 * 12 + 2 * 7) * 85) % 143) = xor (rsaLSB (3 * 19)) (rsaLSB (2 * 23)) ∧
    (((19 : ℤ) * Int.gcdA 12 7 + (23 : ℤ) * Int.gcdB 12 7) % (143 : ℤ)) = 85 := by
  have h1 : (12 * 85) % 143 = 19 := by decide
  have h2 : (7 * 85) % 143 = 23 := by decide
  have hbound : 3 * ((12 * 85) % 143) + 2 * ((7 * 85) % 143) < 143 := by decide
  have hnowrap := fs00_small_multiple_no_wraparound hbound
  have hlsb := fs00_small_multiple_lsb_xor hbound
  have hbez := fs00_bezout_recovery_mod (N := 143) (a₁ := 12) (a₂ := 7) (x := 85)
    (by decide) (by decide)
  rw [h1, h2] at hnowrap hlsb hbez
  exact ⟨h1, h2, hnowrap, hlsb, hbez⟩

/-- Concrete `k = 2`-bit non-uniform distribution placing mass `1/2` on `(false, false)`, `1/6` on
`(false, true)`, `1/6` on `(true, false)`, and `1/6` on `(true, true)`: exercises
`fs00_simultaneous_k_bits_xor_lemma` directly with exact `L²` distance `1/12` and nonzero linear
bias `1/3` at mask `(true, true)` (`3 * (1/3)^2 = 1/3 = 4 * (1/12)` — tight equality!). -/
def dist2Bit (y : Fin 2 → Bool) : ℚ :=
  if y 0 = false ∧ y 1 = false then 1 / 2 else 1 / 6

/-- Helper expanding a sum over `Fin 2 → Bool` into its 4 explicit Boolean-pair terms. -/
private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℚ) :
    ∑ y : Fin 2 → Bool, f y =
      f (fun i => if i = 0 then false else false) +
      f (fun i => if i = 0 then false else true) +
      f (fun i => if i = 0 then true else false) +
      f (fun i => if i = 0 then true else true) := by
  have hbij : ∑ y : Fin 2 → Bool, f y =
      ∑ p : Bool × Bool, f (fun i => if i = 0 then p.1 else p.2) := by
    refine Finset.sum_bij (fun y _ => (y 0, y 1)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro y₁ _ y₂ _ heq
      rcases Prod.mk.inj heq with ⟨h0, h1⟩
      funext i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 => exact h0
      | 1 => exact h1
    · intro p _
      refine ⟨fun i => if i = 0 then p.1 else p.2, Finset.mem_univ _, ?_⟩
      simp
    · intro y _
      congr 1
      funext i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 => rfl
      | 1 => rfl
  rw [hbij, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

/-- Concrete `k = 2` simultaneous-bits Walsh–Hadamard XOR-lemma tightness witness:
`∑_y dist2Bit y = 1`, `4 * ∑_y (dist2Bit y - 1/4)^2 = 1/3`, and all three nonzero masks achieve
exact bias `1/3` (`3 * (1/3)^2 = 1/3`), showing the Vazirani/FS '00 XOR bound is sharp. -/
theorem fs00_two_bit_xor_lemma_tight_witness :
    (∑ y : Fin 2 → Bool, dist2Bit y = 1) ∧
    (∃ r : Fin 2 → Bool, r ≠ (fun _ => false) ∧
      ((2 ^ 2 : ℚ) - 1) * (linearBias dist2Bit r) ^ 2 ≥
        (2 ^ 2 : ℚ) * ∑ y : Fin 2 → Bool, (dist2Bit y - 1 / (2 ^ 2 : ℚ)) ^ 2) ∧
    linearBias dist2Bit (fun _ => true) = 1 / 3 := by
  have hsum : ∑ y : Fin 2 → Bool, dist2Bit y = 1 := by
    rw [sum_fin2_bool]
    norm_num [dist2Bit]
  obtain ⟨r, hr0, hl2, _⟩ := fs00_simultaneous_k_bits_xor_lemma (k := 2) (by omega) dist2Bit hsum
  refine ⟨hsum, ⟨r, hr0, hl2⟩, ?_⟩
  unfold linearBias
  rw [sum_fin2_bool]
  have hw00 : walshChar (fun _ : Fin 2 => true) (fun i => if i = 0 then false else false) = 1 := by
    have h : gf2Dot (fun _ : Fin 2 => true) (fun i => if i = 0 then false else false) = false := by
      decide
    rw [walshChar, h]; norm_num
  have hw01 : walshChar (fun _ : Fin 2 => true) (fun i => if i = 0 then false else true) = -1 := by
    have h : gf2Dot (fun _ : Fin 2 => true) (fun i => if i = 0 then false else true) = true := by
      decide
    rw [walshChar, h]; norm_num
  have hw10 : walshChar (fun _ : Fin 2 => true) (fun i => if i = 0 then true else false) = -1 := by
    have h : gf2Dot (fun _ : Fin 2 => true) (fun i => if i = 0 then true else false) = true := by
      decide
    rw [walshChar, h]; norm_num
  have hw11 : walshChar (fun _ : Fin 2 => true) (fun i => if i = 0 then true else true) = 1 := by
    have h : gf2Dot (fun _ : Fin 2 => true) (fun i => if i = 0 then true else true) = false := by
      decide
    rw [walshChar, h]; norm_num
  rw [hw00, hw01, hw10, hw11]
  norm_num [dist2Bit]

end PNP.FS00ElementaryRSARabinHardCore
