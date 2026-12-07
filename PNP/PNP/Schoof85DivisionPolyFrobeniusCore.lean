/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Schoof (1985): Division Polynomials, the `ℓ = 2` Branch, and Hasse-Window CRT

This module formalizes the arithmetic skeleton of René Schoof's deterministic polynomial-time
point-counting algorithm for elliptic curves over prime fields:

- R. Schoof, *"Elliptic Curves over Finite Fields and the Computation of Square Roots mod p"*,
  *Mathematics of Computation* 44(170):483–494 (1985), `doi:10.1090/s0025-5718-1985-0777280-6`.
- R. Schoof, *"Counting Points on Elliptic Curves over Finite Fields"*, *Journal de Théorie des
  Nombres de Bordeaux* 7(1):219–254 (1995), `doi:10.5802/jtnb.142`.
- N. D. Elkies, *"Elliptic and Modular Curves over Finite Fields and Related Computational
  Issues"*, *AMS/IP Studies in Advanced Mathematics* 7:21–76 (1998), `doi:10.1090/amsip/007/03`
  (the heuristic Schoof–Elkies–Atkin speed-up, recorded here only as a contrast).

Schoof computes the Frobenius trace `t = p + 1 - #E(𝔽_p)` of `E : y² = x³ + A x + B` by
determining `t mod ℓ` for many small primes `ℓ ≠ p` (from the characteristic identity
`π² - t π + p = 0` acting on the `ℓ`-torsion, i.e. inside `𝔽_p[X] / (f_ℓ)`), and then recovering
`t` by the Chinese Remainder Theorem from the Hasse window `t² ≤ 4p`.

## Contents

1. **Short Weierstrass curves (`shortW`)** over any commutative ring, the discriminant
   `Δ = -16 (4A³ + 27B²)` (`shortW_Δ`), and the explicit affine equation (`shortW_equation_iff`).
2. **Affine point counts over finite fields** (`affinePoints`, `pointCount`, `frobTrace`), the exact
   square-root fibre count (`card_sqrtSet`), and the fibre decomposition of the affine count.
3. **The distinct `ℓ = 2` branch (`schoof_ell_two_parity`)**: for `char F ≠ 2` and nonzero
   discriminant, `t` is even iff the cubic `x³ + A x + B` has a root in `F`; over `ZMod p` this is
   equivalent to `gcd(X^p - X, X³ + A X + B) ≠ 1` (`schoof_ell_two_gcd`). The discriminant guard is
   sharp (`singular_parity_trap_five`).
4. **Mathlib group-law bridge**: `#E(F) = Nat.card` of the Mathlib point group
   (`natCard_point_eq_pointCount`) and the Frobenius characteristic identity on rational points,
   `(q + 1 - t) • P = 0` (`frobenius_identity_on_rational_points`).
5. **Division polynomials and the `ℓ ≠ p` guard**: for odd primes `ℓ`, the `ℓ`-division polynomial
   over `ZMod p` has full degree `(ℓ² - 1) / 2` iff `ℓ ≠ p` (`natDegree_preΨ'_eq_iff_ne`), and the
   degree collapses at `ℓ = p = 5` for every curve (`ell_eq_p_degree_trap_five`).
6. **Hasse-window CRT reconstruction**: uniqueness of `t` from residues modulo pairwise coprime
   moduli with `(∏ ℓ)² > 16 p` (`hasse_window_crt_unique`), a computable recovery procedure with a
   correctness theorem (`recoverTrace_eq_some`), and an explicit supply of `≤ log₄ p + 4` auxiliary
   primes `ℓ ≠ p` (`exists_schoof_prime_set`).
7. **Concrete `decide` witnesses**: point counts, `ℓ = 2` parity checks, the singular parity trap
   at `p = 5`, bounded exhaustive Hasse checks over `𝔽₅` and `𝔽₇`, and a CRT recovery example,
   stated over `ZMod p`; the residue-level reference versions (`choice_free_schoof_witnesses`) and
   the computable degree check of the `5`-division polynomial over `𝔽₅`, `𝔽₇`, and `𝔽₁₁`
   (`refPsi5_degree_witnesses`) are checked without `Classical.choice`.

## Honest Scope Notes

- **Prior mechanizations credited and excluded.** Mathlib already defines division polynomials
  and their degrees (`Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.*`), which this
  module reuses rather than re-deriving. The repositories
  `https://github.com/facebookresearch/atlas-lean` (`EllipticCurve/{DivisionPolynomial*,
  FrobeniusTrace, TorsionReductionFrobenius, HasseBound, PointCount}.lean`) and
  `https://github.com/cslib-community/cslib-frontier` (`EllipticCurve/Hasse.lean`, together with the
  deterministic `AKS/*` development of `PRIMES ∈ P`) mechanize the Hasse bound, Frobenius traces,
  and AKS. None of that material is duplicated here: the Hasse bound `t² ≤ 4p` enters this module
  only as an explicit hypothesis (with bounded exhaustive checks for `p ∈ {5, 7}`), and AKS is
  out of scope.
- **What is not proved.** The Frobenius identity `π² - t π + p = 0` on the full `ℓ`-torsion (an
  identity in `𝔽_p[X, Y] / (f_ℓ, Y² - X³ - A X - B)`) is not proved; it is proved only on rational
  points, where `π` acts trivially. The `O(log⁸ p)` bit-complexity bound of Schoof (1985) is
  recorded as documentation of the cost model; formally we prove the supporting counts (number of
  auxiliary primes `O(log p)` and the degree `(ℓ² - 1) / 2` of the torsion-ideal modulus).
- **Foundations.** All theorems use only `propext`, `Classical.choice`, and `Quot.sound`; the
  concrete witnesses are checked by `decide`. Witnesses stated over `ZMod p` inherit
  `Classical.choice` from library instances, so the residue-level references are provided as
  choice-free counterparts.
-/

namespace PNP.Schoof85

open Polynomial

/-! ## Section 1: Short Weierstrass Curves -/

section ShortWeierstrass

variable {R : Type*} [CommRing R]

/-- The short Weierstrass curve `y² = x³ + A x + B` as a Mathlib `WeierstrassCurve`
(`a₁ = a₂ = a₃ = 0`, `a₄ = A`, `a₆ = B`). -/
def shortW (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

/-- The discriminant `-16 (4 A³ + 27 B²)` of the short Weierstrass curve `y² = x³ + A x + B`. -/
def shortDisc (A B : R) : R :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- The Mathlib discriminant of `shortW A B` is the classical `-16 (4 A³ + 27 B²)`. -/
theorem shortW_Δ (A B : R) : (shortW A B).Δ = shortDisc A B := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, shortW, shortDisc]
  ring

/-- The affine equation of `shortW A B` is `y² = x³ + A x + B`. -/
theorem shortW_equation_iff (A B x y : R) :
    (shortW A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [shortW, zero_mul, add_zero]

/-- A nonzero discriminant forces the classical factor `4 A³ + 27 B²` to be nonzero. -/
theorem fourA3_add_27B2_ne_zero_of_disc {A B : R} (h : shortDisc A B ≠ 0) :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  intro h0
  apply h
  simp [shortDisc, h0]

/-- The admissibility guards for one Schoof modulus: `p` is a prime `> 3`, the curve is
nonsingular, and the auxiliary modulus `ℓ` is a prime different from the characteristic `p`. -/
structure IsSchoofAdmissible (p ℓ : ℕ) (A B : ZMod p) : Prop where
  -- The characteristic is prime.
  prime_p : p.Prime
  -- The characteristic exceeds `3`, so the short Weierstrass form is fully general.
  three_lt_p : 3 < p
  -- The curve is nonsingular.
  disc_ne_zero : shortDisc A B ≠ 0
  -- The auxiliary modulus is prime.
  prime_ell : ℓ.Prime
  -- The auxiliary modulus differs from the characteristic.
  ell_ne_p : ℓ ≠ p

end ShortWeierstrass

/-! ## Section 2: Affine Point Counts over Finite Fields -/

section CountingDefs

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]

/-- The right-hand side `x³ + A x + B` of the short Weierstrass equation. -/
def cubicRHS (A B x : F) : F :=
  x ^ 3 + A * x + B

/-- The square roots of `c` in `F`. -/
def sqrtSet (c : F) : Finset F :=
  Finset.univ.filter (fun y => y ^ 2 = c)

/-- The affine `F`-rational points of `y² = x³ + A x + B`. -/
def affinePoints (A B : F) : Finset (F × F) :=
  Finset.univ.filter (fun xy => xy.2 ^ 2 = cubicRHS A B xy.1)

/-- The number of `F`-rational points `#E(F)`, including the point at infinity. -/
def pointCount (A B : F) : ℕ :=
  (affinePoints A B).card + 1

/-- The Frobenius trace `t = q + 1 - #E(F)` where `q = |F|`. -/
def frobTrace (A B : F) : ℤ :=
  (Fintype.card F : ℤ) + 1 - pointCount A B

/-- The roots in `F` of the cubic `x³ + A x + B`. -/
def cubicRoots (A B : F) : Finset F :=
  Finset.univ.filter (fun x => cubicRHS A B x = 0)

end CountingDefs

section Counting

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- Two field elements square to the same value iff they agree up to sign. -/
theorem sq_eq_sq_iff' {a b : F} : a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b :=
  sq_eq_sq_iff_eq_or_eq_neg

/-- Exact square-root count in a field of characteristic `≠ 2`: `1` root of `0`, `2` roots of a
nonzero square, and `0` roots of a non-square. -/
theorem card_sqrtSet (h2 : (2 : F) ≠ 0) (c : F) :
    (sqrtSet c).card = if c = 0 then 1 else if ∃ y : F, y ^ 2 = c then 2 else 0 := by
  by_cases hc : c = 0
  · subst hc
    have : sqrtSet (0 : F) = {0} := by
      ext y
      simp [sqrtSet]
    simp [this]
  · simp only [hc, ↓reduceIte]
    by_cases hex : ∃ y : F, y ^ 2 = c
    · simp only [hex, ↓reduceIte]
      obtain ⟨y0, hy0⟩ := hex
      have hy0ne : y0 ≠ 0 := by
        rintro rfl
        exact hc (by simpa using hy0.symm)
      have hne : y0 ≠ -y0 := by
        intro h
        apply hy0ne
        have h2y : (2 : F) * y0 = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2y).resolve_left h2
      have hset : sqrtSet c = {y0, -y0} := by
        ext y
        simp only [sqrtSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hy0]
        exact sq_eq_sq_iff'
      rw [hset, Finset.card_pair hne]
    · simp only [hex, ↓reduceIte]
      push Not at hex
      have hset : sqrtSet c = ∅ := by
        ext y
        simp [sqrtSet, hex y]
      simp [hset]

/-- Every element of a field has at most two square roots. -/
theorem card_sqrtSet_le_two (h2 : (2 : F) ≠ 0) (c : F) : (sqrtSet c).card ≤ 2 := by
  rw [card_sqrtSet h2]
  split_ifs <;> omega

/-- Fibre decomposition: `#{(x, y) : y² = x³ + A x + B} = ∑ₓ #{y : y² = x³ + A x + B}`. -/
theorem card_affinePoints_eq_sum (A B : F) :
    (affinePoints A B).card = ∑ x : F, (sqrtSet (cubicRHS A B x)).card := by
  rw [affinePoints, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sqrtSet, Finset.card_filter]

/-- Trivial point bound: `#E(F) ≤ 2 |F| + 1`. -/
theorem pointCount_le (h2 : (2 : F) ≠ 0) (A B : F) : pointCount A B ≤ 2 * Fintype.card F + 1 := by
  unfold pointCount
  rw [card_affinePoints_eq_sum]
  have : ∑ x : F, (sqrtSet (cubicRHS A B x)).card ≤ ∑ _x : F, 2 :=
    Finset.sum_le_sum fun x _ => card_sqrtSet_le_two h2 _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  omega

/-- Parity of the affine count: it agrees modulo `2` with the number of roots of the cubic,
since the involution `y ↦ -y` pairs off all points with `y ≠ 0`. -/
theorem affinePoints_card_parity (h2 : (2 : F) ≠ 0) (A B : F) :
    ∃ J : ℕ, (affinePoints A B).card = (cubicRoots A B).card + 2 * J := by
  have hfib : ∀ c : F, ∃ j : ℕ, (sqrtSet c).card = (if c = 0 then 1 else 0) + 2 * j := by
    intro c
    rw [card_sqrtSet h2]
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    · by_cases hex : ∃ y : F, y ^ 2 = c
      · exact ⟨1, by simp [hc, hex]⟩
      · exact ⟨0, by simp [hc, hex]⟩
  choose j hj using hfib
  refine ⟨∑ x : F, j (cubicRHS A B x), ?_⟩
  rw [card_affinePoints_eq_sum, Finset.mul_sum, cubicRoots, Finset.card_filter,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => hj _

omit [Fintype F] [DecidableEq F] in
/-- Two distinct roots `a ≠ b` of `x³ + A x + B` determine the full factorization
`(x - a)(x - b)(x + a + b)`. -/
theorem cubic_factor_of_two_roots {A B a b : F} (hab : a ≠ b) (ha : cubicRHS A B a = 0)
    (hb : cubicRHS A B b = 0) :
    A = -(a ^ 2 + a * b + b ^ 2) ∧ B = a * b * (a + b) ∧
      ∀ d : F, cubicRHS A B d = (d - a) * (d - b) * (d + a + b) := by
  unfold cubicRHS at ha hb ⊢
  have h1 : (a - b) * (a ^ 2 + a * b + b ^ 2 + A) = 0 := by linear_combination ha - hb
  have hA0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hab)
  have hA : A = -(a ^ 2 + a * b + b ^ 2) := by linear_combination hA0
  have hB : B = a * b * (a + b) := by linear_combination ha - a * hA0
  exact ⟨hA, hB, fun d => by linear_combination d * hA0 + hB⟩

omit [Fintype F] [DecidableEq F] in
/-- The discriminant identity `4A³ + 27B² = -((a - b)(2a + b)(a + 2b))²` for the cubic
`(x - a)(x - b)(x + a + b)`. -/
theorem disc_of_two_roots {A B a b : F} (hA : A = -(a ^ 2 + a * b + b ^ 2))
    (hB : B = a * b * (a + b)) :
    4 * A ^ 3 + 27 * B ^ 2 = -((a - b) * (2 * a + b) * (a + 2 * b)) ^ 2 := by
  subst hA hB
  ring

/-- With nonzero `4A³ + 27B²`, the cubic `x³ + A x + B` has an odd number of roots in `F` iff it
has a root at all (the root count lies in `{0, 1, 3}`). -/
theorem odd_card_cubicRoots_iff {A B : F} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Odd (cubicRoots A B).card ↔ (cubicRoots A B).Nonempty := by
  constructor
  · intro h
    rw [Finset.nonempty_iff_ne_empty]
    rintro he
    rw [he] at h
    simp at h
  · rintro ⟨a, ha⟩
    have ha' : cubicRHS A B a = 0 := by simpa [cubicRoots] using ha
    by_cases hb : ∃ b ∈ cubicRoots A B, b ≠ a
    · obtain ⟨b, hbm, hba⟩ := hb
      have hb' : cubicRHS A B b = 0 := by simpa [cubicRoots] using hbm
      obtain ⟨hA, hB, hfac⟩ := cubic_factor_of_two_roots (Ne.symm hba) ha' hb'
      have hd := disc_of_two_roots hA hB
      have hprod : (a - b) * (2 * a + b) * (a + 2 * b) ≠ 0 := by
        intro h0
        apply hdisc
        rw [hd, h0]
        ring
      have h1 : 2 * a + b ≠ 0 := fun h => hprod (by rw [h]; ring)
      have h2' : a + 2 * b ≠ 0 := fun h => hprod (by rw [h]; ring)
      have hca : -a - b ≠ a := fun h => h1 (by linear_combination -h)
      have hcb : -a - b ≠ b := fun h => h2' (by linear_combination -h)
      have hset : cubicRoots A B = {a, b, -a - b} := by
        ext d
        simp only [cubicRoots, Finset.mem_filter, Finset.mem_univ, true_and, hfac d,
          Finset.mem_insert, Finset.mem_singleton, mul_eq_zero, sub_eq_zero]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by linear_combination h))
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (by rw [h]; ring)
      rw [hset, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hcb)]
      · decide
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hba, Ne.symm hca⟩
    · push Not at hb
      have hset : cubicRoots A B = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, hb⟩
      rw [hset, Finset.card_singleton]
      decide

/-! ## Section 3: The Distinct `ℓ = 2` Branch -/

/-- **Schoof's `ℓ = 2` branch (`schoof_ell_two_parity`).** Over a finite field of odd order and
characteristic `≠ 2`, for a nonsingular curve `y² = x³ + A x + B`, the Frobenius trace is even iff
the cubic `x³ + A x + B` has an `F`-rational root (equivalently, `E(F)` has a point of order `2`). -/
theorem schoof_ell_two_parity (h2 : (2 : F) ≠ 0) (hq : Odd (Fintype.card F)) (A B : F)
    (hdisc : shortDisc A B ≠ 0) :
    Even (frobTrace A B) ↔ ∃ x : F, cubicRHS A B x = 0 := by
  obtain ⟨J, hJ⟩ := affinePoints_card_parity h2 A B
  have hd := fourA3_add_27B2_ne_zero_of_disc hdisc
  have key : Even (frobTrace A B) ↔ Odd (cubicRoots A B).card := by
    unfold frobTrace pointCount
    rw [hJ]
    push_cast
    have hrw : (Fintype.card F : ℤ) + 1 - ((cubicRoots A B).card + 2 * J + 1) =
        (Fintype.card F : ℤ) - (cubicRoots A B).card - 2 * J := by ring
    rw [hrw]
    have hq' : Odd (Fintype.card F : ℤ) := by exact_mod_cast hq
    rcases Nat.even_or_odd (cubicRoots A B).card with he | ho
    · have he' : Even ((cubicRoots A B).card : ℤ) := by exact_mod_cast he
      have hodd : Odd ((Fintype.card F : ℤ) - (cubicRoots A B).card - 2 * J) :=
        (hq'.sub_even he').sub_even (even_two_mul _)
      constructor
      · intro hev
        exact absurd hev (Int.not_even_iff_odd.mpr hodd)
      · intro hor
        exact absurd he (Nat.not_even_iff_odd.mpr hor)
    · have ho' : Odd ((cubicRoots A B).card : ℤ) := by exact_mod_cast ho
      exact ⟨fun _ => ho, fun _ => (hq'.sub_odd ho').sub (even_two_mul _)⟩
  rw [key, odd_card_cubicRoots_iff hd]
  simp [Finset.Nonempty, cubicRoots]

end Counting

/-- **`ℓ = 2` branch over `ZMod p`.** For an odd prime `p` and a nonsingular curve, the trace is
even iff `x³ + A x + B` has a root in `𝔽_p`. -/
theorem schoof_ell_two_parity_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (A B : ZMod p)
    (hdisc : shortDisc A B ≠ 0) :
    Even (frobTrace A B) ↔ ∃ x : ZMod p, cubicRHS A B x = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have hp := (Fact.out : p.Prime)
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hp2 h1
  have hq : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]
    exact (Fact.out : p.Prime).odd_of_ne_two hp2
  exact schoof_ell_two_parity h2 hq A B hdisc

/-- **Gcd form of the `ℓ = 2` test (`schoof_ell_two_gcd`).** Over `ZMod p`, the cubic
`X³ + A X + B` fails to be coprime to `X^p - X` (i.e. `gcd(X^p - X, X³ + A X + B) ≠ 1`) iff it has
a root in `𝔽_p`. -/
theorem schoof_ell_two_gcd {p : ℕ} [Fact p.Prime] (A B : ZMod p) :
    ¬ IsCoprime (X ^ p - X : (ZMod p)[X]) (X ^ 3 + C A * X + C B) ↔
      ∃ x : ZMod p, cubicRHS A B x = 0 := by
  set g : (ZMod p)[X] := X ^ 3 + C A * X + C B with hg
  have heval : ∀ x : ZMod p, g.eval x = cubicRHS A B x := by
    intro x
    simp [hg, cubicRHS]
  have hfrob : ∀ x : ZMod p, (X ^ p - X : (ZMod p)[X]).eval x = 0 := by
    intro x
    simp [ZMod.pow_card]
  constructor
  · intro hnc
    classical
    have hgcd : ¬ IsUnit (EuclideanDomain.gcd (X ^ p - X : (ZMod p)[X]) g) := by
      rwa [EuclideanDomain.gcd_isUnit_iff]
    have hne : (X ^ p - X : (ZMod p)[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt
    have hgcd0 : EuclideanDomain.gcd (X ^ p - X : (ZMod p)[X]) g ≠ 0 := by
      intro h0
      exact hne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hsplit : Splits (X ^ p - X : (ZMod p)[X]) := by
      have := FiniteField.splits_X_pow_card_sub_X (p := p) (K := ZMod p)
      simpa [ZMod.card] using this
    have hsg : Splits (EuclideanDomain.gcd (X ^ p - X : (ZMod p)[X]) g) :=
      hsplit.of_dvd hne (EuclideanDomain.gcd_dvd_left _ _)
    have hdeg : (EuclideanDomain.gcd (X ^ p - X : (ZMod p)[X]) g).degree ≠ 0 := by
      intro hd
      exact hgcd (Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
    obtain ⟨x, hx⟩ := hsg.exists_eval_eq_zero hdeg
    refine ⟨x, ?_⟩
    rw [← heval]
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right (X ^ p - X : (ZMod p)[X]) g
    rw [hq, eval_mul, hx, zero_mul]
  · rintro ⟨x, hx⟩ hcop
    have hd1 : (X - C x) ∣ (X ^ p - X : (ZMod p)[X]) := by
      rw [dvd_iff_isRoot]
      exact hfrob x
    have hd2 : (X - C x) ∣ g := by
      rw [dvd_iff_isRoot, IsRoot, heval]
      exact hx
    have hu := hcop.isUnit_of_dvd' hd1 hd2
    have := Polynomial.degree_eq_zero_of_isUnit hu
    rw [degree_X_sub_C] at this
    exact absurd this (by decide)

/-! ## Section 4: Mathlib Group-Law Bridge and Frobenius on Rational Points -/

section GroupBridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Point-count bridge (`natCard_point_eq_pointCount`).** For a nonsingular short Weierstrass
curve, the cardinality of the Mathlib point group `E(F)` equals `pointCount A B`. -/
theorem natCard_point_eq_pointCount (A B : F) (hdisc : shortDisc A B ≠ 0) :
    Nat.card (shortW A B).toAffine.Point = pointCount A B := by
  have hΔ : (shortW A B).toAffine.Δ ≠ 0 := by
    change (shortW A B).Δ ≠ 0
    rw [shortW_Δ]
    exact hdisc
  have e1 := (shortW A B).toAffine.nonsingularPointEquiv
  have e2 : {xy : F × F // (shortW A B).toAffine.Nonsingular xy.1 xy.2} ≃
      {xy : F × F // xy ∈ affinePoints A B} := by
    refine Equiv.subtypeEquivRight fun xy => ?_
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      shortW_equation_iff]
    rw [affinePoints, Finset.mem_filter_univ]
    rfl
  rw [Nat.card_congr e1]
  change Nat.card (Option _) = _
  rw [Nat.card_congr (Equiv.optionCongr e2), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_coe]
  rfl

/-- **Frobenius characteristic identity on rational points
(`frobenius_identity_on_rational_points`).** On `E(F)` the Frobenius endomorphism `π` is the
identity, so `π² - t π + q = 1 - t + q` acts as multiplication by `q + 1 - t = #E(F)`, which
annihilates every rational point by Lagrange's theorem. -/
theorem frobenius_identity_on_rational_points (A B : F) (hdisc : shortDisc A B ≠ 0)
    (P : (shortW A B).toAffine.Point) :
    ((Fintype.card F : ℤ) + 1 - frobTrace A B) • P = 0 := by
  have h : (Fintype.card F : ℤ) + 1 - frobTrace A B =
      ((Nat.card (shortW A B).toAffine.Point : ℕ) : ℤ) := by
    rw [natCard_point_eq_pointCount A B hdisc]
    unfold frobTrace
    ring
  rw [h, natCast_zsmul]
  exact card_nsmul_eq_zero'

end GroupBridge

/-! ## Section 5: Division Polynomials and the `ℓ ≠ p` Guard -/

/-- **Full-degree criterion (`natDegree_preΨ'_eq_iff_ne`).** For primes `p` and odd `ℓ`, the
`ℓ`-division polynomial `f_ℓ` (Mathlib's `preΨ' ℓ`) of any Weierstrass curve over `ZMod p` has the
full degree `(ℓ² - 1) / 2` iff `ℓ ≠ p`. At `ℓ = p` its leading coefficient `ℓ` vanishes and the
degree collapses, which is why Schoof's algorithm must skip `ℓ = p`. -/
theorem natDegree_preΨ'_eq_iff_ne {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (W : WeierstrassCurve (ZMod p)) :
    (W.preΨ' ℓ).natDegree = (ℓ ^ 2 - 1) / 2 ↔ ℓ ≠ p := by
  have hne : ¬ Even ℓ := by
    rw [hℓ.even_iff]
    exact hodd
  have hp := (Fact.out : p.Prime)
  constructor
  · intro hdeg hlp
    have hcast : (ℓ : ZMod p) = 0 := by
      rw [hlp]
      exact ZMod.natCast_self p
    have hcoeff := W.coeff_preΨ' ℓ
    simp only [hne, ↓reduceIte] at hcoeff
    rw [hcast] at hcoeff
    have hlead : (W.preΨ' ℓ).leadingCoeff = 0 := by
      rw [leadingCoeff, hdeg]
      exact hcoeff
    have hzero : W.preΨ' ℓ = 0 := leadingCoeff_eq_zero.mp hlead
    rw [hzero, natDegree_zero] at hdeg
    have h3 : 3 ≤ ℓ := by
      rcases hℓ.eq_two_or_odd' with h | h
      · exact absurd h hodd
      · have := hℓ.two_le
        rcases h with ⟨k, hk⟩
        omega
    have : 4 ≤ (ℓ ^ 2 - 1) / 2 := by
      have : 9 ≤ ℓ ^ 2 := by nlinarith
      omega
    omega
  · intro hlp
    have hcast : (ℓ : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      rcases (Nat.dvd_prime hℓ).mp hdvd with h | h
      · exact hp.one_lt.ne' h
      · exact hlp h.symm
    rw [W.natDegree_preΨ' hcast]
    simp [hne]

/-- Explicit form of the `5`-division polynomial: `f₅ = preΨ₄ · Ψ₂Sq² - Ψ₃³`. -/
theorem preΨ'_five {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.preΨ' 5 = W.preΨ₄ * W.Ψ₂Sq ^ 2 - W.Ψ₃ ^ 3 := by
  simpa using W.preΨ'_odd 0

/-- **The `ℓ = p` sharpness trap at `p = 5` (`ell_eq_p_degree_trap_five`).** For every Weierstrass
curve over `𝔽₅`, the `5`-division polynomial has degree strictly below the generic value `12`. -/
theorem ell_eq_p_degree_trap_five (W : WeierstrassCurve (ZMod 5)) :
    (W.preΨ' 5).natDegree < 12 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hle := W.natDegree_preΨ'_le 5
  have hne : ¬ Even 5 := by decide
  simp only [hne, ↓reduceIte] at hle
  have hiff := natDegree_preΨ'_eq_iff_ne (p := 5) (ℓ := 5) (by norm_num) (by norm_num) W
  have hneq : (W.preΨ' 5).natDegree ≠ 12 := fun h => (hiff.mp (by simpa using h)) rfl
  have : (5 ^ 2 - 1) / 2 = 12 := by norm_num
  omega

/-- **Full degree away from the characteristic.** Over `𝔽₇`, the `5`-division polynomial of every
Weierstrass curve has the generic degree `12`. -/
theorem preΨ'_five_full_degree_seven (W : WeierstrassCurve (ZMod 7)) :
    (W.preΨ' 5).natDegree = 12 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := (natDegree_preΨ'_eq_iff_ne (p := 7) (ℓ := 5) (by norm_num) (by norm_num) W).mpr
    (by norm_num)
  simpa using this

/-! ## Section 6: Computable Reference Division Polynomials -/

/-- Reduce an integer modulo `p` to a natural-number residue. -/
def zm (p : ℕ) (z : ℤ) : ℕ :=
  (z % (p : ℤ)).toNat

/-- Coefficient-wise sum of dense coefficient lists modulo `p` (constant term first). -/
def lAdd (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (· % p)
  | a, [] => a.map (· % p)
  | x :: a, y :: b => (x + y) % p :: lAdd p a b

/-- Coefficient-wise negation modulo `p`. -/
def lNeg (p : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => (p - x % p) % p)

/-- Scalar multiple modulo `p`. -/
def lScale (p c : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => c * x % p)

/-- Product of dense coefficient lists modulo `p` (schoolbook convolution). -/
def lMul (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: a, b => lAdd p (lScale p x b) (0 :: lMul p a b)

/-- Difference of dense coefficient lists modulo `p`. -/
def lSub (p : ℕ) (a b : List ℕ) : List ℕ :=
  lAdd p a (lNeg p b)

/-- Degree of a dense coefficient list (index of the last nonzero coefficient; `0` if none). -/
def lDeg : List ℕ → ℕ
  | [] => 0
  | _ :: a => if a.all (· = 0) then 0 else lDeg a + 1

/-- Computable `Ψ₂Sq = 4X³ + 4A X + 4B` modulo `p`. -/
def refPsi2Sq (p : ℕ) (A B : ℤ) : List ℕ :=
  [zm p (4 * B), zm p (4 * A), 0, zm p 4]

/-- Computable `Ψ₃ = 3X⁴ + 6A X² + 12B X - A²` modulo `p`. -/
def refPsi3 (p : ℕ) (A B : ℤ) : List ℕ :=
  [zm p (-(A ^ 2)), zm p (12 * B), zm p (6 * A), 0, zm p 3]

/-- Computable `preΨ₄ = 2X⁶ + 10A X⁴ + 40B X³ - 10A² X² - 8AB X - 2A³ - 16B²` modulo `p`. -/
def refPsi4 (p : ℕ) (A B : ℤ) : List ℕ :=
  [zm p (-2 * A ^ 3 - 16 * B ^ 2), zm p (-8 * A * B), zm p (-10 * A ^ 2), zm p (40 * B),
    zm p (10 * A), 0, zm p 2]

/-- Computable `5`-division polynomial `f₅ = preΨ₄ · Ψ₂Sq² - Ψ₃³` modulo `p` (mirroring
`preΨ'_five`). -/
def refPsi5 (p : ℕ) (A B : ℤ) : List ℕ :=
  lSub p (lMul p (refPsi4 p A B) (lMul p (refPsi2Sq p A B) (refPsi2Sq p A B)))
    (lMul p (refPsi3 p A B) (lMul p (refPsi3 p A B) (refPsi3 p A B)))

/-- **Computable degree trap (`refPsi5_degree_witnesses`).** The computable `f₅` of
`y² = x³ + x + 1` has degree `10 < 12` over `𝔽₅` (the ordinary value `(p² - p) / 2`), the
supersingular curve `y² = x³ + 1` over `𝔽₅` has degree `0`, and over `𝔽₇` and `𝔽₁₁` the degree is
the generic `12`. -/
theorem refPsi5_degree_witnesses :
    lDeg (refPsi5 5 1 1) = 10 ∧ lDeg (refPsi5 5 0 1) = 0 ∧
      lDeg (refPsi5 7 1 1) = 12 ∧ lDeg (refPsi5 11 1 1) = 12 := by
  decide

/-! ## Section 7: Hasse-Window CRT Reconstruction -/

/-- **Hasse-window CRT uniqueness (`hasse_window_crt_unique`).** If `S` is a set of pairwise
coprime moduli with `(∏ ℓ)² > 16 p`, then two integers `t, t'` in the Hasse window `t² ≤ 4p` that
agree modulo every `ℓ ∈ S` are equal. -/
theorem hasse_window_crt_unique {p : ℕ} {S : Finset ℕ} (hS : (S : Set ℕ).Pairwise Nat.Coprime)
    (hM : 16 * p < (∏ ℓ ∈ S, ℓ) ^ 2) {t t' : ℤ} (ht : t ^ 2 ≤ 4 * p) (ht' : t' ^ 2 ≤ 4 * p)
    (hcong : ∀ ℓ ∈ S, t ≡ t' [ZMOD ℓ]) : t = t' := by
  have hdvd : ((∏ ℓ ∈ S, ℓ : ℕ) : ℤ) ∣ t' - t := by
    push_cast
    refine Finset.prod_dvd_of_coprime ?_ fun ℓ hℓ => (hcong ℓ hℓ).dvd
    intro a ha b hb hab
    exact Nat.isCoprime_iff_coprime.mpr (hS ha hb hab)
  have hM' : (16 * p : ℤ) < ((∏ ℓ ∈ S, ℓ : ℕ) : ℤ) ^ 2 := by exact_mod_cast hM
  have hsq : (t' - t) ^ 2 < ((∏ ℓ ∈ S, ℓ : ℕ) : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (t + t')]
  have habs := abs_lt_of_sq_lt_sq hsq (by positivity)
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  linarith

/-- An explicit integer list `[-2p, 2p]` containing the Hasse window `t² ≤ 4p`. -/
def hasseWindow (p : ℕ) : List ℤ :=
  (List.range (4 * p + 1)).map (fun i : ℕ => (i : ℤ) - 2 * p)

/-- Every integer `t` with `t² ≤ 4p` lies in `hasseWindow p`. -/
theorem mem_hasseWindow {p : ℕ} {t : ℤ} (ht : t ^ 2 ≤ 4 * p) : t ∈ hasseWindow p := by
  have hb : -(2 * (p : ℤ)) ≤ t ∧ t ≤ 2 * p := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      have ht0 : t ^ 2 = 0 := le_antisymm (by simpa using ht) (sq_nonneg t)
      have : t = 0 := pow_eq_zero_iff two_ne_zero |>.mp ht0
      omega
    · have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hpos
      constructor <;> nlinarith [sq_nonneg (t - 2 * p), sq_nonneg (t + 2 * p)]
  unfold hasseWindow
  refine List.mem_map.mpr ⟨(t + 2 * p).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

/-- Computable CRT recovery of the trace from residues `res ℓ` (`ℓ ∈ S`): the first element of the
Hasse window that lies in the window and matches every residue. -/
def recoverTrace (p : ℕ) (S : Finset ℕ) (res : ℕ → ℤ) : Option ℤ :=
  (hasseWindow p).find?
    (fun t : ℤ => decide (t ^ 2 ≤ 4 * (p : ℤ) ∧ ∀ ℓ ∈ S, t % (ℓ : ℤ) = res ℓ % (ℓ : ℤ)))

/-- **Correctness of CRT recovery (`recoverTrace_eq_some`).** If the true trace `t` lies in the
Hasse window and `res ℓ ≡ t (mod ℓ)` for all `ℓ` in a pairwise coprime set `S` with
`(∏ ℓ)² > 16 p`, then `recoverTrace` returns exactly `t`. -/
theorem recoverTrace_eq_some {p : ℕ} {S : Finset ℕ} (hS : (S : Set ℕ).Pairwise Nat.Coprime)
    (hM : 16 * p < (∏ ℓ ∈ S, ℓ) ^ 2) {t : ℤ} (ht : t ^ 2 ≤ 4 * p) {res : ℕ → ℤ}
    (hres : ∀ ℓ ∈ S, t % ℓ = res ℓ % ℓ) : recoverTrace p S res = some t := by
  unfold recoverTrace
  have hsome : ((hasseWindow p).find?
      (fun t : ℤ => decide (t ^ 2 ≤ 4 * (p : ℤ) ∧ ∀ ℓ ∈ S, t % (ℓ : ℤ) = res ℓ % (ℓ : ℤ)))).isSome := by
    rw [List.find?_isSome]
    exact ⟨t, mem_hasseWindow ht, decide_eq_true ⟨ht, hres⟩⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hsome
  rw [ht']
  have hp := List.find?_some ht'
  simp only [decide_eq_true_eq] at hp
  congr 1
  refine (hasse_window_crt_unique hS hM ht hp.1 fun ℓ hℓ => ?_).symm
  have h1 := hp.2 ℓ hℓ
  have h2 := hres ℓ hℓ
  exact h2.trans h1.symm

/-- **Explicit supply of Schoof moduli (`exists_schoof_prime_set`).** For every `p`, there is a set
of at most `log₄ p + 4` primes, all different from `p`, whose product `M` satisfies `M² > 16 p`
(i.e. `M > 4√p`). The number of auxiliary primes is therefore `O(log p)`. -/
theorem exists_schoof_prime_set (p : ℕ) :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ ≠ p) ∧ S.card ≤ Nat.log 4 p + 4 ∧
      16 * p < (∏ ℓ ∈ S, ℓ) ^ 2 := by
  set k := Nat.log 4 p + 3 with hk
  set T : Finset ℕ := (Finset.range (k + 1)).image (Nat.nth Nat.Prime) with hT
  have hinj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hTcard : T.card = k + 1 := by
    rw [hT, Finset.card_image_of_injective _ hinj, Finset.card_range]
  refine ⟨T.erase p, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rw [Finset.mem_erase] at hℓ
    obtain ⟨hne, hmem⟩ := hℓ
    rw [hT, Finset.mem_image] at hmem
    obtain ⟨i, _, rfl⟩ := hmem
    exact ⟨Nat.prime_nth_prime i, hne⟩
  · have := Finset.card_erase_le (s := T) (a := p)
    omega
  · have hcard : k ≤ (T.erase p).card := by
      have := Finset.pred_card_le_card_erase (s := T) (a := p)
      omega
    have hge : ∀ ℓ ∈ T.erase p, 2 ≤ ℓ := by
      intro ℓ hℓ
      rw [Finset.mem_erase, hT, Finset.mem_image] at hℓ
      obtain ⟨_, i, _, rfl⟩ := hℓ
      exact (Nat.prime_nth_prime i).two_le
    have hprod : 2 ^ (T.erase p).card ≤ ∏ ℓ ∈ T.erase p, ℓ := Finset.pow_card_le_prod _ _ _ hge
    have hpow : 2 ^ k ≤ ∏ ℓ ∈ T.erase p, ℓ :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hcard) hprod
    have hlog : p < 4 ^ (Nat.log 4 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have h4 : (2 ^ k) ^ 2 = 16 * 4 ^ (Nat.log 4 p + 1) := by
      rw [hk, ← pow_mul, show (Nat.log 4 p + 3) * 2 = 2 * (Nat.log 4 p + 1) + 4 by ring,
        pow_add, pow_mul]
      norm_num
      ring
    calc 16 * p < 16 * 4 ^ (Nat.log 4 p + 1) := by omega
      _ = (2 ^ k) ^ 2 := h4.symm
      _ ≤ (∏ ℓ ∈ T.erase p, ℓ) ^ 2 := Nat.pow_le_pow_left hpow 2

/-- **Degree budget of the torsion-ideal modulus.** For every auxiliary odd prime `ℓ ≤ L`, the
modulus `f_ℓ` of the ring `𝔽_p[X] / (f_ℓ)` used by Schoof's algorithm has degree at most
`(L² - 1) / 2`, so all arithmetic modulo `f_ℓ` takes place in a space of dimension `O(L²)`. -/
theorem torsion_modulus_degree_budget {p : ℕ} (W : WeierstrassCurve (ZMod p)) {ℓ L : ℕ}
    (hodd : ¬ Even ℓ) (hℓL : ℓ ≤ L) : (W.preΨ' ℓ).natDegree ≤ (L ^ 2 - 1) / 2 := by
  have h := W.natDegree_preΨ'_le ℓ
  simp only [hodd, ↓reduceIte] at h
  have : ℓ ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hℓL 2
  omega

/-! ## Section 8: Choice-Free `decide` Witnesses -/

/-- **Concrete point counts (`concrete_point_counts`).** `#E(𝔽₇) = 6` for `y² = x³ + x + 3`,
`#E(𝔽₇) = 5` for `y² = x³ + x + 1`, `#E(𝔽₇) = 12` for `y² = x³ + 3x + 1`, and `#E(𝔽₅) = 9` for
`y² = x³ + x + 1`. -/
theorem concrete_point_counts :
    pointCount (1 : ZMod 7) 3 = 6 ∧ pointCount (1 : ZMod 7) 1 = 5 ∧
      pointCount (3 : ZMod 7) 1 = 12 ∧ pointCount (1 : ZMod 5) 1 = 9 := by
  decide

/-- **`ℓ = 2` parity witnesses (`ell_two_parity_witnesses`).** Over `𝔽₇`, `y² = x³ + x + 3` has
the root `x = 5` and even trace `t = 2`, while `y² = x³ + x + 1` has no root and odd trace `t = 3`;
both curves are nonsingular. -/
theorem ell_two_parity_witnesses :
    (shortDisc (1 : ZMod 7) 3 ≠ 0 ∧ cubicRHS (1 : ZMod 7) 3 5 = 0 ∧ frobTrace (1 : ZMod 7) 3 = 2) ∧
      (shortDisc (1 : ZMod 7) 1 ≠ 0 ∧ (∀ x : ZMod 7, cubicRHS 1 1 x ≠ 0) ∧
        frobTrace (1 : ZMod 7) 1 = 3) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
  · unfold frobTrace
    rw [(concrete_point_counts).1, ZMod.card]
    norm_num
  · unfold frobTrace
    rw [(concrete_point_counts).2.1, ZMod.card]
    norm_num

/-- **Singular parity trap at `p = 5` (`singular_parity_trap_five`).** The singular cubic
`y² = x³ + 2x + 2 = (x - 1)² (x + 2)` over `𝔽₅` has vanishing discriminant and a rational root, yet
an odd point count `7` (odd trace `t = -1`): without the discriminant guard, the `ℓ = 2` parity
test of `schoof_ell_two_parity` fails. -/
theorem singular_parity_trap_five :
    shortDisc (2 : ZMod 5) 2 = 0 ∧ cubicRHS (2 : ZMod 5) 2 1 = 0 ∧ pointCount (2 : ZMod 5) 2 = 7 ∧
      ¬ Even (frobTrace (2 : ZMod 5) 2) := by
  have hc : pointCount (2 : ZMod 5) 2 = 7 := by decide
  refine ⟨by decide, by decide, hc, ?_⟩
  unfold frobTrace
  rw [hc, ZMod.card]
  decide

/-- **Bounded exhaustive Hasse check over `𝔽₅` (`hasse_bound_exhaustive_five`).** Every nonsingular
short Weierstrass curve over `𝔽₅` satisfies `(p + 1 - #E)² ≤ 4p`. This is a `[bounded search]`
over all `25` coefficient pairs, not a proof of the Hasse bound. -/
theorem hasse_bound_exhaustive_five :
    ∀ A B : ZMod 5, shortDisc A B ≠ 0 → ((5 : ℤ) + 1 - pointCount A B) ^ 2 ≤ 4 * 5 := by
  decide

/-- **Bounded exhaustive Hasse check over `𝔽₇` (`hasse_bound_exhaustive_seven`).** Every
nonsingular short Weierstrass curve over `𝔽₇` satisfies `(p + 1 - #E)² ≤ 4p` (`[bounded search]`
over all `49` coefficient pairs). -/
theorem hasse_bound_exhaustive_seven :
    ∀ A B : ZMod 7, shortDisc A B ≠ 0 → ((7 : ℤ) + 1 - pointCount A B) ^ 2 ≤ 4 * 7 := by
  decide

/-- **CRT recovery example (`crt_recovery_example`).** For `y² = x³ + 3x + 1` over `𝔽₇`
(`t = -4`), the residues `t ≡ 0 (mod 2)`, `t ≡ 2 (mod 3)`, `t ≡ 1 (mod 5)` recover `t = -4` from the
Hasse window, with `(2 · 3 · 5)² = 900 > 16 · 7`. -/
theorem crt_recovery_example :
    recoverTrace 7 {2, 3, 5} (fun ℓ => if ℓ = 2 then 0 else if ℓ = 3 then 2 else 1) = some (-4) := by
  decide

/-! ### Choice-free residue-level reference computations -/

/-- Choice-free reference point count `#E(ℤ/p)` for `y² = x³ + A x + B` on natural-number residues
(including the point at infinity). -/
def pointCountNat (p A B : ℕ) : ℕ :=
  1 + ((List.range p).map fun x =>
    ((List.range p).filter fun y => decide (y * y % p = (x ^ 3 + A * x + B) % p)).length).sum

/-- Choice-free reference test for a root of `x³ + A x + B` modulo `p`. -/
def cubicHasRootNat (p A B : ℕ) : Bool :=
  (List.range p).any fun x => decide ((x ^ 3 + A * x + B) % p = 0)

/-- Choice-free reference value of `4A³ + 27B² mod p`. -/
def discNat (p A B : ℕ) : ℕ :=
  (4 * A ^ 3 + 27 * B ^ 2) % p

/-- Choice-free bounded check of the `ℓ = 2` branch over `ℤ/p`: for every nonsingular
`(A, B) ∈ [0, p)²`, the cubic has a root iff the trace `t = p + 1 - #E` is even (computed as
`(p + 1 + #E) mod 2`, which has the same parity). -/
def ellTwoCheckNat (p : ℕ) : Bool :=
  (List.range p).all fun A => (List.range p).all fun B =>
    decide (discNat p A B = 0) ||
      (cubicHasRootNat p A B == decide ((p + 1 + pointCountNat p A B) % 2 = 0))

/-- Choice-free bounded check of the Hasse bound `(p + 1 - #E)² ≤ 4p` over all nonsingular
`(A, B) ∈ [0, p)²` (both truncated differences are tested, so the sign of `t` is irrelevant). -/
def hasseCheckNat (p : ℕ) : Bool :=
  (List.range p).all fun A => (List.range p).all fun B =>
    decide (discNat p A B = 0) ||
      (decide ((p + 1 - pointCountNat p A B) ^ 2 ≤ 4 * p) &&
        decide ((pointCountNat p A B - (p + 1)) ^ 2 ≤ 4 * p))

/-- **Choice-free Schoof witnesses (`choice_free_schoof_witnesses`).** Residue-level reference
computations checked by `decide` without `Classical.choice`: the point counts `6, 5, 12` over
`𝔽₇` and `9` over `𝔽₅`; the `ℓ = 2` parity test on `y² = x³ + x + 3` (root, even trace) and
`y² = x³ + x + 1` (no root, odd trace) over `𝔽₇`; the singular trap `y² = x³ + 2x + 2` over `𝔽₅`
(vanishing discriminant, a root, yet odd trace); and bounded exhaustive `ℓ = 2` and Hasse checks
over all nonsingular curves over `𝔽₅` and `𝔽₇` (`[bounded search]`). -/
theorem choice_free_schoof_witnesses :
    (pointCountNat 7 1 3 = 6 ∧ pointCountNat 7 1 1 = 5 ∧ pointCountNat 7 3 1 = 12 ∧
      pointCountNat 5 1 1 = 9) ∧
    (discNat 7 1 3 ≠ 0 ∧ cubicHasRootNat 7 1 3 = true ∧ (7 + 1 + pointCountNat 7 1 3) % 2 = 0) ∧
    (discNat 7 1 1 ≠ 0 ∧ cubicHasRootNat 7 1 1 = false ∧ (7 + 1 + pointCountNat 7 1 1) % 2 = 1) ∧
    (discNat 5 2 2 = 0 ∧ cubicHasRootNat 5 2 2 = true ∧ pointCountNat 5 2 2 = 7 ∧
      (5 + 1 + pointCountNat 5 2 2) % 2 = 1) ∧
    (ellTwoCheckNat 5 = true ∧ ellTwoCheckNat 7 = true) ∧
    (hasseCheckNat 5 = true ∧ hasseCheckNat 7 = true) := by
  decide +kernel

/-! ## Section 9: Master Theorem -/

/-- **Schoof (1985) Core Master Theorem (`schoof85_division_poly_frobenius_master`).** Bundles the
`ℓ = 2` branch (parity and gcd forms), the Frobenius identity on rational points, the `ℓ ≠ p`
division-polynomial degree criterion with the `p = 5` trap, Hasse-window CRT uniqueness and
recovery, the `O(log p)` prime supply, and the concrete witnesses. -/
theorem schoof85_division_poly_frobenius_master :
    -- (1) `ℓ = 2` branch over `ZMod p` (parity form):
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ A B : ZMod p, shortDisc A B ≠ 0 →
      (Even (frobTrace A B) ↔ ∃ x : ZMod p, cubicRHS A B x = 0)) ∧
    -- (2) `ℓ = 2` branch (gcd form):
    (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
      ¬ IsCoprime (X ^ p - X : (ZMod p)[X]) (X ^ 3 + C A * X + C B) ↔
        ∃ x : ZMod p, cubicRHS A B x = 0) ∧
    -- (3) Frobenius identity on rational points:
    (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p), shortDisc A B ≠ 0 →
      ∀ P : (shortW A B).toAffine.Point, ((p : ℤ) + 1 - frobTrace A B) • P = 0) ∧
    -- (4) `ℓ ≠ p` division-polynomial degree criterion and the `p = 5` trap:
    (∀ (p ℓ : ℕ) [Fact p.Prime], ℓ.Prime → ℓ ≠ 2 → ∀ W : WeierstrassCurve (ZMod p),
      ((W.preΨ' ℓ).natDegree = (ℓ ^ 2 - 1) / 2 ↔ ℓ ≠ p)) ∧
    (∀ W : WeierstrassCurve (ZMod 5), (W.preΨ' 5).natDegree < 12) ∧
    -- (5) Hasse-window CRT uniqueness and prime supply:
    (∀ (p : ℕ) (S : Finset ℕ), (S : Set ℕ).Pairwise Nat.Coprime → 16 * p < (∏ ℓ ∈ S, ℓ) ^ 2 →
      ∀ t t' : ℤ, t ^ 2 ≤ 4 * p → t' ^ 2 ≤ 4 * p → (∀ ℓ ∈ S, t ≡ t' [ZMOD ℓ]) → t = t') ∧
    (∀ p : ℕ, ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ ≠ p) ∧ S.card ≤ Nat.log 4 p + 4 ∧
      16 * p < (∏ ℓ ∈ S, ℓ) ^ 2) ∧
    -- (6) Concrete witnesses:
    (pointCount (1 : ZMod 7) 3 = 6 ∧ shortDisc (2 : ZMod 5) 2 = 0 ∧
      ¬ Even (frobTrace (2 : ZMod 5) 2) ∧ lDeg (refPsi5 5 1 1) = 10 ∧
      recoverTrace 7 {2, 3, 5} (fun ℓ => if ℓ = 2 then 0 else if ℓ = 3 then 2 else 1) =
        some (-4)) := by
  refine ⟨fun p _ hp A B hd => schoof_ell_two_parity_zmod hp A B hd,
    fun p _ A B => schoof_ell_two_gcd A B, ?_,
    fun p ℓ _ hℓ hodd W => natDegree_preΨ'_eq_iff_ne hℓ hodd W, ell_eq_p_degree_trap_five,
    fun p S hS hM t t' ht ht' hc => hasse_window_crt_unique hS hM ht ht' hc,
    exists_schoof_prime_set,
    ⟨concrete_point_counts.1, singular_parity_trap_five.1, singular_parity_trap_five.2.2.2,
      refPsi5_degree_witnesses.1, crt_recovery_example⟩⟩
  intro p _ A B hd P
  have h := frobenius_identity_on_rational_points A B hd P
  rwa [ZMod.card] at h

end PNP.Schoof85
