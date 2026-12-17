/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KedlayaK24ModSqrtLowerBoundsTheorem
import PNP.JerabekModSqrtToFactoringReduction

/-!
# Kedlaya–Kopparty (CCC 2024) Upper Bounds (`Theorem 3`), General `t`-th Roots (`Section 6`) & ZPP Contrast

This module formalizes Sections 4 and 6 of Kiran S. Kedlaya and Swastik Kopparty, *"On the
Degree of Polynomials Computing Square Roots Mod p"*, *39th Computational Complexity Conference
(CCC 2024)*, LIPIcs Vol. 300, Art. 25, pp. 25:1–25:14, `doi:10.4230/LIPIcs.CCC.2024.25`
(strictly excluding Section 5 Weil character sums):

1. **Explicit `p ≡ 5 (mod 8)` CRT / Tonelli–Shanks Upper Bound (`Section 1`, `Theorem 3`):**
   - Proves `exists_sqrt_neg_one_of_mod_four_eq_one` from cyclicity of `(ZMod p)ˣ`.
   - Defines `crtSqrtPoly p i := ((1 - i) / 2) * X ^ ((3 * p + 1) / 8) + ((1 + i) / 2) * X ^ ((p + 3) / 8)`,
     verifies the direct polynomial identity
     `(crtSqrtPoly p i) ^ 2 = (-(i / 2) * X ^ ((p + 3) / 4) + X) * (X ^ ((p - 1) / 2) - 1) + X`,
     and deduces `ComputesModSqrt p (crtSqrtPoly p i)` with exact degree `(3 * p + 1) / 8`.
   - Certifies the exact optimal `p ≡ 3 (mod 4)` monomial `X ^ ((p + 1) / 4)` matching the
     `p ≥ 7` lower bound from Module 2.

2. **General `t`-th Roots (`Section 2`, `Section 6`):**
   - Defines `nonzeroTthPowers p t`, `ComputesModTthRoot p t f`, and
     `ComputesModTthRootWithError p t f e`, proving `nonzeroTthPowers p t = subgroupRoots p ((p - 1) / t)`.
   - Proves the repaired elementary lower bound `(p - 1) / t ≤ max (t * f.natDegree) 1 + e`.
   - Proves the optimal special-`p` monomial `X ^ ((p + t - 1) / t ^ 2)` when `t ^ 2 ∣ p + t - 1`.
   - Proves the unified robust lower bound for `t ∣ p - 1, ¬ (t ^ 2 ∣ p + t - 1)`:
     `2 * (p - 1) ≤ t * (t + 1) * (d + e) ∨ p - 1 ≤ t * (d + (t + 1) * e + 1)`, together with the
     exact Branch-2 threshold `t ^ 2 * (t + 1) * e + t * (t + 1) ≤ (t - 1) * (p - 1)` (i.e.,
     `e ≤ (t - 1) / (t^2 * (t + 1)) * (p - 1) - 1 / t`) and the `p = 5, t = 4` counterexample to
     the unguarded Branch-1 bound.
   - Proves the odd-`t` upper bound `X ^ ((2 * p + t - 2) / t ^ 2)` when `Odd t` and
     `t ^ 2 ∣ 2 * p + t - 2` (with concrete witness `t = 3, p = 13`, `X ^ 3`), and proves that
     no even `t ≥ 2` with `t ∣ p - 1` can satisfy `t ^ 2 ∣ 2 * p + t - 2`.

3. **Randomized `ZPP` vs. Deterministic Polynomial Degree Contrast (`Section 3`):**
   - Bridges to `PNP.JerabekModSqrtToFactoringReduction` (`cipollaSinglePrimeTry`,
     `cipollaSinglePrimeTry_sound`, `cipollaSinglePrimeTry_density_ge_third`), contrasting
     zero-error randomized Cipolla root extraction (working for every odd prime `p`) against
     the `≥ (p - 1) / 3` univariate polynomial degree barrier for `p ≡ 1 (mod 4), p ≥ 13`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KedlayaK24UpperBoundsAndTthRootsTheorem

open Polynomial
open PNP.KedlayaK24ZeroGapDerivativeCore
open PNP.KedlayaK24ModSqrtLowerBoundsTheorem
open scoped BigOperators

/-! ## Section 1: Explicit `p ≡ 5 (mod 8)` CRT Upper Bound (`Theorem 3`) & `p ≡ 3 (mod 4)` Monomial -/

section Theorem3AndMod3

/-- For any prime `p ≡ 1 (mod 4)`, there exists `i : ZMod p` with `i ^ 2 = -1`. -/
theorem exists_sqrt_neg_one_of_mod_four_eq_one {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ i : ZMod p, i ^ 2 = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  let u : (ZMod p)ˣ := g ^ ((p - 1) / 4)
  refine ⟨(u : ZMod p), ?_⟩
  have hsq_sq : ((u : ZMod p) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, ← Units.val_pow_eq_pow_val]
    dsimp only [u]
    rw [← pow_mul]
    have hexp : (p - 1) / 4 * (2 * 2) = p - 1 := by omega
    rw [hexp, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hfac : ((u : ZMod p) ^ 2 - 1) * ((u : ZMod p) ^ 2 + 1) = 0 := by
    calc
      ((u : ZMod p) ^ 2 - 1) * ((u : ZMod p) ^ 2 + 1) = ((u : ZMod p) ^ 2) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq_sq
  have hne1 : (u : ZMod p) ^ 2 ≠ 1 := by
    intro h1
    have hu2 : g ^ ((p - 1) / 2) = 1 := by
      apply Units.ext
      rw [Units.val_one, Units.val_pow_eq_pow_val]
      have hexp : (p - 1) / 4 * 2 = (p - 1) / 2 := by omega
      rw [← hexp, pow_mul, ← Units.val_pow_eq_pow_val]
      exact h1
    have hdvd : p - 1 ∣ (p - 1) / 2 := by
      have h := orderOf_dvd_of_pow_eq_one hu2
      rwa [hord] at h
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsum0 : (u : ZMod p) ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  exact eq_neg_of_add_eq_zero_left hsum0

/-- Explicit Agou–Deléglise–Nicolas / Tonelli–Shanks CRT square-root polynomial for
`p ≡ 5 (mod 8)` given `i : ZMod p` with `i ^ 2 = -1`:
`((1 - i) / 2) * X ^ ((3 * p + 1) / 8) + ((1 + i) / 2) * X ^ ((p + 3) / 8)`. -/
noncomputable def crtSqrtPoly (p : ℕ) [Fact p.Prime] (i : ZMod p) : (ZMod p)[X] :=
  C ((1 - i) * (2 : ZMod p)⁻¹) * X ^ ((3 * p + 1) / 8) +
  C ((1 + i) * (2 : ZMod p)⁻¹) * X ^ ((p + 3) / 8)

/-- For any odd prime `p`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle := Nat.le_of_dvd (by decide) hdvd
  have h2le := hp.out.two_le
  omega

/-- Direct polynomial identity for `crtSqrtPoly p i` when `p ≡ 5 (mod 8)` and `i ^ 2 = -1`:
`(crtSqrtPoly p i) ^ 2 = (-(i / 2) * X ^ ((p + 3) / 4) + X) * (X ^ ((p - 1) / 2) - 1) + X`. -/
theorem crtSqrtPoly_sq_identity {p : ℕ} [hp : Fact p.Prime] (hp8 : p % 8 = 5)
    {i : ZMod p} (hi : i ^ 2 = -1) :
    (crtSqrtPoly p i) ^ 2 =
      (-C (i * (2 : ZMod p)⁻¹) * X ^ ((p + 3) / 4) + X) * (X ^ ((p - 1) / 2) - 1) + X := by
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  -- Verify the three coefficient identities in `ZMod p`.
  have hc1 : ((1 - i) * (2 : ZMod p)⁻¹) ^ 2 = -(i * (2 : ZMod p)⁻¹) := by
    calc
      ((1 - i) * (2 : ZMod p)⁻¹) ^ 2
          = (1 - 2 * i + i ^ 2) * ((2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = (1 - 2 * i + (-1)) * ((2 : ZMod p)⁻¹) ^ 2 := by rw [hi]
      _ = -(i * ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹) := by ring
      _ = -(i * (2 : ZMod p)⁻¹) := by rw [h2inv, mul_one]
  have hc2 : 2 * ((1 - i) * (2 : ZMod p)⁻¹) * ((1 + i) * (2 : ZMod p)⁻¹) = 1 := by
    calc
      2 * ((1 - i) * (2 : ZMod p)⁻¹) * ((1 + i) * (2 : ZMod p)⁻¹)
          = (1 - i ^ 2) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ := by ring
      _ = (1 - (-1)) * 1 * (2 : ZMod p)⁻¹ := by rw [hi, h2inv]
      _ = (2 : ZMod p) * (2 : ZMod p)⁻¹ := by ring
      _ = 1 := h2inv
  have hc3 : ((1 + i) * (2 : ZMod p)⁻¹) ^ 2 = i * (2 : ZMod p)⁻¹ := by
    calc
      ((1 + i) * (2 : ZMod p)⁻¹) ^ 2
          = (1 + 2 * i + i ^ 2) * ((2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = (1 + 2 * i + (-1)) * ((2 : ZMod p)⁻¹) ^ 2 := by rw [hi]
      _ = i * ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ := by ring
      _ = i * (2 : ZMod p)⁻¹ := by rw [h2inv, mul_one]
  -- Verify the three exponent identities in `ℕ` for `p ≡ 5 (mod 8)`.
  have he1 : 2 * ((3 * p + 1) / 8) = (p + 3) / 4 + (p - 1) / 2 := by omega
  have he2 : (3 * p + 1) / 8 + (p + 3) / 8 = 1 + (p - 1) / 2 := by omega
  have he3 : 2 * ((p + 3) / 8) = (p + 3) / 4 := by omega
  unfold crtSqrtPoly
  set c₁ : ZMod p := (1 - i) * (2 : ZMod p)⁻¹
  set c₂ : ZMod p := (1 + i) * (2 : ZMod p)⁻¹
  have hexpand : (C c₁ * X ^ ((3 * p + 1) / 8) + C c₂ * X ^ ((p + 3) / 8)) ^ 2 =
      C (c₁ ^ 2) * X ^ (2 * ((3 * p + 1) / 8)) +
      C (2 * c₁ * c₂) * X ^ ((3 * p + 1) / 8 + (p + 3) / 8) +
      C (c₂ ^ 2) * X ^ (2 * ((p + 3) / 8)) := by
    rw [add_sq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm ((3 * p + 1) / 8) 2,
      mul_comm ((p + 3) / 8) 2, ← map_pow, ← map_pow]
    have hmid : 2 * (C c₁ * X ^ ((3 * p + 1) / 8)) * (C c₂ * X ^ ((p + 3) / 8)) =
        C (2 * c₁ * c₂) * X ^ ((3 * p + 1) / 8 + (p + 3) / 8) := by
      have hC2 : C (2 : ZMod p) = (2 : (ZMod p)[X]) := by
        calc
          C (2 : ZMod p) = C (1 + 1) := by ring_nf
          _ = C 1 + C 1 := map_add C 1 1
          _ = 2 := by rw [map_one]; ring
      have hCmul : C (2 * c₁ * c₂) = (2 : (ZMod p)[X]) * C c₁ * C c₂ := by
        calc
          C (2 * c₁ * c₂) = C (2 * c₁) * C c₂ := map_mul C (2 * c₁) c₂
          _ = C 2 * C c₁ * C c₂ := by rw [map_mul C 2 c₁]
          _ = (2 : (ZMod p)[X]) * C c₁ * C c₂ := by rw [hC2]
      rw [hCmul, pow_add]
      ring
    rw [hmid]
  rw [hexpand, hc1, hc2, hc3, he1, he2, he3, map_neg, map_one, one_mul, pow_add, pow_add, pow_one]
  ring

/-- `crtSqrtPoly p i` computes modular square roots on all nonzero squares when `p % 8 = 5` and
`i ^ 2 = -1`. -/
theorem crtSqrtPoly_computesModSqrt {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {i : ZMod p} (hi : i ^ 2 = -1) :
    ComputesModSqrt p (crtSqrtPoly p i) := by
  intro a ha
  have hp2 : p ≠ 2 := by omega
  rw [mem_nonzeroSquares_iff_pow_eq_one hp2] at ha
  have hval := congrArg (fun P : (ZMod p)[X] => P.eval a) (crtSqrtPoly_sq_identity hp8 hi)
  rw [eval_pow] at hval
  rw [hval]
  simp [ha]

/-- Exact degree of `crtSqrtPoly p i` is `(3 * p + 1) / 8` when `p % 8 = 5` and `i ^ 2 = -1`. -/
theorem crtSqrtPoly_natDegree_eq {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {i : ZMod p} (hi : i ^ 2 = -1) :
    (crtSqrtPoly p i).natDegree = (3 * p + 1) / 8 := by
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h1i : (1 - i : ZMod p) ≠ 0 := by
    intro h0
    have hi1 : i = 1 := (sub_eq_zero.mp h0).symm
    rw [hi1, one_pow] at hi
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := congrArg (1 + ·) hi
        _ = 0 := add_neg_cancel 1
    exact h2ne h20
  have hcne : (1 - i) * (2 : ZMod p)⁻¹ ≠ 0 := mul_ne_zero h1i (inv_ne_zero h2ne)
  have hdeg1 : (C ((1 - i) * (2 : ZMod p)⁻¹) * X ^ ((3 * p + 1) / 8)).natDegree =
      (3 * p + 1) / 8 := natDegree_C_mul_X_pow _ _ hcne
  have hdeg2 : (C ((1 + i) * (2 : ZMod p)⁻¹) * X ^ ((p + 3) / 8)).natDegree ≤ (p + 3) / 8 := by
    exact le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X_pow, zero_add])
  unfold crtSqrtPoly
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hdeg1
  · rw [hdeg1]; omega

/-- **Kedlaya–Kopparty Theorem 3 (`p ≡ 5 (mod 8)` Upper Bound):**
For every prime `p ≡ 5 (mod 8)`, there exists a polynomial `f : (ZMod p)[X]` computing modular
square roots in `ZMod p` of exact degree `(3 * p + 1) / 8` (hence `≤ (3 * p + 1) / 8`). -/
theorem theorem3_mod5_mod8_upper_bound {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    ∃ f : (ZMod p)[X], ComputesModSqrt p f ∧ f.natDegree = (3 * p + 1) / 8 := by
  rcases exists_sqrt_neg_one_of_mod_four_eq_one (p := p) (by omega) with ⟨i, hi⟩
  exact ⟨crtSqrtPoly p i, crtSqrtPoly_computesModSqrt hp8 hi, crtSqrtPoly_natDegree_eq hp8 hi⟩

/-- For every prime `p ≡ 3 (mod 4)`, the monomial `X ^ ((p + 1) / 4)` computes modular square
roots in `ZMod p` and has exact degree `(p + 1) / 4`. -/
theorem mod3_mod4_monomial_computesModSqrt {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ComputesModSqrt p (X ^ ((p + 1) / 4) : (ZMod p)[X]) ∧
    (X ^ ((p + 1) / 4) : (ZMod p)[X]).natDegree = (p + 1) / 4 := by
  refine ⟨?_, natDegree_X_pow _⟩
  intro a ha
  have hp2 : p ≠ 2 := by omega
  rw [mem_nonzeroSquares_iff_pow_eq_one hp2] at ha
  rw [eval_pow, eval_X, ← pow_mul]
  have hexp : (p + 1) / 4 * 2 = (p - 1) / 2 + 1 := by omega
  rw [hexp, pow_succ, ha, one_mul]

/-- Exact minimum degree characterization for `p ≡ 3 (mod 4), p ≥ 7`: `X ^ ((p + 1) / 4)` achieves
degree `(p + 1) / 4` and every polynomial computing square roots has degree `≥ (p + 1) / 4`. -/
theorem mod3_mod4_exact_min_degree {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp7 : 7 ≤ p) :
    (∃ f : (ZMod p)[X], ComputesModSqrt p f ∧ f.natDegree = (p + 1) / 4) ∧
    (∀ f : (ZMod p)[X], ComputesModSqrt p f → (p + 1) / 4 ≤ f.natDegree) :=
  ⟨⟨X ^ ((p + 1) / 4), mod3_mod4_monomial_computesModSqrt hp4⟩,
   fun _ hf => modSqrt_p_mod_four_eq_three_lower_bound hp4 hp7 hf⟩

end Theorem3AndMod3

/-! ## Section 2: General `t`-th Roots (`Section 6`) -/

section TthRoots

/-- The set of nonzero `t`-th powers `{a ∈ ZMod p | a ≠ 0 ∧ ∃ x, x ^ t = a}`. -/
def nonzeroTthPowers (p t : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ ∃ x : ZMod p, x ^ t = a

/-- Predicate stating that `f : (ZMod p)[X]` computes `t`-th roots on all nonzero `t`-th powers
in `ZMod p`. -/
def ComputesModTthRoot (p t : ℕ) [NeZero p] (f : (ZMod p)[X]) : Prop :=
  ∀ a ∈ nonzeroTthPowers p t, f.eval a ^ t = a

/-- The subset of nonzero `t`-th powers where `f` fails to compute a `t`-th root. -/
def tthRootErrorSet (p t : ℕ) [NeZero p] (f : (ZMod p)[X]) : Finset (ZMod p) :=
  (nonzeroTthPowers p t).filter fun a => f.eval a ^ t ≠ a

/-- Predicate stating that `f` computes `t`-th roots in `ZMod p` with at most `e` errors. -/
def ComputesModTthRootWithError (p t : ℕ) [NeZero p] (f : (ZMod p)[X]) (e : ℕ) : Prop :=
  (tthRootErrorSet p t f).card ≤ e

/-- Equivalence between error-free `t`-th root computation and `0`-error computation. -/
theorem computesModTthRoot_iff_error_zero {p t : ℕ} [NeZero p] {f : (ZMod p)[X]} :
    ComputesModTthRoot p t f ↔ ComputesModTthRootWithError p t f 0 := by
  unfold ComputesModTthRoot ComputesModTthRootWithError tthRootErrorSet
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h a ha; exact not_not.mpr (h a ha)
  · intro h a ha; exact not_not.mp (h ha)

/-- For prime `p`, `1 ≤ t`, and `t ∣ p - 1`, `nonzeroTthPowers p t = subgroupRoots p ((p - 1) / t)`. -/
theorem nonzeroTthPowers_eq_subgroupRoots {p t : ℕ} [hp : Fact p.Prime] (ht : 1 ≤ t)
    (htdvd : t ∣ p - 1) :
    nonzeroTthPowers p t = subgroupRoots p ((p - 1) / t) := by
  let m := (p - 1) / t
  have htm : t * m = p - 1 := Nat.mul_div_cancel' htdvd
  have hp2 : 2 ≤ p := hp.out.two_le
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hm0, mul_zero] at htm; omega
  have hmdvd : m ∣ p - 1 := ⟨t, by rw [mul_comm]; exact htm.symm⟩
  have hsub : nonzeroTthPowers p t ⊆ subgroupRoots p m := by
    intro a ha
    rw [nonzeroTthPowers, Finset.mem_filter] at ha
    rcases ha.2 with ⟨ha0, ⟨x, hxa⟩⟩
    have hx0 : x ≠ 0 := by
      intro hx; apply ha0; rw [← hxa, hx, zero_pow (Nat.one_le_iff_ne_zero.mp ht)]
    rw [mem_subgroupRoots, ← hxa, ← pow_mul, htm]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hge : m ≤ (nonzeroTthPowers p t).card := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
    let φ : Fin m → ZMod p := fun i => ((g ^ (t * i.val) : (ZMod p)ˣ) : ZMod p)
    have hφ_mem : ∀ i : Fin m, φ i ∈ nonzeroTthPowers p t := by
      intro i
      rw [nonzeroTthPowers, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Units.ne_zero _, ((g ^ i.val : (ZMod p)ˣ) : ZMod p), ?_⟩
      dsimp only [φ]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hu : g ^ (t * i.val) = g ^ (t * j.val) := Units.ext hij
      have hdiff : ∀ a b : Fin m, a.val ≤ b.val → g ^ (t * a.val) = g ^ (t * b.val) → a = b := by
        intro a b hab heq
        have h1 : g ^ (t * (b.val - a.val)) = 1 := by
          have hmul : g ^ (t * a.val) * g ^ (t * (b.val - a.val)) = g ^ (t * a.val) * 1 := by
            rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hab, mul_one, heq]
          exact mul_left_cancel hmul
        have hdvd_ord : p - 1 ∣ t * (b.val - a.val) := by
          rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
        rw [← htm] at hdvd_ord
        have hdvd_m : m ∣ (b.val - a.val) :=
          (Nat.mul_dvd_mul_iff_left (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)).mp hdvd_ord
        have hsub0 : b.val - a.val = 0 := by
          by_contra hne
          have hle_m := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_m
          have hblt := b.isLt; omega
        exact Fin.ext (by omega)
      by_cases hab : i.val ≤ j.val
      · exact hdiff i j hab hu
      · exact (hdiff j i (Nat.le_of_not_ge hab) hu.symm).symm
    have himg : Finset.univ.image φ ⊆ nonzeroTthPowers p t := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hφ_mem i
    calc
      m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (nonzeroTthPowers p t).card := Finset.card_le_card himg
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_subgroupRoots hm1 hmdvd]; exact hge)

/-- Cardinality of `nonzeroTthPowers p t` is `(p - 1) / t` whenever `1 ≤ t` and `t ∣ p - 1`. -/
theorem card_nonzeroTthPowers {p t : ℕ} [hp : Fact p.Prime] (ht : 1 ≤ t) (htdvd : t ∣ p - 1) :
    (nonzeroTthPowers p t).card = (p - 1) / t := by
  have htm : t * ((p - 1) / t) = p - 1 := Nat.mul_div_cancel' htdvd
  have hp2 : 2 ≤ p := hp.out.two_le
  have hm1 : 1 ≤ (p - 1) / t := by
    by_contra h0
    have hzero : (p - 1) / t = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hzero, mul_zero] at htm; omega
  have hmdvd : (p - 1) / t ∣ p - 1 := ⟨t, by rw [mul_comm]; exact htm.symm⟩
  rw [nonzeroTthPowers_eq_subgroupRoots ht htdvd, card_subgroupRoots hm1 hmdvd]

/-- For `t ≥ 2` and any polynomial `f : F[X]`, `f ^ t - X ≠ 0`. -/
theorem pow_sub_X_ne_zero {F : Type*} [Field F] {t : ℕ} (ht : 2 ≤ t) (f : F[X]) :
    f ^ t - X ≠ 0 := by
  intro h0
  have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp h0)
  rw [natDegree_pow, natDegree_X] at hdeg
  have h1 : t ∣ 1 := ⟨f.natDegree, hdeg.symm⟩
  have hle := Nat.le_of_dvd Nat.zero_lt_one h1
  omega

/-- Repaired elementary degree lower bound for `t`-th roots (`t ≥ 2`):
`(p - 1) / t ≤ max (t * f.natDegree) 1 + e`. -/
theorem tthRoot_elementary_bound_with_error {p t e : ℕ} [Fact p.Prime] (ht : 2 ≤ t)
    (htdvd : t ∣ p - 1) {f : (ZMod p)[X]} (herr : ComputesModTthRootWithError p t f e) :
    (p - 1) / t ≤ max (t * f.natDegree) 1 + e := by
  let P : (ZMod p)[X] := f ^ t - X
  have hPne : P ≠ 0 := pow_sub_X_ne_zero ht f
  have hPdeg : P.natDegree ≤ max (t * f.natDegree) 1 := by
    dsimp only [P]
    calc
      (f ^ t - X).natDegree ≤ max (f ^ t).natDegree X.natDegree := natDegree_sub_le _ _
      _ = max (t * f.natDegree) 1 := by rw [natDegree_pow, natDegree_X]
  let S := nonzeroTthPowers p t
  let Z := S.filter fun a => P.eval a = 0
  let U := tthRootErrorSet p t f
  have hpart : S.card = Z.card + U.card := by
    have hdisj : Disjoint Z U := by
      refine Finset.disjoint_filter.mpr fun a _ hZ hU => ?_
      apply hU
      dsimp only [P] at hZ
      rw [eval_sub, eval_pow, eval_X, sub_eq_zero] at hZ
      exact hZ
    have hunion : Z ∪ U = S := by
      ext a
      simp only [Z, U, tthRootErrorSet, P, Finset.mem_union, Finset.mem_filter, eval_sub, eval_pow,
        eval_X, sub_eq_zero]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha
        by_cases heq : f.eval a ^ t = a
        · exact Or.inl ⟨ha, heq⟩
        · exact Or.inr ⟨ha, heq⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hZle : Z.card ≤ P.natDegree := card_filter_eval_eq_zero_le_natDegree S hPne
  have hScard : S.card = (p - 1) / t := card_nonzeroTthPowers (by omega) htdvd
  have hUle : U.card ≤ e := herr
  omega

/-- **Section 6 Optimal Special-`p` Monomial Upper Bound (`p ≡ 1 - t (mod t^2)`):**
When `2 ≤ t`, `t ∣ p - 1`, and `t ^ 2 ∣ p + t - 1`, the monomial `X ^ ((p + t - 1) / t ^ 2)`
computes `t`-th roots on all nonzero `t`-th powers in `ZMod p`. -/
theorem section6_special_monomial_upper_bound {p t : ℕ} [hp : Fact p.Prime] (ht : 2 ≤ t)
    (htdvd : t ∣ p - 1) (ht2dvd : t ^ 2 ∣ p + t - 1) :
    ComputesModTthRoot p t (X ^ ((p + t - 1) / t ^ 2) : (ZMod p)[X]) ∧
    (X ^ ((p + t - 1) / t ^ 2) : (ZMod p)[X]).natDegree = (p + t - 1) / t ^ 2 := by
  refine ⟨?_, natDegree_X_pow _⟩
  intro a ha
  rw [nonzeroTthPowers_eq_subgroupRoots (by omega) htdvd, mem_subgroupRoots] at ha
  rw [eval_pow, eval_X, ← pow_mul]
  have hp2 : 2 ≤ p := hp.out.two_le
  have htm : t * ((p - 1) / t) = p - 1 := Nat.mul_div_cancel' htdvd
  have hk : t ^ 2 * ((p + t - 1) / t ^ 2) = p + t - 1 := Nat.mul_div_cancel' ht2dvd
  have hexp : (p + t - 1) / t ^ 2 * t = (p - 1) / t + 1 := by
    have hmul : t * ((p + t - 1) / t ^ 2 * t) = t * ((p - 1) / t + 1) := by
      calc
        t * ((p + t - 1) / t ^ 2 * t) = t ^ 2 * ((p + t - 1) / t ^ 2) := by ring
        _ = p + t - 1 := hk
        _ = (p - 1) + t := by omega
        _ = t * ((p - 1) / t) + t := by rw [htm]
        _ = t * ((p - 1) / t + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  rw [hexp, pow_succ, ha, one_mul]

/-- **Section 6 Unified Robust `t`-th Root Degree Lower Bound (All `p ≢ 1 - t (mod t^2)`):**
For any prime `p`, `2 ≤ t`, `t ∣ p - 1`, `¬ (t ^ 2 ∣ p + t - 1)`, and `f` computing `t`-th roots
with at most `e` errors, letting `m = (p - 1) / t`:
- Either `2 * m ≤ (t + 1) * (f.natDegree + e)` (equivalently `2 * (p - 1) ≤ t * (t + 1) * (d + e)`),
- Or `m ≤ f.natDegree + (t + 1) * e + 1` (equivalently `p - 1 ≤ t * (d + (t + 1) * e + 1)`). -/
theorem section6_tthRoot_robust_disj {p t e : ℕ} [hp : Fact p.Prime] (ht : 2 ≤ t)
    (htdvd : t ∣ p - 1) (hnot : ¬ t ^ 2 ∣ p + t - 1)
    {f : (ZMod p)[X]} (herr : ComputesModTthRootWithError p t f e) :
    let m := (p - 1) / t
    (2 * m ≤ (t + 1) * (f.natDegree + e) ∨ m ≤ f.natDegree + (t + 1) * e + 1) ∧
    (2 * (p - 1) ≤ t * (t + 1) * (f.natDegree + e) ∨
      p - 1 ≤ t * (f.natDegree + (t + 1) * e + 1)) := by
  intro m
  let d := f.natDegree
  have hp2 : 2 ≤ p := hp.out.two_le
  have htm : t * m = p - 1 := Nat.mul_div_cancel' htdvd
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hm0, mul_zero] at htm; omega
  have hmdvd : m ∣ p - 1 := ⟨t, by rw [mul_comm]; exact htm.symm⟩
  suffices hmain : 2 * m ≤ (t + 1) * (d + e) ∨ m ≤ d + (t + 1) * e + 1 by
    refine ⟨hmain, ?_⟩
    rcases hmain with h1 | h2
    · left
      calc
        2 * (p - 1) = t * (2 * m) := by rw [← htm]; ring
        _ ≤ t * ((t + 1) * (d + e)) := Nat.mul_le_mul_left t h1
        _ = t * (t + 1) * (d + e) := by ring
    · right
      calc
        p - 1 = t * m := htm.symm
        _ ≤ t * (d + (t + 1) * e + 1) := Nat.mul_le_mul_left t h2
  -- Split off trivial regimes `t * (d + e) ≥ p` and `t * e + 1 ≥ p`.
  by_cases hbig1 : p ≤ t * (d + e)
  · left
    have h2m : 2 * m ≤ t * m := Nat.mul_le_mul_right m ht
    have hte : t * (d + e) ≤ (t + 1) * (d + e) := Nat.mul_le_mul_right (d + e) (by omega)
    omega
  by_cases hbig2 : p ≤ t * e + 1
  · right
    have hmle : m ≤ p - 1 := by
      have : 1 * m ≤ t * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hte : t * e ≤ (t + 1) * e := Nat.mul_le_mul_right e (by omega)
    omega
  have htde_lt : t * (d + e) < p := Nat.lt_of_not_ge hbig1
  have hte_lt : t * e + 1 < p := Nat.lt_of_not_ge hbig2
  -- Construct error-locator `E(X) = ∏_{u ∈ U} (X - u)` and apply `Lemma 5`.
  let U : Finset (ZMod p) := tthRootErrorSet p t f
  let E : (ZMod p)[X] := ∏ u ∈ U, (X - C u)
  have hEne : E ≠ 0 := (monic_prod_X_sub_C U).ne_zero
  have hEdeg : E.natDegree ≤ e := by dsimp only [E]; rw [natDegree_prod_X_sub_C]; exact herr
  have hEeval : ∀ u ∈ U, E.eval u = 0 := by
    intro u hu; dsimp only [E]; rw [eval_prod]; exact Finset.prod_eq_zero hu (by simp)
  have hvanish : ∀ a ∈ subgroupRoots p m, (E ^ t * (f ^ t - X)).eval a = 0 := by
    intro a ha
    have ha' : a ∈ nonzeroTthPowers p t := by
      rwa [nonzeroTthPowers_eq_subgroupRoots (by omega) htdvd]
    rw [eval_mul, eval_pow, eval_sub, eval_pow, eval_X]
    by_cases hgood : f.eval a ^ t = a
    · rw [hgood, sub_self, mul_zero]
    · have haU : a ∈ U := Finset.mem_filter.mpr ⟨ha', hgood⟩
      rw [hEeval a haU, zero_pow (by omega), zero_mul]
  rcases X_pow_sub_one_dvd_of_eval_zero_on_subgroupRoots hm1 hmdvd hvanish with ⟨A, hAeq⟩
  let g : (ZMod p)[X] := E * f
  let B : (ZMod p)[X] := E ^ t * X - A
  have hgt : g ^ t = A * X ^ m + B := by
    dsimp only [g, B]
    have hAeq' : E ^ t * f ^ t - E ^ t * X = A * (X ^ m - 1) := by
      calc
        E ^ t * f ^ t - E ^ t * X = E ^ t * (f ^ t - X) := by ring
        _ = (X ^ m - 1) * A := hAeq
        _ = A * (X ^ m - 1) := by ring
    calc
      (E * f) ^ t = E ^ t * f ^ t := mul_pow E f t
      _ = (E ^ t * f ^ t - E ^ t * X) + E ^ t * X := by ring
      _ = A * (X ^ m - 1) + E ^ t * X := by rw [hAeq']
      _ = A * X ^ m + (E ^ t * X - A) := by ring
  have hEtne : E ^ t ≠ 0 := pow_ne_zero t hEne
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, mul_zero] at hAeq
    exact pow_sub_X_ne_zero ht f ((mul_eq_zero.mp hAeq).resolve_left hEtne)
  have hBne : B ≠ 0 := by
    intro hB0
    have hA_eq : A = E ^ t * X := (sub_eq_zero.mp hB0).symm
    have hfg : E ^ t * f ^ t = E ^ t * X ^ (m + 1) := by
      calc
        E ^ t * f ^ t = g ^ t := by dsimp only [g]; rw [mul_pow]
        _ = A * X ^ m + B := hgt
        _ = (E ^ t * X) * X ^ m + 0 := by rw [hA_eq, hB0]
        _ = E ^ t * (X ^ m * X) := by ring
        _ = E ^ t * X ^ (m + 1) := by rw [← pow_succ]
    have hft : f ^ t = X ^ (m + 1) := mul_left_cancel₀ hEtne hfg
    have hdeg := congrArg Polynomial.natDegree hft
    rw [natDegree_pow, natDegree_X_pow] at hdeg
    apply hnot
    refine ⟨f.natDegree, ?_⟩
    calc
      p + t - 1 = (p - 1) + t := by omega
      _ = t * m + t := by rw [htm]
      _ = t * (m + 1) := by ring
      _ = t * (t * f.natDegree) := by rw [← hdeg]
      _ = t ^ 2 * f.natDegree := by ring
  have hgdeg : g.natDegree ≤ d + e := by
    dsimp only [g]
    have := natDegree_mul_le (p := E) (q := f)
    omega
  have hEtX_deg : (E ^ t * X).natDegree ≤ t * e + 1 := by
    have h1 := natDegree_mul_le (p := E ^ t) (q := X)
    rw [natDegree_pow, natDegree_X] at h1
    have h2 : t * E.natDegree ≤ t * e := Nat.mul_le_mul_left t hEdeg
    omega
  have hAdeg : A.natDegree ≤ max (t * e + 1) (t * (d + e) - m) := by
    have hprod_deg : ((X ^ m - 1) * A).natDegree = m + A.natDegree := by
      rw [natDegree_mul (monic_X_pow_sub_one hm1).ne_zero hAne, natDegree_X_pow_sub_one hm1]
    have hlhs_deg : (E ^ t * (f ^ t - X)).natDegree ≤ max (t * (d + e)) (t * e + 1) := by
      have hrew : E ^ t * (f ^ t - X) = g ^ t - E ^ t * X := by
        dsimp only [g]; rw [mul_pow]; ring
      rw [hrew]
      calc
        (g ^ t - E ^ t * X).natDegree
            ≤ max (g ^ t).natDegree (E ^ t * X).natDegree := natDegree_sub_le _ _
        _ ≤ max (t * (d + e)) (t * e + 1) := by
          rw [natDegree_pow]; exact max_le_max (Nat.mul_le_mul_left t hgdeg) hEtX_deg
    rw [← hAeq] at hprod_deg
    omega
  let b := max (t * e + 1) (t * (d + e) - m)
  have hBdeg : B.natDegree ≤ b := by
    dsimp only [B, b]
    exact le_trans (natDegree_sub_le _ _) (max_le (le_trans hEtX_deg (le_max_left _ _)) hAdeg)
  have hbp : b < p := by dsimp only [b]; omega
  have hgap : m ≤ (d + e) + b :=
    lemma5_zero_gap_charP (p := p) (t := t) (d := d + e) (b := b) (ℓ := m)
      (by omega) hgt hgdeg hBdeg htde_lt hbp hAne hBne
  by_cases hcase : t * e + 1 ≤ t * (d + e) - m
  · left
    have hb_eq : b = t * (d + e) - m := max_eq_right hcase
    rw [hb_eq] at hgap
    have hsum : (t + 1) * (d + e) = (d + e) + t * (d + e) := by ring
    omega
  · right
    have hb_eq : b = t * e + 1 := max_eq_left (Nat.le_of_not_ge hcase)
    rw [hb_eq] at hgap
    have hsum : (t + 1) * e = e + t * e := by ring
    omega

/-- **Exact Branch-2 Threshold for `Section 6` (`e ≤ (t - 1) / (t^2 * (t + 1)) * (p - 1) - 1 / t`):**
In subtraction-free integer form, whenever `t ^ 2 * (t + 1) * e + t * (t + 1) ≤ (t - 1) * (p - 1)`,
Branch 1 (`2 * (p - 1) ≤ t * (t + 1) * (f.natDegree + e)`) holds unconditionally. -/
theorem section6_tthRoot_exact_threshold {p t e : ℕ} [Fact p.Prime] (ht : 2 ≤ t)
    (htdvd : t ∣ p - 1) (hnot : ¬ t ^ 2 ∣ p + t - 1)
    {f : (ZMod p)[X]} (herr : ComputesModTthRootWithError p t f e)
    (hthresh : t ^ 2 * (t + 1) * e + t * (t + 1) ≤ (t - 1) * (p - 1)) :
    2 * (p - 1) ≤ t * (t + 1) * (f.natDegree + e) := by
  rcases (section6_tthRoot_robust_disj ht htdvd hnot herr).2 with h1 | h2
  · exact h1
  · have hmul : (t + 1) * (p - 1) ≤ (t + 1) * (t * (f.natDegree + (t + 1) * e + 1)) :=
      Nat.mul_le_mul_left (t + 1) h2
    have hcalc : t * (t + 1) * (f.natDegree + e) + (t ^ 2 * (t + 1) * e + t * (t + 1)) =
        (t + 1) * (t * (f.natDegree + (t + 1) * e + 1)) := by ring
    have hsplit : (t + 1) * (p - 1) = 2 * (p - 1) + (t - 1) * (p - 1) := by
      have : t + 1 = 2 + (t - 1) := by omega
      conv_lhs => rw [this, Nat.add_mul]
    linarith

/-- Sufficient paper threshold (`e ≤ (t - 1) / (t^2 * (t + 1)) * (p - 1) - 1`, i.e.,
`t ^ 2 * (t + 1) * (e + 1) ≤ (t - 1) * (p - 1)`) implies the exact threshold, hence Branch 1. -/
theorem section6_tthRoot_paper_threshold {p t e : ℕ} [Fact p.Prime] (ht : 2 ≤ t)
    (htdvd : t ∣ p - 1) (hnot : ¬ t ^ 2 ∣ p + t - 1)
    {f : (ZMod p)[X]} (herr : ComputesModTthRootWithError p t f e)
    (hpaper : t ^ 2 * (t + 1) * (e + 1) ≤ (t - 1) * (p - 1)) :
    2 * (p - 1) ≤ t * (t + 1) * (f.natDegree + e) := by
  have hexact : t ^ 2 * (t + 1) * e + t * (t + 1) ≤ (t - 1) * (p - 1) := by
    have h1 : t * (t + 1) ≤ t ^ 2 * (t + 1) := by
      have ht2 : t ≤ t ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left t (by omega)
      exact Nat.mul_le_mul_right (t + 1) ht2
    have h2 : t ^ 2 * (t + 1) * (e + 1) = t ^ 2 * (t + 1) * e + t ^ 2 * (t + 1) := by ring
    linarith
  exact section6_tthRoot_exact_threshold ht htdvd hnot herr hexact

/-- **Counterexample at `p = 5, t = 4, e = 0` Refuting Unguarded Branch 1:**
`4 ∣ 5 - 1`, `¬ (4 ^ 2 ∣ 5 + 4 - 1)`, `f(X) = 1` computes 4th roots on `nonzeroTthPowers 5 4 = {1}`
with degree `0`, violating `2 * (5 - 1) ≤ 4 * 5 * 0` while satisfying Branch 2
(`5 - 1 ≤ 4 * (0 + 5 * 0 + 1)`). -/
theorem section6_p5_t4_counterexample :
    (4 ∣ 5 - 1) ∧ ¬ (4 ^ 2 ∣ 5 + 4 - 1) ∧
    ComputesModTthRoot 5 4 (1 : (ZMod 5)[X]) ∧
    (1 : (ZMod 5)[X]).natDegree = 0 ∧
    4 * 5 * (1 : (ZMod 5)[X]).natDegree < 2 * (5 - 1) := by
  have hdec : ∀ x : ZMod 5, x ^ 1 = 1 → (1 : ZMod 5) ^ 4 = x := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, by decide, ?_, natDegree_one, by rw [natDegree_one]; decide⟩
  intro a ha
  rw [nonzeroTthPowers_eq_subgroupRoots (by decide) (by decide), mem_subgroupRoots] at ha
  simpa using hdec a ha

/-- **Section 6 Odd-`t` Guard Necessity:**
For every even `t ≥ 2` dividing `p - 1`, `t ^ 2` CANNOT divide `2 * p + t - 2` (since
`2 * p + t - 2 = (2 * k + 1) * t` is an odd multiple of `t`). -/
theorem section6_even_t_impossible {p t : ℕ} (ht2 : 2 ≤ t) (heven : Even t)
    (htdvd : t ∣ p - 1) (hp1 : 1 ≤ p) :
    ¬ (t ^ 2 ∣ 2 * p + t - 2) := by
  rcases htdvd with ⟨k, hk⟩
  rcases heven with ⟨u, hu⟩
  intro hdvd
  have heq : 2 * p + t - 2 = t * (2 * k + 1) := by
    have : 2 * p + t - 2 = 2 * (p - 1) + t := by omega
    rw [this, hk]; ring
  rw [heq, sq] at hdvd
  have ht_dvd_odd : t ∣ 2 * k + 1 := (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd
  have h2_dvd_t : 2 ∣ t := ⟨u, by omega⟩
  have h2_dvd_odd : 2 ∣ 2 * k + 1 := dvd_trans h2_dvd_t ht_dvd_odd
  omega

/-- **Section 6 Odd-`t` Upper Bound (`2p ≡ 2 - t (mod t^2)`):**
For any prime `p` and odd `t ≥ 3` with `t ∣ p - 1` and `t ^ 2 ∣ 2 * p + t - 2`, we automatically
have `¬ (t ^ 2 ∣ p + t - 1)` AND the monomial `X ^ ((2 * p + t - 2) / t ^ 2)` computes `t`-th
roots in `ZMod p`. -/
theorem section6_odd_t_upper_bound {p t : ℕ} [hp : Fact p.Prime] (ht : 3 ≤ t) (_hodd : Odd t)
    (htdvd : t ∣ p - 1) (h2p : t ^ 2 ∣ 2 * p + t - 2) :
    ¬ (t ^ 2 ∣ p + t - 1) ∧
    ComputesModTthRoot p t (X ^ ((2 * p + t - 2) / t ^ 2) : (ZMod p)[X]) ∧
    (X ^ ((2 * p + t - 2) / t ^ 2) : (ZMod p)[X]).natDegree = (2 * p + t - 2) / t ^ 2 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hnot : ¬ (t ^ 2 ∣ p + t - 1) := by
    intro h1
    rcases h1 with ⟨c₁, hc₁⟩
    rcases h2p with ⟨c₂, hc₂⟩
    have hdiff : t ^ 2 * (2 * c₁ - c₂) = t := by
      have h2eq : 2 * (p + t - 1) = (2 * p + t - 2) + t := by omega
      have hmul : 2 * (t ^ 2 * c₁) = t ^ 2 * c₂ + t := by rw [← hc₁, ← hc₂]; exact h2eq
      have hle : c₂ ≤ 2 * c₁ := by
        by_contra hlt
        have h1' : 2 * c₁ + 1 ≤ c₂ := by omega
        have h2' : t ^ 2 * (2 * c₁ + 1) ≤ t ^ 2 * c₂ := Nat.mul_le_mul_left (t ^ 2) h1'
        have ht2 : t < t ^ 2 := by nlinarith
        nlinarith
      have hmul2 : t ^ 2 * (2 * c₁) = t ^ 2 * c₂ + t := by linarith
      rw [Nat.mul_sub_left_distrib]
      omega
    have htdvd_t : t ^ 2 ∣ t := ⟨2 * c₁ - c₂, hdiff.symm⟩
    have hle := Nat.le_of_dvd (by omega) htdvd_t
    nlinarith
  refine ⟨hnot, ?_, natDegree_X_pow _⟩
  intro a ha
  rw [nonzeroTthPowers_eq_subgroupRoots (by omega) htdvd, mem_subgroupRoots] at ha
  rw [eval_pow, eval_X, ← pow_mul]
  have htm : t * ((p - 1) / t) = p - 1 := Nat.mul_div_cancel' htdvd
  have hk : t ^ 2 * ((2 * p + t - 2) / t ^ 2) = 2 * p + t - 2 := Nat.mul_div_cancel' h2p
  have hexp : (2 * p + t - 2) / t ^ 2 * t = 2 * ((p - 1) / t) + 1 := by
    have hmul : t * ((2 * p + t - 2) / t ^ 2 * t) = t * (2 * ((p - 1) / t) + 1) := by
      calc
        t * ((2 * p + t - 2) / t ^ 2 * t) = t ^ 2 * ((2 * p + t - 2) / t ^ 2) := by ring
        _ = 2 * p + t - 2 := hk
        _ = 2 * (p - 1) + t := by omega
        _ = 2 * (t * ((p - 1) / t)) + t := by rw [htm]
        _ = t * (2 * ((p - 1) / t) + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  rw [hexp, pow_succ, mul_comm 2 _, pow_mul, ha, one_pow, one_mul]

/-- Concrete witness for the odd-`t` upper bound at `t = 3, p = 13`: `X ^ 3` computes cube roots
modulo `13` (`3 ^ 2 ∣ 2 * 13 + 3 - 2 = 27`, `¬ (3 ^ 2 ∣ 13 + 3 - 1)`). -/
theorem section6_t3_p13_cube_root_witness :
    ¬ (3 ^ 2 ∣ 13 + 3 - 1) ∧
    ComputesModTthRoot 13 3 (X ^ 3 : (ZMod 13)[X]) ∧
    (X ^ 3 : (ZMod 13)[X]).natDegree = 3 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := section6_odd_t_upper_bound (p := 13) (t := 3) (by decide) ⟨1, by decide⟩
    (by decide) (by decide)
  simpa using h

end TthRoots

/-! ## Section 3: Contrast Bridge to `PNP.JerabekModSqrtToFactoringReduction` -/

section JerabekContrast

/-- Algorithmic-vs-algebraic contrast between randomized `ZPP` modular square roots
(`PNP.JerabekModSqrtToFactoringReduction`) and deterministic univariate polynomials
(`Kedlaya–Kopparty 2024`):
For every prime `p ≡ 1 (mod 4)` with `p ≥ 13` and every nonzero quadratic residue `c` mod `p`:
1. Single-trial Cipolla (`cipollaSinglePrimeTry`) is zero-error sound and succeeds on at least
   `1 / 3` of all seeds in `ZMod p`.
2. Any deterministic univariate polynomial `f : (ZMod p)[X]` computing square roots mod `p` must
   have `3 * f.natDegree ≥ p - 1`.
3. When `p ≡ 5 (mod 8)`, the explicit Tonelli–Shanks CRT polynomial achieves degree `(3 * p + 1) / 8`. -/
theorem jerabek_cipolla_vs_kk24_degree_contrast {p c : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) (hp13 : 13 ≤ p) (hndvd : ¬ p ∣ c) (hqr : IsSquare (c : ZMod p)) :
    PNP.JerabekModSqrtToFactoringReduction.ZeroErrorAlg
      (PNP.JerabekModSqrtToFactoringReduction.cipollaSinglePrimeTry p c)
      (fun r => r ^ 2 ≡ c [MOD p] ∧ r < p) ∧
    Fintype.card (ZMod p) ≤
      3 * (PNP.JerabekModSqrtToFactoringReduction.successSeeds
        (PNP.JerabekModSqrtToFactoringReduction.cipollaSinglePrimeTry p c)).card ∧
    (∀ f : (ZMod p)[X], ComputesModSqrt p f → p - 1 ≤ 3 * f.natDegree) ∧
    (p % 8 = 5 → ∃ f : (ZMod p)[X], ComputesModSqrt p f ∧ f.natDegree = (3 * p + 1) / 8) := by
  have hp2 : p ≠ 2 := by omega
  exact ⟨PNP.JerabekModSqrtToFactoringReduction.cipollaSinglePrimeTry_sound hp.out,
    PNP.JerabekModSqrtToFactoringReduction.cipollaSinglePrimeTry_density_ge_third hp2 hndvd hqr,
    fun _ hf => theorem1_modSqrt_degree_ge_third hp4 hp13 hf,
    fun hp8 => theorem3_mod5_mod8_upper_bound hp8⟩

end JerabekContrast

end PNP.KedlayaK24UpperBoundsAndTthRootsTheorem
