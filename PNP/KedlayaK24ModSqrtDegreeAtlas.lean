/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KedlayaK24ZeroGapDerivativeCore
import PNP.KedlayaK24ModSqrtLowerBoundsTheorem
import PNP.KedlayaK24UpperBoundsAndTthRootsTheorem

/-!
# Kedlaya–Kopparty (CCC 2024) Modular Square-Root Degree Atlas (`0`-Mathlib Master Index)

This master atlas packages the complete self-contained algebraic formalization of Sections 2, 3,
4, and 6 of Kiran S. Kedlaya and Swastik Kopparty, *"On the Degree of Polynomials Computing
Square Roots Mod p"*, *39th Computational Complexity Conference (CCC 2024)*, LIPIcs Vol. 300,
Art. 25, pp. 25:1–25:14, `doi:10.4230/LIPIcs.CCC.2024.25` (strictly excluding Section 5 Weil
character sums and containing zero direct `import Mathlib.*` dependencies):

1. **`ZeroGapDerivativeSuite`:** Bundles the general-field `gcd`-coprime derivative lemma,
   `Lemma 5` (arbitrary characteristic `p > max(td, b)` and characteristic `0`), consecutive-zero
   reformulation, `(1 + X ^ d) ^ t` tightness witness, `BT88` sparsity bridge, and characteristic-0
   formal power series `Lemmas 7 & 8` (unified signed rational-power ODE and `exp(f)`).
2. **`ModSqrtLowerBoundsSuite`:** Bundles `Theorem 1` (sharp `(p - 1) / 3` lower bound for
   `p ≡ 1 (mod 4), p ≥ 13`, plus uniform form for all `p ≡ 1 (mod 4)`), `Theorem 2`
   (Berlekamp–Welch robust bound in both disjunctive and subtraction-free piecewise form), the
   repaired elementary bound `(p - 1) / 2 ≤ max (2 * d) 1 + e`, the `p ≡ 3 (mod 4)` sharp
   `(p + 1) / 4` lower bound (`p ≥ 7`), the polynomial-identity dichotomy, `Theorem 6`
   (multiplicative subgroup dichotomy + cube-root tightness family), and the `Smol93` bridge.
3. **`UpperBoundsAndTthRootsSuite`:** Bundles `Theorem 3` (explicit `p ≡ 5 (mod 8)` CRT
   polynomial of exact degree `(3 * p + 1) / 8`), `p ≡ 3 (mod 4)` exact minimum degree, all
   `Section 6` `t`-th root lower and upper bounds (special monomial, unified robust `min` bound,
   exact Branch-2 threshold, odd-`t` monomial, and even-`t` impossibility), and the `ZPP` Cipolla
   contrast bridge (`PNP.JerabekModSqrtToFactoringReduction`).
4. **`AdversarialRepairsSuite`:** Certifies all concrete counterexamples and boundary witnesses
   (including `p = 5` `2 * X - 1`, `d = 0` `f = 1`, `GF(5^2)` `B(X)^5 ≠ B(X^5)`, `p = 7, m = 3`
   `X^2 + X + 3`, `p = 5, t = 4` `f = 1`, `p = 13, t = 3` `X^3`, `Lemma 7` `(1 + X)^2` collapse,
   `Lemma 8` `exp(0) = 1`, and `p = 3` constant square root).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KedlayaK24ModSqrtDegreeAtlas

open Polynomial
open PNP.KedlayaK24ZeroGapDerivativeCore
open PNP.KedlayaK24ModSqrtLowerBoundsTheorem
open PNP.KedlayaK24UpperBoundsAndTthRootsTheorem

/-! ## Section 1: Packaged Suites for Modules 1–3 -/

/-- Packaged suite of zero-gap derivative and characteristic-zero power-series theorems
(`Lemma 5`, `Lemmas 7 & 8`, and `BT88` sparsity bridge). -/
structure ZeroGapDerivativeSuite : Prop where
  -- Elementary `gcd`-coprime derivative lemma over arbitrary fields.
  gcd_derivative_const_mul :
    ∀ {F : Type} [Field F] {P Q : F[X]}, P ≠ 0 → Q ≠ 0 →
      SmallDegreeInField F P.natDegree → SmallDegreeInField F Q.natDegree →
      derivative P * Q = P * derivative Q → ∃ c : F, c ≠ 0 ∧ P = C c * Q
  -- General `Lemma 5` zero-gap theorem (`t ≥ 1`, `λ ≠ 1` closed).
  lemma5_general :
    ∀ {F : Type} [Field F] {t d b ℓ : ℕ} {f A B : F[X]},
      1 ≤ t → f ^ t = A * X ^ ℓ + B → f.natDegree ≤ d → B.natDegree ≤ b →
      SmallDegreeInField F (t * d) → SmallDegreeInField F b → A ≠ 0 → B ≠ 0 → ℓ ≤ d + b
  -- Consecutive-zeros reformulation of `Lemma 5`.
  lemma5_consecutive_zeros :
    ∀ {F : Type} [Field F] {t d b ℓ : ℕ} {f : F[X]},
      1 ≤ t → f.natDegree ≤ d → SmallDegreeInField F (t * d) → SmallDegreeInField F b →
      b < ℓ → (f ^ t).coeff b ≠ 0 → (f ^ t).coeff ℓ ≠ 0 →
      (∀ k, b < k → k < ℓ → (f ^ t).coeff k = 0) → ℓ ≤ d + b
  -- Tightness of `Lemma 5` via `(1 + X ^ d) ^ t`.
  lemma5_tight :
    ∀ {F : Type} [Field F] {d t : ℕ}, 1 ≤ d → 1 ≤ t →
      let f : F[X] := 1 + X ^ d
      f.natDegree = d ∧ (f ^ t).coeff 0 = 1 ∧ (f ^ t).coeff d = (t : F) ∧
      (∀ k, 0 < k → k < d → (f ^ t).coeff k = 0)
  -- Unified signed rational-power ODE `Lemma 7` in characteristic `0` (`A ≠ 0`, `B ≠ 0` auto).
  lemma7_rational_power :
    ∀ {F : Type} [Field F] [CharZero F] {d b ℓ m s : ℕ} {f B : F[X]} {g A : PowerSeries F},
      1 ≤ s → f.coeff 0 ≠ 0 → PowerSeries.constantCoeff g ≠ 0 →
      f.natDegree ≤ d → B.natDegree ≤ b →
      (g ^ s = (f : PowerSeries F) ^ m ∨ (1 ≤ m ∧ g ^ s * (f : PowerSeries F) ^ m = 1)) →
      g = A * PowerSeries.X ^ ℓ + (B : PowerSeries F) → A ≠ 0 → ℓ ≤ d + b
  -- Formal exponential zero-gap theorem `Lemma 8` (`f ≠ 0`, `f(0) = 0` sufficient).
  lemma8_exp_no_gap :
    ∀ {F : Type} [Field F] [CharZero F] {d : ℕ} {f : F[X]},
      f ≠ 0 → f.coeff 0 = 0 → f.natDegree ≤ d →
      ∀ k : ℕ, ∃ j, k ≤ j ∧ j < k + d ∧ PowerSeries.coeff j (expPoly f) ≠ 0

/-- Constructor certifying `ZeroGapDerivativeSuite`. -/
theorem zeroGapDerivativeSuite_cert : ZeroGapDerivativeSuite where
  gcd_derivative_const_mul := fun hP hQ hcP hcQ hcr =>
    exists_const_mul_eq_of_derivative_cross_eq hP hQ hcP hcQ hcr
  lemma5_general := fun ht heq hd hb hcf hcB hA hB =>
    lemma5_zero_gap ht heq hd hb hcf hcB hA hB
  lemma5_consecutive_zeros := fun ht hd hcf hcB hbl hbn hℓn hgap =>
    lemma5_no_d_consecutive_zeros ht hd hcf hcB hbl hbn hℓn hgap
  lemma5_tight := fun hd ht => lemma5_tight_witness hd ht
  lemma7_rational_power := fun hs hf0 hg0 hd hb hpow hsplit hA =>
    lemma7_rational_power_zero_gap hs hf0 hg0 hd hb hpow hsplit hA
  lemma8_exp_no_gap := fun hf hf0 hd k => lemma8_exp_no_d_consecutive_zeros hf hf0 hd k

/-- Packaged suite of modular square-root degree lower bounds (`Theorems 1, 2, 6`, elementary
bounds, and `Smol93` domain bridge). -/
structure ModSqrtLowerBoundsSuite : Prop where
  -- Repaired elementary bound `(p - 1) / 2 ≤ max (2 * deg(f)) 1 + e`.
  elementary_bound :
    ∀ {p e : ℕ} [Fact p.Prime], p ≠ 2 → ∀ {f : (ZMod p)[X]},
      ComputesModSqrtWithError p f e → (p - 1) / 2 ≤ max (2 * f.natDegree) 1 + e
  -- Sharp `Theorem 1`: `3 * deg(f) ≥ p - 1` for all `p ≡ 1 (mod 4), p ≥ 13`.
  theorem1_sharp :
    ∀ {p : ℕ} [Fact p.Prime], p % 4 = 1 → 13 ≤ p → ∀ {f : (ZMod p)[X]},
      ComputesModSqrt p f → p - 1 ≤ 3 * f.natDegree
  -- Uniform `Theorem 1` valid for all `p ≡ 1 (mod 4)` (including `p = 5`).
  theorem1_uniform :
    ∀ {p : ℕ} [Fact p.Prime], p % 4 = 1 → ∀ {f : (ZMod p)[X]},
      ComputesModSqrt p f →
      (p - 1 ≤ 3 * f.natDegree ∨ p - 1 ≤ 2 * (f.natDegree + 1)) ∧
      min ((p - 1) / 3) ((p - 1) / 2 - 1) ≤ f.natDegree
  -- Berlekamp–Welch robust `Theorem 2` (disjunctive and piecewise forms).
  theorem2_robust :
    ∀ {p e : ℕ} [Fact p.Prime], p % 4 = 1 → ∀ {f : (ZMod p)[X]},
      ComputesModSqrtWithError p f e →
      (12 * e + 7 ≤ p → p - 1 ≤ 3 * (f.natDegree + e)) ∧
      (p < 12 * e + 7 → p - 1 ≤ 2 * (f.natDegree + 3 * e + 1))
  -- Exact polynomial identity `f ^ 2 = X ^ ((p + 1) / 2)` below `(p - 1) / 3`.
  sq_identity_below_third :
    ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → 13 ≤ p → ∀ {f : (ZMod p)[X]},
      ComputesModSqrt p f → 3 * f.natDegree < p - 1 → f ^ 2 = X ^ ((p + 1) / 2)
  -- `Theorem 6` multiplicative subgroup dichotomy.
  theorem6_dichotomy :
    ∀ {p m : ℕ} [Fact p.Prime], p ≠ 2 → 1 ≤ m → m ∣ p - 1 → 2 * m ≤ p - 1 →
      ∀ {C f : (ZMod p)[X]}, 3 * C.natDegree ≤ m →
      (∀ a ∈ subgroupRoots p m, f.eval a ^ 2 = C.eval a) →
      f ^ 2 = C ∨ f ^ 2 = C * X ^ m ∨ 2 * m ≤ 3 * f.natDegree
  -- Tightness of `Theorem 6` via the cube-root family `X ^ (2m/3) + X ^ (m/3) - 1/2`.
  theorem6_tight_family :
    ∀ {p m : ℕ} [Fact p.Prime], p ≠ 2 → 3 ∣ m → 1 ≤ m →
      let k := m / 3
      let f : (ZMod p)[X] := X ^ (2 * k) + X ^ k - C ((2 : ZMod p)⁻¹)
      f.natDegree = 2 * k ∧ (∀ a ∈ subgroupRoots p m, f.eval a ^ 2 = 9 * (4 : ZMod p)⁻¹)

/-- Constructor certifying `ModSqrtLowerBoundsSuite`. -/
theorem modSqrtLowerBoundsSuite_cert : ModSqrtLowerBoundsSuite where
  elementary_bound := fun {_ _ _} hp2 {_} herr => modSqrt_elementary_bound_with_error hp2 herr
  theorem1_sharp := fun {_ _} hp4 hp13 {_} hf => theorem1_modSqrt_degree_ge_third hp4 hp13 hf
  theorem1_uniform := fun {_ _} hp4 {_} hf => theorem1_uniform_mod_four_eq_one hp4 hf
  theorem2_robust := fun {_ _ _} hp4 {_} herr => theorem2_robust_modSqrt_piecewise hp4 herr
  sq_identity_below_third := fun {_ _} hp2 hp13 {_} hf hlt =>
    modSqrt_lt_third_implies_sq_eq_X_pow hp2 hp13 hf hlt
  theorem6_dichotomy := fun {_ _ _} hp2 hm1 hmdvd hmle {_ _} hCdeg hagree =>
    theorem6_subgroup_dichotomy hp2 hm1 hmdvd hmle hCdeg hagree
  theorem6_tight_family := fun {_ _ _} hp2 hm3 hm1 => theorem6_tight_cube_root_family hp2 hm3 hm1

/-- Packaged suite of explicit upper bounds (`Theorem 3`), general `t`-th root bounds
(`Section 6`), and the `Jerabek` `ZPP` contrast bridge. -/
structure UpperBoundsAndTthRootsSuite : Prop where
  -- Explicit `Theorem 3` `(3 * p + 1) / 8`-degree CRT square-root polynomial for `p ≡ 5 (mod 8)`.
  theorem3_crt_upper :
    ∀ {p : ℕ} [Fact p.Prime], p % 8 = 5 →
      ∃ f : (ZMod p)[X], ComputesModSqrt p f ∧ f.natDegree = (3 * p + 1) / 8
  -- Exact minimum degree `(p + 1) / 4` for `p ≡ 3 (mod 4), p ≥ 7`.
  mod3_exact_min :
    ∀ {p : ℕ} [Fact p.Prime], p % 4 = 3 → 7 ≤ p →
      (∃ f : (ZMod p)[X], ComputesModSqrt p f ∧ f.natDegree = (p + 1) / 4) ∧
      (∀ f : (ZMod p)[X], ComputesModSqrt p f → (p + 1) / 4 ≤ f.natDegree)
  -- `Section 6` optimal monomial for `p ≡ 1 - t (mod t^2)`.
  section6_special_monomial :
    ∀ {p t : ℕ} [Fact p.Prime], 2 ≤ t → t ∣ p - 1 → t ^ 2 ∣ p + t - 1 →
      ComputesModTthRoot p t (X ^ ((p + t - 1) / t ^ 2) : (ZMod p)[X]) ∧
      (X ^ ((p + t - 1) / t ^ 2) : (ZMod p)[X]).natDegree = (p + t - 1) / t ^ 2
  -- `Section 6` unified robust `t`-th root lower bound (`p ≢ 1 - t (mod t^2)`).
  section6_robust_disj :
    ∀ {p t e : ℕ} [Fact p.Prime], 2 ≤ t → t ∣ p - 1 → ¬ t ^ 2 ∣ p + t - 1 →
      ∀ {f : (ZMod p)[X]}, ComputesModTthRootWithError p t f e →
      2 * (p - 1) ≤ t * (t + 1) * (f.natDegree + e) ∨
        p - 1 ≤ t * (f.natDegree + (t + 1) * e + 1)
  -- `Section 6` exact Branch-2 threshold forcing Branch 1.
  section6_exact_threshold :
    ∀ {p t e : ℕ} [Fact p.Prime], 2 ≤ t → t ∣ p - 1 → ¬ t ^ 2 ∣ p + t - 1 →
      ∀ {f : (ZMod p)[X]}, ComputesModTthRootWithError p t f e →
      t ^ 2 * (t + 1) * e + t * (t + 1) ≤ (t - 1) * (p - 1) →
      2 * (p - 1) ≤ t * (t + 1) * (f.natDegree + e)
  -- `Section 6` odd-`t` monomial upper bound (`2p ≡ 2 - t (mod t^2)`).
  section6_odd_t_upper :
    ∀ {p t : ℕ} [Fact p.Prime], 3 ≤ t → Odd t → t ∣ p - 1 → t ^ 2 ∣ 2 * p + t - 2 →
      ¬ (t ^ 2 ∣ p + t - 1) ∧
      ComputesModTthRoot p t (X ^ ((2 * p + t - 2) / t ^ 2) : (ZMod p)[X]) ∧
      (X ^ ((2 * p + t - 2) / t ^ 2) : (ZMod p)[X]).natDegree = (2 * p + t - 2) / t ^ 2
  -- Necessity of the odd-`t` guard: even `t ≥ 2` with `t ∣ p - 1` cannot divide `2p + t - 2` by `t^2`.
  section6_even_t_guard :
    ∀ {p t : ℕ}, 2 ≤ t → Even t → t ∣ p - 1 → 1 ≤ p → ¬ (t ^ 2 ∣ 2 * p + t - 2)
  -- `ZPP` Cipolla vs. deterministic polynomial degree contrast bridge.
  jerabek_zpp_contrast :
    ∀ {p c : ℕ} [Fact p.Prime], p % 4 = 1 → 13 ≤ p → ¬ p ∣ c → IsSquare (c : ZMod p) →
      PNP.JerabekModSqrtToFactoringReduction.ZeroErrorAlg
        (PNP.JerabekModSqrtToFactoringReduction.cipollaSinglePrimeTry p c)
        (fun r => r ^ 2 ≡ c [MOD p] ∧ r < p) ∧
      Fintype.card (ZMod p) ≤
        3 * (PNP.JerabekModSqrtToFactoringReduction.successSeeds
          (PNP.JerabekModSqrtToFactoringReduction.cipollaSinglePrimeTry p c)).card ∧
      (∀ f : (ZMod p)[X], ComputesModSqrt p f → p - 1 ≤ 3 * f.natDegree) ∧
      (p % 8 = 5 → ∃ f : (ZMod p)[X], ComputesModSqrt p f ∧ f.natDegree = (3 * p + 1) / 8)

/-- Constructor certifying `UpperBoundsAndTthRootsSuite`. -/
theorem upperBoundsAndTthRootsSuite_cert : UpperBoundsAndTthRootsSuite where
  theorem3_crt_upper := fun hp8 => theorem3_mod5_mod8_upper_bound hp8
  mod3_exact_min := fun hp4 hp7 => mod3_mod4_exact_min_degree hp4 hp7
  section6_special_monomial := fun ht htdvd ht2dvd =>
    section6_special_monomial_upper_bound ht htdvd ht2dvd
  section6_robust_disj := fun {_ _ _ _} ht htdvd hnot {_} herr =>
    (section6_tthRoot_robust_disj ht htdvd hnot herr).2
  section6_exact_threshold := fun {_ _ _ _} ht htdvd hnot {_} herr hthr =>
    section6_tthRoot_exact_threshold ht htdvd hnot herr hthr
  section6_odd_t_upper := fun ht hodd htdvd h2p =>
    section6_odd_t_upper_bound ht hodd htdvd h2p
  section6_even_t_guard := fun ht2 heven htdvd hp1 =>
    section6_even_t_impossible ht2 heven htdvd hp1
  jerabek_zpp_contrast := fun hp4 hp13 hndvd hqr =>
    jerabek_cipolla_vs_kk24_degree_contrast hp4 hp13 hndvd hqr

/-! ## Section 2: Certified Counterexamples & Boundary Witnesses Suite -/

/-- Packaged suite of all machine-verified counterexamples, tightness witnesses, and boundary
repairs across `Lemma 5`, `Lemmas 7 & 8`, `Theorems 1, 2, 3, 6`, and `Section 6`. -/
structure AdversarialRepairsSuite : Prop where
  -- `Theorem 1` counterexample at `p = 5`: `f(X) = 2 * X - 1` has `deg = 1 < 4 / 3`.
  thm1_p5_ce :
    let f : (ZMod 5)[X] := C 2 * X - 1
    ComputesModSqrt 5 f ∧ f.natDegree = 1 ∧ 3 * f.natDegree < 5 - 1
  -- Refutation of raw `2 * d ≥ (p - 1) / 2 - e` at `d = 0` (`f = 1`) for every odd prime `p ≥ 5`.
  elementary_d0_refutation :
    ∀ {p : ℕ} [Fact p.Prime], 5 ≤ p →
      let e := (p - 1) / 2 - 1
      ComputesModSqrtWithError p (1 : (ZMod p)[X]) e ∧
      (1 : (ZMod p)[X]).natDegree = 0 ∧
      2 * (1 : (ZMod p)[X]).natDegree + e < (p - 1) / 2
  -- `GF(5^2)` refutation of `B(X)^p = B(X^p)` over non-prime finite fields.
  rem1_gf25_refutation :
    let B : Polynomial F25 := C f25Alpha * X
    B ^ 5 ≠ B.comp (X ^ 5)
  -- `Theorem 6` concrete tightness witness at `p = 7, m = 3` (`X ^ 2 + X + 3`).
  thm6_p7_m3_witness :
    let f : (ZMod 7)[X] := X ^ 2 + X + C 3
    f.natDegree = 2 ∧
    (∀ a ∈ subgroupRoots 7 3, f.eval a ^ 2 = (C (4 : ZMod 7)).eval a) ∧
    f ^ 2 ≠ C (4 : ZMod 7) ∧ f ^ 2 ≠ C (4 : ZMod 7) * X ^ 3
  -- `Section 6` counterexample at `p = 5, t = 4, e = 0` (`f = 1`).
  sec6_p5_t4_ce :
    (4 ∣ 5 - 1) ∧ ¬ (4 ^ 2 ∣ 5 + 4 - 1) ∧
    ComputesModTthRoot 5 4 (1 : (ZMod 5)[X]) ∧
    (1 : (ZMod 5)[X]).natDegree = 0 ∧
    4 * 5 * (1 : (ZMod 5)[X]).natDegree < 2 * (5 - 1)
  -- `Section 6` concrete odd-`t` witness at `t = 3, p = 13` (`X ^ 3`).
  sec6_t3_p13_witness :
    ¬ (3 ^ 2 ∣ 13 + 3 - 1) ∧
    ComputesModTthRoot 13 3 (X ^ 3 : (ZMod 13)[X]) ∧
    (X ^ 3 : (ZMod 13)[X]).natDegree = 3
  -- `Lemma 7` polynomial-collapse counterexample `f = (1 + X)^2, g = 1 + X` (`A = 0`).
  lem7_poly_collapse_ce :
    let f : Polynomial ℚ := (1 + X) ^ 2
    let g : PowerSeries ℚ := ((1 + X : Polynomial ℚ) : PowerSeries ℚ)
    f.natDegree = 2 ∧ f.coeff 0 = 1 ∧ g ^ 2 = (f : PowerSeries ℚ) ∧
    (∀ k ≥ 2, PowerSeries.coeff k g = 0)
  -- `Lemma 8` zero-polynomial counterexample `exp(0) = 1` (`f = 0`).
  lem8_zero_poly_ce :
    expPoly (0 : Polynomial ℚ) = 1 ∧
    (∀ k ≥ 1, PowerSeries.coeff k (expPoly (0 : Polynomial ℚ)) = 0)
  -- `Lemma 8` tightness witness `exp(X ^ d)` achieving `d - 1` consecutive zeros.
  lem8_tight_witness :
    ∀ {d : ℕ}, 1 ≤ d →
      PowerSeries.coeff 0 (expPoly (X ^ d : Polynomial ℚ)) = 1 ∧
      PowerSeries.coeff d (expPoly (X ^ d : Polynomial ℚ)) = 1 ∧
      (∀ k, 0 < k → k < d → PowerSeries.coeff k (expPoly (X ^ d : Polynomial ℚ)) = 0)
  -- Constant square-root witness at `p = 3 ≡ 3 (mod 4)` (`deg = 0 < (3 + 1) / 4 = 1`).
  mod3_p3_const_witness :
    ComputesModSqrt 3 (1 : (ZMod 3)[X]) ∧ (1 : (ZMod 3)[X]).natDegree = 0

/-- Constructor certifying `AdversarialRepairsSuite`. -/
theorem adversarialRepairsSuite_cert : AdversarialRepairsSuite where
  thm1_p5_ce := theorem1_p5_counterexample
  elementary_d0_refutation := fun hp5 => refute_raw_two_d_elementary_bound hp5
  rem1_gf25_refutation := remark1_frobenius_fails_gf25
  thm6_p7_m3_witness := theorem6_tight_witness_p7_m3
  sec6_p5_t4_ce := section6_p5_t4_counterexample
  sec6_t3_p13_witness := section6_t3_p13_cube_root_witness
  lem7_poly_collapse_ce := lemma7_counterexample_poly_collapse
  lem8_zero_poly_ce := lemma8_counterexample_zero_poly
  lem8_tight_witness := fun hd => lemma8_tight_witness_exp_X_pow hd
  mod3_p3_const_witness := modSqrt_p3_const_witness

/-! ## Section 3: Master Atlas Theorem -/

/-- Master atlas bundling all four Kedlaya–Kopparty (CCC 2024) formalization suites
(`ZeroGapDerivativeSuite`, `ModSqrtLowerBoundsSuite`, `UpperBoundsAndTthRootsSuite`, and
`AdversarialRepairsSuite`) for Sections 2, 3, 4, and 6. -/
theorem kedlayaK24_modSqrt_degree_atlas :
    ZeroGapDerivativeSuite ∧
    ModSqrtLowerBoundsSuite ∧
    UpperBoundsAndTthRootsSuite ∧
    AdversarialRepairsSuite :=
  ⟨zeroGapDerivativeSuite_cert,
   modSqrtLowerBoundsSuite_cert,
   upperBoundsAndTthRootsSuite_cert,
   adversarialRepairsSuite_cert⟩

end PNP.KedlayaK24ModSqrtDegreeAtlas
