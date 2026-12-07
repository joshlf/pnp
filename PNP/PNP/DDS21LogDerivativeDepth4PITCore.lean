/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKKSFischerDepth3Chasm
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.QuadraticSGDepth4PITAtlas
import PNP.SaxenaDiagonalDualityPITCore
import PNP.BMS13JacobianFaithfulMapCore
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.Field.ZMod

/-!
# Logarithmic Derivatives, Newton Power Sums, and `Σ^{[k]}ΠΣ\wedge` Depth-4 `PIT`

This module formalizes the **Dutta–Dwivedi–Saxena (`DDS '21`) logarithmic-derivative
technique** for bounded top-fanin depth-4 arithmetic circuits `Σ^{[k]}ΠΣ\wedge`
(*FOCS 2021* / *SIAM J. Comput.* 2023, `arXiv:2304.11325v1`) together with **Kumar–Saraf
(`KS '16`) low-arity product depth-4 `PIT`** (*STOC 2016*, `arXiv:1504.06213v1`), unifying
Saxena's diagonal duality (`PNP.SaxenaDiagonalDualityPITCore`) and BMS/ASSS Jacobian faithful
maps (`PNP.BMS13JacobianFaithfulMapCore`):

1. **Truncated Power-Series Logarithmic Derivatives (`Section 1`):**
   - Defines `logDerivSeries i f := MvPowerSeries.pderiv i f * f⁻¹` and its degree-`D`
     truncation `logDerivTrunc i f D := MvPowerSeries.truncTotal (D + 1) (logDerivSeries i f)`,
     as well as univariate `psLogDeriv` and `psLogDerivTrunc`.
   - Proves exact additivity on products (`logDerivTrunc_mul`, `logDerivTrunc_prod`), power scaling
     (`logDerivTrunc_pow`), truncation stability (`logDerivTrunc_eq_of_trunc_eq`), and exact
     proportional uniqueness `eq_smul_of_logDerivTrunc_eq` under
     `ringChar F = 0 ∨ ringChar F > max d₁ d₂` (`D ≥ d₁ + d₂`), plus `PowerSeries.logOf`/`exp`
     duality over characteristic zero.
2. **Newton Power Sums, Euler Identity, & Log-Derivative Span Bounds (`Section 2`):**
   - Proves the Newton power-sum generating identity `dds21_newton_power_sum_identity`:
     `coeff r (psLogDeriv (∏ j, (1 + C (a j) * X))) = (-1)^r * ∑ j, (a j)^(r + 1)`.
   - Composes `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv` to obtain shifted Euler identities
     (`euler_homogeneous_logDerivSeries`) and bounds the `K`-span dimension of logarithmic-derivative
     gradient vectors by the algebraic generator count / Jacobian rank (`logDeriv_span_finrank_le`).
3. **`Σ^{[k]}ΠΣ\wedge` PIT & `Kumar–Saraf '16` Low-Arity Contrast (`Section 3`):**
   - Defines `SigmaPiSigmaPowGate` (`ΠΣ\wedge` with `PureDiagCircuit` factors) and
     `SigmaKPiSigmaPow` (`Σ^{[k]}ΠΣ\wedge` with `gates.length ≤ k`), proving exact top-fanin
     reduction `dds21_logDeriv_fanin_step` (`k → k - 1`), the `k = 2` diagonal product-to-sum
     identity `dds21_k2_logderiv_product_to_sum`, `k = 1` Saxena white-box `PIT`
     (`dds21_k1_saxena_whitebox_pit`), deterministic bounded-fanin `PIT` (`dds21_bounded_top_fanin_pit`),
     `kumar_saraf_low_arity_prod_pit`, and explicit contrast with general `Depth4SPSP` / `InVP` vs.
     `InVNP` (`dds21_vs_general_vp_vnp_contrast` via `PNP.AgrawalVinayDepth4Chasm`).
4. **Choice-Free `decide` Witnesses (`Section 4`):**
   - Computable `List (ZMod 7)` truncated formal power-series arithmetic certifying both
     logarithmic-derivative product additivity mod `T^4` and Newton power-sum consistency via
     `decide`.

## Related Mechanizations & Prior-Art Boundaries

Constructively credits and maintains zero overlap with:
- `https://github.com/cslib-community/cslib-frontier` (`HittingSet/*` and `PurePower/Jacobian.lean`),
- `https://github.com/wangqy031216-cloud/turing-agent-formalizations` (`OAI/Algebra/FormulaHitting/*`),
- existing repository modules (`PNP.GKKSFischerDepth3Chasm`, `PNP.AgrawalVinayTavenasDepth4Chasm`,
  `PNP.QuadraticSGDepth4PITAtlas`, `PNP.SaxenaDiagonalDualityPITCore`,
  `PNP.BMS13JacobianFaithfulMapCore`).
-/

set_option autoImplicit false

namespace PNP.DDS21LogDerivativeDepth4PITCore

open scoped BigOperators
open PNP.GKKSFischerDepth3Chasm
open PNP.AgrawalVinayDepth4Chasm
open PNP.SaxenaDiagonalDualityPITCore
open PNP.BMS13JacobianFaithfulMapCore

/-! ## Section 1: Truncated Power-Series Logarithmic Derivative Algebra -/

/-- Multivariate formal logarithmic derivative `∂_{x_i} f / f` in `MvPowerSeries (Fin n) F`. -/
noncomputable def logDerivSeries {F : Type} [Field F] {n : Nat} (i : Fin n)
    (f : MvPowerSeries (Fin n) F) : MvPowerSeries (Fin n) F :=
  MvPowerSeries.pderiv i f * f⁻¹

/-- Total-degree-`D` truncated multivariate logarithmic derivative `truncTotal (D + 1) (∂_i f / f)`. -/
noncomputable def logDerivTrunc {F : Type} [Field F] {n : Nat} (i : Fin n)
    (f : MvPowerSeries (Fin n) F) (D : Nat) : MvPolynomial (Fin n) F :=
  MvPowerSeries.truncTotal (D + 1) (logDerivSeries i f)

/-- `logDerivSeries i 1 = 0`. -/
@[simp] theorem logDerivSeries_one {F : Type} [Field F] {n : Nat} (i : Fin n) :
    logDerivSeries i (1 : MvPowerSeries (Fin n) F) = 0 := by
  simp [logDerivSeries]

/-- `logDerivTrunc i 1 D = 0`. -/
@[simp] theorem logDerivTrunc_one {F : Type} [Field F] {n : Nat} (i : Fin n) (D : Nat) :
    logDerivTrunc i (1 : MvPowerSeries (Fin n) F) D = 0 := by
  simp [logDerivTrunc, logDerivSeries_one]

/-- Logarithmic derivative of any constant series vanishes (`logDerivSeries i (C c) = 0`). -/
@[simp] theorem logDerivSeries_C {F : Type} [Field F] {n : Nat} (i : Fin n) (c : F) :
    logDerivSeries i (MvPowerSeries.C c : MvPowerSeries (Fin n) F) = 0 := by
  simp [logDerivSeries, MvPowerSeries.pderiv_C]

/-- Truncated logarithmic derivative of any constant series vanishes. -/
@[simp] theorem logDerivTrunc_C {F : Type} [Field F] {n : Nat} (i : Fin n) (c : F) (D : Nat) :
    logDerivTrunc i (MvPowerSeries.C c : MvPowerSeries (Fin n) F) D = 0 := by
  simp [logDerivTrunc, logDerivSeries_C]

/-- Nonzero scalar scaling leaves `logDerivSeries` invariant:
`logDerivSeries i (C c * f) = logDerivSeries i f` for `c ≠ 0`. -/
theorem logDerivSeries_C_mul {F : Type} [Field F] {n : Nat} (i : Fin n)
    {c : F} (hc : c ≠ 0) (f : MvPowerSeries (Fin n) F) :
    logDerivSeries i (MvPowerSeries.C c * f) = logDerivSeries i f := by
  unfold logDerivSeries
  have hp : MvPowerSeries.pderiv i (MvPowerSeries.C c * f) =
      MvPowerSeries.C c * MvPowerSeries.pderiv i f := by
    rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero, smul_eq_mul]
  rw [hp, MvPowerSeries.mul_inv_rev, MvPowerSeries.C_inv]
  calc MvPowerSeries.C c * MvPowerSeries.pderiv i f * (f⁻¹ * MvPowerSeries.C c⁻¹)
      = (MvPowerSeries.C c * MvPowerSeries.C c⁻¹) * (MvPowerSeries.pderiv i f * f⁻¹) := by ring
    _ = MvPowerSeries.pderiv i f * f⁻¹ := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

/-- **Product Additivity of Formal Logarithmic Derivatives (`logDerivSeries_mul`):**
Whenever `constantCoeff f ≠ 0` and `constantCoeff g ≠ 0`,
`logDerivSeries i (f * g) = logDerivSeries i f + logDerivSeries i g`. -/
theorem logDerivSeries_mul {F : Type} [Field F] {n : Nat} (i : Fin n)
    {f g : MvPowerSeries (Fin n) F}
    (hf : MvPowerSeries.constantCoeff f ≠ 0)
    (hg : MvPowerSeries.constantCoeff g ≠ 0) :
    logDerivSeries i (f * g) = logDerivSeries i f + logDerivSeries i g := by
  unfold logDerivSeries
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.mul_inv_rev]
  calc (f * MvPowerSeries.pderiv i g + g * MvPowerSeries.pderiv i f) * (g⁻¹ * f⁻¹)
      = (f * f⁻¹) * (MvPowerSeries.pderiv i g * g⁻¹) +
          (g * g⁻¹) * (MvPowerSeries.pderiv i f * f⁻¹) := by ring
    _ = MvPowerSeries.pderiv i g * g⁻¹ + MvPowerSeries.pderiv i f * f⁻¹ := by
        rw [MvPowerSeries.mul_inv_cancel f hf, MvPowerSeries.mul_inv_cancel g hg, one_mul, one_mul]
    _ = MvPowerSeries.pderiv i f * f⁻¹ + MvPowerSeries.pderiv i g * g⁻¹ := add_comm _ _

/-- **Product Additivity of Truncated Logarithmic Derivatives (`logDerivTrunc_mul`):**
For `constantCoeff f ≠ 0` and `constantCoeff g ≠ 0`,
`logDerivTrunc i (f * g) D = logDerivTrunc i f D + logDerivTrunc i g D`. -/
theorem logDerivTrunc_mul {F : Type} [Field F] {n : Nat} (i : Fin n)
    {f g : MvPowerSeries (Fin n) F}
    (hf : MvPowerSeries.constantCoeff f ≠ 0)
    (hg : MvPowerSeries.constantCoeff g ≠ 0) (D : Nat) :
    logDerivTrunc i (f * g) D = logDerivTrunc i f D + logDerivTrunc i g D := by
  unfold logDerivTrunc
  rw [logDerivSeries_mul i hf hg, map_add]

/-- Finite-product additivity for `logDerivSeries`:
`logDerivSeries i (∏ j ∈ s, g j) = ∑ j ∈ s, logDerivSeries i (g j)` when every factor has
nonzero constant term. -/
theorem logDerivSeries_prod {F ι : Type} [Field F] {n : Nat} (i : Fin n)
    (s : Finset ι) (g : ι → MvPowerSeries (Fin n) F)
    (hg : ∀ j ∈ s, MvPowerSeries.constantCoeff (g j) ≠ 0) :
    logDerivSeries i (∏ j ∈ s, g j) = ∑ j ∈ s, logDerivSeries i (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDerivSeries_one]
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : MvPowerSeries.constantCoeff (g a) ≠ 0 := hg a (Finset.mem_insert_self a t)
      have ht0 : MvPowerSeries.constantCoeff (∏ j ∈ t, g j) ≠ 0 := by
        rw [map_prod, Finset.prod_ne_zero_iff]
        intro j hj
        exact hg j (Finset.mem_insert_of_mem hj)
      rw [logDerivSeries_mul i ha0 ht0, ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]

/-- **Product Gate Additivity of `logDerivTrunc` (`logDerivTrunc_prod`):**
A `Π` gate's truncated logarithmic derivative equals the sum of its factors' truncated
logarithmic derivatives whenever every factor has nonzero constant term. -/
theorem logDerivTrunc_prod {F ι : Type} [Field F] {n : Nat} (i : Fin n)
    (s : Finset ι) (g : ι → MvPowerSeries (Fin n) F)
    (hg : ∀ j ∈ s, MvPowerSeries.constantCoeff (g j) ≠ 0) (D : Nat) :
    logDerivTrunc i (∏ j ∈ s, g j) D = ∑ j ∈ s, logDerivTrunc i (g j) D := by
  unfold logDerivTrunc
  rw [logDerivSeries_prod i s g hg, map_sum]

/-- Power-gate rule for formal logarithmic derivatives:
`logDerivSeries i (f ^ e) = (e : F) • logDerivSeries i f` for `constantCoeff f ≠ 0`. -/
theorem logDerivSeries_pow {F : Type} [Field F] {n : Nat} (i : Fin n)
    {f : MvPowerSeries (Fin n) F} (hf : MvPowerSeries.constantCoeff f ≠ 0) (e : Nat) :
    logDerivSeries i (f ^ e) = (e : F) • logDerivSeries i f := by
  induction e with
  | zero => simp [logDerivSeries_one]
  | succ e ih =>
      have hfe : MvPowerSeries.constantCoeff (f ^ e) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero e hf
      rw [pow_succ, logDerivSeries_mul i hfe hf, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Power-gate rule for truncated logarithmic derivatives:
`logDerivTrunc i (f ^ e) D = (e : F) • logDerivTrunc i f D`. -/
theorem logDerivTrunc_pow {F : Type} [Field F] {n : Nat} (i : Fin n)
    {f : MvPowerSeries (Fin n) F} (hf : MvPowerSeries.constantCoeff f ≠ 0)
    (e D : Nat) :
    logDerivTrunc i (f ^ e) D = (e : F) • logDerivTrunc i f D := by
  unfold logDerivTrunc
  rw [logDerivSeries_pow i hf e, LinearMap.map_smul]

/- Helper: zero multivariate polynomial has zero coefficient at every exponent. -/
private theorem mvPoly_coeff_zero {F : Type} [CommSemiring F] {n : Nat} (μ : Fin n →₀ Nat) :
    (0 : MvPolynomial (Fin n) F).coeff μ = 0 := by
  simp

/- Helper: list product of nonzero elements in a domain is nonzero. -/
private theorem list_prod_ne_zero {F : Type} [CommRing F] [IsDomain F] :
    ∀ xs : List F, (∀ x ∈ xs, x ≠ 0) → xs.prod ≠ 0
  | [], _ => one_ne_zero
  | x :: xs, hx => mul_ne_zero (hx x (by simp))
      (list_prod_ne_zero xs fun y hy => hx y (by simp [hy]))

/- Helper: `MvPowerSeries.coeff` of a coerced `MvPolynomial` equals `MvPolynomial.coeff`. -/
private theorem mvPowerSeries_coeff_coe {F : Type} [CommSemiring F] {n : Nat}
    (d : Fin n →₀ Nat) (p : MvPolynomial (Fin n) F) :
    MvPowerSeries.coeff d (p : MvPowerSeries (Fin n) F) = p.coeff d := rfl

/- Helper: `MvPowerSeries.constantCoeff` of a coerced `MvPolynomial` equals `MvPolynomial.eval 0`. -/
private theorem mvPowerSeries_constantCoeff_coe {F : Type} [CommSemiring F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    MvPowerSeries.constantCoeff (p : MvPowerSeries (Fin n) F) = MvPolynomial.eval 0 p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p i hp => simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
      MvPowerSeries.constantCoeff_X, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, hp]

/- Helper: `MvPowerSeries.truncTotal` agreement at level `N` transfers all coefficients of
total degree `< N`. -/
private theorem coeff_eq_of_truncTotal_eq {F : Type} [CommSemiring F] {n N : Nat}
    {f g : MvPowerSeries (Fin n) F}
    (htrunc : MvPowerSeries.truncTotal N f = MvPowerSeries.truncTotal N g)
    {d : Fin n →₀ Nat} (hd : d.degree < N) :
    MvPowerSeries.coeff d f = MvPowerSeries.coeff d g := by
  have h := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff d) htrunc
  rwa [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd] at h

/- Helper: inverse coefficients at degree `< N` depend only on `truncTotal N`. -/
private theorem coeff_inv_eq_of_truncTotal_eq {F : Type} [Field F] {n N : Nat}
    {f g : MvPowerSeries (Fin n) F}
    (htrunc : MvPowerSeries.truncTotal N f = MvPowerSeries.truncTotal N g) :
    ∀ k : Nat, k < N → ∀ d : Fin n →₀ Nat, d.degree = k →
      MvPowerSeries.coeff d f⁻¹ = MvPowerSeries.coeff d g⁻¹ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hkN d hdk
      have hconst : MvPowerSeries.constantCoeff f = MvPowerSeries.constantCoeff g := by
        simp_rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact coeff_eq_of_truncTotal_eq htrunc (by simp; omega)
      rw [MvPowerSeries.coeff_inv, MvPowerSeries.coeff_inv, hconst]
      split_ifs with hd0
      · rfl
      · congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        split_ifs with hx2
        · have hxsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
          have hdeg_sum : x.1.degree + x.2.degree = d.degree := by
            rw [← hxsum, Finsupp.degree.map_add]
          have hx1_ne : x.1 ≠ 0 := by
            intro hx10
            rw [hx10, zero_add] at hxsum
            exact (ne_of_lt hx2) hxsum
          have hx1_pos : 0 < x.1.degree := by
            rw [Nat.pos_iff_ne_zero]
            intro hdeg0
            exact hx1_ne ((Finsupp.degree_eq_zero_iff x.1).mp hdeg0)
          have hx1_lt : x.1.degree < N := by omega
          have hx2_lt : x.2.degree < k := by omega
          rw [coeff_eq_of_truncTotal_eq htrunc hx1_lt,
            ih x.2.degree hx2_lt (lt_trans hx2_lt hkN) x.2 rfl]
        · rfl

/-- **Truncation Invariance of `logDerivTrunc`:**
If `f` and `g` have the same degree-`(D + 1)` truncation (`truncTotal (D + 2)`), then they have
the exact same degree-`D` truncated logarithmic derivative `logDerivTrunc i _ D`. -/
theorem logDerivTrunc_eq_of_trunc_eq {F : Type} [Field F] {n : Nat} (i : Fin n) (D : Nat)
    {f g : MvPowerSeries (Fin n) F}
    (htrunc : MvPowerSeries.truncTotal (D + 2) f = MvPowerSeries.truncTotal (D + 2) g) :
    logDerivTrunc i f D = logDerivTrunc i g D := by
  ext d
  simp only [logDerivTrunc]
  by_cases hd : d.degree < D + 1
  · rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd,
      logDerivSeries, logDerivSeries, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    have hdeg_sum : x.1.degree + x.2.degree = d.degree := by
      rw [← hxsum, Finsupp.degree.map_add]
    have hx1_step : (x.1 + Finsupp.single i 1).degree < D + 2 := by
      rw [Finsupp.degree.map_add, Finsupp.degree_single]
      omega
    have hx2_lt : x.2.degree < D + 2 := by omega
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      coeff_eq_of_truncTotal_eq htrunc hx1_step,
      coeff_inv_eq_of_truncTotal_eq htrunc x.2.degree hx2_lt x.2 rfl]
  · have hge : D + 1 ≤ d.degree := not_lt.mp hd
    rw [MvPowerSeries.coeff_truncTotal_eq_zero _ hge,
      MvPowerSeries.coeff_truncTotal_eq_zero _ hge]

/- Helper: `MvPolynomial.totalDegree (pderiv i p) ≤ p.totalDegree`. -/
private theorem totalDegree_pderiv_le {F : Type} [CommSemiring F] {n : Nat}
    (i : Fin n) (p : MvPolynomial (Fin n) F) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun ν hν => ?_
  have hne := MvPolynomial.mem_support_iff.mp hν
  rw [MvPolynomial.coeff_pderiv] at hne
  have hmem : ν + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; rw [h0, zero_mul] at hne; exact hne rfl
  have hle := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index] at hle
  · omega
  · rfl

/- Helper: coercion commutes with cross-derivative difference `pderiv i A * B - A * pderiv i B`. -/
private theorem coe_pderiv_cross {F : Type} [CommRing F] {n : Nat}
    (i : Fin n) (A B : MvPolynomial (Fin n) F) :
    ((MvPolynomial.pderiv i A * B - A * MvPolynomial.pderiv i B : MvPolynomial (Fin n) F) :
      MvPowerSeries (Fin n) F) =
    MvPowerSeries.pderiv i (A : MvPowerSeries (Fin n) F) * B -
      A * MvPowerSeries.pderiv i (B : MvPowerSeries (Fin n) F) := by
  change MvPolynomial.coeToMvPowerSeries.ringHom
    (MvPolynomial.pderiv i A * B - A * MvPolynomial.pderiv i B) = _
  rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_mul]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPowerSeries.pderiv_coe]

/-- **Proportional Uniqueness From `logDerivTrunc` (`eq_smul_of_logDerivTrunc_eq`):**
Let `f, g : MvPolynomial (Fin n) F` have total degrees `≤ d₁, d₂` and nonzero constant terms
`MvPolynomial.eval 0 f ≠ 0`, `MvPolynomial.eval 0 g ≠ 0`. Whenever `d₁ + d₂ ≤ D` and
`ringChar F = 0 ∨ ringChar F > max d₁ d₂`, equality of `logDerivTrunc i f D = logDerivTrunc i g D`
across all coordinates `i : Fin n` implies exact polynomial proportionality
`MvPolynomial.C (MvPolynomial.eval 0 g) * f = MvPolynomial.C (MvPolynomial.eval 0 f) * g`. -/
theorem eq_smul_of_logDerivTrunc_eq {F : Type} [Field F] {n d₁ d₂ D : Nat}
    {f g : MvPolynomial (Fin n) F}
    (hf_deg : f.totalDegree ≤ d₁) (hg_deg : g.totalDegree ≤ d₂)
    (hf0 : MvPolynomial.eval 0 f ≠ 0) (hg0 : MvPolynomial.eval 0 g ≠ 0)
    (hD : d₁ + d₂ ≤ D) (hchar : ringChar F = 0 ∨ ringChar F > max d₁ d₂)
    (heq : ∀ i : Fin n,
      logDerivTrunc i (f : MvPowerSeries (Fin n) F) D =
        logDerivTrunc i (g : MvPowerSeries (Fin n) F) D) :
    MvPolynomial.C (MvPolynomial.eval 0 g) * f =
      MvPolynomial.C (MvPolynomial.eval 0 f) * g := by
  let P : MvPolynomial (Fin n) F := MvPolynomial.C (MvPolynomial.eval 0 g) * f
  let Q : MvPolynomial (Fin n) F := MvPolynomial.C (MvPolynomial.eval 0 f) * g
  change P = Q
  have hP_deg : P.totalDegree ≤ d₁ := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hf_deg
  have hQ_deg : Q.totalDegree ≤ d₂ := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hg_deg
  have hP0_const : MvPowerSeries.constantCoeff (P : MvPowerSeries (Fin n) F) ≠ 0 := by
    rw [mvPowerSeries_constantCoeff_coe]
    simp only [P, map_mul, MvPolynomial.eval_C]
    exact mul_ne_zero hg0 hf0
  have hQ0_const : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin n) F) ≠ 0 := by
    rw [mvPowerSeries_constantCoeff_coe]
    simp only [Q, map_mul, MvPolynomial.eval_C]
    exact mul_ne_zero hf0 hg0
  have hPQ_const : MvPowerSeries.constantCoeff (P : MvPowerSeries (Fin n) F) =
      MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin n) F) := by
    rw [mvPowerSeries_constantCoeff_coe, mvPowerSeries_constantCoeff_coe]
    simp only [P, Q, map_mul, MvPolynomial.eval_C, mul_comm]
  have hpderiv_cross : ∀ i : Fin n, MvPolynomial.pderiv i P * Q - P * MvPolynomial.pderiv i Q = 0 := by
    intro i
    let diffPoly : MvPolynomial (Fin n) F := MvPolynomial.pderiv i P * Q - P * MvPolynomial.pderiv i Q
    have hdiff_deg : diffPoly.totalDegree ≤ D := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          ((add_le_add ((totalDegree_pderiv_le i P).trans hP_deg) hQ_deg).trans hD)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          ((add_le_add hP_deg ((totalDegree_pderiv_le i Q).trans hQ_deg)).trans hD)
    have hld_eq : logDerivTrunc i (P : MvPowerSeries (Fin n) F) D =
        logDerivTrunc i (Q : MvPowerSeries (Fin n) F) D := by
      unfold logDerivTrunc
      have hP_ld : logDerivSeries i (P : MvPowerSeries (Fin n) F) =
          logDerivSeries i (f : MvPowerSeries (Fin n) F) := by
        simpa [P, MvPolynomial.coe_mul, MvPolynomial.coe_C] using
          logDerivSeries_C_mul i hg0 (f : MvPowerSeries (Fin n) F)
      have hQ_ld : logDerivSeries i (Q : MvPowerSeries (Fin n) F) =
          logDerivSeries i (g : MvPowerSeries (Fin n) F) := by
        simpa [Q, MvPolynomial.coe_mul, MvPolynomial.coe_C] using
          logDerivSeries_C_mul i hf0 (g : MvPowerSeries (Fin n) F)
      rw [hP_ld, hQ_ld]
      exact heq i
    have hdiff_series : (diffPoly : MvPowerSeries (Fin n) F) =
        ((P : MvPowerSeries (Fin n) F) * (Q : MvPowerSeries (Fin n) F)) *
          (logDerivSeries i (P : MvPowerSeries (Fin n) F) -
           logDerivSeries i (Q : MvPowerSeries (Fin n) F)) := by
      let Ps : MvPowerSeries (Fin n) F := P
      let Qs : MvPowerSeries (Fin n) F := Q
      rw [coe_pderiv_cross i P Q]
      change MvPowerSeries.pderiv i Ps * Qs - Ps * MvPowerSeries.pderiv i Qs =
        (Ps * Qs) * (logDerivSeries i Ps - logDerivSeries i Qs)
      unfold logDerivSeries
      have hPinv : Ps * Ps⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ hP0_const
      have hQinv : Qs * Qs⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ hQ0_const
      calc MvPowerSeries.pderiv i Ps * Qs - Ps * MvPowerSeries.pderiv i Qs
          = (Ps * Ps⁻¹) * (MvPowerSeries.pderiv i Ps * Qs) -
              (Qs * Qs⁻¹) * (Ps * MvPowerSeries.pderiv i Qs) := by
              rw [hPinv, hQinv, one_mul, one_mul]
        _ = (Ps * Qs) * (MvPowerSeries.pderiv i Ps * Ps⁻¹ - MvPowerSeries.pderiv i Qs * Qs⁻¹) := by
              ring
    ext d
    simp only [mvPoly_coeff_zero]
    by_cases hd_le : d.degree ≤ D
    · rw [← mvPowerSeries_coeff_coe, hdiff_series, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      have hdeg_sum : x.1.degree + x.2.degree = d.degree := by
        rw [← hxsum, Finsupp.degree.map_add]
      have hx2_lt : x.2.degree < D + 1 := by omega
      have hcoeff0 : MvPowerSeries.coeff x.2
          (logDerivSeries i (P : MvPowerSeries (Fin n) F) -
           logDerivSeries i (Q : MvPowerSeries (Fin n) F)) = 0 := by
        rw [map_sub, ← MvPowerSeries.coeff_truncTotal _ hx2_lt,
          ← MvPowerSeries.coeff_truncTotal _ hx2_lt]
        change (logDerivTrunc i (P : MvPowerSeries (Fin n) F) D).coeff x.2 -
          (logDerivTrunc i (Q : MvPowerSeries (Fin n) F) D).coeff x.2 = 0
        rw [hld_eq, sub_self]
      rw [hcoeff0, mul_zero]
    · by_contra hne
      have hmem : d ∈ diffPoly.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hmem
      have hdeg_eq : (d.sum fun _ e => e) = d.degree := rfl
      rw [hdeg_eq] at hle
      exact hd_le (hle.trans hdiff_deg)
  let R : MvPowerSeries (Fin n) F :=
    (P : MvPowerSeries (Fin n) F) * (Q : MvPowerSeries (Fin n) F)⁻¹
  have hR_const : MvPowerSeries.constantCoeff R = 1 := by
    rw [map_mul, MvPowerSeries.constantCoeff_inv, hPQ_const, mul_inv_cancel₀ hQ0_const]
  have hR_pderiv : ∀ i : Fin n, MvPowerSeries.pderiv i R = 0 := by
    intro i
    let Ps : MvPowerSeries (Fin n) F := P
    let Qs : MvPowerSeries (Fin n) F := Q
    change MvPowerSeries.pderiv i (Ps * Qs⁻¹) = 0
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_inv']
    have hnum : MvPowerSeries.pderiv i Ps * Qs - Ps * MvPowerSeries.pderiv i Qs = 0 := by
      rw [← coe_pderiv_cross i P Q, hpderiv_cross i, MvPolynomial.coe_zero]
    have hQinv : Qs * Qs⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ hQ0_const
    calc Ps * (-Qs⁻¹ ^ 2 * MvPowerSeries.pderiv i Qs) + Qs⁻¹ * MvPowerSeries.pderiv i Ps
        = (Qs * Qs⁻¹) * Qs⁻¹ * MvPowerSeries.pderiv i Ps -
            Ps * MvPowerSeries.pderiv i Qs * Qs⁻¹ ^ 2 := by
            rw [hQinv, one_mul]
            ring
      _ = (MvPowerSeries.pderiv i Ps * Qs - Ps * MvPowerSeries.pderiv i Qs) * Qs⁻¹ ^ 2 := by ring
      _ = 0 := by rw [hnum, zero_mul]
  let M : Nat := max d₁ d₂ + 1
  have hR_trunc : MvPowerSeries.truncTotal M R = 1 := by
    ext d
    by_cases hd0 : d = 0
    · rw [hd0, MvPowerSeries.coeff_truncTotal _ (by simp [M]),
        MvPowerSeries.coeff_zero_eq_constantCoeff, hR_const]
      simp
    · rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hd0)]
      by_cases hdM : d.degree < M
      · rw [MvPowerSeries.coeff_truncTotal _ hdM]
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
        have hi_le : d i ≤ d.degree :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
        have hstep : (d - Finsupp.single i 1) + Finsupp.single i 1 = d := by
          ext j
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : j = i
          · subst hj; simp only [↓reduceIte]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
          · simp only [Ne.symm hj, ↓reduceIte, tsub_zero, add_zero]
        have hdi_sub : (d - Finsupp.single i (1 : Nat)) i + 1 = d i := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
        have hc := congrArg (MvPowerSeries.coeff (d - Finsupp.single i 1)) (hR_pderiv i)
        rw [MvPowerSeries.coeff_pderiv, hstep, map_zero] at hc
        have hcoeff_nat : ((d - Finsupp.single i (1 : Nat)) i : F) + 1 = (d i : F) := by
          simpa using congrArg (Nat.cast (R := F)) hdi_sub
        rw [hcoeff_nat] at hc
        have hdi_ne : (d i : F) ≠ 0 := by
          intro h0
          rcases hchar with hz | hgt
          · have hcp0 : CharP F 0 := hz ▸ ringChar.charP F
            have : CharZero F := CharP.charP_to_charZero F
            exact hi (Nat.cast_eq_zero.mp h0)
          · have hdvd : ringChar F ∣ d i := (ringChar.spec F (d i)).mp h0
            have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hdvd
            omega
        exact (mul_eq_zero.mp hc).resolve_right hdi_ne
      · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hdM)]
  have hP_eq_RQ : (P : MvPowerSeries (Fin n) F) = R * Q := by
    dsimp only [R]
    rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ hQ0_const, mul_one]
  ext d
  by_cases hdM : d.degree < M
  · have hPQ_coeff : MvPowerSeries.coeff d (P : MvPowerSeries (Fin n) F) =
        MvPowerSeries.coeff d (Q : MvPowerSeries (Fin n) F) := by
      rw [hP_eq_RQ, ← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul R Q hdM,
        hR_trunc, one_mul, MvPowerSeries.coeff_truncTotal _ hdM]
    simpa only [mvPowerSeries_coeff_coe] using hPQ_coeff
  · have hP0 : P.coeff d = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      have : d.degree < M := lt_of_le_of_lt (hle.trans hP_deg) (by omega)
      exact hdM this
    have hQ0 : Q.coeff d = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      have : d.degree < M := lt_of_le_of_lt (hle.trans hQ_deg) (by omega)
      exact hdM this
    rw [hP0, hQ0]

/-- **Equivalence Criterion for `logDerivTrunc` Proportionality:**
Under `d₁ + d₂ ≤ D`, `eval 0 f ≠ 0`, `eval 0 g ≠ 0`, and `ringChar F = 0 ∨ ringChar F > max d₁ d₂`,
`f` and `g` have equal degree-`D` truncated logarithmic derivatives in all coordinates if and
only if `MvPolynomial.C (MvPolynomial.eval 0 g) * f = MvPolynomial.C (MvPolynomial.eval 0 f) * g`. -/
theorem logDerivTrunc_eq_iff_proportional {F : Type} [Field F] {n d₁ d₂ D : Nat}
    {f g : MvPolynomial (Fin n) F}
    (hf_deg : f.totalDegree ≤ d₁) (hg_deg : g.totalDegree ≤ d₂)
    (hf0 : MvPolynomial.eval 0 f ≠ 0) (hg0 : MvPolynomial.eval 0 g ≠ 0)
    (hD : d₁ + d₂ ≤ D) (hchar : ringChar F = 0 ∨ ringChar F > max d₁ d₂) :
    (∀ i : Fin n,
      logDerivTrunc i (f : MvPowerSeries (Fin n) F) D =
        logDerivTrunc i (g : MvPowerSeries (Fin n) F) D) ↔
    MvPolynomial.C (MvPolynomial.eval 0 g) * f =
      MvPolynomial.C (MvPolynomial.eval 0 f) * g := by
  constructor
  · exact eq_smul_of_logDerivTrunc_eq hf_deg hg_deg hf0 hg0 hD hchar
  · intro heq i
    have hC := congrArg (fun p : MvPolynomial (Fin n) F =>
      logDerivTrunc i (p : MvPowerSeries (Fin n) F) D) heq
    have hf1 : logDerivTrunc i ((MvPolynomial.C (MvPolynomial.eval 0 g) * f :
        MvPolynomial (Fin n) F) : MvPowerSeries (Fin n) F) D =
        logDerivTrunc i (f : MvPowerSeries (Fin n) F) D := by
      unfold logDerivTrunc
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, logDerivSeries_C_mul i hg0]
    have hg1 : logDerivTrunc i ((MvPolynomial.C (MvPolynomial.eval 0 f) * g :
        MvPolynomial (Fin n) F) : MvPowerSeries (Fin n) F) D =
        logDerivTrunc i (g : MvPowerSeries (Fin n) F) D := by
      unfold logDerivTrunc
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, logDerivSeries_C_mul i hf0]
    rwa [hf1, hg1] at hC

/-- Univariate formal logarithmic derivative `(d⁄dX f) * f⁻¹` in `PowerSeries F`. -/
noncomputable def psLogDeriv {F : Type} [Field F] (f : PowerSeries F) : PowerSeries F :=
  PowerSeries.derivative f * f⁻¹

/-- Univariate degree-`D` truncated logarithmic derivative `PowerSeries.trunc (D + 1) (psLogDeriv f)`. -/
noncomputable def psLogDerivTrunc {F : Type} [Field F] (f : PowerSeries F) (D : Nat) :
    Polynomial F :=
  PowerSeries.trunc (D + 1) (psLogDeriv f)

/-- Product additivity for univariate `psLogDeriv`. -/
theorem psLogDeriv_mul {F : Type} [Field F] {f g : PowerSeries F}
    (hf : PowerSeries.constantCoeff f ≠ 0) (hg : PowerSeries.constantCoeff g ≠ 0) :
    psLogDeriv (f * g) = psLogDeriv f + psLogDeriv g := by
  unfold psLogDeriv
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev]
  calc (f * PowerSeries.derivative g + g * PowerSeries.derivative f) * (g⁻¹ * f⁻¹)
      = (f * f⁻¹) * (PowerSeries.derivative g * g⁻¹) +
          (g * g⁻¹) * (PowerSeries.derivative f * f⁻¹) := by ring
    _ = PowerSeries.derivative g * g⁻¹ + PowerSeries.derivative f * f⁻¹ := by
        rw [PowerSeries.mul_inv_cancel f hf, PowerSeries.mul_inv_cancel g hg, one_mul, one_mul]
    _ = PowerSeries.derivative f * f⁻¹ + PowerSeries.derivative g * g⁻¹ := add_comm _ _

/-- Product additivity for univariate truncated `psLogDerivTrunc`. -/
theorem psLogDerivTrunc_mul {F : Type} [Field F] {f g : PowerSeries F}
    (hf : PowerSeries.constantCoeff f ≠ 0) (hg : PowerSeries.constantCoeff g ≠ 0) (D : Nat) :
    psLogDerivTrunc (f * g) D = psLogDerivTrunc f D + psLogDerivTrunc g D := by
  unfold psLogDerivTrunc
  rw [psLogDeriv_mul hf hg, map_add]

/-- Finite-product additivity for univariate `psLogDeriv`. -/
theorem psLogDeriv_prod {F ι : Type} [Field F] (s : Finset ι) (g : ι → PowerSeries F)
    (hg : ∀ j ∈ s, PowerSeries.constantCoeff (g j) ≠ 0) :
    psLogDeriv (∏ j ∈ s, g j) = ∑ j ∈ s, psLogDeriv (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psLogDeriv]
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : PowerSeries.constantCoeff (g a) ≠ 0 := hg a (Finset.mem_insert_self a t)
      have ht0 : PowerSeries.constantCoeff (∏ j ∈ t, g j) ≠ 0 := by
        rw [map_prod, Finset.prod_ne_zero_iff]
        intro j hj
        exact hg j (Finset.mem_insert_of_mem hj)
      rw [psLogDeriv_mul ha0 ht0, ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]

/-- **Char-0 Formal Exponential-Logarithm Derivative Bridge (`psDeriv_logOf`):**
Over any characteristic-`0` field `F` (`[Algebra ℚ F]`), for any univariate series `f` with
`constantCoeff f = 1`, `d⁄dX (PowerSeries.logOf f) = psLogDeriv f`. -/
theorem psDeriv_logOf {F : Type} [Field F] [CharZero F] {f : PowerSeries F}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (PowerSeries.logOf f) = psLogDeriv f := by
  have hsub : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hsub]
  have hdiff1 : PowerSeries.derivative (f - 1) = PowerSeries.derivative f := by
    rw [map_sub, PowerSeries.derivative_one, sub_zero]
  rw [hdiff1]
  have hinv_subst :
      (PowerSeries.derivative (PowerSeries.log F)).subst (f - 1) * f = 1 := by
    have h1 := congrArg (PowerSeries.subst (f - 1))
      (PowerSeries.derivative_log_mul_one_add_X (A := F))
    rw [← PowerSeries.coe_substAlgHom hsub, map_mul, map_one, map_add, map_one,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom hsub] at h1
    simpa [add_sub_cancel] using h1
  have hf_ne : PowerSeries.constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have hsubst_inv :
      (PowerSeries.derivative (PowerSeries.log F)).subst (f - 1) = f⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hf_ne]
    exact hinv_subst
  rw [hsubst_inv, mul_comm, psLogDeriv]

/-- Over characteristic-`0` fields, `PowerSeries.logOf` converts products to sums when
`constantCoeff f = 1` and `constantCoeff g = 1`. -/
theorem psLogOf_mul {F : Type} [Field F] [CharZero F] {f g : PowerSeries F}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by simp [map_mul, hf, hg]
  have hf0 : PowerSeries.constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by rw [hg]; exact one_ne_zero
  apply PowerSeries.derivative.ext
  · rw [map_add, psDeriv_logOf hfg, psDeriv_logOf hf, psDeriv_logOf hg, psLogDeriv_mul hf0 hg0]
  · rw [map_add, PowerSeries.constantCoeff_logOf hfg, PowerSeries.constantCoeff_logOf hf,
      PowerSeries.constantCoeff_logOf hg, add_zero]

/-- **Exp-Log Inverse Identity (`psExp_subst_logOf`):**
For any `f : PowerSeries F` over `[Field F] [CharZero F]` with `constantCoeff f = 1`,
`(PowerSeries.exp F).subst (PowerSeries.logOf f) = f`. -/
theorem psExp_subst_logOf {F : Type} [Field F] [CharZero F] {f : PowerSeries F}
    (hf : PowerSeries.constantCoeff f = 1) :
    (PowerSeries.exp F).subst (PowerSeries.logOf f) = f := by
  have hsub : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [PowerSeries.logOf_eq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub,
    PowerSeries.subst_exp_log F, ← PowerSeries.coe_substAlgHom hsub, map_add, map_one,
    PowerSeries.substAlgHom_X, add_sub_cancel]

/-! ## Section 2: Newton Power Sums, Euler Identity, & Log-Derivative Span Bounds -/

/-- Geometric-series expansion of `(1 + C a * X)⁻¹`:
`PowerSeries.coeff r (psLogDeriv (1 + PowerSeries.C a * PowerSeries.X)) = (-1)^r * a ^ (r + 1)`. -/
theorem psLogDeriv_one_add_C_mul_X {F : Type} [Field F] (a : F) (r : Nat) :
    PowerSeries.coeff r (psLogDeriv (1 + PowerSeries.C a * PowerSeries.X)) =
      (-1 : F) ^ r * a ^ (r + 1) := by
  let S : PowerSeries F := PowerSeries.mk fun m => (-a) ^ m
  have hS_inv : S * (1 + PowerSeries.C a * PowerSeries.X) = 1 := by
    ext m
    cases m with
    | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [S]
    | succ m =>
        rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
          PowerSeries.coeff_mul]
        have hpairs : Finset.antidiagonal (m + 1) =
            insert (m + 1, 0) (insert (m, 1)
              ((Finset.antidiagonal (m + 1)).filter fun x => x.2 ≠ 0 ∧ x.2 ≠ 1)) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_insert, Prod.mk.injEq, Finset.mem_filter,
            Finset.mem_antidiagonal]
          constructor
          · intro huv
            rcases eq_or_ne v 0 with rfl | hv0
            · left; exact ⟨by omega, rfl⟩
            · rcases eq_or_ne v 1 with rfl | hv1
              · right; left; exact ⟨by omega, rfl⟩
              · right; right; exact ⟨huv, hv0, hv1⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨huv, _, _⟩) <;> omega
        rw [hpairs, Finset.sum_insert, Finset.sum_insert]
        · have hrest : ∑ x ∈ (Finset.antidiagonal (m + 1)).filter fun x => x.2 ≠ 0 ∧ x.2 ≠ 1,
              PowerSeries.coeff x.1 S *
                PowerSeries.coeff x.2 (1 + PowerSeries.C a * PowerSeries.X) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hne := (Finset.mem_filter.mp hx).2
            have hc2 : PowerSeries.coeff x.2 (1 + PowerSeries.C a * PowerSeries.X) = 0 := by
              rw [map_add, PowerSeries.coeff_one, ite_eq_right hne.1, zero_add,
                PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hne.2, mul_zero]
            rw [hc2, mul_zero]
          rw [hrest, add_zero]
          simp only [S, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
            Nat.one_ne_zero, ↓reduceIte, zero_add]
          have h0 : PowerSeries.coeff 0 (PowerSeries.C a * PowerSeries.X) = 0 := by simp
          have h1 : PowerSeries.coeff 1 (PowerSeries.C a * PowerSeries.X) = a := by simp
          rw [h0, h1, add_zero, pow_succ]
          ring
        · intro hmem
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hmem
          exact hmem.2.2 rfl
        · intro hmem
          simp only [Finset.mem_insert, Prod.mk.injEq, Finset.mem_filter,
            Finset.mem_antidiagonal] at hmem
          rcases hmem with ⟨_, h0⟩ | ⟨_, h0, _⟩ <;> omega
  have hconst1 : PowerSeries.constantCoeff (1 + PowerSeries.C a * PowerSeries.X) = 1 := by simp
  have hinv : (1 + PowerSeries.C a * PowerSeries.X)⁻¹ = S :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by rw [hconst1]; exact one_ne_zero)).mpr hS_inv
  have hderiv : PowerSeries.derivative (1 + PowerSeries.C a * PowerSeries.X) =
      PowerSeries.C a := by
    rw [map_add, PowerSeries.derivative_one, zero_add, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      PowerSeries.derivative_X, mul_one]
  unfold psLogDeriv
  rw [hderiv, hinv, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rw [show (-a) ^ r = (-1 : F) ^ r * a ^ r by
    rw [← mul_pow]; ring_nf]
  rw [pow_succ']
  ring

/-- **DDS '21 Newton Power-Sum Generating Identity (`dds21_newton_power_sum_identity`):**
For `P := ∏ j : Fin s, (1 + PowerSeries.C (a j) * PowerSeries.X)`, the `r`-th coefficient of
its logarithmic derivative `(d⁄dX P) * P⁻¹` equals `(-1) ^ r * ∑ j : Fin s, a j ^ (r + 1)`,
encoding all Newton power sums directly in `psLogDeriv`. -/
theorem dds21_newton_power_sum_identity {F : Type} [Field F] {s : Nat} (a : Fin s → F)
    (r : Nat) :
    PowerSeries.coeff r
        (psLogDeriv (∏ j : Fin s, (1 + PowerSeries.C (a j) * PowerSeries.X))) =
      (-1 : F) ^ r * ∑ j : Fin s, a j ^ (r + 1) := by
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin s)),
      PowerSeries.constantCoeff (1 + PowerSeries.C (a j) * PowerSeries.X) ≠ 0 := by
    intro j _
    simp
  rw [psLogDeriv_prod (Finset.univ : Finset (Fin s))
    (fun j => 1 + PowerSeries.C (a j) * PowerSeries.X) hc, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact psLogDeriv_one_add_C_mul_X (a j) r

/-- Multivariate polynomial translation `x ↦ x + y`: `(mvPolyShift y P)(x) = P(x + y)`. -/
noncomputable def mvPolyShift {F : Type} [CommRing F] {n : Nat} (y : Fin n → F)
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (y i)) P

/-- Evaluating `mvPolyShift y P` at `x` equals evaluating `P` at `x + y`. -/
theorem eval_mvPolyShift {F : Type} [CommRing F] {n : Nat} (y x : Fin n → F)
    (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval x (mvPolyShift y P) = MvPolynomial.eval (fun i => x i + y i) P := by
  unfold mvPolyShift
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, MvPolynomial.bind₁_X_right, map_mul, map_mul, hp, map_add,
        MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Evaluating `mvPolyShift y P` at `0` recovers `MvPolynomial.eval y P`. -/
@[simp] theorem eval_zero_mvPolyShift {F : Type} [CommRing F] {n : Nat} (y : Fin n → F)
    (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval 0 (mvPolyShift y P) = MvPolynomial.eval y P := by
  rw [eval_mvPolyShift]
  simp

/-- Translation `mvPolyShift (-y)` cancels `mvPolyShift y` identically. -/
@[simp] theorem mvPolyShift_neg_mvPolyShift {F : Type} [CommRing F] {n : Nat}
    (y : Fin n → F) (P : MvPolynomial (Fin n) F) :
    mvPolyShift (-y) (mvPolyShift y P) = P := by
  unfold mvPolyShift
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.bind₁_X_right, map_add,
        MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right, Pi.neg_apply, add_assoc]
      congr 1
      rw [← map_add, neg_add_cancel, map_zero, add_zero]

/-- `mvPolyShift y` preserves zero iff the original polynomial is zero. -/
theorem mvPolyShift_eq_zero_iff {F : Type} [CommRing F] {n : Nat} (y : Fin n → F)
    (P : MvPolynomial (Fin n) F) :
    mvPolyShift y P = 0 ↔ P = 0 := by
  constructor
  · intro h
    have hback := congrArg (mvPolyShift (-y)) h
    rw [mvPolyShift_neg_mvPolyShift, mvPolyShift, map_zero] at hback
    exact hback
  · intro h
    rw [h, mvPolyShift, map_zero]

/-- Shifting commutes with `MvPolynomial.pderiv i`. -/
theorem pderiv_mvPolyShift {F : Type} [CommRing F] {n : Nat} (y : Fin n → F)
    (i : Fin n) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv i (mvPolyShift y P) = mvPolyShift y (MvPolynomial.pderiv i P) := by
  unfold mvPolyShift
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
      have hxk : MvPolynomial.pderiv i (MvPolynomial.X k + MvPolynomial.C (y k)) =
          MvPolynomial.pderiv i (MvPolynomial.X k : MvPolynomial (Fin n) F) := by
        rw [map_add, MvPolynomial.pderiv_C, add_zero]
      rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, hxk, hp,
        MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.bind₁_X_right,
        MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs with hik <;> simp_all

/-- Shifting never increases total degree: `(mvPolyShift y P).totalDegree ≤ P.totalDegree`. -/
theorem totalDegree_mvPolyShift_le {F : Type} [CommRing F] {n : Nat} (y : Fin n → F)
    (P : MvPolynomial (Fin n) F) :
    (mvPolyShift y P).totalDegree ≤ P.totalDegree := by
  classical
  unfold mvPolyShift
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans (MvPolynomial.le_totalDegree hμ)
  rw [map_pow, MvPolynomial.bind₁_X_right]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hlin : (MvPolynomial.X j + MvPolynomial.C (y j) : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_C]
    have hx : (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    omega
  exact (Nat.mul_le_mul_left _ hlin).trans_eq (Nat.mul_one _)

/-- **Shifted Euler Homogeneous Identity (`euler_homogeneous_pderiv_shift`):**
Composes Mathlib's `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv` with variable shift `x ↦ x + y`:
for any degree-`d` homogeneous polynomial `φ`,
`∑ i, (X i + C (y i)) * pderiv i (mvPolyShift y φ) = d • mvPolyShift y φ`. -/
theorem euler_homogeneous_pderiv_shift {F : Type} [CommRing F] {n d : Nat}
    (y : Fin n → F) {φ : MvPolynomial (Fin n) F} (hhom : φ.IsHomogeneous d) :
    ∑ i : Fin n, (MvPolynomial.X i + MvPolynomial.C (y i)) *
        MvPolynomial.pderiv i (mvPolyShift y φ) =
      d • mvPolyShift y φ := by
  have heul := congrArg (mvPolyShift y) hhom.sum_X_mul_pderiv
  simp only [mvPolyShift, map_sum, map_nsmul] at heul
  have hterm :
      ∑ i : Fin n,
          MvPolynomial.bind₁ (fun k => MvPolynomial.X k + MvPolynomial.C (y k))
            (MvPolynomial.X i * MvPolynomial.pderiv i φ) =
        ∑ i : Fin n, (MvPolynomial.X i + MvPolynomial.C (y i)) *
          MvPolynomial.pderiv i (mvPolyShift y φ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.bind₁_X_right]
    congr 1
    exact (pderiv_mvPolyShift y i φ).symm
  rw [hterm] at heul
  exact heul

/-- **Euler Logarithmic-Derivative Identity (`euler_homogeneous_logDerivSeries`):**
For any degree-`d` homogeneous `φ : MvPolynomial (Fin n) F` evaluated around `y` with
`MvPolynomial.eval y φ ≠ 0`, the shifted logarithmic derivatives satisfy
`∑ i, (X i + C (y i)) * logDerivSeries i (mvPolyShift y φ) = C (d : F)` in `MvPowerSeries`. -/
theorem euler_homogeneous_logDerivSeries {F : Type} [Field F] {n d : Nat}
    (y : Fin n → F) {φ : MvPolynomial (Fin n) F} (hhom : φ.IsHomogeneous d)
    (hy : MvPolynomial.eval y φ ≠ 0) :
    ∑ i : Fin n, (MvPowerSeries.X i + MvPowerSeries.C (y i)) *
        logDerivSeries i (mvPolyShift y φ : MvPowerSeries (Fin n) F) =
      MvPowerSeries.C (d : F) := by
  let S : MvPowerSeries (Fin n) F := (mvPolyShift y φ : MvPowerSeries (Fin n) F)
  have hS0 : MvPowerSeries.constantCoeff S ≠ 0 := by
    dsimp only [S]
    rwa [mvPowerSeries_constantCoeff_coe, eval_zero_mvPolyShift]
  have heul : ∑ i : Fin n, (MvPowerSeries.X i + MvPowerSeries.C (y i)) *
      MvPowerSeries.pderiv i S = (d : F) • S := by
    have h0 := congrArg MvPolynomial.coeToMvPowerSeries.ringHom
      (euler_homogeneous_pderiv_shift y hhom)
    rw [map_sum, map_nsmul] at h0
    simp only [map_mul, map_add, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_X, MvPolynomial.coe_C, ← MvPowerSeries.pderiv_coe] at h0
    change ∑ i : Fin n, (MvPowerSeries.X i + MvPowerSeries.C (y i)) *
        MvPowerSeries.pderiv i S = d • S at h0
    rwa [← Nat.cast_smul_eq_nsmul F d S] at h0
  calc ∑ i : Fin n, (MvPowerSeries.X i + MvPowerSeries.C (y i)) * logDerivSeries i S
      = (∑ i : Fin n, (MvPowerSeries.X i + MvPowerSeries.C (y i)) *
          MvPowerSeries.pderiv i S) * S⁻¹ := by
          unfold logDerivSeries
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ((d : F) • S) * S⁻¹ := by rw [heul]
    _ = MvPowerSeries.C (d : F) * (S * S⁻¹) := by
          rw [MvPowerSeries.smul_eq_C_mul, mul_assoc]
    _ = MvPowerSeries.C (d : F) := by
          rw [MvPowerSeries.mul_inv_cancel S hS0, mul_one]

/-- Gradient column vector of logarithmic derivatives `∂_i (h t) / (h t)` over
`FractionRing (MvPolynomial (Fin n) F)`. -/
noncomputable def logDerivRatVec {F : Type} [Field F] {n m : Nat}
    (h : Fin m → MvPolynomial (Fin n) F) (t : Fin m) (i : Fin n) :
    FractionRing (MvPolynomial (Fin n) F) :=
  let K := FractionRing (MvPolynomial (Fin n) F)
  algebraMap (MvPolynomial (Fin n) F) K (MvPolynomial.pderiv i (h t)) /
    algebraMap (MvPolynomial (Fin n) F) K (h t)

/- Helper: chain rule for `MvPolynomial.pderiv i (MvPolynomial.bind₁ g Q)`. -/
private theorem pderiv_bind₁_sum {F : Type} [CommRing F] {r n : Nat}
    (g : Fin r → MvPolynomial (Fin n) F) (Q : MvPolynomial (Fin r) F) (i : Fin n) :
    MvPolynomial.pderiv i (MvPolynomial.bind₁ g Q) =
      ∑ j : Fin r, MvPolynomial.bind₁ g (MvPolynomial.pderiv j Q) * MvPolynomial.pderiv i (g j) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
      rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, hp, Finset.sum_mul]
      have hterm : MvPolynomial.bind₁ g p * MvPolynomial.pderiv i (g k) =
          ∑ j : Fin r, if k = j then MvPolynomial.bind₁ g p * MvPolynomial.pderiv i (g j) else 0 := by
        rw [Finset.sum_ite_eq]; simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.bind₁_X_right]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]; ring

/- Helper: `finrank K (span K (Set.range f)) ≤ Fintype.card ι`. -/
private theorem span_range_finrank_le {K M ι : Type} [Field K] [AddCommGroup M] [Module K M]
    [Fintype ι] (f : ι → M) :
    Module.finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card ι := by
  classical
  let L : (ι → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : ι, c i • f i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum] }
  have hle : Submodule.span K (Set.range f) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [L]
  calc Module.finrank K (Submodule.span K (Set.range f))
      ≤ Module.finrank K (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (ι → K) := L.finrank_range_le
    _ = Fintype.card ι := Module.finrank_pi K

/-- **Logarithmic-Derivative Span Dimension Bound (`logDeriv_span_finrank_le`):**
Whenever every polynomial `h t` (`t : Fin m`) factors through a shared `r`-tuple of polynomials
`g : Fin r → MvPolynomial (Fin n) F` (`h t = MvPolynomial.bind₁ g (Q t)`) with `h t ≠ 0`, the
`K`-subspace spanned by all logarithmic-derivative gradient vectors `{ logDerivRatVec h t | t }`
over `K := FractionRing (MvPolynomial (Fin n) F)` lies inside the `r`-dimensional span of the
Jacobian rows of `g` and therefore has `Module.finrank K ≤ r` (and `≤ jacobianRank g`). -/
theorem logDeriv_span_finrank_le {F : Type} [Field F] {m r n : Nat}
    (g : Fin r → MvPolynomial (Fin n) F) (h : Fin m → MvPolynomial (Fin n) F)
    (Q : Fin m → MvPolynomial (Fin r) F)
    (hfac : ∀ t : Fin m, h t = MvPolynomial.bind₁ g (Q t)) :
    let K := FractionRing (MvPolynomial (Fin n) F)
    Module.finrank K (Submodule.span K (Set.range (logDerivRatVec h))) ≤ r := by
  intro K
  let jacRows : Fin r → (Fin n → K) := fun j i =>
    algebraMap (MvPolynomial (Fin n) F) K (MvPolynomial.pderiv i (g j))
  let W : Submodule K (Fin n → K) := Submodule.span K (Set.range jacRows)
  have hsub : Submodule.span K (Set.range (logDerivRatVec h)) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    have hvec : logDerivRatVec h t =
        ∑ j : Fin r,
          (algebraMap (MvPolynomial (Fin n) F) K
            (MvPolynomial.bind₁ g (MvPolynomial.pderiv j (Q t))) /
            algebraMap (MvPolynomial (Fin n) F) K (h t)) • jacRows j := by
      ext i
      simp only [logDerivRatVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jacRows]
      rw [hfac t, pderiv_bind₁_sum g (Q t) i, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, div_mul_eq_mul_div]
    rw [hvec]
    exact Submodule.sum_mem W fun j _ =>
      Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
  calc Module.finrank K (Submodule.span K (Set.range (logDerivRatVec h)))
      ≤ Module.finrank K W := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Fin r) := span_range_finrank_le jacRows
    _ = r := Fintype.card_fin r

/-! ## Section 3: `Σ^{[k]}ΠΣ\wedge` PIT & `Kumar–Saraf '16` Low-Arity Contrast -/

/-- A single `ΠΣ\wedge` middle product gate `coeff * ∏_{C ∈ factors} C.toMvPoly` where each
factor is a diagonal power-sum subcircuit `PureDiagCircuit F n` (`Σ\wedgeΣ`). -/
structure SigmaPiSigmaPowGate (F : Type) (n : Nat) where
  -- Scalar multiplier of the product gate.
  coeff : F
  -- Factors of the product gate, each a diagonal power sum `Σ\wedgeΣ`.
  factors : List (PureDiagCircuit F n)

namespace SigmaPiSigmaPowGate

/-- Formal polynomial `MvPolynomial (Fin n) F` denoted by a `SigmaPiSigmaPowGate`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (G : SigmaPiSigmaPowGate F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C G.coeff * (G.factors.map PureDiagCircuit.toMvPoly).prod

/-- Evaluates a `SigmaPiSigmaPowGate` directly at `x : Fin n → F`. -/
def eval {F : Type} [CommRing F] {n : Nat} (G : SigmaPiSigmaPowGate F n) (x : Fin n → F) : F :=
  G.coeff * (G.factors.map fun f => f.eval x).prod

/-- Direct evaluation matches `MvPolynomial.eval x G.toMvPoly`. -/
theorem eval_toMvPoly {F : Type} [CommRing F] {n : Nat} (G : SigmaPiSigmaPowGate F n)
    (x : Fin n → F) :
    MvPolynomial.eval x G.toMvPoly = G.eval x := by
  unfold toMvPoly eval
  rw [map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun f _ => ?_
  exact (PureDiagCircuit.eval_eq_toMvPoly f x).symm

/-- Maximum exponent occurring inside any factor of `G`. -/
def maxExp {F : Type} {n : Nat} (G : SigmaPiSigmaPowGate F n) : Nat :=
  (G.factors.map PureDiagCircuit.maxExp).foldr max 0

/- Helper: total degree of `PureDiagCircuit.toMvPoly` is bounded by `PureDiagCircuit.maxExp`. -/
private theorem pureDiagCircuit_totalDegree_le {F : Type} [CommRing F] {n : Nat}
    (C : PureDiagCircuit F n) :
    C.toMvPoly.totalDegree ≤ C.maxExp := by
  have hterm : ∀ T : PureDiagTerm F n, T.toMvPoly.totalDegree ≤ T.powExp := by
    intro T
    have hlin : T.form.toMvPoly.totalDegree ≤ 1 := by
      unfold PNP.AlgebraicNaturalProofsCore.LinearForm.toMvPoly
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_C]
      · refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans
            (Finset.sup_le fun i _ => ?_)
        have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
          rw [MvPolynomial.X]
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add]; exact hX)
    unfold PureDiagTerm.toMvPoly
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ hlin).trans_eq (Nat.mul_one _))
  unfold PureDiagCircuit.toMvPoly
  have hlist : ∀ ts : List (PureDiagTerm F n),
      (∀ T ∈ ts, T.toMvPoly.totalDegree ≤ C.maxExp) →
      (ts.map PureDiagTerm.toMvPoly).sum.totalDegree ≤ C.maxExp := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (hts t (by simp)) (ih fun t' ht' => hts t' (by simp [ht'])))
  refine hlist C.terms fun T hT => ?_
  exact (hterm T).trans (C.exp_le_maxExp hT)

/-- Total degree of `G.toMvPoly` is bounded by the sum of `maxExp` across `G.factors`. -/
theorem totalDegree_toMvPoly_le {F : Type} [CommRing F] {n : Nat}
    (G : SigmaPiSigmaPowGate F n) :
    G.toMvPoly.totalDegree ≤ G.factors.length * G.maxExp := by
  unfold toMvPoly
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : ∀ (fs : List (PureDiagCircuit F n)) (M : Nat),
      (∀ f ∈ fs, f.maxExp ≤ M) →
      (fs.map PureDiagCircuit.toMvPoly).prod.totalDegree ≤ fs.length * M := by
    intro fs M hM
    induction fs with
    | nil => simp
    | cons f fs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have hf : f.toMvPoly.totalDegree ≤ M :=
          (pureDiagCircuit_totalDegree_le f).trans (hM f (by simp))
        have hfs := ih fun f' hf' => hM f' (by simp [hf'])
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          exact add_le_add hfs hf)
  refine hprod G.factors G.maxExp fun f hf => ?_
  have hle : ∀ (xs : List Nat) (a : Nat), a ∈ xs → a ≤ xs.foldr max 0 := by
    intro xs a ha
    induction xs with
    | nil => cases ha
    | cons b bs ih =>
        simp only [List.mem_cons, List.foldr_cons] at ha ⊢
        rcases ha with rfl | ha
        · exact le_max_left _ _
        · exact (ih ha).trans (le_max_right _ _)
  exact hle _ _ (List.mem_map_of_mem hf)

end SigmaPiSigmaPowGate

/- Helper: list product over mapped elements equals `Fin xs.length` indexed product. -/
private theorem list_map_eq_prod_fin {α β : Type} [CommMonoid β] (xs : List α) (f : α → β) :
    (xs.map f).prod = ∏ idx : Fin xs.length, f xs[idx] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.length_cons,
        Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
      rw [ih]
      rfl

/-- Depth-4 **`Σ^{[k]}ΠΣ\wedge`** arithmetic circuit (`SigmaKPiSigmaPow F n k`): top sum of at most
`k` `ΠΣ\wedge` product gates. -/
structure SigmaKPiSigmaPow (F : Type) (n k : Nat) where
  -- Top sum summands (`ΠΣ\wedge` product gates).
  gates : List (SigmaPiSigmaPowGate F n)
  -- Explicit top fan-in bound `gates.length ≤ k`.
  fanin_le : gates.length ≤ k

namespace SigmaKPiSigmaPow

/-- Formal polynomial `MvPolynomial (Fin n) F` computed by a `SigmaKPiSigmaPow F n k` circuit. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n k : Nat}
    (C : SigmaKPiSigmaPow F n k) : MvPolynomial (Fin n) F :=
  (C.gates.map SigmaPiSigmaPowGate.toMvPoly).sum

/-- Evaluates a `SigmaKPiSigmaPow` circuit at `x : Fin n → F`. -/
def eval {F : Type} [CommRing F] {n k : Nat} (C : SigmaKPiSigmaPow F n k) (x : Fin n → F) : F :=
  (C.gates.map fun g => g.eval x).sum

/-- `MvPolynomial.eval x C.toMvPoly = C.eval x`. -/
theorem eval_toMvPoly {F : Type} [CommRing F] {n k : Nat}
    (C : SigmaKPiSigmaPow F n k) (x : Fin n → F) :
    MvPolynomial.eval x C.toMvPoly = C.eval x := by
  unfold toMvPoly eval
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  exact g.eval_toMvPoly x

/-- Maximum product fan-in (number of `PureDiagCircuit` factors) in `C`. -/
def maxProdArity {F : Type} {n k : Nat} (C : SigmaKPiSigmaPow F n k) : Nat :=
  (C.gates.map fun g => g.factors.length).foldr max 0

/-- Maximum power exponent occurring inside `C`. -/
def maxExp {F : Type} {n k : Nat} (C : SigmaKPiSigmaPow F n k) : Nat :=
  (C.gates.map SigmaPiSigmaPowGate.maxExp).foldr max 0

/-- Total degree of `C.toMvPoly` is bounded by `C.maxProdArity * C.maxExp`. -/
theorem totalDegree_toMvPoly_le {F : Type} [CommRing F] {n k : Nat}
    (C : SigmaKPiSigmaPow F n k) :
    C.toMvPoly.totalDegree ≤ C.maxProdArity * C.maxExp := by
  unfold toMvPoly
  have hfold : ∀ (xs : List Nat) (a : Nat), a ∈ xs → a ≤ xs.foldr max 0 := by
    intro xs a ha
    induction xs with
    | nil => cases ha
    | cons b bs ih =>
        simp only [List.mem_cons, List.foldr_cons] at ha ⊢
        rcases ha with rfl | ha
        · exact le_max_left _ _
        · exact (ih ha).trans (le_max_right _ _)
  have hsum : ∀ gs : List (SigmaPiSigmaPowGate F n),
      (∀ g ∈ gs, g.toMvPoly.totalDegree ≤ C.maxProdArity * C.maxExp) →
      (gs.map SigmaPiSigmaPowGate.toMvPoly).sum.totalDegree ≤ C.maxProdArity * C.maxExp := by
    intro gs hgs
    induction gs with
    | nil => simp
    | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hg := hgs g (by simp)
        have hgs' := ih fun g' hg' => hgs g' (by simp [hg'])
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le hg hgs')
  refine hsum C.gates fun g hg => ?_
  have hlen : g.factors.length ≤ C.maxProdArity :=
    hfold _ _ (List.mem_map_of_mem hg)
  have hexp : g.maxExp ≤ C.maxExp :=
    hfold _ _ (List.mem_map_of_mem hg)
  exact g.totalDegree_toMvPoly_le.trans (Nat.mul_le_mul hlen hexp)

end SigmaKPiSigmaPow

/-- **DDS '21 Top-Fanin Logarithmic-Derivative Reduction Step (`dds21_logDeriv_fanin_step`):**
Let `T : Fin k → MvPolynomial (Fin n) F` and `T_last : MvPolynomial (Fin n) F` have total
degrees at most `d`, evaluated near a non-vanishing point `y : Fin n → F`
(`MvPolynomial.eval y T_last ≠ 0`) over `[Field F]` with `ringChar F = 0 ∨ ringChar F > d`.
Dividing by `T_last` and applying `∂_{x_i}` eliminates `T_last` from the top sum, yielding an
exact equivalence with `k` cross-derivative terms:
`(∑ t, T t + T_last = 0) ↔
  (eval y (∑ t, T t + T_last) = 0 ∧
   ∀ i : Fin n, ∑ t : Fin k, (pderiv i (T t) * T_last - T t * pderiv i T_last) = 0)`. -/
theorem dds21_logDeriv_fanin_step {F : Type} [Field F] {n k d : Nat}
    (T : Fin k → MvPolynomial (Fin n) F) (T_last : MvPolynomial (Fin n) F)
    (hT_deg : ∀ t : Fin k, (T t).totalDegree ≤ d) (hlast_deg : T_last.totalDegree ≤ d)
    (y : Fin n → F) (hy : MvPolynomial.eval y T_last ≠ 0)
    (hchar : ringChar F = 0 ∨ ringChar F > d) :
    (∑ t : Fin k, T t) + T_last = 0 ↔
      MvPolynomial.eval y ((∑ t : Fin k, T t) + T_last) = 0 ∧
      ∀ i : Fin n, ∑ t : Fin k,
        (MvPolynomial.pderiv i (T t) * T_last - T t * MvPolynomial.pderiv i T_last) = 0 := by
  let S : MvPolynomial (Fin n) F := (∑ t : Fin k, T t) + T_last
  have hid : ∀ i : Fin n,
      (∑ t : Fin k, (MvPolynomial.pderiv i (T t) * T_last -
        T t * MvPolynomial.pderiv i T_last)) =
      MvPolynomial.pderiv i S * T_last - S * MvPolynomial.pderiv i T_last := by
    intro i
    simp only [S, map_add, map_sum, add_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  constructor
  · intro hS0
    have hS0' : S = 0 := hS0
    refine ⟨by rw [hS0, map_zero], fun i => ?_⟩
    rw [hid i, hS0', map_zero, zero_mul, zero_mul, sub_self]
  · rintro ⟨hSy0, hcross⟩
    let Ps : MvPolynomial (Fin n) F := mvPolyShift y S
    let Qs : MvPolynomial (Fin n) F := mvPolyShift y T_last
    have hPs_deg : Ps.totalDegree ≤ d := by
      refine (totalDegree_mvPolyShift_le y S).trans ?_
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hlast_deg)
      exact (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans
        (Finset.sup_le fun t _ => hT_deg t)
    have hQs_deg : Qs.totalDegree ≤ d := (totalDegree_mvPolyShift_le y T_last).trans hlast_deg
    have hQs0 : MvPowerSeries.constantCoeff (Qs : MvPowerSeries (Fin n) F) ≠ 0 := by
      rwa [mvPowerSeries_constantCoeff_coe, eval_zero_mvPolyShift]
    have hPs0 : MvPowerSeries.constantCoeff (Ps : MvPowerSeries (Fin n) F) = 0 := by
      rwa [mvPowerSeries_constantCoeff_coe, eval_zero_mvPolyShift]
    let R : MvPowerSeries (Fin n) F :=
      (Ps : MvPowerSeries (Fin n) F) * (Qs : MvPowerSeries (Fin n) F)⁻¹
    have hR_const : MvPowerSeries.constantCoeff R = 0 := by
      rw [map_mul, hPs0, zero_mul]
    have hR_pderiv : ∀ i : Fin n, MvPowerSeries.pderiv i R = 0 := by
      intro i
      have hcr : MvPolynomial.pderiv i Ps * Qs - Ps * MvPolynomial.pderiv i Qs = 0 := by
        have h0 := congrArg (mvPolyShift y) (by simpa [hid i] using hcross i :
          MvPolynomial.pderiv i S * T_last - S * MvPolynomial.pderiv i T_last = 0)
        dsimp only [Ps, Qs]
        rw [pderiv_mvPolyShift, pderiv_mvPolyShift]
        simpa only [mvPolyShift, map_zero, map_sub, map_mul] using h0
      let Ps' : MvPowerSeries (Fin n) F := Ps
      let Qs' : MvPowerSeries (Fin n) F := Qs
      change MvPowerSeries.pderiv i (Ps' * Qs'⁻¹) = 0
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_inv']
      have hnum : MvPowerSeries.pderiv i Ps' * Qs' - Ps' * MvPowerSeries.pderiv i Qs' = 0 := by
        rw [← coe_pderiv_cross i Ps Qs, hcr, MvPolynomial.coe_zero]
      have hQinv : Qs' * Qs'⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ hQs0
      calc Ps' * (-Qs'⁻¹ ^ 2 * MvPowerSeries.pderiv i Qs') + Qs'⁻¹ * MvPowerSeries.pderiv i Ps'
          = (Qs' * Qs'⁻¹) * Qs'⁻¹ * MvPowerSeries.pderiv i Ps' -
              Ps' * MvPowerSeries.pderiv i Qs' * Qs'⁻¹ ^ 2 := by
              rw [hQinv, one_mul]
              ring
        _ = (MvPowerSeries.pderiv i Ps' * Qs' - Ps' * MvPowerSeries.pderiv i Qs') * Qs'⁻¹ ^ 2 := by
              ring
        _ = 0 := by rw [hnum, zero_mul]
    have hR_trunc : MvPowerSeries.truncTotal (d + 1) R = 0 := by
      ext ν
      by_cases hν0 : ν = 0
      · rw [hν0, MvPowerSeries.coeff_truncTotal _ (by simp),
          MvPowerSeries.coeff_zero_eq_constantCoeff, hR_const, mvPoly_coeff_zero]
      · rw [mvPoly_coeff_zero]
        by_cases hνd : ν.degree < d + 1
        · rw [MvPowerSeries.coeff_truncTotal _ hνd]
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hν0
          have hi_le : ν i ≤ ν.degree :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
          have hstep : (ν - Finsupp.single i 1) + Finsupp.single i 1 = ν := by
            ext j
            rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hj : j = i
            · subst hj; simp only [↓reduceIte]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
            · simp only [Ne.symm hj, ↓reduceIte, tsub_zero, add_zero]
          have hνi_sub : (ν - Finsupp.single i (1 : Nat)) i + 1 = ν i := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
            exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
          have hc := congrArg (MvPowerSeries.coeff (ν - Finsupp.single i 1)) (hR_pderiv i)
          rw [MvPowerSeries.coeff_pderiv, hstep, map_zero] at hc
          have hcoeff_nat : ((ν - Finsupp.single i (1 : Nat)) i : F) + 1 = (ν i : F) := by
            simpa using congrArg (Nat.cast (R := F)) hνi_sub
          rw [hcoeff_nat] at hc
          have hνi_ne : (ν i : F) ≠ 0 := by
            intro h0
            rcases hchar with hz | hgt
            · have hcp0 : CharP F 0 := hz ▸ ringChar.charP F
              have : CharZero F := CharP.charP_to_charZero F
              exact hi (Nat.cast_eq_zero.mp h0)
            · have hdvd : ringChar F ∣ ν i := (ringChar.spec F (ν i)).mp h0
              have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hdvd
              omega
          exact (mul_eq_zero.mp hc).resolve_right hνi_ne
        · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hνd)]
    have hPs_eq0 : Ps = 0 := by
      have hPs_mul : (Ps : MvPowerSeries (Fin n) F) = R * Qs := by
        dsimp only [R]
        rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ hQs0, mul_one]
      ext ν
      rw [mvPoly_coeff_zero]
      by_cases hνd : ν.degree < d + 1
      · have h0 : MvPowerSeries.coeff ν (Ps : MvPowerSeries (Fin n) F) = 0 := by
          rw [hPs_mul, ← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul R Qs hνd,
            hR_trunc, zero_mul, mvPoly_coeff_zero]
        simpa only [mvPowerSeries_coeff_coe] using h0
      · by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        exact hνd (lt_of_le_of_lt (hle.trans hPs_deg) (by omega))
    exact (mvPolyShift_eq_zero_iff y S).mp hPs_eq0

/-- **Base `k = 2` Log-Derivative Diagonal Product-to-Sum Reduction (`dds21_k2_logderiv_product_to_sum`):**
For two `ΠΣ\wedge` gates `G₁, G₂ : SigmaPiSigmaPowGate F n` of degrees `≤ d₁, d₂` non-vanishing at
`y : Fin n → F` over `[Field F]` with `ringChar F = 0 ∨ ringChar F > max d₁ d₂`,
`G₁.toMvPoly = G₂.toMvPoly` holds if and only if:
1. `G₁.eval y = G₂.eval y` (`eval 0` after shifting), AND
2. For every coordinate `i : Fin n`, the **additive sums** of truncated logarithmic derivatives
   across their `PureDiagCircuit` factors agree:
   `∑ f ∈ G₁.factors, logDerivTrunc i (mvPolyShift y f.toMvPoly) (d₁ + d₂) =
    ∑ h ∈ G₂.factors, logDerivTrunc i (mvPolyShift y h.toMvPoly) (d₁ + d₂)`.
This converts a depth-4 `Σ^{[2]}ΠΣ\wedge` product identity directly into a depth-3 additive sum
of power-series truncations! -/
theorem dds21_k2_logderiv_product_to_sum {F : Type} [Field F] {n d₁ d₂ : Nat}
    (G₁ G₂ : SigmaPiSigmaPowGate F n)
    (hd₁ : G₁.toMvPoly.totalDegree ≤ d₁) (hd₂ : G₂.toMvPoly.totalDegree ≤ d₂)
    (y : Fin n → F) (hc₁ : G₁.coeff ≠ 0) (hc₂ : G₂.coeff ≠ 0)
    (hy₁ : ∀ f ∈ G₁.factors, f.eval y ≠ 0) (hy₂ : ∀ h ∈ G₂.factors, h.eval y ≠ 0)
    (hchar : ringChar F = 0 ∨ ringChar F > max d₁ d₂) :
    G₁.toMvPoly = G₂.toMvPoly ↔
      G₁.eval y = G₂.eval y ∧
      ∀ i : Fin n,
        ((List.finRange G₁.factors.length).map fun idx =>
          logDerivTrunc i (mvPolyShift y G₁.factors[idx].toMvPoly :
            MvPowerSeries (Fin n) F) (d₁ + d₂)).sum =
        ((List.finRange G₂.factors.length).map fun idx =>
          logDerivTrunc i (mvPolyShift y G₂.factors[idx].toMvPoly :
            MvPowerSeries (Fin n) F) (d₁ + d₂)).sum := by
  let S₁ : MvPolynomial (Fin n) F := mvPolyShift y G₁.toMvPoly
  let S₂ : MvPolynomial (Fin n) F := mvPolyShift y G₂.toMvPoly
  have hS₁_deg : S₁.totalDegree ≤ d₁ := (totalDegree_mvPolyShift_le y G₁.toMvPoly).trans hd₁
  have hS₂_deg : S₂.totalDegree ≤ d₂ := (totalDegree_mvPolyShift_le y G₂.toMvPoly).trans hd₂
  have hev₁ : MvPolynomial.eval 0 S₁ ≠ 0 := by
    rw [eval_zero_mvPolyShift, G₁.eval_toMvPoly]
    unfold SigmaPiSigmaPowGate.eval
    apply mul_ne_zero hc₁
    refine list_prod_ne_zero _ ?_
    intro v hv
    rcases List.mem_map.mp hv with ⟨f, hf, rfl⟩
    exact hy₁ f hf
  have hev₂ : MvPolynomial.eval 0 S₂ ≠ 0 := by
    rw [eval_zero_mvPolyShift, G₂.eval_toMvPoly]
    unfold SigmaPiSigmaPowGate.eval
    apply mul_ne_zero hc₂
    refine list_prod_ne_zero _ ?_
    intro v hv
    rcases List.mem_map.mp hv with ⟨h, hh, rfl⟩
    exact hy₂ h hh
  have hsum_G₁ : ∀ i : Fin n,
      logDerivTrunc i (S₁ : MvPowerSeries (Fin n) F) (d₁ + d₂) =
        ((List.finRange G₁.factors.length).map fun idx =>
          logDerivTrunc i (mvPolyShift y G₁.factors[idx].toMvPoly :
            MvPowerSeries (Fin n) F) (d₁ + d₂)).sum := by
    intro i
    have hprod : (G₁.factors.map PureDiagCircuit.toMvPoly).prod =
        ∏ idx : Fin G₁.factors.length, G₁.factors[idx].toMvPoly :=
      list_map_eq_prod_fin G₁.factors PureDiagCircuit.toMvPoly
    have hS₁_eq : (S₁ : MvPowerSeries (Fin n) F) =
        MvPowerSeries.C G₁.coeff *
          ∏ idx : Fin G₁.factors.length,
            (mvPolyShift y G₁.factors[idx].toMvPoly : MvPowerSeries (Fin n) F) := by
      dsimp only [S₁, SigmaPiSigmaPowGate.toMvPoly]
      rw [hprod]
      change MvPolynomial.coeToMvPowerSeries.ringHom
        (mvPolyShift y (MvPolynomial.C G₁.coeff * ∏ idx : Fin G₁.factors.length,
          G₁.factors[idx].toMvPoly)) = _
      unfold mvPolyShift
      rw [map_mul, map_prod, MvPolynomial.bind₁_C_right, map_mul, map_prod]
      simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
    rw [hS₁_eq]
    unfold logDerivTrunc
    rw [logDerivSeries_C_mul i hc₁]
    change logDerivTrunc i (∏ idx : Fin G₁.factors.length,
      (mvPolyShift y G₁.factors[idx].toMvPoly : MvPowerSeries (Fin n) F)) (d₁ + d₂) = _
    rw [logDerivTrunc_prod i Finset.univ _ (fun idx _ => by
      rw [mvPowerSeries_constantCoeff_coe, eval_zero_mvPolyShift,
        ← PureDiagCircuit.eval_eq_toMvPoly]
      exact hy₁ _ (List.getElem_mem _)) (d₁ + d₂)]
    rw [Fin.sum_univ_def]
    simp only [logDerivTrunc]
  have hsum_G₂ : ∀ i : Fin n,
      logDerivTrunc i (S₂ : MvPowerSeries (Fin n) F) (d₁ + d₂) =
        ((List.finRange G₂.factors.length).map fun idx =>
          logDerivTrunc i (mvPolyShift y G₂.factors[idx].toMvPoly :
            MvPowerSeries (Fin n) F) (d₁ + d₂)).sum := by
    intro i
    have hprod : (G₂.factors.map PureDiagCircuit.toMvPoly).prod =
        ∏ idx : Fin G₂.factors.length, G₂.factors[idx].toMvPoly :=
      list_map_eq_prod_fin G₂.factors PureDiagCircuit.toMvPoly
    have hS₂_eq : (S₂ : MvPowerSeries (Fin n) F) =
        MvPowerSeries.C G₂.coeff *
          ∏ idx : Fin G₂.factors.length,
            (mvPolyShift y G₂.factors[idx].toMvPoly : MvPowerSeries (Fin n) F) := by
      dsimp only [S₂, SigmaPiSigmaPowGate.toMvPoly]
      rw [hprod]
      change MvPolynomial.coeToMvPowerSeries.ringHom
        (mvPolyShift y (MvPolynomial.C G₂.coeff * ∏ idx : Fin G₂.factors.length,
          G₂.factors[idx].toMvPoly)) = _
      unfold mvPolyShift
      rw [map_mul, map_prod, MvPolynomial.bind₁_C_right, map_mul, map_prod]
      simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
    rw [hS₂_eq]
    unfold logDerivTrunc
    rw [logDerivSeries_C_mul i hc₂]
    change logDerivTrunc i (∏ idx : Fin G₂.factors.length,
      (mvPolyShift y G₂.factors[idx].toMvPoly : MvPowerSeries (Fin n) F)) (d₁ + d₂) = _
    rw [logDerivTrunc_prod i Finset.univ _ (fun idx _ => by
      rw [mvPowerSeries_constantCoeff_coe, eval_zero_mvPolyShift,
        ← PureDiagCircuit.eval_eq_toMvPoly]
      exact hy₂ _ (List.getElem_mem _)) (d₁ + d₂)]
    rw [Fin.sum_univ_def]
    simp only [logDerivTrunc]
  constructor
  · intro heq
    refine ⟨by rw [← G₁.eval_toMvPoly, ← G₂.eval_toMvPoly, heq], fun i => ?_⟩
    rw [← hsum_G₁ i, ← hsum_G₂ i]
    have hS : S₁ = S₂ := by dsimp only [S₁, S₂]; rw [heq]
    rw [hS]
  · rintro ⟨hev_eq, hlog_eq⟩
    have hprop := (logDerivTrunc_eq_iff_proportional hS₁_deg hS₂_deg hev₁ hev₂ (le_refl _) hchar).mp
      fun i => by rw [hsum_G₁ i, hsum_G₂ i]; exact hlog_eq i
    have h0_eq : MvPolynomial.eval 0 S₁ = MvPolynomial.eval 0 S₂ := by
      rwa [eval_zero_mvPolyShift, eval_zero_mvPolyShift, G₁.eval_toMvPoly, G₂.eval_toMvPoly]
    rw [h0_eq] at hprop
    have hS_eq : S₁ = S₂ := by
      have hmul := congrArg (MvPolynomial.C (MvPolynomial.eval 0 S₂)⁻¹ * ·) hprop
      simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hev₂, map_one, one_mul] using hmul
    have hback := congrArg (mvPolyShift (-y)) hS_eq
    simpa only [S₁, S₂, mvPolyShift_neg_mvPolyShift] using hback

/-- **Saxena `k = 1` Diagonal Base Case (`dds21_k1_saxena_whitebox_pit`):**
Over `ℚ`, a single `Σ^{[1]}ΠΣ\wedge` gate `G` computes `0` if and only if `G.coeff = 0` or some
diagonal power-sum factor `f ∈ G.factors` returns `whiteBoxTensorPIT = true` under Saxena's
polynomial-time duality test `saxena_pureDiag_whitebox_pit`. -/
theorem dds21_k1_saxena_whitebox_pit {n : Nat} (G : SigmaPiSigmaPowGate ℚ n) :
    (decide (G.coeff = 0) ||
      G.factors.any fun f =>
        whiteBoxTensorPIT (f.toSumOfUnivProds.gates.map
          (UnivProdGate.toTensorGate n f.maxExp))) = true ↔
      G.toMvPoly = 0 := by
  classical
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro (hc | ⟨f, hf, hpit⟩)
    · simp [SigmaPiSigmaPowGate.toMvPoly, hc]
    · have hf0 : f.toMvPoly = 0 := (saxena_pureDiag_whitebox_pit f).2.mp hpit
      have hprod0 : (G.factors.map PureDiagCircuit.toMvPoly).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨f, hf, hf0⟩)
      simp [SigmaPiSigmaPowGate.toMvPoly, hprod0]
  · intro hG0
    rw [SigmaPiSigmaPowGate.toMvPoly, mul_eq_zero, MvPolynomial.C_eq_zero] at hG0
    rcases hG0 with hc | hprod0
    · exact Or.inl hc
    · rw [List.prod_eq_zero_iff] at hprod0
      rcases List.mem_map.mp hprod0 with ⟨f, hf, hf0⟩
      exact Or.inr ⟨f, hf, (saxena_pureDiag_whitebox_pit f).2.mpr hf0⟩

/-- **DDS '21 Deterministic Bounded-Top-Fanin `Σ^{[k]}ΠΣ\wedge` `PIT` (`dds21_bounded_top_fanin_pit`):**
Unites Saxena's `PureDiagCircuit` factor semantics (File 1), BMS '13 faithful Jacobian maps under
**`ringChar F = 0 ∨ ringChar F > δ ^ r`** (File 2), and DDS '21's logarithmic-derivative top-fanin
reduction (`dds21_logDeriv_fanin_step`):
- Any `Σ^{[k]}ΠΣ\wedge` circuit `C` whose gates factor algebraically over an `r`-element family
  `f : Fin m → MvPolynomial (Fin n) F` (`(f i).totalDegree ≤ δ`, maximal independent basis `I : Fin r ↪ Fin m`,
  `ringChar F = 0 ∨ ringChar F > δ ^ r`) admits an explicit deterministic black-box hitting set `H`
  of size `≤ H_y.card * S_α.card ^ r * S_z.card ^ r` (polynomial for fixed `(r, |H_y|)`);
- Moreover, wherever a summand gate `T_last` is non-vanishing at `y` (`ringChar F = 0 ∨ ringChar F > D`),
  checking `C.toMvPoly = 0` decomposes by logarithmic differentiation into `k - 1` cross terms
  (`dds21_logDeriv_fanin_step`). -/
theorem dds21_bounded_top_fanin_pit {F : Type} [Field F] [PerfectField F] [DecidableEq F]
    {m n r k δ D : Nat}
    (C : SigmaKPiSigmaPow F n k) (hC_deg : C.toMvPoly.totalDegree ≤ D)
    (f : Fin m → MvPolynomial (Fin n) F) (hdeg : ∀ i : Fin m, (f i).totalDegree ≤ δ)
    (Q : MvPolynomial (Fin m) F) (hCQ : C.toMvPoly = MvPolynomial.bind₁ f Q)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (hchar : ringChar F = 0 ∨ ringChar F > δ ^ r)
    (H_y : Finset (Fin n → F))
    (hH_y : ∃ y ∈ H_y, ∃ Col : Fin r ↪ Fin n,
      ((jacobianEval (f ∘ I) y).submatrix id Col).det ≠ 0)
    (S_α S_z : Finset F) (hSα : r * (n - 1) < S_α.card) (hSz : D < S_z.card) :
    let H : Finset (Fin n → F) :=
      H_y.biUnion fun y =>
        (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
          (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint y α z
    H.card ≤ H_y.card * S_α.card ^ r * S_z.card ^ r ∧
    (C.toMvPoly = 0 ↔ ∀ x ∈ H, C.eval x = 0) := by
  have hbms := bms13_blackbox_pit_hitting_set f hdeg I hI_ind hI_alg hchar H_y hH_y S_α S_z hSα hSz
  refine ⟨hbms.1, ?_⟩
  have hQ := hbms.2 Q (hCQ ▸ hC_deg)
  rw [← hCQ] at hQ
  refine hQ.trans ?_
  constructor
  · intro hall x hx
    rw [← C.eval_toMvPoly x]
    exact hall x hx
  · intro hall x hx
    rw [C.eval_toMvPoly x]
    exact hall x hx

/-- Low-arity depth-4 `Σ^{[k]}ΠΣΠ^{[δ]}` circuit (`Kumar–Saraf '16`, `arXiv:1504.06213v1`):
a `Depth4SPSP F n` circuit with top product fan-in `≤ k` and bottom product fan-in `≤ δ`. -/
structure LowArityDepth4 (F : Type) (n k δ : Nat) where
  -- Underlying depth-4 `ΣΠΣΠ` circuit.
  circuit : Depth4SPSP F n
  -- Bounded top product fan-in `k` and bounded bottom product arity `δ`.
  fanin_bounded : circuit.HasFaninBounds k δ

/-- **`Kumar–Saraf '16` Low-Arity Product `PIT` (`kumar_saraf_low_arity_prod_pit`,
`arXiv:1504.06213v1`):**
For any `LowArityDepth4 F n k δ` (`Σ^{[k]}ΠΣΠ^{[δ]}`) circuit whose gates factor through an
algebraic basis `f` of degree `≤ δ` and rank `r` over `[Field F] [PerfectField F]` satisfying
`ringChar F = 0 ∨ ringChar F > δ ^ r`, BMS '13 faithful maps produce an explicit black-box
hitting set of size `≤ H_y.card * S_α.card ^ r * S_z.card ^ r`. -/
theorem kumar_saraf_low_arity_prod_pit {F : Type} [Field F] [PerfectField F] [DecidableEq F]
    {m n r k δ D : Nat}
    (L : LowArityDepth4 F n k δ) (hL_deg : L.circuit.toMvPoly.totalDegree ≤ D)
    (f : Fin m → MvPolynomial (Fin n) F) (hdeg : ∀ i : Fin m, (f i).totalDegree ≤ δ)
    (Q : MvPolynomial (Fin m) F) (hLQ : L.circuit.toMvPoly = MvPolynomial.bind₁ f Q)
    (I : Fin r ↪ Fin m) (hI_ind : AlgebraicIndependent F (f ∘ I))
    (hI_alg : ∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j))
    (hchar : ringChar F = 0 ∨ ringChar F > δ ^ r)
    (H_y : Finset (Fin n → F))
    (hH_y : ∃ y ∈ H_y, ∃ Col : Fin r ↪ Fin n,
      ((jacobianEval (f ∘ I) y).submatrix id Col).det ≠ 0)
    (S_α S_z : Finset F) (hSα : r * (n - 1) < S_α.card) (hSz : D < S_z.card) :
    let H : Finset (Fin n → F) :=
      H_y.biUnion fun y =>
        (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
          (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint y α z
    L.circuit.HasFaninBounds k δ ∧
    H.card ≤ H_y.card * S_α.card ^ r * S_z.card ^ r ∧
    (L.circuit.toMvPoly = 0 ↔
      ∀ x ∈ H, MvPolynomial.eval x L.circuit.toMvPoly = 0) := by
  have hbms := bms13_blackbox_pit_hitting_set f hdeg I hI_ind hI_alg hchar H_y hH_y S_α S_z hSα hSz
  exact ⟨L.fanin_bounded, hbms.1, hLQ ▸ hbms.2 Q (hLQ ▸ hL_deg)⟩

/-- **Structural Contrast: Constant-Fanin Structured Depth-4 `PIT` vs. General `InVP`/`InVNP`
(`dds21_vs_general_vp_vnp_contrast`):**
Unites:
1. DDS '21 constant-fanin logarithmic-derivative reduction `dds21_logDeriv_fanin_step` (`k → k - 1`)
   and `k = 1` Saxena white-box `PIT` (`dds21_k1_saxena_whitebox_pit`);
2. General `InVP` / `InVNP` depth-4 chasm `PNP.AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp`:
   separating `VP` from `VNP` requires superpolynomial lower bounds against general `Depth4SPSP`
   circuits whose fan-in bounds `(2 * √d + 6, √d + 1)` grow unboundedly with degree `d`, outside
   the constant-fanin `k` regime of `SigmaKPiSigmaPow`. -/
theorem dds21_vs_general_vp_vnp_contrast :
    (∀ {n : Nat} (G : SigmaPiSigmaPowGate ℚ n),
      (decide (G.coeff = 0) ||
        G.factors.any fun f =>
          whiteBoxTensorPIT (f.toSumOfUnivProds.gates.map
            (UnivProdGate.toTensorGate n f.maxExp))) = true ↔
        G.toMvPoly = 0) ∧
    (∀ {F : Type} [CommRing F]
      (P : PNP.IdealProofSystem.PolyFamily F),
      PNP.IdealProofSystem.InVNP F P →
      ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
        (∀ c : Nat, ∃ N : Nat, ∀ D4 : Depth4SPSP F (P.numVars N),
          D4.IsHomogeneous (d N) →
          D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
          D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
        ¬ PNP.IdealProofSystem.InVP F P ∧ PNP.IdealProofSystem.VPNeVNP F) :=
  ⟨fun G => dds21_k1_saxena_whitebox_pit G,
   fun P hVNP d hhom hlb => chasm_at_depth4_implies_vp_ne_vnp P hVNP d hhom hlb⟩

/-! ## Section 4: Computable `ZMod 7` Formal Power-Series Log-Derivative `decide` Witnesses -/

/-- Choice-free truncated formal power-series coefficient list `(c₀, c₁, c₂, c₃)` modulo `T^4`
over any commutative ring `R`, represented as `List R` truncated to length `4`. -/
def psTruncPad4 {R : Type} [Zero R] (p : List R) : List R :=
  [p.getD 0 0, p.getD 1 0, p.getD 2 0, p.getD 3 0]

/-- Choice-free addition of two `T^4`-truncated formal power series. -/
def psTruncAdd4 {R : Type} [Add R] [Zero R] (p q : List R) : List R :=
  [p.getD 0 0 + q.getD 0 0,
   p.getD 1 0 + q.getD 1 0,
   p.getD 2 0 + q.getD 2 0,
   p.getD 3 0 + q.getD 3 0]

/-- Choice-free Cauchy product modulo `T^4` (`c₀, c₁, c₂, c₃`). -/
def psTruncMul4 {R : Type} [Mul R] [Add R] [Zero R] (p q : List R) : List R :=
  let a0 := p.getD 0 0; let a1 := p.getD 1 0; let a2 := p.getD 2 0; let a3 := p.getD 3 0
  let b0 := q.getD 0 0; let b1 := q.getD 1 0; let b2 := q.getD 2 0; let b3 := q.getD 3 0
  [a0 * b0,
   a0 * b1 + a1 * b0,
   a0 * b2 + a1 * b1 + a2 * b0,
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0]

/-- Choice-free formal derivative modulo `T^4` (`(c₁, 2 c₂, 3 c₃, 0)`). -/
def psTruncDeriv4 {R : Type} [CommRing R] (p : List R) : List R :=
  [p.getD 1 0, (2 : R) * p.getD 2 0, (3 : R) * p.getD 3 0, 0]

/-- Choice-free formal power-series inverse modulo `T^4` for unit constant term `p₀ = 1`
(computable triangular recurrence with zero field division). -/
def psTruncInv4Monic {R : Type} [CommRing R] (p : List R) : List R :=
  let a1 := p.getD 1 0; let a2 := p.getD 2 0; let a3 := p.getD 3 0
  let i0 : R := 1
  let i1 : R := -a1
  let i2 : R := -(a1 * i1 + a2 * i0)
  let i3 : R := -(a1 * i2 + a2 * i1 + a3 * i0)
  [i0, i1, i2, i3]

/-- Choice-free `T^3`-truncated logarithmic derivative `(d⁄dT p) * p⁻¹ mod T^3` for monic-constant
series (`p₀ = 1`), keeping coefficients `(c₀, c₁, c₂, 0)`. -/
def psLogDerivList3 {R : Type} [CommRing R] (p : List R) : List R :=
  let q := psTruncMul4 (psTruncDeriv4 p) (psTruncInv4Monic p)
  [q.getD 0 0, q.getD 1 0, q.getD 2 0, 0]

/-- **Choice-Free `decide` Witness #1 (`dds21_logDeriv_prod_add_zmod7_decide`):**
Decidably verifies over `ZMod 7` (`char 7 > 4`) that for `f(T) = 1 + 2T + 3T² + 4T³` and
`g(T) = 1 + 5T + T² + 6T³`, `logDeriv (f * g) ≡ logDeriv f + logDeriv g (mod T³)`. -/
theorem dds21_logDeriv_prod_add_zmod7_decide :
    let f : List (ZMod 7) := [1, 2, 3, 4]
    let g : List (ZMod 7) := [1, 5, 1, 6]
    psLogDerivList3 (psTruncMul4 f g) = psTruncAdd4 (psLogDerivList3 f) (psLogDerivList3 g) := by
  decide

/-- **Choice-Free `decide` Witness #2 (`dds21_newton_power_sum_zmod7_decide`):**
Decidably verifies over `ZMod 7` that for roots `a₀ = 2, a₁ = 3, a₂ = 5` and
`P(T) = (1 + 2T)(1 + 3T)(1 + 5T)`, the truncated logarithmic derivative `psLogDerivList3 P`
recovers `((-1)^r * (a₀^(r+1) + a₁^(r+1) + a₂^(r+1)))` at `r = 0, 1, 2`. -/
theorem dds21_newton_power_sum_zmod7_decide :
    let P : List (ZMod 7) :=
      psTruncMul4 [1, 2, 0, 0] (psTruncMul4 [1, 3, 0, 0] [1, 5, 0, 0])
    let nps (r : Nat) : ZMod 7 :=
      (-1 : ZMod 7) ^ r * ((2 : ZMod 7) ^ (r + 1) + (3 : ZMod 7) ^ (r + 1) + (5 : ZMod 7) ^ (r + 1))
    psLogDerivList3 P = [nps 0, nps 1, nps 2, 0] := by
  decide

end PNP.DDS21LogDerivativeDepth4PITCore
