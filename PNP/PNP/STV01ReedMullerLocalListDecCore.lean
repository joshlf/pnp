/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STV01ReedSolomonListDecodingCore
import PNP.SchwartzZippelAndPITCore
import PNP.BFNWLowDegreeExtensionCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# STV01 Local List Decoding of Reed–Muller Codes

This module formalizes Section 4 (Theorems 15 and 19) of
Madhu Sudan, Luca Trevisan, and Salil Vadhan, *Pseudorandom Generators without the XOR Lemma*
(Journal of Computer and System Sciences 62(2):236–266, 2001; preliminary STOC 1999):
local list decoding of multivariate low-degree polynomials (Reed–Muller codes) from tiny
agreement `ε` over finite fields using random-line sampling, Sudan univariate list decoding,
zero-ambiguity single-point advice disambiguation, and line self-correction.

## Main results

1. **Multivariate polynomials, `Schwartz–Zippel`, `BFNW` LDE, and line/curve restrictions (`Section 1`):**
   - Defines affine lines `affineLine x y t = x + t • y`, quadratic curves `quadCurve`, and
     algebraic restrictions `lineRestrict` and `quadCurveRestrict`, proving exact evaluation and
     degree preservation (`eval_lineRestrict`, `natDegree_lineRestrict_le`).
   - Bridges directly to `PNP.SchwartzZippelAndPITCore` (`rm_distinct_agree_le`) and lifts
     `PNP.BFNWLowDegreeExtensionCore.lde` into an explicit `MvPolynomial (Fin n) (ZMod p)` of
     total degree `≤ n` (`ldeMvPoly`, `eval_ldeMvPoly`, `totalDegree_ldeMvPoly_le`).
2. **Pairwise independence and exact line-sampling Chebyshev concentration (`Section 2`):**
   - Proves exact pairwise independence of points on a uniform random affine line `L_{u, v}`
     (`affineLine_pair_equiv`) and on a random quadratic curve `C_{x, y₁, y₂}` through any fixed
     point `x` (`quadCurve_pair_equiv`).
   - Proves exact finite-sum variance and Chebyshev concentration bounds without measure theory:
     for any `A ⊆ F^m` of density `≥ 1 / invEps`, at most a `4 * invEps / q` fraction of lines
     (and at most a `4 * invEps / (q - 1)` fraction of quadratic curves through any fixed `x`)
     hit `A` on fewer than half the expected number of points (`line_chebyshev_eps_bound`,
     `quadCurve_chebyshev_eps_bound`).
3. **STV01 advice disambiguation: canonical list decoder and constructive Gauss–Jordan + Hensel
   decoder (`Section 3`):**
   - Formalizes both the canonical Sudan list disambiguator `stv01ListDisambigDecode` (with
     line-rescaling collision bound `card_list_collision_pairs_le`) and the fully constructive
     straight-line Gauss–Jordan + Hensel decoder `stv01HenselLineDecode` over `ZMod p` (with
     explicit bad-triple bound `stv01Hensel_bad_triples_le` and advice existence
     `stv01Hensel_exists_good_advice`).
4. **Reed–Muller line self-correction, high-probability everywhere recovery, and oracle-circuit
   local reconstruction (`Section 4`):**
   - Generalizes Lagrange line self-correction (`rmLineCorrect`) to arbitrary degree `d` (`d + 1 < p`)
     over `ZMod p` and proves the bad-direction bound (`card_rmBadDirs_le`).
   - Proves **STV01 Local Reconstruction with `O(m log p)` Advice** (`stv01_local_list_decode_whp`):
     for every degree-`≤ d` polynomial `p_poly` with `≥ 1 / invEps` agreement with `r`, there exists
     single-point advice `(x₀, s, p_poly(x₀))` (`(m + 2) * ⌈log₂ p⌉` bits) such that for **every**
     point `x ∈ (ZMod p)^m`, `k`-fold majority self-correction recovers `p_poly(x)` with error at
     most `2^(-k/2)` using `k * (d + 1) * p` oracle queries.
   - Proves coin-fixed everywhere deterministic recovery on the Boolean cube
     (`stv01_local_list_decode_cube_everywhere`) and on all of `(ZMod p)^m`
     (`stv01_local_list_decode_all_everywhere`), packaged into an explicit query-bounded oracle
     decoder `STV01OracleDecoder`.
-/

set_option autoImplicit false

namespace PNP.STV01ReedMullerLocalListDecCore

open Polynomial Finset
open PNP.STV01ReedSolomonListDecodingCore

/-! ## Section 1: Multivariate Low-Degree Polynomials, Bridges, and Line/Curve Restrictions -/

section MultivariateRestrictions

variable {F : Type*} [Field F]

/-- Affine line `L_{x, y}(t) = x + t • y` in `F^m`. -/
def affineLine {m : ℕ} (x y : Fin m → F) (t : F) : Fin m → F :=
  fun i => x i + t * y i

/-- Quadratic curve `C_{x, y₁, y₂}(t) = x + t • y₁ + t^2 • y₂` passing through `x` at `t = 0`. -/
def quadCurve {m : ℕ} (x y₁ y₂ : Fin m → F) (t : F) : Fin m → F :=
  fun i => x i + t * y₁ i + t ^ 2 * y₂ i

/-- Evaluating `affineLine x y` at `0` returns `x`. -/
@[simp] theorem affineLine_zero {m : ℕ} (x y : Fin m → F) :
    affineLine x y 0 = x := by
  funext i; simp [affineLine]

/-- Evaluating `quadCurve x y₁ y₂` at `0` returns `x`. -/
@[simp] theorem quadCurve_zero {m : ℕ} (x y₁ y₂ : Fin m → F) :
    quadCurve x y₁ y₂ 0 = x := by
  funext i; simp [quadCurve]

/-- Rescaling the direction `y` by `s` rescales the line parameter by `s`. -/
theorem affineLine_smul {m : ℕ} (x y : Fin m → F) (s t : F) :
    affineLine x (fun i => s * y i) t = affineLine x y (s * t) := by
  funext i; simp only [affineLine]; ring

/-- Restriction of `p : MvPolynomial (Fin m) F` to the affine line `affineLine x y`. -/
noncomputable def lineRestrict {m : ℕ} (p : MvPolynomial (Fin m) F)
    (x y : Fin m → F) : F[X] :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p

/-- Restriction of `p : MvPolynomial (Fin m) F` to the quadratic curve `quadCurve x y₁ y₂`. -/
noncomputable def quadCurveRestrict {m : ℕ} (p : MvPolynomial (Fin m) F)
    (x y₁ y₂ : Fin m → F) : F[X] :=
  MvPolynomial.aeval
    (fun i => Polynomial.C (x i) + Polynomial.C (y₁ i) * Polynomial.X +
      Polynomial.C (y₂ i) * Polynomial.X ^ 2) p

/-- Evaluating `lineRestrict p x y` at `t` equals `MvPolynomial.eval (affineLine x y t) p`. -/
@[simp] theorem eval_lineRestrict {m : ℕ} (p : MvPolynomial (Fin m) F)
    (x y : Fin m → F) (t : F) :
    (lineRestrict p x y).eval t = MvPolynomial.eval (affineLine x y t) p := by
  dsimp only [lineRestrict]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
  | mul_X p₁ i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih, affineLine]
      ring

/-- Evaluating `quadCurveRestrict p x y₁ y₂` at `t` equals `MvPolynomial.eval (quadCurve x y₁ y₂ t) p`. -/
@[simp] theorem eval_quadCurveRestrict {m : ℕ} (p : MvPolynomial (Fin m) F)
    (x y₁ y₂ : Fin m → F) (t : F) :
    (quadCurveRestrict p x y₁ y₂).eval t = MvPolynomial.eval (quadCurve x y₁ y₂ t) p := by
  dsimp only [quadCurveRestrict]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
  | mul_X p₁ i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X,
        ih, quadCurve]
      ring

/-- Helper: substituting polynomials of degree `≤ k` into `p : MvPolynomial (Fin m) F` yields
a univariate polynomial of degree `≤ k * p.totalDegree`. -/
private theorem natDegree_aeval_le {m k : ℕ} (p : MvPolynomial (Fin m) F)
    (q : Fin m → F[X]) (hq : ∀ i, (q i).natDegree ≤ k) :
    (MvPolynomial.aeval q p).natDegree ≤ k * p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  rw [MvPolynomial.aeval_monomial]
  have hprod : (∏ i ∈ e.support, (q i) ^ (e i)).natDegree ≤ ∑ i ∈ e.support, k * e i := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((q i) ^ (e i)).natDegree ≤ e i * (q i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ e i * k := Nat.mul_le_mul_left (e i) (hq i)
      _ = k * e i := Nat.mul_comm _ _
  have hsum : ∑ i ∈ e.support, k * e i ≤ k * p.totalDegree := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left k ?_
    exact MvPolynomial.le_totalDegree he
  have hC : ((algebraMap F F[X]) (p.coeff e)).natDegree = 0 := by
    change (Polynomial.C (p.coeff e)).natDegree = 0
    exact Polynomial.natDegree_C _
  calc ((algebraMap F F[X]) (p.coeff e) * ∏ i ∈ e.support, (q i) ^ (e i)).natDegree
      ≤ ((algebraMap F F[X]) (p.coeff e)).natDegree +
          (∏ i ∈ e.support, (q i) ^ (e i)).natDegree := Polynomial.natDegree_mul_le
    _ = (∏ i ∈ e.support, (q i) ^ (e i)).natDegree := by rw [hC, zero_add]
    _ ≤ k * p.totalDegree := le_trans hprod hsum

/-- Restricting `p` to an affine line does not increase degree: `(lineRestrict p x y).natDegree ≤ p.totalDegree`. -/
theorem natDegree_lineRestrict_le {m : ℕ} (p : MvPolynomial (Fin m) F) (x y : Fin m → F) :
    (lineRestrict p x y).natDegree ≤ p.totalDegree := by
  have hlin : ∀ i : Fin m, (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    calc (Polynomial.C (y i) * Polynomial.X).natDegree
        ≤ (Polynomial.C (y i)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) Polynomial.natDegree_X_le
      _ = 1 := rfl
  dsimp only [lineRestrict]
  simpa using natDegree_aeval_le p _ hlin

/-- Restricting `p` to a quadratic curve at most doubles degree:
`(quadCurveRestrict p x y₁ y₂).natDegree ≤ 2 * p.totalDegree`. -/
theorem natDegree_quadCurveRestrict_le {m : ℕ} (p : MvPolynomial (Fin m) F)
    (x y₁ y₂ : Fin m → F) :
    (quadCurveRestrict p x y₁ y₂).natDegree ≤ 2 * p.totalDegree := by
  have hq : ∀ i : Fin m,
      (Polynomial.C (x i) + Polynomial.C (y₁ i) * Polynomial.X +
        Polynomial.C (y₂ i) * Polynomial.X ^ 2).natDegree ≤ 2 := by
    intro i
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      calc (Polynomial.C (y₁ i) * Polynomial.X).natDegree
          ≤ (Polynomial.C (y₁ i)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := Nat.add_le_add (by simp) Polynomial.natDegree_X_le
        _ ≤ 2 := by omega
    · calc (Polynomial.C (y₂ i) * Polynomial.X ^ 2).natDegree
          ≤ (Polynomial.C (y₂ i)).natDegree + (Polynomial.X ^ 2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 2 * Polynomial.X.natDegree := Nat.add_le_add (by simp) Polynomial.natDegree_pow_le
        _ ≤ 2 * 1 := by simp
        _ = 2 := rfl
  exact natDegree_aeval_le p _ hq

/-- **Schwartz–Zippel Reed–Muller Distance Bridge (`rm_distinct_agree_le`):**
Any two distinct `m`-variate polynomials of total degree `≤ d` over a finite field
`F` agree on at most `d * (Fintype.card F) ^ (m - 1)` points of `Fin m → F`. -/
theorem rm_distinct_agree_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} {p₁ p₂ : MvPolynomial (Fin m) F}
    (h₁ : p₁.totalDegree ≤ d) (h₂ : p₂.totalDegree ≤ d) (hne : p₁ ≠ p₂) :
    (Finset.univ.filter fun z : Fin m → F =>
      MvPolynomial.eval z p₁ = MvPolynomial.eval z p₂).card ≤
      d * (Fintype.card F) ^ (m - 1) := by
  have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p₁ - p₂).totalDegree ≤ d :=
    le_trans (MvPolynomial.totalDegree_sub p₁ p₂) (max_le h₁ h₂)
  have hsz := PNP.SchwartzZippelPIT.schwartz_zippel_zero_count_le
    (R := F) (p₁ - p₂) hsub_ne Finset.univ
  have heq : (Finset.univ.filter fun z : Fin m → F =>
        MvPolynomial.eval z p₁ = MvPolynomial.eval z p₂) =
      PNP.SchwartzZippelPIT.gridZeros (p₁ - p₂) Finset.univ := by
    ext z
    simp [PNP.SchwartzZippelPIT.mem_gridZeros, map_sub, sub_eq_zero]
  rw [heq]
  calc (PNP.SchwartzZippelPIT.gridZeros (p₁ - p₂) Finset.univ).card
      ≤ (p₁ - p₂).totalDegree * (Finset.univ : Finset F).card ^ (m - 1) := hsz
    _ ≤ d * (Fintype.card F) ^ (m - 1) := by
        rw [Finset.card_univ]
        exact Nat.mul_le_mul_right _ hsub_deg

/-- Explicit `MvPolynomial (Fin n) (ZMod p)` representing the BFNW multilinear extension of `f`. -/
noncomputable def ldeMvPoly {p n : ℕ} (f : (Fin n → Bool) → Bool) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ b : Fin n → Bool,
    MvPolynomial.C (PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f b)) *
      ∏ i : Fin n, if b i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- `ldeMvPoly f` evaluates identically to `PNP.BFNWLowDegreeExtensionCore.lde f`. -/
theorem eval_ldeMvPoly {p n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → ZMod p) :
    MvPolynomial.eval z (ldeMvPoly (p := p) f) =
      PNP.BFNWLowDegreeExtensionCore.lde (p := p) f z := by
  dsimp only [ldeMvPoly, PNP.BFNWLowDegreeExtensionCore.lde,
    PNP.BFNWLowDegreeExtensionCore.cubeBasis]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases b i <;> simp [PNP.BFNWLowDegreeExtensionCore.selFactor]

/-- The multilinear extension `ldeMvPoly f` has total degree at most `n`. -/
theorem totalDegree_ldeMvPoly_le {p n : ℕ} (f : (Fin n → Bool) → Bool) :
    (ldeMvPoly (p := p) f).totalDegree ≤ n := by
  dsimp only [ldeMvPoly]
  have hX_le : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
    intro i
    rw [MvPolynomial.X]
    refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : ZMod p)) ?_
    simp
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro b _
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ i : Fin n, (if b i then (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p))
        else 1 - MvPolynomial.X i).totalDegree
      ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases b i with
        | true => simp only [↓reduceIte]; exact hX_le i
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (hX_le i))
            simp
    _ = n := by simp

end MultivariateRestrictions

/-! ## Section 2: Pairwise Independence and Line-Sampling Chebyshev Concentration -/

section LineChebyshev

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluation of a uniform affine line at two distinct parameters `t₁ ≠ t₂` is a bijection
`(u, v) ↦ (u + t₁ • v, u + t₂ • v)` on `F^m × F^m` (exact pairwise independence). -/
def affineLine_pair_equiv {m : ℕ} {t₁ t₂ : F} (hne : t₁ ≠ t₂) :
    ((Fin m → F) × (Fin m → F)) ≃ ((Fin m → F) × (Fin m → F)) where
  toFun uv := (affineLine uv.1 uv.2 t₁, affineLine uv.1 uv.2 t₂)
  invFun ab :=
    let invD := (t₂ - t₁)⁻¹
    (fun i => ab.1 i - t₁ * (invD * (ab.2 i - ab.1 i)),
     fun i => invD * (ab.2 i - ab.1 i))
  left_inv uv := by
    have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    ext i <;> simp only [affineLine]
    · have h1 : (t₂ - t₁)⁻¹ * (uv.1 i + t₂ * uv.2 i - (uv.1 i + t₁ * uv.2 i)) = uv.2 i := by
        have : uv.1 i + t₂ * uv.2 i - (uv.1 i + t₁ * uv.2 i) = (t₂ - t₁) * uv.2 i := by ring
        rw [this, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      rw [h1]; ring
    · have : uv.1 i + t₂ * uv.2 i - (uv.1 i + t₁ * uv.2 i) = (t₂ - t₁) * uv.2 i := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  right_inv ab := by
    have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    ext i <;> simp only [affineLine]
    · ring
    · have h1 : (t₂ - t₁) * ((t₂ - t₁)⁻¹ * (ab.2 i - ab.1 i)) = ab.2 i - ab.1 i := by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      calc ab.1 i - t₁ * ((t₂ - t₁)⁻¹ * (ab.2 i - ab.1 i)) +
            t₂ * ((t₂ - t₁)⁻¹ * (ab.2 i - ab.1 i))
          = ab.1 i + (t₂ - t₁) * ((t₂ - t₁)⁻¹ * (ab.2 i - ab.1 i)) := by ring
        _ = ab.1 i + (ab.2 i - ab.1 i) := by rw [h1]
        _ = ab.2 i := by ring

/-- Evaluation of a random quadratic curve through a fixed point `x` at two distinct nonzero
parameters `t₁ ≠ t₂` (`t₁ ≠ 0`, `t₂ ≠ 0`) is a bijection on `F^m × F^m`. -/
def quadCurve_pair_equiv {m : ℕ} (x : Fin m → F) {t₁ t₂ : F}
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (hne : t₁ ≠ t₂) :
    ((Fin m → F) × (Fin m → F)) ≃ ((Fin m → F) × (Fin m → F)) where
  toFun y := (quadCurve x y.1 y.2 t₁, quadCurve x y.1 y.2 t₂)
  invFun ab :=
    let invD := (t₂ - t₁)⁻¹
    (fun i => invD * (t₂ * t₁⁻¹ * (ab.1 i - x i) - t₁ * t₂⁻¹ * (ab.2 i - x i)),
     fun i => invD * (t₂⁻¹ * (ab.2 i - x i) - t₁⁻¹ * (ab.1 i - x i)))
  left_inv y := by
    have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    ext i <;> simp only [quadCurve]
    · have h1 : t₁⁻¹ * (x i + t₁ * y.1 i + t₁ ^ 2 * y.2 i - x i) = y.1 i + t₁ * y.2 i := by
        have : x i + t₁ * y.1 i + t₁ ^ 2 * y.2 i - x i = t₁ * (y.1 i + t₁ * y.2 i) := by ring
        rw [this, ← mul_assoc, inv_mul_cancel₀ ht₁, one_mul]
      have h2 : t₂⁻¹ * (x i + t₂ * y.1 i + t₂ ^ 2 * y.2 i - x i) = y.1 i + t₂ * y.2 i := by
        have : x i + t₂ * y.1 i + t₂ ^ 2 * y.2 i - x i = t₂ * (y.1 i + t₂ * y.2 i) := by ring
        rw [this, ← mul_assoc, inv_mul_cancel₀ ht₂, one_mul]
      have h3 : t₂ * t₁⁻¹ * (x i + t₁ * y.1 i + t₁ ^ 2 * y.2 i - x i) -
          t₁ * t₂⁻¹ * (x i + t₂ * y.1 i + t₂ ^ 2 * y.2 i - x i) = (t₂ - t₁) * y.1 i := by
        rw [mul_assoc t₂, h1, mul_assoc t₁, h2]; ring
      rw [h3, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    · have h1 : t₁⁻¹ * (x i + t₁ * y.1 i + t₁ ^ 2 * y.2 i - x i) = y.1 i + t₁ * y.2 i := by
        have : x i + t₁ * y.1 i + t₁ ^ 2 * y.2 i - x i = t₁ * (y.1 i + t₁ * y.2 i) := by ring
        rw [this, ← mul_assoc, inv_mul_cancel₀ ht₁, one_mul]
      have h2 : t₂⁻¹ * (x i + t₂ * y.1 i + t₂ ^ 2 * y.2 i - x i) = y.1 i + t₂ * y.2 i := by
        have : x i + t₂ * y.1 i + t₂ ^ 2 * y.2 i - x i = t₂ * (y.1 i + t₂ * y.2 i) := by ring
        rw [this, ← mul_assoc, inv_mul_cancel₀ ht₂, one_mul]
      rw [h1, h2]
      have h3 : y.1 i + t₂ * y.2 i - (y.1 i + t₁ * y.2 i) = (t₂ - t₁) * y.2 i := by ring
      rw [h3, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  right_inv ab := by
    have hd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    ext i <;> simp only [quadCurve]
    · have hmul : x i + t₁ * ((t₂ - t₁)⁻¹ * (t₂ * t₁⁻¹ * (ab.1 i - x i) - t₁ * t₂⁻¹ * (ab.2 i - x i))) +
          t₁ ^ 2 * ((t₂ - t₁)⁻¹ * (t₂⁻¹ * (ab.2 i - x i) - t₁⁻¹ * (ab.1 i - x i))) =
          x i + (t₂ - t₁) * (t₂ - t₁)⁻¹ * (t₁ * t₁⁻¹) * (ab.1 i - x i) := by ring
      rw [hmul, mul_inv_cancel₀ hd, mul_inv_cancel₀ ht₁]; ring
    · have hmul : x i + t₂ * ((t₂ - t₁)⁻¹ * (t₂ * t₁⁻¹ * (ab.1 i - x i) - t₁ * t₂⁻¹ * (ab.2 i - x i))) +
          t₂ ^ 2 * ((t₂ - t₁)⁻¹ * (t₂⁻¹ * (ab.2 i - x i) - t₁⁻¹ * (ab.1 i - x i))) =
          x i + (t₂ - t₁) * (t₂ - t₁)⁻¹ * (t₂ * t₂⁻¹) * (ab.2 i - x i) := by ring
      rw [hmul, mul_inv_cancel₀ hd, mul_inv_cancel₀ ht₂]; ring

/-- Number of points along line `affineLine u v` that belong to `A : Finset (Fin m → F)`. -/
def lineHitCount {m : ℕ} (A : Finset (Fin m → F)) (u v : Fin m → F) : ℕ :=
  (Finset.univ.filter fun t : F => affineLine u v t ∈ A).card

/-- Number of nonzero points along `quadCurve x y₁ y₂` that belong to `A : Finset (Fin m → F)`. -/
def curveHitCount {m : ℕ} (A : Finset (Fin m → F)) (x y₁ y₂ : Fin m → F) : ℕ :=
  ((Finset.univ.erase (0 : F)).filter fun t : F => quadCurve x y₁ y₂ t ∈ A).card

/-- Generic pairwise-independent sampling Chebyshev concentration lemma over finite index sets:
given a family `f : Ω → T → α` such that every `t ∈ T` is uniform over `α` (`|{(ω) : f ω t ∈ A}| =
|Ω| * |A| / |α|` via `Q * c₁ = |Ω| * |A|`) and every distinct pair `t₁ ≠ t₂` is independent,
at most `4 * |Ω| * Q / (|T| * |A|)` samples hit `A` fewer than half the expected number of times. -/
private theorem pairwise_indep_chebyshev_bound
    {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Ω] [DecidableEq T]
    (hits : Ω → ℕ) (Q A_card : ℕ)
    (hsum1 : Q * ∑ ω : Ω, hits ω = Fintype.card Ω * Fintype.card T * A_card)
    (hsum2 : Q ^ 2 * ∑ ω : Ω, (hits ω) ^ 2 =
      Fintype.card Ω * Fintype.card T * Q * A_card +
      Fintype.card Ω * Fintype.card T * (Fintype.card T - 1) * A_card ^ 2)
    (_hA_le : A_card ≤ Q) :
    (Finset.univ.filter fun ω : Ω => 2 * Q * hits ω < Fintype.card T * A_card).card *
      (Fintype.card T * A_card) ≤ 4 * Fintype.card Ω * Q := by
  set B := Finset.univ.filter fun ω : Ω => 2 * Q * hits ω < Fintype.card T * A_card
  set N := Fintype.card Ω
  set K := Fintype.card T
  by_cases hKA : K * A_card = 0
  · rw [hKA, mul_zero]; exact Nat.zero_le _
  have hKA_pos : 0 < K * A_card := Nat.pos_of_ne_zero hKA
  -- Lower bound `∑_{ω ∈ Ω} (2 * Q * hits ω - 2 * K * A_card)^2 ≥ |B| * (K * A_card)^2` in `ℤ`.
  have hvar_lb : (B.card : ℤ) * ((K : ℤ) * (A_card : ℤ)) ^ 2 ≤
      ∑ ω : Ω, (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 := by
    have hsub : ∑ ω ∈ B, ((K : ℤ) * (A_card : ℤ)) ^ 2 ≤
        ∑ ω ∈ B, (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 := by
      refine Finset.sum_le_sum fun ω hω => ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hlt : 2 * (Q : ℤ) * (hits ω : ℤ) < (K : ℤ) * (A_card : ℤ) := by exact_mod_cast hω
      have hpos : (0 : ℤ) ≤ (K : ℤ) * (A_card : ℤ) := by positivity
      have hgap : (K : ℤ) * (A_card : ℤ) ≤
          2 * (K : ℤ) * (A_card : ℤ) - 2 * (Q : ℤ) * (hits ω : ℤ) := by linarith
      nlinarith
    have hmono : ∑ ω ∈ B, (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 ≤
        ∑ ω : Ω, (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    simpa [Finset.sum_const, nsmul_eq_mul] using le_trans hsub hmono
  -- Exact expansion of the variance sum in `ℤ`.
  have hK_ge1 : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, zero_mul] at hKA; exact hKA rfl
  have hsum1Z : (Q : ℤ) * ∑ ω : Ω, (hits ω : ℤ) = (N : ℤ) * (K : ℤ) * (A_card : ℤ) := by
    exact_mod_cast hsum1
  have hsum2Z : (Q : ℤ) ^ 2 * ∑ ω : Ω, (hits ω : ℤ) ^ 2 =
      (N : ℤ) * (K : ℤ) * (Q : ℤ) * (A_card : ℤ) +
      (N : ℤ) * (K : ℤ) * ((K : ℤ) - 1) * (A_card : ℤ) ^ 2 := by
    have hcast : ((Q ^ 2 * ∑ ω : Ω, (hits ω) ^ 2 : ℕ) : ℤ) =
        ((N * K * Q * A_card + N * K * (K - 1) * A_card ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hsum2
    push_cast [Nat.cast_sub hK_ge1] at hcast
    exact hcast
  have hvar_eq : ∑ ω : Ω, (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 =
      4 * (N : ℤ) * (K : ℤ) * (A_card : ℤ) * ((Q : ℤ) - (A_card : ℤ)) := by
    have hexp : ∑ ω : Ω, (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 =
        4 * ((Q : ℤ) ^ 2 * ∑ ω : Ω, (hits ω : ℤ) ^ 2) -
        8 * (K : ℤ) * (A_card : ℤ) * ((Q : ℤ) * ∑ ω : Ω, (hits ω : ℤ)) +
        4 * (N : ℤ) * (K : ℤ) ^ 2 * (A_card : ℤ) ^ 2 := by
      have hterm : ∀ ω : Ω,
          (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 =
          4 * (Q : ℤ) ^ 2 * (hits ω : ℤ) ^ 2 -
          8 * (K : ℤ) * (A_card : ℤ) * (Q : ℤ) * (hits ω : ℤ) +
          4 * (K : ℤ) ^ 2 * (A_card : ℤ) ^ 2 := fun _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hexp, hsum2Z, hsum1Z]
    ring
  have hvar_ub : ∑ ω : Ω, (2 * (Q : ℤ) * (hits ω : ℤ) - 2 * (K : ℤ) * (A_card : ℤ)) ^ 2 ≤
      4 * (N : ℤ) * (Q : ℤ) * ((K : ℤ) * (A_card : ℤ)) := by
    rw [hvar_eq]
    have hA_nn : (0 : ℤ) ≤ (A_card : ℤ) := Nat.cast_nonneg _
    have hle : (Q : ℤ) - (A_card : ℤ) ≤ (Q : ℤ) := by linarith
    have hfac_nn : (0 : ℤ) ≤ 4 * (N : ℤ) * (K : ℤ) * (A_card : ℤ) := by positivity
    nlinarith
  have hcomb : (B.card : ℤ) * ((K : ℤ) * (A_card : ℤ)) * ((K : ℤ) * (A_card : ℤ)) ≤
      4 * (N : ℤ) * (Q : ℤ) * ((K : ℤ) * (A_card : ℤ)) := by
    nlinarith
  have hcancel : (B.card : ℤ) * ((K : ℤ) * (A_card : ℤ)) ≤ 4 * (N : ℤ) * (Q : ℤ) := by
    have hposZ : (0 : ℤ) < (K : ℤ) * (A_card : ℤ) := by exact_mod_cast hKA_pos
    nlinarith
  exact_mod_cast hcancel

/-- First moment of `lineHitCount A u v` over all `(u, v) ∈ F^m × F^m`. -/
theorem sum_lineHitCount {m : ℕ} (A : Finset (Fin m → F)) :
    ∑ uv : (Fin m → F) × (Fin m → F), lineHitCount A uv.1 uv.2 =
      Fintype.card F * (Fintype.card F) ^ m * A.card := by
  have hcard_vec : Fintype.card (Fin m → F) = (Fintype.card F) ^ m := by
    simp [Fintype.card_pi]
  calc ∑ uv : (Fin m → F) × (Fin m → F), lineHitCount A uv.1 uv.2
      = ∑ uv : (Fin m → F) × (Fin m → F), ∑ t : F, if affineLine uv.1 uv.2 t ∈ A then 1 else 0 := by
        refine Finset.sum_congr rfl fun uv _ => ?_
        rw [lineHitCount, Finset.card_filter]
    _ = ∑ t : F, ∑ uv : (Fin m → F) × (Fin m → F), if affineLine uv.1 uv.2 t ∈ A then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ t : F, (Fintype.card F) ^ m * A.card := by
        refine Finset.sum_congr rfl fun t _ => ?_
        -- For fixed `t` and `v`, `u ↦ u + t • v` is a bijection `F^m ≃ F^m`.
        rw [Fintype.sum_prod_type_right]
        have hinner : ∀ v : Fin m → F,
            (∑ u : Fin m → F, if affineLine u v t ∈ A then 1 else 0) = A.card := by
          intro v
          let e : (Fin m → F) ≃ (Fin m → F) :=
            { toFun := fun u => affineLine u v t
              invFun := fun z => fun i => z i - t * v i
              left_inv := fun u => by funext i; simp [affineLine]
              right_inv := fun z => by funext i; simp [affineLine] }
          calc ∑ u : Fin m → F, (if affineLine u v t ∈ A then 1 else 0)
              = ∑ z : Fin m → F, (if z ∈ A then 1 else 0) :=
                Fintype.sum_equiv e _ _ fun _ => rfl
            _ = A.card := by simp [Finset.sum_ite_mem]
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, hcard_vec, smul_eq_mul]
    _ = Fintype.card F * (Fintype.card F) ^ m * A.card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_assoc]

/-- Second moment of `lineHitCount A u v` over all `(u, v) ∈ F^m × F^m`. -/
theorem sum_lineHitCount_sq {m : ℕ} (A : Finset (Fin m → F)) :
    ∑ uv : (Fin m → F) × (Fin m → F), (lineHitCount A uv.1 uv.2) ^ 2 =
      Fintype.card F * (Fintype.card F) ^ m * A.card +
      Fintype.card F * (Fintype.card F - 1) * A.card ^ 2 := by
  have hcard_vec : Fintype.card (Fin m → F) = (Fintype.card F) ^ m := by
    simp [Fintype.card_pi]
  have hsq : ∀ uv : (Fin m → F) × (Fin m → F),
      (lineHitCount A uv.1 uv.2) ^ 2 =
        ∑ t₁ : F, ∑ t₂ : F, if affineLine uv.1 uv.2 t₁ ∈ A ∧ affineLine uv.1 uv.2 t₂ ∈ A then 1 else 0 := by
    intro uv
    rw [lineHitCount, sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    by_cases h1 : affineLine uv.1 uv.2 t₁ ∈ A <;> by_cases h2 : affineLine uv.1 uv.2 t₂ ∈ A <;>
      simp [h1, h2]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ t₁ : F,
      (∑ uv : (Fin m → F) × (Fin m → F), ∑ t₂ : F,
        if affineLine uv.1 uv.2 t₁ ∈ A ∧ affineLine uv.1 uv.2 t₂ ∈ A then 1 else 0) =
      ∑ t₂ : F, ∑ uv : (Fin m → F) × (Fin m → F),
        if affineLine uv.1 uv.2 t₁ ∈ A ∧ affineLine uv.1 uv.2 t₂ ∈ A then 1 else 0 :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  have hpair : ∀ t₁ t₂ : F,
      (∑ uv : (Fin m → F) × (Fin m → F),
        if affineLine uv.1 uv.2 t₁ ∈ A ∧ affineLine uv.1 uv.2 t₂ ∈ A then 1 else 0) =
      if t₁ = t₂ then (Fintype.card F) ^ m * A.card else A.card ^ 2 := by
    intro t₁ t₂
    by_cases hEq : t₁ = t₂
    · subst hEq
      simp only [↓reduceIte, and_self]
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ v : Fin m → F,
          (∑ u : Fin m → F, if affineLine u v t₁ ∈ A then 1 else 0) = A.card := by
        intro v
        let e : (Fin m → F) ≃ (Fin m → F) :=
          { toFun := fun u => affineLine u v t₁
            invFun := fun z => fun i => z i - t₁ * v i
            left_inv := fun u => by funext i; simp [affineLine]
            right_inv := fun z => by funext i; simp [affineLine] }
        calc ∑ u : Fin m → F, (if affineLine u v t₁ ∈ A then 1 else 0)
            = ∑ z : Fin m → F, (if z ∈ A then 1 else 0) :=
              Fintype.sum_equiv e _ _ fun _ => rfl
          _ = A.card := by simp [Finset.sum_ite_mem]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, hcard_vec, smul_eq_mul]
    · simp only [hEq, ↓reduceIte]
      calc ∑ uv : (Fin m → F) × (Fin m → F),
            (if affineLine uv.1 uv.2 t₁ ∈ A ∧ affineLine uv.1 uv.2 t₂ ∈ A then 1 else 0)
          = ∑ ab : (Fin m → F) × (Fin m → F), (if ab.1 ∈ A ∧ ab.2 ∈ A then 1 else 0) :=
            Fintype.sum_equiv (affineLine_pair_equiv hEq) _ _ fun _ => rfl
        _ = (A ×ˢ A).card := by
            rw [← Finset.card_filter]
            congr 1; ext ⟨a, b⟩; simp
        _ = A.card ^ 2 := by rw [Finset.card_product, sq]
  simp_rw [hpair]
  have hinner_t : ∀ t₁ : F,
      (∑ t₂ : F, if t₁ = t₂ then (Fintype.card F) ^ m * A.card else A.card ^ 2) =
      (Fintype.card F) ^ m * A.card + (Fintype.card F - 1) * A.card ^ 2 := by
    intro t₁
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h1 : (Finset.univ.filter fun t₂ : F => t₁ = t₂).card = 1 := by
      have : (Finset.univ.filter fun t₂ : F => t₁ = t₂) = {t₁} := by
        ext t₂; simp [eq_comm]
      rw [this, Finset.card_singleton]
    have h2 : (Finset.univ.filter fun t₂ : F => ¬ t₁ = t₂).card = Fintype.card F - 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (fun t₂ => t₁ = t₂)
      rw [h1, Finset.card_univ] at this
      omega
    rw [h1, h2]
    simp [smul_eq_mul]
  simp_rw [hinner_t]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_add]
  ring

/-- **Line-Sampling Chebyshev Concentration Lemma (`line_chebyshev_low_hit_card_le`):**
Among all `(u, v) ∈ F^m × F^m`, the set of lines hitting `A` on strictly fewer than
`(1/2) * (|A| / q^m) * q` points has cardinality bounded by
`|lowHitLines| * (q * |A|) ≤ 4 * (q^m)^3`. -/
theorem line_chebyshev_low_hit_card_le {m : ℕ} (A : Finset (Fin m → F)) :
    (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
      2 * (Fintype.card F) ^ m * lineHitCount A uv.1 uv.2 < Fintype.card F * A.card).card *
      (Fintype.card F * A.card) ≤
      4 * ((Fintype.card F) ^ m) ^ 3 := by
  have hQ : Fintype.card (Fin m → F) = (Fintype.card F) ^ m := by simp [Fintype.card_pi]
  have hOm : Fintype.card ((Fin m → F) × (Fin m → F)) = ((Fintype.card F) ^ m) ^ 2 := by
    rw [Fintype.card_prod, hQ, sq]
  have hA_le : A.card ≤ (Fintype.card F) ^ m := by
    rw [← hQ]; exact Finset.card_le_univ A
  have h1 : (Fintype.card F) ^ m * ∑ uv : (Fin m → F) × (Fin m → F), lineHitCount A uv.1 uv.2 =
      Fintype.card ((Fin m → F) × (Fin m → F)) * Fintype.card F * A.card := by
    rw [sum_lineHitCount, hOm]; ring
  have h2 : ((Fintype.card F) ^ m) ^ 2 *
        ∑ uv : (Fin m → F) × (Fin m → F), (lineHitCount A uv.1 uv.2) ^ 2 =
      Fintype.card ((Fin m → F) × (Fin m → F)) * Fintype.card F * (Fintype.card F) ^ m * A.card +
      Fintype.card ((Fin m → F) × (Fin m → F)) * Fintype.card F * (Fintype.card F - 1) * A.card ^ 2 := by
    rw [sum_lineHitCount_sq, hOm]; ring
  have hbound := pairwise_indep_chebyshev_bound (Ω := (Fin m → F) × (Fin m → F)) (T := F)
    (fun uv => lineHitCount A uv.1 uv.2) ((Fintype.card F) ^ m) A.card h1 h2 hA_le
  rw [hOm] at hbound
  calc _ ≤ 4 * ((Fintype.card F) ^ m) ^ 2 * (Fintype.card F) ^ m := hbound
    _ = 4 * ((Fintype.card F) ^ m) ^ 3 := by ring

/-- **Density Form of Line-Sampling Chebyshev Concentration (`line_chebyshev_eps_bound`):**
If `A ⊆ F^m` has density at least `1 / invEps` (`q^m ≤ invEps * |A|` with `0 < |A|`), then
at most a `4 * invEps / q` fraction of all affine lines `(u, v) ∈ F^m × F^m` hit `A` on strictly
fewer than `q / (2 * invEps)` points (`2 * invEps * lineHitCount A u v < q`). -/
theorem line_chebyshev_eps_bound {m invEps : ℕ} (A : Finset (Fin m → F))
    (hA_pos : 0 < A.card) (hdens : (Fintype.card F) ^ m ≤ invEps * A.card) :
    (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
      2 * invEps * lineHitCount A uv.1 uv.2 < Fintype.card F).card * Fintype.card F ≤
      4 * invEps * ((Fintype.card F) ^ m) ^ 2 := by
  have hsub : (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
        2 * invEps * lineHitCount A uv.1 uv.2 < Fintype.card F) ⊆
      (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
        2 * (Fintype.card F) ^ m * lineHitCount A uv.1 uv.2 < Fintype.card F * A.card) := by
    intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    calc 2 * (Fintype.card F) ^ m * lineHitCount A uv.1 uv.2
        ≤ 2 * (invEps * A.card) * lineHitCount A uv.1 uv.2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdens)
      _ = (2 * invEps * lineHitCount A uv.1 uv.2) * A.card := by ring
      _ < Fintype.card F * A.card := Nat.mul_lt_mul_of_pos_right huv hA_pos
  have hcard_le := Finset.card_le_card hsub
  have hcheb := line_chebyshev_low_hit_card_le A
  have hmul : (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
        2 * invEps * lineHitCount A uv.1 uv.2 < Fintype.card F).card *
        Fintype.card F * A.card ≤
      4 * invEps * ((Fintype.card F) ^ m) ^ 2 * A.card := by
    calc (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
            2 * invEps * lineHitCount A uv.1 uv.2 < Fintype.card F).card *
            Fintype.card F * A.card
        = (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
            2 * invEps * lineHitCount A uv.1 uv.2 < Fintype.card F).card *
            (Fintype.card F * A.card) := by ring
      _ ≤ (Finset.univ.filter fun uv : (Fin m → F) × (Fin m → F) =>
            2 * (Fintype.card F) ^ m * lineHitCount A uv.1 uv.2 < Fintype.card F * A.card).card *
            (Fintype.card F * A.card) := Nat.mul_le_mul_right _ hcard_le
      _ ≤ 4 * ((Fintype.card F) ^ m) ^ 3 := hcheb
      _ = 4 * ((Fintype.card F) ^ m) ^ 2 * (Fintype.card F) ^ m := by ring
      _ ≤ 4 * ((Fintype.card F) ^ m) ^ 2 * (invEps * A.card) := Nat.mul_le_mul_left _ hdens
      _ = 4 * invEps * ((Fintype.card F) ^ m) ^ 2 * A.card := by ring
  exact Nat.le_of_mul_le_mul_right hmul hA_pos

/-- **Fixed-Point Quadratic-Curve Chebyshev Concentration (`quadCurve_chebyshev_eps_bound`):**
For ANY fixed query point `x ∈ F^m` and any `A ⊆ F^m` of density `≥ 1 / invEps`, at most a
`4 * invEps / (q - 1)` fraction of random quadratic curves `C_{x, y₁, y₂}` through `x` hit `A`
on fewer than `(q - 1) / (2 * invEps)` nonzero parameter values. -/
theorem quadCurve_chebyshev_eps_bound {m invEps : ℕ} (x : Fin m → F) (A : Finset (Fin m → F))
    (hA_pos : 0 < A.card) (hdens : (Fintype.card F) ^ m ≤ invEps * A.card) :
    (Finset.univ.filter fun y : (Fin m → F) × (Fin m → F) =>
      2 * invEps * curveHitCount A x y.1 y.2 < Fintype.card F - 1).card * (Fintype.card F - 1) ≤
      4 * invEps * ((Fintype.card F) ^ m) ^ 2 := by
  let Tnz := { t : F // t ≠ 0 }
  have hTnz_card : Fintype.card Tnz = Fintype.card F - 1 := by
    have h1 : Fintype.card Tnz = (Finset.univ.erase (0 : F)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext t; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hQ : Fintype.card (Fin m → F) = (Fintype.card F) ^ m := by simp [Fintype.card_pi]
  have hOm : Fintype.card ((Fin m → F) × (Fin m → F)) = ((Fintype.card F) ^ m) ^ 2 := by
    rw [Fintype.card_prod, hQ, sq]
  have hcurve_eq : ∀ y : (Fin m → F) × (Fin m → F),
      curveHitCount A x y.1 y.2 = ∑ t : Tnz, if quadCurve x y.1 y.2 t.val ∈ A then 1 else 0 := by
    intro y
    rw [curveHitCount, Finset.card_filter]
    exact Finset.sum_subtype (Finset.univ.erase (0 : F)) (fun t => by simp)
      (fun t => if quadCurve x y.1 y.2 t ∈ A then 1 else 0)
  have hsingle : ∀ t : Tnz,
      (∑ y : (Fin m → F) × (Fin m → F), if quadCurve x y.1 y.2 t.val ∈ A then 1 else 0) =
      (Fintype.card F) ^ m * A.card := by
    intro t
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ y₂ : Fin m → F,
        (∑ y₁ : Fin m → F, if quadCurve x y₁ y₂ t.val ∈ A then 1 else 0) = A.card := by
      intro y₂
      let e : (Fin m → F) ≃ (Fin m → F) :=
        { toFun := fun y₁ => quadCurve x y₁ y₂ t.val
          invFun := fun z => fun i => t.val⁻¹ * (z i - x i - t.val ^ 2 * y₂ i)
          left_inv := fun y₁ => by
            funext i; simp only [quadCurve]
            have : x i + t.val * y₁ i + t.val ^ 2 * y₂ i - x i - t.val ^ 2 * y₂ i =
                t.val * y₁ i := by ring
            rw [this, ← mul_assoc, inv_mul_cancel₀ t.property, one_mul]
          right_inv := fun z => by
            funext i; simp only [quadCurve]
            rw [← mul_assoc, mul_inv_cancel₀ t.property, one_mul]; ring }
      calc ∑ y₁ : Fin m → F, (if quadCurve x y₁ y₂ t.val ∈ A then 1 else 0)
          = ∑ z : Fin m → F, (if z ∈ A then 1 else 0) := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = A.card := by simp [Finset.sum_ite_mem]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, hQ, smul_eq_mul]
  have hsum1 : (Fintype.card F) ^ m * ∑ y : (Fin m → F) × (Fin m → F), curveHitCount A x y.1 y.2 =
      Fintype.card ((Fin m → F) × (Fin m → F)) * Fintype.card Tnz * A.card := by
    simp_rw [hcurve_eq]
    rw [Finset.sum_comm]
    simp_rw [hsingle]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hOm]
    ring
  have hsum2 : ((Fintype.card F) ^ m) ^ 2 *
        ∑ y : (Fin m → F) × (Fin m → F), (curveHitCount A x y.1 y.2) ^ 2 =
      Fintype.card ((Fin m → F) × (Fin m → F)) * Fintype.card Tnz * (Fintype.card F) ^ m * A.card +
      Fintype.card ((Fin m → F) × (Fin m → F)) * Fintype.card Tnz * (Fintype.card Tnz - 1) * A.card ^ 2 := by
    have hsq : ∀ y : (Fin m → F) × (Fin m → F),
        (curveHitCount A x y.1 y.2) ^ 2 =
          ∑ t₁ : Tnz, ∑ t₂ : Tnz,
            if quadCurve x y.1 y.2 t₁.val ∈ A ∧ quadCurve x y.1 y.2 t₂.val ∈ A then 1 else 0 := by
      intro y
      rw [hcurve_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      by_cases h1 : quadCurve x y.1 y.2 t₁.val ∈ A <;> by_cases h2 : quadCurve x y.1 y.2 t₂.val ∈ A <;>
        simp [h1, h2]
    have hraw : ∑ y : (Fin m → F) × (Fin m → F), (curveHitCount A x y.1 y.2) ^ 2 =
        Fintype.card Tnz * (Fintype.card F) ^ m * A.card +
        Fintype.card Tnz * (Fintype.card Tnz - 1) * A.card ^ 2 := by
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap : ∀ t₁ : Tnz,
          (∑ y : (Fin m → F) × (Fin m → F), ∑ t₂ : Tnz,
            if quadCurve x y.1 y.2 t₁.val ∈ A ∧ quadCurve x y.1 y.2 t₂.val ∈ A then 1 else 0) =
          ∑ t₂ : Tnz, ∑ y : (Fin m → F) × (Fin m → F),
            if quadCurve x y.1 y.2 t₁.val ∈ A ∧ quadCurve x y.1 y.2 t₂.val ∈ A then 1 else 0 :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      have hpair : ∀ t₁ t₂ : Tnz,
          (∑ y : (Fin m → F) × (Fin m → F),
            if quadCurve x y.1 y.2 t₁.val ∈ A ∧ quadCurve x y.1 y.2 t₂.val ∈ A then 1 else 0) =
          if t₁ = t₂ then (Fintype.card F) ^ m * A.card else A.card ^ 2 := by
        intro t₁ t₂
        by_cases hEq : t₁ = t₂
        · subst hEq; simp only [↓reduceIte, and_self]; exact hsingle t₁
        · simp only [hEq, ↓reduceIte]
          have hne_val : t₁.val ≠ t₂.val := fun hv => hEq (Subtype.ext hv)
          calc ∑ y : (Fin m → F) × (Fin m → F),
                (if quadCurve x y.1 y.2 t₁.val ∈ A ∧ quadCurve x y.1 y.2 t₂.val ∈ A then 1 else 0)
              = ∑ ab : (Fin m → F) × (Fin m → F), (if ab.1 ∈ A ∧ ab.2 ∈ A then 1 else 0) :=
                Fintype.sum_equiv (quadCurve_pair_equiv x t₁.property t₂.property hne_val) _ _ fun _ => rfl
            _ = (A ×ˢ A).card := by
                rw [← Finset.card_filter]; congr 1; ext ⟨a, b⟩; simp
            _ = A.card ^ 2 := by rw [Finset.card_product, sq]
      simp_rw [hpair]
      have hinner_t : ∀ t₁ : Tnz,
          (∑ t₂ : Tnz, if t₁ = t₂ then (Fintype.card F) ^ m * A.card else A.card ^ 2) =
          (Fintype.card F) ^ m * A.card + (Fintype.card Tnz - 1) * A.card ^ 2 := by
        intro t₁
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have h1 : (Finset.univ.filter fun t₂ : Tnz => t₁ = t₂).card = 1 := by
          have : (Finset.univ.filter fun t₂ : Tnz => t₁ = t₂) = {t₁} := by
            ext t₂; simp [eq_comm]
          rw [this, Finset.card_singleton]
        have h2 : (Finset.univ.filter fun t₂ : Tnz => ¬ t₁ = t₂).card = Fintype.card Tnz - 1 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Tnz)) (fun t₂ => t₁ = t₂)
          rw [h1, Finset.card_univ] at this; omega
        rw [h1, h2]; simp [smul_eq_mul]
      simp_rw [hinner_t]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_add]
      ring
    rw [hraw, hOm]; ring
  have hA_le : A.card ≤ (Fintype.card F) ^ m := by rw [← hQ]; exact Finset.card_le_univ A
  have hcheb := pairwise_indep_chebyshev_bound (Ω := (Fin m → F) × (Fin m → F)) (T := Tnz)
    (fun y => curveHitCount A x y.1 y.2) ((Fintype.card F) ^ m) A.card hsum1 hsum2 hA_le
  rw [hTnz_card, hOm] at hcheb
  have hsub : (Finset.univ.filter fun y : (Fin m → F) × (Fin m → F) =>
        2 * invEps * curveHitCount A x y.1 y.2 < Fintype.card F - 1) ⊆
      (Finset.univ.filter fun y : (Fin m → F) × (Fin m → F) =>
        2 * (Fintype.card F) ^ m * curveHitCount A x y.1 y.2 < (Fintype.card F - 1) * A.card) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    calc 2 * (Fintype.card F) ^ m * curveHitCount A x y.1 y.2
        ≤ 2 * (invEps * A.card) * curveHitCount A x y.1 y.2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdens)
      _ = (2 * invEps * curveHitCount A x y.1 y.2) * A.card := by ring
      _ < (Fintype.card F - 1) * A.card := Nat.mul_lt_mul_of_pos_right hy hA_pos
  have hmul : (Finset.univ.filter fun y : (Fin m → F) × (Fin m → F) =>
        2 * invEps * curveHitCount A x y.1 y.2 < Fintype.card F - 1).card *
        (Fintype.card F - 1) * A.card ≤
      4 * invEps * ((Fintype.card F) ^ m) ^ 2 * A.card := by
    calc _ = (Finset.univ.filter fun y : (Fin m → F) × (Fin m → F) =>
              2 * invEps * curveHitCount A x y.1 y.2 < Fintype.card F - 1).card *
              ((Fintype.card F - 1) * A.card) := by ring
      _ ≤ (Finset.univ.filter fun y : (Fin m → F) × (Fin m → F) =>
              2 * (Fintype.card F) ^ m * curveHitCount A x y.1 y.2 <
                (Fintype.card F - 1) * A.card).card *
              ((Fintype.card F - 1) * A.card) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ 4 * ((Fintype.card F) ^ m) ^ 2 * (Fintype.card F) ^ m := hcheb
      _ ≤ 4 * ((Fintype.card F) ^ m) ^ 2 * (invEps * A.card) := Nat.mul_le_mul_left _ hdens
      _ = 4 * invEps * ((Fintype.card F) ^ m) ^ 2 * A.card := by ring
  exact Nat.le_of_mul_le_mul_right hmul hA_pos

end LineChebyshev

/-! ## Section 3: STV01 Advice Disambiguation (List Decoder & Constructive Gauss–Jordan + Hensel) -/

section STV01AdviceDisambiguation

/-- Build a univariate polynomial of degree `≤ d` from its coefficient tuple `c : Fin (d + 1) → F`. -/
noncomputable def polyOfFinCoeffs {F : Type*} [Field F] (d : ℕ) (c : Fin (d + 1) → F) : F[X] :=
  ∑ i : Fin (d + 1), Polynomial.monomial i.val (c i)

/-- `polyOfFinCoeffs d c` has degree at most `d`. -/
theorem natDegree_polyOfFinCoeffs_le {F : Type*} [Field F] (d : ℕ) (c : Fin (d + 1) → F) :
    (polyOfFinCoeffs d c).natDegree ≤ d := by
  dsimp only [polyOfFinCoeffs]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact le_trans (Polynomial.natDegree_monomial_le (c i)) (Nat.lt_succ_iff.mp i.isLt)

/-- Every polynomial `g : F[X]` with `g.natDegree ≤ d` is in the range of `polyOfFinCoeffs d`. -/
theorem exists_polyOfFinCoeffs {F : Type*} [Field F] {d : ℕ} {g : F[X]} (hg : g.natDegree ≤ d) :
    ∃ c : Fin (d + 1) → F, polyOfFinCoeffs d c = g := by
  refine ⟨fun i => g.coeff i.val, ?_⟩
  ext k
  dsimp only [polyOfFinCoeffs]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < d + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hval : i.val ≠ k := fun h => hne (Fin.ext h)
      simp [Polynomial.coeff_monomial, hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hgt : g.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hval : i.val ≠ k := by omega
    simp [Polynomial.coeff_monomial, hval]

/-- The canonical finite Sudan list of all degree-`≤ d` univariate polynomials agreeing with
`t ↦ r (affineLine x y t)` on at least `t_thr` points of `F`. -/
noncomputable def rsListOnLine {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (r : (Fin m → F) → F) (t_thr d : ℕ) (x y : Fin m → F) : Finset F[X] :=
  (Finset.univ.image (polyOfFinCoeffs (F := F) d)).filter fun g =>
    t_thr ≤ rsAgreeCount Finset.univ (fun t => r (affineLine x y t)) g

/-- Membership characterization for `rsListOnLine`. -/
theorem mem_rsListOnLine {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {r : (Fin m → F) → F} {t_thr d : ℕ} {x y : Fin m → F} {g : F[X]} :
    g ∈ rsListOnLine r t_thr d x y ↔
      g.natDegree ≤ d ∧ t_thr ≤ rsAgreeCount Finset.univ (fun t => r (affineLine x y t)) g := by
  simp only [rsListOnLine, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨c, rfl⟩, hagree⟩
    exact ⟨natDegree_polyOfFinCoeffs_le d c, hagree⟩
  · rintro ⟨hdeg, hagree⟩
    exact ⟨exists_polyOfFinCoeffs hdeg, hagree⟩

/-- Canonical STV01 zero-ambiguity list disambiguator: on line `L(t) = x + t • (x₀ - x)`,
if a unique polynomial `g ∈ rsListOnLine r t_thr d x (x₀ - x)` satisfies `g.eval 1 = a`,
output `g.eval 0`; otherwise output `0`. -/
noncomputable def stv01ListDisambigDecode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (r : (Fin m → F) → F) (t_thr d : ℕ) (x x₀ : Fin m → F) (a : F) : F :=
  let matching := (rsListOnLine r t_thr d x (x₀ - x)).filter fun g => g.eval 1 = a
  if h : matching.card = 1 then
    (matching.toList.head (by
      rw [← List.length_pos_iff, Finset.length_toList, h]; exact Nat.one_pos)).eval 0
  else 0

/-- If `g₀ ∈ rsListOnLine r t_thr d x (x₀ - x)` satisfies `g₀.eval 1 = a` and no distinct
`g ∈ rsListOnLine r t_thr d x (x₀ - x)` satisfies `g.eval 1 = a`, then
`stv01ListDisambigDecode r t_thr d x x₀ a = g₀.eval 0`. -/
theorem stv01ListDisambigDecode_eq_of_unique {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {r : (Fin m → F) → F} {t_thr d : ℕ} {x x₀ : Fin m → F} {a : F} {g₀ : F[X]}
    (hmem : g₀ ∈ rsListOnLine r t_thr d x (x₀ - x)) (heval : g₀.eval 1 = a)
    (huniq : ∀ g ∈ rsListOnLine r t_thr d x (x₀ - x), g.eval 1 = a → g = g₀) :
    stv01ListDisambigDecode r t_thr d x x₀ a = g₀.eval 0 := by
  dsimp only [stv01ListDisambigDecode]
  set matching := (rsListOnLine r t_thr d x (x₀ - x)).filter fun g => g.eval 1 = a
  have hsing : matching = {g₀} := by
    ext g
    simp only [matching, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hg, hge⟩; exact huniq g hg hge
    · intro h; subst h; exact ⟨hmem, heval⟩
  have hcard : matching.card = 1 := by rw [hsing, Finset.card_singleton]
  have hne : matching.toList ≠ [] := by
    rw [← List.length_pos_iff, Finset.length_toList, hcard]; exact Nat.one_pos
  have hhead_mem : matching.toList.head hne ∈ matching :=
    Finset.mem_toList.mp (List.head_mem hne)
  have hhead_eq : matching.toList.head hne = g₀ := by
    have h1 : matching.toList.head hne ∈ ({g₀} : Finset F[X]) := by
      rwa [← hsing]
    exact Finset.mem_singleton.mp h1
  change (if h : matching.card = 1 then
      (matching.toList.head (by
        rw [← List.length_pos_iff, Finset.length_toList, h]; exact Nat.one_pos)).eval 0
    else 0) = g₀.eval 0
  split_ifs
  exact congrArg (Polynomial.eval 0) hhead_eq

/-- Rescaling a univariate polynomial `g(X)` to `g(s * X)` preserves degree and scales roots. -/
noncomputable def scalePoly {F : Type*} [Field F] (s : F) (g : F[X]) : F[X] :=
  g.comp (Polynomial.C s * Polynomial.X)

/-- Evaluating `scalePoly s g` at `t` gives `g.eval (s * t)`. -/
@[simp] theorem eval_scalePoly {F : Type*} [Field F] (s : F) (g : F[X]) (t : F) :
    (scalePoly s g).eval t = g.eval (s * t) := by
  simp [scalePoly, Polynomial.eval_comp]

/-- `scalePoly s` does not increase `natDegree`. -/
theorem natDegree_scalePoly_le {F : Type*} [Field F] (s : F) (g : F[X]) :
    (scalePoly s g).natDegree ≤ g.natDegree := by
  dsimp only [scalePoly]
  calc (g.comp (Polynomial.C s * Polynomial.X)).natDegree
      ≤ g.natDegree * (Polynomial.C s * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
    _ ≤ g.natDegree * 1 := by
        refine Nat.mul_le_mul_left _ ?_
        calc (Polynomial.C s * Polynomial.X).natDegree
            ≤ (Polynomial.C s).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := Nat.add_le_add (by simp) Polynomial.natDegree_X_le
          _ = 1 := rfl
    _ = g.natDegree := Nat.mul_one _

/-- For `s ≠ 0`, `scalePoly s` and `scalePoly s⁻¹` are inverses. -/
theorem scalePoly_inv_comp {F : Type*} [Field F] {s : F} (hs : s ≠ 0) (g : F[X]) :
    scalePoly s⁻¹ (scalePoly s g) = g := by
  dsimp only [scalePoly]
  rw [Polynomial.comp_assoc]
  have harg : (Polynomial.C s * Polynomial.X).comp (Polynomial.C s⁻¹ * Polynomial.X) = Polynomial.X := by
    simp [Polynomial.mul_comp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hs]
  rw [harg, Polynomial.comp_X]

/-- **Line-Rescaling Collision Bound (`card_list_collision_pairs_le`):**
Via double counting over `(s, x, y) ∈ (F \ {0}) × F^m × F^m` and Sudan's list-size bound,
whenever `1 ≤ d` and `2 * d * q < t_thr ^ 2`, the set of pairs `(x, x₀)` where a distinct
member of `rsListOnLine r t_thr d x (x₀ - x)` collides with `p` at `t = 1` satisfies
`(q - 1) * |BadColl| ≤ (q^m)^2 * Nat.sqrt (2 * d * q)`. -/
theorem card_list_collision_pairs_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d t_thr : ℕ} (hd : 1 ≤ d) (ht : 2 * d * Fintype.card F < t_thr ^ 2)
    (r : (Fin m → F) → F) (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    (Fintype.card F - 1) *
      (Finset.univ.filter fun xx₀ : (Fin m → F) × (Fin m → F) =>
        ∃ g ∈ rsListOnLine r t_thr d xx₀.1 (xx₀.2 - xx₀.1),
          g ≠ lineRestrict p xx₀.1 (xx₀.2 - xx₀.1) ∧ g.eval 1 = MvPolynomial.eval xx₀.2 p).card ≤
      ((Fintype.card F) ^ m) ^ 2 * Nat.sqrt (2 * d * Fintype.card F) := by
  classical
  set BadColl := Finset.univ.filter fun xx₀ : (Fin m → F) × (Fin m → F) =>
    ∃ g ∈ rsListOnLine r t_thr d xx₀.1 (xx₀.2 - xx₀.1),
      g ≠ lineRestrict p xx₀.1 (xx₀.2 - xx₀.1) ∧ g.eval 1 = MvPolynomial.eval xx₀.2 p
  let Tnz := { s : F // s ≠ 0 }
  have hTnz_card : Fintype.card Tnz = Fintype.card F - 1 := by
    have h1 : Fintype.card Tnz = (Finset.univ.erase (0 : F)).card := by
      rw [Fintype.card_subtype]; congr 1; ext t; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  -- For every fixed `s ≠ 0`, `(x, y) ↦ (x, x + s • y)` is a bijection on `F^m × F^m`.
  have hbij : ∀ s : Tnz,
      (∑ xy : (Fin m → F) × (Fin m → F),
        if (xy.1, affineLine xy.1 xy.2 s.val) ∈ BadColl then 1 else 0) = BadColl.card := by
    intro s
    let e : ((Fin m → F) × (Fin m → F)) ≃ ((Fin m → F) × (Fin m → F)) :=
      { toFun := fun xy => (xy.1, affineLine xy.1 xy.2 s.val)
        invFun := fun xx₀ => (xx₀.1, fun i => s.val⁻¹ * (xx₀.2 i - xx₀.1 i))
        left_inv := fun xy => by
          ext i
          · rfl
          · simp only [affineLine]
            have : xy.1 i + s.val * xy.2 i - xy.1 i = s.val * xy.2 i := by ring
            rw [this, ← mul_assoc, inv_mul_cancel₀ s.property, one_mul]
        right_inv := fun xx₀ => by
          ext i
          · rfl
          · simp only [affineLine, ← mul_assoc, mul_inv_cancel₀ s.property, one_mul]; ring }
    calc ∑ xy : (Fin m → F) × (Fin m → F),
          (if (xy.1, affineLine xy.1 xy.2 s.val) ∈ BadColl then 1 else 0)
        = ∑ xx₀ : (Fin m → F) × (Fin m → F), (if xx₀ ∈ BadColl then 1 else 0) :=
          Fintype.sum_equiv e _ _ fun _ => rfl
      _ = BadColl.card := by simp [Finset.sum_ite_mem]
  -- For fixed `(x, y)`, any `s ≠ 0` causing a collision at `t = 1` on `(x, x + s • y)` induces
  -- a root `s` of `g' - lineRestrict p x y` for some `g' ∈ rsListOnLine r t_thr d x y`.
  have hper_line : ∀ xy : (Fin m → F) × (Fin m → F),
      (∑ s : Tnz, if (xy.1, affineLine xy.1 xy.2 s.val) ∈ BadColl then 1 else 0) ≤
        Nat.sqrt (2 * d * Fintype.card F) := by
    intro xy
    set x := xy.1
    set y := xy.2
    set L := rsListOnLine r t_thr d x y
    set pL := lineRestrict p x y
    have hL_bound : L.card ≤ Nat.sqrt (2 * d * Fintype.card F) / d := by
      have h := sudan_list_size_sqrt_bound (S := (Finset.univ : Finset F))
        (r := fun t => r (affineLine x y t)) hd (by simpa using ht) L
        (fun g hg => mem_rsListOnLine.mp hg)
      simpa using h.1
    have hsub : (Finset.univ.filter fun s : Tnz => (x, affineLine x y s.val) ∈ BadColl).image Subtype.val ⊆
        (L.filter fun g => g ≠ pL).biUnion fun g =>
          Finset.univ.filter fun s : F => g.eval s = pL.eval s := by
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨⟨s, hs_ne⟩, hs_filt, rfl⟩ := hs
      rw [Finset.mem_filter] at hs_filt
      have hbad : (x, affineLine x y s) ∈ BadColl := hs_filt.2
      simp only [BadColl, Finset.mem_filter, Finset.mem_univ, true_and] at hbad
      obtain ⟨g, hg_mem, hg_ne, hg_eq⟩ := hbad
      have hdiff : affineLine x y s - x = fun i => s * y i := by
        funext i; simp [affineLine]
      rw [hdiff] at hg_mem hg_ne
      -- Rescale `g' := scalePoly s⁻¹ g`; show `g' ∈ L`, `g' ≠ pL`, and `g'.eval s = pL.eval s`.
      set g' := scalePoly s⁻¹ g
      have hg_spec := mem_rsListOnLine.mp hg_mem
      have hg'_deg : g'.natDegree ≤ d := le_trans (natDegree_scalePoly_le s⁻¹ g) hg_spec.1
      have hg'_agree : rsAgreeCount Finset.univ (fun t => r (affineLine x y t)) g' =
          rsAgreeCount Finset.univ (fun t => r (affineLine x (fun i => s * y i) t)) g := by
        dsimp only [rsAgreeCount, rsAgreeSet]
        let e : F ≃ F :=
          { toFun := fun t => s⁻¹ * t
            invFun := fun u => s * u
            left_inv := fun t => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
            right_inv := fun u => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul] }
        refine Finset.card_bij (fun t _ => e t) (fun t ht => ?_) (fun _ _ _ _ h => e.injective h) (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          change g.eval (s⁻¹ * t) = r (affineLine x (fun i => s * y i) (s⁻¹ * t))
          have hev : g.eval (s⁻¹ * t) = g'.eval t := by simp [g']
          rw [hev, ht, affineLine_smul, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          refine ⟨s * u, ?_, by simp [e, ← mul_assoc, inv_mul_cancel₀ hs_ne]⟩
          have hev : g'.eval (s * u) = g.eval u := by
            simp [g', ← mul_assoc, inv_mul_cancel₀ hs_ne]
          rw [hev, hu, affineLine_smul]
      have hg'_mem : g' ∈ L := mem_rsListOnLine.mpr ⟨hg'_deg, by rw [hg'_agree]; exact hg_spec.2⟩
      have hg'_ne : g' ≠ pL := by
        intro heq
        apply hg_ne
        have hcomp : scalePoly s g' = g := by
          have := scalePoly_inv_comp (inv_ne_zero hs_ne) g
          simpa [g', inv_inv] using this
        rw [← hcomp, heq]
        have hscale_line : ∀ q : MvPolynomial (Fin m) F,
            scalePoly s (lineRestrict q x y) = lineRestrict q x (fun i => s * y i) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c => simp [scalePoly, lineRestrict]
          | add q₁ q₂ ih₁ ih₂ =>
              simp only [lineRestrict, map_add, scalePoly, Polynomial.add_comp] at ih₁ ih₂ ⊢
              rw [ih₁, ih₂]
          | mul_X q₁ i ih =>
              simp only [lineRestrict, map_mul, MvPolynomial.aeval_X, scalePoly,
                Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
                Polynomial.X_comp] at ih ⊢
              rw [ih]; ring
        exact hscale_line p
      have hg'_at_s : g'.eval s = pL.eval s := by
        simp only [g', eval_scalePoly, inv_mul_cancel₀ hs_ne, hg_eq, pL, eval_lineRestrict]
      rw [Finset.mem_biUnion]
      exact ⟨g', Finset.mem_filter.mpr ⟨hg'_mem, hg'_ne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hg'_at_s⟩⟩
    have hcard_eq : (∑ s : Tnz, if (x, affineLine x y s.val) ∈ BadColl then 1 else 0) =
        ((Finset.univ.filter fun s : Tnz => (x, affineLine x y s.val) ∈ BadColl).image Subtype.val).card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter]
    rw [hcard_eq]
    calc _ ≤ ((L.filter fun g => g ≠ pL).biUnion fun g =>
              Finset.univ.filter fun s : F => g.eval s = pL.eval s).card := Finset.card_le_card hsub
      _ ≤ ∑ g ∈ L.filter fun g => g ≠ pL,
            (Finset.univ.filter fun s : F => g.eval s = pL.eval s).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ L.filter fun g => g ≠ pL, d := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [Finset.mem_filter] at hg
          exact rs_distinct_agree_le Finset.univ (mem_rsListOnLine.mp hg.1).1
            (le_trans (natDegree_lineRestrict_le p x y) hp) hg.2
      _ = (L.filter fun g => g ≠ pL).card * d := by simp
      _ ≤ L.card * d := Nat.mul_le_mul_right d (Finset.card_filter_le _ _)
      _ ≤ (Nat.sqrt (2 * d * Fintype.card F) / d) * d := Nat.mul_le_mul_right d hL_bound
      _ ≤ Nat.sqrt (2 * d * Fintype.card F) := Nat.div_mul_le_self _ d
  -- Combine both sides of the double sum over `Tnz × (F^m × F^m)`.
  have hQ : Fintype.card ((Fin m → F) × (Fin m → F)) = ((Fintype.card F) ^ m) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi]; simp [sq]
  calc (Fintype.card F - 1) * BadColl.card
      = ∑ _s : Tnz, BadColl.card := by rw [Finset.sum_const, Finset.card_univ, hTnz_card, smul_eq_mul]
    _ = ∑ s : Tnz, ∑ xy : (Fin m → F) × (Fin m → F),
          if (xy.1, affineLine xy.1 xy.2 s.val) ∈ BadColl then 1 else 0 :=
        Finset.sum_congr rfl fun s _ => (hbij s).symm
    _ = ∑ xy : (Fin m → F) × (Fin m → F), ∑ s : Tnz,
          if (xy.1, affineLine xy.1 xy.2 s.val) ∈ BadColl then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _xy : (Fin m → F) × (Fin m → F), Nat.sqrt (2 * d * Fintype.card F) :=
        Finset.sum_le_sum fun xy _ => hper_line xy
    _ = ((Fintype.card F) ^ m) ^ 2 * Nat.sqrt (2 * d * Fintype.card F) := by
        rw [Finset.sum_const, Finset.card_univ, hQ, smul_eq_mul]

/-- Explicit ordered list of `(1, d)`-weighted exponent pairs `(i, j)` with `i + d * j ≤ D`. -/
def weightedExpsList (d D : ℕ) : List (ℕ × ℕ) :=
  ((List.range (D + 1)).flatMap fun j =>
    (List.range (D + 1)).map fun i => (i, j)).filter fun ij => ij.1 + d * ij.2 ≤ D

/-- `weightedExpsList d D` has no duplicate elements. -/
theorem nodup_weightedExpsList (d D : ℕ) : (weightedExpsList d D).Nodup := by
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1) List.nodup_range, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro j₁ _ j₂ _ hne x hx₁ hx₂
  rw [List.mem_map] at hx₁ hx₂
  obtain ⟨_, _, rfl⟩ := hx₁
  obtain ⟨_, _, h2⟩ := hx₂
  exact hne (Prod.mk.inj h2).2.symm

/-- `weightedExpsList d D` contains the exact same pairs as `weightedExps d D`. -/
theorem mem_weightedExpsList {d D : ℕ} {ij : ℕ × ℕ} :
    ij ∈ weightedExpsList d D ↔ ij ∈ weightedExps d D := by
  simp only [weightedExpsList, weightedExps, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_range, decide_eq_true_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨j, hj, i, hi, rfl⟩, hle⟩
    exact ⟨⟨hi, hj⟩, hle⟩
  · rintro ⟨⟨hi, hj⟩, hle⟩
    exact ⟨⟨ij.2, hj, ij.1, hi, rfl⟩, hle⟩

/-- Length of `weightedExpsList d D` equals `(weightedExps d D).card`. -/
theorem length_weightedExpsList (d D : ℕ) :
    (weightedExpsList d D).length = (weightedExps d D).card := by
  have hset : (weightedExpsList d D).toFinset = weightedExps d D := by
    ext ij; simp [mem_weightedExpsList]
  rw [← hset, List.toFinset_card_of_nodup (nodup_weightedExpsList d D)]

/-- Build a bivariate polynomial over `ZMod p` from coefficients indexed by `Fin (weightedExpsList d D).length`. -/
noncomputable def polyOfExpsListCoeffs {p : ℕ} (d D : ℕ)
    (c : Fin (weightedExpsList d D).length → ZMod p) : Polynomial (Polynomial (ZMod p)) :=
  ∑ idx : Fin (weightedExpsList d D).length,
    let ij := (weightedExpsList d D).get idx
    Polynomial.monomial ij.2 (Polynomial.monomial ij.1 (c idx))

/-- Constructive Sudan interpolation matrix on `ZMod p` for received line values `vals : Fin p → ZMod p`. -/
def sudanLineMatrix {p : ℕ} (d D : ℕ) (vals : Fin p → ZMod p) :
    Fin p → Fin (weightedExpsList d D).length → ZMod p :=
  fun r c =>
    let ij := (weightedExpsList d D).get c
    ((r.val : ZMod p) ^ ij.1) * (vals r) ^ ij.2

/-- Constructive bivariate interpolation polynomial over `ZMod p` found by `gaussJordanKernel`. -/
noncomputable def sudanLinePoly {p : ℕ} [Fact p.Prime] (d D : ℕ)
    (hlt : p < (weightedExpsList d D).length) (vals : Fin p → ZMod p) :
    Polynomial (Polynomial (ZMod p)) :=
  polyOfExpsListCoeffs d D (gaussJordanKernel (sudanLineMatrix d D vals) hlt)

/-- `sudanLinePoly` is nonzero, has `(1, d)`-weighted degree `≤ D`, and vanishes at every
`((r.val : ZMod p), vals r)`. -/
theorem sudanLinePoly_spec {p : ℕ} [Fact p.Prime] {d D : ℕ}
    (hlt : p < (weightedExpsList d D).length) (vals : Fin p → ZMod p) :
    let Q := sudanLinePoly d D hlt vals
    Q ≠ 0 ∧ HasWeightedDeg Q d D ∧
      ∀ t : ZMod p, bivariateEval Q t (vals ⟨t.val, t.val_lt⟩) = 0 := by
  dsimp only [sudanLinePoly]
  let c := gaussJordanKernel (sudanLineMatrix d D vals) hlt
  have hnodup : (weightedExpsList d D).Nodup := nodup_weightedExpsList d D
  have hget_inj : Function.Injective (weightedExpsList d D).get := by
    intro idx₁ idx₂ h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by simpa [List.get_eq_getElem] using h))
  have hcoeff : ∀ j i : ℕ, (((polyOfExpsListCoeffs d D c).coeff j).coeff i) =
      match (List.finRange (weightedExpsList d D).length).find?
          (fun idx => decide ((weightedExpsList d D).get idx = (i, j))) with
      | some idx => c idx
      | none => 0 := by
    intro j i
    dsimp only [polyOfExpsListCoeffs]
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    cases hf : (List.finRange (weightedExpsList d D).length).find?
        (fun idx => decide ((weightedExpsList d D).get idx = (i, j))) with
    | some idx0 =>
        have h0 : (weightedExpsList d D).get idx0 = (i, j) :=
          of_decide_eq_true (by simpa using List.find?_some hf)
        rw [Finset.sum_eq_single idx0]
        · rw [h0]; simp
        · intro idx _ hne
          have hpair_ne : (weightedExpsList d D).get idx ≠ (i, j) :=
            fun heq => hne (hget_inj (heq.trans h0.symm))
          by_cases hj : ((weightedExpsList d D).get idx).2 = j
          · have hi : ((weightedExpsList d D).get idx).1 ≠ i := fun hi => hpair_ne (Prod.ext hi hj)
            simp only [Polynomial.coeff_monomial, hj, hi, ↓reduceIte]
          · simp only [Polynomial.coeff_monomial, hj, ↓reduceIte, Polynomial.coeff_zero]
        · intro h; exact absurd (Finset.mem_univ idx0) h
    | none =>
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hpair_ne : (weightedExpsList d D).get idx ≠ (i, j) := by
          have hn := List.find?_eq_none.mp hf idx (List.mem_finRange idx)
          simpa using hn
        by_cases hj : ((weightedExpsList d D).get idx).2 = j
        · have hi : ((weightedExpsList d D).get idx).1 ≠ i := fun hi => hpair_ne (Prod.ext hi hj)
          simp only [Polynomial.coeff_monomial, hj, hi, ↓reduceIte]
        · simp only [Polynomial.coeff_monomial, hj, ↓reduceIte, Polynomial.coeff_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- Nonzero
    intro hQ0
    apply gaussJordanKernel_ne_zero (sudanLineMatrix d D vals) hlt
    funext idx
    set ij := (weightedExpsList d D).get idx
    have hzero := congrArg (fun P : Polynomial (Polynomial (ZMod p)) => (P.coeff ij.2).coeff ij.1) hQ0
    change ((polyOfExpsListCoeffs d D c).coeff ij.2).coeff ij.1 = 0 at hzero
    rw [hcoeff] at hzero
    cases hf : (List.finRange (weightedExpsList d D).length).find?
        (fun k => decide ((weightedExpsList d D).get k = (ij.1, ij.2))) with
    | none =>
        have hn := List.find?_eq_none.mp hf idx (List.mem_finRange idx)
        simp [ij] at hn
    | some idx0 =>
        have h0 : (weightedExpsList d D).get idx0 = ij :=
          of_decide_eq_true (by simpa using List.find?_some hf)
        have heq : idx0 = idx := hget_inj h0
        rw [hf, heq] at hzero
        exact hzero
  · -- Weighted degree ≤ D
    intro j i hne
    change ((polyOfExpsListCoeffs d D c).coeff j).coeff i ≠ 0 at hne
    rw [hcoeff] at hne
    cases hf : (List.finRange (weightedExpsList d D).length).find?
        (fun idx => decide ((weightedExpsList d D).get idx = (i, j))) with
    | none => rw [hf] at hne; exact absurd rfl hne
    | some idx0 =>
        have h0 : (weightedExpsList d D).get idx0 = (i, j) :=
          of_decide_eq_true (by simpa using List.find?_some hf)
        have hmem : (i, j) ∈ weightedExpsList d D := h0 ▸ List.get_mem (weightedExpsList d D) idx0
        rw [mem_weightedExpsList] at hmem
        exact (Finset.mem_filter.mp hmem).2
  · -- Vanishing at every `(t, vals ⟨t.val, _⟩)`
    intro t
    change bivariateEval (polyOfExpsListCoeffs d D c) t (vals ⟨t.val, t.val_lt⟩) = 0
    dsimp only [polyOfExpsListCoeffs]
    rw [bivariateEval_sum]
    have hker := gaussJordanKernel_mulVec_eq_zero (sudanLineMatrix d D vals) hlt ⟨t.val, t.val_lt⟩
    calc ∑ idx : Fin (weightedExpsList d D).length,
          bivariateEval (Polynomial.monomial ((weightedExpsList d D).get idx).2
            (Polynomial.monomial ((weightedExpsList d D).get idx).1 (c idx)))
            t (vals ⟨t.val, t.val_lt⟩)
        = ∑ idx : Fin (weightedExpsList d D).length,
            sudanLineMatrix d D vals ⟨t.val, t.val_lt⟩ idx * c idx := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [bivariateEval_monomial]
          dsimp only [sudanLineMatrix]
          have hcast : ((t.val : ℕ) : ZMod p) = t := ZMod.natCast_zmod_val t
          rw [hcast]; ring
      _ = 0 := hker

/-- Constructive straight-line Hensel line decoder over `ZMod p`: given line values `vals`,
parameter `s`, and advice `a`, interpolates `Q = sudanLinePoly d D hlt vals`, selects the
minimal `e ∈ {1, ..., D / d}` with `bivariateEval (iterDerivY e Q) s a ≠ 0`, and evaluates
`henselEvalZero (iterDerivY (e - 1) Q) s a d`. -/
noncomputable def stv01HenselFromVals {p : ℕ} [Fact p.Prime] (d D : ℕ)
    (hlt : p < (weightedExpsList d D).length) (vals : Fin p → ZMod p) (s a : ZMod p) : ZMod p :=
  let Q := sudanLinePoly d D hlt vals
  let L := D / d
  match findFirstFin (fun k : Fin L =>
      decide (bivariateEval (iterDerivY (k.val + 1) Q) s a ≠ 0)) with
  | some k => henselEvalZero (iterDerivY k.val Q) s a d
  | none => 0

/-- Constructive STV01 local line decoder `stv01HenselLineDecode` evaluating `r` along the line
`L_{x, s⁻¹ • (x₀ - x)}` and invoking `stv01HenselFromVals`. -/
noncomputable def stv01HenselLineDecode {p m : ℕ} [Fact p.Prime] (d D : ℕ)
    (hlt : p < (weightedExpsList d D).length) (r : (Fin m → ZMod p) → ZMod p)
    (x x₀ : Fin m → ZMod p) (s a : ZMod p) : ZMod p :=
  let y : Fin m → ZMod p := fun i => s⁻¹ * (x₀ i - x i)
  let vals : Fin p → ZMod p := fun idx => r (affineLine x y (idx.val : ZMod p))
  stv01HenselFromVals d D hlt vals s a

/-- Exact correctness criterion for `stv01HenselFromVals` on a fixed line `(x, y)`:
if `g.natDegree ≤ d`, `D < rsAgreeCount`, `D / d < p`, and `e` is the minimal positive derivative
order where `(iterDerivY e Q).eval g ≠ 0`, then `stv01HenselFromVals` returns `g.eval 0` at every
`s` where `((iterDerivY e Q).eval g).eval s ≠ 0`. -/
theorem stv01HenselFromVals_eq_eval_zero {p : ℕ} [Fact p.Prime] {d D : ℕ}
    (hd : 1 ≤ d) (hlt : p < (weightedExpsList d D).length) (hLp : D / d < p)
    {vals : Fin p → ZMod p} {g : Polynomial (ZMod p)} (hg_deg : g.natDegree ≤ d)
    (hagree : D < rsAgreeCount Finset.univ (fun t : ZMod p => vals ⟨t.val, t.val_lt⟩) g) :
    ∃ badS : Finset (ZMod p), badS.card ≤ D ∧
      ∀ s : ZMod p, s ∉ badS → stv01HenselFromVals d D hlt vals s (g.eval s) = g.eval 0 := by
  set Q := sudanLinePoly d D hlt vals
  obtain ⟨hQne, hQdeg, hQvan⟩ := sudanLinePoly_spec hlt vals
  have hQroot : Q.eval g = 0 :=
    (sudan_root_divisibility (S := Finset.univ) (r := fun t : ZMod p => vals ⟨t.val, t.val_lt⟩)
      hQdeg (fun α _ => hQvan α) hg_deg hagree).1
  have hQnatDeg : Q.natDegree ≤ D / d := natDegree_le_div_of_hasWeightedDeg hQdeg hd
  have hchar : ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree → (k : ZMod p) ≠ 0 := by
    intro k hk1 hk2 h0
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
    have hltp : k < p := lt_of_le_of_lt hk2 (lt_of_le_of_lt hQnatDeg hLp)
    have : p ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨e, he1, he_le, he_zero, he_ne⟩ := iterDerivY_exists_simple_root hQne hQroot hchar
  set hPoly := (iterDerivY e Q).eval g
  have hhPoly_deg : hPoly.natDegree ≤ D :=
    natDegree_eval_le_of_hasWeightedDeg (hasWeightedDeg_iterDerivY hQdeg e) hg_deg
  set badS := (Finset.univ : Finset (ZMod p)).filter fun s => hPoly.eval s = 0
  refine ⟨badS, le_trans (card_filter_eval_eq_zero_le Finset.univ he_ne) hhPoly_deg, ?_⟩
  intro s hs
  have hs_ne : hPoly.eval s ≠ 0 := by
    intro h0; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h0⟩)
  have he_le_L : e ≤ D / d := le_trans he_le hQnatDeg
  have he_lt_L : e - 1 < D / d := by omega
  have hderiv_val : ∀ k : ℕ, bivariateEval (iterDerivY k Q) s (g.eval s) =
      ((iterDerivY k Q).eval g).eval s := fun k => (eval_eval_eq_bivariateEval _ g s).symm
  dsimp only [stv01HenselFromVals]
  set pred : Fin (D / d) → Bool := fun k =>
    decide (bivariateEval (iterDerivY (k.val + 1) Q) s (g.eval s) ≠ 0)
  have hpred_e : pred ⟨e - 1, he_lt_L⟩ = true := by
    dsimp only [pred]
    rw [Nat.sub_add_cancel he1, hderiv_val, decide_eq_true_eq]
    exact hs_ne
  cases hf : findFirstFin pred with
  | none =>
      have hfalse := findFirstFin_eq_none hf ⟨e - 1, he_lt_L⟩
      rw [hpred_e] at hfalse; cases hfalse
  | some k =>
      have hk_true : bivariateEval (iterDerivY (k.val + 1) Q) s (g.eval s) ≠ 0 :=
        of_decide_eq_true (findFirstFin_eq_some hf)
      have hk_ge : e - 1 ≤ k.val := by
        by_contra hlt_k
        have hlt_e : k.val + 1 < e := by omega
        rw [hderiv_val, he_zero (k.val + 1) hlt_e, Polynomial.eval_zero] at hk_true
        exact hk_true rfl
      have hk_le : k.val ≤ e - 1 := by
        by_contra hgt_k
        -- Since `⟨e - 1, he_lt_L⟩` precedes `k` in `List.finRange`, `findFirstFin` cannot return `k`.
        have hpred_lt : ∀ j : Fin (D / d), j.val < k.val → pred j = false := by
          intro j hj
          obtain ⟨_, l₁, l₂, hsplit, hnone⟩ := List.find?_eq_some_iff_append.mp hf
          set fr := List.finRange (D / d)
          set ls := l₁ ++ k :: l₂
          have hls_eq : fr = ls := hsplit
          have hj_mem : j ∈ l₁ := by
            have hj_lt_fr : j.val < fr.length := by simp [fr]
            have hk_lt_fr : k.val < fr.length := by simp [fr]
            have hj_get : fr[j.val]'hj_lt_fr = j := List.getElem_finRange _
            have hk_get : fr[k.val]'hk_lt_fr = k := List.getElem_finRange _
            have hlen_l1 : l₁.length = k.val := by
              have hnodup : fr.Nodup := List.nodup_finRange (D / d)
              have hlt1 : l₁.length < fr.length := by rw [hls_eq]; simp [ls]
              have hget1 : fr[l₁.length]'hlt1 = k := by
                have h2 : ls[l₁.length]'(by simp [ls]) = k := by simp [ls]
                simpa [hls_eq] using h2
              exact (List.Nodup.getElem_inj_iff hnodup).mp (hget1.trans hk_get.symm)
            have hj_lt_l1 : j.val < l₁.length := by omega
            have hj_eq : l₁[j.val]'hj_lt_l1 = j := by
              have h1 : ls[j.val]'(by simp [ls]; omega) = l₁[j.val]'hj_lt_l1 :=
                List.getElem_append_left hj_lt_l1
              have h2 : fr[j.val]'hj_lt_fr = ls[j.val]'(by simp [ls]; omega) := by
                simp only [hls_eq]
              exact h1.symm.trans (h2.symm.trans hj_get)
            exact hj_eq ▸ List.getElem_mem hj_lt_l1
          have hf_j := hnone j hj_mem
          cases hpj : pred j
          · rfl
          · simp [hpj] at hf_j
        have := hpred_lt ⟨e - 1, he_lt_L⟩ (by change e - 1 < k.val; omega)
        rw [hpred_e] at this; cases this
      have hk_eq : k.val = e - 1 := Nat.le_antisymm hk_le hk_ge
      dsimp only
      rw [hk_eq]
      have hroot_M : (iterDerivY (e - 1) Q).eval g = 0 := he_zero (e - 1) (by omega)
      have hderiv_M : bivariateEval (iterDerivY (e - 1) Q).derivative s (g.eval s) ≠ 0 := by
        rw [← iterDerivY_succ, Nat.sub_add_cancel he1, hderiv_val]
        exact hs_ne
      exact henselEvalZero_eq_eval_zero hroot_M hg_deg hderiv_M

/-- **STV01 Constructive Bad-Triples Bound (`stv01Hensel_bad_triples_le`):**
For any `m`-variate polynomial `p_poly` of total degree `≤ d` (`1 ≤ d`) agreeing with `r` on
at least a `1 / invEps` fraction of `(ZMod p)^m`, setting `D = Nat.sqrt (2 * d * p)`, whenever
`2 * invEps * (D + 1) ≤ p` and `D / d < p`, the number of triples `(x, x₀, s)` (`s ≠ 0`) where
`stv01HenselLineDecode d D hlt r x x₀ s (MvPolynomial.eval x₀ p_poly) ≠ MvPolynomial.eval x p_poly`
satisfies `p * |BadTriples| ≤ (4 * invEps * (p - 1) + p * D) * (p^m)^2`. -/
theorem stv01Hensel_bad_triples_le {p m d invEps : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d)
    (r : (Fin m → ZMod p) → ZMod p) (p_poly : MvPolynomial (Fin m) (ZMod p))
    (hp_deg : p_poly.totalDegree ≤ d)
    (hA_pos : 0 < (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hdens : p ^ m ≤ invEps * (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hD_thr : 2 * invEps * (Nat.sqrt (2 * d * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * d * p) / d < p) :
    let D := Nat.sqrt (2 * d * p)
    let hlt : p < (weightedExpsList d D).length := by
      rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
    p * (Finset.univ.filter fun xxs : (Fin m → ZMod p) × (Fin m → ZMod p) × { s : ZMod p // s ≠ 0 } =>
      stv01HenselLineDecode d D hlt r xxs.1 xxs.2.1 xxs.2.2.val (MvPolynomial.eval xxs.2.1 p_poly) ≠
        MvPolynomial.eval xxs.1 p_poly).card ≤
      (4 * invEps * (p - 1) + p * D) * (p ^ m) ^ 2 := by
  classical
  set D := Nat.sqrt (2 * d * p)
  have hlt : p < (weightedExpsList d D).length := by
    rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
  set A := Finset.univ.filter fun z : Fin m → ZMod p => r z = MvPolynomial.eval z p_poly
  let Tnz := { s : ZMod p // s ≠ 0 }
  have hp_card : Fintype.card (ZMod p) = p := ZMod.card p
  have hTnz_card : Fintype.card Tnz = p - 1 := by
    have h1 : Fintype.card Tnz = (Finset.univ.erase (0 : ZMod p)).card := by
      rw [Fintype.card_subtype]; congr 1; ext t; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hp_card]
  have hQm : Fintype.card ((Fin m → ZMod p) × (Fin m → ZMod p)) = (p ^ m) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi]; simp [hp_card, sq]
  -- Bijection `(x, x₀, s) ↔ (x, y, s)` with `x₀ = x + s • y`.
  let e : ((Fin m → ZMod p) × (Fin m → ZMod p) × Tnz) ≃
      ((Fin m → ZMod p) × (Fin m → ZMod p) × Tnz) :=
    { toFun := fun xys => (xys.1, affineLine xys.1 xys.2.1 xys.2.2.val, xys.2.2)
      invFun := fun xxs => (xxs.1, (fun i => xxs.2.2.val⁻¹ * (xxs.2.1 i - xxs.1 i)), xxs.2.2)
      left_inv := fun ⟨x, y, s⟩ => by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i; simp only [affineLine]
        have : x i + s.val * y i - x i = s.val * y i := by ring
        rw [this, ← mul_assoc, inv_mul_cancel₀ s.property, one_mul]
      right_inv := fun ⟨x, x₀, s⟩ => by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i; simp only [affineLine, ← mul_assoc, mul_inv_cancel₀ s.property, one_mul]; ring }
  set BadT := Finset.univ.filter fun xxs : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz =>
    stv01HenselLineDecode d D hlt r xxs.1 xxs.2.1 xxs.2.2.val (MvPolynomial.eval xxs.2.1 p_poly) ≠
      MvPolynomial.eval xxs.1 p_poly
  have hBadT_eq : BadT.card = ∑ xy : (Fin m → ZMod p) × (Fin m → ZMod p),
      (Finset.univ.filter fun s : Tnz =>
        stv01HenselFromVals d D hlt (fun idx => r (affineLine xy.1 xy.2 (idx.val : ZMod p)))
          s.val (MvPolynomial.eval (affineLine xy.1 xy.2 s.val) p_poly) ≠
          MvPolynomial.eval xy.1 p_poly).card := by
    have h1 : BadT.card = ∑ xys : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz,
        if e xys ∈ BadT then 1 else 0 := by
      calc BadT.card = ∑ xxs : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz,
            if xxs ∈ BadT then 1 else 0 := by simp [Finset.sum_ite_mem]
        _ = ∑ xys : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz,
            if e xys ∈ BadT then 1 else 0 := (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    rw [h1]
    have h2 : (∑ xys : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz, if e xys ∈ BadT then 1 else 0) =
        ∑ xy : (Fin m → ZMod p) × (Fin m → ZMod p), ∑ s : Tnz,
          if e (xy.1, xy.2, s) ∈ BadT then 1 else 0 := by
      let f3 : ((Fin m → ZMod p) × (Fin m → ZMod p)) × Tnz ≃
          (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz := Equiv.prodAssoc _ _ _
      rw [← Fintype.sum_equiv f3 (fun p => if e (f3 p) ∈ BadT then 1 else 0)
        (fun xys => if e xys ∈ BadT then 1 else 0) (fun _ => rfl)]
      exact Fintype.sum_prod_type _
    rw [h2]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hy_eq : (fun i => s.val⁻¹ * (affineLine xy.1 xy.2 s.val i - xy.1 i)) = xy.2 := by
      funext i; simp only [affineLine]
      have : xy.1 i + s.val * xy.2 i - xy.1 i = s.val * xy.2 i := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ s.property, one_mul]
    have hmem_iff : e (xy.1, xy.2, s) ∈ BadT ↔
        stv01HenselFromVals d D hlt (fun idx => r (affineLine xy.1 xy.2 (idx.val : ZMod p)))
          s.val (MvPolynomial.eval (affineLine xy.1 xy.2 s.val) p_poly) ≠
          MvPolynomial.eval xy.1 p_poly := by
      change (xy.1, affineLine xy.1 xy.2 s.val, s) ∈ Finset.univ.filter _ ↔ _
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, stv01HenselLineDecode, hy_eq]
    simp only [hmem_iff]
  -- Split `(x, y)` into `LowHit` (`2 * invEps * lineHitCount A x y < p`) and `GoodLine`.
  set LowHit := Finset.univ.filter fun xy : (Fin m → ZMod p) × (Fin m → ZMod p) =>
    2 * invEps * lineHitCount A xy.1 xy.2 < p
  have hcheb : LowHit.card * p ≤ 4 * invEps * (p ^ m) ^ 2 := by
    have h := line_chebyshev_eps_bound (F := ZMod p) A hA_pos (by simpa [hp_card] using hdens)
    simpa [hp_card, LowHit] using h
  have hper_xy : ∀ xy : (Fin m → ZMod p) × (Fin m → ZMod p),
      (Finset.univ.filter fun s : Tnz =>
        stv01HenselFromVals d D hlt (fun idx => r (affineLine xy.1 xy.2 (idx.val : ZMod p)))
          s.val (MvPolynomial.eval (affineLine xy.1 xy.2 s.val) p_poly) ≠
          MvPolynomial.eval xy.1 p_poly).card ≤
      if xy ∈ LowHit then p - 1 else D := by
    intro xy
    by_cases hlow : xy ∈ LowHit
    · simp only [hlow, ↓reduceIte, ← hTnz_card]; exact Finset.card_le_univ _
    · simp only [hlow, ↓reduceIte]
      have hge : p ≤ 2 * invEps * lineHitCount A xy.1 xy.2 := by
        simp only [LowHit, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hlow
        exact hlow
      have hD_lt_hit : D < lineHitCount A xy.1 xy.2 := by
        have hpos_ie : 0 < 2 * invEps := by
          have hp_pow : 0 < p ^ m := Nat.pow_pos (Fact.out : Nat.Prime p).pos
          have hie_ne : invEps ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hdens; omega
          omega
        have : 2 * invEps * (D + 1) ≤ 2 * invEps * lineHitCount A xy.1 xy.2 :=
          le_trans hD_thr hge
        have : D + 1 ≤ lineHitCount A xy.1 xy.2 := Nat.le_of_mul_le_mul_left this hpos_ie
        omega
      set g := lineRestrict p_poly xy.1 xy.2
      have hg_deg : g.natDegree ≤ d := le_trans (natDegree_lineRestrict_le p_poly xy.1 xy.2) hp_deg
      have hagree : D < rsAgreeCount Finset.univ
          (fun t : ZMod p =>
            (fun idx : Fin p => r (affineLine xy.1 xy.2 (idx.val : ZMod p))) ⟨t.val, t.val_lt⟩) g := by
        have heq_set : rsAgreeSet Finset.univ
            (fun t : ZMod p =>
              (fun idx : Fin p => r (affineLine xy.1 xy.2 (idx.val : ZMod p))) ⟨t.val, t.val_lt⟩) g =
            Finset.univ.filter fun t : ZMod p => affineLine xy.1 xy.2 t ∈ A := by
          ext t
          simp only [mem_rsAgreeSet, Finset.mem_univ, true_and, Finset.mem_filter, A,
            ZMod.natCast_zmod_val, g, eval_lineRestrict, eq_comm]
        rw [rsAgreeCount, heq_set]
        exact hD_lt_hit
      obtain ⟨badS, hbadS_card, hbadS_ok⟩ :=
        stv01HenselFromVals_eq_eval_zero (vals := fun idx : Fin p => r (affineLine xy.1 xy.2 (idx.val : ZMod p)))
          hd hlt hLp hg_deg hagree
      have hsub : (Finset.univ.filter fun s : Tnz =>
            stv01HenselFromVals d D hlt (fun idx => r (affineLine xy.1 xy.2 (idx.val : ZMod p)))
              s.val (MvPolynomial.eval (affineLine xy.1 xy.2 s.val) p_poly) ≠
              MvPolynomial.eval xy.1 p_poly).image Subtype.val ⊆ badS := by
        intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨⟨s, hs_ne⟩, hs_f, rfl⟩ := hs
        rw [Finset.mem_filter] at hs_f
        by_contra hnot
        have hok := hbadS_ok s hnot
        have hg_s : g.eval s = MvPolynomial.eval (affineLine xy.1 xy.2 s) p_poly :=
          eval_lineRestrict p_poly xy.1 xy.2 s
        have hg_0 : g.eval 0 = MvPolynomial.eval xy.1 p_poly := by
          rw [eval_lineRestrict, affineLine_zero]
        rw [hg_s, hg_0] at hok
        exact hs_f.2 hok
      calc _ = ((Finset.univ.filter fun s : Tnz =>
              stv01HenselFromVals d D hlt (fun idx => r (affineLine xy.1 xy.2 (idx.val : ZMod p)))
                s.val (MvPolynomial.eval (affineLine xy.1 xy.2 s.val) p_poly) ≠
                MvPolynomial.eval xy.1 p_poly).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ badS.card := Finset.card_le_card hsub
        _ ≤ D := hbadS_card
  have hsum_le : BadT.card ≤ LowHit.card * (p - 1) + (p ^ m) ^ 2 * D := by
    rw [hBadT_eq]
    calc _ ≤ ∑ xy : (Fin m → ZMod p) × (Fin m → ZMod p), if xy ∈ LowHit then p - 1 else D :=
          Finset.sum_le_sum fun xy _ => hper_xy xy
      _ ≤ ∑ xy : (Fin m → ZMod p) × (Fin m → ZMod p), ((if xy ∈ LowHit then p - 1 else 0) + D) := by
          refine Finset.sum_le_sum fun xy _ => by split_ifs <;> omega
      _ = LowHit.card * (p - 1) + (p ^ m) ^ 2 * D := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, hQm, smul_eq_mul, smul_eq_mul]
  calc p * BadT.card
      ≤ p * (LowHit.card * (p - 1) + (p ^ m) ^ 2 * D) := Nat.mul_le_mul_left p hsum_le
    _ = (LowHit.card * p) * (p - 1) + p * D * (p ^ m) ^ 2 := by ring
    _ ≤ (4 * invEps * (p ^ m) ^ 2) * (p - 1) + p * D * (p ^ m) ^ 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (p - 1) hcheb) _
    _ = (4 * invEps * (p - 1) + p * D) * (p ^ m) ^ 2 := by ring

/-- **STV01 Advice Existence Lemma (`stv01Hensel_exists_good_advice`):**
Under explicit finite-field parameter thresholds (`8 * (d + 1) * (4 * invEps * (p - 1) + p * D) ≤
p * (p - 1)`), pigeonhole over `(x₀, s)` yields a single advice pair `(x₀, s)` (`s ≠ 0`) with
`a = MvPolynomial.eval x₀ p_poly` such that `x ↦ stv01HenselLineDecode d D hlt r x x₀ s a`
disagrees with `p_poly` on at most `1 / (8 * (d + 1))` of `(ZMod p)^m`. -/
theorem stv01Hensel_exists_good_advice {p m d invEps : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d)
    (r : (Fin m → ZMod p) → ZMod p) (p_poly : MvPolynomial (Fin m) (ZMod p))
    (hp_deg : p_poly.totalDegree ≤ d)
    (hA_pos : 0 < (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hdens : p ^ m ≤ invEps * (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hD_thr : 2 * invEps * (Nat.sqrt (2 * d * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * d * p) / d < p)
    (hfield : 8 * (d + 1) * (4 * invEps * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1)) :
    let D := Nat.sqrt (2 * d * p)
    let hlt : p < (weightedExpsList d D).length := by
      rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
    ∃ (x₀ : Fin m → ZMod p) (s : ZMod p), s ≠ 0 ∧
      8 * (d + 1) * (Finset.univ.filter fun x : Fin m → ZMod p =>
        stv01HenselLineDecode d D hlt r x x₀ s (MvPolynomial.eval x₀ p_poly) ≠
          MvPolynomial.eval x p_poly).card ≤ p ^ m := by
  classical
  set D := Nat.sqrt (2 * d * p)
  have hlt : p < (weightedExpsList d D).length := by
    rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
  let Tnz := { s : ZMod p // s ≠ 0 }
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_card : Fintype.card (ZMod p) = p := ZMod.card p
  have hTnz_card : Fintype.card Tnz = p - 1 := by
    have h1 : Fintype.card Tnz = (Finset.univ.erase (0 : ZMod p)).card := by
      rw [Fintype.card_subtype]; congr 1; ext t; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hp_card]
  have hbad := stv01Hensel_bad_triples_le hd r p_poly hp_deg hA_pos hdens hD_thr hLp
  let errCount : (Fin m → ZMod p) × Tnz → ℕ := fun adv =>
    (Finset.univ.filter fun x : Fin m → ZMod p =>
      stv01HenselLineDecode d D hlt r x adv.1 adv.2.val (MvPolynomial.eval adv.1 p_poly) ≠
        MvPolynomial.eval x p_poly).card
  have hsum_err : ∑ adv : (Fin m → ZMod p) × Tnz, errCount adv =
      (Finset.univ.filter fun xxs : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz =>
        stv01HenselLineDecode d D hlt r xxs.1 xxs.2.1 xxs.2.2.val (MvPolynomial.eval xxs.2.1 p_poly) ≠
          MvPolynomial.eval xxs.1 p_poly).card := by
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type (f := fun xxs : (Fin m → ZMod p) × ((Fin m → ZMod p) × Tnz) =>
      if stv01HenselLineDecode d D hlt r xxs.1 xxs.2.1 xxs.2.2.val (MvPolynomial.eval xxs.2.1 p_poly) ≠
          MvPolynomial.eval xxs.1 p_poly then (1 : ℕ) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun adv _ => ?_
    dsimp only [errCount]
    rw [Finset.card_filter]
  -- By contradiction: if every `(x₀, s)` had `p ^ m < 8 * (d + 1) * errCount (x₀, s)`,
  -- summing over all `p ^ m * (p - 1)` pairs would contradict `hbad` and `hfield`.
  dsimp only
  by_contra hnone
  push Not at hnone
  have hall : ∀ adv : (Fin m → ZMod p) × Tnz, p ^ m + 1 ≤ 8 * (d + 1) * errCount adv := by
    intro ⟨x₀, ⟨s, hs⟩⟩
    exact hnone x₀ s hs
  have hcard_adv : Fintype.card ((Fin m → ZMod p) × Tnz) = p ^ m * (p - 1) := by
    rw [Fintype.card_prod, Fintype.card_pi]; simp [hp_card, hTnz_card]
  have hcard_adv_pos : 0 < p ^ m * (p - 1) :=
    Nat.mul_pos (Nat.pow_pos hp_pos) (by omega)
  have hsum_lb : p ^ m * (p - 1) * (p ^ m + 1) ≤
      8 * (d + 1) * ∑ adv : (Fin m → ZMod p) × Tnz, errCount adv := by
    calc p ^ m * (p - 1) * (p ^ m + 1)
        = ∑ _adv : (Fin m → ZMod p) × Tnz, (p ^ m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_adv, smul_eq_mul]
      _ ≤ ∑ adv : (Fin m → ZMod p) × Tnz, 8 * (d + 1) * errCount adv :=
          Finset.sum_le_sum fun adv _ => hall adv
      _ = 8 * (d + 1) * ∑ adv : (Fin m → ZMod p) × Tnz, errCount adv := by
          rw [Finset.mul_sum]
  rw [hsum_err] at hsum_lb
  have hstrict : p * (p ^ m * (p - 1) * p ^ m) < p * (p ^ m * (p - 1) * (p ^ m + 1)) := by
    refine Nat.mul_lt_mul_of_pos_left ?_ hp_pos
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hcard_adv_pos
  have hub : p * (8 * (d + 1) * (Finset.univ.filter fun xxs : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz =>
      stv01HenselLineDecode d D hlt r xxs.1 xxs.2.1 xxs.2.2.val (MvPolynomial.eval xxs.2.1 p_poly) ≠
        MvPolynomial.eval xxs.1 p_poly).card) ≤
      p * (p ^ m * (p - 1) * p ^ m) := by
    calc _ = 8 * (d + 1) * (p * (Finset.univ.filter fun xxs : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz =>
              stv01HenselLineDecode d D hlt r xxs.1 xxs.2.1 xxs.2.2.val (MvPolynomial.eval xxs.2.1 p_poly) ≠
                MvPolynomial.eval xxs.1 p_poly).card) := by ring
      _ ≤ 8 * (d + 1) * ((4 * invEps * (p - 1) + p * D) * (p ^ m) ^ 2) :=
          Nat.mul_le_mul_left _ hbad
      _ = (8 * (d + 1) * (4 * invEps * (p - 1) + p * D)) * (p ^ m) ^ 2 := by ring
      _ ≤ (p * (p - 1)) * (p ^ m) ^ 2 := Nat.mul_le_mul_right _ hfield
      _ = p * (p ^ m * (p - 1) * p ^ m) := by ring
  have hlb' : p * (p ^ m * (p - 1) * (p ^ m + 1)) ≤
      p * (8 * (d + 1) * (Finset.univ.filter fun xxs : (Fin m → ZMod p) × (Fin m → ZMod p) × Tnz =>
        stv01HenselLineDecode d D hlt r xxs.1 xxs.2.1 xxs.2.2.val (MvPolynomial.eval xxs.2.1 p_poly) ≠
          MvPolynomial.eval xxs.1 p_poly).card) :=
    Nat.mul_le_mul_left p hsum_lb
  omega

end STV01AdviceDisambiguation

/-! ## Section 4: Reed–Muller Line Self-Correction and Full STV01 Local Reconstruction -/

section STV01LocalReconstruction

/-- Interpolation node `s + 1 ∈ ZMod p` for degree-`d` Reed–Muller line self-correction. -/
def rmNode (p d : ℕ) (s : Fin (d + 1)) : ZMod p := ((s.val + 1 : ℕ) : ZMod p)

/-- Explicit Lagrange interpolation weight at `0` for `rmNode p d`. -/
noncomputable def rmLagrangeWeight (p d : ℕ) [Fact p.Prime] (s : Fin (d + 1)) : ZMod p :=
  (Lagrange.basis Finset.univ (rmNode p d) s).eval 0

/-- Single-line Reed–Muller self-corrector for degree `≤ d` over `ZMod p`. -/
noncomputable def rmLineCorrect {p m d : ℕ} [Fact p.Prime]
    (g : (Fin m → ZMod p) → ZMod p) (x y : Fin m → ZMod p) : ZMod p :=
  ∑ s : Fin (d + 1), g (affineLine x y (rmNode p d s)) * rmLagrangeWeight p d s

/-- When `g` agrees with `p_poly` (`totalDegree ≤ d`) at all `d + 1` nodes `x + (s + 1) • y`,
`rmLineCorrect g x y = MvPolynomial.eval x p_poly`. -/
theorem rmLineCorrect_of_agree {p m d : ℕ} [Fact p.Prime] (hp : d + 1 < p)
    (p_poly : MvPolynomial (Fin m) (ZMod p)) (hp_deg : p_poly.totalDegree ≤ d)
    (g : (Fin m → ZMod p) → ZMod p) (x y : Fin m → ZMod p)
    (hagree : ∀ s : Fin (d + 1),
      g (affineLine x y (rmNode p d s)) = MvPolynomial.eval (affineLine x y (rmNode p d s)) p_poly) :
    rmLineCorrect (d := d) g x y = MvPolynomial.eval x p_poly := by
  have hinj : Function.Injective (rmNode p d) := by
    intro s₁ s₂ h
    dsimp only [rmNode] at h
    have hmod := (ZMod.natCast_eq_natCast_iff' (s₁.val + 1) (s₂.val + 1) p).mp h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact Fin.ext (by omega)
  have hlp_deg : (lineRestrict p_poly x y).degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (Nat.cast_lt.mpr (Nat.lt_succ_of_le (le_trans (natDegree_lineRestrict_le p_poly x y) hp_deg)))
  have hinterp := Lagrange.eq_interpolate_of_eval_eq
    (fun s => g (affineLine x y (rmNode p d s))) hinj.injOn hlp_deg
    (fun s _ => by rw [eval_lineRestrict, hagree s])
  have hev0 := congrArg (Polynomial.eval (0 : ZMod p)) hinterp
  rw [eval_lineRestrict, affineLine_zero] at hev0
  rw [hev0, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  dsimp only [rmLineCorrect, rmLagrangeWeight]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]

/-- For every fixed `x`, the number of directions `y` where `rmLineCorrect g x y ≠ p_poly x`
is at most `(d + 1)` times the number of points where `g` disagrees with `p_poly`. -/
theorem card_rmLineCorrect_fail_le {p m d : ℕ} [Fact p.Prime] (hp : d + 1 < p)
    (p_poly : MvPolynomial (Fin m) (ZMod p)) (hp_deg : p_poly.totalDegree ≤ d)
    (g : (Fin m → ZMod p) → ZMod p) (x : Fin m → ZMod p) :
    (Finset.univ.filter fun y : Fin m → ZMod p =>
      rmLineCorrect (d := d) g x y ≠ MvPolynomial.eval x p_poly).card ≤
      (d + 1) * (Finset.univ.filter fun z : Fin m → ZMod p =>
        g z ≠ MvPolynomial.eval z p_poly).card := by
  set Dset := Finset.univ.filter fun z : Fin m → ZMod p => g z ≠ MvPolynomial.eval z p_poly
  have hsub : (Finset.univ.filter fun y : Fin m → ZMod p =>
        rmLineCorrect (d := d) g x y ≠ MvPolynomial.eval x p_poly) ⊆
      (Finset.univ : Finset (Fin (d + 1))).biUnion fun s =>
        Finset.univ.filter fun y : Fin m → ZMod p => affineLine x y (rmNode p d s) ∈ Dset := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, not_exists,
      Dset, not_not] at hnot
    exact hy.2 (rmLineCorrect_of_agree hp p_poly hp_deg g x y hnot)
  have hshift : ∀ s : Fin (d + 1),
      (Finset.univ.filter fun y : Fin m → ZMod p => affineLine x y (rmNode p d s) ∈ Dset).card =
        Dset.card := by
    intro s
    have hne : rmNode p d s ≠ 0 := by
      dsimp only [rmNode]
      intro h0
      have hdvd : p ∣ s.val + 1 := (ZMod.natCast_eq_zero_iff (s.val + 1) p).mp h0
      have : p ≤ s.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      omega
    let e : (Fin m → ZMod p) ≃ (Fin m → ZMod p) :=
      { toFun := fun y => affineLine x y (rmNode p d s)
        invFun := fun z => fun i => (rmNode p d s)⁻¹ * (z i - x i)
        left_inv := fun y => by
          funext i; simp only [affineLine]
          have : x i + rmNode p d s * y i - x i = rmNode p d s * y i := by ring
          rw [this, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        right_inv := fun z => by
          funext i; simp only [affineLine, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]; ring }
    calc (Finset.univ.filter fun y : Fin m → ZMod p => affineLine x y (rmNode p d s) ∈ Dset).card
        = ∑ y : Fin m → ZMod p, if e y ∈ Dset then 1 else 0 := by
          rw [Finset.card_filter]; rfl
      _ = ∑ z : Fin m → ZMod p, if z ∈ Dset then 1 else 0 := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = Dset.card := by simp [Finset.sum_ite_mem]
  calc _ ≤ ((Finset.univ : Finset (Fin (d + 1))).biUnion fun s =>
            Finset.univ.filter fun y : Fin m → ZMod p => affineLine x y (rmNode p d s) ∈ Dset).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ s : Fin (d + 1),
          (Finset.univ.filter fun y : Fin m → ZMod p => affineLine x y (rmNode p d s) ∈ Dset).card :=
        Finset.card_biUnion_le
    _ = ∑ _s : Fin (d + 1), Dset.card := Finset.sum_congr rfl fun s _ => hshift s
    _ = (d + 1) * Dset.card := by simp

/-- Majority vote over `k` field values `vs : Fin k → ZMod p`, returning the value with strict
majority (`k < 2 * count`), or `0` if none exists. -/
def majorityZMod {p k : ℕ} (vs : Fin k → ZMod p) : ZMod p :=
  match findFirstFin (fun i : Fin k =>
      decide (k < 2 * (Finset.univ.filter fun j : Fin k => vs j = vs i).card)) with
  | some i => vs i
  | none => 0

/-- If strictly more than `k / 2` entries of `vs` equal `v`, then `majorityZMod vs = v`. -/
theorem majorityZMod_eq_of_strict_maj {p k : ℕ} {vs : Fin k → ZMod p} {v : ZMod p}
    (hmaj : k < 2 * (Finset.univ.filter fun j : Fin k => vs j = v).card) :
    majorityZMod vs = v := by
  dsimp only [majorityZMod]
  have hex : ∃ i₀ : Fin k, vs i₀ = v := by
    have hpos : 0 < (Finset.univ.filter fun j : Fin k => vs j = v).card := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    exact ⟨i₀, (Finset.mem_filter.mp hi₀).2⟩
  obtain ⟨i₀, hi₀⟩ := hex
  cases hf : findFirstFin (fun i : Fin k =>
      decide (k < 2 * (Finset.univ.filter fun j : Fin k => vs j = vs i).card)) with
  | none =>
      have hfalse := findFirstFin_eq_none hf i₀
      rw [hi₀] at hfalse
      have htrue : decide (k < 2 * (Finset.univ.filter fun j : Fin k => vs j = v).card) = true :=
        decide_eq_true hmaj
      rw [htrue] at hfalse; cases hfalse
  | some i =>
      have hi_maj : k < 2 * (Finset.univ.filter fun j : Fin k => vs j = vs i).card :=
        of_decide_eq_true (findFirstFin_eq_some hf)
      by_contra hne
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin k => vs j = vs i)
          (Finset.univ.filter fun j : Fin k => vs j = v) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      have hsum : (Finset.univ.filter fun j : Fin k => vs j = vs i).card +
          (Finset.univ.filter fun j : Fin k => vs j = v).card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      omega

/-- Full STV01 majority-amplified local decoder using single-point advice `(x₀, s, a)` and
`k` random self-correction directions `ys : Fin k → Fin m → ZMod p`. -/
noncomputable def stv01LocalDecoder {p m d D k : ℕ} [Fact p.Prime]
    (hlt : p < (weightedExpsList d D).length)
    (r : (Fin m → ZMod p) → ZMod p)
    (x₀ : Fin m → ZMod p) (s a : ZMod p)
    (ys : Fin k → Fin m → ZMod p) (x : Fin m → ZMod p) : ZMod p :=
  let g : (Fin m → ZMod p) → ZMod p := fun z => stv01HenselLineDecode d D hlt r z x₀ s a
  majorityZMod fun i : Fin k => rmLineCorrect (d := d) g x (ys i)

/-- Congruence lemma for `stv01HenselLineDecode`: depends on `r` only along the queried line. -/
theorem stv01HenselLineDecode_congr {p m d D : ℕ} [Fact p.Prime]
    (hlt : p < (weightedExpsList d D).length)
    {r r' : (Fin m → ZMod p) → ZMod p}
    (z x₀ : Fin m → ZMod p) (s a : ZMod p)
    (heq : ∀ idx : Fin p,
      r (affineLine z (fun j => s⁻¹ * (x₀ j - z j)) (idx.val : ZMod p)) =
      r' (affineLine z (fun j => s⁻¹ * (x₀ j - z j)) (idx.val : ZMod p))) :
    stv01HenselLineDecode d D hlt r z x₀ s a = stv01HenselLineDecode d D hlt r' z x₀ s a := by
  unfold stv01HenselLineDecode
  have hfun : (fun idx : Fin p => r (affineLine z (fun j => s⁻¹ * (x₀ j - z j)) (idx.val : ZMod p))) =
      (fun idx : Fin p => r' (affineLine z (fun j => s⁻¹ * (x₀ j - z j)) (idx.val : ZMod p))) :=
    funext heq
  exact congrArg (fun v => stv01HenselFromVals d D hlt v s a) hfun

/-- **Query-locality bound (`stv01LocalDecoder_congr`):**
`stv01LocalDecoder` depends on the oracle `r` ONLY at the `k * (d + 1) * p` points along the
`k * (d + 1)` lines connecting `x + (u + 1) • ys i` to `x₀`. -/
theorem stv01LocalDecoder_congr {p m d D k : ℕ} [Fact p.Prime]
    (hlt : p < (weightedExpsList d D).length)
    {r r' : (Fin m → ZMod p) → ZMod p}
    (x₀ : Fin m → ZMod p) (s a : ZMod p)
    (ys : Fin k → Fin m → ZMod p) (x : Fin m → ZMod p)
    (heq : ∀ (i : Fin k) (u : Fin (d + 1)) (idx : Fin p),
      let z := affineLine x (ys i) (rmNode p d u)
      let dir := fun j => s⁻¹ * (x₀ j - z j)
      r (affineLine z dir (idx.val : ZMod p)) = r' (affineLine z dir (idx.val : ZMod p))) :
    stv01LocalDecoder hlt r x₀ s a ys x = stv01LocalDecoder hlt r' x₀ s a ys x := by
  unfold stv01LocalDecoder
  refine congrArg majorityZMod (funext fun i => ?_)
  unfold rmLineCorrect
  refine Finset.sum_congr rfl fun u _ => ?_
  exact congrArg (· * rmLagrangeWeight p d u)
    (stv01HenselLineDecode_congr hlt (affineLine x (ys i) (rmNode p d u)) x₀ s a (heq i u))

/-- **STV01 Local List Reconstruction with `O(m log p)` Advice (`stv01_local_list_decode_whp`):**
For every degree-`≤ d` multivariate polynomial `p_poly` agreeing with `r` on at least `1 / invEps`
of `(ZMod p)^m`, there exists single-point advice `(x₀, s, a = p_poly(x₀))` (`(m + 2) * ⌈log₂ p⌉`
bits) such that for **EVERY** query point `x ∈ (ZMod p)^m`, `2 * (t + 1)`-line majority
self-correction fails on strictly fewer than `2 ^ (-t)` of direction tuples `ys`
(`2 ^ t * |BadTuples(x)| < (p ^ m) ^ (2 * (t + 1))`), using `2 * (t + 1) * (d + 1) * p` queries. -/
theorem stv01_local_list_decode_whp {p m d invEps : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hp_deg_lt : d + 1 < p)
    (r : (Fin m → ZMod p) → ZMod p) (p_poly : MvPolynomial (Fin m) (ZMod p))
    (hp_deg : p_poly.totalDegree ≤ d)
    (hA_pos : 0 < (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hdens : p ^ m ≤ invEps * (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hD_thr : 2 * invEps * (Nat.sqrt (2 * d * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * d * p) / d < p)
    (hfield : 8 * (d + 1) * (4 * invEps * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1)) :
    let D := Nat.sqrt (2 * d * p)
    let hlt : p < (weightedExpsList d D).length := by
      rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
    ∃ (x₀ : Fin m → ZMod p) (s : ZMod p), s ≠ 0 ∧
      ∀ (t : ℕ) (x : Fin m → ZMod p),
        2 ^ t * (Finset.univ.filter fun ys : Fin (2 * (t + 1)) → Fin m → ZMod p =>
          stv01LocalDecoder hlt r x₀ s (MvPolynomial.eval x₀ p_poly) ys x ≠
            MvPolynomial.eval x p_poly).card < (p ^ m) ^ (2 * (t + 1)) := by
  classical
  set D := Nat.sqrt (2 * d * p)
  have hlt : p < (weightedExpsList d D).length := by
    rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
  obtain ⟨x₀, s, hs_ne, hgood⟩ :=
    stv01Hensel_exists_good_advice hd r p_poly hp_deg hA_pos hdens hD_thr hLp hfield
  refine ⟨x₀, s, hs_ne, ?_⟩
  intro t x
  set g : (Fin m → ZMod p) → ZMod p :=
    fun z => stv01HenselLineDecode d D hlt r z x₀ s (MvPolynomial.eval x₀ p_poly)
  set B := Finset.univ.filter fun y : Fin m → ZMod p =>
    rmLineCorrect (d := d) g x y ≠ MvPolynomial.eval x p_poly
  have hB_le : 8 * B.card ≤ p ^ m := by
    calc 8 * B.card
        ≤ 8 * ((d + 1) * (Finset.univ.filter fun z : Fin m → ZMod p =>
            g z ≠ MvPolynomial.eval z p_poly).card) :=
          Nat.mul_le_mul_left 8 (card_rmLineCorrect_fail_le hp_deg_lt p_poly hp_deg g x)
      _ = 8 * (d + 1) * (Finset.univ.filter fun z : Fin m → ZMod p =>
            g z ≠ MvPolynomial.eval z p_poly).card := by ring
      _ ≤ p ^ m := hgood
  have hsub : (Finset.univ.filter fun ys : Fin (2 * (t + 1)) → Fin m → ZMod p =>
        stv01LocalDecoder hlt r x₀ s (MvPolynomial.eval x₀ p_poly) ys x ≠
          MvPolynomial.eval x p_poly) ⊆
      (Finset.univ.filter fun ys : Fin (2 * (t + 1)) → Fin m → ZMod p =>
        t + 1 ≤ (Finset.univ.filter fun i => ys i ∈ B).card) := by
    intro ys hys
    rw [Finset.mem_filter] at hys ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt_bad
    have hgood_maj : 2 * (t + 1) <
        2 * (Finset.univ.filter fun i : Fin (2 * (t + 1)) =>
          rmLineCorrect (d := d) g x (ys i) = MvPolynomial.eval x p_poly).card := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * (t + 1))))) (fun i => ys i ∈ B)
      have hcompl : (Finset.univ.filter fun i : Fin (2 * (t + 1)) => ¬ ys i ∈ B) =
          (Finset.univ.filter fun i : Fin (2 * (t + 1)) =>
            rmLineCorrect (d := d) g x (ys i) = MvPolynomial.eval x p_poly) := by
        ext i; simp [B]
      rw [hcompl, Finset.card_univ, Fintype.card_fin] at hsplit
      omega
    exact hys.2 (majorityZMod_eq_of_strict_maj hgood_maj)
  have hcard_Y : Fintype.card (Fin m → ZMod p) = p ^ m := by
    rw [Fintype.card_pi]; simp [ZMod.card]
  have hmany := PNP.BFNWLowDegreeExtensionCore.card_tuples_many_bad B (2 * (t + 1)) (t + 1)
  rw [hcard_Y, show 2 * (t + 1) - (t + 1) = t + 1 by omega] at hmany
  have harith := PNP.BFNWLowDegreeExtensionCore.union_bound_arith t B.card (p ^ m) hB_le
    (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
  have hchoose : (2 * (t + 1)).choose (t + 1) ≤ 4 ^ (t + 1) := by
    calc (2 * (t + 1)).choose (t + 1) ≤ 2 ^ (2 * (t + 1)) := Nat.choose_le_two_pow _ _
      _ = (2 ^ 2) ^ (t + 1) := pow_mul 2 2 (t + 1)
      _ = 4 ^ (t + 1) := rfl
  calc 2 ^ t * (Finset.univ.filter fun ys : Fin (2 * (t + 1)) → Fin m → ZMod p =>
          stv01LocalDecoder hlt r x₀ s (MvPolynomial.eval x₀ p_poly) ys x ≠
            MvPolynomial.eval x p_poly).card
      ≤ 2 ^ t * (Finset.univ.filter fun ys : Fin (2 * (t + 1)) → Fin m → ZMod p =>
          t + 1 ≤ (Finset.univ.filter fun i => ys i ∈ B).card).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ 2 ^ t * ((2 * (t + 1)).choose (t + 1) * B.card ^ (t + 1) * (p ^ m) ^ (t + 1)) :=
        Nat.mul_le_mul_left _ hmany
    _ ≤ 2 ^ t * (4 ^ (t + 1) * B.card ^ (t + 1) * (p ^ m) ^ (t + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose))
    _ < (p ^ m) ^ (2 * (t + 1)) := harith

/-- **Coin-Fixed Everywhere Reconstruction on Any Subset `T ⊆ (ZMod p)^m` of Size `≤ 2 ^ t`
(`stv01_local_list_decode_subset_everywhere`):**
Fixing `2 * (t + 1)` directions yields a deterministic local decoder recovering `p_poly`
at EVERY point of `T` simultaneously. -/
theorem stv01_local_list_decode_subset_everywhere {p m d invEps t : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hp_deg_lt : d + 1 < p)
    (r : (Fin m → ZMod p) → ZMod p) (p_poly : MvPolynomial (Fin m) (ZMod p))
    (hp_deg : p_poly.totalDegree ≤ d)
    (hA_pos : 0 < (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hdens : p ^ m ≤ invEps * (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hD_thr : 2 * invEps * (Nat.sqrt (2 * d * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * d * p) / d < p)
    (hfield : 8 * (d + 1) * (4 * invEps * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1))
    (T : Finset (Fin m → ZMod p)) (hT : T.card ≤ 2 ^ t) :
    let D := Nat.sqrt (2 * d * p)
    let hlt : p < (weightedExpsList d D).length := by
      rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
    ∃ (x₀ : Fin m → ZMod p) (s : ZMod p) (ys : Fin (2 * (t + 1)) → Fin m → ZMod p),
      s ≠ 0 ∧ ∀ x ∈ T,
        stv01LocalDecoder hlt r x₀ s (MvPolynomial.eval x₀ p_poly) ys x =
          MvPolynomial.eval x p_poly := by
  classical
  set D := Nat.sqrt (2 * d * p)
  have hlt : p < (weightedExpsList d D).length := by
    rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
  obtain ⟨x₀, s, hs_ne, hwhp⟩ :=
    stv01_local_list_decode_whp hd hp_deg_lt r p_poly hp_deg hA_pos hdens hD_thr hLp hfield
  let BadFor : (Fin m → ZMod p) → Finset (Fin (2 * (t + 1)) → Fin m → ZMod p) := fun x =>
    Finset.univ.filter fun ys =>
      stv01LocalDecoder hlt r x₀ s (MvPolynomial.eval x₀ p_poly) ys x ≠ MvPolynomial.eval x p_poly
  have hunion_lt : (T.biUnion BadFor).card <
      (Finset.univ : Finset (Fin (2 * (t + 1)) → Fin m → ZMod p)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin (2 * (t + 1)) → Fin m → ZMod p)).card =
        (p ^ m) ^ (2 * (t + 1)) := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard_univ]
    have hmul : 2 ^ t * (T.biUnion BadFor).card < 2 ^ t * (p ^ m) ^ (2 * (t + 1)) := by
      by_cases hT0 : T.card = 0
      · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
        rw [hTe]; simp only [Finset.biUnion_empty, Finset.card_empty, mul_zero]
        exact Nat.mul_pos (Nat.pow_pos (by omega))
          (Nat.pow_pos (Nat.pow_pos (Fact.out : Nat.Prime p).pos))
      · have hle : 2 ^ t * (T.biUnion BadFor).card ≤ ∑ x ∈ T, 2 ^ t * (BadFor x).card := by
          calc 2 ^ t * (T.biUnion BadFor).card
              ≤ 2 ^ t * ∑ x ∈ T, (BadFor x).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
            _ = ∑ x ∈ T, 2 ^ t * (BadFor x).card := Finset.mul_sum _ _ _
        have hlt_sum : ∑ x ∈ T, 2 ^ t * (BadFor x).card <
            ∑ _x ∈ T, (p ^ m) ^ (2 * (t + 1)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hT0))
            (fun x _ => hwhp t x)
        calc 2 ^ t * (T.biUnion BadFor).card
            < ∑ _x ∈ T, (p ^ m) ^ (2 * (t + 1)) := lt_of_le_of_lt hle hlt_sum
          _ = T.card * (p ^ m) ^ (2 * (t + 1)) := by simp
          _ ≤ 2 ^ t * (p ^ m) ^ (2 * (t + 1)) := Nat.mul_le_mul_right _ hT
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hne : (Finset.univ \ T.biUnion BadFor).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (2 * (t + 1)) → Fin m → ZMod p)) ⊆ T.biUnion BadFor :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨ys, hys⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hys
  refine ⟨x₀, s, ys, hs_ne, fun x hx => ?_⟩
  by_contra hbad
  exact hys.2 ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ ys, hbad⟩⟩

/-- **Everywhere Reconstruction on All of `(ZMod p)^m` (`stv01_local_list_decode_all_everywhere`):**
With `t = m * Nat.clog 2 p`, a fixed advice tuple `(x₀, s, a, ys)` reconstructs `p_poly`
at EVERY point of `(ZMod p)^m`. -/
theorem stv01_local_list_decode_all_everywhere {p m d invEps : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hp_deg_lt : d + 1 < p)
    (r : (Fin m → ZMod p) → ZMod p) (p_poly : MvPolynomial (Fin m) (ZMod p))
    (hp_deg : p_poly.totalDegree ≤ d)
    (hA_pos : 0 < (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hdens : p ^ m ≤ invEps * (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hD_thr : 2 * invEps * (Nat.sqrt (2 * d * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * d * p) / d < p)
    (hfield : 8 * (d + 1) * (4 * invEps * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1)) :
    let D := Nat.sqrt (2 * d * p)
    let hlt : p < (weightedExpsList d D).length := by
      rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
    let t := m * Nat.clog 2 p
    ∃ (x₀ : Fin m → ZMod p) (s : ZMod p) (ys : Fin (2 * (t + 1)) → Fin m → ZMod p),
      s ≠ 0 ∧ ∀ x : Fin m → ZMod p,
        stv01LocalDecoder hlt r x₀ s (MvPolynomial.eval x₀ p_poly) ys x =
          MvPolynomial.eval x p_poly := by
  have hT : (Finset.univ : Finset (Fin m → ZMod p)).card ≤ 2 ^ (m * Nat.clog 2 p) := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) p) m
  obtain ⟨x₀, s, ys, hs, hall⟩ :=
    stv01_local_list_decode_subset_everywhere hd hp_deg_lt r p_poly hp_deg hA_pos hdens hD_thr
      hLp hfield Finset.univ hT
  exact ⟨x₀, s, ys, hs, fun x => hall x (Finset.mem_univ x)⟩

/-- Explicit query-bounded local list-decoding oracle circuit interface for STV01:
bundles single-point advice `(x₀, s, a)` of `(m + 2) * Nat.clog 2 p` bits, `k` self-correction
directions, and exact oracle query count `k * (d + 1) * p`. -/
structure STV01OracleDecoder (p m d D k : ℕ) [Fact p.Prime] where
  hlt : p < (weightedExpsList d D).length
  x₀ : Fin m → ZMod p
  s : ZMod p
  a : ZMod p
  ys : Fin k → Fin m → ZMod p

/-- Number of bits required to specify the single-point STV01 advice `(x₀, s, a)`. -/
def STV01OracleDecoder.pointAdviceBits {p m d D k : ℕ} [Fact p.Prime]
    (_ : STV01OracleDecoder p m d D k) : ℕ :=
  (m + 2) * Nat.clog 2 p

/-- Total number of oracle queries issued by `STV01OracleDecoder` on a single input `x`. -/
def STV01OracleDecoder.queryCount {p m d D k : ℕ} [Fact p.Prime]
    (_ : STV01OracleDecoder p m d D k) : ℕ :=
  k * (d + 1) * p

/-- Evaluate an `STV01OracleDecoder` with oracle `r` at input `x`. -/
noncomputable def STV01OracleDecoder.eval {p m d D k : ℕ} [Fact p.Prime]
    (dec : STV01OracleDecoder p m d D k) (r : (Fin m → ZMod p) → ZMod p)
    (x : Fin m → ZMod p) : ZMod p :=
  stv01LocalDecoder dec.hlt r dec.x₀ dec.s dec.a dec.ys x

/-- **STV01 Theorem 15 / 19 Summary (`stv01_reed_muller_local_list_decoding_theorem`):**
Every degree-`≤ d` Reed–Muller codeword `p_poly` with `≥ 1 / invEps` agreement with `r` admits
an explicit `STV01OracleDecoder` with `k = 2 * (m * Nat.clog 2 p + 1)` that computes `p_poly`
at every point of `(ZMod p)^m`, has `pointAdviceBits = (m + 2) * Nat.clog 2 p`, and makes
`queryCount = 2 * (m * Nat.clog 2 p + 1) * (d + 1) * p` oracle queries per evaluation. -/
theorem stv01_reed_muller_local_list_decoding_theorem {p m d invEps : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hp_deg_lt : d + 1 < p)
    (r : (Fin m → ZMod p) → ZMod p) (p_poly : MvPolynomial (Fin m) (ZMod p))
    (hp_deg : p_poly.totalDegree ≤ d)
    (hA_pos : 0 < (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hdens : p ^ m ≤ invEps * (Finset.univ.filter fun z => r z = MvPolynomial.eval z p_poly).card)
    (hD_thr : 2 * invEps * (Nat.sqrt (2 * d * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * d * p) / d < p)
    (hfield : 8 * (d + 1) * (4 * invEps * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1)) :
    let D := Nat.sqrt (2 * d * p)
    let k := 2 * (m * Nat.clog 2 p + 1)
    ∃ dec : STV01OracleDecoder p m d D k,
      dec.s ≠ 0 ∧
      dec.pointAdviceBits = (m + 2) * Nat.clog 2 p ∧
      dec.queryCount = k * (d + 1) * p ∧
      ∀ x : Fin m → ZMod p, dec.eval r x = MvPolynomial.eval x p_poly := by
  obtain ⟨x₀, s, ys, hs, hall⟩ :=
    stv01_local_list_decode_all_everywhere hd hp_deg_lt r p_poly hp_deg hA_pos hdens hD_thr
      hLp hfield
  have hlt : p < (weightedExpsList d (Nat.sqrt (2 * d * p))).length := by
    rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd
  exact ⟨⟨hlt, x₀, s, MvPolynomial.eval x₀ p_poly, ys⟩, hs, rfl, rfl, hall⟩

end STV01LocalReconstruction

/-! ## Section 5: Straight-Line `FGate` Circuit Complexity of `stv01LocalDecoder` -/

section STV01StraightLineDecoder

/-- Single-coordinate formula for the `(i, u, idx)`-th query point of `stv01LocalDecoder`. -/
def stv01QueryCoord (p d : ℕ) [Fact p.Prime] (x₀j s yij : ZMod p) (u : Fin (d + 1))
    (idx : Fin p) (xj : ZMod p) : ZMod p :=
  let zj := xj + rmNode p d u * yij
  zj + (idx.val : ZMod p) * (s⁻¹ * (x₀j - zj))

/-- The `(i, u, idx)`-th oracle query point in `(ZMod p)^m` issued by `stv01LocalDecoder`
at input `x` with advice `(x₀, s, ys)`. -/
def stv01QueryPoint (p m d : ℕ) [Fact p.Prime] (x₀ : Fin m → ZMod p) (s : ZMod p)
    {k : ℕ} (ys : Fin k → Fin m → ZMod p) (x : Fin m → ZMod p)
    (i : Fin k) (u : Fin (d + 1)) (idx : Fin p) : Fin m → ZMod p :=
  let z := affineLine x (ys i) (rmNode p d u)
  affineLine z (fun j => s⁻¹ * (x₀ j - z j)) (idx.val : ZMod p)

/-- Coordinate `j` of `stv01QueryPoint` depends only on `x j`. -/
theorem stv01QueryPoint_coord {p m d k : ℕ} [Fact p.Prime] (x₀ : Fin m → ZMod p) (s : ZMod p)
    (ys : Fin k → Fin m → ZMod p) (x : Fin m → ZMod p) (i : Fin k) (u : Fin (d + 1))
    (idx : Fin p) (j : Fin m) :
    stv01QueryPoint p m d x₀ s ys x i u idx j =
      stv01QueryCoord p d (x₀ j) s (ys i j) u idx (x j) :=
  rfl

/-- Post-query algebraic evaluation of `stv01LocalDecoder` from its flattened
`k * ((d + 1) * p)` oracle responses. -/
noncomputable def stv01DecoderEval {p : ℕ} [Fact p.Prime] (d D k : ℕ)
    (hlt : p < (weightedExpsList d D).length) (s a : ZMod p)
    (resp : Fin (k * ((d + 1) * p)) → ZMod p) : ZMod p :=
  majorityZMod fun i : Fin k =>
    ∑ u : Fin (d + 1),
      stv01HenselFromVals d D hlt
        (fun idx : Fin p => resp (finProdFinEquiv (i, finProdFinEquiv (u, idx)))) s a *
        rmLagrangeWeight p d u

/-- Exact factorization of `stv01LocalDecoder` into oracle queries `stv01QueryPoint` followed
by `stv01DecoderEval`. -/
theorem stv01LocalDecoder_eq_eval {p m d D k : ℕ} [Fact p.Prime]
    (hlt : p < (weightedExpsList d D).length) (r : (Fin m → ZMod p) → ZMod p)
    (x₀ : Fin m → ZMod p) (s a : ZMod p) (ys : Fin k → Fin m → ZMod p) (x : Fin m → ZMod p) :
    stv01LocalDecoder hlt r x₀ s a ys x =
      stv01DecoderEval d D k hlt s a (fun q =>
        let iui := finProdFinEquiv.symm q
        let uidx := finProdFinEquiv.symm iui.2
        r (stv01QueryPoint p m d x₀ s ys x iui.1 uidx.1 uidx.2)) := by
  dsimp only [stv01LocalDecoder, stv01DecoderEval, rmLineCorrect, stv01HenselLineDecode, stv01QueryPoint]
  refine congrArg majorityZMod (funext fun i => Finset.sum_congr rfl fun u _ => ?_)
  refine congrArg (· * rmLagrangeWeight p d u) ?_
  refine congrArg (fun vals => stv01HenselFromVals d D hlt vals s a) (funext fun idx => ?_)
  simp only [Equiv.symm_apply_apply]

-- Basis bivariate monomial corresponding to entry `idx` of `weightedExpsList d D`.
private noncomputable def basisBivMonomial (p d D : ℕ) [Fact p.Prime]
    (idx : Fin (weightedExpsList d D).length) : Polynomial (Polynomial (ZMod p)) :=
  let ij := (weightedExpsList d D).get idx
  Polynomial.monomial ij.2 (Polynomial.monomial ij.1 (1 : ZMod p))

private theorem polyOfExpsListCoeffs_eq_sum_C {p d D : ℕ} [Fact p.Prime]
    (c : Fin (weightedExpsList d D).length → ZMod p) :
    polyOfExpsListCoeffs d D c =
      ∑ idx : Fin (weightedExpsList d D).length,
        Polynomial.C (Polynomial.C (c idx)) * basisBivMonomial p d D idx := by
  dsimp only [polyOfExpsListCoeffs, basisBivMonomial]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Polynomial.C_mul_monomial, Polynomial.C_mul_monomial, mul_one]

private theorem iterDerivY_sum_C_mul {p : ℕ} [Fact p.Prime] {ι : Type*} (S : Finset ι)
    (c : ι → ZMod p) (B : ι → Polynomial (Polynomial (ZMod p))) (k : ℕ) :
    iterDerivY k (∑ idx ∈ S, Polynomial.C (Polynomial.C (c idx)) * B idx) =
      ∑ idx ∈ S, Polynomial.C (Polynomial.C (c idx)) * iterDerivY k (B idx) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterDerivY_succ, ih, map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [iterDerivY_succ, Polynomial.derivative_C_mul]

private theorem shiftBivariate_sum_C_mul {p : ℕ} [Fact p.Prime] {ι : Type*} (S : Finset ι)
    (s : ZMod p) (c : ι → ZMod p) (Q : ι → Polynomial (Polynomial (ZMod p))) :
    shiftBivariate s (∑ idx ∈ S, Polynomial.C (Polynomial.C (c idx)) * Q idx) =
      ∑ idx ∈ S, Polynomial.C (Polynomial.C (c idx)) * shiftBivariate s (Q idx) := by
  dsimp only [shiftBivariate]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C]
  congr 1
  simp [shiftHom]

private theorem bivariateEval_iterDerivY_linComb {p d D : ℕ} [Fact p.Prime]
    (c : Fin (weightedExpsList d D).length → ZMod p) (k : ℕ) (s a : ZMod p) :
    bivariateEval (iterDerivY k (polyOfExpsListCoeffs d D c)) s a =
      ∑ idx : Fin (weightedExpsList d D).length,
        bivariateEval (iterDerivY k (basisBivMonomial p d D idx)) s a * c idx := by
  rw [polyOfExpsListCoeffs_eq_sum_C, iterDerivY_sum_C_mul, bivariateEval_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only [bivariateEval]
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, mul_comm]

private theorem shiftBivariate_iterDerivY_coeff_linComb {p d D : ℕ} [Fact p.Prime]
    (c : Fin (weightedExpsList d D).length → ZMod p) (k j t : ℕ) (s : ZMod p) :
    ((shiftBivariate s (iterDerivY k (polyOfExpsListCoeffs d D c))).coeff j).coeff t =
      ∑ idx : Fin (weightedExpsList d D).length,
        ((shiftBivariate s (iterDerivY k (basisBivMonomial p d D idx))).coeff j).coeff t * c idx := by
  rw [polyOfExpsListCoeffs_eq_sum_C, iterDerivY_sum_C_mul, shiftBivariate_sum_C_mul,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, mul_comm]

/-- Explicit `FGate` upper bound for `stv01HenselFromVals`. -/
def stv01HenselFGateBound (p d D : ℕ) : ℕ :=
  let C := (weightedExpsList d D).length
  let L := D / d
  p * C + gaussJordanFGateBound p C +
    L * (2 * C + 1) +
    L * ((L + 1) * (d + 1) * (2 * C + 1) + (2 * C + 2) + henselFGateBound L d) + L + 1

/-- **Straight-line `FGate` compilation of `stv01HenselFromVals` (`fvc_stv01HenselFromVals`):**
computes `stv01HenselFromVals d D hlt vals s a` from `vals : Fin p → ZMod p` in
`≤ stv01HenselFGateBound p d D` `FGate`s. -/
theorem fvc_stv01HenselFromVals {p d D : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (hlt : p < (weightedExpsList d D).length) (s a : ZMod p) :
    FVecComputable (p := p) (stv01HenselFGateBound p d D)
      (fun (vals : Fin p → ZMod p) (_ : Unit) => stv01HenselFromVals d D hlt vals s a) := by
  set C := (weightedExpsList d D).length
  set L := D / d
  -- Step 1: Sudan interpolation matrix `vals ↦ sudanLineMatrix d D vals` (`p * C` unary gates).
  have hmat : FVecComputable (p * C)
      (fun (vals : Fin p → ZMod p) (rc : Fin (p * C)) =>
        let p' := finProdFinEquiv.symm rc
        sudanLineMatrix d D vals p'.1 p'.2) := by
    have hfin : FVecComputable ((p * C) * 1)
        (fun (vals : Fin p → ZMod p) (q : Fin (p * C) × Unit) =>
          let p' := finProdFinEquiv.symm q.1
          sudanLineMatrix d D vals p'.1 p'.2) :=
      fvc_fin (fun rc vals _ =>
        let p' := finProdFinEquiv.symm rc
        sudanLineMatrix d D vals p'.1 p'.2) fun rc => by
          set p' := finProdFinEquiv.symm rc
          set ij := (weightedExpsList d D).get p'.2
          have hu := fvc_unary_of (fun y : ZMod p => ((p'.1.val : ZMod p) ^ ij.1) * y ^ ij.2)
            (fvc_reindex (fun _ : Unit => p'.1) (fvc_input p p))
          exact fvc_mono (by omega) hu
    exact fvc_mono (by omega) (fvc_reindex (fun rc => (rc, ())) hfin)
  -- Step 2: Compose with `fvc_gaussJordanKernel hlt` -> kernel coefficients `c : Fin C → ZMod p`.
  have hker : FVecComputable (p * C + gaussJordanFGateBound p C)
      (fun (vals : Fin p → ZMod p) (idx : Fin C) =>
        gaussJordanKernel (sudanLineMatrix d D vals) hlt idx) := by
    refine fvc_congr (fun vals idx => ?_) (fvc_compose hmat (fvc_gaussJordanKernel (p := p) hlt))
    have hmeq : (fun r c' => sudanLineMatrix d D vals (finProdFinEquiv.symm (finProdFinEquiv (r, c'))).1
          (finProdFinEquiv.symm (finProdFinEquiv (r, c'))).2) = sudanLineMatrix d D vals := by
      funext r c'; simp
    rw [hmeq]
  -- Step 3: From `c : Fin C → ZMod p`, compute `derivEval k` and `henselOut k` for `k : Fin L`.
  let derivEval : (Fin C → ZMod p) → Fin L → ZMod p := fun c k =>
    bivariateEval (iterDerivY (k.val + 1) (polyOfExpsListCoeffs d D c)) s a
  have hderiv : FVecComputable (L * (2 * C + 1)) derivEval :=
    fvc_reindex (fun k => (k, ())) (fvc_fin (fun k c _ => derivEval c k) fun k =>
      fvc_congr (fun c _ => (bivariateEval_iterDerivY_linComb c (k.val + 1) s a).symm)
        (fvc_linComb (fun idx : Fin C =>
          bivariateEval (iterDerivY (k.val + 1) (basisBivMonomial p d D idx)) s a)))
  let gridOfC : (Fin C → ZMod p) → Fin L → Fin ((L + 1) * (d + 1)) → ZMod p := fun c k idx =>
    let jt := finProdFinEquiv.symm idx
    ((shiftBivariate s (iterDerivY k.val (polyOfExpsListCoeffs d D c))).coeff jt.1.val).coeff jt.2.val
  let henselOfC : (Fin C → ZMod p) → Fin L → ZMod p := fun c k =>
    (henselPoly (polyOfGridCoeffs L d (gridOfC c k)) a (derivEval c k)⁻¹ d).eval (-s)
  have hhensel : FVecComputable (L * ((L + 1) * (d + 1) * (2 * C + 1) + (2 * C + 2) + henselFGateBound L d))
      henselOfC := by
    refine fvc_reindex (fun k => (k, ())) (fvc_fin (fun k c _ => henselOfC c k) fun k => ?_)
    have hgrid : FVecComputable ((L + 1) * (d + 1) * (2 * C + 1)) (fun c idx => gridOfC c k idx) :=
      fvc_reindex (fun idx => (idx, ())) (fvc_fin (fun idx c _ => gridOfC c k idx) fun idx =>
        fvc_congr (fun c _ => (shiftBivariate_iterDerivY_coeff_linComb c k.val
            (finProdFinEquiv.symm idx).1.val (finProdFinEquiv.symm idx).2.val s).symm)
          (fvc_linComb (fun j : Fin C =>
            ((shiftBivariate s (iterDerivY k.val (basisBivMonomial p d D j))).coeff
              (finProdFinEquiv.symm idx).1.val).coeff (finProdFinEquiv.symm idx).2.val)))
    have hinv : FVecComputable (2 * C + 2) (fun c (_ : Unit) => (derivEval c k)⁻¹) :=
      fvc_unary_of (·⁻¹) (fvc_congr (fun c _ => (bivariateEval_iterDerivY_linComb c (k.val + 1) s a).symm)
        (fvc_linComb (fun j : Fin C =>
          bivariateEval (iterDerivY (k.val + 1) (basisBivMonomial p d D j)) s a)))
    let K := (L + 1) * (d + 1) + 1
    have hpack : FVecComputable ((L + 1) * (d + 1) * (2 * C + 1) + (2 * C + 2))
        (fun (c : Fin C → ZMod p) (idx : Fin K) =>
          if h : idx.val < (L + 1) * (d + 1) then gridOfC c k ⟨idx.val, h⟩ else (derivEval c k)⁻¹) := by
      refine fvc_congr (fun c idx => ?_) (fvc_reindex (fun idx : Fin K =>
        if h : idx.val < (L + 1) * (d + 1) then Sum.inl ⟨idx.val, h⟩ else Sum.inr ()) (fvc_pair hgrid hinv))
      by_cases h : idx.val < (L + 1) * (d + 1) <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
    have hcomp := fvc_compose hpack (fvc_henselEvalZero (p := p) (L := L) (d := d) s a)
    refine fvc_congr (fun c _ => ?_) hcomp
    have h1 : ∀ i : Fin ((L + 1) * (d + 1)), i.val < (L + 1) * (d + 1) := fun i => i.isLt
    have h2 : ¬ (L + 1) * (d + 1) < (L + 1) * (d + 1) := Nat.lt_irrefl _
    simp only [henselOfC, h1, h2, ↓reduceDIte, Fin.eta]
  -- Step 4: Select the first `k : Fin L` with `derivEval c k ≠ 0` and compose with `hker`.
  have hsel := fvc_selectFirst hderiv hhensel
  have hfull := fvc_compose hker hsel
  refine fvc_mono (by dsimp only [stv01HenselFGateBound, C, L]; omega) (fvc_congr (fun vals _ => ?_) hfull)
  set c := gaussJordanKernel (sudanLineMatrix d D vals) hlt
  set Q := sudanLinePoly d D hlt vals
  have hQ_eq : polyOfExpsListCoeffs d D c = Q := rfl
  have hQ_deg : HasWeightedDeg Q d D := (sudanLinePoly_spec hlt vals).2.1
  dsimp only [stv01HenselFromVals, derivEval]
  simp only [hQ_eq]
  cases findFirstFin (fun k : Fin L => decide (bivariateEval (iterDerivY (k.val + 1) Q) s a ≠ 0)) with
  | none => rfl
  | some k =>
      dsimp only [henselOfC, henselEvalZero, gridOfC]
      have hP_deg : ∀ j > L, (shiftBivariate s (iterDerivY k.val Q)).coeff j = 0 := by
        intro j hj
        have hMk_wd : HasWeightedDeg (iterDerivY k.val Q) d D := hasWeightedDeg_iterDerivY hQ_deg k.val
        have hMk_nd : (iterDerivY k.val Q).natDegree ≤ L := natDegree_le_div_of_hasWeightedDeg hMk_wd hd
        have hc0 : (iterDerivY k.val Q).coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hMk_nd hj)
        simp [shiftBivariate, Polynomial.coeff_map, hc0]
      have hgrid_eq := henselPoly_eq_of_grid (shiftBivariate s (iterDerivY k.val Q)) hP_deg
        a (bivariateEval (iterDerivY k.val Q).derivative s a)⁻¹ d (le_refl d)
      have hderiv_eq : (iterDerivY k.val Q).derivative = iterDerivY (k.val + 1) Q :=
        (iterDerivY_succ k.val Q).symm
      rw [hderiv_eq] at hgrid_eq ⊢
      simp only [hQ_eq]
      exact congrArg (Polynomial.eval (-s)) hgrid_eq.symm

/-- Explicit `FGate` upper bound for `majorityZMod` on `k` field wires (assuming `k < p`). -/
def majorityFGateBound (k : ℕ) : ℕ :=
  k * (k * 2 + k + 2) + k + 1

/-- **Straight-line `FGate` compilation of `majorityZMod` (`fvc_majorityZMod`):**
for `k < p`, computes `majorityZMod` in `≤ majorityFGateBound k` `FGate`s. -/
theorem fvc_majorityZMod {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    FVecComputable (p := p) (majorityFGateBound k)
      (fun (vs : Fin k → ZMod p) (_ : Unit) => majorityZMod vs) := by
  let isMaj : (Fin k → ZMod p) → Fin k → ZMod p := fun vs i =>
    if k < 2 * (∑ j : Fin k, if vs j - vs i = 0 then (1 : ZMod p) else 0).val then 1 else 0
  have hisMaj : FVecComputable (k * (k * 2 + k + 2)) isMaj := by
    refine fvc_reindex (fun i => (i, ())) (fvc_fin (fun i vs _ => isMaj vs i) fun i => ?_)
    have heqs : FVecComputable (k * 2)
        (fun (vs : Fin k → ZMod p) (j : Fin k) => if vs j - vs i = 0 then (1 : ZMod p) else 0) :=
      fvc_reindex (fun j => (j, ())) (fvc_fin (fun j vs _ =>
        if vs j - vs i = 0 then (1 : ZMod p) else 0) fun j =>
          fvc_mono (by omega) (fvc_unary_of (fun x : ZMod p => if x = 0 then 1 else 0)
            (fvc_binary_of (· - ·) (fvc_reindex (fun _ => j) (fvc_input p k))
              (fvc_reindex (fun _ => i) (fvc_input p k)))))
    have hcnt := fvc_sum_of heqs
    exact fvc_mono (by omega) (fvc_unary_of (fun c : ZMod p => if k < 2 * c.val then 1 else 0) hcnt)
  have hsel := fvc_selectFirst hisMaj (fvc_input p k)
  refine fvc_mono (by dsimp only [majorityFGateBound]; omega) (fvc_congr (fun vs _ => ?_) hsel)
  have hpr : (fun i : Fin k => decide (isMaj vs i ≠ 0)) =
      (fun i : Fin k => decide (k < 2 * (Finset.univ.filter fun j : Fin k => vs j = vs i).card)) := by
    funext i
    have hsum : (∑ j : Fin k, if vs j - vs i = 0 then (1 : ZMod p) else 0) =
        (((Finset.univ.filter fun j : Fin k => vs j = vs i).card : ℕ) : ZMod p) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : vs j = vs i
      · simp [h]
      · have hsub : vs j - vs i ≠ 0 := sub_ne_zero.mpr h
        simp [h, hsub]
    have hcard_lt : (Finset.univ.filter fun j : Fin k => vs j = vs i).card < p :=
      lt_of_le_of_lt (by simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin k => vs j = vs i)) hk
    have hval : (∑ j : Fin k, if vs j - vs i = 0 then (1 : ZMod p) else 0).val =
        (Finset.univ.filter fun j : Fin k => vs j = vs i).card := by
      rw [hsum, ZMod.val_natCast_of_lt hcard_lt]
    simp only [isMaj, hval]
    by_cases h : k < 2 * (Finset.univ.filter fun j : Fin k => vs j = vs i).card <;> simp [h]
  dsimp only [majorityZMod]
  rw [hpr]
  rfl

/-- Explicit `FGate` upper bound for the entire post-query STV01 local decoder `stv01DecoderEval`. -/
def stv01DecoderFGateBound (p d D k : ℕ) : ℕ :=
  k * ((d + 1) * stv01HenselFGateBound p d D + 2 * (d + 1) + 1) + majorityFGateBound k

/-- **Straight-line `FGate` Compilation of the Full STV01 Local List Decoder (`fvc_stv01LocalDecoder`):**
for `1 ≤ d`, `p < (weightedExpsList d D).length`, and `k < p`, `stv01DecoderEval` is computable
by a straight-line `FGate` program of size `≤ stv01DecoderFGateBound p d D k` (polynomial in
`p, d, D, k`). -/
theorem fvc_stv01LocalDecoder {p d D k : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (hlt : p < (weightedExpsList d D).length) (hk : k < p) (s a : ZMod p) :
    FVecComputable (p := p) (stv01DecoderFGateBound p d D k)
      (fun (resp : Fin (k * ((d + 1) * p)) → ZMod p) (_ : Unit) =>
        stv01DecoderEval d D k hlt s a resp) := by
  let K := k * ((d + 1) * p)
  have hlines : FVecComputable (k * ((d + 1) * stv01HenselFGateBound p d D + 2 * (d + 1) + 1))
      (fun (resp : Fin K → ZMod p) (i : Fin k) =>
        ∑ u : Fin (d + 1),
          stv01HenselFromVals d D hlt
            (fun idx : Fin p => resp (finProdFinEquiv (i, finProdFinEquiv (u, idx)))) s a *
            rmLagrangeWeight p d u) := by
    refine fvc_reindex (fun i => (i, ())) (fvc_fin (fun i resp _ =>
      ∑ u : Fin (d + 1),
        stv01HenselFromVals d D hlt
          (fun idx : Fin p => resp (finProdFinEquiv (i, finProdFinEquiv (u, idx)))) s a *
          rmLagrangeWeight p d u) fun i => ?_)
    have hu_all : FVecComputable ((d + 1) * stv01HenselFGateBound p d D)
        (fun (resp : Fin K → ZMod p) (u : Fin (d + 1)) =>
          stv01HenselFromVals d D hlt
            (fun idx : Fin p => resp (finProdFinEquiv (i, finProdFinEquiv (u, idx)))) s a) :=
      fvc_reindex (fun u => (u, ())) (fvc_fin (fun u resp _ =>
        stv01HenselFromVals d D hlt
          (fun idx : Fin p => resp (finProdFinEquiv (i, finProdFinEquiv (u, idx)))) s a) fun u =>
            fvc_mono (by omega) (fvc_compose
              (fvc_reindex (fun idx : Fin p => finProdFinEquiv (i, finProdFinEquiv (u, idx)))
                (fvc_input p K))
              (fvc_stv01HenselFromVals hd hlt s a)))
    refine fvc_congr (fun resp _ => Finset.sum_congr rfl fun u _ => mul_comm _ _)
      (fvc_linComb_of (fun u : Fin (d + 1) => rmLagrangeWeight p d u) hu_all)
  exact fvc_compose hlines (fvc_majorityZMod hk)

end STV01StraightLineDecoder

/-! ## Section 6: Bit Codecs and Subcube Low-Degree Extension (`ldeH`) -/

section SubcubeLowDegreeExtension

/-- Decode a `b`-bit little-endian Boolean vector into a natural number `< 2 ^ b`. -/
def bitsToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if v i then 2 ^ i.val else 0

/-- Encode a natural number into its `b`-bit little-endian Boolean representation. -/
def natToBits (b : ℕ) (x : ℕ) : Fin b → Bool :=
  fun i => decide ((x / 2 ^ i.val) % 2 = 1)

/-- `bitsToNat v < 2 ^ b` for every `v : Fin b → Bool`. -/
theorem bitsToNat_lt {b : ℕ} (v : Fin b → Bool) : bitsToNat v < 2 ^ b := by
  induction b with
  | zero => simp [bitsToNat]
  | succ k ih =>
      dsimp only [bitsToNat]
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ i : Fin k, if v i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ k :=
        ih (fun i => v i.castSucc)
      have h2 : (if v (Fin.last k) then 2 ^ (Fin.last k).val else 0) ≤ 2 ^ k := by
        split_ifs <;> simp
      rw [pow_succ]; omega

/-- `bitsToNat (natToBits b x) = x % 2 ^ b`. -/
theorem bitsToNat_natToBits (b x : ℕ) : bitsToNat (natToBits b x) = x % 2 ^ b := by
  induction b generalizing x with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ k ih =>
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      have hlow : (∑ i : Fin k, if natToBits (k + 1) x i.castSucc then 2 ^ i.castSucc.val else 0) =
          x % 2 ^ k := by
        simpa [bitsToNat, natToBits] using ih x
      rw [hlow]
      dsimp only [natToBits]
      simp only [Fin.val_last]
      have hdiv : x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
        rw [pow_succ]
        have h1 : 2 ^ k * (x / 2 ^ k) + x % 2 ^ k = x := Nat.div_add_mod x (2 ^ k)
        have h2 : 2 * ((x / 2 ^ k) / 2) + (x / 2 ^ k) % 2 = x / 2 ^ k := Nat.div_add_mod (x / 2 ^ k) 2
        have h3 : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.pow_pos (by omega))
        have h4 : (x / 2 ^ k) % 2 ≤ 1 := by
          have := Nat.mod_lt (x / 2 ^ k) (by omega : 0 < 2); omega
        have h5 : x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) < 2 ^ k * 2 := by
          have : 2 ^ k * ((x / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left (2 ^ k) h4
          omega
        have h6 : x = (2 ^ k * 2) * ((x / 2 ^ k) / 2) + (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2)) := by
          have h1' : x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := h1.symm
          have h2' : x / 2 ^ k = 2 * ((x / 2 ^ k) / 2) + (x / 2 ^ k) % 2 := h2.symm
          calc x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := h1'
            _ = 2 ^ k * (2 * ((x / 2 ^ k) / 2) + (x / 2 ^ k) % 2) + x % 2 ^ k := by
                exact congrArg (fun t => 2 ^ k * t + x % 2 ^ k) h2'
            _ = (2 ^ k * 2) * ((x / 2 ^ k) / 2) + (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2)) := by ring
        conv_lhs => rw [h6]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h5]
      rw [hdiv]
      have hlt2 : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hcases : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]

/-- For `x < 2 ^ b`, `bitsToNat (natToBits b x) = x`. -/
theorem bitsToNat_natToBits_of_lt {b x : ℕ} (hx : x < 2 ^ b) :
    bitsToNat (natToBits b x) = x := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hx]

/-- `natToBits b (bitsToNat v) = v` for every `v : Fin b → Bool`. -/
theorem natToBits_bitsToNat {b : ℕ} (v : Fin b → Bool) :
    natToBits b (bitsToNat v) = v := by
  induction b with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
      funext i
      have hsum : bitsToNat v =
          bitsToNat (fun j : Fin k => v j.castSucc) +
            (if v (Fin.last k) then 2 ^ k else 0) := by
        dsimp only [bitsToNat]; rw [Fin.sum_univ_castSucc]; simp
      have hlow_lt : bitsToNat (fun j : Fin k => v j.castSucc) < 2 ^ k := bitsToNat_lt _
      refine Fin.lastCases ?_ ?_ i
      · dsimp only [natToBits]
        rw [hsum, Fin.val_last]
        cases hv : v (Fin.last k)
        · simp [Nat.div_eq_of_lt hlow_lt]
        · simp only [↓reduceIte]
          have hdiv : (bitsToNat (fun j : Fin k => v j.castSucc) + 2 ^ k) / 2 ^ k = 1 := by
            rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlow_lt]
          rw [hdiv]; rfl
      · intro j
        have hstep := congrFun (ih (fun j' : Fin k => v j'.castSucc)) j
        dsimp only [natToBits] at hstep ⊢
        rw [hsum, Fin.val_castSucc]
        have hdvd : 2 ^ j.val * 2 ∣ 2 ^ k := by
          have : j.val + 1 ≤ k := j.isLt
          refine ⟨2 ^ (k - (j.val + 1)), ?_⟩
          rw [← pow_succ, ← pow_add, Nat.add_sub_cancel' this]
        cases hv : v (Fin.last k)
        · simpa using hstep
        · simp only [↓reduceIte]
          obtain ⟨q, hq⟩ := hdvd
          have hdiv : (bitsToNat (fun j' : Fin k => v j'.castSucc) + 2 ^ k) / 2 ^ j.val =
              bitsToNat (fun j' : Fin k => v j'.castSucc) / 2 ^ j.val + 2 * q := by
            have hpow_pos : 0 < 2 ^ j.val := Nat.pow_pos (by omega)
            rw [hq, show 2 ^ j.val * 2 * q = 2 ^ j.val * (2 * q) by ring,
              Nat.add_mul_div_left _ _ hpow_pos]
          rw [hdiv, Nat.add_mul_mod_self_left]
          exact hstep

/-- Pack `m * r` bits into `m` blocks of `r`-bit natural numbers `< 2 ^ r` in `ZMod p`. -/
def packCubePoint (p m r : ℕ) (x : Fin (m * r) → Bool) : Fin m → ZMod p :=
  fun i => ((bitsToNat (fun j : Fin r => x ⟨i.val * r + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val < r := j.isLt
    nlinarith⟩) : ℕ) : ZMod p)

/-- Unpack `m` coordinates in `Fin (2 ^ r)` back into `m * r` Boolean bits. -/
def unpackCubeBits {m r : ℕ} (a : Fin m → Fin (2 ^ r)) : Fin (m * r) → Bool :=
  fun idx =>
    if hr : r = 0 then false
    else
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      have hdiv : idx.val / r < m := (Nat.div_lt_iff_lt_mul hr_pos).mpr idx.isLt
      natToBits r (a ⟨idx.val / r, hdiv⟩).val ⟨idx.val % r, Nat.mod_lt _ hr_pos⟩

/-- Packing after unpacking recovers the `Fin m → ZMod p` coordinates. -/
theorem packCubePoint_unpackCubeBits {p m r : ℕ} (hr : 1 ≤ r) (a : Fin m → Fin (2 ^ r)) :
    packCubePoint p m r (unpackCubeBits a) = fun i => ((a i).val : ZMod p) := by
  funext i
  dsimp only [packCubePoint]
  have hr0 : r ≠ 0 := by omega
  have hbits : (fun j : Fin r => unpackCubeBits a ⟨i.val * r + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt; have hj : j.val < r := j.isLt; nlinarith⟩) =
      natToBits r (a i).val := by
    funext j
    dsimp only [unpackCubeBits]
    simp only [hr0, ↓reduceDIte]
    have hdiv : (i.val * r + j.val) / r = i.val := by
      rw [Nat.mul_comm i.val r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * r + j.val) % r = j.val := by
      rw [Nat.mul_comm i.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hidx1 : (⟨(i.val * r + j.val) / r, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        have hi : i.val + 1 ≤ m := i.isLt; have hj : j.val < r := j.isLt; nlinarith)⟩ : Fin m) = i :=
      Fin.ext hdiv
    have hidx2 : (⟨(i.val * r + j.val) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j :=
      Fin.ext hmod
    rw [hidx1, hidx2]
  rw [hbits, bitsToNat_natToBits_of_lt (a i).isLt]

/-- Packing then unpacking is the identity on `Fin (m * r) → Bool`. -/
theorem unpackCubeBits_pack {m r : ℕ} (hr : 1 ≤ r) (x : Fin (m * r) → Bool) :
    unpackCubeBits (fun i : Fin m =>
      (⟨bitsToNat (fun j : Fin r => x ⟨i.val * r + j.val, by
        have hi : i.val + 1 ≤ m := i.isLt
        have hj : j.val < r := j.isLt
        nlinarith⟩), bitsToNat_lt _⟩ : Fin (2 ^ r))) = x := by
  funext idx
  dsimp only [unpackCubeBits]
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceDIte]
  rw [natToBits_bitsToNat]
  congr 1
  apply Fin.ext
  change idx.val / r * r + idx.val % r = idx.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx.val r

/-- Univariate Lagrange indicator polynomial in variable `i` over `H = {0, ..., 2^r - 1} ⊆ ZMod p`. -/
noncomputable def subcubeLagrangeFactor {p m r : ℕ} [Fact p.Prime] (i : Fin m)
    (u : Fin (2 ^ r)) : MvPolynomial (Fin m) (ZMod p) :=
  ∏ v ∈ (Finset.univ : Finset (Fin (2 ^ r))).erase u,
    MvPolynomial.C (((u.val : ZMod p) - (v.val : ZMod p))⁻¹) *
      (MvPolynomial.X i - MvPolynomial.C (v.val : ZMod p))

/-- Subcube low-degree extension `ldeH`: extends `f : (Fin (m * r) → Bool) → Bool` to an
`m`-variate polynomial over `ZMod p` of total degree `≤ m * (2 ^ r - 1)`. -/
noncomputable def ldeH {p m r : ℕ} [Fact p.Prime] (f : (Fin (m * r) → Bool) → Bool) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ a : Fin m → Fin (2 ^ r),
    MvPolynomial.C (PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f (unpackCubeBits a))) *
      ∏ i : Fin m, subcubeLagrangeFactor (r := r) i (a i)

/-- `ldeH f` has total degree at most `m * (2 ^ r - 1)`. -/
theorem totalDegree_ldeH_le {p m r : ℕ} [Fact p.Prime] (f : (Fin (m * r) → Bool) → Bool) :
    (ldeH (p := p) f).totalDegree ≤ m * (2 ^ r - 1) := by
  have hX_le : ∀ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod p)).totalDegree ≤ 1 := by
    intro i; rw [MvPolynomial.X]
    refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : ZMod p)) ?_
    simp
  dsimp only [ldeH]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro a _
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ i : Fin m, (subcubeLagrangeFactor (p := p) (r := r) i (a i)).totalDegree
      ≤ ∑ _i : Fin m, (2 ^ r - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [subcubeLagrangeFactor]
        refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
        calc ∑ v ∈ (Finset.univ : Finset (Fin (2 ^ r))).erase (a i),
              (MvPolynomial.C (((a i).val - (v.val : ZMod p))⁻¹) *
                (MvPolynomial.X i - MvPolynomial.C (v.val : ZMod p))).totalDegree
            ≤ ∑ _v ∈ (Finset.univ : Finset (Fin (2 ^ r))).erase (a i), 1 := by
              refine Finset.sum_le_sum fun v _ => ?_
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              refine le_trans (MvPolynomial.totalDegree_sub _ _)
                (max_le (hX_le i) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
          _ = 2 ^ r - 1 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
    _ = m * (2 ^ r - 1) := by simp

/-- On the packed Boolean cube `packCubePoint p m r x`, `ldeH f` recovers `boolToZMod p (f x)`
whenever `2 ^ r ≤ p` and `1 ≤ r`. -/
theorem eval_ldeH_packCubePoint {p m r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hp : 2 ^ r ≤ p)
    (f : (Fin (m * r) → Bool) → Bool) (x : Fin (m * r) → Bool) :
    MvPolynomial.eval (packCubePoint p m r x) (ldeH (p := p) f) =
      PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f x) := by
  let a₀ : Fin m → Fin (2 ^ r) := fun i =>
    ⟨bitsToNat (fun j : Fin r => x ⟨i.val * r + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt
      have hj : j.val < r := j.isLt
      nlinarith⟩), bitsToNat_lt _⟩
  have hcast_inj : ∀ u v : Fin (2 ^ r), (u.val : ZMod p) = (v.val : ZMod p) → u = v := by
    intro u v h
    have hmod := (ZMod.natCast_eq_natCast_iff' u.val v.val p).mp h
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le u.isLt hp),
      Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt hp)] at hmod
    exact Fin.ext hmod
  have hind : ∀ (i : Fin m) (u v : Fin (2 ^ r)),
      MvPolynomial.eval (fun j => ((v.val : ZMod p))) (subcubeLagrangeFactor (p := p) (r := r) i u) =
      if u = v then 1 else 0 := by
    intro i u v
    dsimp only [subcubeLagrangeFactor]
    rw [map_prod]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun w hw => ?_
      have hw_ne : w ≠ u := (Finset.mem_erase.mp hw).1
      have hdiff_ne : (u.val : ZMod p) - (w.val : ZMod p) ≠ 0 := by
        intro h0; exact hw_ne (hcast_inj u w (sub_eq_zero.mp h0)).symm
      simp [inv_mul_cancel₀ hdiff_ne]
    · simp only [huv, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩) ?_
      simp
  have hpack_eq : packCubePoint p m r x = fun i => ((a₀ i).val : ZMod p) := rfl
  have hfactor : ∀ (i : Fin m) (u : Fin (2 ^ r)),
      MvPolynomial.eval (packCubePoint p m r x) (subcubeLagrangeFactor (p := p) (r := r) i u) =
      if u = a₀ i then 1 else 0 := by
    intro i u
    have hsame : MvPolynomial.eval (packCubePoint p m r x) (subcubeLagrangeFactor (p := p) (r := r) i u) =
        MvPolynomial.eval (fun _ => ((a₀ i).val : ZMod p)) (subcubeLagrangeFactor (p := p) (r := r) i u) := by
      dsimp only [subcubeLagrangeFactor]
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun w _ => ?_
      simp [hpack_eq]
    rw [hsame, hind]
  dsimp only [ldeH]
  rw [map_sum, Finset.sum_eq_single a₀]
  · rw [map_mul, MvPolynomial.eval_C, map_prod]
    have hprod1 : ∏ i : Fin m, MvPolynomial.eval (packCubePoint p m r x)
        (subcubeLagrangeFactor (p := p) (r := r) i (a₀ i)) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [hfactor i (a₀ i)]; simp
    rw [hprod1, mul_one, unpackCubeBits_pack hr x]
  · intro a _ hne
    rw [map_mul, map_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hprod0 : ∏ j : Fin m, MvPolynomial.eval (packCubePoint p m r x)
        (subcubeLagrangeFactor (p := p) (r := r) j (a j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hfactor i (a i)]; simp [hi])
    rw [hprod0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ a₀) h

end SubcubeLowDegreeExtension

end PNP.STV01ReedMullerLocalListDecCore
