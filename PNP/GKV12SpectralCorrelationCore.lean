/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AH94UniformCircuitAndPolyCore

/-!
# Spectral Analysis of Symmetric `Mod_p` vs. `PARITY`/`MOD_q` Correlation (Green–Kreymer–Viola)

Core algebraic and spectral machinery for Frederic Green, Daniel Kreymer, and Emanuele Viola,
*"Block-Symmetric Polynomials Correlate with Parity Better Than Symmetric"*, *ECCC TR12-160*
(2012) and *Computational Complexity* 26 (2017) (`doi:10.1007/s00037-017-0153-3`), formalized
completely without external black-boxes:

1. **Section 1 — Roots of Unity, Complex Correlation `γ(t, n, p, q)`, & Appendix A Identities:**
   - Primitive roots of unity `zetaPow u k = exp (2πi k / u)`, exact orthogonality, complex
     correlation `corrComplex` (Definition 1.1), symmetric reduction `corrComplex_sym`, block
     multiplicativity `corrComplex_block_prod`, and exact Appendix A conditional-correlation
     identities (repairing the `m - 1` upper-bound typo to `p - 1` and restoring the exact `1/p`
     normalization).
2. **Section 2 — Inline Lemma 2.2 (`[Gre99, Lem 2.6]`) & Lemma 2.1 (Spectral Characterization):**
   - Elementary self-contained proof of Green's exponential-sum spectral expansion (`gkv12_lem2_2`),
     vanishing of `sigmaCoeff` when `q ∤ (ℓ + D)`, the exact parity spectral expansion
     `gkv12_lem2_1_spectral_parity` (`γ = (1/D) ∑_{ℓ odd < D} α_ℓ^n β_ℓ`, for `n ≥ 1`), the
     uniform upper bound `|γ| ≤ D α_1^n` (Eq. 9), and 2-shift invariance
     `β(r, n + 2) = -β(r(· + 1), n)`.
3. **Section 3 — Elementary Lemma 3.4 Interpolation & Lucas Prime-Power Periodicity:**
   - Direct inductive proof of Lemma 3.4 (`gkv12_lem3_4_sym_interpolation`) achieving arbitrary
     integer values on Hamming weights `0, ..., d` without invoking `[BGL06]`.
   - Prime-power periodicity `symPoly_prime_pow_periodic` anchored directly onto
     `PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow`.
   - Explicit necessity proof (`composite_mod_period_refutation` and `p9_d8_period_counterexample`)
     showing that for every composite modulus `p` with prime divisor `q < p`, `p ∤ C(p, q)`, so
     period `D = p^t` fails for composite `p` (e.g. `p = 9, d = 8` has `C(9, 3) ≡ 3 ≠ 0 (mod 9)`).
4. **Section 4 — Theorem 3.1 (`β*` with `(-1)^m` Guard) & Repaired Lemma 3.3:**
   - Exact closed forms of Theorem 3.1 (both paper Eqs. 12–13 and collapsed trigonometric forms),
     preserving the explicit `(-1)^m` shift-sign convention between §1.2 and §7.
   - Repaired Lemma 3.3: exact `p = D = 3` even/odd correction (`|β*|^2 = 12` for **even** `n` and
     `|β*|^2 = 9` for **odd** `n`), uniform lower bound `|β*|/D > 1.04` for all odd `p ≥ 3, D ≥ 5`,
     and exact limit `lim_{D → ∞} |β*(D)|/D = 4 sin(πc/p)/π ≥ 2√3/π > 1.102`.
-/

set_option autoImplicit false

namespace PNP.GKV12SpectralCorrelationCore

open scoped BigOperators
open Complex Real Finset

/-! ## Section 1: Roots of Unity, Complex Correlation, & Appendix A Identities -/

/-- Primitive `u`-th complex root of unity raised to the integer power `k`:
`zetaPow u k = exp (2 * π * i * k / u)`. -/
noncomputable def zetaPow (u : ℕ) (k : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * (k : ℝ) / (u : ℝ) : ℝ) * Complex.I)

/-- Primitive `u`-th complex root of unity `ζ_u = exp (2 * π * i / u)`. -/
noncomputable def zeta (u : ℕ) : ℂ :=
  zetaPow u 1

/-- `zetaPow u 0 = 1`. -/
@[simp] theorem zetaPow_zero (u : ℕ) : zetaPow u 0 = 1 := by
  simp [zetaPow]

/-- Multiplicative homomorphism law in the exponent: `ζ_u^(a + b) = ζ_u^a * ζ_u^b`. -/
theorem zetaPow_add (u : ℕ) (a b : ℤ) :
    zetaPow u (a + b) = zetaPow u a * zetaPow u b := by
  unfold zetaPow
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Negation in the exponent corresponds to inversion: `ζ_u^(-k) = (ζ_u^k)⁻¹`. -/
theorem zetaPow_neg (u : ℕ) (k : ℤ) :
    zetaPow u (-k) = (zetaPow u k)⁻¹ := by
  unfold zetaPow
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Subtraction in the exponent corresponds to division. -/
theorem zetaPow_sub (u : ℕ) (a b : ℤ) :
    zetaPow u (a - b) = zetaPow u a / zetaPow u b := by
  rw [sub_eq_add_neg, zetaPow_add, zetaPow_neg, div_eq_mul_inv]

/-- Natural-number power law `(ζ_u^a)^n = ζ_u^(a * n)`. -/
theorem zetaPow_pow (u : ℕ) (a : ℤ) (n : ℕ) :
    (zetaPow u a) ^ n = zetaPow u (a * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← zetaPow_add]
      congr 1
      push_cast
      ring

/-- Every root of unity `ζ_u^k` has unit complex norm. -/
@[simp] theorem zetaPow_norm (u : ℕ) (k : ℤ) : ‖zetaPow u k‖ = 1 := by
  unfold zetaPow
  exact Complex.norm_exp_ofReal_mul_I _

/-- `zetaPow u k` is never zero. -/
theorem zetaPow_ne_zero (u : ℕ) (k : ℤ) : zetaPow u k ≠ 0 := by
  unfold zetaPow
  exact Complex.exp_ne_zero _

/-- Scaling both modulus and exponent by `c > 0` leaves `zetaPow` unchanged. -/
theorem zetaPow_mul_scale {u c : ℕ} (hc : c ≠ 0) (k : ℤ) :
    zetaPow (u * c) (k * c) = zetaPow u k := by
  unfold zetaPow
  congr 2
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  push_cast
  field_simp [hc']

/-- Scaling on the left: `zetaPow (c * u) (c * k) = zetaPow u k` for `c ≠ 0`. -/
theorem zetaPow_scale_mul {u c : ℕ} (hc : c ≠ 0) (k : ℤ) :
    zetaPow (c * u) (c * k) = zetaPow u k := by
  rw [mul_comm c u, mul_comm (c : ℤ) k]
  exact zetaPow_mul_scale hc k

/-- Periodicity in the exponent modulo `u`: `ζ_u^(k + u) = ζ_u^k` for `u ≠ 0`. -/
theorem zetaPow_add_mod {u : ℕ} (hu : u ≠ 0) (k : ℤ) :
    zetaPow u (k + u) = zetaPow u k := by
  rw [zetaPow_add]
  have h1 : zetaPow u (u : ℤ) = 1 := by
    unfold zetaPow
    have hu' : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu
    have harg : (2 * Real.pi * ((u : ℤ) : ℝ) / (u : ℝ) : ℝ) * Complex.I =
        2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hu']
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  rw [h1, mul_one]

/-- Exponent congruence modulo `u`: if `a ≡ b [ZMOD u]` (`u ≠ 0`) then `ζ_u^a = ζ_u^b`. -/
theorem zetaPow_eq_of_modEq {u : ℕ} (hu : u ≠ 0) {a b : ℤ}
    (h : a ≡ b [ZMOD (u : ℤ)]) : zetaPow u a = zetaPow u b := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
  have hab : b = a + (u : ℤ) * m := by linarith
  rw [hab, zetaPow_add]
  have h1 : zetaPow u ((u : ℤ) * m) = 1 := by
    unfold zetaPow
    have hu' : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu
    have harg : (2 * Real.pi * (((u : ℤ) * m : ℤ) : ℝ) / (u : ℝ) : ℝ) * Complex.I =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hu']
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h1, mul_one]

/-- Exact characterization of `ζ_u^k = 1`: for `u > 0`, `ζ_u^k = 1 ↔ (u : ℤ) ∣ k`. -/
theorem zetaPow_eq_one_iff {u : ℕ} (hu : 0 < u) (k : ℤ) :
    zetaPow u k = 1 ↔ (u : ℤ) ∣ k := by
  constructor
  · intro h
    unfold zetaPow at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hu' : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hu)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hre : (2 * Real.pi * (k : ℝ) / (u : ℝ) : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      have h1 : (((2 * Real.pi * (k : ℝ) / (u : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hm
      have h2 := mul_right_cancel₀ hI h1
      exact_mod_cast h2
    have hkm : (k : ℝ) = (u : ℝ) * (m : ℝ) := by
      have h3 : 2 * Real.pi * (k : ℝ) = (m : ℝ) * (2 * Real.pi) * (u : ℝ) :=
        (div_eq_iff hu').mp hre
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have h0 : 2 * Real.pi * ((k : ℝ) - (u : ℝ) * (m : ℝ)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2pi)
    have hkmZ : k = (u : ℤ) * m := by
      exact_mod_cast hkm
    exact ⟨m, hkmZ⟩
  · intro ⟨m, hm⟩
    rw [hm]
    have hmod : (u : ℤ) * m ≡ 0 [ZMOD (u : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_right _ _
    rw [zetaPow_eq_of_modEq (Nat.pos_iff_ne_zero.mp hu) hmod, zetaPow_zero]

/-- For `u = 2`, `ζ_2^k = (-1)^k` for every natural number `k`. -/
theorem zetaPow_two_nat (k : ℕ) : zetaPow 2 (k : ℤ) = (-1 : ℂ) ^ k := by
  have h1 : zetaPow 2 1 = -1 := by
    unfold zetaPow
    have harg : (2 * Real.pi * ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) * Complex.I =
        Real.pi * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_pi_mul_I
  have hp := zetaPow_pow 2 1 k
  simpa [h1] using hp.symm

/-- Half-turn identity: `ζ_{2D}^D = -1` for every `D > 0`. -/
theorem zetaPow_half {D : ℕ} (hD : D ≠ 0) : zetaPow (2 * D) D = -1 := by
  have h1 : zetaPow (2 * D) (D : ℤ) = zetaPow (2 * D) ((1 : ℤ) * (D : ℕ)) := by simp
  rw [h1, zetaPow_mul_scale hD 1]
  simpa using zetaPow_two_nat 1

/-- Euler cosine identity: `ζ_u^k + ζ_u^(-k) = 2 * cos (2πk / u)`. -/
theorem zetaPow_add_neg (u : ℕ) (k : ℤ) :
    zetaPow u k + zetaPow u (-k) = 2 * (Real.cos (2 * Real.pi * (k : ℝ) / (u : ℝ)) : ℂ) := by
  unfold zetaPow
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (u : ℝ)
  have hneg : (2 * Real.pi * ((-k : ℤ) : ℝ) / (u : ℝ) : ℝ) = -θ := by
    dsimp only [θ]; push_cast; ring
  rw [hneg, Complex.ofReal_cos, Complex.cos]
  have h1 : (((-θ : ℝ) : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by push_cast; ring
  rw [h1]
  ring

/-- Half-angle factorization `1 + ζ_u^(-k) = 2 * cos (πk / u) * ζ_{2u}^(-k)` for `u ≠ 0`. -/
theorem one_add_zetaPow_neg {u : ℕ} (hu : u ≠ 0) (k : ℤ) :
    1 + zetaPow u (-k) =
      2 * (Real.cos (Real.pi * (k : ℝ) / (u : ℝ)) : ℂ) * zetaPow (2 * u) (-k) := by
  have h1 : (1 : ℂ) = zetaPow (2 * u) k * zetaPow (2 * u) (-k) := by
    rw [← zetaPow_add, add_neg_cancel, zetaPow_zero]
  have h2 : zetaPow u (-k) = zetaPow (2 * u) (-k) * zetaPow (2 * u) (-k) := by
    rw [← zetaPow_add]
    have hmul : -k + -k = (-k) * (2 : ℕ) := by push_cast; ring
    rw [hmul, mul_comm 2 u, zetaPow_mul_scale (by decide : (2 : ℕ) ≠ 0)]
  rw [h1, h2, ← add_mul, zetaPow_add_neg]
  have harg : 2 * Real.pi * (k : ℝ) / ((2 * u : ℕ) : ℝ) = Real.pi * (k : ℝ) / (u : ℝ) := by
    push_cast; field_simp
  rw [harg]

/-- Orthogonality of `u`-th roots of unity:
`∑ k ∈ range u, ζ_u^(a * k) = if (u : ℤ) ∣ a then u else 0`. -/
theorem sum_zetaPow_orthog {u : ℕ} (hu : 0 < u) (a : ℤ) :
    ∑ k ∈ Finset.range u, zetaPow u (a * (k : ℤ)) =
      if (u : ℤ) ∣ a then (u : ℂ) else 0 := by
  have hrew : ∀ k ∈ Finset.range u, zetaPow u (a * (k : ℤ)) = (zetaPow u a) ^ k := fun k _ =>
    (zetaPow_pow u a k).symm
  rw [Finset.sum_congr rfl hrew]
  by_cases hdvd : (u : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    have h1 : zetaPow u a = 1 := (zetaPow_eq_one_iff hu a).mpr hdvd
    simp [h1]
  · simp only [hdvd, ↓reduceIte]
    have hne : zetaPow u a ≠ 1 := fun h => hdvd ((zetaPow_eq_one_iff hu a).mp h)
    rw [geom_sum_eq hne, zetaPow_pow]
    have hpow : zetaPow u (a * (u : ℕ)) = 1 := by
      rw [zetaPow_eq_one_iff hu]
      exact ⟨a, by ring⟩
    rw [hpow, sub_self, zero_div]

/-- Hamming weight `|x|` of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

/-- Hamming weight is at most `n`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Exact count of Boolean inputs of Hamming weight `k`: `|{x ∈ {0,1}^n : |x| = k}| = C(n, k)`. -/
theorem card_hammingWeight_eq_choose (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k)).card = Nat.choose n k := by
  let S := Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k)
  let T := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i => x i = true)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx.2⟩
    · intro x _ y _ hxy
      funext i
      have hi : (x i = true) ↔ (y i = true) := by
        simpa [Finset.ext_iff] using congrFun (congrArg Membership.mem hxy) i
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWeight
        have hfilt : Finset.univ.filter (fun i : Fin n => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [hfilt, hs.2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Definition 1.1 (`corrComplex`):** Complex exponential-sum correlation between an integer-valued
function `t` (evaluated modulo `p`) and `Mod_q` on `n` Boolean variables:
`γ(t, n, p, q) = (1 / 2^n) * ∑_{x ∈ {0,1}^n} ζ_q^{|x|} * ζ_p^{t(x)}`. -/
noncomputable def corrComplex (n p q : ℕ) (t : (Fin n → Bool) → ℤ) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ *
    ∑ x : Fin n → Bool, zetaPow q (hammingWeight x) * zetaPow p (t x)

/-- Symmetric correlation `corrSym r n p q` of a Hamming-weight function `r : ℕ → ℤ` mod `p` against
`Mod_q` on `n` variables: `(1 / 2^n) * ∑_{k=0}^n C(n, k) * ζ_q^k * ζ_p^{r(k)}`. -/
noncomputable def corrSym (r : ℕ → ℤ) (n p q : ℕ) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ *
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * zetaPow q k * zetaPow p (r k)

/-- If `t(x)` depends only on `hammingWeight x` via `r`, then `corrComplex` reduces to `corrSym`. -/
theorem corrComplex_sym (n p q : ℕ) (r : ℕ → ℤ) :
    corrComplex n p q (fun x => r (hammingWeight x)) = corrSym r n p q := by
  unfold corrComplex corrSym
  congr 1
  have hpart :
      ∑ x : Fin n → Bool, zetaPow q (hammingWeight x) * zetaPow p (r (hammingWeight x)) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k),
          zetaPow q (hammingWeight x) * zetaPow p (r (hammingWeight x)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWeight) (t := Finset.range (n + 1))]
    intro x _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x))
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k),
      zetaPow q (hammingWeight x) * zetaPow p (r (hammingWeight x)) =
      zetaPow q k * zetaPow p (r k) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [hx.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_hammingWeight_eq_choose, nsmul_eq_mul]
  ring

/-- Additive evaluation of a degree-`≤ d` symmetric polynomial `∑_{j=0}^d c_j C(k, j)` on Hamming
weight `k`. -/
def elemSymVal (d : ℕ) (c : Fin (d + 1) → ℤ) (k : ℕ) : ℤ :=
  ∑ j : Fin (d + 1), c j * (Nat.choose k j.1 : ℤ)

/-- Evaluation of a degree-`≤ d` symmetric polynomial on a Boolean vector `x : Fin n → Bool`. -/
def symPolyEval (n d : ℕ) (c : Fin (d + 1) → ℤ) (x : Fin n → Bool) : ℤ :=
  elemSymVal d c (hammingWeight x)

/-- Adding a constant `c₀` to `t` rotates `corrComplex` by `ζ_p^{c₀}`, preserving `‖corrComplex‖`. -/
theorem corrComplex_add_const (n p q : ℕ) (t : (Fin n → Bool) → ℤ) (c₀ : ℤ) :
    corrComplex n p q (fun x => t x + c₀) = zetaPow p c₀ * corrComplex n p q t := by
  unfold corrComplex
  have hsum : ∑ x : Fin n → Bool, zetaPow q (hammingWeight x) * zetaPow p (t x + c₀) =
      zetaPow p c₀ * ∑ x : Fin n → Bool, zetaPow q (hammingWeight x) * zetaPow p (t x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zetaPow_add]
    ring
  rw [hsum]
  ring

/-- Correlation multiplicativity across two disjoint variable blocks `Fin n₁` and `Fin n₂`:
summing independent polynomials `t₁` and `t₂` multiplies their correlations. -/
theorem corrComplex_sum_blocks (n₁ n₂ p q : ℕ)
    (t₁ : (Fin n₁ → Bool) → ℤ) (t₂ : (Fin n₂ → Bool) → ℤ) :
    corrComplex (n₁ + n₂) p q
      (fun x => t₁ (fun i => x (Fin.castAdd n₂ i)) + t₂ (fun j => x (Fin.natAdd n₁ j))) =
    corrComplex n₁ p q t₁ * corrComplex n₂ p q t₂ := by
  unfold corrComplex
  let e : (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hwt : ∀ x : Fin (n₁ + n₂) → Bool,
      hammingWeight x =
        hammingWeight (fun i : Fin n₁ => x (Fin.castAdd n₂ i)) +
        hammingWeight (fun j : Fin n₂ => x (Fin.natAdd n₁ j)) := by
    intro x
    unfold hammingWeight
    let S₁ := (Finset.univ.filter (fun i : Fin n₁ => x (Fin.castAdd n₂ i) = true)).map
      ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩
    let S₂ := (Finset.univ.filter (fun j : Fin n₂ => x (Fin.natAdd n₁ j) = true)).map
      ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at ha1 ha2
      obtain ⟨i, _, rfl⟩ := ha1
      obtain ⟨j, _, hj⟩ := ha2
      have h1 : (Fin.castAdd n₂ i).1 < n₁ := i.2
      have h2 : n₁ ≤ (Fin.natAdd n₁ j).1 := Nat.le_add_right n₁ j.1
      rw [← hj] at h1
      omega
    have hunion : Finset.univ.filter (fun k : Fin (n₁ + n₂) => x k = true) = S₁ ∪ S₂ := by
      ext k
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        by_cases hk : k.1 < n₁
        · left; exact ⟨⟨k.1, hk⟩, by simpa using hx, Fin.ext rfl⟩
        · right
          refine ⟨⟨k.1 - n₁, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          have hfe : Fin.natAdd n₁ ⟨k.1 - n₁, by omega⟩ = k := Fin.ext (by dsimp; omega)
          rwa [hfe]
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hsum :
      ∑ x : Fin (n₁ + n₂) → Bool,
        zetaPow q (hammingWeight x) *
          zetaPow p (t₁ (fun i => x (Fin.castAdd n₂ i)) + t₂ (fun j => x (Fin.natAdd n₁ j))) =
      (∑ x₁ : Fin n₁ → Bool, zetaPow q (hammingWeight x₁) * zetaPow p (t₁ x₁)) *
      (∑ x₂ : Fin n₂ → Bool, zetaPow q (hammingWeight x₂) * zetaPow p (t₂ x₂)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have he1 : (e x).1 = fun i => x (Fin.castAdd n₂ i) := by
      funext i; simp [e, finSumFinEquiv]
    have he2 : (e x).2 = fun j => x (Fin.natAdd n₁ j) := by
      funext j; simp [e, finSumFinEquiv]
    rw [he1, he2, hwt x]
    push_cast
    rw [zetaPow_add, zetaPow_add]
    ring
  rw [hsum, pow_add, mul_inv]
  ring

/-- Conditional Boolean correlation `C(f, g) = Pr[f = 1 | g = 1] - Pr[f = 1 | g = 0]`
(Appendix A, Eq. 21) for `f(x) = [t(x) ≢ 0 (mod p)]` and `g(x) = [|x| ≢ 0 (mod q)]`. -/
noncomputable def condBoolCorr (n p q : ℕ) (t : (Fin n → Bool) → ℤ) : ℝ :=
  let N1 : ℝ := (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % q ≠ 0)).card
  let N0 : ℝ := (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % q = 0)).card
  let F1 : ℝ := (Finset.univ.filter (fun x : Fin n → Bool =>
    t x % (p : ℤ) ≠ 0 ∧ hammingWeight x % q ≠ 0)).card
  let F0 : ℝ := (Finset.univ.filter (fun x : Fin n → Bool =>
    t x % (p : ℤ) ≠ 0 ∧ hammingWeight x % q = 0)).card
  F1 / N1 - F0 / N0

/-- Exact orthogonality indicator for `t(x) ≢ 0 (mod p)`:
`if t % p ≠ 0 then 1 else 0 = (p - 1)/p - (1/p) ∑_{a=1}^{p-1} ζ_p^{a t}` (fixing L2673 `p - 1`). -/
theorem indicator_mod_ne_zero {p : ℕ} (hp : 0 < p) (v : ℤ) :
    (if v % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) =
      1 - ((p : ℂ))⁻¹ * ∑ a ∈ Finset.range p, zetaPow p (v * (a : ℤ)) := by
  rw [sum_zetaPow_orthog hp v]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have hdvd : (p : ℤ) ∣ v ↔ v % (p : ℤ) = 0 := Int.dvd_iff_emod_eq_zero
  by_cases h0 : v % (p : ℤ) = 0
  · have hnot : ¬ (v % (p : ℤ) ≠ 0) := not_not.mpr h0
    have hd : (p : ℤ) ∣ v := hdvd.mpr h0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_true hd),
      inv_mul_cancel₀ hp', sub_self]
  · have hne : v % (p : ℤ) ≠ 0 := h0
    have hnd : ¬ ((p : ℤ) ∣ v) := fun h => h0 (hdvd.mp h)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_right_of_eq_false _ _ (eq_false hnd),
      mul_zero, sub_zero]

/-- **Appendix A Exact Parity Identity (Repaired Eq. 22 for `q = 2`, fixing `m - 1 -> p - 1` at
L2673 and restoring the `1/p` factor):** For every `n ≥ 1` and `p ≥ 2`,
`(condBoolCorr n p 2 t : ℂ) = (2 / p) * ∑_{a = 1}^{p - 1} corrComplex n p 2 (fun x => a * t x)`. -/
theorem appA_parity_condCorr_eq_sum {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (t : (Fin n → Bool) → ℤ) :
    (condBoolCorr n p 2 t : ℂ) =
      (2 / (p : ℂ)) *
        ∑ a ∈ Finset.Ico 1 p, corrComplex n p 2 (fun x => (a : ℤ) * t x) := by
  have hp0 : 0 < p := by omega
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- For `q = 2` and `n ≥ 1`, exactly half (`2^(n-1)`) of `{0,1}^n` have even/odd Hamming weight.
  have hsum_alt : ∑ x : Fin n → Bool, (-1 : ℂ) ^ hammingWeight x = 0 := by
    have h1 := corrComplex_sym n 1 2 (fun _ => 0)
    unfold corrComplex corrSym at h1
    have h2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * zetaPow 2 k * zetaPow 1 0 = 0 := by
      have hb := add_pow (-1 : ℂ) (1 : ℂ) n
      simp only [neg_add_cancel, zero_pow (by omega : n ≠ 0), one_pow, mul_one] at hb
      have hcongr : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * zetaPow 2 k * zetaPow 1 0 =
          ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zetaPow_zero, mul_one, zetaPow_two_nat, mul_comm]
      rw [hcongr, ← hb]
    have h2n : ((2 : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (by norm_num))
    rw [h2, mul_zero] at h1
    have h3 : ∑ x : Fin n → Bool, zetaPow 2 (hammingWeight x) * zetaPow 1 0 = 0 :=
      (mul_eq_zero.mp h1).resolve_left h2n
    simpa [zetaPow_zero, zetaPow_two_nat] using h3
  have hcard_tot : (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0)).card +
      (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0)).card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun x => hammingWeight x % 2 = 0)
    simpa [Fintype.card_bool, Fintype.card_fin] using h
  have hcard_diff :
      ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0)).card : ℂ) -
      ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0)).card : ℂ) = 0 := by
    have hs : ∑ x : Fin n → Bool, (-1 : ℂ) ^ hammingWeight x =
        ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0)).card : ℂ) -
        ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0)).card : ℂ) := by
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
        (fun x => hammingWeight x % 2 = 0) (fun x => (-1 : ℂ) ^ hammingWeight x)).symm
      rw [hsp]
      have hev : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0),
          (-1 : ℂ) ^ hammingWeight x =
          ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0)).card : ℂ) := by
        have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0),
            (-1 : ℂ) ^ hammingWeight x = 1 := by
          intro x hx
          rw [Finset.mem_filter] at hx
          exact Even.neg_one_pow (Nat.even_iff.mpr hx.2)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hod : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0),
          (-1 : ℂ) ^ hammingWeight x =
          -((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0)).card : ℂ) := by
        have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0),
            (-1 : ℂ) ^ hammingWeight x = -1 := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hmod1 : hammingWeight x % 2 = 1 := by omega
          exact Odd.neg_one_pow (Nat.odd_iff.mpr hmod1)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hev, hod, sub_eq_add_neg]
    rw [← hs, hsum_alt]
  have hN0 : ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0)).card : ℂ) =
      (2 : ℂ) ^ n / 2 := by
    have hsumC : ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0)).card : ℂ) +
        ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0)).card : ℂ) =
        (2 : ℂ) ^ n := by exact_mod_cast hcard_tot
    linear_combination (hsumC + hcard_diff) / 2
  have hN1 : ((Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0)).card : ℂ) =
      (2 : ℂ) ^ n / 2 := by
    linear_combination hN0 - hcard_diff
  -- Expand LHS in terms of `-2 * 2^{-n} * ∑_x 1[t(x) % p ≠ 0] * (-1)^{|x|}`.
  have hLHS : (condBoolCorr n p 2 t : ℂ) =
      -(2 : ℂ) * ((2 : ℂ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool,
          (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x := by
    unfold condBoolCorr
    push_cast
    rw [hN0, hN1]
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hf : ∑ x : Fin n → Bool,
        (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x =
      ((Finset.univ.filter (fun x : Fin n → Bool =>
        t x % (p : ℤ) ≠ 0 ∧ hammingWeight x % 2 = 0)).card : ℂ) -
      ((Finset.univ.filter (fun x : Fin n → Bool =>
        t x % (p : ℤ) ≠ 0 ∧ hammingWeight x % 2 ≠ 0)).card : ℂ) := by
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
        (fun x => hammingWeight x % 2 = 0)
        (fun x => (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x)).symm
      rw [hsp]
      have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0),
          (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x =
          ((Finset.univ.filter (fun x : Fin n → Bool =>
            t x % (p : ℤ) ≠ 0 ∧ hammingWeight x % 2 = 0)).card : ℂ) := by
        have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 = 0),
            (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x =
            if t x % (p : ℤ) ≠ 0 then 1 else 0 := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Even.neg_one_pow (Nat.even_iff.mpr hx.2), mul_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_boole, Finset.filter_filter]
        congr 2; ext x; simp [and_comm]
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0),
          (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x =
          -((Finset.univ.filter (fun x : Fin n → Bool =>
            t x % (p : ℤ) ≠ 0 ∧ hammingWeight x % 2 ≠ 0)).card : ℂ) := by
        have h2 : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 2 ≠ 0),
            (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x =
            -(if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hmod1 : hammingWeight x % 2 = 1 := by omega
          rw [Odd.neg_one_pow (Nat.odd_iff.mpr hmod1)]
          ring
        rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib, Finset.sum_boole, Finset.filter_filter]
        congr 3; ext x; simp [and_comm]
      rw [h0, h1, sub_eq_add_neg]
    rw [hf]
    field_simp [h2n]
    ring
  rw [hLHS]
  -- Substitute `indicator_mod_ne_zero` and swap finite sums.
  have hsub : ∑ x : Fin n → Bool,
      (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x =
      -((p : ℂ))⁻¹ * ∑ a ∈ Finset.Ico 1 p,
        ∑ x : Fin n → Bool, zetaPow 2 (hammingWeight x) * zetaPow p ((a : ℤ) * t x) := by
    have h1 : ∀ x : Fin n → Bool,
        (if t x % (p : ℤ) ≠ 0 then (1 : ℂ) else 0) * (-1 : ℂ) ^ hammingWeight x =
        (-1 : ℂ) ^ hammingWeight x -
          ((p : ℂ))⁻¹ * (-1 : ℂ) ^ hammingWeight x -
          ((p : ℂ))⁻¹ * ∑ a ∈ Finset.Ico 1 p,
            zetaPow 2 (hammingWeight x) * zetaPow p ((a : ℤ) * t x) := by
      intro x
      rw [indicator_mod_ne_zero hp0 (t x)]
      have hsplit : ∑ a ∈ Finset.range p, zetaPow p (t x * (a : ℤ)) =
          1 + ∑ a ∈ Finset.Ico 1 p, zetaPow p ((a : ℤ) * t x) := by
        have hr : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hr, Finset.sum_insert (by simp)]
        simp only [Nat.cast_zero, mul_zero, zetaPow_zero]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
      rw [hsplit, ← zetaPow_two_nat, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_alt]
    simp only [mul_zero, sub_zero, zero_sub]
    rw [Finset.sum_comm]
    ring
  rw [hsub]
  unfold corrComplex
  rw [← Finset.mul_sum]
  field_simp [hpC]

/-- For `p = 3` and `q = 2` (mod-3 polynomials vs. parity), `ζ_3^2 = conj(ζ_3)` reduces Appendix A's
conditional correlation directly to `(4 / 3) * Re(γ(t, n, 3, 2))` (TR12-160 §A). -/
theorem appA_p3_q2_condCorr {n : ℕ} (hn : 1 ≤ n) (t : (Fin n → Bool) → ℤ) :
    condBoolCorr n 3 2 t = (4 / 3 : ℝ) * (corrComplex n 3 2 t).re := by
  have hC := appA_parity_condCorr_eq_sum hn (by omega : 2 ≤ 3) t
  have hico : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  rw [hico, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hC
  have hconj : corrComplex n 3 2 (fun x => (2 : ℤ) * t x) =
      starRingEnd ℂ (corrComplex n 3 2 t) := by
    unfold corrComplex
    rw [map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    have hz2 : starRingEnd ℂ (zetaPow 2 (hammingWeight x)) = zetaPow 2 (hammingWeight x) := by
      rw [zetaPow_two_nat, map_pow, map_neg, map_one]
    have hz3 : starRingEnd ℂ (zetaPow 3 (t x)) = zetaPow 3 ((2 : ℤ) * t x) := by
      have hstar : starRingEnd ℂ (zetaPow 3 (t x)) = zetaPow 3 (-t x) := by
        unfold zetaPow
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      rw [hstar]
      apply zetaPow_eq_of_modEq (by decide : (3 : ℕ) ≠ 0)
      rw [Int.modEq_iff_dvd]
      exact ⟨t x, by ring⟩
    rw [hz2, hz3]
  have h1 : (fun x => ((1 : ℕ) : ℤ) * t x) = t := by funext x; simp
  have h2 : (fun x => ((2 : ℕ) : ℤ) * t x) = fun x => (2 : ℤ) * t x := rfl
  rw [h1, h2, hconj, Complex.add_conj] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hdiv : ((2 : ℂ) / ((3 : ℕ) : ℂ)).re = 2 / 3 := by norm_num
  rw [hdiv] at hre
  linarith

/-! ## Section 2: Inline Lemma 2.2 (`[Gre99, Lem 2.6]`) & Lemma 2.1 (Spectral Formulation) -/

/-- Spectral Fourier-like sum `σ^(ℓ) = ∑_{k=0}^{qD-1} ζ_q^k ζ_p^{r(k)} ζ_{qD}^{kℓ}` (Eq. 11). -/
noncomputable def sigmaCoeff (p q D : ℕ) (r : ℕ → ℤ) (ℓ : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (q * D),
    zetaPow q k * zetaPow p (r k) * zetaPow (q * D) ((k : ℤ) * (ℓ : ℤ))

/-- **Lemma 2.2 (Part 1 — Inlined `[Gre99, Lem 2.6]`, Eq. 10):** For any `q, D ≥ 1`, `p ≥ 1`, and
function `r : ℕ → ℤ` periodic modulo `p` with period `D`,
`corrSym r n p q = (1 / (2^n * q * D)) * ∑_{ℓ=0}^{qD - 1} (1 + ζ_{qD}^{-ℓ})^n * σ^(ℓ)`. -/
theorem gkv12_lem2_2_green99 {p q D : ℕ} (hp : p ≠ 0) (hq : 0 < q) (hD : 0 < D)
    (n : ℕ) (r : ℕ → ℤ) (hper : ∀ k, r (k + D) ≡ r k [ZMOD (p : ℤ)]) :
    corrSym r n p q =
      ((2 : ℂ) ^ n * ((q * D : ℕ) : ℂ))⁻¹ *
        ∑ ℓ ∈ Finset.range (q * D),
          (1 + zetaPow (q * D) (-(ℓ : ℤ))) ^ n * sigmaCoeff p q D r ℓ := by
  have hqD : 0 < q * D := Nat.mul_pos hq hD
  have hqD_ne : q * D ≠ 0 := Nat.pos_iff_ne_zero.mp hqD
  have hper_mul : ∀ m k, r (k + m * D) ≡ r k [ZMOD (p : ℤ)] := by
    intro m
    induction m with
    | zero => intro k; simp [Int.ModEq.refl]
    | succ m ih =>
        intro k
        have hstep : k + (m + 1) * D = (k + m * D) + D := by ring
        rw [hstep]
        exact (hper (k + m * D)).trans (ih k)
  have hper_mod : ∀ j, r (j % (q * D)) ≡ r j [ZMOD (p : ℤ)] := by
    intro j
    have hdiv := (Nat.mod_add_div j (q * D)).symm
    have hrew : j = j % (q * D) + (q * (j / (q * D))) * D := by
      calc j = j % (q * D) + q * D * (j / (q * D)) := hdiv
        _ = j % (q * D) + q * (j / (q * D)) * D := by ring
    conv_rhs => rw [hrew]
    exact (hper_mul (q * (j / (q * D))) (j % (q * D))).symm
  -- Expand `(1 + ζ_{qD}^{-ℓ})^n` by the binomial theorem and exchange summations.
  have hsum :
      ∑ ℓ ∈ Finset.range (q * D),
        (1 + zetaPow (q * D) (-(ℓ : ℤ))) ^ n * sigmaCoeff p q D r ℓ =
      ((q * D : ℕ) : ℂ) *
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * zetaPow q j * zetaPow p (r j) := by
    have hexp : ∀ ℓ ∈ Finset.range (q * D),
        (1 + zetaPow (q * D) (-(ℓ : ℤ))) ^ n * sigmaCoeff p q D r ℓ =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (q * D),
          (Nat.choose n j : ℂ) * zetaPow q k * zetaPow p (r k) *
            zetaPow (q * D) (((k : ℤ) - (j : ℤ)) * (ℓ : ℤ)) := by
      intro ℓ _
      have hb := add_pow (zetaPow (q * D) (-(ℓ : ℤ))) 1 n
      rw [add_comm] at hb
      simp only [one_pow, mul_one] at hb
      rw [hb, sigmaCoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zetaPow_pow]
      have hcomb : zetaPow (q * D) (-(ℓ : ℤ) * (j : ℕ)) * zetaPow (q * D) ((k : ℤ) * (ℓ : ℤ)) =
          zetaPow (q * D) (((k : ℤ) - (j : ℤ)) * (ℓ : ℤ)) := by
        rw [← zetaPow_add]
        congr 1; ring
      calc zetaPow (q * D) (-(ℓ : ℤ) * ↑j) * ↑(n.choose j) *
            (zetaPow q ↑k * zetaPow p (r k) * zetaPow (q * D) (↑k * ↑ℓ))
          = ↑(n.choose j) * zetaPow q ↑k * zetaPow p (r k) *
            (zetaPow (q * D) (-(ℓ : ℤ) * ↑j) * zetaPow (q * D) (↑k * ↑ℓ)) := by ring
        _ = ↑(n.choose j) * zetaPow q ↑k * zetaPow p (r k) *
            zetaPow (q * D) (((k : ℤ) - (j : ℤ)) * (ℓ : ℤ)) := by rw [hcomb]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have horth : ∀ k ∈ Finset.range (q * D),
        ∑ ℓ ∈ Finset.range (q * D),
          (Nat.choose n j : ℂ) * zetaPow q k * zetaPow p (r k) *
            zetaPow (q * D) (((k : ℤ) - (j : ℤ)) * (ℓ : ℤ)) =
        if k = j % (q * D) then
          ((q * D : ℕ) : ℂ) * ((Nat.choose n j : ℂ) * zetaPow q k * zetaPow p (r k))
        else 0 := by
      intro k hk
      rw [← Finset.mul_sum, sum_zetaPow_orthog hqD ((k : ℤ) - (j : ℤ))]
      have hiff : ((q * D : ℕ) : ℤ) ∣ ((k : ℤ) - (j : ℤ)) ↔ k = j % (q * D) := by
        rw [Finset.mem_range] at hk
        constructor
        · intro hdvd
          have hmod : (k : ℤ) % ((q * D : ℕ) : ℤ) = (j : ℤ) % ((q * D : ℕ) : ℤ) :=
            (Int.modEq_iff_dvd.mpr (dvd_neg.mp (by simpa [neg_sub] using hdvd)))
          have hk1 : (k : ℤ) % ((q * D : ℕ) : ℤ) = (k : ℤ) := by
            exact_mod_cast Nat.mod_eq_of_lt hk
          rw [hk1] at hmod
          exact_mod_cast hmod
        · intro hkj
          rw [hkj]
          refine ⟨-(j / (q * D) : ℤ), ?_⟩
          have hd := Nat.mod_add_div j (q * D)
          have hdZ : ((j % (q * D) : ℕ) : ℤ) + ((q * D : ℕ) : ℤ) * ((j / (q * D) : ℕ) : ℤ) =
              (j : ℤ) := by exact_mod_cast hd
          push_cast at hdZ ⊢
          linarith
      by_cases hkj : k = j % (q * D)
      · have hd := hiff.mpr hkj
        simp only [hd, ↓reduceIte]
        simp only [hkj, ↓reduceIte]; ring
      · have hnd : ¬ (((q * D : ℕ) : ℤ) ∣ (k : ℤ) - (j : ℤ)) := fun h => hkj (hiff.mp h)
        simp only [hnd, ↓reduceIte]
        simp only [hkj, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' (Finset.range (q * D)) (j % (q * D))]
    have hmem : j % (q * D) ∈ Finset.range (q * D) := Finset.mem_range.mpr (Nat.mod_lt j hqD)
    simp only [hmem, ↓reduceIte]
    have hzq : zetaPow q ((j % (q * D) : ℕ) : ℤ) = zetaPow q (j : ℤ) := by
      apply zetaPow_eq_of_modEq (Nat.pos_iff_ne_zero.mp hq)
      have hd := Nat.mod_add_div j (q * D)
      rw [Int.modEq_iff_dvd]
      refine ⟨(D * (j / (q * D)) : ℤ), ?_⟩
      have hdZ : ((j % (q * D) : ℕ) : ℤ) + ((q * D : ℕ) : ℤ) * ((j / (q * D) : ℕ) : ℤ) =
          (j : ℤ) := by exact_mod_cast hd
      push_cast at hdZ ⊢
      linarith
    have hzp : zetaPow p (r (j % (q * D))) = zetaPow p (r j) :=
      zetaPow_eq_of_modEq hp (hper_mod j)
    rw [hzq, hzp]
  unfold corrSym
  rw [hsum]
  have hqDC : ((q * D : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqD_ne
  rw [mul_inv]
  field_simp [hqDC]

/-- **Lemma 2.2 (Part 2 — Support Criterion):** If `r` has period `D` modulo `p` and `¬ (q ∣ ℓ + D)`,
then `sigmaCoeff p q D r ℓ = 0`. -/
theorem sigmaCoeff_eq_zero_of_not_dvd {p q D : ℕ} (hp : p ≠ 0) (hq : 0 < q) (hD : 0 < D)
    (r : ℕ → ℤ) (hper : ∀ k, r (k + D) ≡ r k [ZMOD (p : ℤ)]) (ℓ : ℕ)
    (hndvd : ¬ (q ∣ ℓ + D)) : sigmaCoeff p q D r ℓ = 0 := by
  have hper_mul : ∀ m k, r (k + m * D) ≡ r k [ZMOD (p : ℤ)] := by
    intro m
    induction m with
    | zero => intro k; simp [Int.ModEq.refl]
    | succ m ih =>
        intro k
        have hstep : k + (m + 1) * D = (k + m * D) + D := by ring
        rw [hstep]
        exact (hper (k + m * D)).trans (ih k)
  unfold sigmaCoeff
  -- Partition `range (q * D)` into `m ∈ range q` and `j ∈ range D` with `k = j + m * D`.
  have hpart :
      ∑ k ∈ Finset.range (q * D),
        zetaPow q k * zetaPow p (r k) * zetaPow (q * D) ((k : ℤ) * (ℓ : ℤ)) =
      ∑ m ∈ Finset.range q, ∑ j ∈ Finset.range D,
        zetaPow q (j + m * D : ℕ) * zetaPow p (r (j + m * D)) *
          zetaPow (q * D) (((j + m * D : ℕ) : ℤ) * (ℓ : ℤ)) := by
    have hmul_sum : ∀ (M : ℕ) (g : ℕ → ℂ),
        ∑ k ∈ Finset.range (M * D), g k =
          ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range D, g (j + m * D) := by
      intro M g
      induction M with
      | zero => simp
      | succ M ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_comm]
    exact hmul_sum q (fun k => zetaPow q k * zetaPow p (r k) * zetaPow (q * D) ((k : ℤ) * (ℓ : ℤ)))
  rw [hpart]
  have hfact : ∀ m ∈ Finset.range q, ∀ j ∈ Finset.range D,
      zetaPow q (j + m * D : ℕ) * zetaPow p (r (j + m * D)) *
        zetaPow (q * D) (((j + m * D : ℕ) : ℤ) * (ℓ : ℤ)) =
      zetaPow q (((ℓ + D : ℕ) : ℤ) * (m : ℤ)) *
        (zetaPow q j * zetaPow p (r j) * zetaPow (q * D) ((j : ℤ) * (ℓ : ℤ))) := by
    intro m _ j _
    rw [zetaPow_eq_of_modEq hp (hper_mul m j)]
    have hq1 : zetaPow q ((j + m * D : ℕ) : ℤ) = zetaPow q j * zetaPow q ((m : ℤ) * (D : ℤ)) := by
      push_cast; rw [zetaPow_add]
    have hq2 : zetaPow (q * D) (((j + m * D : ℕ) : ℤ) * (ℓ : ℤ)) =
        zetaPow (q * D) ((j : ℤ) * (ℓ : ℤ)) * zetaPow q ((m : ℤ) * (ℓ : ℤ)) := by
      have hexp : ((j + m * D : ℕ) : ℤ) * (ℓ : ℤ) =
          (j : ℤ) * (ℓ : ℤ) + ((m : ℤ) * (ℓ : ℤ)) * (D : ℕ) := by push_cast; ring
      rw [hexp, zetaPow_add, zetaPow_mul_scale (Nat.pos_iff_ne_zero.mp hD)]
    rw [hq1, hq2]
    have hcomb : zetaPow q ((m : ℤ) * (D : ℤ)) * zetaPow q ((m : ℤ) * (ℓ : ℤ)) =
        zetaPow q (((ℓ + D : ℕ) : ℤ) * (m : ℤ)) := by
      rw [← zetaPow_add]; congr 1; push_cast; ring
    calc zetaPow q ↑j * zetaPow q (↑m * ↑D) * zetaPow p (r j) *
          (zetaPow (q * D) (↑j * ↑ℓ) * zetaPow q (↑m * ↑ℓ))
        = (zetaPow q (↑m * ↑D) * zetaPow q (↑m * ↑ℓ)) *
          (zetaPow q ↑j * zetaPow p (r j) * zetaPow (q * D) (↑j * ↑ℓ)) := by ring
      _ = zetaPow q (↑(ℓ + D) * ↑m) *
          (zetaPow q ↑j * zetaPow p (r j) * zetaPow (q * D) (↑j * ↑ℓ)) := by rw [hcomb]
  have hsum2 :
      ∑ m ∈ Finset.range q, ∑ j ∈ Finset.range D,
        zetaPow q (j + m * D : ℕ) * zetaPow p (r (j + m * D)) *
          zetaPow (q * D) (((j + m * D : ℕ) : ℤ) * (ℓ : ℤ)) =
      (∑ m ∈ Finset.range q, zetaPow q (((ℓ + D : ℕ) : ℤ) * (m : ℤ))) *
      (∑ j ∈ Finset.range D,
        zetaPow q j * zetaPow p (r j) * zetaPow (q * D) ((j : ℤ) * (ℓ : ℤ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hfact m hm j hj
  rw [hsum2, sum_zetaPow_orthog hq ((ℓ + D : ℕ) : ℤ)]
  have hndvdZ : ¬ ((q : ℤ) ∣ ((ℓ + D : ℕ) : ℤ)) := by
    intro h
    exact hndvd (Int.ofNat_dvd.mp h)
  simp only [hndvdZ, ↓reduceIte, zero_mul]

/-- Leading and higher spectral eigenvalues `α_ℓ = cos (π ℓ / (2D))` (Eq. 7). -/
noncomputable def alphaSpec (D ℓ : ℕ) : ℝ :=
  Real.cos (Real.pi * (ℓ : ℝ) / (2 * (D : ℝ)))

/-- Complex spectral coefficient `β_ℓ = 2 ∑_{k=0}^{D-1} (-1)^k ζ_p^{r(k)} cos (πℓ(n - 2k)/(2D))`
(Eq. 8). -/
noncomputable def betaSpec (p D n ℓ : ℕ) (r : ℕ → ℤ) : ℂ :=
  2 * ∑ k ∈ Finset.range D,
    (-1 : ℂ) ^ k * zetaPow p (r k) *
      (Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)

/-- Set of odd indices `{1, 3, ..., D - 2}` strictly below `D`. -/
def oddLt (D : ℕ) : Finset ℕ :=
  (Finset.range D).filter (fun ℓ => ℓ % 2 = 1)

/-- **Lemma 2.1 (`gkv12_lem2_1_spectral_parity`, Eq. 6):** For every odd `D ≥ 1`, `n ≥ 1`, `p ≥ 1`,
and `D`-periodic `r : ℕ → ℤ` mod `p`, the parity correlation has the exact spectral expansion
`γ = (1 / D) * ∑_{ℓ ∈ oddLt D} α_ℓ^n * β_ℓ`. -/
theorem gkv12_lem2_1_spectral_parity {p D n : ℕ} (hp : p ≠ 0) (hD_odd : Odd D) (hn : 1 ≤ n)
    (r : ℕ → ℤ) (hper : ∀ k, r (k + D) ≡ r k [ZMOD (p : ℤ)]) :
    corrSym r n p 2 =
      ((D : ℂ))⁻¹ * ∑ ℓ ∈ oddLt D, (alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r := by
  have hD_pos : 0 < D := by obtain ⟨k, rfl⟩ := hD_odd; omega
  have hD_ne : D ≠ 0 := Nat.pos_iff_ne_zero.mp hD_pos
  have h2D_ne : 2 * D ≠ 0 := by omega
  rw [gkv12_lem2_2_green99 hp (by omega : 0 < 2) hD_pos n r hper]
  -- Drop even `ℓ` (where `σ^(ℓ) = 0`) and `ℓ = D` (where `(1 + ζ_{2D}^{-D})^n = 0` since `n ≥ 1`).
  let f : ℕ → ℂ := fun ℓ => (1 + zetaPow (2 * D) (-(ℓ : ℤ))) ^ n * sigmaCoeff p 2 D r ℓ
  have hzero_even : ∀ ℓ ∈ Finset.range (2 * D), ℓ % 2 = 0 → f ℓ = 0 := by
    intro ℓ _ hev
    have hndvd : ¬ (2 ∣ ℓ + D) := by obtain ⟨k, rfl⟩ := hD_odd; omega
    simp [f, sigmaCoeff_eq_zero_of_not_dvd hp (by omega) hD_pos r hper ℓ hndvd]
  have hzero_D : f D = 0 := by
    have h1 : zetaPow (2 * D) (-(D : ℤ)) = -1 := by
      rw [zetaPow_neg, zetaPow_half hD_ne]; norm_num
    simp [f, h1, zero_pow (by omega : n ≠ 0)]
  -- Pair `ℓ ∈ oddLt D` with `2D - ℓ`.
  have hpair : ∑ ℓ ∈ Finset.range (2 * D), f ℓ =
      ∑ ℓ ∈ oddLt D, (f ℓ + f (2 * D - ℓ)) := by
    let A := oddLt D
    let B := A.image (fun ℓ => 2 * D - ℓ)
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, oddLt, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hxA hxB
      obtain ⟨y, ⟨hy1, _⟩, hy2⟩ := hxB
      omega
    have hAB_sub : A ∪ B ⊆ Finset.range (2 * D) := by
      intro x hx
      simp only [A, B, oddLt, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image] at hx ⊢
      rcases hx with ⟨h1, _⟩ | ⟨y, ⟨h1, _⟩, rfl⟩ <;> omega
    have hcompl_zero : ∀ x ∈ Finset.range (2 * D), x ∉ A ∪ B → f x = 0 := by
      intro x hx hnot
      rw [Finset.mem_range] at hx
      by_cases hev : x % 2 = 0
      · exact hzero_even x (Finset.mem_range.mpr hx) hev
      · have hodd : x % 2 = 1 := by omega
        by_cases hxD : x = D
        · rw [hxD]; exact hzero_D
        · exfalso
          apply hnot
          by_cases hlt : x < D
          · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hodd⟩)
          · apply Finset.mem_union_right A
            refine Finset.mem_image.mpr ⟨2 * D - x, ?_, by omega⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            omega
    rw [← Finset.sum_subset hAB_sub hcompl_zero, Finset.sum_union hAB_disj]
    have hB : ∑ x ∈ B, f x = ∑ ℓ ∈ A, f (2 * D - ℓ) := by
      refine Finset.sum_image ?_
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      dsimp only at hab
      omega
    rw [hB, ← Finset.sum_add_distrib]
  rw [hpair]
  -- Evaluate each pair `f ℓ + f (2D - ℓ) = 2^n * 2 * α_ℓ^n * β_ℓ`.
  have hterm : ∀ ℓ ∈ oddLt D,
      f ℓ + f (2 * D - ℓ) = (2 : ℂ) ^ n * 2 * (alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r := by
    intro ℓ hℓ
    have hℓ_lt : ℓ < D := (Finset.mem_filter.mp hℓ).1 |> Finset.mem_range.mp
    have hℓ_odd : ℓ % 2 = 1 := (Finset.mem_filter.mp hℓ).2
    have hf1 : (1 + zetaPow (2 * D) (-(ℓ : ℤ))) ^ n =
        (2 : ℂ) ^ n * (alphaSpec D ℓ : ℂ) ^ n * zetaPow (4 * D) (-(n : ℤ) * (ℓ : ℤ)) := by
      rw [one_add_zetaPow_neg h2D_ne (ℓ : ℤ)]
      have harg : Real.pi * ((ℓ : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) = Real.pi * (ℓ : ℝ) / (2 * (D : ℝ)) := by
        push_cast; ring
      rw [harg, mul_pow, mul_pow, zetaPow_pow]
      have h4D : 2 * (2 * D) = 4 * D := by ring
      rw [h4D]
      congr 1; congr 1; ring
    have hf2 : (1 + zetaPow (2 * D) (-((2 * D - ℓ : ℕ) : ℤ))) ^ n =
        (2 : ℂ) ^ n * (alphaSpec D ℓ : ℂ) ^ n * zetaPow (4 * D) ((n : ℤ) * (ℓ : ℤ)) := by
      have hmod : zetaPow (2 * D) (-((2 * D - ℓ : ℕ) : ℤ)) = zetaPow (2 * D) (-(-(ℓ : ℤ))) := by
        apply zetaPow_eq_of_modEq h2D_ne
        rw [Int.modEq_iff_dvd]
        refine ⟨1, ?_⟩
        have hcast : ((2 * D - ℓ : ℕ) : ℤ) = ((2 * D : ℕ) : ℤ) - (ℓ : ℤ) := by omega
        rw [hcast]; ring
      rw [hmod, one_add_zetaPow_neg h2D_ne (-(ℓ : ℤ))]
      have harg : Real.pi * (((-(ℓ : ℤ)) : ℤ) : ℝ) / ((2 * D : ℕ) : ℝ) =
          -(Real.pi * (ℓ : ℝ) / (2 * (D : ℝ))) := by push_cast; ring
      rw [harg, Real.cos_neg, mul_pow, mul_pow, zetaPow_pow]
      have h4D : 2 * (2 * D) = 4 * D := by ring
      rw [h4D]
      congr 1; congr 1; ring
    have hsig_comb :
        zetaPow (4 * D) (-(n : ℤ) * (ℓ : ℤ)) * sigmaCoeff p 2 D r ℓ +
        zetaPow (4 * D) ((n : ℤ) * (ℓ : ℤ)) * sigmaCoeff p 2 D r (2 * D - ℓ) =
        2 * betaSpec p D n ℓ r := by
      unfold sigmaCoeff
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hinner : ∀ k ∈ Finset.range (2 * D),
          zetaPow (4 * D) (-(n : ℤ) * (ℓ : ℤ)) *
            (zetaPow 2 k * zetaPow p (r k) * zetaPow (2 * D) ((k : ℤ) * (ℓ : ℤ))) +
          zetaPow (4 * D) ((n : ℤ) * (ℓ : ℤ)) *
            (zetaPow 2 k * zetaPow p (r k) * zetaPow (2 * D) ((k : ℤ) * ((2 * D - ℓ : ℕ) : ℤ))) =
          2 * ((-1 : ℂ) ^ k * zetaPow p (r k) *
            (Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)) := by
        intro k _
        have h2D_to_4D : ∀ z : ℤ, zetaPow (2 * D) z = zetaPow (4 * D) (z * 2) := by
          intro z
          have h := zetaPow_mul_scale (u := 2 * D) (c := 2) (by decide) z
          simpa [show (2 * D) * 2 = 4 * D by ring] using h.symm
        have hcomp : zetaPow (2 * D) ((k : ℤ) * ((2 * D - ℓ : ℕ) : ℤ)) =
            zetaPow (2 * D) (-((k : ℤ) * (ℓ : ℤ))) := by
          apply zetaPow_eq_of_modEq h2D_ne
          rw [Int.modEq_iff_dvd]
          have hcast : ((2 * D - ℓ : ℕ) : ℤ) = (2 * D : ℤ) - (ℓ : ℤ) := by omega
          refine ⟨-(k : ℤ), ?_⟩
          rw [hcast]; push_cast; ring
        rw [hcomp, h2D_to_4D, h2D_to_4D, zetaPow_two_nat]
        have hA : zetaPow (4 * D) (-(n : ℤ) * (ℓ : ℤ)) *
            zetaPow (4 * D) ((k : ℤ) * (ℓ : ℤ) * 2) =
            zetaPow (4 * D) (-((ℓ : ℤ) * ((n : ℤ) - 2 * (k : ℤ)))) := by
          rw [← zetaPow_add]; congr 1; ring
        have hB : zetaPow (4 * D) ((n : ℤ) * (ℓ : ℤ)) *
            zetaPow (4 * D) (-((k : ℤ) * (ℓ : ℤ)) * 2) =
            zetaPow (4 * D) ((ℓ : ℤ) * ((n : ℤ) - 2 * (k : ℤ))) := by
          rw [← zetaPow_add]; congr 1; ring
        have hsum_cos := zetaPow_add_neg (4 * D) ((ℓ : ℤ) * ((n : ℤ) - 2 * (k : ℤ)))
        have harg : 2 * Real.pi * (((ℓ : ℤ) * ((n : ℤ) - 2 * (k : ℤ)) : ℤ) : ℝ) /
            ((4 * D : ℕ) : ℝ) =
            Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) := by
          push_cast; ring
        rw [harg] at hsum_cos
        calc zetaPow (4 * D) (-(n : ℤ) * ↑ℓ) *
              ((-1 : ℂ) ^ k * zetaPow p (r k) * zetaPow (4 * D) (↑k * ↑ℓ * 2)) +
            zetaPow (4 * D) (↑n * ↑ℓ) *
              ((-1 : ℂ) ^ k * zetaPow p (r k) * zetaPow (4 * D) (-(↑k * ↑ℓ) * 2))
            = (-1 : ℂ) ^ k * zetaPow p (r k) *
              (zetaPow (4 * D) (↑n * ↑ℓ) * zetaPow (4 * D) (-(↑k * ↑ℓ) * 2) +
               zetaPow (4 * D) (-(n : ℤ) * ↑ℓ) * zetaPow (4 * D) (↑k * ↑ℓ * 2)) := by ring
          _ = (-1 : ℂ) ^ k * zetaPow p (r k) *
              (zetaPow (4 * D) (↑ℓ * (↑n - 2 * ↑k)) +
               zetaPow (4 * D) (-(↑ℓ * (↑n - 2 * ↑k)))) := by rw [hA, hB]
          _ = 2 * ((-1 : ℂ) ^ k * zetaPow p (r k) *
              ↑(Real.cos (Real.pi * ↑ℓ * (↑n - 2 * ↑k) / (2 * ↑D)))) := by
                rw [hsum_cos]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      -- Split `range (2 * D) = range (D + D)` into two equal halves.
      rw [show 2 * D = D + D by ring, Finset.sum_range_add]
      have hhalf : ∀ k ∈ Finset.range D,
          (-1 : ℂ) ^ (D + k) * zetaPow p (r (D + k)) *
            (Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * ((D + k : ℕ) : ℝ)) / (2 * (D : ℝ))) : ℂ) =
          (-1 : ℂ) ^ k * zetaPow p (r k) *
            (Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) := by
        intro k _
        have hpow : (-1 : ℂ) ^ (D + k) = -((-1 : ℂ) ^ k) := by
          rw [pow_add, hD_odd.neg_one_pow]; ring
        have hr : zetaPow p (r (D + k)) = zetaPow p (r k) := by
          rw [add_comm D k]; exact zetaPow_eq_of_modEq hp (hper k)
        have hcos : Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * ((D + k : ℕ) : ℝ)) / (2 * (D : ℝ))) =
            -Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) := by
          have harg : Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * ((D + k : ℕ) : ℝ)) / (2 * (D : ℝ)) =
              Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) - (ℓ : ℝ) * Real.pi := by
            have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne
            push_cast; field_simp [hDR]; ring
          rw [harg]
          have hℓm : ∃ m : ℕ, ℓ = 2 * m + 1 := ⟨ℓ / 2, by omega⟩
          obtain ⟨m, hm⟩ := hℓm
          have harg2 : Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) - (ℓ : ℝ) * Real.pi =
              (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) - Real.pi) -
              (m : ℝ) * (2 * Real.pi) := by rw [hm]; push_cast; ring
          rw [harg2, sub_eq_add_neg]
          have hper2pi : Real.cos ((Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) -
              Real.pi) + -((m : ℝ) * (2 * Real.pi))) =
              Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) - Real.pi) := by
            have h1 := Real.cos_add_int_mul_two_pi
              (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) - Real.pi) (-(m : ℤ))
            simpa [neg_mul] using h1
          rw [hper2pi, Real.cos_sub_pi]
        rw [hpow, hr, hcos]
        push_cast; ring
      rw [Finset.sum_congr rfl hhalf]
      unfold betaSpec
      ring
    simp only [f]
    rw [hf1, hf2]
    calc (2 : ℂ) ^ n * ↑(alphaSpec D ℓ) ^ n * zetaPow (4 * D) (-(n : ℤ) * ↑ℓ) * sigmaCoeff p 2 D r ℓ +
          (2 : ℂ) ^ n * ↑(alphaSpec D ℓ) ^ n * zetaPow (4 * D) (↑n * ↑ℓ) *
            sigmaCoeff p 2 D r (2 * D - ℓ)
        = (2 : ℂ) ^ n * ↑(alphaSpec D ℓ) ^ n *
          (zetaPow (4 * D) (-(n : ℤ) * ↑ℓ) * sigmaCoeff p 2 D r ℓ +
           zetaPow (4 * D) (↑n * ↑ℓ) * sigmaCoeff p 2 D r (2 * D - ℓ)) := by ring
      _ = (2 : ℂ) ^ n * ↑(alphaSpec D ℓ) ^ n * (2 * betaSpec p D n ℓ r) := by rw [hsig_comb]
      _ = (2 : ℂ) ^ n * 2 * ↑(alphaSpec D ℓ) ^ n * betaSpec p D n ℓ r := by ring
  rw [Finset.sum_congr rfl hterm]
  have hpull : ∑ ℓ ∈ oddLt D, (2 : ℂ) ^ n * 2 * (alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r =
      (2 : ℂ) ^ n * 2 * ∑ ℓ ∈ oddLt D, (alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hpull]
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  push_cast
  field_simp [hDC, h2n]

/-- Uniform bound `‖β_ℓ‖ ≤ 2D` for every `r, p, D, n, ℓ`. -/
theorem betaSpec_norm_le (p D n ℓ : ℕ) (r : ℕ → ℤ) :
    ‖betaSpec p D n ℓ r‖ ≤ 2 * (D : ℝ) := by
  unfold betaSpec
  rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have hsum : ‖∑ k ∈ Finset.range D, (-1 : ℂ) ^ k * zetaPow p (r k) *
      (Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)‖ ≤ (D : ℝ) := by
    calc ‖∑ k ∈ Finset.range D, (-1 : ℂ) ^ k * zetaPow p (r k) *
          (Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)‖
        ≤ ∑ k ∈ Finset.range D, ‖(-1 : ℂ) ^ k * zetaPow p (r k) *
          (Real.cos (Real.pi * (ℓ : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              zetaPow_norm, one_mul, Complex.norm_real]
            exact Real.abs_cos_le_one _
      _ = (D : ℝ) := by simp
  linarith

/-- For `0 < ℓ < D`, `0 < alphaSpec D ℓ ≤ 1`. -/
theorem alphaSpec_pos_of_lt {D ℓ : ℕ} (hℓ : ℓ < D) :
    0 < alphaSpec D ℓ ∧ alphaSpec D ℓ ≤ 1 := by
  unfold alphaSpec
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have h1 : -(Real.pi / 2) < Real.pi * (ℓ : ℝ) / (2 * (D : ℝ)) := by
    have hnn : 0 ≤ Real.pi * (ℓ : ℝ) / (2 * (D : ℝ)) := by positivity
    linarith [Real.pi_pos]
  have h2 : Real.pi * (ℓ : ℝ) / (2 * (D : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hℓR : (ℓ : ℝ) < D := Nat.cast_lt.mpr hℓ
    nlinarith [Real.pi_pos]
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩, Real.cos_le_one _⟩

/-- Spectral eigenvalues are strictly decreasing on `{0, ..., D - 1}`:
if `ℓ₁ < ℓ₂ < D` then `alphaSpec D ℓ₂ < alphaSpec D ℓ₁`. -/
theorem alphaSpec_strictAnti {D ℓ₁ ℓ₂ : ℕ} (h12 : ℓ₁ < ℓ₂) (h2D : ℓ₂ < D) :
    alphaSpec D ℓ₂ < alphaSpec D ℓ₁ := by
  unfold alphaSpec
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have ha1 : 0 ≤ Real.pi * (ℓ₁ : ℝ) / (2 * (D : ℝ)) := by positivity
  have ha2 : Real.pi * (ℓ₂ : ℝ) / (2 * (D : ℝ)) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have h2R : (ℓ₂ : ℝ) < D := Nat.cast_lt.mpr h2D
    nlinarith [Real.pi_pos]
  have hlt : Real.pi * (ℓ₁ : ℝ) / (2 * (D : ℝ)) < Real.pi * (ℓ₂ : ℝ) / (2 * (D : ℝ)) := by
    have h12R : (ℓ₁ : ℝ) < ℓ₂ := Nat.cast_lt.mpr h12
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h12R Real.pi_pos) (by positivity)
  exact Real.strictAntiOn_cos ⟨ha1, le_trans hlt.le ha2⟩ ⟨le_trans ha1 hlt.le, ha2⟩ hlt

/-- **Eq. (9) Uniform Symmetric Correlation Upper Bound:** For every odd `D ≥ 3`, `n ≥ 1`, `p ≥ 1`,
and `D`-periodic `r` mod `p`, `‖corrSym r n p 2‖ ≤ D * (alphaSpec D 1) ^ n`. -/
theorem gkv12_eq9_sym_corr_le {p D n : ℕ} (hp : p ≠ 0) (hD_odd : Odd D) (hD3 : 3 ≤ D)
    (hn : 1 ≤ n) (r : ℕ → ℤ) (hper : ∀ k, r (k + D) ≡ r k [ZMOD (p : ℤ)]) :
    ‖corrSym r n p 2‖ ≤ (D : ℝ) * (alphaSpec D 1) ^ n := by
  rw [gkv12_lem2_1_spectral_parity hp hD_odd hn r hper, norm_mul, norm_inv, Complex.norm_natCast]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hcard : (oddLt D).card ≤ D / 2 := by
    have hsub : oddLt D ⊆ (Finset.range (D / 2)).image (fun j => 2 * j + 1) := by
      intro ℓ hℓ
      simp only [oddLt, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hℓ ⊢
      exact ⟨ℓ / 2, by omega, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  have hsum : ‖∑ ℓ ∈ oddLt D, (alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r‖ ≤
      ((D / 2 : ℕ) : ℝ) * ((alphaSpec D 1) ^ n * (2 * (D : ℝ))) := by
    calc ‖∑ ℓ ∈ oddLt D, (alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r‖
        ≤ ∑ ℓ ∈ oddLt D, ‖(alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ ∈ oddLt D, (alphaSpec D 1) ^ n * (2 * (D : ℝ)) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓ_lt : ℓ < D := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
            have hℓ_odd : ℓ % 2 = 1 := (Finset.mem_filter.mp hℓ).2
            have hpos := (alphaSpec_pos_of_lt hℓ_lt).1
            have hle : alphaSpec D ℓ ≤ alphaSpec D 1 := by
              by_cases h1 : ℓ = 1
              · rw [h1]
              · exact (alphaSpec_strictAnti (by omega) hℓ_lt).le
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le]
            exact mul_le_mul (pow_le_pow_left₀ hpos.le hle n) (betaSpec_norm_le p D n ℓ r)
              (norm_nonneg _) (pow_nonneg (alphaSpec_pos_of_lt (by omega : 1 < D)).1.le n)
      _ = ((oddLt D).card : ℝ) * ((alphaSpec D 1) ^ n * (2 * (D : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((D / 2 : ℕ) : ℝ) * ((alphaSpec D 1) ^ n * (2 * (D : ℝ))) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
            have ha1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1.le
            positivity
  have h2div : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by
    have : 2 * (D / 2) ≤ D := Nat.mul_div_le D 2
    exact_mod_cast this
  have ha_nn : 0 ≤ (alphaSpec D 1) ^ n := pow_nonneg (alphaSpec_pos_of_lt (by omega : 1 < D)).1.le n
  calc ((D : ℝ))⁻¹ * ‖∑ ℓ ∈ oddLt D, (alphaSpec D ℓ : ℂ) ^ n * betaSpec p D n ℓ r‖
      ≤ ((D : ℝ))⁻¹ * (((D / 2 : ℕ) : ℝ) * ((alphaSpec D 1) ^ n * (2 * (D : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD_pos.le)
    _ = (2 * ((D / 2 : ℕ) : ℝ)) * (alphaSpec D 1) ^ n := by field_simp [hD_pos.ne']
    _ ≤ (D : ℝ) * (alphaSpec D 1) ^ n := mul_le_mul_of_nonneg_right h2div ha_nn

/-- **2-Shift Invariance of `betaSpec`:** For any odd `D` and `D`-periodic `r` mod `p`,
shifting `n ↦ n + 2` negates `β_1` and shifts `r(k) ↦ r(k + 1)`. In particular, the maximum
`|β_1|` over all degree-`≤ d` symmetric polynomials depends only on `n mod 2`. -/
theorem betaSpec_add_two {p D : ℕ} (hp : p ≠ 0) (hD_odd : Odd D) (n : ℕ) (r : ℕ → ℤ)
    (hper : ∀ k, r (k + D) ≡ r k [ZMOD (p : ℤ)]) :
    betaSpec p D (n + 2) 1 r = -betaSpec p D n 1 (fun k => r (k + 1)) := by
  have hD_pos : 0 < D := by obtain ⟨k, rfl⟩ := hD_odd; omega
  have hD_ne : D ≠ 0 := Nat.pos_iff_ne_zero.mp hD_pos
  unfold betaSpec
  simp only [Nat.cast_one]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  -- Reindex `k = 0` to `k' = D - 1`, and `k = j + 1` (`j < D - 1`) to `k' = j`.
  have hsplit_lhs :
      ∑ k ∈ Finset.range D, (-1 : ℂ) ^ k * zetaPow p (r k) *
        (Real.cos (Real.pi * 1 * (((n + 2 : ℕ) : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) =
      (-1 : ℂ) ^ 0 * zetaPow p (r 0) *
        (Real.cos (Real.pi * 1 * (((n + 2 : ℕ) : ℝ) - 2 * (0 : ℝ)) / (2 * (D : ℝ))) : ℂ) +
      ∑ j ∈ Finset.range (D - 1), (-1 : ℂ) ^ (j + 1) * zetaPow p (r (j + 1)) *
        (Real.cos (Real.pi * 1 * (((n + 2 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) / (2 * (D : ℝ))) : ℂ) := by
    have hD1 : D = (D - 1) + 1 := by omega
    conv_lhs => rw [show Finset.range D = Finset.range ((D - 1) + 1) by rw [← hD1]]
    rw [Finset.sum_range_succ', add_comm]
    simp
  have hsplit_rhs :
      ∑ k ∈ Finset.range D, -((-1 : ℂ) ^ k * zetaPow p (r (k + 1)) *
        (Real.cos (Real.pi * 1 * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)) =
      (∑ j ∈ Finset.range (D - 1), -((-1 : ℂ) ^ j * zetaPow p (r (j + 1)) *
        (Real.cos (Real.pi * 1 * ((n : ℝ) - 2 * (j : ℝ)) / (2 * (D : ℝ))) : ℂ))) +
      -((-1 : ℂ) ^ (D - 1) * zetaPow p (r ((D - 1) + 1)) *
        (Real.cos (Real.pi * 1 * ((n : ℝ) - 2 * ((D - 1 : ℕ) : ℝ)) / (2 * (D : ℝ))) : ℂ)) := by
    have hD1 : D = (D - 1) + 1 := by omega
    conv_lhs => rw [show Finset.range D = Finset.range ((D - 1) + 1) by rw [← hD1]]
    rw [Finset.sum_range_succ]
  rw [hsplit_lhs, hsplit_rhs, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have harg : Real.pi * 1 * (((n + 2 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) / (2 * (D : ℝ)) =
        Real.pi * 1 * ((n : ℝ) - 2 * (j : ℝ)) / (2 * (D : ℝ)) := by push_cast; ring
    rw [harg, pow_succ]
    ring
  · have hD1 : (D - 1) + 1 = D := by omega
    have hpow : (-1 : ℂ) ^ (D - 1) = 1 := by
      obtain ⟨k, rfl⟩ := hD_odd
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]
      exact Even.neg_one_pow (even_two_mul k)
    have hr : zetaPow p (r ((D - 1) + 1)) = zetaPow p (r 0) := by
      rw [hD1]
      simpa using zetaPow_eq_of_modEq hp (hper 0)
    have hcos : Real.cos (Real.pi * 1 * ((n : ℝ) - 2 * ((D - 1 : ℕ) : ℝ)) / (2 * (D : ℝ))) =
        -Real.cos (Real.pi * 1 * (((n + 2 : ℕ) : ℝ) - 2 * (0 : ℝ)) / (2 * (D : ℝ))) := by
      have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne
      have harg : Real.pi * 1 * ((n : ℝ) - 2 * ((D - 1 : ℕ) : ℝ)) / (2 * (D : ℝ)) =
          Real.pi * 1 * (((n + 2 : ℕ) : ℝ) - 2 * (0 : ℝ)) / (2 * (D : ℝ)) - Real.pi := by
        have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ D)]; norm_num
        rw [hcast]; push_cast; field_simp [hDR]; ring
      rw [harg, Real.cos_sub_pi]
    rw [hpow, hr, hcos]
    simp

/-! ## Section 3: Elementary Lemma 3.4 Interpolation & Lucas Prime-Power Periodicity -/

/-- **Lemma 3.4 (`gkv12_lem3_4_sym_interpolation`):** Elementary inductive interpolation without
`[BGL06]` or Lucas's theorem. For every `d ≥ 0` and any target integer values `a : Fin (d + 1) → ℤ`,
there exists an integer coefficient tuple `c : Fin (d + 1) → ℤ` of a degree-`≤ d` symmetric
polynomial such that `elemSymVal d c k = a k` for every `0 ≤ k ≤ d`. -/
theorem gkv12_lem3_4_sym_interpolation (d : ℕ) (a : Fin (d + 1) → ℤ) :
    ∃ c : Fin (d + 1) → ℤ, ∀ k : Fin (d + 1), elemSymVal d c k.1 = a k := by
  induction d with
  | zero =>
      refine ⟨fun _ => a 0, fun k => ?_⟩
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      simp [elemSymVal]
  | succ d ih =>
      obtain ⟨c', hc'⟩ := ih (fun k => a ⟨k.1, by omega⟩)
      let topCoeff : ℤ := a ⟨d + 1, by omega⟩ - elemSymVal d c' (d + 1)
      let c : Fin (d + 2) → ℤ := fun j =>
        if h : j.1 < d + 1 then c' ⟨j.1, h⟩ else topCoeff
      refine ⟨c, fun k => ?_⟩
      unfold elemSymVal
      rw [Fin.sum_univ_castSucc]
      have hlower : ∑ j : Fin (d + 1), c j.castSucc * (Nat.choose k.1 j.castSucc.1 : ℤ) =
          elemSymVal d c' k.1 := by
        unfold elemSymVal
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c]
        rw [Fin.val_castSucc, dite_eq_left_of_eq_true (eq_true j.2)]
      have htop : c (Fin.last (d + 1)) = topCoeff := by
        simp [c]
      rw [hlower, htop, Fin.val_last]
      by_cases hk : k.1 < d + 1
      · have hch : Nat.choose k.1 (d + 1) = 0 := Nat.choose_eq_zero_of_lt hk
        rw [hch, Nat.cast_zero, mul_zero, add_zero]
        exact hc' ⟨k.1, hk⟩
      · have hkeq : k.1 = d + 1 := by omega
        have hkfin : k = ⟨d + 1, by omega⟩ := Fin.ext hkeq
        rw [hkeq, Nat.choose_self, Nat.cast_one, mul_one, hkfin]
        dsimp only [topCoeff]
        ring

/-- **Lucas Prime-Power Binomial Periodicity (`choose_add_prime_pow_modEq`):** For every prime `p`,
exponent `t`, and degree `j < p ^ t`, `Nat.choose (k + p ^ t) j ≡ Nat.choose k j [MOD p]`,
anchored directly onto `PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow`. -/
theorem choose_add_prime_pow_modEq {p : ℕ} (hp : p.Prime) :
    ∀ (t j k : ℕ), j < p ^ t → Nat.choose (k + p ^ t) j % p = Nat.choose k j % p
  | 0, j, k, hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0; simp
  | t + 1, j, k, hj => by
      have : Fact p.Prime := ⟨hp⟩
      -- Lucas step on `k + p^(t+1)` and `k`.
      have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := k + p ^ (t + 1)) (k := j) (p := p)
      have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := k) (k := j) (p := p)
      have hmod : (k + p ^ (t + 1)) % p = k % p := by
        rw [pow_succ', Nat.add_mul_mod_self_left]
      have hdiv : (k + p ^ (t + 1)) / p = k / p + p ^ t := by
        rw [pow_succ', Nat.add_mul_div_left _ _ hp.pos]
      have hjdiv : j / p < p ^ t := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        simpa [pow_succ] using hj
      have hih := choose_add_prime_pow_modEq hp t (j / p) (k / p) hjdiv
      change Nat.choose (k + p ^ (t + 1)) j % p =
        (Nat.choose ((k + p ^ (t + 1)) % p) (j % p) * Nat.choose ((k + p ^ (t + 1)) / p) (j / p)) % p at h1
      change Nat.choose k j % p =
        (Nat.choose (k % p) (j % p) * Nat.choose (k / p) (j / p)) % p at h2
      rw [h1, h2, hmod, hdiv, Nat.mul_mod, hih, ← Nat.mul_mod]

/-- Direct link to `AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow`: for `j = p ^ e`,
`Nat.choose k (p ^ e) % p = (k / p ^ e) % p` and therefore shifts by `p ^ (e + 1)` preserve it. -/
theorem choose_prime_pow_periodic_via_ah94 {p : ℕ} (hp : p.Prime) (e k : ℕ) :
    Nat.choose (k + p ^ (e + 1)) (p ^ e) % p = Nat.choose k (p ^ e) % p := by
  rw [PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow hp (k + p ^ (e + 1)) e,
    PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow hp k e]
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  rw [pow_succ, Nat.add_mul_div_left _ _ hpe, Nat.add_mod_right]

/-- **Prime-Power Periodicity of Degree-`≤ d` Symmetric Polynomials:** For prime `p`, `D = p ^ t`,
and `d < D`, every degree-`≤ d` symmetric polynomial mod `p` has period `D`. -/
theorem symPoly_prime_pow_periodic {p t d : ℕ} (hp : p.Prime) (hd : d < p ^ t)
    (c : Fin (d + 1) → ℤ) (k : ℕ) :
    elemSymVal d c (k + p ^ t) ≡ elemSymVal d c k [ZMOD (p : ℤ)] := by
  unfold elemSymVal
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
      c j * (Nat.choose (k + p ^ t) j.1 : ℤ) ≡ c j * (Nat.choose k j.1 : ℤ) [ZMOD (p : ℤ)] := by
    intro j _
    apply Int.ModEq.mul_left
    have hmod := choose_add_prime_pow_modEq hp t j.1 k (lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hd)
    exact_mod_cast hmod
  -- Sum congruence modulo `p`.
  have hsum : ∀ s : Finset (Fin (d + 1)),
      ∑ j ∈ s, c j * (Nat.choose (k + p ^ t) j.1 : ℤ) ≡
      ∑ j ∈ s, c j * (Nat.choose k j.1 : ℤ) [ZMOD (p : ℤ)] := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Int.ModEq.refl]
    | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (hterm a (Finset.mem_univ a)).add ih
  exact hsum Finset.univ

/-- **Necessity of Primality for Period `D = p^t`:** For every composite integer `p` and prime
divisor `q ∣ p` with `q < p`, `p` does NOT divide `Nat.choose p q`; hence the degree-`q`
elementary symmetric polynomial `e_q(x) = C(|x|, q) (mod p)` fails to have period `p`. -/
theorem composite_mod_period_refutation {p q : ℕ} (hq : q.Prime) (hdvd : q ∣ p) (hlt : q < p) :
    ¬ (p ∣ Nat.choose p q) := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := hq.pos
  -- Identity `q * C(p, q) = p * C(p - 1, q - 1)`.
  have hid : q * Nat.choose p q = p * Nat.choose (p - 1) (q - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (p - 1) (q - 1)
    have hp1 : p - 1 + 1 = p := by omega
    have hq1 : q - 1 + 1 = q := by omega
    rw [hp1, hq1] at h1
    linarith
  -- Show `¬ (q ∣ C(p - 1, q - 1))` using `q ∣ p` and `(q - 1)! * C(p - 1, q - 1) = ∏_{i < q - 1} (p - 1 - i)`.
  have hndvd_q : ¬ (q ∣ Nat.choose (p - 1) (q - 1)) := by
    intro hq_ch
    -- By Lucas's theorem mod prime `q`, `C(p - 1, q - 1) % q = C(q - 1, q - 1) * C((p - 1) / q, 0) % q = 1`.
    have : Fact q.Prime := ⟨hq⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p - 1) (k := q - 1) (p := q)
    obtain ⟨m, rfl⟩ := hdvd
    have hm : 1 ≤ m := by nlinarith
    have hmod_pm1 : (q * m - 1) % q = q - 1 := by
      have hrew : q * m - 1 = q * (m - 1) + (q - 1) := by
        cases m with
        | zero => omega
        | succ m' =>
            have hq1 : 1 ≤ q := hq_pos
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ]; omega
      rw [hrew, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmod_qm1 : (q - 1) % q = q - 1 := Nat.mod_eq_of_lt (by omega)
    have hdiv_qm1 : (q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    change Nat.choose (q * m - 1) (q - 1) % q =
      (Nat.choose ((q * m - 1) % q) ((q - 1) % q) *
        Nat.choose ((q * m - 1) / q) ((q - 1) / q)) % q at hluc
    rw [hmod_pm1, hmod_qm1, hdiv_qm1, Nat.choose_self, Nat.choose_zero_right, mul_one,
      Nat.mod_eq_of_lt hq.one_lt] at hluc
    have h0 : Nat.choose (q * m - 1) (q - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hq_ch
    omega
  intro hp_ch
  obtain ⟨r, hr⟩ := hp_ch
  rw [hr] at hid
  have hqr : q * r = Nat.choose (p - 1) (q - 1) := by
    have : p * (q * r) = p * Nat.choose (p - 1) (q - 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp_pos this
  exact hndvd_q ⟨r, hqr.symm⟩

/-- Concrete composite counterexample `p = 9, d = 8, D = 9`: `e_3(x) = C(|x|, 3) (mod 9)` has
`C(9, 3) % 9 = 3 ≠ 0 = C(0, 3) % 9`, refuting period `D = 9` for composite odd `p = 9`. -/
theorem p9_d8_period_counterexample :
    Nat.choose 9 3 % 9 = 3 ∧ Nat.choose 0 3 % 9 = 0 ∧ ¬ (9 ∣ Nat.choose 9 3) := by
  decide

/-! ## Section 4: Theorem 3.1 (`β*` with `(-1)^m` Guard) & Repaired Lemma 3.3 -/

/-- Exact alternating cosine sum vanishes for every odd `D ≥ 3` and every `n : ℕ`:
`∑_{k=0}^{D-1} (-1)^k * cos (π * (n - 2k) / (2D)) = 0`. -/
theorem sum_alt_cos_eq_zero {D : ℕ} (hD_odd : Odd D) (hD3 : 3 ≤ D) (n : ℕ) :
    ∑ k ∈ Finset.range D,
      (-1 : ℝ) ^ k * Real.cos (Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) = 0 := by
  -- Use complex geometric series: `∑_{k=0}^{D-1} (-exp(-iπ/D))^k = 0` since `(-exp(-iπ/D))^D = 1`.
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  let r : ℂ := -Complex.exp (((-(Real.pi / (D : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hr_ne : r ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp only [r, Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg,
      Complex.one_im] at him
    have hpos : 0 < Real.sin (Real.pi / (D : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hD_pos]
      have hD1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
      nlinarith [Real.pi_pos]
    linarith
  have hrD : r ^ D = 1 := by
    dsimp only [r]
    rw [neg_pow, hD_odd.neg_one_pow, ← Complex.exp_nat_mul]
    have harg : (D : ℂ) * (((-(Real.pi / (D : ℝ)) : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) := by
      have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hDC]
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hgeom : ∑ k ∈ Finset.range D, r ^ k = 0 := by
    rw [geom_sum_eq hr_ne, hrD, sub_self, zero_div]
  let base : ℂ := Complex.exp ((Real.pi * (n : ℝ) / (2 * (D : ℝ)) : ℝ) * Complex.I)
  have hmul : ∑ k ∈ Finset.range D, base * r ^ k = 0 := by
    rw [← Finset.mul_sum, hgeom, mul_zero]
  have hre := congrArg Complex.re hmul
  rw [Complex.zero_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrk : r ^ k =
      (-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (((-(Real.pi / (D : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [r]; rw [neg_pow, ← Complex.exp_nat_mul]
  rw [hrk]
  dsimp only [base]
  have hmul2 : Complex.exp ((Real.pi * (n : ℝ) / (2 * (D : ℝ)) : ℝ) * Complex.I) *
      ((-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (((-(Real.pi / (D : ℝ)) : ℝ) : ℂ) * Complex.I))) =
      (-1 : ℂ) ^ k *
        Complex.exp ((Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I) := by
    rw [show Complex.exp ((Real.pi * (n : ℝ) / (2 * (D : ℝ)) : ℝ) * Complex.I) *
        ((-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (((-(Real.pi / (D : ℝ)) : ℝ) : ℂ) * Complex.I))) =
        (-1 : ℂ) ^ k * (Complex.exp ((Real.pi * (n : ℝ) / (2 * (D : ℝ)) : ℝ) * Complex.I) *
        Complex.exp ((k : ℂ) * (((-(Real.pi / (D : ℝ)) : ℝ) : ℂ) * Complex.I))) by ring]
    rw [← Complex.exp_add]
    congr 2
    have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hDC]; ring
  rw [hmul2]
  have hpowC : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpowC, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Telescoping cosine identity for even `n`:
`sin (π / (2D)) * (1 + 2 * ∑_{k=1}^{v} cos (kπ / D)) = 1` when `D = 2v + 1`. -/
theorem dirichlet_even_sum {v : ℕ} :
    Real.sin (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) *
      (1 + 2 * ∑ k ∈ Finset.Icc 1 v, Real.cos ((k : ℝ) * Real.pi / ((2 * v + 1 : ℕ) : ℝ))) = 1 := by
  set D : ℝ := ((2 * v + 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set θ : ℝ := Real.pi / (2 * D)
  have hterm : ∀ k ∈ Finset.Icc 1 v,
      2 * Real.sin θ * Real.cos ((k : ℝ) * Real.pi / D) =
      Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin ((2 * (k : ℝ) - 1) * θ) := by
    intro k _
    have h1 : (2 * (k : ℝ) + 1) * θ = (k : ℝ) * Real.pi / D + θ := by dsimp [θ]; ring
    have h2 : (2 * (k : ℝ) - 1) * θ = (k : ℝ) * Real.pi / D - θ := by dsimp [θ]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htele : ∀ (m : ℕ) (a : ℝ),
      ∑ k ∈ Finset.Icc 1 m,
        (Real.sin ((2 * (k : ℝ) + 1) * a) - Real.sin ((2 * (k : ℝ) - 1) * a)) =
      Real.sin ((2 * (m : ℝ) + 1) * a) - Real.sin a := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast; ring
  have h2 : Real.sin θ * (1 + 2 * ∑ k ∈ Finset.Icc 1 v, Real.cos ((k : ℝ) * Real.pi / D)) =
      Real.sin θ + ∑ k ∈ Finset.Icc 1 v, 2 * Real.sin θ * Real.cos ((k : ℝ) * Real.pi / D) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (Real.sin θ) 2, Finset.mul_sum]
  rw [h2, Finset.sum_congr rfl hterm, htele v θ]
  have hend : (2 * (v : ℝ) + 1) * θ = Real.pi / 2 := by
    dsimp [θ, D]; push_cast; field_simp [hD_pos.ne']
  rw [hend, Real.sin_pi_div_two]
  ring

/-- Telescoping cosine identity for odd `n`:
`2 * sin (π / (2D)) * ∑_{k=1}^{v} cos ((2k - 1)π / (2D)) = sin (vπ / D)` when `D = 2v + 1`. -/
theorem dirichlet_odd_sum {v : ℕ} :
    2 * Real.sin (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) *
      ∑ k ∈ Finset.Icc 1 v,
        Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) =
      Real.sin ((v : ℝ) * Real.pi / ((2 * v + 1 : ℕ) : ℝ)) := by
  set D : ℝ := ((2 * v + 1 : ℕ) : ℝ)
  set θ : ℝ := Real.pi / (2 * D)
  have hterm : ∀ k ∈ Finset.Icc 1 v,
      2 * Real.sin θ * Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * D)) =
      Real.sin ((k : ℝ) * Real.pi / D) - Real.sin (((k : ℝ) - 1) * Real.pi / D) := by
    intro k _
    have h1 : (k : ℝ) * Real.pi / D = (2 * (k : ℝ) - 1) * Real.pi / (2 * D) + θ := by
      dsimp [θ]; ring
    have h2 : ((k : ℝ) - 1) * Real.pi / D = (2 * (k : ℝ) - 1) * Real.pi / (2 * D) - θ := by
      dsimp [θ]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  have htele : ∀ (m : ℕ) (a : ℝ),
      ∑ k ∈ Finset.Icc 1 m, (Real.sin ((k : ℝ) * a) - Real.sin (((k : ℝ) - 1) * a)) =
      Real.sin ((m : ℝ) * a) := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast; ring
  have hrew : ∀ k ∈ Finset.Icc 1 v,
      Real.sin ((k : ℝ) * Real.pi / D) - Real.sin (((k : ℝ) - 1) * Real.pi / D) =
      Real.sin ((k : ℝ) * (Real.pi / D)) - Real.sin (((k : ℝ) - 1) * (Real.pi / D)) := fun k _ => by
    ring_nf
  rw [Finset.sum_congr rfl hrew, htele v (Real.pi / D)]
  ring_nf

/-- The §7 shifted sign choice `r : ℕ → ℤ` for Theorem 3.1 (preserving the `(-1)^m` shift
convention with `m = n / 2` and `k' = (k + D - m % D) % D`):
for `n` even, `r(k) = 0` iff `(-1)^{k'} cos(k'π/D) ≥ 0` else `c`;
for `n` odd, `r(k) = 0` iff `(-1)^{k'} cos((2k' - 1)π/(2D)) ≥ 0` else `c`. -/
noncomputable def betaStarFn (n c D : ℕ) (k : ℕ) : ℤ :=
  let m := n / 2
  let kp := (k + D - m % D) % D
  if n % 2 = 0 then
    if 0 ≤ (-1 : ℝ) ^ kp * Real.cos ((kp : ℝ) * Real.pi / (D : ℝ)) then 0 else (c : ℤ)
  else
    if 0 ≤ (-1 : ℝ) ^ kp * Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D : ℝ)))
    then 0 else (c : ℤ)

/-- `betaStarFn n c D` is `D`-periodic. -/
theorem betaStarFn_periodic (n c D : ℕ) (k : ℕ) :
    betaStarFn n c D (k + D) = betaStarFn n c D k := by
  unfold betaStarFn
  have hmod : (k + D + D - n / 2 % D) % D = (k + D - n / 2 % D) % D := by
    by_cases hD : D = 0
    · subst hD; simp
    · have hm : n / 2 % D ≤ D := le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hD))
      have hrew : k + D + D - n / 2 % D = (k + D - n / 2 % D) + D := by omega
      rw [hrew, Nat.add_mod_right]
  simp only [hmod]

/-- **Definition 3.2 (`betaStar`, Eqs. 12–13):** Exact closed-form value `β*(n, p, c, D)`:
- Even `n`: `(-1)^(n/2) * (2 / sin(π/D)) * (sin((2u₁ + 1)π/D) - ζ_p^c * sin(2u₂ π/D))`
- Odd `n`:  `(-1)^((n-1)/2) * (1 - ζ_p^c) * sin(vπ/D) / sin(π/(2D))`,
where `v = (D - 1) / 2`, `u₁ = v / 2`, `u₂ = (v + 1) / 2`. -/
noncomputable def betaStar (n p c D : ℕ) : ℂ :=
  let v := (D - 1) / 2
  let u1 := v / 2
  let u2 := (v + 1) / 2
  if n % 2 = 0 then
    (-1 : ℂ) ^ (n / 2) *
      ((2 / Real.sin (Real.pi / (D : ℝ)) : ℝ) : ℂ) *
      ((Real.sin ((2 * (u1 : ℝ) + 1) * Real.pi / (D : ℝ)) : ℂ) -
        zetaPow p c * (Real.sin (2 * (u2 : ℝ) * Real.pi / (D : ℝ)) : ℂ))
  else
    (-1 : ℂ) ^ ((n - 1) / 2) * (1 - zetaPow p c) *
      ((Real.sin ((v : ℝ) * Real.pi / (D : ℝ)) / Real.sin (Real.pi / (2 * (D : ℝ))) : ℝ) : ℂ)

/-- Trigonometric simplification of Eqs. (12)–(13) for odd `D ≥ 3`:
- Even `n`: `betaStar = (-1)^(n/2) * (1 - ζ_p^c) / sin (π / (2D))`
- Odd `n`:  `betaStar = (-1)^((n-1)/2) * (1 - ζ_p^c) * cos (π / (2D)) / sin (π / (2D))`. -/
theorem betaStar_simplified {D : ℕ} (hD_odd : Odd D) (hD3 : 3 ≤ D) (n p c : ℕ) :
    betaStar n p c D =
      if n % 2 = 0 then
        (-1 : ℂ) ^ (n / 2) * (1 - zetaPow p c) / (Real.sin (Real.pi / (2 * (D : ℝ))) : ℂ)
      else
        (-1 : ℂ) ^ ((n - 1) / 2) * (1 - zetaPow p c) *
          (Real.cos (Real.pi / (2 * (D : ℝ))) / Real.sin (Real.pi / (2 * (D : ℝ))) : ℂ) := by
  obtain ⟨v, rfl⟩ := hD_odd
  have hv1 : 1 ≤ v := by omega
  have hD_pos : (0 : ℝ) < ((2 * v + 1 : ℕ) : ℝ) := by positivity
  have hv_eq : (2 * v + 1 - 1) / 2 = v := by omega
  have hsin_v : Real.sin ((v : ℝ) * Real.pi / ((2 * v + 1 : ℕ) : ℝ)) =
      Real.cos (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) := by
    have harg : (v : ℝ) * Real.pi / ((2 * v + 1 : ℕ) : ℝ) =
        Real.pi / 2 - Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hD_pos.ne']; ring
    rw [harg, Real.sin_pi_div_two_sub]
  have hsin_u1 : Real.sin ((2 * ((v / 2 : ℕ) : ℝ) + 1) * Real.pi / ((2 * v + 1 : ℕ) : ℝ)) =
      Real.cos (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) := by
    rw [← hsin_v]
    rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hu : (k + k) / 2 = k := by omega
      rw [hu]
      have harg : (2 * (k : ℝ) + 1) * Real.pi / ((2 * (k + k) + 1 : ℕ) : ℝ) =
          Real.pi - ((k + k : ℕ) : ℝ) * Real.pi / ((2 * (k + k) + 1 : ℕ) : ℝ) := by
        have hDp : (0 : ℝ) < ((2 * (k + k) + 1 : ℕ) : ℝ) := by positivity
        push_cast; field_simp [hDp.ne']; ring
      rw [harg, Real.sin_pi_sub]
    · have hu : (2 * k + 1) / 2 = k := by omega
      rw [hu]; push_cast; ring_nf
  have hsin_u2 : Real.sin (2 * (((v + 1) / 2 : ℕ) : ℝ) * Real.pi / ((2 * v + 1 : ℕ) : ℝ)) =
      Real.cos (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) := by
    rw [← hsin_v]
    rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hu : (k + k + 1) / 2 = k := by omega
      rw [hu]; push_cast; ring_nf
    · have hu : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hu]
      have harg : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) =
          Real.pi - ((2 * k + 1 : ℕ) : ℝ) * Real.pi / ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) := by
        have hDp : (0 : ℝ) < ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) := by positivity
        push_cast; field_simp [hDp.ne']; ring
      rw [harg, Real.sin_pi_sub]
  unfold betaStar
  simp only [hv_eq]
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte]
    rw [hsin_u1, hsin_u2]
    have h2angle : Real.sin (Real.pi / ((2 * v + 1 : ℕ) : ℝ)) =
        2 * Real.sin (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) *
          Real.cos (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) := by
      have harg : Real.pi / ((2 * v + 1 : ℕ) : ℝ) =
          2 * (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) := by ring
      rw [harg, Real.sin_two_mul]
    have hcos_pos : 0 < Real.cos (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ)) by positivity]
      · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (1 : ℝ) < ((2 * v + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * v + 1)
        nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (1 : ℝ) < 2 * ((2 * v + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 < 2 * (2 * v + 1))
      nlinarith [Real.pi_pos]
    rw [h2angle]
    have hcosC : (Real.cos (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    have hsinC : (Real.sin (Real.pi / (2 * ((2 * v + 1 : ℕ) : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hcosC, hsinC]
  · simp only [hev, ↓reduceIte, hsin_v, Complex.ofReal_div]

-- Internal helper: sum of shifted `(-1)^k ζ_p^{r(k)} cos(...)` equals `(-1)^m * ∑_{k'=0}^{D-1} ...`.
private theorem betaSpec_shift_m {p D : ℕ} (hD_odd : Odd D) (n : ℕ) (r : ℕ → ℤ)
    (hper : ∀ k, r (k + D) = r k) :
    betaSpec p D n 1 r =
      2 * (-1 : ℂ) ^ (n / 2) *
        ∑ kp ∈ Finset.range D,
          (-1 : ℂ) ^ kp * zetaPow p (r (kp + n / 2)) *
            (Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ))) : ℂ) := by
  have hD_pos : 0 < D := by obtain ⟨v, rfl⟩ := hD_odd; omega
  have hper_mul : ∀ q k, r (k + q * D) = r k := by
    intro q
    induction q with
    | zero => intro k; simp
    | succ q ih =>
        intro k
        rw [show k + (q + 1) * D = (k + q * D) + D by ring, hper, ih]
  unfold betaSpec
  set m := n / 2
  have hn_eq : (n : ℝ) = 2 * (m : ℝ) + ((n % 2 : ℕ) : ℝ) := by
    have hnat : n = 2 * m + n % 2 := (Nat.div_add_mod n 2).symm
    have hcast : (n : ℝ) = ((2 * m + n % 2 : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast at hcast
    exact hcast
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  -- Bijection on `Finset.range D`: `k ↦ (k + D - m % D) % D`, inverse `kp ↦ (kp + m) % D`.
  refine Finset.sum_bij (fun k _ => (k + D - m % D) % D) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hD_pos)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    have hm : m % D < D := Nat.mod_lt m hD_pos
    by_cases h1 : m % D ≤ k₁ <;> by_cases h2 : m % D ≤ k₂
    · have e1 : (k₁ + D - m % D) % D = k₁ - m % D := by
        rw [show k₁ + D - m % D = (k₁ - m % D) + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have e2 : (k₂ + D - m % D) % D = k₂ - m % D := by
        rw [show k₂ + D - m % D = (k₂ - m % D) + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (k₁ + D - m % D) % D = k₁ - m % D := by
        rw [show k₁ + D - m % D = (k₁ - m % D) + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have e2 : (k₂ + D - m % D) % D = k₂ + D - m % D := Nat.mod_eq_of_lt (by omega)
      omega
    · have e1 : (k₁ + D - m % D) % D = k₁ + D - m % D := Nat.mod_eq_of_lt (by omega)
      have e2 : (k₂ + D - m % D) % D = k₂ - m % D := by
        rw [show k₂ + D - m % D = (k₂ - m % D) + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (k₁ + D - m % D) % D = k₁ + D - m % D := Nat.mod_eq_of_lt (by omega)
      have e2 : (k₂ + D - m % D) % D = k₂ + D - m % D := Nat.mod_eq_of_lt (by omega)
      omega
  · intro kp hkp
    rw [Finset.mem_range] at hkp
    refine ⟨(kp + m) % D, Finset.mem_range.mpr (Nat.mod_lt _ hD_pos), ?_⟩
    have hm : m % D < D := Nat.mod_lt m hD_pos
    have h1 : (kp + m) % D = (kp + m % D) % D := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hkp]
    rw [h1]
    by_cases hlt : kp + m % D < D
    · rw [Nat.mod_eq_of_lt hlt, show kp + m % D + D - m % D = kp + D by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hkp]
    · have he : (kp + m % D) % D = kp + m % D - D := by
        conv_lhs => rw [show kp + m % D = (kp + m % D - D) + D by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [he, show kp + m % D - D + D - m % D = kp by omega, Nat.mod_eq_of_lt hkp]
  · intro k hk
    rw [Finset.mem_range] at hk
    set kp := (k + D - m % D) % D
    have hkp_lt : kp < D := Nat.mod_lt _ hD_pos
    have hm_lt : m % D < D := Nat.mod_lt m hD_pos
    -- Write `kp + m = k + q * D` for an explicit `q : ℕ`.
    have hexq : ∃ q : ℕ, kp + m = k + q * D := by
      have hdm : m / D * D + m % D = m := Nat.div_add_mod' m D
      by_cases hle : m % D ≤ k
      · have hkp_eq : kp = k - m % D := by
          dsimp only [kp]
          rw [show k + D - m % D = (k - m % D) + D by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        refine ⟨m / D, ?_⟩
        rw [hkp_eq]; omega
      · have hkp_eq : kp = k + D - m % D := Nat.mod_eq_of_lt (by omega)
        refine ⟨m / D + 1, ?_⟩
        rw [hkp_eq, add_mul, one_mul]; omega
    obtain ⟨q, hq⟩ := hexq
    rw [hq, hper_mul q k]
    have hpow : (-1 : ℂ) ^ m * (-1 : ℂ) ^ kp = (-1 : ℂ) ^ q * (-1 : ℂ) ^ k := by
      rw [← pow_add, add_comm m kp, hq, pow_add, pow_mul', hD_odd.neg_one_pow, mul_comm]
    have hcos : Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ))) =
        (-1 : ℝ) ^ q * Real.cos (Real.pi * ((1 : ℕ) : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) := by
      have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos)
      have hqR : (kp : ℝ) + (m : ℝ) = (k : ℝ) + (q : ℝ) * (D : ℝ) := by exact_mod_cast hq
      have harg : Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)) =
          Real.pi * ((1 : ℕ) : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) - (q : ℝ) * Real.pi := by
        rw [hn_eq]; push_cast; field_simp [hDR]; nlinarith
      rw [harg]
      have hqcos : ∀ t : ℝ, ∀ j : ℕ, Real.cos (t - (j : ℝ) * Real.pi) = (-1 : ℝ) ^ j * Real.cos t := by
        intro t j
        induction j with
        | zero => simp
        | succ j ih =>
            have hs : t - ((j + 1 : ℕ) : ℝ) * Real.pi = (t - (j : ℝ) * Real.pi) - Real.pi := by
              push_cast; ring
            rw [hs, Real.cos_sub_pi, ih, pow_succ]; ring
      exact hqcos _ q
    rw [hcos]
    have hqC : ((-1 : ℂ) ^ q) = (((-1 : ℝ) ^ q : ℝ) : ℂ) := by push_cast; rfl
    have hqsq : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℂ) ^ k * zetaPow p (r k) *
          ↑(Real.cos (Real.pi * ↑(1 : ℕ) * (↑n - 2 * ↑k) / (2 * ↑D)))
        = ((-1 : ℂ) ^ q * (-1 : ℂ) ^ q) * ((-1 : ℂ) ^ k * zetaPow p (r k) *
          ↑(Real.cos (Real.pi * ↑(1 : ℕ) * (↑n - 2 * ↑k) / (2 * ↑D)))) := by rw [hqsq, one_mul]
      _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ kp * zetaPow p (r k) *
          ↑((-1 : ℝ) ^ q * Real.cos (Real.pi * ↑(1 : ℕ) * (↑n - 2 * ↑k) / (2 * ↑D)))) := by
            rw [Complex.ofReal_mul, ← hqC]
            linear_combination -hpow * zetaPow p (r k) * (-1 : ℂ) ^ q *
              ↑(Real.cos (Real.pi * ↑(1 : ℕ) * (↑n - 2 * ↑k) / (2 * ↑D)))

/-- **Theorem 3.1 (`gkv12_thm3_1_betaStar`, Eqs. 12–13):** For every odd `D ≥ 3`, every `n`,
and arbitrary integers `p, c`, the §7 sign choice `betaStarFn n c D` realizes the exact closed
form `betaSpec p D n 1 (betaStarFn n c D) = betaStar n p c D`. -/
theorem gkv12_thm3_1_betaStar {D : ℕ} (hD_odd : Odd D) (hD3 : 3 ≤ D) (n p c : ℕ) :
    betaSpec p D n 1 (betaStarFn n c D) = betaStar n p c D := by
  have hD_pos : 0 < D := by obtain ⟨v, rfl⟩ := hD_odd; omega
  have hper := betaStarFn_periodic n c D
  rw [betaSpec_shift_m hD_odd n _ hper, betaStar_simplified hD_odd hD3]
  obtain ⟨v, rfl⟩ := hD_odd
  set D' : ℕ := 2 * v + 1
  have hD'_pos : (0 : ℝ) < (D' : ℝ) := by dsimp [D']; positivity
  -- Helper: evaluate `betaStarFn n c D' (kp + n / 2)` for `kp < D'`.
  have hfn : ∀ kp < D', betaStarFn n c D' (kp + n / 2) =
      if n % 2 = 0 then
        if 0 ≤ (-1 : ℝ) ^ kp * Real.cos ((kp : ℝ) * Real.pi / (D' : ℝ)) then 0 else (c : ℤ)
      else
        if 0 ≤ (-1 : ℝ) ^ kp * Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)))
        then 0 else (c : ℤ) := by
    intro kp hkp
    unfold betaStarFn
    have hmod : (kp + n / 2 + D' - n / 2 % D') % D' = kp := by
      have hm : n / 2 % D' ≤ n / 2 := Nat.mod_le _ _
      have hdiv : n / 2 / D' * D' + n / 2 % D' = n / 2 := Nat.div_add_mod' (n / 2) D'
      have hrew : kp + n / 2 + D' - n / 2 % D' = kp + (n / 2 / D' + 1) * D' := by
        rw [add_mul, one_mul]; omega
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkp]
    simp only [hmod]
  -- Define signed weight `w kp`.
  let w : ℕ → ℝ := fun kp =>
    (-1 : ℝ) ^ kp * Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D' : ℝ)))
  have hw_sum_zero : ∑ kp ∈ Finset.range D', w kp = 0 :=
    sum_alt_cos_eq_zero (D := D') ⟨v, rfl⟩ hD3 (n % 2)
  have hw_cos_eq : ∀ kp : ℕ,
      Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D' : ℝ))) =
      if n % 2 = 0 then Real.cos ((kp : ℝ) * Real.pi / (D' : ℝ))
      else Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by
    intro kp
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, Nat.cast_zero]
      have harg : Real.pi * ((0 : ℝ) - 2 * (kp : ℝ)) / (2 * (D' : ℝ)) =
          -((kp : ℝ) * Real.pi / (D' : ℝ)) := by ring
      rw [harg, Real.cos_neg]
    · have hodd : n % 2 = 1 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hev), hodd, Nat.cast_one]
      have harg : Real.pi * ((1 : ℝ) - 2 * (kp : ℝ)) / (2 * (D' : ℝ)) =
          -((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by ring
      rw [harg, Real.cos_neg]
  -- Express `∑ kp, (-1)^kp ζ_p^{r(kp+m)} cos(...) = ((1 - ζ_p^c) / 2) * ∑ kp, |w kp|`.
  have hsum_abs :
      ∑ kp ∈ Finset.range D',
        (-1 : ℂ) ^ kp * zetaPow p (betaStarFn n c D' (kp + n / 2)) *
          (Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D' : ℝ))) : ℂ) =
      ((1 - zetaPow p c) / 2) * ((∑ kp ∈ Finset.range D', |w kp| : ℝ) : ℂ) := by
    have hsplit : ∀ kp ∈ Finset.range D',
        (-1 : ℂ) ^ kp * zetaPow p (betaStarFn n c D' (kp + n / 2)) *
          (Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D' : ℝ))) : ℂ) =
        ((1 + zetaPow p c) / 2) * (w kp : ℂ) + ((1 - zetaPow p c) / 2) * ((|w kp| : ℝ) : ℂ) := by
      intro kp hkp
      have hlt : kp < D' := Finset.mem_range.mp hkp
      have hsign : betaStarFn n c D' (kp + n / 2) = if 0 ≤ w kp then 0 else (c : ℤ) := by
        rw [hfn kp hlt]
        have hw_eq : w kp =
            if n % 2 = 0 then (-1 : ℝ) ^ kp * Real.cos ((kp : ℝ) * Real.pi / (D' : ℝ))
            else (-1 : ℝ) ^ kp * Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by
          dsimp only [w]; rw [hw_cos_eq kp]; split_ifs <;> rfl
        rw [hw_eq]
        split_ifs <;> rfl
      rw [hsign]
      have hpowC : ((-1 : ℂ) ^ kp) *
          (Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D' : ℝ))) : ℂ) = (w kp : ℂ) := by
        dsimp only [w]; push_cast; rfl
      by_cases hw : 0 ≤ w kp
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), zetaPow_zero, mul_one, hpowC, abs_of_nonneg hw]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), abs_of_neg (lt_of_not_ge hw)]
        have hreord : (-1 : ℂ) ^ kp * zetaPow p (c : ℤ) *
            ↑(Real.cos (Real.pi * (↑(n % 2) - 2 * ↑kp) / (2 * ↑D'))) =
            zetaPow p (c : ℤ) * (w kp : ℂ) := by rw [← hpowC]; ring
        rw [hreord, Complex.ofReal_neg]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hz : ∑ kp ∈ Finset.range D', (w kp : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hw_sum_zero, Complex.ofReal_zero]
    rw [hz, mul_zero, zero_add, Complex.ofReal_sum]
  rw [hsum_abs]
  -- Now compute `∑_{kp < D'} |w kp|` in the even and odd cases using our telescoping identities!
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (D' : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) < 2 * (D' : ℝ) := by
      have : 1 < 2 * D' := by dsimp [D']; omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  split_ifs with hev
  · -- Even `n`: `∑_{kp < D'} |w kp| = 1 + 2 ∑_{k=1}^v cos(kπ/D') = 1 / sin(π/(2D'))`.
    have habs_even : ∑ kp ∈ Finset.range D', |w kp| =
        1 + 2 * ∑ k ∈ Finset.Icc 1 v, Real.cos ((k : ℝ) * Real.pi / (D' : ℝ)) := by
      have hterm : ∀ kp ∈ Finset.range D', |w kp| = |Real.cos ((kp : ℝ) * Real.pi / (D' : ℝ))| := by
        intro kp _
        dsimp only [w]
        rw [hw_cos_eq kp]
        simp only [hev, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm]
      -- Split `range (2v + 1)` into `{0}`, `Icc 1 v`, and `Icc (v+1) (2v)`.
      have hpart : Finset.range D' = {0} ∪ Finset.Icc 1 v ∪ Finset.Icc (v + 1) (2 * v) := by
        ext x; simp only [D', Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Icc]; omega
      have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 v) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega
      have hd2 : Disjoint ({0} ∪ Finset.Icc 1 v) (Finset.Icc (v + 1) (2 * v)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, abs_one]
      have hpos1 : ∀ k ∈ Finset.Icc 1 v,
          |Real.cos ((k : ℝ) * Real.pi / (D' : ℝ))| = Real.cos ((k : ℝ) * Real.pi / (D' : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        apply abs_of_nonneg
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · linarith [Real.pi_pos, show (0 : ℝ) ≤ (k : ℝ) * Real.pi / (D' : ℝ) by positivity]
        · rw [div_le_div_iff₀ hD'_pos (by norm_num)]
          have hk2 : (2 * k : ℝ) ≤ (D' : ℝ) := by
            have : 2 * k ≤ D' := by dsimp [D']; omega
            exact_mod_cast this
          nlinarith [Real.pi_pos]
      have hsym : ∑ k ∈ Finset.Icc (v + 1) (2 * v), |Real.cos ((k : ℝ) * Real.pi / (D' : ℝ))| =
          ∑ k ∈ Finset.Icc 1 v, Real.cos ((k : ℝ) * Real.pi / (D' : ℝ)) := by
        refine Finset.sum_bij (fun k _ => D' - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; dsimp [D']; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; dsimp [D'] at hab; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨D' - j, Finset.mem_Icc.mpr (by dsimp [D']; omega), by dsimp [D']; omega⟩
        · intro k hk
          have hle : k ≤ D' := by rw [Finset.mem_Icc] at hk; dsimp [D']; omega
          have harg : (k : ℝ) * Real.pi / (D' : ℝ) =
              Real.pi - ((D' - k : ℕ) : ℝ) * Real.pi / (D' : ℝ) := by
            rw [Nat.cast_sub hle]; field_simp [hD'_pos.ne']; ring
          rw [harg, Real.cos_pi_sub, abs_neg]
          exact hpos1 (D' - k) (Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; dsimp [D']; omega))
      rw [Finset.sum_congr rfl hpos1, hsym]; ring
    rw [habs_even]
    have hdir := dirichlet_even_sum (v := v)
    have hval : 1 + 2 * ∑ k ∈ Finset.Icc 1 v, Real.cos ((k : ℝ) * Real.pi / (D' : ℝ)) =
        (Real.sin (Real.pi / (2 * (D' : ℝ))))⁻¹ :=
      eq_inv_of_mul_eq_one_right hdir
    rw [hval]
    push_cast
    ring
  · -- Odd `n`: `∑_{kp < D'} |w kp| = 2 ∑_{k=1}^v cos((2k-1)π/(2D')) = cos(π/(2D')) / sin(π/(2D'))`.
    have hodd : n % 2 = 1 := by omega
    have hm_eq : n / 2 = (n - 1) / 2 := by omega
    have habs_odd : ∑ kp ∈ Finset.range D', |w kp| =
        2 * ∑ k ∈ Finset.Icc 1 v,
          Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by
      have hterm : ∀ kp ∈ Finset.range D',
          |w kp| = |Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)))| := by
        intro kp _
        dsimp only [w]
        rw [hw_cos_eq kp]
        simp only [hev, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hpart : Finset.range D' =
          {0} ∪ Finset.Icc 1 v ∪ {v + 1} ∪ Finset.Icc (v + 2) (2 * v) := by
        ext x; simp only [D', Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Icc]; omega
      have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 v) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      have hd2 : Disjoint ({0} ∪ Finset.Icc 1 v) ({v + 1} : Finset ℕ) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      have hd3 : Disjoint ({0} ∪ Finset.Icc 1 v ∪ {v + 1}) (Finset.Icc (v + 2) (2 * v)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      rw [hpart, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
        Finset.sum_singleton, Finset.sum_singleton]
      -- The `kp = v + 1` term has `cos(π/2) = 0`.
      have hmid : |Real.cos ((2 * ((v + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)))| = 0 := by
        have harg : (2 * ((v + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)) = Real.pi / 2 := by
          dsimp [D']; push_cast; field_simp [hD'_pos.ne']; ring
        rw [harg, Real.cos_pi_div_two, abs_zero]
      -- The `kp = 0` term equals the `k = 1` term.
      have hpos1 : ∀ k ∈ Finset.Icc 1 v,
          |Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)))| =
          Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        apply abs_of_nonneg
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have hnn : 0 ≤ (2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)) := by
            apply div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity)
          linarith [Real.pi_pos]
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hk2 : (2 * (k : ℝ) - 1) ≤ (D' : ℝ) := by
            have h2k : (2 * (k : ℝ)) ≤ (D' : ℝ) + 1 := by
              have hnat : 2 * k ≤ D' + 1 := by dsimp [D']; omega
              exact_mod_cast hnat
            linarith
          nlinarith [Real.pi_pos]
      have hzero : |Real.cos ((2 * ((0 : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)))| =
          Real.cos ((2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by
        have harg : (2 * ((0 : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)) =
            -((2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by norm_num; ring
        rw [harg, Real.cos_neg]
        exact hpos1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      -- Biject `Icc (v + 2) (2 * v)` onto `Icc 2 v` via `k ↦ D' + 1 - k`.
      have hsym : ∑ k ∈ Finset.Icc (v + 2) (2 * v),
            |Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)))| =
          ∑ k ∈ Finset.Icc 2 v,
            Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by
        refine Finset.sum_bij (fun k _ => D' + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; dsimp [D']; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; dsimp [D'] at hab; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨D' + 1 - j, Finset.mem_Icc.mpr (by dsimp [D']; omega), by dsimp [D']; omega⟩
        · intro k hk
          have hle : k ≤ D' + 1 := by rw [Finset.mem_Icc] at hk; dsimp [D']; omega
          have harg : (2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)) =
              Real.pi - (2 * ((D' + 1 - k : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ)) := by
            rw [Nat.cast_sub hle]; push_cast; field_simp [hD'_pos.ne']; ring
          rw [harg, Real.cos_pi_sub, abs_neg]
          exact hpos1 (D' + 1 - k) (Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; dsimp [D']; omega))
      have h12 : Real.cos ((2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) +
          ∑ k ∈ Finset.Icc 2 v, Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) =
          ∑ k ∈ Finset.Icc 1 v, Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) := by
        have hI : Finset.Icc 1 v = insert 1 (Finset.Icc 2 v) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
      rw [Finset.sum_congr rfl hpos1, hzero, hmid, hsym, add_zero]
      linarith
    rw [habs_odd, hm_eq]
    have hdir := dirichlet_odd_sum (v := v)
    have hsin_v : Real.sin ((v : ℝ) * Real.pi / (D' : ℝ)) =
        Real.cos (Real.pi / (2 * (D' : ℝ))) := by
      have harg : (v : ℝ) * Real.pi / (D' : ℝ) = Real.pi / 2 - Real.pi / (2 * (D' : ℝ)) := by
        dsimp [D']; push_cast; field_simp [hD'_pos.ne']; ring
      rw [harg, Real.sin_pi_div_two_sub]
    rw [hsin_v] at hdir
    have hval : 2 * ∑ k ∈ Finset.Icc 1 v,
          Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (D' : ℝ))) =
        Real.cos (Real.pi / (2 * (D' : ℝ))) / Real.sin (Real.pi / (2 * (D' : ℝ))) := by
      rw [eq_div_iff hsin_pos.ne']
      linarith
    rw [hval]
    push_cast
    ring

/-- **§7 Shift-Sign Guard (`[GKV12-E3]`):** The unshifted §1.2 sign choice
`r_{1.2}(k) = 0 if (-1)^k cos(π(n - 2k)/(2D)) ≥ 0 else c` differs from the §7 shifted choice
`betaStarFn` by multiplying `β` by `(-1)^(n/2)` (up to `w_k = 0` ties, which contribute `0`),
hence preserves `‖β*‖` identically while tracking the `(-1)^m` sign flip for odd `m = n / 2`. -/
theorem gkv12_sec7_shift_sign_guard {D : ℕ} (hD_odd : Odd D) (hD3 : 3 ≤ D) (n p c : ℕ) :
    let r12 : ℕ → ℤ := fun k =>
      if 0 ≤ (-1 : ℝ) ^ k * Real.cos (Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)))
      then 0 else (c : ℤ)
    betaSpec p D n 1 r12 =
      if (n / 2) % 2 = 0 then betaStar n p c D else -betaStar n p c D := by
  intro r12
  rw [← gkv12_thm3_1_betaStar hD_odd hD3 n p c]
  have hD_pos : 0 < D := by obtain ⟨v, rfl⟩ := hD_odd; omega
  let w : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * Real.cos (Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)))
  have hw0 : ∑ k ∈ Finset.range D, w k = 0 := sum_alt_cos_eq_zero hD_odd hD3 n
  -- Evaluate `betaSpec` for any `{0, c}` sign-aligned function via `∑ |w k|`.
  have heval_r12 : betaSpec p D n 1 r12 =
      (1 - zetaPow p c) * ((∑ k ∈ Finset.range D, |w k| : ℝ) : ℂ) := by
    unfold betaSpec
    have hsplit : ∀ k ∈ Finset.range D,
        (-1 : ℂ) ^ k * zetaPow p (r12 k) *
          (Real.cos (Real.pi * (1 : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) =
        ((1 + zetaPow p c) / 2) * (w k : ℂ) + ((1 - zetaPow p c) / 2) * ((|w k| : ℝ) : ℂ) := by
      intro k _
      have hpowC : (-1 : ℂ) ^ k *
          (Real.cos (Real.pi * (1 : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) = (w k : ℂ) := by
        dsimp only [w]; push_cast; simp [mul_one]
      dsimp only [r12]
      by_cases hw : 0 ≤ w k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), zetaPow_zero, mul_one, hpowC, abs_of_nonneg hw]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), abs_of_neg (lt_of_not_ge hw)]
        have hreord : (-1 : ℂ) ^ k * zetaPow p (c : ℤ) *
            ↑(Real.cos (Real.pi * 1 * (↑n - 2 * ↑k) / (2 * ↑D))) =
            zetaPow p (c : ℤ) * (w k : ℂ) := by rw [← hpowC]; ring
        rw [hreord, Complex.ofReal_neg]; ring
    simp only [Nat.cast_one]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hz : ∑ k ∈ Finset.range D, (w k : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hw0, Complex.ofReal_zero]
    rw [hz, mul_zero, zero_add, Complex.ofReal_sum]
    ring
  -- Compare with `betaStarFn`: for every `k < D`, `betaStarFn n c D k` selects `0` on `(-1)^m w_k ≥ 0`.
  have hrel : ∀ k ∈ Finset.range D,
      (-1 : ℂ) ^ k * zetaPow p (betaStarFn n c D k) *
        (Real.cos (Real.pi * (1 : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) =
      if (n / 2) % 2 = 0 then
        ((1 + zetaPow p c) / 2) * (w k : ℂ) + ((1 - zetaPow p c) / 2) * ((|w k| : ℝ) : ℂ)
      else
        ((1 + zetaPow p c) / 2) * (w k : ℂ) - ((1 - zetaPow p c) / 2) * ((|w k| : ℝ) : ℂ) := by
    intro k hk
    have hlt : k < D := Finset.mem_range.mp hk
    set m := n / 2
    set kp := (k + D - m % D) % D
    have hpowC : (-1 : ℂ) ^ k *
        (Real.cos (Real.pi * (1 : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) = (w k : ℂ) := by
      dsimp only [w]; push_cast; simp [mul_one]
    -- Show `(-1)^kp * cos(...) = (-1)^m * w k`!
    have hexq : ∃ q : ℕ, kp + m = k + q * D := by
      have hm_lt : m % D < D := Nat.mod_lt m hD_pos
      have hdm : m / D * D + m % D = m := Nat.div_add_mod' m D
      by_cases hle : m % D ≤ k
      · have hkp_eq : kp = k - m % D := by
          dsimp only [kp]
          rw [show k + D - m % D = (k - m % D) + D by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        refine ⟨m / D, ?_⟩
        rw [hkp_eq]; omega
      · have hkp_eq : kp = k + D - m % D := Nat.mod_eq_of_lt (by omega)
        refine ⟨m / D + 1, ?_⟩
        rw [hkp_eq, add_mul, one_mul]; omega
    obtain ⟨q, hq⟩ := hexq
    have hsign_val :
        (if n % 2 = 0 then (-1 : ℝ) ^ kp * Real.cos ((kp : ℝ) * Real.pi / (D : ℝ))
         else (-1 : ℝ) ^ kp * Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D : ℝ)))) =
        (-1 : ℝ) ^ m * w k := by
      have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos)
      have hn_eq : (n : ℝ) = 2 * (m : ℝ) + ((n % 2 : ℕ) : ℝ) := by
        have hnat : n = 2 * m + n % 2 := (Nat.div_add_mod n 2).symm
        have hcast : (n : ℝ) = ((2 * m + n % 2 : ℕ) : ℝ) := congrArg Nat.cast hnat
        push_cast at hcast
        exact hcast
      have hqR : (kp : ℝ) + (m : ℝ) = (k : ℝ) + (q : ℝ) * (D : ℝ) := by exact_mod_cast hq
      have hcos_shift : Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ))) =
          (-1 : ℝ) ^ q * Real.cos (Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) := by
        have harg : Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)) =
            Real.pi * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)) - (q : ℝ) * Real.pi := by
          rw [hn_eq]; field_simp [hDR]; nlinarith
        rw [harg]
        have hqcos : ∀ t : ℝ, ∀ j : ℕ, Real.cos (t - (j : ℝ) * Real.pi) = (-1 : ℝ) ^ j * Real.cos t := by
          intro t j; induction j with
          | zero => simp
          | succ j ih =>
              rw [show t - ((j + 1 : ℕ) : ℝ) * Real.pi = (t - (j : ℝ) * Real.pi) - Real.pi by
                push_cast; ring, Real.cos_sub_pi, ih, pow_succ]; ring
        exact hqcos _ q
      have hcos_match :
          (if n % 2 = 0 then Real.cos ((kp : ℝ) * Real.pi / (D : ℝ))
           else Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D : ℝ)))) =
          Real.cos (Real.pi * (((n % 2 : ℕ) : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ))) := by
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte, Nat.cast_zero]
          have : Real.pi * ((0 : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)) =
              -((kp : ℝ) * Real.pi / (D : ℝ)) := by ring
          rw [this, Real.cos_neg]
        · have hodd : n % 2 = 1 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hev), hodd, Nat.cast_one]
          have : Real.pi * ((1 : ℝ) - 2 * (kp : ℝ)) / (2 * (D : ℝ)) =
              -((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D : ℝ))) := by ring
          rw [this, Real.cos_neg]
      have hpowR : (-1 : ℝ) ^ kp * (-1 : ℝ) ^ q = (-1 : ℝ) ^ m * (-1 : ℝ) ^ k := by
        have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ kp = (-1 : ℝ) ^ k * (-1 : ℝ) ^ q := by
          rw [← pow_add, add_comm m kp, hq, pow_add, pow_mul', hD_odd.neg_one_pow]
        have hmsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        have hqsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ kp * (-1 : ℝ) ^ q
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((-1 : ℝ) ^ kp * (-1 : ℝ) ^ q) := by rw [hmsq, one_mul]
          _ = (-1 : ℝ) ^ m * (((-1 : ℝ) ^ m * (-1 : ℝ) ^ kp) * (-1 : ℝ) ^ q) := by ring
          _ = (-1 : ℝ) ^ m * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ q) * (-1 : ℝ) ^ q) := by rw [h1]
          _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q)) := by ring
          _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ k := by rw [hqsq, mul_one]
      have hite_mul :
          (if n % 2 = 0 then (-1 : ℝ) ^ kp * Real.cos ((kp : ℝ) * Real.pi / (D : ℝ))
           else (-1 : ℝ) ^ kp * Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D : ℝ)))) =
          (-1 : ℝ) ^ kp * (if n % 2 = 0 then Real.cos ((kp : ℝ) * Real.pi / (D : ℝ))
           else Real.cos ((2 * (kp : ℝ) - 1) * Real.pi / (2 * (D : ℝ)))) := by
        split_ifs <;> rfl
      rw [hite_mul, hcos_match, hcos_shift]
      dsimp only [w]
      calc (-1 : ℝ) ^ kp * ((-1 : ℝ) ^ q * Real.cos (Real.pi * (↑n - 2 * ↑k) / (2 * ↑D)))
          = ((-1 : ℝ) ^ kp * (-1 : ℝ) ^ q) * Real.cos (Real.pi * (↑n - 2 * ↑k) / (2 * ↑D)) := by ring
        _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * Real.cos (Real.pi * (↑n - 2 * ↑k) / (2 * ↑D))) := by
              rw [hpowR]; ring
    have hbfn : betaStarFn n c D k = if 0 ≤ (-1 : ℝ) ^ m * w k then 0 else (c : ℤ) := by
      unfold betaStarFn
      dsimp only [m, kp] at hsign_val ⊢
      split_ifs at hsign_val ⊢ <;> linarith
    rw [hbfn]
    by_cases hm_ev : m % 2 = 0
    · simp only [hm_ev, ↓reduceIte]
      have hpm : (-1 : ℝ) ^ m = 1 := Even.neg_one_pow (Nat.even_iff.mpr hm_ev)
      rw [hpm, one_mul]
      by_cases hw : 0 ≤ w k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), zetaPow_zero, mul_one, hpowC, abs_of_nonneg hw]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), abs_of_neg (lt_of_not_ge hw)]
        have hr : (-1 : ℂ) ^ k * zetaPow p (c : ℤ) *
            ↑(Real.cos (Real.pi * 1 * (↑n - 2 * ↑k) / (2 * ↑D))) =
            zetaPow p (c : ℤ) * (w k : ℂ) := by rw [← hpowC]; ring
        rw [hr, Complex.ofReal_neg]; ring
    · simp only [hm_ev, ↓reduceIte]
      have hpm : (-1 : ℝ) ^ m = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      rw [hpm, neg_one_mul]
      by_cases hw : w k = 0
      · have h0L : (-1 : ℂ) ^ k * zetaPow p (if 0 ≤ -w k then 0 else ↑c) *
            ↑(Real.cos (Real.pi * 1 * (↑n - 2 * ↑k) / (2 * ↑D))) =
            zetaPow p (if 0 ≤ -w k then 0 else ↑c) * (w k : ℂ) := by rw [← hpowC]; ring
        rw [h0L, hw, abs_zero]; simp
      · by_cases hwpos : 0 < w k
        · have hng : ¬ (0 ≤ -w k) := by linarith
          rw [ite_eq_right_of_eq_false _ _ (eq_false hng), abs_of_pos hwpos]
          have hr : (-1 : ℂ) ^ k * zetaPow p (c : ℤ) *
              ↑(Real.cos (Real.pi * 1 * (↑n - 2 * ↑k) / (2 * ↑D))) =
              zetaPow p (c : ℤ) * (w k : ℂ) := by rw [← hpowC]; ring
          rw [hr]; ring
        · have hwneg : w k < 0 := lt_of_le_of_ne (le_of_not_gt hwpos) hw
          have hps : 0 ≤ -w k := by linarith
          rw [ite_eq_left_of_eq_true _ _ (eq_true hps), zetaPow_zero, mul_one, hpowC,
            abs_of_neg hwneg, Complex.ofReal_neg]
          ring
  have heval_fn : betaSpec p D n 1 (betaStarFn n c D) =
      if (n / 2) % 2 = 0 then (1 - zetaPow p c) * ((∑ k ∈ Finset.range D, |w k| : ℝ) : ℂ)
      else -((1 - zetaPow p c) * ((∑ k ∈ Finset.range D, |w k| : ℝ) : ℂ)) := by
    unfold betaSpec
    simp only [Nat.cast_one]
    rw [Finset.sum_congr rfl hrel]
    have hz : ∑ k ∈ Finset.range D, (w k : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hw0, Complex.ofReal_zero]
    by_cases hm_ev : (n / 2) % 2 = 0
    · simp only [hm_ev, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, zero_add,
        Complex.ofReal_sum]
      ring
    · simp only [hm_ev, ↓reduceIte, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, zero_sub,
        Complex.ofReal_sum]
      ring
  rw [heval_r12, heval_fn]
  split_ifs <;> ring

/-- Exact norm of `1 - ζ_p^c` for `0 ≤ c ≤ p`: `‖1 - ζ_p^c‖ = 2 * sin (π c / p)`. -/
theorem norm_one_sub_zetaPow {p c : ℕ} (hp : 0 < p) (hc : c ≤ p) :
    ‖1 - zetaPow p c‖ = 2 * Real.sin (Real.pi * (c : ℝ) / (p : ℝ)) := by
  have hp_ne : p ≠ 0 := Nat.pos_iff_ne_zero.mp hp
  have hfact : 1 - zetaPow p c =
      (-2 * Complex.I * (Real.sin (Real.pi * (c : ℝ) / (p : ℝ)) : ℂ)) * zetaPow (2 * p) c := by
    have h1 : (1 : ℂ) = zetaPow (2 * p) (-(c : ℤ)) * zetaPow (2 * p) c := by
      rw [← zetaPow_add, neg_add_cancel, zetaPow_zero]
    have h2 : zetaPow p c = zetaPow (2 * p) c * zetaPow (2 * p) c := by
      rw [← zetaPow_add]
      have hm : (c : ℤ) + (c : ℤ) = (c : ℤ) * (2 : ℕ) := by push_cast; ring
      rw [hm, mul_comm 2 p, zetaPow_mul_scale (by decide : (2 : ℕ) ≠ 0)]
    rw [h1, h2, ← sub_mul]
    congr 1
    unfold zetaPow
    set θ : ℝ := Real.pi * (c : ℝ) / (p : ℝ)
    have harg1 : (2 * Real.pi * ((-(c : ℤ) : ℤ) : ℝ) / ((2 * p : ℕ) : ℝ) : ℝ) = -θ := by
      dsimp [θ]; push_cast; ring
    have harg2 : (2 * Real.pi * (((c : ℤ) : ℤ) : ℝ) / ((2 * p : ℕ) : ℝ) : ℝ) = θ := by
      dsimp [θ]; push_cast; ring
    rw [harg1, harg2, Complex.ofReal_sin, Complex.sin]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hneg : ((-θ : ℝ) : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by push_cast; ring
    rw [hneg]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    rw [hI2]; ring
  rw [hfact, norm_mul, zetaPow_norm, mul_one, norm_mul, norm_mul, norm_neg,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_I, mul_one, Complex.norm_real]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (c : ℝ) / (p : ℝ)) := by
    apply Real.sin_nonneg_of_mem_Icc
    constructor
    · positivity
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hp)]
      have hcR : (c : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hc
      nlinarith [Real.pi_pos]
  rw [Real.norm_of_nonneg hsin_nn]

/-- Exact norm of `betaStar n p c D` for odd `D ≥ 3`, `0 < p`, `c ≤ p`. -/
theorem norm_betaStar {D p c : ℕ} (hD_odd : Odd D) (hD3 : 3 ≤ D) (hp : 0 < p) (hc : c ≤ p)
    (n : ℕ) :
    ‖betaStar n p c D‖ =
      if n % 2 = 0 then
        2 * Real.sin (Real.pi * (c : ℝ) / (p : ℝ)) / Real.sin (Real.pi / (2 * (D : ℝ)))
      else
        2 * Real.sin (Real.pi * (c : ℝ) / (p : ℝ)) *
          Real.cos (Real.pi / (2 * (D : ℝ))) / Real.sin (Real.pi / (2 * (D : ℝ))) := by
  rw [betaStar_simplified hD_odd hD3]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (D : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) < 2 * (D : ℝ) := by exact_mod_cast (by omega : 1 < 2 * D)
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (D : ℝ))) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (D : ℝ)) by positivity]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
      nlinarith [Real.pi_pos]
  split_ifs
  · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_one_sub_zetaPow hp hc, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
  · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_one_sub_zetaPow hp hc, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hcos_pos.le, Real.norm_of_nonneg hsin_pos.le]
    ring

/-- **Lemma 3.3 (Part 1 — Repaired `p = D = 3` Even/Odd Correction `[GKV12-E2]`):**
TR12-160 (L549 & L2408) swaps the even and odd `n` values at `p = D = 3`. The true exact values
from Theorem 3.1 are `‖β*‖² = 12` (`‖β*‖ = 2√3`) for **even** `n` and `‖β*‖² = 9` (`‖β*‖ = 3`)
for **odd** `n`. -/
theorem gkv12_lem3_3_p3_D3_repaired (n : ℕ) :
    (n % 2 = 0 → ‖betaStar n 3 1 3‖ ^ 2 = 12 ∧ ‖betaStar n 3 1 3‖ = 2 * Real.sqrt 3) ∧
    (n % 2 = 1 → ‖betaStar n 3 1 3‖ ^ 2 = 9 ∧ ‖betaStar n 3 1 3‖ = 3) := by
  have hnorm := norm_betaStar (D := 3) (p := 3) (c := 1) ⟨1, rfl⟩ le_rfl (by omega) (by omega) n
  have hs3 : Real.sin (Real.pi * (1 : ℝ) / (3 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [mul_one]; exact Real.sin_pi_div_three
  have hs6 : Real.sin (Real.pi / (2 * (3 : ℝ))) = 1 / 2 := by
    rw [show (2 : ℝ) * 3 = 6 by norm_num]; exact Real.sin_pi_div_six
  have hc6 : Real.cos (Real.pi / (2 * (3 : ℝ))) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * 3 = 6 by norm_num]; exact Real.cos_pi_div_six
  constructor
  · intro hev
    simp only [hev, ↓reduceIte] at hnorm
    push_cast at hnorm
    rw [hs3, hs6] at hnorm
    have hval : ‖betaStar n 3 1 3‖ = 2 * Real.sqrt 3 := by linarith
    refine ⟨?_, hval⟩
    rw [hval, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · intro hodd
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hnorm
    push_cast at hnorm
    rw [hs3, hs6, hc6] at hnorm
    have hval : ‖betaStar n 3 1 3‖ = 3 := by
      rw [hnorm]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    refine ⟨?_, hval⟩
    rw [hval]; norm_num

/-- Elementary quadratic lower bound `1 - x^2 / 2 ≤ cos x` for all `x ≥ 0`. -/
theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      convert (hasDerivAt_const t (1 : ℝ)).sub hp using 1; ring
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hf_deriv t).deriv]
      linarith [hsin t ht.le]
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero, sq, zero_mul, zero_div, sub_zero, sub_self] at hle
  linarith

/-- **Lemma 3.3 (Part 2 — Uniform Lower Bound `|β*|/D > 1.04`):** For every odd `p ≥ 3`,
odd `D ≥ 5`, and every `n : ℕ`, with `c = (p - 1) / 2`, `‖betaStar n p c D‖ / D > 104 / 100`. -/
theorem gkv12_lem3_3_D_ge_5 {p D : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (hD_odd : Odd D) (hD5 : 5 ≤ D) (n : ℕ) :
    (104 / 100 : ℝ) < ‖betaStar n p ((p - 1) / 2) D‖ / (D : ℝ) := by
  have hp_pos : 0 < p := by omega
  have hc_le : (p - 1) / 2 ≤ p := by omega
  have hnorm := norm_betaStar hD_odd (by omega : 3 ≤ D) hp_pos hc_le n
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD5R : (5 : ℝ) ≤ D := by exact_mod_cast hD5
  have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  -- Bound `2 * sin(π c / p) = 2 * cos(π / (2p)) ≥ 2 * cos(π/6) = √3`.
  have h2c : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
  have hsin_c : Real.sqrt 3 / 2 ≤ Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) := by
    have harg : Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ) =
        Real.pi / 2 - Real.pi / (2 * (p : ℝ)) := by
      have h2cR : 2 * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        have h1 : 1 ≤ p := by omega
        have hcast : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := congrArg Nat.cast h2c
        rw [Nat.cast_sub h1] at hcast
        push_cast at hcast
        exact hcast
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      field_simp [hp_ne]; linarith
    rw [harg, Real.sin_pi_div_two_sub, ← Real.cos_pi_div_six]
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by positivity, by
        rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
  -- Bound `sin(π/(2D)) < π/(2D)` and `cos(π/(2D)) ≥ cos(π/10) ≥ 1 - (π/10)^2/2`.
  have hsin_lt : Real.sin (Real.pi / (2 * (D : ℝ))) < Real.pi / (2 * (D : ℝ)) :=
    Real.sin_lt (by positivity)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (D : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hcos_ge : 1 - (Real.pi / 10) ^ 2 / 2 ≤ Real.cos (Real.pi / (2 * (D : ℝ))) := by
    have h1 := one_sub_sq_div_two_le_cos (x := Real.pi / (2 * (D : ℝ))) (by positivity)
    have h2 : Real.pi / (2 * (D : ℝ)) ≤ Real.pi / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    have hsq : (Real.pi / (2 * (D : ℝ))) ^ 2 ≤ (Real.pi / 10) ^ 2 := by
      nlinarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (D : ℝ)) by positivity]
    linarith
  have hcos_le1 : Real.cos (Real.pi / (2 * (D : ℝ))) ≤ 1 := Real.cos_le_one _
  -- Unified lower bound for both even and odd `n`: `‖betaStar‖ ≥ √3 * cos(π/(2D)) / sin(π/(2D))`.
  have hlow : Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / (Real.pi / (2 * (D : ℝ))) <
      ‖betaStar n p ((p - 1) / 2) D‖ := by
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hcos_lb_pos : 0 < 1 - (Real.pi / 10) ^ 2 / 2 := by nlinarith [Real.pi_pos]
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [hnorm]
    split_ifs
    · have hnum : Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) ≤
          2 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) := by
        have h1 : 1 - (Real.pi / 10) ^ 2 / 2 ≤ 1 := by nlinarith [Real.pi_pos]
        nlinarith
      calc Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / (Real.pi / (2 * (D : ℝ)))
          < Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / Real.sin (Real.pi / (2 * (D : ℝ))) :=
            div_lt_div_of_pos_left (mul_pos hsqrt_pos hcos_lb_pos) hsin_pos hsin_lt
        _ ≤ 2 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) /
            Real.sin (Real.pi / (2 * (D : ℝ))) :=
            div_le_div_of_nonneg_right hnum hsin_pos.le
    · have hnum : Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) ≤
          2 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) *
            Real.cos (Real.pi / (2 * (D : ℝ))) := by
        exact mul_le_mul (by linarith) hcos_ge hcos_lb_pos.le (by linarith)
      calc Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / (Real.pi / (2 * (D : ℝ)))
          < Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / Real.sin (Real.pi / (2 * (D : ℝ))) :=
            div_lt_div_of_pos_left (mul_pos hsqrt_pos hcos_lb_pos) hsin_pos hsin_lt
        _ ≤ 2 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) *
            Real.cos (Real.pi / (2 * (D : ℝ))) / Real.sin (Real.pi / (2 * (D : ℝ))) :=
            div_le_div_of_nonneg_right hnum hsin_pos.le
  -- Divide by `D` and verify `2 * √3 * (1 - (π/10)^2/2) / π > 104 / 100`.
  have hsimp : Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / (Real.pi / (2 * (D : ℝ))) / (D : ℝ) =
      2 * Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / Real.pi := by
    field_simp [hD_pos.ne', Real.pi_ne_zero]
  have hnum_gt : (104 / 100 : ℝ) < 2 * Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi_sq : (Real.pi / 10) ^ 2 < 0.0987 := by nlinarith [Real.pi_pos, hpi_ub]
    have hfac : (0.95065 : ℝ) < 1 - (Real.pi / 10) ^ 2 / 2 := by linarith
    have hprod : (3.293 : ℝ) < 2 * Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) := by
      nlinarith [hsq3, hfac]
    nlinarith [hpi_ub, hprod]
  calc (104 / 100 : ℝ)
      < 2 * Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / Real.pi := hnum_gt
    _ = Real.sqrt 3 * (1 - (Real.pi / 10) ^ 2 / 2) / (Real.pi / (2 * (D : ℝ))) / (D : ℝ) := hsimp.symm
    _ < ‖betaStar n p ((p - 1) / 2) D‖ / (D : ℝ) := div_lt_div_of_pos_right hlow hD_pos

/-- **Lemma 3.3 (Part 3 — Exact Asymptotic Limit):** For every odd `p ≥ 3`, `c = (p - 1) / 2`, and
fixed `n`, as odd `D = 2k + 3 → ∞`,
`‖betaStar n p c (2k + 3)‖ / (2k + 3) → 4 * sin(πc/p) / π ≥ 2√3 / π > 1.102`. -/
theorem gkv12_lem3_3_limit {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) (n : ℕ) :
    Filter.Tendsto (fun k : ℕ => ‖betaStar n p ((p - 1) / 2) (2 * k + 3)‖ / ((2 * k + 3 : ℕ) : ℝ))
      Filter.atTop
      (nhds (4 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) / Real.pi)) ∧
    2 * Real.sqrt 3 / Real.pi ≤
      4 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) / Real.pi ∧
    (1102 / 1000 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by
  have hp_pos : 0 < p := by omega
  have hc_le : (p - 1) / 2 ≤ p := by omega
  -- Let `x k = π / (2 * (2k + 3)) → 0` as `k → ∞`.
  let x : ℕ → ℝ := fun k => Real.pi / (2 * ((2 * k + 3 : ℕ) : ℝ))
  have hx_tend : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun k : ℕ => ((k + 3 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        h1.comp (Filter.tendsto_add_atTop_nat 3)
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) h2
      apply inv_anti₀ (Nat.cast_pos.mpr (by omega))
      exact_mod_cast (by omega : k + 3 ≤ 2 * k + 3)
    have h3 : Filter.Tendsto (fun k : ℕ => (Real.pi / 2) * ((2 * k + 3 : ℕ) : ℝ)⁻¹)
        Filter.atTop (nhds ((Real.pi / 2) * 0)) := hinv.const_mul (Real.pi / 2)
    simpa [x, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h3
  have hsinc : Filter.Tendsto (fun k : ℕ => Real.sin (x k) / x k) Filter.atTop (nhds 1) := by
    have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    have hx_ne : ∀ k : ℕ, x k ≠ 0 := fun k => by dsimp [x]; positivity
    have hsub : Filter.Tendsto x Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
        (Filter.Eventually.of_forall fun k => Set.mem_compl_singleton_iff.mpr (hx_ne k))
    have hcomp := hd.comp hsub
    simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using hcomp
  have hinv_sinc : Filter.Tendsto (fun k : ℕ => x k / Real.sin (x k)) Filter.atTop (nhds 1) := by
    have h := hsinc.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [inv_div] using h
  have hcos_tend : Filter.Tendsto (fun k : ℕ => Real.cos (x k)) Filter.atTop (nhds 1) := by
    have hc := Real.continuous_cos.continuousAt.tendsto.comp hx_tend
    simpa [Function.comp_def, Real.cos_zero] using hc
  refine ⟨?_, ?_, ?_⟩
  · have heq : ∀ k : ℕ,
        ‖betaStar n p ((p - 1) / 2) (2 * k + 3)‖ / ((2 * k + 3 : ℕ) : ℝ) =
        (4 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) / Real.pi) *
          (x k / Real.sin (x k)) * (if n % 2 = 0 then 1 else Real.cos (x k)) := by
      intro k
      have hD_odd : Odd (2 * k + 3) := ⟨k + 1, by omega⟩
      rw [norm_betaStar hD_odd (by omega) hp_pos hc_le n]
      have hDp : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [x]
      split_ifs <;> field_simp [hDp, Real.pi_ne_zero] <;> ring
    simp_rw [heq]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, mul_one]
      have h := hinv_sinc.const_mul
        (4 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) / Real.pi)
      simpa using h
    · simp only [hev, ↓reduceIte]
      have h1 := hinv_sinc.const_mul
        (4 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) / Real.pi)
      have h2 := h1.mul hcos_tend
      simpa using h2
  · have h2c : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
    have hsin_c : Real.sqrt 3 / 2 ≤ Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) := by
      have harg : Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ) =
          Real.pi / 2 - Real.pi / (2 * (p : ℝ)) := by
        have h2cR : 2 * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          have h1 : 1 ≤ p := by omega
          have hcast : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := congrArg Nat.cast h2c
          rw [Nat.cast_sub h1] at hcast
          push_cast at hcast
          exact hcast
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hp_ne]; linarith
      rw [harg, Real.sin_pi_div_two_sub, ← Real.cos_pi_div_six]
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
          nlinarith [Real.pi_pos]⟩
      · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        nlinarith [Real.pi_pos]
    rw [div_le_div_iff_of_pos_right Real.pi_pos]
    linarith
  · rw [lt_div_iff₀ Real.pi_pos]
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith

end PNP.GKV12SpectralCorrelationCore
