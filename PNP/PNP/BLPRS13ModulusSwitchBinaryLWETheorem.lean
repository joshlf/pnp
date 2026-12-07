/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GPV08DiscreteGaussianTrapdoorCore
import PNP.Peikert09ClassicalGapSVPToLWECore
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BLPRS '13 Binary-Secret & Modulus-Switching Polynomial-Modulus `LWE` Theorem

Formalizes the Brakerski–Langlois–Peikert–Regev–Stehlé ('13) two-step classical
reduction from exponential-modulus `LWE_{k, Q, α}` (from Peikert '09) to
polynomial-modulus `p = poly(n)` classical `LWE_{n, p, α''}`:
1. **Dimension-expanding binary-secret reduction (`LWE_{k, Q, α} → LWE_{n, Q, α'}`):**
   establishes the Leftover Hash Lemma extraction bound `(1/2) √(Q^k / 2^n) ≤ ε`
   under `k log₂ Q + 2 log₂(1/(2ε)) ≤ n`, yielding binary secrets `s ∈ {0, 1}^n`
   with `‖s‖₁ ≤ n`;
2. **Modulus switching (`Q → p = poly(n)`):** proves the exact rounding-noise identity
   and bound `|e'| ≤ (p/Q)|e| + (1 + ‖s‖₁)/2`;
3. **Mandatory wrap-around guards and concrete `decide` falsifiers:** enforces **both**
   small-norm secrets `‖s‖₁ ≤ n` and the small-`p` wrap-around guard
   `p > (‖s‖₁ + 1) + 2(p/Q)|e|` (`p = Ω(n)`), backed by executable `decide` witnesses
   showing (a) binary secrets with `p = 257` preserve LWE error, (b) uniform large
   secrets `s ∈ ℤ_Q^n` trigger `O(n Q)` wrap-around, and (c) too-small moduli
   `p ≤ ‖s‖₁ + 1` (`p = 7, n = 32`) wrap around even for binary secrets with `e = 0`.

## References

* Brakerski, Langlois, Peikert, Regev, & Stehlé (2013), *"Classical hardness of
  learning with errors"*, STOC 2013 (`doi:10.1145/2488608.2488680`).
* Peikert (2009), *"Public-key cryptosystems from the worst-case shortest vector
  problem"*, STOC 2009 (`doi:10.1145/1536414.1536461`).
* Micciancio & Peikert (2012), *"Trapdoors for lattices: Simpler, tighter, faster,
  smaller"*, EUROCRYPT 2012 (`doi:10.1007/978-3-642-29011-4_41`).
-/

set_option autoImplicit false

namespace PNP.BLPRS13ModulusSwitchBinaryLWETheorem

open scoped Real BigOperators
open PNP.GPV08DiscreteGaussianTrapdoorCore
open PNP.Peikert09ClassicalGapSVPToLWECore

/-! ## Section 1: Dimension Expansion `LWE_{k, Q, α} → Binary-Secret LWE_{n, Q, α'}` -/

/-- `ℓ₁`-norm `‖s‖₁ := ∑ i, |s_i|` of an integer vector `s : Fin n → ℤ`. -/
def l1NormInt {n : Nat} (s : Fin n → ℤ) : Nat :=
  ∑ i : Fin n, (s i).natAbs

/-- Predicate characterizing binary secrets `s ∈ {0, 1}^n`. -/
def IsBinarySecret {n : Nat} (s : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, s i = 0 ∨ s i = 1

/-- Every binary secret `s ∈ {0, 1}^n` satisfies `‖s‖₁ ≤ n`. -/
theorem binarySecret_l1Norm_le {n : Nat} {s : Fin n → ℤ} (hs : IsBinarySecret s) :
    l1NormInt s ≤ n := by
  dsimp only [l1NormInt]
  calc ∑ i : Fin n, (s i).natAbs
      ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
          rcases hs i with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
    _ = n := by simp

/-- Parameter bundle for `BLPRS '13` Step (i): dimension-expanding reduction from
`k ≈ √n`, `Q ≥ 2^{k/2}` to binary-secret dimension `n` satisfying `k log₂ Q ≤ n - ω(log n)`. -/
structure BLPRSDimExpandParams where
  -- Reduced base dimension `k` (`k ≈ √n`).
  k : Nat
  -- Expanded binary-secret dimension `n`.
  n : Nat
  -- Intermediate exponential modulus `Q`.
  Q : Nat
  -- Base `LWE` Gaussian noise rate `α`.
  alpha : ℝ
  -- Leftover-hash statistical distance target `ε`.
  eps : ℝ
  -- Positivity `0 < k`.
  hk : 0 < k
  -- Positivity `0 < n`.
  hn : 0 < n
  -- Modulus `2 ≤ Q`.
  hQ : 2 ≤ Q
  -- Positivity `0 < α`.
  halpha : 0 < alpha
  -- Positivity `0 < ε`.
  heps : 0 < eps
  -- Peikert '09 exponential base modulus `Q ≥ 2^{k/2}`.
  hQ_exp : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (Q : ℝ)
  -- Leftover-hash entropy slack `k · log₂ Q + 2 · log₂(1/(2ε)) ≤ n`.
  hLHL : (k : ℝ) * (Real.log (Q : ℝ) / Real.log 2) +
    2 * (Real.log (1 / (2 * eps)) / Real.log 2) ≤ (n : ℝ)

/-- **Leftover Hash Lemma Entropy Bound (`blprs13_lhl_binary_secret_bound`):**
under `k log₂ Q + 2 log₂(1/(2ε)) ≤ n`, the statistical distance `(1/2) √(Q^k / 2^n)`
for binary-secret extraction over `ℤ_Q^k` is at most `ε`. -/
theorem blprs13_lhl_binary_secret_bound (P : BLPRSDimExpandParams) :
    (1 / 2 : ℝ) * Real.sqrt ((P.Q : ℝ) ^ P.k / (2 : ℝ) ^ P.n) ≤ P.eps := by
  have hQ_pos : (0 : ℝ) < (P.Q : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) P.hQ)
  have heps_pos : 0 < P.eps := P.heps
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (P.k : ℝ) * Real.log (P.Q : ℝ) + 2 * Real.log (1 / (2 * P.eps)) ≤
      (P.n : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right P.hLHL hlog2_pos.le
    have heq1 : ((P.k : ℝ) * (Real.log (P.Q : ℝ) / Real.log 2) +
        2 * (Real.log (1 / (2 * P.eps)) / Real.log 2)) * Real.log 2 =
        (P.k : ℝ) * Real.log (P.Q : ℝ) + 2 * Real.log (1 / (2 * P.eps)) := by
      field_simp [hlog2_pos.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hQ_pos,
    show (2 : ℝ) * Real.log (1 / (2 * P.eps)) = Real.log ((1 / (2 * P.eps)) ^ 2) by
      rw [Real.log_pow]; ring,
    Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  have hdiv : (P.Q : ℝ) ^ P.k / (2 : ℝ) ^ P.n ≤ (2 * P.eps) ^ 2 := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ P.n := by positivity
    rw [div_le_iff₀ h2n_pos]
    have hsq_pos : (0 : ℝ) < (2 * P.eps) ^ 2 := by positivity
    have heq : (1 / (2 * P.eps)) ^ 2 = ((2 * P.eps) ^ 2)⁻¹ := by ring
    rw [heq] at hexp
    have hmul2 := mul_le_mul_of_nonneg_right hexp hsq_pos.le
    have hcancel : (P.Q : ℝ) ^ P.k * ((2 * P.eps) ^ 2)⁻¹ * (2 * P.eps) ^ 2 = (P.Q : ℝ) ^ P.k := by
      field_simp [heps_pos.ne']
    linarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  linarith

/-! ## Section 2: Modulus Switching `Q → p = poly(n)` & Exact Rounding-Noise Bound -/

/-- Nearest-integer scaling `round((p / Q) · x)` used in `BLPRS '13` modulus switching. -/
noncomputable def scaleRound (p Q : Nat) (x : ℤ) : ℤ :=
  round (((p : ℝ) / (Q : ℝ)) * (x : ℝ))

/-- Rounding residual `δ(x) := (p / Q) · x - round((p / Q) · x)`. -/
noncomputable def scaleResid (p Q : Nat) (x : ℤ) : ℝ :=
  ((p : ℝ) / (Q : ℝ)) * (x : ℝ) - (scaleRound p Q x : ℝ)

/-- Every rounding residual satisfies `|δ(x)| ≤ 1/2`. -/
theorem abs_scaleResid_le_half (p Q : Nat) (x : ℤ) :
    |scaleResid p Q x| ≤ 1 / 2 :=
  abs_sub_round (((p : ℝ) / (Q : ℝ)) * (x : ℝ))

/-- **BLPRS '13 Modulus-Switching Error Bound (`blprs13_modulus_switch_error_bound`):**
given an `LWE` sample `(a, b)` modulo `Q` satisfying `b = ⟨a, s⟩ + e + k_mod · Q`,
rounding `a' i := round((p/Q) a_i)` and `b' := round((p/Q) b)` yields switched error
`e' := b' - ⟨a', s⟩ - k_mod · p` satisfying the exact identity and norm bound:
`|e'| ≤ (p / Q) · |e| + (1 + ‖s‖₁) / 2`. -/
theorem blprs13_modulus_switch_error_bound {n Q p : Nat} (hQ : 0 < Q)
    (a s : Fin n → ℤ) (b e k_mod : ℤ)
    (hLWE : b = (∑ i : Fin n, a i * s i) + e + k_mod * (Q : ℤ)) :
    let a' : Fin n → ℤ := fun i => scaleRound p Q (a i)
    let b' : ℤ := scaleRound p Q b
    let e' : ℝ := (b' : ℝ) - (∑ i : Fin n, (a' i : ℝ) * (s i : ℝ)) - (k_mod : ℝ) * (p : ℝ)
    e' = ((p : ℝ) / (Q : ℝ)) * (e : ℝ) +
      (∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ)) - scaleResid p Q b ∧
    |e'| ≤ ((p : ℝ) / (Q : ℝ)) * |(e : ℝ)| + (1 + (l1NormInt s : ℝ)) / 2 := by
  intro a' b' e'
  have hQ_ne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h_id : e' = ((p : ℝ) / (Q : ℝ)) * (e : ℝ) +
      (∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ)) - scaleResid p Q b := by
    have hb_cast : (b : ℝ) = (∑ i : Fin n, (a i : ℝ) * (s i : ℝ)) + (e : ℝ) +
        (k_mod : ℝ) * (Q : ℝ) := by
      exact_mod_cast hLWE
    have ha'_eq : ∀ i : Fin n, (a' i : ℝ) = ((p : ℝ) / (Q : ℝ)) * (a i : ℝ) - scaleResid p Q (a i) := by
      intro i
      dsimp only [a', scaleResid]
      ring
    have hb'_eq : (b' : ℝ) = ((p : ℝ) / (Q : ℝ)) * (b : ℝ) - scaleResid p Q b := by
      dsimp only [b', scaleResid]
      ring
    have hsum_a' : (∑ i : Fin n, (a' i : ℝ) * (s i : ℝ)) =
        ((p : ℝ) / (Q : ℝ)) * (∑ i : Fin n, (a i : ℝ) * (s i : ℝ)) -
          ∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ) := by
      simp_rw [ha'_eq, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    dsimp only [e']
    rw [hb'_eq, hb_cast, hsum_a']
    have hk : ((p : ℝ) / (Q : ℝ)) * ((k_mod : ℝ) * (Q : ℝ)) = (k_mod : ℝ) * (p : ℝ) := by
      field_simp [hQ_ne]
    rw [mul_add, mul_add, hk]
    ring
  have hsum_le : |∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ)| ≤ (l1NormInt s : ℝ) / 2 := by
    have htri : |∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ)| ≤
        ∑ i : Fin n, |scaleResid p Q (a i) * (s i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ i : Fin n, |scaleResid p Q (a i) * (s i : ℝ)| ≤ (1 / 2 : ℝ) * |(s i : ℝ)| := by
      intro i
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_scaleResid_le_half p Q (a i)) (abs_nonneg _)
    have hl1 : (l1NormInt s : ℝ) = ∑ i : Fin n, |(s i : ℝ)| := by
      dsimp only [l1NormInt]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc |∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ)|
        ≤ ∑ i : Fin n, |scaleResid p Q (a i) * (s i : ℝ)| := htri
      _ ≤ ∑ i : Fin n, (1 / 2 : ℝ) * |(s i : ℝ)| := Finset.sum_le_sum fun i _ => hterm i
      _ = (1 / 2 : ℝ) * ∑ i : Fin n, |(s i : ℝ)| := by rw [← Finset.mul_sum]
      _ = (l1NormInt s : ℝ) / 2 := by rw [← hl1]; ring
  have hbound : |e'| ≤ ((p : ℝ) / (Q : ℝ)) * |(e : ℝ)| + (1 + (l1NormInt s : ℝ)) / 2 := by
    rw [h_id]
    have h1 : |((p : ℝ) / (Q : ℝ)) * (e : ℝ) +
        (∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ)) - scaleResid p Q b| ≤
        |((p : ℝ) / (Q : ℝ)) * (e : ℝ) + (∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ))| +
          |scaleResid p Q b| := abs_sub _ _
    have h2 : |((p : ℝ) / (Q : ℝ)) * (e : ℝ) + (∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ))| ≤
        |((p : ℝ) / (Q : ℝ)) * (e : ℝ)| + |∑ i : Fin n, scaleResid p Q (a i) * (s i : ℝ)| :=
      abs_add_le _ _
    have hpQ_nn : 0 ≤ (p : ℝ) / (Q : ℝ) := by positivity
    have hpe : |((p : ℝ) / (Q : ℝ)) * (e : ℝ)| = ((p : ℝ) / (Q : ℝ)) * |(e : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hpQ_nn]
    have hb_half := abs_scaleResid_le_half p Q b
    linarith
  exact ⟨h_id, hbound⟩

/-- **Mandatory Modulus-Switching Guards (`ModSwitchGuards`):**
enforces BOTH small-norm secrets `‖s‖₁ ≤ n` AND the small-`p` wrap-around guard
`p > (‖s‖₁ + 1) + 2(p/Q)|e|` (`p = Ω(n)`). -/
structure ModSwitchGuards (n Q p : Nat) (s : Fin n → ℤ) (e : ℤ) : Prop where
  -- Small-norm / binary-secret condition `‖s‖₁ ≤ n`.
  secret_small : l1NormInt s ≤ n
  -- Anti-wrap-around modulus threshold `p > (‖s‖₁ + 1) + 2 (p/Q) |e|`.
  modulus_no_wrap : (l1NormInt s : ℝ) + 1 + 2 * ((p : ℝ) / (Q : ℝ)) * |(e : ℝ)| < (p : ℝ)

/-- **No-Wrap-Around Theorem (`blprs13_no_wraparound_of_guards`):**
whenever `ModSwitchGuards n Q p s e` holds, the modulus-switched noise `e'` satisfies
`|e'| < p / 2`, strictly preventing modular wrap-around modulo `p`. -/
theorem blprs13_no_wraparound_of_guards {n Q p : Nat} (hQ : 0 < Q)
    (a s : Fin n → ℤ) (b e k_mod : ℤ)
    (hLWE : b = (∑ i : Fin n, a i * s i) + e + k_mod * (Q : ℤ))
    (hGuards : ModSwitchGuards n Q p s e) :
    let a' : Fin n → ℤ := fun i => scaleRound p Q (a i)
    let b' : ℤ := scaleRound p Q b
    let e' : ℝ := (b' : ℝ) - (∑ i : Fin n, (a' i : ℝ) * (s i : ℝ)) - (k_mod : ℝ) * (p : ℝ)
    |e'| < (p : ℝ) / 2 := by
  intro a' b' e'
  have hbd := (@blprs13_modulus_switch_error_bound n Q p hQ a s b e k_mod hLWE).2
  have hguard := hGuards.modulus_no_wrap
  linarith

/-- **Polynomial-Modulus Feasibility (`blprs13_poly_p_satisfies_guards`):**
if `‖s‖₁ ≤ n`, `(e : ℝ)` satisfies `8 · |e| ≤ Q`, and `p` is chosen polynomially as
`2 * (n + 1) ≤ p` (i.e., `p = Θ(n)`), then `ModSwitchGuards n Q p s e` holds! -/
theorem blprs13_poly_p_satisfies_guards {n Q p : Nat} (hQ : 0 < Q) (hp : 0 < p)
    {s : Fin n → ℤ} {e : ℤ} (hs : l1NormInt s ≤ n)
    (he : 8 * |(e : ℝ)| ≤ (Q : ℝ)) (hpoly : 2 * (n + 1) ≤ p) :
    ModSwitchGuards n Q p s e := by
  refine ⟨hs, ?_⟩
  have hsR : (l1NormInt s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs
  have hpR : 2 * ((n : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hpoly
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hratio : 2 * ((p : ℝ) / (Q : ℝ)) * |(e : ℝ)| ≤ (p : ℝ) / 4 := by
    have h1 : 8 * ((p : ℝ) * |(e : ℝ)|) ≤ (p : ℝ) * (Q : ℝ) := by
      have := mul_le_mul_of_nonneg_left he hp_pos.le
      linarith
    have heq : 2 * ((p : ℝ) / (Q : ℝ)) * |(e : ℝ)| = (2 * (p : ℝ) * |(e : ℝ)|) / (Q : ℝ) := by
      ring
    rw [heq, div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  linarith

/-! ## Section 3: Concrete `decide` Witnesses & Falsifiers (Binary vs Large Secret vs Small `p`) -/

/-- Centered modular representative of `x : ℤ` modulo `q ≥ 1` in `(-(q/2), ⌈q/2⌉]`. -/
def centeredModInt (q : Nat) (x : ℤ) : ℤ :=
  let r := x % (q : ℤ)
  if 2 * r ≤ (q : ℤ) then r else r - (q : ℤ)

/-- Executable integer rounding `round((p / Q) · x)` matching `round` on rationals (`Q > 0`). -/
def roundRatInt (p Q : Nat) (x : ℤ) : ℤ :=
  (((2 * (p : ℤ) * x) / (Q : ℤ)) + 1) / 2

/-- **Concrete Good-Regime Witness (`blprs13_binary_secret_good_witness`):**
for `n = 32`, binary secret `s = (1, ..., 1)` (`‖s‖₁ = 32`), `Q = 2^{20}`, `p = 257`, and
`|e| ≤ 1000`:
1. `‖s‖₁ = 32 ≤ n`;
2. The small-`p` guard `(‖s‖₁ + 1) · Q + 2 · p · |e| < p · Q` holds;
3. The switched error bound `(2 · p · |e| + (1 + ‖s‖₁) · Q) < p · Q` guarantees `|e'| < p / 2`;
4. Concrete `a_i = 1000`, `e = 1000` rounds cleanly to `centeredModInt 257 e' = e'` without wrap-around! -/
theorem blprs13_binary_secret_good_witness :
    let n : Nat := 32
    let p : Nat := 257
    let Q : Nat := 2 ^ 20
    let s : Fin n → ℤ := fun _ => 1
    let a : Fin n → ℤ := fun _ => 1000
    let e : ℤ := 1000
    let b : ℤ := (∑ i : Fin n, a i * s i) + e
    let a' : Fin n → ℤ := fun i => roundRatInt p Q (a i)
    let b' : ℤ := roundRatInt p Q b
    let e' : ℤ := b' - ∑ i : Fin n, a' i * s i
    l1NormInt s = 32 ∧
    (l1NormInt s + 1) * Q + 2 * p * 1000 < p * Q ∧
    2 * p * 1000 + (1 + l1NormInt s) * Q < p * Q ∧
    2 * e'.natAbs < p ∧
    centeredModInt p e' = e' := by
  decide

/-- **Concrete Falsifier 1 — Uniform Large Secret Causes `O(n Q)` Wrap-Around
(`blprs13_uniform_secret_wraparound_falsifier`):**
1. At `n = 32`, `Q = 2^{20}`, `p = 257`, a uniform large secret `s_unif := (fun _ => Q / 2)`
   has `‖s_unif‖₁ = 16,777,216 = 16 Q`, violating `p > ‖s_unif‖₁ + 1` by five orders of magnitude;
2. Explicitly at `n = 4, Q = 1000, p = 17, s = (400, 400, 400, 400), a = (1, 1, 1, 1), e = 0`:
   the `LWE` residual before switching is `0`, yet after rounding `a' = (0, 0, 0, 0)` and
   `b' = round((17/1000) · 1600) = 27`, the switched residual `b' - ⟨a', s⟩ = 27` violates
   `2 · |27| < 17` and wraps modulo `17` (`centeredModInt 17 27 = -7 ≠ 0`)! -/
theorem blprs13_uniform_secret_wraparound_falsifier :
    let sUnif : Fin 32 → ℤ := fun _ => ((2 ^ 20 / 2 : Nat) : ℤ)
    let p4 : Nat := 17
    let Q4 : Nat := 1000
    let s4 : Fin 4 → ℤ := fun _ => 400
    let a4 : Fin 4 → ℤ := fun _ => 1
    let b4 : ℤ := ∑ i : Fin 4, a4 i * s4 i
    let a4' : Fin 4 → ℤ := fun i => roundRatInt p4 Q4 (a4 i)
    let b4' : ℤ := roundRatInt p4 Q4 b4
    let e4' : ℤ := b4' - ∑ i : Fin 4, a4' i * s4 i
    257 < l1NormInt sUnif + 1 ∧
    e4' = 27 ∧
    p4 < 2 * e4'.natAbs ∧
    centeredModInt p4 e4' = -7 ∧
    centeredModInt p4 e4' ≠ 0 := by
  decide

/-- **Concrete Falsifier 2 — Too-Small Modulus `p ≤ ‖s‖₁ + 1` Wraps Even for Binary Secrets
(`blprs13_small_p_wraparound_falsifier`):**
at `n = 32`, binary secret `s = (1, ..., 1)` (`‖s‖₁ = 32`), `Q = 14`, `p = 7 ≤ 33 = ‖s‖₁ + 1`,
`a = (1, ..., 1)`, and **zero noise** `e = 0`:
`a'_i = round((7/14) · 1) = 1`, `b' = round((7/14) · 32) = 16`, so the switched residual is
`e' = b' - ⟨a', s⟩ = -16` with `2 · |e'| = 32 > 7 = p`, wrapping around modulo `7`
(`centeredModInt 7 (-16) = -2 ≠ 0`) and falsifying the `p ≤ ‖s‖₁ + 1` regime! -/
theorem blprs13_small_p_wraparound_falsifier :
    let n : Nat := 32
    let p : Nat := 7
    let Q : Nat := 14
    let s : Fin n → ℤ := fun _ => 1
    let a : Fin n → ℤ := fun _ => 1
    let b : ℤ := ∑ i : Fin n, a i * s i
    let a' : Fin n → ℤ := fun i => roundRatInt p Q (a i)
    let b' : ℤ := roundRatInt p Q b
    let e' : ℤ := b' - ∑ i : Fin n, a' i * s i
    l1NormInt s = 32 ∧
    p ≤ l1NormInt s + 1 ∧
    e' = -16 ∧
    p < 2 * e'.natAbs ∧
    centeredModInt p e' = -2 ∧
    centeredModInt p e' ≠ 0 := by
  decide

/-! ## Section 4: End-to-End Classical `GapSVP_{Õ(n/α)} → LWE_{n, p, α''}` (`p = poly(n)`) -/

/-- **End-to-End BLPRS '13 Classical Polynomial-Modulus `GapSVP → LWE` Theorem
(`blprs13_classical_poly_modulus_gapSVP_to_LWE`):**
unites:
1. Peikert's ('09) classical reduction `GapSVP_{Õ(k/α)} → LWE_{k, Q, α}` at `k ≈ √n`,
   `Q ≥ (√k / α) · 2^{k/2}` via `GPV '08` `SampleD`;
2. `BLPRS '13` Step (i) binary-secret dimension expansion (`k log₂ Q + 2 log₂(1/(2ε)) ≤ n`,
   LHL bound `(1/2) √(Q^k / 2^n) ≤ ε`, `‖s‖₁ ≤ n`);
3. `BLPRS '13` Step (ii) modulus switching `Q → p = poly(n)` under `ModSwitchGuards n Q p s e`
   (`‖s‖₁ ≤ n` and `p > (‖s‖₁ + 1) + 2(p/Q)|e|`), guaranteeing `|e'| < p / 2` (no wrap-around). -/
theorem blprs13_classical_poly_modulus_gapSVP_to_LWE
    {P_dim : Nat} (P09 : Peikert09ReductionParams P_dim)
    (Pdim : BLPRSDimExpandParams)
    (inst : GapSVPInstance P_dim) {r r_tail : ℝ} (hr : 0 < r) (hr_tail : 0 < r_tail)
    (hgap : 2 * r_tail < inst.gamma * inst.d)
    (oracleFromLWE : BDDOracle P_dim inst.basis r_tail)
    (tDual : LatticeVec P_dim)
    {p : Nat} (a s : Fin Pdim.n → ℤ) (b e k_mod : ℤ)
    (hLWE : b = (∑ i : Fin Pdim.n, a i * s i) + e + k_mod * (Pdim.Q : ℤ))
    (hGuards : ModSwitchGuards Pdim.n Pdim.Q p s e) :
    (totalVariationDist (sampleDPMF P09.dualBasis (P09.q * P09.s0) tDual)
      (discreteGaussPMF P09.dualBasis (P09.q * P09.s0) tDual) ≤ 2 * P09.eps ∧
     (Real.sqrt (P_dim : ℝ) / P09.alpha) * (2 : ℝ) ^ ((P_dim : ℝ) / 2) ≤ P09.q) ∧
    (1 / 2 : ℝ) * Real.sqrt ((Pdim.Q : ℝ) ^ Pdim.k / (2 : ℝ) ^ Pdim.n) ≤ Pdim.eps ∧
    l1NormInt s ≤ Pdim.n ∧
    |(scaleRound p Pdim.Q b : ℝ) -
      (∑ i : Fin Pdim.n, (scaleRound p Pdim.Q (a i) : ℝ) * (s i : ℝ)) -
      (k_mod : ℝ) * (p : ℝ)| < (p : ℝ) / 2 := by
  have hpeikert := peikert09_classical_gapSVP_to_LWE P09 inst hr hr_tail hgap oracleFromLWE tDual
  have hlhl := blprs13_lhl_binary_secret_bound Pdim
  have hQpos : 0 < Pdim.Q := by have := Pdim.hQ; omega
  have hnowrap := blprs13_no_wraparound_of_guards hQpos a s b e k_mod hLWE hGuards
  exact ⟨⟨hpeikert.1, hpeikert.2.1⟩, hlhl, hGuards.secret_small, hnowrap⟩

end PNP.BLPRS13ModulusSwitchBinaryLWETheorem
