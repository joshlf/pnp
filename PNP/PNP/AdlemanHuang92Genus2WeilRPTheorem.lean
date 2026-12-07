/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ECPPGoldwasserKilianDownrunCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable

/-!
# Adleman–Huang (1992): Genus-2 Jacobians, the Weil Interval, and `PRIMES ∈ RP`

This module formalizes the certificate-theoretic skeleton of the unconditional randomized
polynomial-time primality proof of Adleman and Huang, together with the Weil-interval arithmetic
that makes it work:

- L. M. Adleman and M.-D. A. Huang, *"Recognizing Primes in Random Polynomial Time"*,
  *STOC 1987*, pp. 462–469, `doi:10.1145/28395.28445`; monograph *"Primality Testing and Abelian
  Varieties over Finite Fields"*, *Lecture Notes in Mathematics* 1512, Springer (1992),
  `doi:10.1007/bfb0090185`.
- J. Pila, *"Frobenius Maps of Abelian Varieties and Finding Roots of Unity in Finite Fields"*,
  *Mathematics of Computation* 55(192):745–763 (1990), `doi:10.1090/s0025-5718-1990-1035941-x`
  (polynomial-time point counting on Jacobians of fixed genus, used as an interface).
- P. Gaudry and É. Schost, *"Genus 2 Point Counting over Prime Fields"*, *Journal of Symbolic
  Computation* 47(4):368–400 (2012), `doi:10.1016/j.jsc.2011.09.003` (practical genus-2 counting).
- R. Jalali and O. Ježil, *"Feasibility of Primality in Bounded Arithmetic"*, *Forum of
  Mathematics, Sigma* (2026), `doi:10.1017/fms.2026.10194`, `arXiv:2504.17041` (bounded-arithmetic
  contrast; see the scope notes).

## Contents

1. **Weil interval from the Riemann hypothesis for curves (`weil_interval_of_rh`)**: if the
   Frobenius eigenvalues `α₁, …, α_g` (one from each conjugate pair) satisfy `|αᵢ| = √p`, then
   `∏ |1 - αᵢ|² ∈ [(√p - 1)^{2g}, (√p + 1)^{2g}]`. For `g = 1` this is the Hasse interval, for
   `g = 2` the Weil interval `[(√p - 1)⁴, (√p + 1)⁴]` of Jacobian orders.
2. **Jacobian order from point counts (`jacobian_order_from_point_counts`)**: for genus `2`,
   `#J = (N₁² + N₂) / 2 - p`, where `N₁ = #C(𝔽_p)` and `N₂ = #C(𝔽_{p²})`.
3. **Interval widths (`weil_genus2_width`, `hasse_genus1_width`)**: the genus-2 interval has width
   `8 p √p + 8 √p`, which dominates `(p²)^{7/12}` (`weil_width_dominates_huxley_scale`), whereas the
   genus-1 interval has width only `4 √p`.
4. **Genus-agnostic group-order certificate soundness (`group_order_certificate_sound`)**, with the
   genus-`g` Weil corollary (`weil_group_certificate_sound`).
5. **Randomized one-sided deciders (`OneSidedDecider`)**, amplification
   (`amplify_error_bound`), and the Adleman–Huang reduction (`certificates_to_one_sided_decider`):
   a sound certificate verifier plus a certificate sampler succeeding on at least half of the seeds
   yields a one-sided-error decider for `PRIMES`.
6. **Choice-free genus-2 witness**: the smooth curve `y² = x⁵ + 2` over `𝔽₁₁` (separability proved)
   has `N₁ = 21`, `N₂ = 123`, and prime Jacobian order `#J = 271 ∈ [(√11 - 1)⁴, (√11 + 1)⁴]`.
   The often-quoted example `y² = x⁵ + x + 1` over `𝔽₂₃` is **singular** (double root `x = 16`),
   so its formal count `727` is not a Jacobian order (`singular_genus2_trap_23`).

## Honest Scope Notes

- **Weil conjectures used as interfaces.** The Riemann hypothesis for curves over finite fields
  (`|αᵢ| = √p`) and the point-count formula `N_n = p^n + 1 - ∑ αᵢ^n` are hypotheses of the
  theorems in Sections 1–2; they are not proved here. Likewise, polynomial-time Jacobian point
  counting (Pila 1990) and the prime-density estimates in Weil intervals used by Adleman–Huang are
  recorded as an explicit sampler hypothesis in Section 5.
- **Cost model.** `OneSidedDecider` records seed-space sizes and abstract cost functions; it is not
  compiled to a Turing-machine model.
- **Bounded arithmetic.** Jalali–Ježil prove that the correctness of the deterministic AKS test is
  provable in `T²_count` (the first-order consequences of `VTC⁰₂`), via `S¹₂ + iWPHP` with two
  algebraic axioms. This module makes no formal bounded-arithmetic claim: certificate-based
  primality proofs (Pratt, Goldwasser–Kilian, Adleman–Huang) need only that certificate
  verification is a polynomial-time check, whereas their *completeness* rests on deep
  number-theoretic existence results (prime density in Hasse/Weil intervals) whose
  bounded-arithmetic status is not addressed. No circuit lower bound for `PRIMES` and no separation
  of complexity classes is claimed.
- **Prior mechanizations.** AKS (`PRIMES ∈ P`) is mechanized in
  `https://github.com/cslib-community/cslib-frontier` (`AKS/*`) and is not duplicated.
- **Foundations.** All theorems use only `propext`, `Classical.choice`, and `Quot.sound`; the
  concrete counts are checked by `decide`.
-/

namespace PNP.AdlemanHuang92

open Polynomial

/-! ## Section 1: The Weil Interval from the Riemann Hypothesis for Curves -/

/-- The value `∏ᵢ |1 - αᵢ|²`, which equals `#J(𝔽_p) = P(1)` when the `αᵢ` are one Frobenius
eigenvalue from each complex-conjugate pair of a genus-`g` curve. -/
noncomputable def weilJacobianValue {g : ℕ} (α : Fin g → ℂ) : ℝ :=
  ∏ i, ‖1 - α i‖ ^ 2

/-- Triangle-inequality bounds: `|s - 1| ≤ |1 - α| ≤ s + 1` whenever `|α| = s`. -/
theorem norm_one_sub_bounds {α : ℂ} {s : ℝ} (hα : ‖α‖ = s) :
    |s - 1| ≤ ‖1 - α‖ ∧ ‖1 - α‖ ≤ s + 1 := by
  constructor
  · have h := abs_norm_sub_norm_le (1 : ℂ) α
    rw [norm_one, hα] at h
    rw [abs_sub_comm]
    exact h
  · have h := norm_sub_le (1 : ℂ) α
    rw [norm_one, hα] at h
    linarith

/-- **Weil interval from the Riemann hypothesis (`weil_interval_of_rh`).** If `|αᵢ| = √p` for all
`i`, then `(√p - 1)^{2g} ≤ ∏ |1 - αᵢ|² ≤ (√p + 1)^{2g}`. -/
theorem weil_interval_of_rh {g : ℕ} {p : ℝ} (α : Fin g → ℂ)
    (hα : ∀ i, ‖α i‖ = Real.sqrt p) :
    (Real.sqrt p - 1) ^ (2 * g) ≤ weilJacobianValue α ∧
      weilJacobianValue α ≤ (Real.sqrt p + 1) ^ (2 * g) := by
  have hlo : ∀ i, (Real.sqrt p - 1) ^ 2 ≤ ‖1 - α i‖ ^ 2 := by
    intro i
    have h := (norm_one_sub_bounds (hα i)).1
    have : (Real.sqrt p - 1) ^ 2 = |Real.sqrt p - 1| ^ 2 := (sq_abs _).symm
    rw [this]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hhi : ∀ i, ‖1 - α i‖ ^ 2 ≤ (Real.sqrt p + 1) ^ 2 := by
    intro i
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_bounds (hα i)).2 2
  unfold weilJacobianValue
  constructor
  · calc (Real.sqrt p - 1) ^ (2 * g) = ∏ _i : Fin g, (Real.sqrt p - 1) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ ∏ i, ‖1 - α i‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => hlo i
  · calc ∏ i, ‖1 - α i‖ ^ 2 ≤ ∏ _i : Fin g, (Real.sqrt p + 1) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => hhi i
      _ = (Real.sqrt p + 1) ^ (2 * g) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- **Hasse interval (genus `1`).** `(√p - 1)² ≤ |1 - α|² ≤ (√p + 1)²` when `|α| = √p`. -/
theorem hasse_interval_of_rh {p : ℝ} (α : Fin 1 → ℂ) (hα : ∀ i, ‖α i‖ = Real.sqrt p) :
    (Real.sqrt p - 1) ^ 2 ≤ weilJacobianValue α ∧ weilJacobianValue α ≤ (Real.sqrt p + 1) ^ 2 :=
  weil_interval_of_rh α hα

/-- **Weil interval (genus `2`).** `(√p - 1)⁴ ≤ #J ≤ (√p + 1)⁴` when `|α₁| = |α₂| = √p`. -/
theorem weil_genus2_interval_of_rh {p : ℝ} (α : Fin 2 → ℂ) (hα : ∀ i, ‖α i‖ = Real.sqrt p) :
    (Real.sqrt p - 1) ^ 4 ≤ weilJacobianValue α ∧ weilJacobianValue α ≤ (Real.sqrt p + 1) ^ 4 :=
  weil_interval_of_rh α hα

/-! ## Section 2: Jacobian Order from Point Counts -/

/-- For `|α| = √p`, `|1 - α|² = 1 - 2 Re α + p`. -/
theorem norm_one_sub_sq {α : ℂ} {p : ℝ} (hp : 0 ≤ p) (hα : ‖α‖ = Real.sqrt p) :
    ‖1 - α‖ ^ 2 = 1 - 2 * α.re + p := by
  have h1 : ‖α‖ ^ 2 = p := by rw [hα, Real.sq_sqrt hp]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

/-- **Genus-2 Jacobian order from point counts (`jacobian_order_from_point_counts`).** If
`|α₁| = |α₂| = √p` and the point counts satisfy the Weil formulas
`N₁ = p + 1 - ∑ (αᵢ + ᾱᵢ)` and `N₂ = p² + 1 - ∑ (αᵢ² + ᾱᵢ²)`, then
`#J = ∏ |1 - αᵢ|² = (N₁² + N₂) / 2 - p`. -/
theorem jacobian_order_from_point_counts {p N₁ N₂ : ℝ} (hp : 0 ≤ p) (α : Fin 2 → ℂ)
    (hα : ∀ i, ‖α i‖ = Real.sqrt p)
    (h₁ : 2 * (α 0).re + 2 * (α 1).re = p + 1 - N₁)
    (h₂ : 2 * ((α 0) ^ 2).re + 2 * ((α 1) ^ 2).re = p ^ 2 + 1 - N₂) :
    weilJacobianValue α = (N₁ ^ 2 + N₂) / 2 - p := by
  have hn : ∀ i, (α i).re * (α i).re + (α i).im * (α i).im = p := by
    intro i
    have h := hα i
    have h1 : ‖α i‖ ^ 2 = p := by rw [h, Real.sq_sqrt hp]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    exact h1
  have hsq : ∀ i, ((α i) ^ 2).re = (α i).re * (α i).re - (α i).im * (α i).im := by
    intro i
    simp [sq, Complex.mul_re]
  unfold weilJacobianValue
  rw [Fin.prod_univ_two, norm_one_sub_sq hp (hα 0), norm_one_sub_sq hp (hα 1)]
  rw [hsq 0, hsq 1] at h₂
  have e0 := hn 0
  have e1 := hn 1
  have hN1 : N₁ = p + 1 - 2 * (α 0).re - 2 * (α 1).re := by linarith
  have hN2 : N₂ = p ^ 2 + 4 * p + 1 - 4 * ((α 0).re * (α 0).re) - 4 * ((α 1).re * (α 1).re) := by
    linarith
  rw [hN1, hN2]
  ring

/-! ## Section 3: Interval Widths -/

/-- **Genus-1 width (`hasse_genus1_width`).** `(√p + 1)² - (√p - 1)² = 4 √p`. -/
theorem hasse_genus1_width (p : ℝ) :
    (Real.sqrt p + 1) ^ 2 - (Real.sqrt p - 1) ^ 2 = 4 * Real.sqrt p := by
  ring

/-- **Genus-2 width (`weil_genus2_width`).** `(√p + 1)⁴ - (√p - 1)⁴ = 8 p √p + 8 √p`. -/
theorem weil_genus2_width {p : ℝ} (hp : 0 ≤ p) :
    (Real.sqrt p + 1) ^ 4 - (Real.sqrt p - 1) ^ 4 = 8 * p * Real.sqrt p + 8 * Real.sqrt p := by
  have h : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have : (Real.sqrt p + 1) ^ 4 - (Real.sqrt p - 1) ^ 4 =
      8 * Real.sqrt p ^ 2 * Real.sqrt p + 8 * Real.sqrt p := by ring
  rw [this, h]

/-- **Weil width dominates the Huxley scale (`weil_width_dominates_huxley_scale`).** For `p ≥ 1`,
the genus-2 Weil interval, whose elements have size `≈ p²`, has width at least `(p²)^{7/12}`: the
scale beyond which prime-density results in short intervals (Huxley) apply unconditionally. -/
theorem weil_width_dominates_huxley_scale {p : ℝ} (hp : 1 ≤ p) :
    (p ^ 2) ^ ((7 : ℝ) / 12) ≤ (Real.sqrt p + 1) ^ 4 - (Real.sqrt p - 1) ^ 4 := by
  have hp0 : 0 ≤ p := by linarith
  rw [weil_genus2_width hp0]
  have h1 : (p ^ 2) ^ ((7 : ℝ) / 12) = p ^ ((7 : ℝ) / 6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have h2 : p * Real.sqrt p = p ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp0 (by norm_num)]
    norm_num
  have h3 : p ^ ((7 : ℝ) / 6) ≤ p ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have h4 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have h5 : 0 ≤ p ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0 _
  rw [h1]
  nlinarith [h2, h3, h4, h5]

/-! ## Section 4: Genus-Agnostic Group-Order Certificate Soundness -/

/-- **Group-order certificate soundness (`group_order_certificate_sound`).** Let `B` be monotone. If
for every prime `r ∣ N` some finite abelian group of order `≤ B r` contains a nonzero element killed
by the prime `q`, and `B (⌊√N⌋) < q`, then `N` is prime. This is the common skeleton of the
Goldwasser–Kilian (genus `1`) and Adleman–Huang (genus `2`) certificates. -/
theorem group_order_certificate_sound {N q : ℕ} {B : ℕ → ℝ} (hB : Monotone B) (hN : 1 < N)
    (hq : q.Prime)
    (hgrp : ∀ r : ℕ, r.Prime → r ∣ N → ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G),
      (Nat.card G : ℝ) ≤ B r ∧ ∃ g : G, g ≠ 0 ∧ q • g = 0)
    (hsize : B (Nat.sqrt N) < q) : N.Prime := by
  by_contra hNp
  set r := N.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hr2 : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  have hrs : r ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hr2
  obtain ⟨G, _, _, hcard, g, hg0, hqg⟩ := hgrp r hrp hrN
  have : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf g = q := addOrderOf_eq_prime hqg hg0
  have hdvd : q ∣ Nat.card G := hord ▸ addOrderOf_dvd_natCard g
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hle : (q : ℝ) ≤ Nat.card G := by exact_mod_cast Nat.le_of_dvd hpos hdvd
  have := hB hrs
  linarith

/-- **Genus-`g` Weil corollary (`weil_group_certificate_sound`).** If for every prime `r ∣ N` some
finite abelian group of order `≤ (√r + 1)^{2g}` (e.g. a Jacobian `J(𝔽_r)` under the Weil bound)
contains a nonzero element killed by the prime `q > (√√N + 1)^{2g}`, then `N` is prime. -/
theorem weil_group_certificate_sound {N q g : ℕ} (hN : 1 < N) (hq : q.Prime)
    (hgrp : ∀ r : ℕ, r.Prime → r ∣ N → ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G),
      (Nat.card G : ℝ) ≤ (Real.sqrt r + 1) ^ (2 * g) ∧ ∃ x : G, x ≠ 0 ∧ q • x = 0)
    (hsize : (Real.sqrt (Real.sqrt N) + 1) ^ (2 * g) < q) : N.Prime := by
  have hB : Monotone (fun r : ℕ => (Real.sqrt r + 1) ^ (2 * g)) := by
    intro a b hab
    have h1 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt (by exact_mod_cast hab)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine group_order_certificate_sound hB hN hq hgrp (lt_of_le_of_lt ?_ hsize)
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have := Nat.sqrt_le' N
    exact_mod_cast this
  have h1 : Real.sqrt (Nat.sqrt N) ≤ Real.sqrt (Real.sqrt N) := Real.sqrt_le_sqrt hs
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-! ## Section 5: One-Sided Randomized Deciders and the Adleman–Huang Reduction -/

/-- A one-sided-error randomized decider for a predicate `L` on `ℕ`, over finite uniform seed
spaces `Fin (size n)`: it never accepts outside `L`, and accepts on at least half of the seeds on
every input in `L`. -/
structure OneSidedDecider (L : ℕ → Prop) where
  -- Size of the seed space on input `n`.
  size : ℕ → ℕ
  -- The seed space is nonempty.
  size_pos : ∀ n, 0 < size n
  -- Deterministic acceptance predicate on input and seed.
  accept : (n : ℕ) → Fin (size n) → Bool
  -- One-sided soundness: no seed leads to acceptance outside `L`.
  sound : ∀ n ω, accept n ω = true → L n
  -- Completeness: on inputs in `L`, at least half of the seeds accept.
  complete : ∀ n, L n → size n ≤ 2 * (Finset.univ.filter fun ω => accept n ω = true).card

/-- **Amplification (`amplify_error_bound`).** Running a one-sided decider on `t` independent seeds
and accepting if any run accepts errs on inputs in `L` with probability at most `2^{-t}`: the number
of all-rejecting seed tuples is at most `size^t / 2^t`. -/
theorem amplify_error_bound {L : ℕ → Prop} (D : OneSidedDecider L) (n t : ℕ) (hn : L n) :
    2 ^ t * (Finset.univ.filter fun w : Fin t → Fin (D.size n) =>
      ∀ i, D.accept n (w i) = false).card ≤ D.size n ^ t := by
  set R := Finset.univ.filter fun ω : Fin (D.size n) => D.accept n ω = false with hR
  have hset : (Finset.univ.filter fun w : Fin t → Fin (D.size n) =>
      ∀ i, D.accept n (w i) = false) = Fintype.piFinset (fun _ => R) := by
    ext w
    simp [hR, Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (D.size n)))) (fun ω => D.accept n ω = true)
  have hcomp := D.complete n hn
  have hRc : R.card = (Finset.univ.filter fun ω : Fin (D.size n) => ¬ D.accept n ω = true).card := by
    rw [hR]
    congr 1
    ext ω
    simp
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have h2R : 2 * R.card ≤ D.size n := by omega
  calc 2 ^ t * R.card ^ t = (2 * R.card) ^ t := (mul_pow 2 R.card t).symm
    _ ≤ D.size n ^ t := Nat.pow_le_pow_left h2R t

/-- A certificate system for a predicate: a Boolean verifier whose acceptance implies the
predicate. -/
structure CertificateSystem (L : ℕ → Prop) (Cert : Type) where
  -- The verifier.
  verify : ℕ → Cert → Bool
  -- Soundness of the verifier.
  sound : ∀ n c, verify n c = true → L n

/-- **Adleman–Huang reduction (`certificates_to_one_sided_decider`).** A sound certificate system
for `L`, together with a randomized certificate sampler that, on every input in `L`, produces an
accepted certificate on at least half of its seeds, yields a one-sided-error randomized decider
for `L`. For `L = Nat.Prime`, Adleman–Huang supply such a sampler unconditionally using genus-2
Jacobians whose orders fall in the Weil interval. -/
def certificates_to_one_sided_decider {L : ℕ → Prop} {Cert : Type} (S : CertificateSystem L Cert)
    (size : ℕ → ℕ) (hsize : ∀ n, 0 < size n) (sample : (n : ℕ) → Fin (size n) → Option Cert)
    (hsample : ∀ n, L n → size n ≤ 2 * (Finset.univ.filter fun ω =>
      (sample n ω).elim false (S.verify n) = true).card) : OneSidedDecider L where
  size := size
  size_pos := hsize
  accept n ω := (sample n ω).elim false (S.verify n)
  sound n ω h := by
    cases hs : sample n ω with
    | none => simp [hs] at h
    | some c =>
      simp only [hs, Option.elim_some] at h
      exact S.sound n c h
  complete := hsample

/-- The ECPP certificate system of `PNP.ECPP`: a downrun is accepted iff `verifyChain` accepts. -/
def ecppCertificateSystem : CertificateSystem Nat.Prime (List PNP.ECPP.ECPPCert) where
  verify n cs := PNP.ECPP.verifyChain cs n
  sound n cs h := PNP.ECPP.verifyChain_sound cs n h

/-! ## Section 6: Choice-Free Genus-2 Witnesses -/

/-- Multiplication in `𝔽_{p²} = 𝔽_p[s] / (s² - d)`, elements written `a + b s` as pairs. -/
def f2mul (p d : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + d * u.2 * v.2) % p, (u.1 * v.2 + u.2 * v.1) % p)

/-- Horner evaluation in `𝔽_{p²}` of a polynomial with `𝔽_p` coefficients (constant term first). -/
def f2eval (p d : ℕ) : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | c :: cs, x =>
    let r := f2mul p d (f2eval p d cs x) x
    ((r.1 + c) % p, r.2)

/-- All elements of `𝔽_{p²}` as pairs. -/
def f2elems (p : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap fun a => (List.range p).map fun b => (a, b)

/-- `N₁ = #C(𝔽_p)` for `y² = f(x)` with `deg f` odd (one point at infinity). -/
def countN1 (p : ℕ) (f : List ℕ) : ℕ :=
  1 + ((List.range p).map fun x =>
    ((List.range p).map fun y => y * y % p).count ((f2eval p 0 f (x, 0)).1)).sum

/-- `N₂ = #C(𝔽_{p²})` for `y² = f(x)` with `deg f` odd, over `𝔽_{p²} = 𝔽_p[s] / (s² - d)`. -/
def countN2 (p d : ℕ) (f : List ℕ) : ℕ :=
  1 + ((f2elems p).map fun x => ((f2elems p).map fun y => f2mul p d y y).count (f2eval p d f x)).sum

/-- The genus-2 Jacobian order `(N₁² + N₂) / 2 - p` computed from point counts. -/
def jacobianOrder (p N₁ N₂ : ℕ) : ℕ :=
  (N₁ ^ 2 + N₂) / 2 - p

/-- **Genus-2 point counts (`genus2_counts_11`).** For `y² = x⁵ + 2` over `𝔽₁₁` (with `𝔽₁₂₁` built
from the non-residue `2`): `N₁ = 21`, `N₂ = 123`, and `#J = 271`. -/
theorem genus2_counts_11 :
    countN1 11 [2, 0, 0, 0, 0, 1] = 21 ∧ countN2 11 2 [2, 0, 0, 0, 0, 1] = 123 ∧
      jacobianOrder 11 21 123 = 271 ∧ (2 : ZMod 11) ^ 5 = -1 := by
  decide +kernel

/-- **Smoothness of the genus-2 witness (`separable_x5_add_2`).** `X⁵ + 2` is separable over `𝔽₁₁`,
via the explicit Bézout identity `6 · (X⁵ + 2) + X · (5 X⁴) = 1`; hence `y² = x⁵ + 2` is a smooth
genus-2 curve. -/
theorem separable_x5_add_2 : (X ^ 5 + C 2 : (ZMod 11)[X]).Separable := by
  unfold Polynomial.Separable
  have hder : derivative (X ^ 5 + C 2 : (ZMod 11)[X]) = C 5 * X ^ 4 := by
    rw [derivative_add, derivative_C, add_zero, derivative_X_pow]
    norm_num
  rw [hder]
  refine ⟨C 6, X, ?_⟩
  have e : C (6 : ZMod 11) * (X ^ 5 + C 2) + X * (C 5 * X ^ 4) =
      C (6 + 5) * X ^ 5 + C (6 * 2) := by
    rw [C_add, C_mul]
    ring
  rw [e, show (6 + 5 : ZMod 11) = 0 by decide, show (6 * 2 : ZMod 11) = 1 by decide]
  simp

/-- `271` is prime. -/
theorem prime_271 : Nat.Prime 271 := by
  norm_num

/-- **The witness lies in the Weil interval (`jacobian_271_in_weil_interval`).**
`(√11 - 1)⁴ ≤ 271 ≤ (√11 + 1)⁴`. -/
theorem jacobian_271_in_weil_interval :
    (Real.sqrt 11 - 1) ^ 4 ≤ 271 ∧ (271 : ℝ) ≤ (Real.sqrt 11 + 1) ^ 4 := by
  have hlo : (3.31 : ℝ) < Real.sqrt 11 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 11 < 3.32 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · have h1 : 0 ≤ Real.sqrt 11 - 1 := by linarith
    have h2 : (Real.sqrt 11 - 1) ^ 4 ≤ (2.32 : ℝ) ^ 4 := pow_le_pow_left₀ h1 (by linarith) 4
    linarith [show (2.32 : ℝ) ^ 4 ≤ 271 by norm_num]
  · have h2 : (4.31 : ℝ) ^ 4 ≤ (Real.sqrt 11 + 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    linarith [show (271 : ℝ) ≤ (4.31 : ℝ) ^ 4 by norm_num]

/-- **Singular genus-2 trap at `p = 23` (`singular_genus2_trap_23`).** The polynomial
`x⁵ + x + 1 = (x² + x + 1)(x³ - x² + 1)` has the double root `x = 16` modulo `23` (it vanishes
together with its derivative `5x⁴ + 1`), since `disc(x⁵ + x + 1) = 3381 = 3 · 7² · 23`. Hence
`y² = x⁵ + x + 1` is not a smooth genus-2 curve over `𝔽₂₃`, and the formal count `727` is not the
order of a Jacobian. -/
theorem singular_genus2_trap_23 :
    (16 : ZMod 23) ^ 5 + 16 + 1 = 0 ∧ 5 * (16 : ZMod 23) ^ 4 + 1 = 0 ∧ 3381 = 3 * 7 ^ 2 * 23 := by
  decide

/-! ## Section 7: Master Theorem -/

/-- **Adleman–Huang (1992) Core Master Theorem (`adleman_huang92_genus2_master`).** Bundles the
Weil interval from the Riemann hypothesis, the genus-2 point-count formula, the interval widths,
the group-order certificate soundness theorem, amplification, and the concrete genus-2 witness with
its singular trap. -/
theorem adleman_huang92_genus2_master :
    -- (1) Weil interval (genus `2`) from the Riemann hypothesis:
    (∀ (p : ℝ) (α : Fin 2 → ℂ), (∀ i, ‖α i‖ = Real.sqrt p) →
      (Real.sqrt p - 1) ^ 4 ≤ weilJacobianValue α ∧
        weilJacobianValue α ≤ (Real.sqrt p + 1) ^ 4) ∧
    -- (2) Width comparison:
    (∀ p : ℝ, 1 ≤ p →
      (p ^ 2) ^ ((7 : ℝ) / 12) ≤ (Real.sqrt p + 1) ^ 4 - (Real.sqrt p - 1) ^ 4) ∧
    (∀ p : ℝ, (Real.sqrt p + 1) ^ 2 - (Real.sqrt p - 1) ^ 2 = 4 * Real.sqrt p) ∧
    -- (3) Genus-agnostic certificate soundness:
    (∀ (N q g : ℕ), 1 < N → q.Prime →
      (∀ r : ℕ, r.Prime → r ∣ N → ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G),
        (Nat.card G : ℝ) ≤ (Real.sqrt r + 1) ^ (2 * g) ∧ ∃ x : G, x ≠ 0 ∧ q • x = 0) →
      (Real.sqrt (Real.sqrt N) + 1) ^ (2 * g) < q → N.Prime) ∧
    -- (4) Amplification:
    (∀ (L : ℕ → Prop) (D : OneSidedDecider L) (n t : ℕ), L n →
      2 ^ t * (Finset.univ.filter fun w : Fin t → Fin (D.size n) =>
        ∀ i, D.accept n (w i) = false).card ≤ D.size n ^ t) ∧
    -- (5) Concrete genus-2 witness and singular trap:
    (countN1 11 [2, 0, 0, 0, 0, 1] = 21 ∧ countN2 11 2 [2, 0, 0, 0, 0, 1] = 123 ∧
      jacobianOrder 11 21 123 = 271 ∧ Nat.Prime 271 ∧
      (X ^ 5 + C 2 : (ZMod 11)[X]).Separable ∧
      ((Real.sqrt 11 - 1) ^ 4 ≤ 271 ∧ (271 : ℝ) ≤ (Real.sqrt 11 + 1) ^ 4) ∧
      ((16 : ZMod 23) ^ 5 + 16 + 1 = 0 ∧ 5 * (16 : ZMod 23) ^ 4 + 1 = 0)) := by
  refine ⟨fun p α hα => weil_genus2_interval_of_rh α hα,
    fun p hp => weil_width_dominates_huxley_scale hp, hasse_genus1_width,
    fun N q g hN hq hgrp hs => weil_group_certificate_sound hN hq hgrp hs,
    fun L D n t hn => amplify_error_bound D n t hn, ?_⟩
  exact ⟨genus2_counts_11.1, genus2_counts_11.2.1, genus2_counts_11.2.2.1, prime_271,
    separable_x5_add_2, jacobian_271_in_weil_interval,
    singular_genus2_trap_23.1, singular_genus2_trap_23.2.1⟩

end PNP.AdlemanHuang92
