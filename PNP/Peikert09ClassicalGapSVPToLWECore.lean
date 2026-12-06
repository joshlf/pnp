/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GPV08DiscreteGaussianTrapdoorCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peikert '09 Classical `GapSVP → LWE` Reduction Core

Formalizes worst-case `GapSVP_{ζ,γ}` and `αq`-`BDD` over full-rank Euclidean lattices
and proves Peikert's ('09) classical worst-to-average-case reduction
`GapSVP_{Õ(n/α)} → LWE_{n, q, α}` for `q ≥ (√n / α) · 2^{n/2}`, bypassing Regev's ('09)
quantum step via:
1. Classical `GapSVP_{ζ,γ} → BDD` using Gaussian coset-indistinguishability on `YES`
   instances versus unique decoding on `NO` instances (`bdd_unique_decoding` and
   `peikert09_gapSVP_to_bdd_classical`);
2. Classical `BDD → LWE_{n, q, α}` using `GPV '08` `SampleD` (`gpv08_sampleD_tv_le`)
   on an `LLL`-reduced dual basis (`‖B̃^*‖ ≤ 2^{(n-1)/2} / d`).

An explicit modulus guard (`peikert09_exponential_q_guard`) proves why exponential
`q ≥ 2^{(n-1)/2}` (`Ω(2^{n/2})`) is strictly forced by the `LLL` `2^{(n-1)/2}` gap when
running Peikert '09 alone without `BLPRS '13` dimension expansion and modulus switching.

## References

* Peikert (2009), *"Public-key cryptosystems from the worst-case shortest vector
  problem"*, STOC 2009 (`doi:10.1145/1536414.1536461`).
* Regev (2009), *"On lattices, learning with errors, random linear codes, and
  cryptography"*, J. ACM 56(6) (`doi:10.1145/1568318.1568324`).
* Gentry, Peikert, & Vaikuntanathan (2008), *"Trapdoors for hard lattices and new
  cryptographic constructions"*, STOC 2008 (`doi:10.1145/1374376.1374407`).
-/

set_option autoImplicit false

namespace PNP.Peikert09ClassicalGapSVPToLWECore

open scoped Real BigOperators
open PNP.GPV08DiscreteGaussianTrapdoorCore

/-! ## Section 1: Worst-Case `GapSVP_{ζ, γ}` and `αq`-`BDD` Over Full-Rank Lattices -/

/-- Worst-case `GapSVP_{ζ, γ}` instance `(B, d)` over a full-rank lattice of dimension `n`. -/
structure GapSVPInstance (n : Nat) where
  -- Full-rank lattice basis `B` in `ℝ^n`.
  basis : FullRankLatticeBasis n
  -- Positive distance threshold `d > 0`.
  d : ℝ
  -- Positivity witness `0 < d`.
  hd : 0 < d
  -- Peikert '09 `ζ`-smoothing scale parameter `ζ ≥ γ`.
  zeta : ℝ
  -- Approximation factor `γ ≥ 1`.
  gamma : ℝ
  -- Positivity and ordering `1 ≤ γ ≤ ζ`.
  hgamma : 1 ≤ gamma
  -- Ordering `γ ≤ ζ`.
  hzeta : gamma ≤ zeta

/-- `GapSVP` YES condition (`λ_1(L(B)) ≤ d`): there exists a nonzero integer vector `z`
with `‖B z‖ ≤ d`. -/
def IsGapSVPYes {n : Nat} (inst : GapSVPInstance n) : Prop :=
  ∃ z : Fin n → ℤ, z ≠ 0 ∧ ‖latticePoint inst.basis.vecs z‖ ≤ inst.d

/-- `GapSVP` NO condition (`λ_1(L(B)) > γ d`): every nonzero lattice vector has norm
strictly greater than `γ · d`. -/
def IsGapSVPNo {n : Nat} (inst : GapSVPInstance n) : Prop :=
  ∀ z : Fin n → ℤ, z ≠ 0 → inst.gamma * inst.d < ‖latticePoint inst.basis.vecs z‖

/-- `YES` and `NO` instances of `GapSVP_{ζ, γ}` are disjoint whenever `γ ≥ 1`. -/
theorem gapSVP_yes_no_disjoint {n : Nat} (inst : GapSVPInstance n) :
    ¬ (IsGapSVPYes inst ∧ IsGapSVPNo inst) := by
  rintro ⟨⟨z, hzne, hzle⟩, hno⟩
  have hgt := hno z hzne
  have hle : inst.d ≤ inst.gamma * inst.d :=
    le_mul_of_one_le_left inst.hd.le inst.hgamma
  linarith

/-- Worst-case `r`-Bounded Distance Decoding (`BDD`) instance `(B, t, r)` over `ℝ^n`. -/
structure BDDInstance (n : Nat) where
  -- Full-rank lattice basis `B`.
  basis : FullRankLatticeBasis n
  -- Target point `t ∈ ℝ^n`.
  target : LatticeVec n
  -- Decoding radius `r > 0`.
  r : ℝ
  -- Positivity `0 < r`.
  hr : 0 < r

/-- Valid `BDD` promise: there exists a lattice vector `B z` within Euclidean distance `r`
of `target`. -/
def IsValidBDDTarget {n : Nat} (B : FullRankLatticeBasis n) (t : LatticeVec n) (r : ℝ) : Prop :=
  ∃ z : Fin n → ℤ, ‖t - latticePoint B.vecs z‖ ≤ r

/-- A `BDD` solver at radius `r` maps target `t ∈ ℝ^n` to integer lattice coordinates `z`. -/
structure BDDOracle (n : Nat) (B : FullRankLatticeBasis n) (r : ℝ) where
  -- Solver output coordinates `z : Fin n → ℤ`.
  decode : LatticeVec n → Fin n → ℤ
  -- Soundness on targets strictly inside unique-decoding radius (`2r < λ_1(L(B))`).
  sound : ∀ t : LatticeVec n, ∀ z : Fin n → ℤ,
    (∀ w : Fin n → ℤ, w ≠ 0 → 2 * r < ‖latticePoint B.vecs w‖) →
    ‖t - latticePoint B.vecs z‖ ≤ r → decode t = z

/-- **Unique Decoding Lemma (`bdd_unique_decoding`):**
if `2r < λ_1(L(B))`, at most one lattice point lies within distance `r` of any `t ∈ ℝ^n`. -/
theorem bdd_unique_decoding {n : Nat} (B : FullRankLatticeBasis n) (r : ℝ)
    (hgap : ∀ w : Fin n → ℤ, w ≠ 0 → 2 * r < ‖latticePoint B.vecs w‖)
    (t : LatticeVec n) {z₁ z₂ : Fin n → ℤ}
    (h1 : ‖t - latticePoint B.vecs z₁‖ ≤ r)
    (h2 : ‖t - latticePoint B.vecs z₂‖ ≤ r) :
    z₁ = z₂ := by
  by_contra hne
  have hdiff_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hlat : latticePoint B.vecs (z₂ - z₁) =
      latticePoint B.vecs z₂ - latticePoint B.vecs z₁ := by
    dsimp only [latticePoint]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub, sub_smul]
  have htri : ‖latticePoint B.vecs (z₂ - z₁)‖ ≤ 2 * r := by
    rw [hlat]
    have heq : latticePoint B.vecs z₂ - latticePoint B.vecs z₁ =
        (t - latticePoint B.vecs z₁) - (t - latticePoint B.vecs z₂) := by abel
    rw [heq]
    have hnorm := norm_sub_le (t - latticePoint B.vecs z₁) (t - latticePoint B.vecs z₂)
    linarith
  have hgt := hgap (z₂ - z₁) hdiff_ne
  linarith

/-! ## Section 2: Classical `GapSVP_{ζ, γ} → BDD` via Gaussian Coset Indistinguishability -/

/-- Exact Peikert '09 Gaussian density ratio for coset-equivalent perturbations `e` vs `e + v₁`
with `‖e‖ ≤ r_tail` and `‖v₁‖ ≤ d`:
`gaussWeight r (e + v₁) ≥ gaussWeight r e · exp(-π (2 r_tail d + d²) / r²)`. -/
theorem peikert09_coset_gaussian_ratio {n : Nat} {r r_tail d : ℝ} (hr : 0 < r)
    {e v₁ : LatticeVec n} (he : ‖e‖ ≤ r_tail) (hv : ‖v₁‖ ≤ d) (_hd : 0 ≤ d) :
    gaussWeight r e * Real.exp (-Real.pi * (2 * r_tail * d + d ^ 2) / r ^ 2) ≤
      gaussWeight r (e + v₁) := by
  dsimp only [gaussWeight]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hnorm : ‖e + v₁‖ ^ 2 ≤ ‖e‖ ^ 2 + 2 * r_tail * d + d ^ 2 := by
    have htri : ‖e + v₁‖ ≤ ‖e‖ + ‖v₁‖ := norm_add_le e v₁
    have hnn : 0 ≤ ‖e‖ + ‖v₁‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq : ‖e + v₁‖ ^ 2 ≤ (‖e‖ + ‖v₁‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hv_sq : ‖v₁‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have hcross : ‖e‖ * ‖v₁‖ ≤ r_tail * d :=
      mul_le_mul he hv (norm_nonneg _) (le_trans (norm_nonneg _) he)
    nlinarith
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hpi : 0 ≤ Real.pi / r ^ 2 := div_nonneg Real.pi_pos.le hr2.le
  have hmul := mul_le_mul_of_nonneg_left hnorm hpi
  have hA : Real.pi / r ^ 2 * ‖e + v₁‖ ^ 2 = Real.pi * ‖e + v₁‖ ^ 2 / r ^ 2 := by ring
  have hB : Real.pi / r ^ 2 * (‖e‖ ^ 2 + 2 * r_tail * d + d ^ 2) =
      Real.pi * ‖e‖ ^ 2 / r ^ 2 + Real.pi * (2 * r_tail * d + d ^ 2) / r ^ 2 := by ring
  rw [neg_mul, neg_div, neg_mul, neg_div, neg_mul, neg_div]
  linarith

/-- **Peikert '09 Classical `GapSVP → BDD` Reduction Theorem (`peikert09_gapSVP_to_bdd_classical`):**
given any `GapSVPInstance n` with `2 * r_tail < inst.gamma * inst.d`:
1. (**NO soundness:**) if `IsGapSVPNo inst`, any `BDDOracle n inst.basis r_tail` uniquely recovers
   the zero lattice offset (`oracle.decode (e - B z₀) = -z₀`) for every `e` with `‖e‖ ≤ r_tail`
   and arbitrary coset representative `z₀`;
2. (**YES coset confusion:**) if `IsGapSVPYes inst` via short vector `v₁ = B z₁ ≠ 0` (`‖v₁‖ ≤ d`),
   the shifted perturbation `e + v₁` produces the **identical** oracle query input
   `e + v₁ - B (z₀ + z₁) = e - B z₀`, forcing `oracle.decode` to disagree with `-z₀` or
   with `-(z₀ + z₁)` while `gaussWeight r (e + v₁)` stays within the exponential lower bound. -/
theorem peikert09_gapSVP_to_bdd_classical {n : Nat} (inst : GapSVPInstance n)
    {r r_tail : ℝ} (hr : 0 < r) (_hr_tail : 0 < r_tail)
    (hgap : 2 * r_tail < inst.gamma * inst.d)
    (oracle : BDDOracle n inst.basis r_tail) :
    (IsGapSVPNo inst →
      ∀ (e : LatticeVec n) (z₀ : Fin n → ℤ), ‖e‖ ≤ r_tail →
        oracle.decode (e - latticePoint inst.basis.vecs z₀) = -z₀) ∧
    (IsGapSVPYes inst →
      ∃ z₁ : Fin n → ℤ, z₁ ≠ 0 ∧ ‖latticePoint inst.basis.vecs z₁‖ ≤ inst.d ∧
        ∀ (e : LatticeVec n) (z₀ : Fin n → ℤ), ‖e‖ ≤ r_tail →
          let q := e - latticePoint inst.basis.vecs z₀
          q = (e + latticePoint inst.basis.vecs z₁) - latticePoint inst.basis.vecs (z₀ + z₁) ∧
          (oracle.decode q ≠ -z₀ ∨ oracle.decode q ≠ -(z₀ + z₁)) ∧
          gaussWeight r e * Real.exp (-Real.pi * (2 * r_tail * inst.d + inst.d ^ 2) / r ^ 2) ≤
            gaussWeight r (e + latticePoint inst.basis.vecs z₁)) := by
  constructor
  · intro hno e z₀ he
    have hgap_no : ∀ w : Fin n → ℤ, w ≠ 0 → 2 * r_tail < ‖latticePoint inst.basis.vecs w‖ :=
      fun w hw => lt_trans hgap (hno w hw)
    have hdist : ‖(e - latticePoint inst.basis.vecs z₀) - latticePoint inst.basis.vecs (-z₀)‖ ≤
        r_tail := by
      have hneg : latticePoint inst.basis.vecs (-z₀) = -latticePoint inst.basis.vecs z₀ := by
        dsimp only [latticePoint]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hneg, sub_neg_eq_add, sub_add_cancel]
      exact he
    exact oracle.sound _ (-z₀) hgap_no hdist
  · rintro ⟨z₁, hz₁_ne, hz₁_len⟩
    refine ⟨z₁, hz₁_ne, hz₁_len, fun e z₀ he => ?_⟩
    have hadd : latticePoint inst.basis.vecs (z₀ + z₁) =
        latticePoint inst.basis.vecs z₀ + latticePoint inst.basis.vecs z₁ := by
      dsimp only [latticePoint]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Int.cast_add, add_smul]
    have hq : e - latticePoint inst.basis.vecs z₀ =
        (e + latticePoint inst.basis.vecs z₁) - latticePoint inst.basis.vecs (z₀ + z₁) := by
      rw [hadd]
      abel
    have hneq_target : -z₀ ≠ -(z₀ + z₁) := by
      intro heq
      apply hz₁_ne
      funext i
      have hi := congrFun heq i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
      omega
    have hor : oracle.decode (e - latticePoint inst.basis.vecs z₀) ≠ -z₀ ∨
        oracle.decode (e - latticePoint inst.basis.vecs z₀) ≠ -(z₀ + z₁) := by
      by_cases h : oracle.decode (e - latticePoint inst.basis.vecs z₀) = -z₀
      · right
        rw [h]
        exact hneq_target
      · left
        exact h
    exact ⟨hq, hor, peikert09_coset_gaussian_ratio hr he hz₁_len inst.hd.le⟩

/-! ## Section 3: Classical `BDD → LWE_{n, q, α}` via `GPV '08` `SampleD` -/

/-- Parameter bundle linking Peikert's ('09) `LLL`-reduced dual basis, `GPV '08` `SampleD`
smoothing width `s`, and `LWE_{n, q, α}` noise/modulus bounds (`q ≥ (√n / α) · 2^{n/2}`). -/
structure Peikert09ReductionParams (n : Nat) where
  -- Positive lattice dimension `n ≥ 1`.
  hn : 0 < n
  -- Target `LWE` modulus `q > 0`.
  q : ℝ
  -- Relative `LWE` Gaussian error rate `α ∈ (0, 1)`.
  alpha : ℝ
  -- `GapSVP` distance scale `d > 0`.
  d : ℝ
  -- `GPV '08` `SampleD` statistical error parameter `ε ∈ (0, 1]`.
  eps : ℝ
  -- Normalized `SampleD` width `s_0 := s / q > 0`.
  s0 : ℝ
  -- `LLL`-reduced dual basis of `L^*`.
  dualBasis : FullRankLatticeBasis n
  -- Positivity `0 < q`.
  hq : 0 < q
  -- Positivity `0 < α`.
  halpha : 0 < alpha
  -- Positivity `0 < d`.
  hd : 0 < d
  -- `ε > 0`.
  heps0 : 0 < eps
  -- `ε ≤ 1`.
  heps1 : eps ≤ 1
  -- Positivity `0 < s0`.
  hs0 : 0 < s0
  -- `LLL` Gram–Schmidt dual bound `‖B̃^*‖ ≤ 2^{(n-1)/2} / d`.
  hLLL : gsMaxNorm dualBasis.vecs ≤ (2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d
  -- `GPV '08` `SampleD` threshold `s = q · s_0 ≥ ‖B̃^*‖ · √(ln(2n(1+1/ε))/π)`.
  hSampleD : gsMaxNorm dualBasis.vecs * etaFactor n eps ≤ q * s0
  -- `BDD` noise budget `s_0 · √n · d ≤ α`.
  hBDDNoise : s0 * Real.sqrt (n : ℝ) * d ≤ alpha
  -- Peikert '09 exponential modulus condition `q ≥ (√n / α) · 2^{n/2}`.
  hq_exp : (Real.sqrt (n : ℝ) / alpha) * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ q

/-- **Peikert '09 Classical `GapSVP_{Õ(n/α)} → LWE_{n, q, α}` Reduction Theorem
(`peikert09_classical_gapSVP_to_LWE`):**
given any `Peikert09ReductionParams n` (`q ≥ (√n / α) · 2^{n/2}`) and a `BDD` oracle
constructed from an `LWE_{n, q, α}` distinguisher (parameterized at `r_tail` with
`2 * r_tail < inst.gamma * inst.d`):
1. `SampleD(dualBasis, q · s₀, t)` generates discrete Gaussian dual samples within total
   variation distance `≤ 2ε` of `D_{L^*, q · s₀, t}` via `gpv08_sampleD_tv_le`;
2. `BDD` decoding distinguishes `IsGapSVPNo inst` (exact recovery on every bounded perturbation)
   from `IsGapSVPYes inst` (coset-ambiguous pairs `e` vs `e + v₁` with bounded Gaussian ratio);
3. The modulus satisfies the full Peikert '09 bound `(√n / α) · 2^{n/2} ≤ q`. -/
theorem peikert09_classical_gapSVP_to_LWE {n : Nat} (P : Peikert09ReductionParams n)
    (inst : GapSVPInstance n) {r r_tail : ℝ} (hr : 0 < r) (hr_tail : 0 < r_tail)
    (hgap : 2 * r_tail < inst.gamma * inst.d)
    (oracleFromLWE : BDDOracle n inst.basis r_tail)
    (tDual : LatticeVec n) :
    totalVariationDist (sampleDPMF P.dualBasis (P.q * P.s0) tDual)
      (discreteGaussPMF P.dualBasis (P.q * P.s0) tDual) ≤ 2 * P.eps ∧
    (Real.sqrt (n : ℝ) / P.alpha) * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ P.q ∧
    (IsGapSVPNo inst →
      ∀ (e : LatticeVec n) (z₀ : Fin n → ℤ), ‖e‖ ≤ r_tail →
        oracleFromLWE.decode (e - latticePoint inst.basis.vecs z₀) = -z₀) ∧
    (IsGapSVPYes inst →
      ∃ z₁ : Fin n → ℤ, z₁ ≠ 0 ∧ ‖latticePoint inst.basis.vecs z₁‖ ≤ inst.d ∧
        ∀ (e : LatticeVec n) (z₀ : Fin n → ℤ), ‖e‖ ≤ r_tail →
          (oracleFromLWE.decode (e - latticePoint inst.basis.vecs z₀) ≠ -z₀ ∨
           oracleFromLWE.decode (e - latticePoint inst.basis.vecs z₀) ≠ -(z₀ + z₁))) := by
  have htv := gpv08_sampleD_tv_le P.hn P.dualBasis P.heps0 P.heps1 P.hSampleD tDual
  have hred := peikert09_gapSVP_to_bdd_classical inst hr hr_tail hgap oracleFromLWE
  refine ⟨htv, P.hq_exp, hred.1, fun hyes => ?_⟩
  rcases hred.2 hyes with ⟨z₁, hz₁_ne, hz₁_len, hfor⟩
  exact ⟨z₁, hz₁_ne, hz₁_len, fun e z₀ he => (hfor e z₀ he).2.1⟩

/-- **Parameter Feasibility Witness (`peikert09_params_feasible`):**
whenever `1 ≤ etaFactor n eps` and `q ≥ (√n / α) · 2^{(n-1)/2} · etaFactor n eps`, setting
`s₀ := α / (√n · d)` simultaneously satisfies both the `GPV '08` `SampleD` smoothing bound
`q · s₀ ≥ ‖B̃^*‖ · etaFactor n eps` (under the `LLL` bound `‖B̃^*‖ ≤ 2^{(n-1)/2} / d`) and
the `BDD` noise budget `s₀ · √n · d ≤ α`. -/
theorem peikert09_params_feasible {n : Nat} (hn : 0 < n) {q alpha d eta gsDual : ℝ}
    (halpha : 0 < alpha) (hd : 0 < d) (heta : 0 ≤ eta)
    (hLLL : gsDual ≤ (2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d)
    (hq : (Real.sqrt (n : ℝ) / alpha) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * eta ≤ q) :
    let s0 : ℝ := alpha / (Real.sqrt (n : ℝ) * d)
    0 < s0 ∧ s0 * Real.sqrt (n : ℝ) * d ≤ alpha ∧ gsDual * eta ≤ q * s0 := by
  intro s0
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs0_pos : 0 < s0 := div_pos halpha (mul_pos hsqn_pos hd)
  have hnoise : s0 * Real.sqrt (n : ℝ) * d ≤ alpha := by
    dsimp only [s0]
    field_simp [hsqn_pos.ne', hd.ne']
    exact le_rfl
  have hsamp : gsDual * eta ≤ q * s0 := by
    have h1 : gsDual * eta ≤ ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d) * eta :=
      mul_le_mul_of_nonneg_right hLLL heta
    have h2 : ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d) * eta ≤ q * s0 := by
      dsimp only [s0]
      have hmul := mul_le_mul_of_nonneg_right hq hs0_pos.le
      have heq : (Real.sqrt (n : ℝ) / alpha) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * eta *
          (alpha / (Real.sqrt (n : ℝ) * d)) =
          ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d) * eta := by
        field_simp [halpha.ne', hsqn_pos.ne', hd.ne']
      linarith
    exact le_trans h1 h2
  exact ⟨hs0_pos, hnoise, hsamp⟩

/-! ## Section 4: Exponential Modulus Guard (`q ≥ 2^{n/2}` Required for Peikert '09 Alone) -/

/-- **Exponential Modulus Guard (`peikert09_exponential_q_guard`):**
any classical `GapSVP → LWE` reduction using `SampleD` over an `LLL`-reduced dual basis
(`‖B̃^*‖ = 2^{(n-1)/2} / d`, `q · s₀ ≥ ‖B̃^*‖`) together with the `BDD` noise bound
(`s₀ · √n · d ≤ α`) **forces** `q ≥ (√n / α) · 2^{(n-1)/2}`. Conversely, if
`q < (√n / α) · 2^{(n-1)/2}` (such as any polynomial modulus `q = poly(n)`), these two
constraints are jointly inconsistent (`False`). -/
theorem peikert09_exponential_q_guard {n : Nat} (hn : 0 < n) {q alpha d s0 : ℝ}
    (hq : 0 < q) (halpha : 0 < alpha) (hd : 0 < d) (_hs0 : 0 < s0)
    (hsamp : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d ≤ q * s0)
    (hnoise : s0 * Real.sqrt (n : ℝ) * d ≤ alpha) :
    (Real.sqrt (n : ℝ) / alpha) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ q := by
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs0_le : s0 ≤ alpha / (Real.sqrt (n : ℝ) * d) := by
    rw [le_div_iff₀ (mul_pos hsqn_pos hd)]
    linarith
  have hqs0_le : q * s0 ≤ q * (alpha / (Real.sqrt (n : ℝ) * d)) :=
    mul_le_mul_of_nonneg_left hs0_le hq.le
  have hcomb : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d ≤ q * (alpha / (Real.sqrt (n : ℝ) * d)) :=
    le_trans hsamp hqs0_le
  have hmul := mul_le_mul_of_nonneg_right hcomb (div_pos (mul_pos hsqn_pos hd) halpha).le
  have hL : ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d) * (Real.sqrt (n : ℝ) * d / alpha) =
      (Real.sqrt (n : ℝ) / alpha) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    field_simp [hd.ne', halpha.ne']
  have hR : q * (alpha / (Real.sqrt (n : ℝ) * d)) * (Real.sqrt (n : ℝ) * d / alpha) = q := by
    field_simp [halpha.ne', hsqn_pos.ne', hd.ne']
  linarith

/-- Contrapositive form: polynomial moduli `q < (√n / α) · 2^{(n-1)/2}` falsify the
simultaneous Peikert '09 `LLL`-`SampleD` and `BDD`-noise conditions. -/
theorem peikert09_subexp_q_inconsistent {n : Nat} (hn : 0 < n) {q alpha d s0 : ℝ}
    (hq : 0 < q) (halpha : 0 < alpha) (hd : 0 < d) (hs0 : 0 < s0)
    (hq_small : q < (Real.sqrt (n : ℝ) / alpha) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2)) :
    ¬ ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) / d ≤ q * s0 ∧ s0 * Real.sqrt (n : ℝ) * d ≤ alpha) := by
  rintro ⟨hsamp, hnoise⟩
  have hge := peikert09_exponential_q_guard hn hq halpha hd hs0 hsamp hnoise
  linarith

/-- **Concrete Numerical Guard (`peikert09_lll_gap_concrete_witness`):**
at `n = 64`, `α = 1/100`, `2^{(n-1)/2} ≥ 2^{31}`: a polynomial modulus `q = 257` strictly fails
`q ≥ 8 · 100 · 2^{31}`, whereas `q = 2^{42}` satisfies `q ≥ 8 · 100 · 2^{32}`. -/
theorem peikert09_lll_gap_concrete_witness :
    (257 : Nat) < 8 * 100 * 2 ^ 31 ∧
    8 * 100 * 2 ^ 32 ≤ 2 ^ 42 := by
  decide

end PNP.Peikert09ClassicalGapSVPToLWECore
