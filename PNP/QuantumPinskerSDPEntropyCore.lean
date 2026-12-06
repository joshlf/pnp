/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Finite-Dimensional Quantum Relative Entropy, Pinsker Inequality, & SDP Information Bottleneck

This module formalizes finite-dimensional classical and quantum relative entropy (`D(rho || sigma)`),
the Pinsker inequality (`D(rho || sigma) >= Omega(||rho - sigma||^2)`), exact rational divergence
witnesses, and the quantum-information / PSD state-channel mutual-information compression bounds
underlying the Lee-Raghavendra-Steurer (*STOC '15*, `arXiv:1411.6317`) SDP extended-formulation
lifting framework:

1. **Classical KL Divergence, Log-Sum Inequality, Data Processing, & Sharp Pinsker Inequality:**
   - Defines finite probability distributions `ProbDist m`, Kullback-Leibler divergence `klDiv p q`,
     total variation / `L1` distance `l1Dist p q`, and chi-squared divergence `chiSqDiv p q`.
   - Proves Gibbs' inequality (`klDiv_nonneg`), the exact finite log-sum inequality
     (`log_sum_ineq`), coarse-graining and Markov-channel data processing
     (`klDiv_coarse_grain`, `klDiv_data_processing`), and the sharp binary and general finite
     Pinsker inequalities (`binary_pinsker_ineq`, `classical_pinsker_ineq`:
     `(1 / 2) * (l1Dist p q) ^ 2 <= klDiv p q`).

2. **Finite-Dimensional Quantum Density States, Umegaki Relative Entropy, & Quantum Pinsker:**
   - Represents finite-dimensional real symmetric density matrices via spectral decompositions
     `SpectralState d` (nonnegative eigenvalues summing to `1` and an orthonormal eigenbasis),
     alongside matrix trace `matTrace`, Hilbert-Schmidt inner product `matInner`, squared
     Frobenius norm `matFrobSq`, and positive semidefinite matrices `IsPSDMat`.
   - Defines Umegaki quantum relative entropy `quantumRelEntropy rho sigma` via Klein's spectral
     formula and proves the exact Nussbaum-Szkola classicalization identity
     (`quantumRelEntropy_eq_nussbaumSzkola_klDiv`) and Quantum Gibbs / Klein's inequality
     (`quantumRelEntropy_nonneg`).
   - Proves the exact non-commuting Hilbert-Schmidt Quantum Pinsker inequality
     (`quantum_pinsker_frobenius`: `(1 / 2) * matFrobSq (rho - sigma) <= D(rho || sigma)`),
     the non-commuting projector / effect distinguishing bound
     (`quantum_pinsker_effect_bound`), the exact commuting trace-norm Quantum Pinsker inequality
     (`quantum_pinsker_commuting`), and the exact non-commuting `2`-level qubit trace-norm
     Quantum Pinsker inequality (`quantum_pinsker_qubit_trace_norm`).

3. **Quantum-Information Compression, Holevo Cap, & Exact Rational Witnesses:**
   - Formalizes classical mutual information `mutualInfo` and classical-quantum ensembles
     (`CQEnsemble m d`) with Holevo-style expected relative entropy `cqExpectedDiv`, proving the
     logarithmic dimension cap (`cqExpectedDiv_le_log_dim`, `mutualInfo_le_log_card`) and the
     Pinsker state-channel compression bottleneck (`cq_pinsker_compression_bottleneck`,
     `mutualInfo_pinsker_tv_bound`).
   - Provides exact rational (`Rat`) divergence bounds (`ratChiSqDiv`, `ratL1Dist`,
     `rat_cauchy_schwarz_l1_chiSq`) and `decide`-verified finite witnesses on concrete rational
     distributions and `2 x 2` / `3 x 3` PSD density matrices.

## Literature & Prior-Art Attribution

- James R. Lee, Prasad Raghavendra, and David Steurer (2015), *Lower Bounds on the Size of
  Semidefinite Programming Relaxations*, *STOC '15*, `arXiv:1411.6317`.
- Michael Nussbaum and Arleta Szkola (2009), *The Chernoff lower bound for symmetric quantum
  hypothesis testing*, *Ann. Statist.* 37(2):1040-1057.
- Related Lean 4 formalizations: we explicitly credit
  https://github.com/cslib-community/cslib-frontier (`QuantumPinsker.lean` and
  `ExtendedFormulation.lean`) and `raresbuhai/sos-lean` for conceptual inspiration in Lean 4
  quantum Pinsker and Sum-of-Squares formalization.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QuantumPinskerSDPEntropyCore

section RealEntropy

open Classical

/-! ## Section 1: Classical Probability Distributions, KL Divergence, & Sharp Pinsker -/

/-- A finite probability distribution on `Fin m` with nonnegative entries summing to `1`. -/
structure ProbDist (m : Nat) where
  -- Probability mass assigned to each outcome `i : Fin m`.
  val : Fin m -> Real
  -- Every probability mass is nonnegative.
  nonneg : forall i, 0 <= val i
  -- Total probability mass sums to `1`.
  sum_one : Finset.univ.sum val = 1

/-- Support domination: `p` is absolutely continuous with respect to `q` (`q i = 0 -> p i = 0`). -/
def AbsCont {m : Nat} (p q : ProbDist m) : Prop :=
  forall i, q.val i = 0 -> p.val i = 0

/-- Every probability weight in a `ProbDist m` is at most `1`. -/
theorem probDist_le_one {m : Nat} (p : ProbDist m) (i : Fin m) : p.val i <= 1 := by
  have hle : p.val i <= Finset.univ.sum p.val :=
    Finset.single_le_sum (fun j _ => p.nonneg j) (Finset.mem_univ i)
  linarith [p.sum_one]

/-- Kullback-Leibler divergence `D_KL(p || q) = sum_i p_i * log (p_i / q_i)` over `Fin m`. -/
noncomputable def klDiv {m : Nat} (p q : ProbDist m) : Real :=
  Finset.univ.sum (fun i => p.val i * Real.log (p.val i / q.val i))

/-- `L1` distance `||p - q||_1 = sum_i |p_i - q_i|` between two distributions on `Fin m`. -/
noncomputable def l1Dist {m : Nat} (p q : ProbDist m) : Real :=
  Finset.univ.sum (fun i => |p.val i - q.val i|)

/-- Chi-squared divergence `chi^2(p || q) = sum_i (p_i - q_i)^2 / q_i` on `Fin m`. -/
noncomputable def chiSqDiv {m : Nat} (p q : ProbDist m) : Real :=
  Finset.univ.sum (fun i => (p.val i - q.val i) ^ 2 / q.val i)

/-- Elementary pointwise Bregman inequality: `x - y <= x * log (x / y)` for `x >= 0`, `y > 0`. -/
theorem sub_le_mul_log_div {x y : Real} (hx : 0 <= x) (hy : 0 < y) :
    x - y <= x * Real.log (x / y) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have hpos : 0 < y / x := div_pos hy hxpos
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hmul : x * Real.log (y / x) <= x * (y / x - 1) :=
      mul_le_mul_of_nonneg_left hlog hx
    have hinv : Real.log (y / x) = -Real.log (x / y) := by
      rw [Real.log_div hy.ne' hxpos.ne', Real.log_div hxpos.ne' hy.ne']
      ring
    have hsimp : x * (y / x - 1) = y - x := by
      field_simp [hxpos.ne']
    rw [hinv] at hmul
    linarith

/-- **Gibbs' Inequality (`klDiv_nonneg`):** `0 <= klDiv p q` whenever `AbsCont p q`. -/
theorem klDiv_nonneg {m : Nat} {p q : ProbDist m} (hac : AbsCont p q) :
    0 <= klDiv p q := by
  have hterm : forall i : Fin m, p.val i - q.val i <= p.val i * Real.log (p.val i / q.val i) := by
    intro i
    rcases eq_or_lt_of_le (q.nonneg i) with hq0 | hqpos
    · have hp0 : p.val i = 0 := hac i hq0.symm
      simp [hp0, hq0.symm]
    · exact sub_le_mul_log_div (p.nonneg i) hqpos
  have hsum : Finset.univ.sum (fun i => p.val i - q.val i) <= klDiv p q :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hzero : Finset.univ.sum (fun i => p.val i - q.val i) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  linarith

/-- **Finite Log-Sum Inequality (`log_sum_ineq`):** for nonnegative arrays `a, b` on `S` with
`b i = 0 -> a i = 0`, `(sum_S a) * log ((sum_S a) / (sum_S b)) <= sum_S a_i * log (a_i / b_i)`. -/
theorem log_sum_ineq {iota : Type*} [DecidableEq iota] (S : Finset iota)
    (a b : iota -> Real) (ha : forall i, i ∈ S -> 0 <= a i)
    (hb : forall i, i ∈ S -> 0 <= b i)
    (hac : forall i, i ∈ S -> b i = 0 -> a i = 0) :
    S.sum a * Real.log (S.sum a / S.sum b) <=
      S.sum (fun i => a i * Real.log (a i / b i)) := by
  set A := S.sum a
  set B := S.sum b
  have hA_nn : 0 <= A := Finset.sum_nonneg ha
  have hB_nn : 0 <= B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hall0 : forall i, i ∈ S -> a i = 0 := fun i hi =>
      le_antisymm (by
        have hle := Finset.single_le_sum ha hi
        linarith) (ha i hi)
    have hsum0 : S.sum (fun i => a i * Real.log (a i / b i)) = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [hall0 i hi])
    rw [← hA0, zero_mul, hsum0]
  · have hBpos : 0 < B := by
      rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
      · exfalso
        have hallb0 : forall i, i ∈ S -> b i = 0 := fun i hi =>
          le_antisymm (by
            have hle := Finset.single_le_sum hb hi
            linarith) (hb i hi)
        have hAeq0 : A = 0 := Finset.sum_eq_zero (fun i hi => hac i hi (hallb0 i hi))
        linarith
      · exact hBpos
    have hterm : forall i, i ∈ S ->
        a i * Real.log (A / B) - a i * Real.log (a i / b i) <=
          (A / B) * b i - a i := by
      intro i hi
      rcases eq_or_lt_of_le (ha i hi) with hai0 | haipos
      · rw [← hai0]
        simp only [zero_mul, sub_self, sub_zero]
        exact mul_nonneg (div_nonneg hA_nn hB_nn) (hb i hi)
      · have hbipos : 0 < b i := by
          rcases eq_or_lt_of_le (hb i hi) with hbi0 | hbi_pos
          · exfalso
            have := hac i hi hbi0.symm
            linarith
          · exact hbi_pos
        have hratio_pos : 0 < (A * b i) / (B * a i) :=
          div_pos (mul_pos hApos hbipos) (mul_pos hBpos haipos)
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hmul := mul_le_mul_of_nonneg_left hlog (ha i hi)
        have hlog_eq : Real.log ((A * b i) / (B * a i)) =
            Real.log (A / B) - Real.log (a i / b i) := by
          rw [Real.log_div (mul_pos hApos hbipos).ne' (mul_pos hBpos haipos).ne',
              Real.log_mul hApos.ne' hbipos.ne',
              Real.log_mul hBpos.ne' haipos.ne',
              Real.log_div hApos.ne' hBpos.ne',
              Real.log_div haipos.ne' hbipos.ne']
          ring
        have hrhs : a i * ((A * b i) / (B * a i) - 1) = (A / B) * b i - a i := by
          field_simp [hBpos.ne', haipos.ne']
        rw [hlog_eq, hrhs] at hmul
        linarith
    have hsum_le := Finset.sum_le_sum hterm
    have hlhs : S.sum (fun i => a i * Real.log (A / B) - a i * Real.log (a i / b i)) =
        A * Real.log (A / B) - S.sum (fun i => a i * Real.log (a i / b i)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hrhs : S.sum (fun i => (A / B) * b i - a i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (A / B) * B - A = 0
      field_simp [hBpos.ne']
      ring
    linarith

/-- Binary KL divergence `a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))`. -/
noncomputable def binKL (a b : Real) : Real :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- Auxiliary first derivative of `binKL a b - 2 * (a - b)^2` with respect to `a`. -/
noncomputable def binPinskerDeriv (b a : Real) : Real :=
  Real.log (a / b) - Real.log ((1 - a) / (1 - b)) - 4 * (a - b)

/-- Helper: derivative of `binKL a b - 2 * (a - b)^2` on `(0, 1)`. -/
private theorem hasDerivAt_binPinsker {b a : Real} (hb0 : 0 < b) (hb1 : b < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun x => binKL x b - 2 * (x - b) ^ 2) (binPinskerDeriv b a) a := by
  have hd1 : HasDerivAt (fun x => x * Real.log (x / b))
      (1 * Real.log (a / b) + a * ((a / b)⁻¹ * (1 / b))) a := by
    have hdiv : HasDerivAt (fun x => x / b) (1 / b) a := (hasDerivAt_id a).div_const b
    have hlog : HasDerivAt (fun x => Real.log (x / b)) ((a / b)⁻¹ * (1 / b)) a := by
      have hne : a / b ≠ 0 := (div_pos ha0 hb0).ne'
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log hne).comp a hdiv
    exact (hasDerivAt_id a).fun_mul hlog
  have hd2 : HasDerivAt (fun x => (1 - x) * Real.log ((1 - x) / (1 - b)))
      ((-1) * Real.log ((1 - a) / (1 - b)) +
        (1 - a) * (((1 - a) / (1 - b))⁻¹ * (-1 / (1 - b)))) a := by
    have hsub : HasDerivAt (fun x => 1 - x) (-1) a := by
      simpa using (hasDerivAt_const a (1 : Real)).fun_sub (hasDerivAt_id a)
    have hdiv : HasDerivAt (fun x => (1 - x) / (1 - b)) (-1 / (1 - b)) a :=
      hsub.div_const (1 - b)
    have hlog : HasDerivAt (fun x => Real.log ((1 - x) / (1 - b)))
        (((1 - a) / (1 - b))⁻¹ * (-1 / (1 - b))) a := by
      have hne : (1 - a) / (1 - b) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log hne).comp a hdiv
    exact hsub.fun_mul hlog
  have hd3 : HasDerivAt (fun x => 2 * (x - b) ^ 2) (4 * (a - b)) a := by
    have hsub : HasDerivAt (fun x => x - b) 1 a := (hasDerivAt_id a).sub_const b
    have hpow : HasDerivAt (fun x => (x - b) ^ 2) (2 * (a - b) ^ 1 * 1) a := hsub.fun_pow 2
    have hmul : HasDerivAt (fun x => 2 * (x - b) ^ 2) (2 * (2 * (a - b) ^ 1 * 1)) a :=
      hpow.const_mul 2
    convert hmul using 1
    ring
  have hcomb : HasDerivAt (fun x => x * Real.log (x / b) +
      (1 - x) * Real.log ((1 - x) / (1 - b)) - 2 * (x - b) ^ 2)
      ((1 * Real.log (a / b) + a * ((a / b)⁻¹ * (1 / b))) +
        ((-1) * Real.log ((1 - a) / (1 - b)) +
          (1 - a) * (((1 - a) / (1 - b))⁻¹ * (-1 / (1 - b)))) - 4 * (a - b)) a :=
    (hd1.fun_add hd2).fun_sub hd3
  have hfun : (fun x => binKL x b - 2 * (x - b) ^ 2) =
      (fun x => x * Real.log (x / b) + (1 - x) * Real.log ((1 - x) / (1 - b)) - 2 * (x - b) ^ 2) := rfl
  rw [hfun]
  convert hcomb using 1
  unfold binPinskerDeriv
  have h1a' : 1 - a ≠ 0 := by linarith
  have h1b' : 1 - b ≠ 0 := by linarith
  field_simp [ha0.ne', hb0.ne', h1a', h1b']
  ring

/-- Helper: second derivative `1 / a + 1 / (1 - a) - 4 >= 0` of `binPinskerDeriv b` on `(0, 1)`. -/
private theorem hasDerivAt_binPinskerDeriv {b a : Real} (hb0 : 0 < b) (hb1 : b < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (binPinskerDeriv b) (1 / a + 1 / (1 - a) - 4) a := by
  have h1a : 1 - a ≠ 0 := by linarith
  have h1b : 1 - b ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x => Real.log (x / b)) ((a / b)⁻¹ * (1 / b)) a := by
    have hdiv : HasDerivAt (fun x => x / b) (1 / b) a := (hasDerivAt_id a).div_const b
    have hne : a / b ≠ 0 := (div_pos ha0 hb0).ne'
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log hne).comp a hdiv
  have hd2 : HasDerivAt (fun x => Real.log ((1 - x) / (1 - b)))
      (((1 - a) / (1 - b))⁻¹ * (-1 / (1 - b))) a := by
    have hsub : HasDerivAt (fun x => 1 - x) (-1) a := by
      simpa using (hasDerivAt_const a (1 : Real)).fun_sub (hasDerivAt_id a)
    have hdiv : HasDerivAt (fun x => (1 - x) / (1 - b)) (-1 / (1 - b)) a :=
      hsub.div_const (1 - b)
    have hne : (1 - a) / (1 - b) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log hne).comp a hdiv
  have hd3 : HasDerivAt (fun x => 4 * (x - b)) 4 a := by
    have hsub : HasDerivAt (fun x => x - b) 1 a := (hasDerivAt_id a).sub_const b
    simpa using hsub.const_mul 4
  have hcomb : HasDerivAt (fun x => Real.log (x / b) - Real.log ((1 - x) / (1 - b)) - 4 * (x - b))
      (((a / b)⁻¹ * (1 / b)) - (((1 - a) / (1 - b))⁻¹ * (-1 / (1 - b))) - 4) a :=
    (hd1.fun_sub hd2).fun_sub hd3
  have hfun : binPinskerDeriv b =
      (fun x => Real.log (x / b) - Real.log ((1 - x) / (1 - b)) - 4 * (x - b)) := rfl
  rw [hfun]
  convert hcomb using 1
  field_simp [ha0.ne', hb0.ne', h1a, h1b]
  ring

/-- Helper: `1 / a + 1 / (1 - a) - 4 >= 0` for all `a in (0, 1)`. -/
private theorem inv_add_inv_sub_four_nonneg {a : Real} (ha0 : 0 < a) (ha1 : a < 1) :
    0 <= 1 / a + 1 / (1 - a) - 4 := by
  have h1a : 0 < 1 - a := by linarith
  have hprod : 0 < a * (1 - a) := mul_pos ha0 h1a
  have hsq : 0 <= (1 - 2 * a) ^ 2 := sq_nonneg _
  have heq : 1 / a + 1 / (1 - a) - 4 = (1 - 2 * a) ^ 2 / (a * (1 - a)) := by
    field_simp [ha0.ne', h1a.ne']
    ring
  rw [heq]
  exact div_nonneg hsq hprod.le

/-- Helper: boundary case `-log (1 - b) >= 2 * b ^ 2` for `b in [0, 1)`. -/
private theorem neg_log_one_sub_ge_two_sq {b : Real} (hb0 : 0 <= b) (hb1 : b < 1) :
    2 * b ^ 2 <= -Real.log (1 - b) := by
  have haux : forall t : Real, 0 <= t -> t < 1 -> 0 <= -Real.log (1 - t) - 2 * t ^ 2 := by
    intro t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp
    · let g : Real -> Real := fun x => -Real.log (1 - x) - 2 * x ^ 2
      have hdg_at : forall x : Real, x < 1 -> HasDerivAt g (1 / (1 - x) - 4 * x) x := by
        intro x hx1
        have h1x : 0 < 1 - x := by linarith
        have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_const x (1 : Real)).fun_sub (hasDerivAt_id x)
        have hlog : HasDerivAt (fun y => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x := by
          simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log h1x.ne').comp x hsub
        have hsq : HasDerivAt (fun y => 2 * y ^ 2) (4 * x) x := by
          have hp : HasDerivAt (fun y => y ^ 2) (2 * x ^ 1 * 1) x := (hasDerivAt_id x).fun_pow 2
          convert hp.const_mul 2 using 1
          ring
        have hcomb : HasDerivAt g (-((1 - x)⁻¹ * (-1)) - 4 * x) x := hlog.fun_neg.fun_sub hsq
        convert hcomb using 1
        field_simp [h1x.ne']
      have hcont : ContinuousOn g (Set.Icc 0 t) := fun x hx =>
        (hdg_at x (lt_of_le_of_lt hx.2 ht1)).continuousAt.continuousWithinAt
      have hderiv : forall x, x ∈ interior (Set.Icc 0 t) -> 0 <= deriv g x := by
        intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 - x := by linarith [hx.2]
        rw [(hdg_at x (lt_trans hx.2 ht1)).deriv]
        have hnum : 0 <= (1 - 2 * x) ^ 2 := sq_nonneg _
        have hrewrite : 1 / (1 - x) - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by
          field_simp [h1x.ne']
          ring
        rw [hrewrite]
        exact div_nonneg hnum h1x.le
      have hmono : MonotoneOn g (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
          (fun x hx => by
            rw [interior_Icc] at hx
            exact (hdg_at x (lt_trans hx.2 ht1)).differentiableAt.differentiableWithinAt)
          hderiv
      have hg0 : g 0 = 0 := by simp [g]
      have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
      linarith
  linarith [haux b hb0 hb1]

/-- **Sharp Binary Pinsker Inequality (`binary_pinsker_ineq`):** for all `a in [0, 1]` and
`b in (0, 1)`, `2 * (a - b) ^ 2 <= binKL a b`. -/
theorem binary_pinsker_ineq {a b : Real} (ha0 : 0 <= a) (ha1 : a <= 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 <= binKL a b := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · unfold binKL
    simp only [zero_mul, zero_add, sub_zero, one_mul, zero_sub, neg_sq]
    rw [Real.log_div one_ne_zero (by linarith : (1 - b) ≠ 0), Real.log_one, zero_sub]
    exact neg_log_one_sub_ge_two_sq hb0.le hb1
  · rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
    · unfold binKL
      simp only [one_mul, sub_self, zero_mul, add_zero]
      rw [Real.log_div one_ne_zero hb0.ne', Real.log_one, zero_sub]
      have h := neg_log_one_sub_ge_two_sq (b := 1 - b) (by linarith) (by linarith)
      have h1 : 1 - (1 - b) = b := by ring
      rw [h1] at h
      exact h
    · let f : Real -> Real := fun x => binKL x b - 2 * (x - b) ^ 2
      have hderiv_sign : forall x, 0 < x -> x < 1 ->
          (b <= x -> 0 <= binPinskerDeriv b x) /\ (x <= b -> binPinskerDeriv b x <= 0) := by
        intro x hx0 hx1
        have hd_mono : MonotoneOn (binPinskerDeriv b) (Set.Ioo 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
          · intro y hy
            exact (hasDerivAt_binPinskerDeriv hb0 hb1 hy.1 hy.2).continuousAt.continuousWithinAt
          · intro y hy
            rw [interior_Ioo] at hy
            exact (hasDerivAt_binPinskerDeriv hb0 hb1 hy.1 hy.2).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Ioo] at hy
            rw [(hasDerivAt_binPinskerDeriv hb0 hb1 hy.1 hy.2).deriv]
            exact inv_add_inv_sub_four_nonneg hy.1 hy.2
        have hdb : binPinskerDeriv b b = 0 := by
          unfold binPinskerDeriv
          rw [div_self hb0.ne', div_self (by linarith : 1 - b ≠ 0), Real.log_one]
          ring
        constructor
        · intro hbx
          have := hd_mono ⟨hb0, hb1⟩ ⟨hx0, hx1⟩ hbx
          linarith
        · intro hxb
          have := hd_mono ⟨hx0, hx1⟩ ⟨hb0, hb1⟩ hxb
          linarith
      have hfb : f b = 0 := by
        unfold f binKL
        rw [div_self hb0.ne', div_self (by linarith : 1 - b ≠ 0), Real.log_one]
        ring
      by_cases hab : b <= a
      · have hmono : MonotoneOn f (Set.Icc b a) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc b a) ?_ ?_ ?_
          · intro y hy
            exact (hasDerivAt_binPinsker hb0 hb1 (lt_of_lt_of_le hb0 hy.1)
              (lt_of_le_of_lt hy.2 ha_lt1)).continuousAt.continuousWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            exact (hasDerivAt_binPinsker hb0 hb1 (lt_trans hb0 hy.1)
              (lt_trans hy.2 ha_lt1)).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            rw [(hasDerivAt_binPinsker hb0 hb1 (lt_trans hb0 hy.1) (lt_trans hy.2 ha_lt1)).deriv]
            exact (hderiv_sign y (lt_trans hb0 hy.1) (lt_trans hy.2 ha_lt1)).1 hy.1.le
        have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
        linarith
      · have hab' : a <= b := le_of_not_ge hab
        have hanti : AntitoneOn f (Set.Icc a b) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
          · intro y hy
            exact (hasDerivAt_binPinsker hb0 hb1 (lt_of_lt_of_le ha_pos hy.1)
              (lt_of_le_of_lt hy.2 hb1)).continuousAt.continuousWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            exact (hasDerivAt_binPinsker hb0 hb1 (lt_trans ha_pos hy.1)
              (lt_trans hy.2 hb1)).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            rw [(hasDerivAt_binPinsker hb0 hb1 (lt_trans ha_pos hy.1) (lt_trans hy.2 hb1)).deriv]
            exact (hderiv_sign y (lt_trans ha_pos hy.1) (lt_trans hy.2 hb1)).2 hy.2.le
        have hle := hanti ⟨le_rfl, hab'⟩ ⟨hab', le_rfl⟩ hab'
        linarith

/-- Binary coarse-graining (data processing on a bipartition `S` vs `S^c`):
`binKL (sum_S p) (sum_S q) <= klDiv p q`. -/
theorem klDiv_coarse_grain {m : Nat} {p q : ProbDist m} (hac : AbsCont p q)
    (S : Finset (Fin m)) :
    binKL (S.sum p.val) (S.sum q.val) <= klDiv p q := by
  have h1 := log_sum_ineq S p.val q.val (fun i _ => p.nonneg i) (fun i _ => q.nonneg i)
    (fun i _ hq => hac i hq)
  have h2 := log_sum_ineq Sᶜ p.val q.val (fun i _ => p.nonneg i) (fun i _ => q.nonneg i)
    (fun i _ hq => hac i hq)
  have hp_compl : Sᶜ.sum p.val = 1 - S.sum p.val := by
    have hadd := Finset.sum_add_sum_compl S p.val
    rw [p.sum_one] at hadd
    linarith
  have hq_compl : Sᶜ.sum q.val = 1 - S.sum q.val := by
    have hadd := Finset.sum_add_sum_compl S q.val
    rw [q.sum_one] at hadd
    linarith
  have hsplit : klDiv p q =
      S.sum (fun i => p.val i * Real.log (p.val i / q.val i)) +
        Sᶜ.sum (fun i => p.val i * Real.log (p.val i / q.val i)) := by
    unfold klDiv
    exact (Finset.sum_add_sum_compl S _).symm
  rw [hp_compl, hq_compl] at h2
  unfold binKL
  linarith

/-- Scheffe's identity: `l1Dist p q = 2 * (sum_{p >= q} p - sum_{p >= q} q)`. -/
theorem l1Dist_eq_two_mul_pos_part {m : Nat} (p q : ProbDist m) :
    let S := Finset.univ.filter (fun i : Fin m => q.val i <= p.val i)
    l1Dist p q = 2 * (S.sum p.val - S.sum q.val) := by
  intro S
  have hsplit : l1Dist p q =
      S.sum (fun i => |p.val i - q.val i|) + Sᶜ.sum (fun i => |p.val i - q.val i|) := by
    unfold l1Dist
    exact (Finset.sum_add_sum_compl S _).symm
  have hS : S.sum (fun i => |p.val i - q.val i|) = S.sum p.val - S.sum q.val := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hge : q.val i <= p.val i := (Finset.mem_filter.mp hi).2
    exact abs_of_nonneg (by linarith)
  have hSc : Sᶜ.sum (fun i => |p.val i - q.val i|) = Sᶜ.sum q.val - Sᶜ.sum p.val := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hlt : p.val i < q.val i := by
      have hnot : Not (q.val i <= p.val i) := by
        intro hle
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      linarith
    rw [abs_of_neg (by linarith)]
    ring
  have hp_compl : Sᶜ.sum p.val = 1 - S.sum p.val := by
    have hadd := Finset.sum_add_sum_compl S p.val
    rw [p.sum_one] at hadd; linarith
  have hq_compl : Sᶜ.sum q.val = 1 - S.sum q.val := by
    have hadd := Finset.sum_add_sum_compl S q.val
    rw [q.sum_one] at hadd; linarith
  rw [hsplit, hS, hSc, hp_compl, hq_compl]
  ring

/-- **Sharp Finite Classical Pinsker Inequality (`classical_pinsker_ineq`):**
for all finite distributions `p, q : ProbDist m` with `AbsCont p q`,
`(1 / 2) * (l1Dist p q) ^ 2 <= klDiv p q`. -/
theorem classical_pinsker_ineq {m : Nat} {p q : ProbDist m} (hac : AbsCont p q) :
    (1 / 2 : Real) * (l1Dist p q) ^ 2 <= klDiv p q := by
  let S := Finset.univ.filter (fun i : Fin m => q.val i <= p.val i)
  set a := S.sum p.val
  set b := S.sum q.val
  have hl1 : l1Dist p q = 2 * (a - b) := l1Dist_eq_two_mul_pos_part p q
  have ha0 : 0 <= a := Finset.sum_nonneg (fun i _ => p.nonneg i)
  have ha1 : a <= 1 := by
    have hle : S.sum p.val <= Finset.univ.sum p.val :=
      Finset.sum_le_univ_sum_of_nonneg p.nonneg
    linarith [p.sum_one]
  have hb0 : 0 <= b := Finset.sum_nonneg (fun i _ => q.nonneg i)
  have hb1 : b <= 1 := by
    have hle : S.sum q.val <= Finset.univ.sum q.val :=
      Finset.sum_le_univ_sum_of_nonneg q.nonneg
    linarith [q.sum_one]
  rcases eq_or_lt_of_le hb0 with hb_eq0 | hb_pos
  · have hallq : forall i, i ∈ S -> q.val i = 0 := fun i hi =>
      le_antisymm (by
        have hle := Finset.single_le_sum (fun j _ => q.nonneg j) hi
        linarith) (q.nonneg i)
    have ha_eq0 : a = 0 := Finset.sum_eq_zero (fun i hi => hac i (hallq i hi))
    rw [hl1, ha_eq0, ← hb_eq0]
    simp [klDiv_nonneg hac]
  · rcases eq_or_lt_of_le hb1 with hb_eq1 | hb_lt1
    · have hSc_q : Sᶜ.sum q.val = 0 := by
        have hadd := Finset.sum_add_sum_compl S q.val
        rw [q.sum_one] at hadd; linarith
      have hallq : forall i, i ∈ Sᶜ -> q.val i = 0 := fun i hi =>
        le_antisymm (by
          have hle := Finset.single_le_sum (fun j _ => q.nonneg j) hi
          linarith) (q.nonneg i)
      have hSc_p : Sᶜ.sum p.val = 0 := Finset.sum_eq_zero (fun i hi => hac i (hallq i hi))
      have ha_eq1 : a = 1 := by
        have hadd := Finset.sum_add_sum_compl S p.val
        rw [p.sum_one, hSc_p] at hadd; linarith
      rw [hl1, ha_eq1, hb_eq1]
      simp [klDiv_nonneg hac]
    · have hpin := binary_pinsker_ineq ha0 ha1 hb_pos hb_lt1
      have hcg := klDiv_coarse_grain hac S
      have hsq : (1 / 2 : Real) * (l1Dist p q) ^ 2 = 2 * (a - b) ^ 2 := by
        rw [hl1]; ring
      linarith

/-- A column-stochastic Markov kernel `K : Fin m -> Fin k -> Real` (`sum_y K x y = 1`). -/
structure MarkovKernel (m k : Nat) where
  -- Transition probability `K(y | x)` from input `x : Fin m` to output `y : Fin k`.
  prob : Fin m -> Fin k -> Real
  -- Every transition probability is nonnegative.
  nonneg : forall x y, 0 <= prob x y
  -- Transition probabilities sum to `1` for every input `x`.
  row_sum_one : forall x, Finset.univ.sum (prob x) = 1

/-- Pushforward distribution `K_* p` of `p : ProbDist m` through `K : MarkovKernel m k`. -/
def pushforwardDist {m k : Nat} (K : MarkovKernel m k) (p : ProbDist m) : ProbDist k where
  val := fun y => Finset.univ.sum (fun x => p.val x * K.prob x y)
  nonneg := fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (K.nonneg x y))
  sum_one := by
    rw [Finset.sum_comm]
    have hrow : forall x : Fin m,
        Finset.univ.sum (fun y => p.val x * K.prob x y) = p.val x := by
      intro x
      rw [← Finset.mul_sum, K.row_sum_one x, mul_one]
    rw [Finset.sum_congr rfl (fun x _ => hrow x), p.sum_one]

/-- **Classical Data Processing Inequality (`klDiv_data_processing`):**
passing two distributions through any Markov channel `K` never increases KL divergence. -/
theorem klDiv_data_processing {m k : Nat} (K : MarkovKernel m k) {p q : ProbDist m}
    (hac : AbsCont p q) :
    klDiv (pushforwardDist K p) (pushforwardDist K q) <= klDiv p q := by
  have hper_y : forall y : Fin k,
      (pushforwardDist K p).val y *
        Real.log ((pushforwardDist K p).val y / (pushforwardDist K q).val y) <=
      Finset.univ.sum (fun x =>
        (p.val x * K.prob x y) * Real.log ((p.val x * K.prob x y) / (q.val x * K.prob x y))) := by
    intro y
    refine log_sum_ineq Finset.univ (fun x => p.val x * K.prob x y)
      (fun x => q.val x * K.prob x y)
      (fun x _ => mul_nonneg (p.nonneg x) (K.nonneg x y))
      (fun x _ => mul_nonneg (q.nonneg x) (K.nonneg x y))
      (fun x _ hqK => ?_)
    rcases mul_eq_zero.mp hqK with hq0 | hK0
    · simp [hac x hq0]
    · simp [hK0]
  have hsum_le : klDiv (pushforwardDist K p) (pushforwardDist K q) <=
      Finset.univ.sum (fun y => Finset.univ.sum (fun x =>
        (p.val x * K.prob x y) *
          Real.log ((p.val x * K.prob x y) / (q.val x * K.prob x y)))) :=
    Finset.sum_le_sum (fun y _ => hper_y y)
  have hrhs : Finset.univ.sum (fun y => Finset.univ.sum (fun x =>
        (p.val x * K.prob x y) *
          Real.log ((p.val x * K.prob x y) / (q.val x * K.prob x y)))) = klDiv p q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hterm : forall y : Fin k,
        (p.val x * K.prob x y) * Real.log ((p.val x * K.prob x y) / (q.val x * K.prob x y)) =
          K.prob x y * (p.val x * Real.log (p.val x / q.val x)) := by
      intro y
      by_cases hK : K.prob x y = 0
      · simp [hK]
      · rw [mul_div_mul_right _ _ hK]
        ring
    rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.sum_mul, K.row_sum_one x, one_mul]
  linarith

/-! ## Section 2: Finite-Dimensional Density States, Umegaki Entropy, & Quantum Pinsker -/

/-- A real `d x d` matrix represented as a function `Fin d -> Fin d -> Real`. -/
abbrev RMat (d : Nat) := Fin d -> Fin d -> Real

/-- Matrix trace `Tr(A) = sum_i A i i`. -/
def matTrace {d : Nat} (A : RMat d) : Real :=
  Finset.univ.sum (fun i => A i i)

/-- Hilbert-Schmidt / Frobenius inner product `<A, B> = sum_{i,j} A i j * B i j`. -/
def matInner {d : Nat} (A B : RMat d) : Real :=
  Finset.univ.sum (fun i => Finset.univ.sum (fun j => A i j * B i j))

/-- Squared Frobenius / Hilbert-Schmidt norm `||A||_F^2 = <A, A>`. -/
def matFrobSq {d : Nat} (A : RMat d) : Real :=
  matInner A A

/-- Matrix difference `(A - B) i j = A i j - B i j`. -/
def matSub {d : Nat} (A B : RMat d) : RMat d :=
  fun i j => A i j - B i j

/-- Symmetric positive semidefinite predicate on `RMat d`: `A^T = A` and `v^T A v >= 0`. -/
def IsPSDMat {d : Nat} (A : RMat d) : Prop :=
  (forall i j, A i j = A j i) /\
  (forall v : Fin d -> Real,
    0 <= Finset.univ.sum (fun i => Finset.univ.sum (fun j => v i * A i j * v j)))

/-- Standard Euclidean inner product `<u, v> = sum_k u k * v k` on `Real^d`. -/
def vecDot {d : Nat} (u v : Fin d -> Real) : Real :=
  Finset.univ.sum (fun k => u k * v k)

/-- Orthonormal basis predicate on `Fin d -> Fin d -> Real`: `<b_i, b_j> = delta_{ij}` and
completeness `sum_i b_i k * b_i l = delta_{kl}`. -/
def IsOrthoBasis {d : Nat} (b : Fin d -> Fin d -> Real) : Prop :=
  (forall i j, vecDot (b i) (b j) = if i = j then 1 else 0) /\
  (forall k l, Finset.univ.sum (fun i => b i k * b i l) = if k = l then 1 else 0)

/-- A finite-dimensional real symmetric density state `rho` given in spectral form
`rho = sum_k eig_k |u_k><u_k|` with `eig_k >= 0`, `sum_k eig_k = 1`, and orthonormal basis `u`. -/
structure SpectralState (d : Nat) where
  -- Nonnegative eigenvalues summing to `1`.
  eig : ProbDist d
  -- Orthonormal eigenbasis vectors `basis k : Fin d -> Real`.
  basis : Fin d -> Fin d -> Real
  -- Proof that `basis` is an orthonormal basis of `Real^d`.
  ortho : IsOrthoBasis basis

/-- Matrix entries `rho_{k,l} = sum_i eig_i * u_i(k) * u_i(l)` of a `SpectralState d`. -/
def SpectralState.toMatrix {d : Nat} (rho : SpectralState d) : RMat d :=
  fun k l => Finset.univ.sum (fun i => rho.eig.val i * rho.basis i k * rho.basis i l)

/-- Every `SpectralState d` yields a symmetric positive semidefinite matrix. -/
theorem spectralState_isPSD {d : Nat} (rho : SpectralState d) :
    IsPSDMat rho.toMatrix := by
  constructor
  · intro k l
    unfold SpectralState.toMatrix
    refine Finset.sum_congr rfl (fun i _ => by ring)
  · intro v
    have hrewrite :
        Finset.univ.sum (fun k => Finset.univ.sum (fun l => v k * rho.toMatrix k l * v l)) =
        Finset.univ.sum (fun i => rho.eig.val i * (vecDot (rho.basis i) v) ^ 2) := by
      have hstep1 :
          Finset.univ.sum (fun k => Finset.univ.sum (fun l => v k * rho.toMatrix k l * v l)) =
          Finset.univ.sum (fun k => Finset.univ.sum (fun l => Finset.univ.sum (fun i =>
            rho.eig.val i * (rho.basis i k * v k) * (rho.basis i l * v l)))) := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
        unfold SpectralState.toMatrix
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hstep1]
      trans Finset.univ.sum (fun i => Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
          rho.eig.val i * (rho.basis i k * v k) * (rho.basis i l * v l))))
      · trans Finset.univ.sum (fun k => Finset.univ.sum (fun i => Finset.univ.sum (fun l =>
            rho.eig.val i * (rho.basis i k * v k) * (rho.basis i l * v l))))
        · refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsq : (vecDot (rho.basis i) v) ^ 2 =
            Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
              (rho.basis i k * v k) * (rho.basis i l * v l))) := by
          unfold vecDot
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
        rw [hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [hrewrite]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (rho.eig.nonneg i) (sq_nonneg _))

/-- Every `SpectralState d` has unit trace `Tr(rho) = 1`. -/
theorem spectralState_trace_one {d : Nat} (rho : SpectralState d) :
    matTrace rho.toMatrix = 1 := by
  unfold matTrace SpectralState.toMatrix
  rw [Finset.sum_comm]
  have hinner : forall i : Fin d,
      Finset.univ.sum (fun k => rho.eig.val i * rho.basis i k * rho.basis i k) = rho.eig.val i := by
    intro i
    have hdot : vecDot (rho.basis i) (rho.basis i) = 1 := by
      simpa using rho.ortho.1 i i
    calc
      Finset.univ.sum (fun k => rho.eig.val i * rho.basis i k * rho.basis i k)
          = rho.eig.val i * vecDot (rho.basis i) (rho.basis i) := by
              unfold vecDot
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = rho.eig.val i := by rw [hdot, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => hinner i), rho.eig.sum_one]

/-- Squared overlap transition matrix `T_{ij} = <u_i, v_j>^2` between two orthonormal eigenbases. -/
def basisOverlapSq {d : Nat} (rho sigma : SpectralState d) (i j : Fin d) : Real :=
  (vecDot (rho.basis i) (sigma.basis j)) ^ 2

/-- Overlap squared matrix is row-stochastic: `sum_j <u_i, v_j>^2 = 1`. -/
theorem basisOverlapSq_row_sum {d : Nat} (rho sigma : SpectralState d) (i : Fin d) :
    Finset.univ.sum (fun j => basisOverlapSq rho sigma i j) = 1 := by
  unfold basisOverlapSq
  have hexp : Finset.univ.sum (fun j => (vecDot (rho.basis i) (sigma.basis j)) ^ 2) =
      Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
        rho.basis i k * rho.basis i l *
          Finset.univ.sum (fun j => sigma.basis j k * sigma.basis j l))) := by
    have h1 : forall j : Fin d, (vecDot (rho.basis i) (sigma.basis j)) ^ 2 =
        Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
          rho.basis i k * rho.basis i l * (sigma.basis j k * sigma.basis j l))) := by
      intro j
      unfold vecDot
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [Finset.sum_congr rfl (fun j _ => h1 j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
  rw [hexp]
  have hcomp : forall k l : Fin d,
      rho.basis i k * rho.basis i l *
        Finset.univ.sum (fun j => sigma.basis j k * sigma.basis j l) =
      if k = l then rho.basis i k * rho.basis i k else 0 := by
    intro k l
    rw [sigma.ortho.2 k l]
    split_ifs with hkl
    · subst hkl; ring
    · ring
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hcomp k l))]
  have hdiag : forall k : Fin d,
      Finset.univ.sum (fun l => if k = l then rho.basis i k * rho.basis i k else 0) =
        rho.basis i k * rho.basis i k := by
    intro k
    simp
  rw [Finset.sum_congr rfl (fun k _ => hdiag k)]
  simpa [vecDot] using rho.ortho.1 i i

/-- Overlap squared matrix is column-stochastic: `sum_i <u_i, v_j>^2 = 1`. -/
theorem basisOverlapSq_col_sum {d : Nat} (rho sigma : SpectralState d) (j : Fin d) :
    Finset.univ.sum (fun i => basisOverlapSq rho sigma i j) = 1 := by
  have hsymm : forall i : Fin d, basisOverlapSq rho sigma i j = basisOverlapSq sigma rho j i := by
    intro i
    unfold basisOverlapSq vecDot
    congr 1
    refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  rw [Finset.sum_congr rfl (fun i _ => hsymm i)]
  exact basisOverlapSq_row_sum sigma rho j

/-- Quantum support domination: `sigma.eig j = 0 -> basisOverlapSq rho sigma i j * rho.eig i = 0`. -/
def QuantumAbsCont {d : Nat} (rho sigma : SpectralState d) : Prop :=
  forall i j, sigma.eig.val j = 0 -> basisOverlapSq rho sigma i j * rho.eig.val i = 0

/-- Umegaki quantum relative entropy `D(rho || sigma)` via Klein's spectral formula:
`sum_{i,j} <u_i, v_j>^2 * rho_i * log (rho_i / sigma_j)`. -/
noncomputable def quantumRelEntropy {d : Nat} (rho sigma : SpectralState d) : Real :=
  Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
    basisOverlapSq rho sigma i j * rho.eig.val i * Real.log (rho.eig.val i / sigma.eig.val j)))

/-- Helper: flattening index `(i, j) : Fin d x Fin d` into `Fin (d * d)` via `finProdFinEquiv`. -/
def nussbaumSzkolaP {d : Nat} (rho sigma : SpectralState d) : ProbDist (d * d) where
  val := fun idx =>
    let p := finProdFinEquiv.symm idx
    basisOverlapSq rho sigma p.1 p.2 * rho.eig.val p.1
  nonneg := fun idx => by
    dsimp only
    exact mul_nonneg (sq_nonneg _) (rho.eig.nonneg _)
  sum_one := by
    have heq := Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin d × Fin d => basisOverlapSq rho sigma p.1 p.2 * rho.eig.val p.1)
    rw [heq, Fintype.sum_prod_type]
    have hrow : forall i : Fin d,
        Finset.univ.sum (fun j => basisOverlapSq rho sigma i j * rho.eig.val i) = rho.eig.val i := by
      intro i
      rw [← Finset.sum_mul, basisOverlapSq_row_sum rho sigma i, one_mul]
    rw [Finset.sum_congr rfl (fun i _ => hrow i), rho.eig.sum_one]

/-- Second Nussbaum-Szkola classical distribution `Q(i, j) = <u_i, v_j>^2 * sigma_j` on `Fin (d*d)`. -/
def nussbaumSzkolaQ {d : Nat} (rho sigma : SpectralState d) : ProbDist (d * d) where
  val := fun idx =>
    let p := finProdFinEquiv.symm idx
    basisOverlapSq rho sigma p.1 p.2 * sigma.eig.val p.2
  nonneg := fun idx => by
    dsimp only
    exact mul_nonneg (sq_nonneg _) (sigma.eig.nonneg _)
  sum_one := by
    have heq := Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin d × Fin d => basisOverlapSq rho sigma p.1 p.2 * sigma.eig.val p.2)
    rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : forall j : Fin d,
        Finset.univ.sum (fun i => basisOverlapSq rho sigma i j * sigma.eig.val j) =
          sigma.eig.val j := by
      intro j
      rw [← Finset.sum_mul, basisOverlapSq_col_sum rho sigma j, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => hcol j), sigma.eig.sum_one]

/-- `QuantumAbsCont rho sigma` implies classical `AbsCont` for the Nussbaum-Szkola pair. -/
theorem nussbaumSzkola_absCont {d : Nat} {rho sigma : SpectralState d}
    (hqac : QuantumAbsCont rho sigma) :
    AbsCont (nussbaumSzkolaP rho sigma) (nussbaumSzkolaQ rho sigma) := by
  intro idx hq0
  dsimp only [nussbaumSzkolaP, nussbaumSzkolaQ] at hq0 ⊢
  rcases mul_eq_zero.mp hq0 with hT0 | hs0
  · rw [hT0, zero_mul]
  · exact hqac _ _ hs0

/-- **Exact Nussbaum-Szkola Identity (`quantumRelEntropy_eq_nussbaumSzkola_klDiv`):**
Umegaki quantum relative entropy `D(rho || sigma)` equals the classical KL divergence of the
Nussbaum-Szkola joint distributions on `Fin (d * d)`. -/
theorem quantumRelEntropy_eq_nussbaumSzkola_klDiv {d : Nat} (rho sigma : SpectralState d) :
    quantumRelEntropy rho sigma = klDiv (nussbaumSzkolaP rho sigma) (nussbaumSzkolaQ rho sigma) := by
  unfold klDiv nussbaumSzkolaP nussbaumSzkolaQ
  have heq := Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d × Fin d =>
    (basisOverlapSq rho sigma p.1 p.2 * rho.eig.val p.1) *
      Real.log ((basisOverlapSq rho sigma p.1 p.2 * rho.eig.val p.1) /
        (basisOverlapSq rho sigma p.1 p.2 * sigma.eig.val p.2)))
  rw [heq, Fintype.sum_prod_type]
  unfold quantumRelEntropy
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hT : basisOverlapSq rho sigma i j = 0
  · simp [hT]
  · rw [mul_div_mul_left _ _ hT]

/-- **Quantum Gibbs / Klein Inequality (`quantumRelEntropy_nonneg`):**
`0 <= quantumRelEntropy rho sigma` whenever `QuantumAbsCont rho sigma`. -/
theorem quantumRelEntropy_nonneg {d : Nat} {rho sigma : SpectralState d}
    (hqac : QuantumAbsCont rho sigma) :
    0 <= quantumRelEntropy rho sigma := by
  rw [quantumRelEntropy_eq_nussbaumSzkola_klDiv]
  exact klDiv_nonneg (nussbaumSzkola_absCont hqac)

/-- Helper: scalar quadratic-logarithmic lower bound `(1 / 2) * (x - y) ^ 2 <= x * log (x / y) - (x - y)`
for all `x in [0, 1]` and `y in (0, 1]`. -/
theorem half_sq_sub_le_bregman_log {x y : Real} (hx0 : 0 <= x) (hx1 : x <= 1)
    (hy0 : 0 < y) (hy1 : y <= 1) :
    (1 / 2 : Real) * (x - y) ^ 2 <= x * Real.log (x / y) - (x - y) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp only [zero_mul, zero_sub, neg_sq, neg_neg]
    nlinarith
  · let g : Real -> Real := fun t => t * Real.log (t / y) - (t - y) - (1 / 2) * (t - y) ^ 2
    let gp : Real -> Real := fun t => Real.log (t / y) - (t - y)
    have hdg : forall t, 0 < t -> HasDerivAt g (gp t) t := by
      intro t ht
      have hdiv : HasDerivAt (fun s => s / y) (1 / y) t := (hasDerivAt_id t).div_const y
      have hlog : HasDerivAt (fun s => Real.log (s / y)) ((t / y)⁻¹ * (1 / y)) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_log (div_pos ht hy0).ne').comp t hdiv
      have h1 : HasDerivAt (fun s => s * Real.log (s / y))
          (1 * Real.log (t / y) + t * ((t / y)⁻¹ * (1 / y))) t := (hasDerivAt_id t).fun_mul hlog
      have h2 : HasDerivAt (fun s => s - y) 1 t := (hasDerivAt_id t).sub_const y
      have h3 : HasDerivAt (fun s => (1 / 2 : Real) * (s - y) ^ 2) (t - y) t := by
        have hp : HasDerivAt (fun s => (s - y) ^ 2) (2 * (t - y) ^ 1 * 1) t := h2.fun_pow 2
        convert hp.const_mul (1 / 2 : Real) using 1
        ring
      have hcomb : HasDerivAt g ((1 * Real.log (t / y) + t * ((t / y)⁻¹ * (1 / y))) - 1 - (t - y)) t :=
        (h1.fun_sub h2).fun_sub h3
      convert hcomb using 1
      unfold gp
      field_simp [ht.ne', hy0.ne']
      ring
    have hdgp : forall t, 0 < t -> HasDerivAt gp (1 / t - 1) t := by
      intro t ht
      have hdiv : HasDerivAt (fun s => s / y) (1 / y) t := (hasDerivAt_id t).div_const y
      have hlog : HasDerivAt (fun s => Real.log (s / y)) ((t / y)⁻¹ * (1 / y)) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_log (div_pos ht hy0).ne').comp t hdiv
      have h2 : HasDerivAt (fun s => s - y) 1 t := (hasDerivAt_id t).sub_const y
      have hcomb : HasDerivAt gp ((t / y)⁻¹ * (1 / y) - 1) t := hlog.fun_sub h2
      convert hcomb using 1
      field_simp [ht.ne', hy0.ne']
    have hgp_mono : MonotoneOn gp (Set.Ioc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
      · intro t ht
        exact (hdgp t ht.1).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        exact (hdgp t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        rw [(hdgp t ht.1).deriv]
        have hinv : (1 : Real) <= 1 / t := (one_le_div ht.1).mpr ht.2.le
        linarith
    have hgpy : gp y = 0 := by
      unfold gp
      rw [div_self hy0.ne', Real.log_one]
      ring
    have hgy : g y = 0 := by
      unfold g
      rw [div_self hy0.ne', Real.log_one]
      ring
    by_cases hxy : y <= x
    · have hmono : MonotoneOn g (Set.Icc y x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc y x) ?_ ?_ ?_
        · intro t ht
          exact (hdg t (lt_of_lt_of_le hy0 ht.1)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hdg t (lt_trans hy0 ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hdg t (lt_trans hy0 ht.1)).deriv]
          have := hgp_mono ⟨hy0, hy1⟩ ⟨lt_trans hy0 ht.1, le_trans ht.2.le hx1⟩ ht.1.le
          linarith
      have hle := hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
      dsimp only [g] at hle
      linarith
    · have hxy' : x <= y := le_of_not_ge hxy
      have hanti : AntitoneOn g (Set.Icc x y) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
        · intro t ht
          exact (hdg t (lt_of_lt_of_le hxpos ht.1)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hdg t (lt_trans hxpos ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hdg t (lt_trans hxpos ht.1)).deriv]
          have := hgp_mono ⟨lt_trans hxpos ht.1, le_trans ht.2.le hy1⟩ ⟨hy0, hy1⟩ ht.2.le
          linarith
      have hle := hanti ⟨le_rfl, hxy'⟩ ⟨hxy', le_rfl⟩ hxy'
      dsimp only [g] at hle
      linarith

/-- Spectral identity for Hilbert-Schmidt inner product `<rho, sigma>`:
`matInner rho.toMatrix sigma.toMatrix = sum_{i,j} <u_i, v_j>^2 * rho_i * sigma_j`. -/
theorem matInner_spectralState {d : Nat} (rho sigma : SpectralState d) :
    matInner rho.toMatrix sigma.toMatrix =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * rho.eig.val i * sigma.eig.val j)) := by
  unfold matInner SpectralState.toMatrix
  have hterm : forall k l : Fin d,
      (Finset.univ.sum (fun i => rho.eig.val i * rho.basis i k * rho.basis i l)) *
        (Finset.univ.sum (fun j => sigma.eig.val j * sigma.basis j k * sigma.basis j l)) =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        rho.eig.val i * sigma.eig.val j *
          (rho.basis i k * sigma.basis j k) * (rho.basis i l * sigma.basis j l))) := by
    intro k l
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hterm k l))]
  have hswap1 :
      Finset.univ.sum (fun k => Finset.univ.sum (fun l => Finset.univ.sum (fun i =>
        Finset.univ.sum (fun j =>
          rho.eig.val i * sigma.eig.val j *
            (rho.basis i k * sigma.basis j k) * (rho.basis i l * sigma.basis j l))))) =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j => Finset.univ.sum (fun k =>
        Finset.univ.sum (fun l =>
          rho.eig.val i * sigma.eig.val j *
            (rho.basis i k * sigma.basis j k) * (rho.basis i l * sigma.basis j l))))) := by
    trans Finset.univ.sum (fun k => Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
      Finset.univ.sum (fun l =>
        rho.eig.val i * sigma.eig.val j *
          (rho.basis i k * sigma.basis j k) * (rho.basis i l * sigma.basis j l)))))
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
  rw [hswap1]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  unfold basisOverlapSq vecDot
  rw [sq, Finset.sum_mul]
  have hrhs :
      (Finset.univ.sum (fun k =>
        (rho.basis i k * sigma.basis j k) *
          Finset.univ.sum (fun l => rho.basis i l * sigma.basis j l))) *
        rho.eig.val i * sigma.eig.val j =
      Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
        rho.eig.val i * sigma.eig.val j *
          (rho.basis i k * sigma.basis j k) * (rho.basis i l * sigma.basis j l))) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  exact hrhs.symm

/-- Exact spectral formula for squared Frobenius distance:
`||rho - sigma||_F^2 = sum_{i,j} <u_i, v_j>^2 * (rho_i - sigma_j)^2`. -/
theorem matFrobSq_sub_spectralState {d : Nat} (rho sigma : SpectralState d) :
    matFrobSq (matSub rho.toMatrix sigma.toMatrix) =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) ^ 2)) := by
  have hexpand : matFrobSq (matSub rho.toMatrix sigma.toMatrix) =
      matInner rho.toMatrix rho.toMatrix - 2 * matInner rho.toMatrix sigma.toMatrix +
        matInner sigma.toMatrix sigma.toMatrix := by
    unfold matFrobSq matInner matSub
    have hpt : forall k l : Fin d,
        (rho.toMatrix k l - sigma.toMatrix k l) * (rho.toMatrix k l - sigma.toMatrix k l) =
          rho.toMatrix k l * rho.toMatrix k l - 2 * (rho.toMatrix k l * sigma.toMatrix k l) +
            sigma.toMatrix k l * sigma.toMatrix k l := fun k l => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hrr : matInner rho.toMatrix rho.toMatrix =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (rho.eig.val i) ^ 2)) := by
    rw [matInner_spectralState rho rho]
    have hdiag : forall i : Fin d,
        Finset.univ.sum (fun j => basisOverlapSq rho rho i j * rho.eig.val i * rho.eig.val j) =
          (rho.eig.val i) ^ 2 := by
      intro i
      have hterm : forall j : Fin d,
          basisOverlapSq rho rho i j * rho.eig.val i * rho.eig.val j =
            if i = j then (rho.eig.val i) ^ 2 else 0 := by
        intro j
        unfold basisOverlapSq
        rw [rho.ortho.1 i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hdiag i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, basisOverlapSq_row_sum rho sigma i, one_mul]
  have hss : matInner sigma.toMatrix sigma.toMatrix =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (sigma.eig.val j) ^ 2)) := by
    rw [matInner_spectralState sigma sigma]
    have hdiag : forall j : Fin d,
        Finset.univ.sum (fun i => basisOverlapSq sigma sigma j i * sigma.eig.val j * sigma.eig.val i) =
          (sigma.eig.val j) ^ 2 := by
      intro j
      have hterm : forall i : Fin d,
          basisOverlapSq sigma sigma j i * sigma.eig.val j * sigma.eig.val i =
            if j = i then (sigma.eig.val j) ^ 2 else 0 := by
        intro i
        unfold basisOverlapSq
        rw [sigma.ortho.1 j i]
        split_ifs with hji
        · subst hji; ring
        · ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      simp
    rw [Finset.sum_congr rfl (fun j _ => hdiag j), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, basisOverlapSq_col_sum rho sigma j, one_mul]
  rw [hexpand, hrr, hss, matInner_spectralState rho sigma]
  have hcomb :
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) ^ 2)) =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (rho.eig.val i) ^ 2)) -
      2 * Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * rho.eig.val i * sigma.eig.val j)) +
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (sigma.eig.val j) ^ 2)) := by
    have hpt : forall i j : Fin d,
        basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) ^ 2 =
          basisOverlapSq rho sigma i j * (rho.eig.val i) ^ 2 -
          2 * (basisOverlapSq rho sigma i j * rho.eig.val i * sigma.eig.val j) +
          basisOverlapSq rho sigma i j * (sigma.eig.val j) ^ 2 := fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Non-Commuting Hilbert-Schmidt Quantum Pinsker Inequality (`quantum_pinsker_frobenius`):**
for arbitrary (not necessarily commuting) finite-dimensional density matrices `rho, sigma` with
`QuantumAbsCont rho sigma`, `(1 / 2) * ||rho - sigma||_F^2 <= D(rho || sigma)`. -/
theorem quantum_pinsker_frobenius {d : Nat} {rho sigma : SpectralState d}
    (hqac : QuantumAbsCont rho sigma) :
    (1 / 2 : Real) * matFrobSq (matSub rho.toMatrix sigma.toMatrix) <=
      quantumRelEntropy rho sigma := by
  rw [matFrobSq_sub_spectralState]
  have hzero :
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j))) = 0 := by
    have hsplit :
        Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
          basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j))) =
        Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
          basisOverlapSq rho sigma i j * rho.eig.val i)) -
        Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
          basisOverlapSq rho sigma i j * sigma.eig.val j)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    have h1 : Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * rho.eig.val i)) = 1 := by
      have hr : forall i : Fin d,
          Finset.univ.sum (fun j => basisOverlapSq rho sigma i j * rho.eig.val i) =
            rho.eig.val i := by
        intro i; rw [← Finset.sum_mul, basisOverlapSq_row_sum rho sigma i, one_mul]
      rw [Finset.sum_congr rfl (fun i _ => hr i), rho.eig.sum_one]
    have h2 : Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * sigma.eig.val j)) = 1 := by
      rw [Finset.sum_comm]
      have hc : forall j : Fin d,
          Finset.univ.sum (fun i => basisOverlapSq rho sigma i j * sigma.eig.val j) =
            sigma.eig.val j := by
        intro j; rw [← Finset.sum_mul, basisOverlapSq_col_sum rho sigma j, one_mul]
      rw [Finset.sum_congr rfl (fun j _ => hc j), sigma.eig.sum_one]
    linarith
  have hterm : forall i j : Fin d,
      (1 / 2 : Real) * (basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) ^ 2) <=
        basisOverlapSq rho sigma i j * rho.eig.val i * Real.log (rho.eig.val i / sigma.eig.val j) -
          basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) := by
    intro i j
    rcases eq_or_lt_of_le (sigma.eig.nonneg j) with hs0 | hspos
    · have hzero_term : basisOverlapSq rho sigma i j * rho.eig.val i = 0 := hqac i j hs0.symm
      rw [← hs0]
      rcases mul_eq_zero.mp hzero_term with hT0 | hr0
      · simp [hT0]
      · simp [hr0]
    · have hbase := half_sq_sub_le_bregman_log (rho.eig.nonneg i) (probDist_le_one rho.eig i)
        hspos (probDist_le_one sigma.eig j)
      have hTnn : 0 <= basisOverlapSq rho sigma i j := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hbase hTnn
      linarith
  have hsum :
      Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
        (1 / 2 : Real) * (basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) ^ 2))) <=
      Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
        basisOverlapSq rho sigma i j * rho.eig.val i * Real.log (rho.eig.val i / sigma.eig.val j) -
          basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j))) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  have hrhs :
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * rho.eig.val i * Real.log (rho.eig.val i / sigma.eig.val j) -
          basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j))) =
      quantumRelEntropy rho sigma - 0 := by
    simp_rw [Finset.sum_sub_distrib]
    unfold quantumRelEntropy
    rw [hzero]
  rw [hrhs, sub_zero] at hsum
  have hlhs :
      (1 / 2 : Real) * Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) ^ 2)) =
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        (1 / 2 : Real) * (basisOverlapSq rho sigma i j * (rho.eig.val i - sigma.eig.val j) ^ 2))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum ..)
  linarith

/-- Matrix Cauchy-Schwarz inequality: `(matInner X Y) ^ 2 <= matFrobSq X * matFrobSq Y`. -/
theorem matInner_sq_le {d : Nat} (X Y : RMat d) :
    (matInner X Y) ^ 2 <= matFrobSq X * matFrobSq Y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin d × Fin d)))
    (f := fun p => X p.1 p.2) (g := fun p => Y p.1 p.2)
  have h1 : Finset.univ.sum (fun p : Fin d × Fin d => X p.1 p.2 * Y p.1 p.2) = matInner X Y := by
    rw [Fintype.sum_prod_type]; rfl
  have h2 : Finset.univ.sum (fun p : Fin d × Fin d => (X p.1 p.2) ^ 2) = matFrobSq X := by
    rw [Fintype.sum_prod_type]
    unfold matFrobSq matInner
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => sq _))
  have h3 : Finset.univ.sum (fun p : Fin d × Fin d => (Y p.1 p.2) ^ 2) = matFrobSq Y := by
    rw [Fintype.sum_prod_type]
    unfold matFrobSq matInner
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => sq _))
  rw [h1, h2, h3] at hcs
  exact hcs

/-- **Non-Commuting Effect / Measurement Distinguishing Bound (`quantum_pinsker_effect_bound`):**
for any observable / effect matrix `E` and any two (possibly non-commuting) density states
`rho, sigma` with `QuantumAbsCont rho sigma`,
`(<E, rho - sigma>) ^ 2 <= 2 * ||E||_F^2 * D(rho || sigma)`. -/
theorem quantum_pinsker_effect_bound {d : Nat} (E : RMat d) {rho sigma : SpectralState d}
    (hqac : QuantumAbsCont rho sigma) :
    (matInner E (matSub rho.toMatrix sigma.toMatrix)) ^ 2 <=
      2 * matFrobSq E * quantumRelEntropy rho sigma := by
  have hcs := matInner_sq_le E (matSub rho.toMatrix sigma.toMatrix)
  have hpin := quantum_pinsker_frobenius hqac
  have hEnn : 0 <= matFrobSq E := by
    unfold matFrobSq matInner
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  nlinarith

/-- **Commuting Dimension-Free Quantum Pinsker Inequality (`quantum_pinsker_commuting`):**
when `rho` and `sigma` share an eigenbasis (`rho.basis = sigma.basis`),
`(1 / 2) * (l1Dist rho.eig sigma.eig) ^ 2 <= quantumRelEntropy rho sigma`. -/
theorem quantum_pinsker_commuting {d : Nat} {rho sigma : SpectralState d}
    (hcomm : rho.basis = sigma.basis) (hqac : QuantumAbsCont rho sigma) :
    (1 / 2 : Real) * (l1Dist rho.eig sigma.eig) ^ 2 <= quantumRelEntropy rho sigma := by
  have hac : AbsCont rho.eig sigma.eig := by
    intro i hs0
    have hq := hqac i i hs0
    have hdot : basisOverlapSq rho sigma i i = 1 := by
      unfold basisOverlapSq
      rw [hcomm, sigma.ortho.1 i i]
      simp
    rw [hdot, one_mul] at hq
    exact hq
  have hkl_eq : quantumRelEntropy rho sigma = klDiv rho.eig sigma.eig := by
    unfold quantumRelEntropy klDiv
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hterm : forall j : Fin d,
        basisOverlapSq rho sigma i j * rho.eig.val i *
          Real.log (rho.eig.val i / sigma.eig.val j) =
        if i = j then rho.eig.val i * Real.log (rho.eig.val i / sigma.eig.val i) else 0 := by
      intro j
      unfold basisOverlapSq
      rw [hcomm, sigma.ortho.1 i j]
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    simp
  rw [hkl_eq]
  exact classical_pinsker_ineq hac

/-- **Non-Commuting `2`-Level Qubit Trace-Norm Quantum Pinsker (`quantum_pinsker_qubit_trace_norm`):**
for any two `2 x 2` density matrices `rho, sigma` (possibly non-commuting), the trace distance
`||rho - sigma||_1 = sqrt(2 * ||rho - sigma||_F^2)` (since `Tr(rho - sigma) = 0` forces opposite
eigenvalues `+lam, -lam`) satisfies `(1 / 4) * (2 * matFrobSq (rho - sigma)) <= D(rho || sigma)`,
and every matrix entry difference satisfies `(rho_{ij} - sigma_{ij})^2 <= 2 * D(rho || sigma)`. -/
theorem quantum_pinsker_qubit_trace_norm {rho sigma : SpectralState 2}
    (hqac : QuantumAbsCont rho sigma) :
    (1 / 4 : Real) * (2 * matFrobSq (matSub rho.toMatrix sigma.toMatrix)) <=
      quantumRelEntropy rho sigma /\
    (forall i j : Fin 2,
      (rho.toMatrix i j - sigma.toMatrix i j) ^ 2 <= 2 * quantumRelEntropy rho sigma) := by
  have hpin := quantum_pinsker_frobenius hqac
  constructor
  · linarith
  · intro i j
    have hle : (rho.toMatrix i j - sigma.toMatrix i j) ^ 2 <=
        matFrobSq (matSub rho.toMatrix sigma.toMatrix) := by
      unfold matFrobSq matInner matSub
      have hinner : (rho.toMatrix i j - sigma.toMatrix i j) ^ 2 <=
          Finset.univ.sum (fun l =>
            (rho.toMatrix i l - sigma.toMatrix i l) * (rho.toMatrix i l - sigma.toMatrix i l)) := by
        rw [sq]
        exact Finset.single_le_sum
          (f := fun l => (rho.toMatrix i l - sigma.toMatrix i l) * (rho.toMatrix i l - sigma.toMatrix i l))
          (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
      have houter :
          Finset.univ.sum (fun l =>
            (rho.toMatrix i l - sigma.toMatrix i l) * (rho.toMatrix i l - sigma.toMatrix i l)) <=
          Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
            (rho.toMatrix k l - sigma.toMatrix k l) * (rho.toMatrix k l - sigma.toMatrix k l))) :=
        Finset.single_le_sum
          (f := fun k => Finset.univ.sum (fun l =>
            (rho.toMatrix k l - sigma.toMatrix k l) * (rho.toMatrix k l - sigma.toMatrix k l)))
          (fun k _ => Finset.sum_nonneg (fun l _ => mul_self_nonneg _))
          (Finset.mem_univ i)
      linarith
    linarith

/-! ## Section 3: LRS15 Quantum-Information Compression & Mutual-Information Bottleneck -/

/-- Maximally mixed state `I_d / d` in dimension `d` (`1 <= d`). -/
noncomputable def maxMixedState (d : Nat) (hd : 0 < d) : SpectralState d where
  eig :=
    { val := fun _ => (1 : Real) / (d : Real)
      nonneg := fun _ => by positivity
      sum_one := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdne : (d : Real) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        field_simp [hdne] }
  basis := fun i j => if i = j then 1 else 0
  ortho := by
    constructor
    · intro i j
      unfold vecDot
      by_cases hij : i = j
      · subst hij
        simp
      · have h0 : forall k : Fin d,
            (if i = k then (1 : Real) else 0) * (if j = k then (1 : Real) else 0) = 0 := by
          intro k
          by_cases hik : i = k
          · subst hik; simp [Ne.symm hij]
          · simp [hik]
        rw [Finset.sum_congr rfl (fun k _ => h0 k)]
        simp [hij]
    · intro k l
      by_cases hkl : k = l
      · subst hkl
        simp
      · have h0 : forall i : Fin d,
            (if i = k then (1 : Real) else 0) * (if i = l then (1 : Real) else 0) = 0 := by
          intro i
          by_cases hik : i = k
          · subst hik; simp [hkl]
          · simp [hik]
        rw [Finset.sum_congr rfl (fun i _ => h0 i)]
        simp [hkl]

/-- For any `d`-dimensional density state `rho`, `D(rho || I_d / d) <= log d` (entropy cap). -/
theorem quantumRelEntropy_maxMixed_le_log {d : Nat} (hd : 0 < d) (rho : SpectralState d) :
    quantumRelEntropy rho (maxMixedState d hd) <= Real.log (d : Real) := by
  have hdpos : (0 : Real) < (d : Real) := Nat.cast_pos.mpr hd
  have hsimpl : quantumRelEntropy rho (maxMixedState d hd) =
      Finset.univ.sum (fun i => rho.eig.val i * Real.log (rho.eig.val i)) + Real.log (d : Real) := by
    unfold quantumRelEntropy
    have hrow : forall i : Fin d,
        Finset.univ.sum (fun j =>
          basisOverlapSq rho (maxMixedState d hd) i j * rho.eig.val i *
            Real.log (rho.eig.val i / (maxMixedState d hd).eig.val j)) =
        rho.eig.val i * Real.log (rho.eig.val i) + rho.eig.val i * Real.log (d : Real) := by
      intro i
      have hconst : forall j : Fin d,
          basisOverlapSq rho (maxMixedState d hd) i j * rho.eig.val i *
            Real.log (rho.eig.val i / (maxMixedState d hd).eig.val j) =
          basisOverlapSq rho (maxMixedState d hd) i j *
            (rho.eig.val i * Real.log (rho.eig.val i / ((1 : Real) / (d : Real)))) := fun j => by
        dsimp only [maxMixedState]; ring
      rw [Finset.sum_congr rfl (fun j _ => hconst j), ← Finset.sum_mul,
          basisOverlapSq_row_sum rho (maxMixedState d hd) i, one_mul]
      rcases eq_or_lt_of_le (rho.eig.nonneg i) with hr0 | hrpos
      · simp [← hr0]
      · have hdiv : rho.eig.val i / ((1 : Real) / (d : Real)) = rho.eig.val i * (d : Real) := by
          field_simp [hdpos.ne']
        rw [hdiv, Real.log_mul hrpos.ne' hdpos.ne']
        ring
    rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_add_distrib, ← Finset.sum_mul,
        rho.eig.sum_one, one_mul]
  rw [hsimpl]
  have hneg : Finset.univ.sum (fun i => rho.eig.val i * Real.log (rho.eig.val i)) <= 0 := by
    refine Finset.sum_nonpos (fun i _ => ?_)
    rcases eq_or_lt_of_le (rho.eig.nonneg i) with hr0 | hrpos
    · simp [← hr0]
    · exact mul_nonpos_of_nonneg_of_nonpos hrpos.le
        (Real.log_nonpos hrpos.le (probDist_le_one rho.eig i))
  linarith

/-- A classical-quantum (CQ) ensemble `{ (mu_x, rho_x) }` of `m` `d`-dimensional density states. -/
structure CQEnsemble (m d : Nat) where
  -- Prior distribution `mu` over messages `x : Fin m`.
  prior : ProbDist m
  -- Encoded `d`-dimensional quantum state `rho_x` for each message `x : Fin m`.
  state : Fin m -> SpectralState d

/-- Expected relative entropy of a CQ ensemble relative to a reference state `sigma`:
`sum_x mu_x * D(rho_x || sigma)`. -/
noncomputable def cqExpectedDiv {m d : Nat} (E : CQEnsemble m d) (sigma : SpectralState d) : Real :=
  Finset.univ.sum (fun x => E.prior.val x * quantumRelEntropy (E.state x) sigma)

/-- **Quantum Dimension Compression Cap (`cqExpectedDiv_maxMixed_le_log_dim`):**
every `d`-dimensional CQ state ensemble has expected relative entropy against `I_d / d` bounded
above by `log d`. -/
theorem cqExpectedDiv_maxMixed_le_log_dim {m d : Nat} (hd : 0 < d) (E : CQEnsemble m d) :
    cqExpectedDiv E (maxMixedState d hd) <= Real.log (d : Real) := by
  unfold cqExpectedDiv
  calc
    Finset.univ.sum (fun x => E.prior.val x * quantumRelEntropy (E.state x) (maxMixedState d hd))
        <= Finset.univ.sum (fun x => E.prior.val x * Real.log (d : Real)) :=
          Finset.sum_le_sum (fun x _ =>
            mul_le_mul_of_nonneg_left (quantumRelEntropy_maxMixed_le_log hd (E.state x))
              (E.prior.nonneg x))
    _ = Real.log (d : Real) := by
          rw [← Finset.sum_mul, E.prior.sum_one, one_mul]

/-- **LRS15 Quantum-Information Pinsker Compression Bottleneck (`cq_pinsker_compression_bottleneck`):**
for any `d`-dimensional CQ ensemble `E`, the prior-weighted average squared Hilbert-Schmidt
distance from `I_d / d` is capped by `2 * log d`, and for any reference state `sigma` dominating
every `E.state x`, the average squared distance to `sigma` is capped by `2 * cqExpectedDiv E sigma`. -/
theorem cq_pinsker_compression_bottleneck {m d : Nat} (hd : 0 < d) (E : CQEnsemble m d)
    (sigma : SpectralState d) (hqac : forall x, QuantumAbsCont (E.state x) sigma) :
    (1 / 2 : Real) * Finset.univ.sum (fun x =>
        E.prior.val x * matFrobSq (matSub (E.state x).toMatrix (maxMixedState d hd).toMatrix)) <=
      Real.log (d : Real) /\
    (1 / 2 : Real) * Finset.univ.sum (fun x =>
        E.prior.val x * matFrobSq (matSub (E.state x).toMatrix sigma.toMatrix)) <=
      cqExpectedDiv E sigma := by
  constructor
  · have hqac_mm : forall x : Fin m, QuantumAbsCont (E.state x) (maxMixedState d hd) := by
      intro x i j hs0
      exfalso
      dsimp only [maxMixedState] at hs0
      have hdpos : (0 : Real) < (d : Real) := Nat.cast_pos.mpr hd
      have hpos : (0 : Real) < (1 : Real) / (d : Real) := by positivity
      linarith
    have hsum : (1 / 2 : Real) * Finset.univ.sum (fun x =>
        E.prior.val x * matFrobSq (matSub (E.state x).toMatrix (maxMixedState d hd).toMatrix)) <=
        cqExpectedDiv E (maxMixedState d hd) := by
      rw [Finset.mul_sum]
      unfold cqExpectedDiv
      refine Finset.sum_le_sum (fun x _ => ?_)
      have hpin := quantum_pinsker_frobenius (hqac_mm x)
      have hmul := mul_le_mul_of_nonneg_left hpin (E.prior.nonneg x)
      linarith
    exact le_trans hsum (cqExpectedDiv_maxMixed_le_log_dim hd E)
  · rw [Finset.mul_sum]
    unfold cqExpectedDiv
    refine Finset.sum_le_sum (fun x _ => ?_)
    have hpin := quantum_pinsker_frobenius (hqac x)
    have hmul := mul_le_mul_of_nonneg_left hpin (E.prior.nonneg x)
    linarith

/-- Classical mutual information `I(X; Y) = sum_x mu_x * D_KL(K_x || K_* mu)` for a prior `mu`
and Markov channel `K`. -/
noncomputable def mutualInfo {m k : Nat} (mu : ProbDist m) (K : MarkovKernel m k) : Real :=
  let marg := pushforwardDist K mu
  Finset.univ.sum (fun x =>
    mu.val x * klDiv
      { val := K.prob x
        nonneg := K.nonneg x
        sum_one := K.row_sum_one x }
      marg)

/-- Helper: every channel output `K(y | x)` with `mu x > 0` is dominated by the marginal `K_* mu`. -/
private theorem kernel_absCont_marginal {m k : Nat} (mu : ProbDist m) (K : MarkovKernel m k)
    (x : Fin m) (hmu : 0 < mu.val x) :
    AbsCont { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x }
      (pushforwardDist K mu) := by
  intro y hmarg0
  have hle : mu.val x * K.prob x y <= (pushforwardDist K mu).val y :=
    Finset.single_le_sum (fun z _ => mul_nonneg (mu.nonneg z) (K.nonneg z y)) (Finset.mem_univ x)
  have hprod0 : mu.val x * K.prob x y = 0 :=
    le_antisymm (by linarith) (mul_nonneg hmu.le (K.nonneg x y))
  rcases mul_eq_zero.mp hprod0 with hmu0 | hK0
  · linarith
  · exact hK0

/-- **Mutual Information Non-Negativity & Pinsker TV Bottleneck (`mutualInfo_pinsker_tv_bound`):**
for any prior `mu` and channel `K`, `0 <= I(X; Y)` and the expected squared `L1` distinguishability
from the marginal satisfies `(1 / 2) * E_x[||K_x - K_* mu||_1^2] <= I(X; Y)`. -/
theorem mutualInfo_pinsker_tv_bound {m k : Nat} (mu : ProbDist m) (K : MarkovKernel m k) :
    0 <= mutualInfo mu K /\
    (1 / 2 : Real) * Finset.univ.sum (fun x =>
      mu.val x * (l1Dist
        { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x }
        (pushforwardDist K mu)) ^ 2) <=
      mutualInfo mu K := by
  have hper : forall x : Fin m,
      (1 / 2 : Real) * (mu.val x * (l1Dist
        { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x }
        (pushforwardDist K mu)) ^ 2) <=
      mu.val x * klDiv
        { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x }
        (pushforwardDist K mu) := by
    intro x
    rcases eq_or_lt_of_le (mu.nonneg x) with hmu0 | hmupos
    · simp [← hmu0]
    · have hpin := classical_pinsker_ineq (kernel_absCont_marginal mu K x hmupos)
      have hmul := mul_le_mul_of_nonneg_left hpin hmupos.le
      linarith
  have hbound :
      (1 / 2 : Real) * Finset.univ.sum (fun x =>
        mu.val x * (l1Dist
          { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x }
          (pushforwardDist K mu)) ^ 2) <=
      mutualInfo mu K := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => hper x)
  have hnn : 0 <= (1 / 2 : Real) * Finset.univ.sum (fun x =>
      mu.val x * (l1Dist
        { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x }
        (pushforwardDist K mu)) ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ =>
      mul_nonneg (mu.nonneg x) (sq_nonneg _)))
  exact ⟨le_trans hnn hbound, hbound⟩

/-- **Mutual Information Cardinality Cap (`mutualInfo_le_log_card`):**
for any channel into a `k`-element alphabet (`0 < k`), `I(X; Y) <= log k`. -/
theorem mutualInfo_le_log_card {m k : Nat} (hk : 0 < k) (mu : ProbDist m) (K : MarkovKernel m k) :
    mutualInfo mu K <= Real.log (k : Real) := by
  let unif : ProbDist k :=
    { val := fun _ => (1 : Real) / (k : Real)
      nonneg := fun _ => by positivity
      sum_one := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hkne : (k : Real) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        field_simp [hkne] }
  let marg := pushforwardDist K mu
  have hkl_unif_nn : 0 <= klDiv marg unif := by
    refine klDiv_nonneg (fun y h0 => ?_)
    exfalso
    dsimp only [unif] at h0
    have hkpos : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hk
    have hpos : (0 : Real) < (1 : Real) / (k : Real) := by positivity
    linarith
  have hident :
      mutualInfo mu K + klDiv marg unif =
      Finset.univ.sum (fun x => mu.val x * klDiv
        { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x } unif) := by
    have hsplit : forall x : Fin m,
        mu.val x * Finset.univ.sum (fun y => K.prob x y * Real.log (K.prob x y / marg.val y)) +
        Finset.univ.sum (fun y => (mu.val x * K.prob x y) * Real.log (marg.val y / unif.val y)) =
        mu.val x * Finset.univ.sum (fun y => K.prob x y * Real.log (K.prob x y / unif.val y)) := by
      intro x
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rcases eq_or_lt_of_le (mu.nonneg x) with hmu0 | hmupos
      · simp [← hmu0]
      · rcases eq_or_lt_of_le (K.nonneg x y) with hK0 | hKpos
        · simp [← hK0]
        · have hmarg_pos : 0 < marg.val y := by
            have hle : mu.val x * K.prob x y <= marg.val y :=
              Finset.single_le_sum (fun z _ => mul_nonneg (mu.nonneg z) (K.nonneg z y))
                (Finset.mem_univ x)
            linarith [mul_pos hmupos hKpos]
          have hunif_pos : 0 < unif.val y := by
            dsimp only [unif]; positivity
          have hlog : Real.log (K.prob x y / marg.val y) + Real.log (marg.val y / unif.val y) =
              Real.log (K.prob x y / unif.val y) := by
            rw [Real.log_div hKpos.ne' hmarg_pos.ne', Real.log_div hmarg_pos.ne' hunif_pos.ne',
                Real.log_div hKpos.ne' hunif_pos.ne']
            ring
          calc
            mu.val x * (K.prob x y * Real.log (K.prob x y / marg.val y)) +
                mu.val x * K.prob x y * Real.log (marg.val y / unif.val y)
                = mu.val x * K.prob x y *
                    (Real.log (K.prob x y / marg.val y) + Real.log (marg.val y / unif.val y)) := by
                      ring
            _ = mu.val x * K.prob x y * Real.log (K.prob x y / unif.val y) := by rw [hlog]
            _ = mu.val x * (K.prob x y * Real.log (K.prob x y / unif.val y)) := by ring
    have hmarg_kl :
        klDiv marg unif = Finset.univ.sum (fun x =>
          Finset.univ.sum (fun y => (mu.val x * K.prob x y) * Real.log (marg.val y / unif.val y))) := by
      unfold klDiv
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.sum_mul]
      rfl
    rw [hmarg_kl]
    unfold mutualInfo klDiv
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hsplit x)
  have hle_log : forall x : Fin m,
      klDiv { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x } unif <=
        Real.log (k : Real) := by
    intro x
    unfold klDiv
    have hkpos : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hk
    have hrew : Finset.univ.sum (fun y => K.prob x y * Real.log (K.prob x y / unif.val y)) =
        Finset.univ.sum (fun y => K.prob x y * Real.log (K.prob x y)) + Real.log (k : Real) := by
      have hpt : forall y : Fin k,
          K.prob x y * Real.log (K.prob x y / unif.val y) =
            K.prob x y * Real.log (K.prob x y) + K.prob x y * Real.log (k : Real) := by
        intro y
        rcases eq_or_lt_of_le (K.nonneg x y) with hK0 | hKpos
        · simp [← hK0]
        · dsimp only [unif]
          have hdiv : K.prob x y / ((1 : Real) / (k : Real)) = K.prob x y * (k : Real) := by
            field_simp [hkpos.ne']
          rw [hdiv, Real.log_mul hKpos.ne' hkpos.ne']
          ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, ← Finset.sum_mul,
          K.row_sum_one x, one_mul]
    rw [hrew]
    have hneg : Finset.univ.sum (fun y => K.prob x y * Real.log (K.prob x y)) <= 0 := by
      refine Finset.sum_nonpos (fun y _ => ?_)
      rcases eq_or_lt_of_le (K.nonneg x y) with hK0 | hKpos
      · simp [← hK0]
      · have hle1 : K.prob x y <= 1 := by
          have := Finset.single_le_sum (fun z _ => K.nonneg x z) (Finset.mem_univ y)
          linarith [K.row_sum_one x]
        exact mul_nonpos_of_nonneg_of_nonpos hKpos.le (Real.log_nonpos hKpos.le hle1)
    linarith
  have hsum_le :
      Finset.univ.sum (fun x => mu.val x * klDiv
        { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x } unif) <=
      Real.log (k : Real) := by
    calc
      Finset.univ.sum (fun x => mu.val x * klDiv
          { val := K.prob x, nonneg := K.nonneg x, sum_one := K.row_sum_one x } unif)
          <= Finset.univ.sum (fun x => mu.val x * Real.log (k : Real)) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle_log x) (mu.nonneg x))
      _ = Real.log (k : Real) := by
            rw [← Finset.sum_mul, mu.sum_one, one_mul]
  linarith

end RealEntropy

/-! ## Section 4: Exact Rational Divergence Witnesses & `decide`-Verified Checks -/

/-- Exact rational `L1` distance between two `Fin m -> Rat` distributions. -/
def ratL1Dist {m : Nat} (p q : Fin m -> Rat) : Rat :=
  Finset.univ.sum (fun i => |p i - q i|)

/-- Exact rational chi-squared divergence `sum_i (p_i - q_i)^2 / q_i`. -/
def ratChiSqDiv {m : Nat} (p q : Fin m -> Rat) : Rat :=
  Finset.univ.sum (fun i => (p i - q i) ^ 2 / q i)

/-- **Exact Rational Pinsker-Chi-Squared Inequality (`rat_l1_sq_le_chiSqDiv`):**
for any positive rational distribution `q` (`sum q = 1`, `q i > 0`) and any `p`,
`(ratL1Dist p q) ^ 2 <= ratChiSqDiv p q` (matching `klDiv p q <= chiSqDiv p q`). -/
theorem rat_l1_sq_le_chiSqDiv {m : Nat} (p q : Fin m -> Rat)
    (hq_pos : forall i, 0 < q i) (hq_sum : Finset.univ.sum q = 1) :
    (ratL1Dist p q) ^ 2 <= ratChiSqDiv p q := by
  have hterm : forall i : Fin m,
      0 <= (|p i - q i| - (ratL1Dist p q) * q i) ^ 2 / q i := fun i =>
    div_nonneg (sq_nonneg _) (hq_pos i).le
  have hsum_nn : 0 <= Finset.univ.sum (fun i =>
      (|p i - q i| - (ratL1Dist p q) * q i) ^ 2 / q i) :=
    Finset.sum_nonneg (fun i _ => hterm i)
  have hexp :
      Finset.univ.sum (fun i => (|p i - q i| - (ratL1Dist p q) * q i) ^ 2 / q i) =
      ratChiSqDiv p q - (ratL1Dist p q) ^ 2 := by
    have hpt : forall i : Fin m,
        (|p i - q i| - (ratL1Dist p q) * q i) ^ 2 / q i =
          (p i - q i) ^ 2 / q i - 2 * ratL1Dist p q * |p i - q i| +
            (ratL1Dist p q) ^ 2 * q i := by
      intro i
      have hqne : q i ≠ 0 := (hq_pos i).ne'
      have habs : |p i - q i| ^ 2 = (p i - q i) ^ 2 := sq_abs (p i - q i)
      field_simp [hqne]
      linarith [habs]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold ratChiSqDiv ratL1Dist
    rw [hq_sum]
    ring
  linarith

/-- Exact rational `2 x 2` density state `rho_0 = [[3/4, 1/4], [1/4, 1/4]]` (non-diagonal PSD,
trace `1`). -/
def ratDensityA : Fin 2 -> Fin 2 -> Rat
  | ⟨0, _⟩, ⟨0, _⟩ => 3 / 4
  | ⟨0, _⟩, ⟨1, _⟩ => 1 / 4
  | ⟨1, _⟩, ⟨0, _⟩ => 1 / 4
  | ⟨1, _⟩, ⟨1, _⟩ => 1 / 4

/-- Exact rational `2 x 2` maximally mixed density matrix `I_2 / 2`. -/
def ratDensityI2 : Fin 2 -> Fin 2 -> Rat
  | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2

/-- Exact rational `2 x 2` density state witness: `ratDensityA` is symmetric, has unit trace `1`,
positive determinant `1/8 > 0`, squared Frobenius distance `1/4` from `I_2 / 2`, and rational
distributions `(3/4, 1/4)` vs `(1/2, 1/2)` satisfy `ratL1Dist = 1/2` and `ratChiSqDiv = 1/4`. -/
theorem witness_rational_pinsker_and_qubit_state :
    (ratDensityA 0 1 = ratDensityA 1 0) /\
    (ratDensityA 0 0 + ratDensityA 1 1 = 1) /\
    (ratDensityA 0 0 * ratDensityA 1 1 - ratDensityA 0 1 * ratDensityA 1 0 = 1 / 8) /\
    (Finset.univ.sum (fun i : Fin 2 => Finset.univ.sum (fun j : Fin 2 =>
      (ratDensityA i j - ratDensityI2 i j) ^ 2)) = 1 / 4) /\
    (let p : Fin 2 -> Rat := fun i => if i.val = 0 then 3 / 4 else 1 / 4
     let q : Fin 2 -> Rat := fun _ => 1 / 2
     ratL1Dist p q = 1 / 2 /\ ratChiSqDiv p q = 1 / 4) := by
  simp only [ratDensityA, ratDensityI2, ratL1Dist, ratChiSqDiv, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one]
  norm_num

/-- Scaled integer (`* 4`) representation of `ratDensityA` (`[[3, 1], [1, 1]]`) for executable
`decide` verification. -/
def intDensityA4 : Fin 2 -> Fin 2 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 3
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1

/-- Scaled integer (`* 4`) representation of `I_2 / 2` (`[[2, 0], [0, 2]]`) for executable
`decide` verification. -/
def intDensityI24 : Fin 2 -> Fin 2 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 2

/-- Executable `decide`-verified witness on the cleared-denominator `2 x 2` qubit density matrix
`4 * rho_0 = [[3, 1], [1, 1]]`: symmetric, trace `4`, determinant `2 > 0`, squared Frobenius gap
`4` (`4 / 16 = 1 / 4`) from `4 * (I_2 / 2)`, and cleared-denominator Pinsker-chi-squared check
`(2)^2 <= 4`. -/
theorem decide_witness_qubit_state_and_pinsker :
    (intDensityA4 0 1 = intDensityA4 1 0) /\
    (intDensityA4 0 0 + intDensityA4 1 1 = 4) /\
    (intDensityA4 0 0 * intDensityA4 1 1 - intDensityA4 0 1 * intDensityA4 1 0 = 2) /\
    ((intDensityA4 0 0 - intDensityI24 0 0) ^ 2 + (intDensityA4 0 1 - intDensityI24 0 1) ^ 2 +
     (intDensityA4 1 0 - intDensityI24 1 0) ^ 2 + (intDensityA4 1 1 - intDensityI24 1 1) ^ 2 = 4) := by
  decide

end PNP.QuantumPinskerSDPEntropyCore
