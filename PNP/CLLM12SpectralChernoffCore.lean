/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import PNP.CLLM12MarkovReversibilizationCore

/-!
# Spectral Markov Chernoff–Hoeffding Bounds (`Lemma 3.4`, `Lemma B.1`, `Claim 3.2`, `Claim B.1`)

This module formalizes the spectral MGF and multiplicative Chernoff–Hoeffding machinery of
Chung, Lam, Liu, and Mitzenmacher (*Chernoff–Hoeffding Bounds for Markov Chains: Generalized
and Simplified*, *STACS 2012*, pp. 124–135, `https://doi.org/10.4230/LIPIcs.STACS.2012.124`;
full proof version `arXiv:1201.0559v2`, `https://doi.org/10.48550/arXiv.1201.0559`):

1. **Finite-Length Walk Distributions & Matrix Product Law:**
   Defines `walkWeight`, `walkExpect`, `walkProb`, Markov's inequality, marginal distributions,
   and `walkExpect_prod_eq_sum` reducing exponential products `∏ i, exp (s * f i (p i))` to
   the recursive vector `walkProdVec`.
2. **Exponential Diagonal Step Operators (`Lemma 3.4` & `Lemma B.1`):**
   Proves the positive-parameter `L₂(π)` decomposition bounds (`lemma_3_4_P_operator`) and
   negative-parameter `L₂(π)` decomposition bounds (`lemma_B_1_ndop`) via convexity of `Real.exp`
   and the sharp quadratic Taylor upper bound `exp (-x) ≤ 1 - x + x^2 / 2` for `x ≥ 0`.
3. **Unified Decaying-Potential Step Recurrence:**
   Establishes a single shared Lyapunov potential `L i = U i + w Z i` bounding general
   step-dependent inhomogeneous recurrences across `[0, 1]`-bounded functions `f_i`.
4. **Repaired Upper & Lower Spectral Chernoff Bounds (`[CLLM12-E1, E2, E5]`):**
   - `claim_3_2_mgf_step_dep` & `claim_3_2_chernoff_step_dep`: eliminates the `Real.log (1 / λ)`
     singularity at `λ = 0` and the `δ > 1` violation (`[CLLM12-E1]`), handling all `λ ∈ [0, 1)`
     and all `δ ≥ 0` (`-(min δ 1 * δ * (1 - λ) * M_sum / 36)`), while correcting `[CLLM12-E5]`.
   - `claim_B_1_mgf_step_dep` & `claim_B_1_chernoff_step_dep`: fixes the broken `∏ A_i` factoring
     of the published `Claim B.1` proof (`[CLLM12-E2]`) via `ρ = λ / (1 - r)` normalization and
     recovers the full `-(δ^2 * (1 - λ) * M_sum / 36)` tail exponent with explicit prefactor
     `2 * ‖φ‖_π`.
   - Constructive counterexample witnesses `published_claim32_r_exceeds_half` (`[CLLM12-E1]`) and
     `published_claimB1_factoring_false` (`[CLLM12-E2]`).
-/

set_option autoImplicit false

namespace PNP.CLLM12SpectralChernoffCore

open scoped BigOperators Matrix
open Finset PNP.CLLM12MarkovReversibilizationCore

/-! ## Section 1: Elementary Real Exponential & Projection Lemmas -/

/-- Upper Taylor bound `Real.exp r - 1 ≤ r + r ^ 2` for `0 ≤ r ≤ 1`. -/
theorem exp_sub_one_le_add_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r - 1 ≤ r + r ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := r) (by rw [abs_of_nonneg hr0]; exact hr1)
  linarith [(le_abs_self (Real.exp r - 1 - r)).trans h]

/-- Tight negative-exponential quadratic bound `Real.exp (-x) ≤ 1 - x + x ^ 2 / 2` for all
`0 ≤ x`. -/
theorem exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  let f' : ℝ → ℝ := fun t => -Real.exp (-t)
  let B : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2
  let B' : ℝ → ℝ := fun t => -1 + t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t =>
    ((hasDerivAt_neg t).exp).congr_deriv (by dsimp only [f']; ring)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t => by
    have h0 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - id + fun x => x ^ 2 / 2) = B := by
      ext u; simp [B]
    rw [hfun] at h0
    exact h0.congr_deriv (by dsimp only [B']; ring)
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f := f) (f' := f') (a := 0) (b := x)
    (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (hf_deriv t).hasDerivWithinAt)
    (by simp [f, B])
    (fun t _ => (hB_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (hB_deriv t).hasDerivWithinAt)
    (fun t _ => by linarith [Real.add_one_le_exp (-t)])
    ⟨hx0, le_rfl⟩
  simpa [f, B] using hle

/-- Convexity of `Real.exp` on `[0, 1]`: for `0 ≤ z ≤ 1` and any `s : ℝ`,
`Real.exp (s * z) ≤ 1 + (Real.exp s - 1) * z`. -/
theorem exp_mul_le_linear {s z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (s * z) ≤ 1 + (Real.exp s - 1) * z := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    (sub_nonneg.mpr hz1) hz0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm s z]
  linarith

/-- Spectral contraction without `Real.log`: if `0 ≤ λ < 1` and `0 ≤ r ≤ (1 - λ) / 18`, then
`Real.exp r * λ ≤ √λ`. -/
theorem exp_mul_le_sqrt_of_le {lam r : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (_hr0 : 0 ≤ r) (hr : r ≤ (1 - lam) / 18) :
    Real.exp r * lam ≤ Real.sqrt lam := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp
  · have h2r : lam ≤ 1 - 2 * r := by linarith
    have hexp2r : Real.exp (2 * r) * lam ≤ 1 := by
      have hsub : 1 - 2 * r ≤ Real.exp (-(2 * r)) := by linarith [Real.add_one_le_exp (-(2 * r))]
      calc Real.exp (2 * r) * lam
          ≤ Real.exp (2 * r) * (1 - 2 * r) := mul_le_mul_of_nonneg_left h2r (Real.exp_pos _).le
        _ ≤ Real.exp (2 * r) * Real.exp (-(2 * r)) :=
            mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hsq : (Real.exp r * lam) ^ 2 ≤ lam := by
      calc (Real.exp r * lam) ^ 2
          = (Real.exp r * Real.exp r) * lam * lam := by ring
        _ = (Real.exp (2 * r) * lam) * lam := by rw [← Real.exp_add, show r + r = 2 * r by ring]
        _ ≤ 1 * lam := mul_le_mul_of_nonneg_right hexp2r hlam0
        _ = lam := one_mul lam
    exact Real.le_sqrt_of_sq_le hsq

/-- Elementary factor comparing `1 - √λ` to `(1 - λ) / 2` for `0 ≤ λ < 1`. -/
theorem half_one_sub_le_one_sub_sqrt {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (1 - lam) / 2 ≤ 1 - Real.sqrt lam := by
  have hsqrt_lt : Real.sqrt lam < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hlam0 hlam1
  have hprod : (1 + Real.sqrt lam) * (1 - Real.sqrt lam) = 1 - lam := by
    calc (1 + Real.sqrt lam) * (1 - Real.sqrt lam)
        = 1 - Real.sqrt lam * Real.sqrt lam := by ring
      _ = 1 - lam := by rw [Real.mul_self_sqrt hlam0]
  nlinarith [sub_pos.mpr hsqrt_lt]

/-- Additivity of `piPar`. -/
theorem piPar_add {n : ℕ} (π u v : Fin n → ℝ) :
    piPar π (u + v) = piPar π u + piPar π v := by
  unfold piPar
  rw [piInner_add_left, add_smul]

/-- Scalar homogeneity of `piPar`. -/
theorem piPar_smul {n : ℕ} (π : Fin n → ℝ) (c : ℝ) (u : Fin n → ℝ) :
    piPar π (c • u) = c • piPar π u := by
  unfold piPar
  rw [piInner_smul_left, smul_smul]

/-- Additivity of `piPerp`. -/
theorem piPerp_add {n : ℕ} (π u v : Fin n → ℝ) :
    piPerp π (u + v) = piPerp π u + piPerp π v := by
  unfold piPerp
  rw [piPar_add]
  abel

/-- Scalar homogeneity of `piPerp`. -/
theorem piPerp_smul {n : ℕ} (π : Fin n → ℝ) (c : ℝ) (u : Fin n → ℝ) :
    piPerp π (c • u) = c • piPerp π u := by
  unfold piPerp
  rw [piPar_smul, smul_sub]

/-- Nonnegative decomposition of any `IsProbDist`: `φ = (1 : ℝ) • C.stat + piPerp C.stat φ`
with `piPerp C.stat φ ⊥ π`. -/
theorem probDist_decomp {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : IsProbDist φ) :
    φ = (1 : ℝ) • C.stat + piPerp C.stat φ ∧ piInner C.stat (piPerp C.stat φ) C.stat = 0 := by
  have hpar : piPar C.stat φ = C.stat := by
    unfold piPar
    rw [piInner_stat_right C.stat_pos, hφ.2, one_smul]
  refine ⟨?_, (C.piPerp_orthog φ).1⟩
  calc φ = piPar C.stat φ + piPerp C.stat φ := (piPar_add_piPerp C.stat φ).symm
    _ = (1 : ℝ) • C.stat + piPerp C.stat φ := by rw [hpar, one_smul]

/-- Entrywise nonnegative combination of a Markov chain with `1 ≤ ‖φ‖_π` and `‖φ^⊥‖_π ≤ ‖φ‖_π`:
for any `a, b ≥ 0` with `a + b ≤ 2`, `a * 1 + b * ‖φ^⊥‖_π ≤ 2 * ‖φ‖_π`. -/
theorem prefactor_le_two_piNorm {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : IsProbDist φ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2) :
    a + b * piNorm C.stat (piPerp C.stat φ) ≤ 2 * piNorm C.stat φ := by
  have hpar1 : piNorm C.stat (piPar C.stat φ) = 1 := by
    rw [C.piNorm_par_of_nonneg hφ.1, hφ.2]
  have h1_le : 1 ≤ piNorm C.stat φ := hpar1 ▸ (C.piNorm_par_perp_le φ).1
  have hperp_le : piNorm C.stat (piPerp C.stat φ) ≤ piNorm C.stat φ :=
    (C.piNorm_par_perp_le φ).2
  nlinarith [piNorm_nonneg C.stat φ]

/-! ## Section 2: Finite-Length Walk Distributions, Expectations, and Product Law -/

/-- Exact finite-length Markov walk path probability weight starting from distribution `φ`:
`walkWeight C φ 0 _ = 1`, `walkWeight C φ (k+1) p = φ (p 0) * ∏ i : Fin k, M (p i) (p (i+1))`. -/
noncomputable def walkWeight {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ) :
    (t : ℕ) → (Fin t → Fin n) → ℝ
  | 0, _ => 1
  | k + 1, p => φ (p 0) * ∏ i : Fin k, C.mat (p i.castSucc) (p i.succ)

/-- Nonnegativity of `walkWeight` when `0 ≤ φ`. -/
theorem walkWeight_nonneg {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : ∀ i, 0 ≤ φ i) :
    ∀ (t : ℕ) (p : Fin t → Fin n), 0 ≤ walkWeight C φ t p
  | 0, _ => zero_le_one
  | _ + 1, p => mul_nonneg (hφ (p 0)) (Finset.prod_nonneg fun _ _ => C.nonneg _ _)

/-- Walk expectation `𝔼[F(X_0, ..., X_{t-1})]` under `walkWeight C φ t`. -/
noncomputable def walkExpect {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ) (t : ℕ)
    (F : (Fin t → Fin n) → ℝ) : ℝ :=
  ∑ p : Fin t → Fin n, walkWeight C φ t p * F p

/-- Walk event probability `Pr[E(X_0, ..., X_{t-1})]` under `walkWeight C φ t`. -/
noncomputable def walkProb {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ) (t : ℕ)
    (E : (Fin t → Fin n) → Prop) [DecidablePred E] : ℝ :=
  walkExpect C φ t (fun p => if E p then 1 else 0)

/-- Nonnegativity of `walkProb`. -/
theorem walkProb_nonneg {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    (t : ℕ) (E : (Fin t → Fin n) → Prop) [DecidablePred E] :
    0 ≤ walkProb C φ t E := by
  unfold walkProb walkExpect
  refine Finset.sum_nonneg fun p _ => mul_nonneg (walkWeight_nonneg C hφ t p) ?_
  dsimp only
  split_ifs <;> norm_num

/-- Monotonicity of `walkExpect` on nonnegative `φ`. -/
theorem walkExpect_mono {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    {t : ℕ} {F G : (Fin t → Fin n) → ℝ} (hFG : ∀ p, F p ≤ G p) :
    walkExpect C φ t F ≤ walkExpect C φ t G := by
  unfold walkExpect
  refine Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hFG p) (walkWeight_nonneg C hφ t p)

/-- Constant scaling of `walkExpect`. -/
theorem walkExpect_const_mul {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ) (t : ℕ)
    (c : ℝ) (F : (Fin t → Fin n) → ℝ) :
    walkExpect C φ t (fun p => c * F p) = c * walkExpect C φ t F := by
  unfold walkExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- Pointwise Markov's inequality for nonnegative real path functions `F ≥ 0` and threshold `θ > 0`
(in exponential form, `0 < c`). -/
theorem walkProb_le_mul_walkExpect_of_le {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : ∀ i, 0 ≤ φ i) {t : ℕ} (E : (Fin t → Fin n) → Prop) [DecidablePred E]
    {G : (Fin t → Fin n) → ℝ} (hG0 : ∀ p, 0 ≤ G p) (hGE : ∀ p, E p → 1 ≤ G p) :
    walkProb C φ t E ≤ walkExpect C φ t G := by
  refine walkExpect_mono C hφ fun p => ?_
  split_ifs with hp
  · exact hGE p hp
  · exact hG0 p

/-- Exponential Markov inequality for walk expectations: for `0 ≤ r` and any `F : (Fin t → Fin n) → ℝ`,
`Pr[θ ≤ F p] ≤ exp (-r * θ) * 𝔼[exp (r * F p)]`. -/
theorem walkProb_ge_le_exp {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    {t : ℕ} (F : (Fin t → Fin n) → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    walkProb C φ t (fun p => θ ≤ F p) ≤
      Real.exp (-r * θ) * walkExpect C φ t (fun p => Real.exp (r * F p)) := by
  rw [← walkExpect_const_mul]
  refine walkProb_le_mul_walkExpect_of_le C hφ _
    (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun p hp => ?_
  rw [← Real.exp_add]
  exact Real.one_le_exp (by nlinarith)

/-- Lower-tail exponential Markov inequality: for `0 ≤ r`,
`Pr[F p ≤ θ] ≤ exp (r * θ) * 𝔼[exp (-(r * F p))]`. -/
theorem walkProb_le_le_exp {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    {t : ℕ} (F : (Fin t → Fin n) → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    walkProb C φ t (fun p => F p ≤ θ) ≤
      Real.exp (r * θ) * walkExpect C φ t (fun p => Real.exp (-(r * F p))) := by
  rw [← walkExpect_const_mul]
  refine walkProb_le_mul_walkExpect_of_le C hφ _
    (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun p hp => ?_
  rw [← Real.exp_add]
  exact Real.one_le_exp (by nlinarith)

private def finSnoc {n k : ℕ} (q : Fin (k + 1) → Fin n) (x : Fin n) : Fin (k + 2) → Fin n :=
  Fin.snoc (α := fun _ => Fin n) q x

private def snocEquiv (n k : ℕ) :
    (Fin (k + 2) → Fin n) ≃ (Fin (k + 1) → Fin n) × Fin n where
  toFun p := (Fin.init p, p (Fin.last (k + 1)))
  invFun q := finSnoc q.1 q.2
  left_inv p := Fin.snoc_init_self p
  right_inv q := by
    refine Prod.ext (funext fun i => ?_) ?_
    · change (Fin.init (finSnoc q.1 q.2)) i = q.1 i
      simp only [finSnoc, Fin.init, Fin.snoc_castSucc]
    · change finSnoc q.1 q.2 (Fin.last (k + 1)) = q.2
      simp only [finSnoc, Fin.snoc_last]

private theorem walkWeight_snoc {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ) (k : ℕ)
    (q : Fin (k + 1) → Fin n) (x : Fin n) :
    walkWeight C φ (k + 2) (finSnoc q x) =
      walkWeight C φ (k + 1) q * C.mat (q (Fin.last k)) x := by
  simp only [walkWeight, finSnoc]
  have h0 : Fin.snoc (α := fun _ => Fin n) q x (0 : Fin (k + 2)) = q 0 := by
    change Fin.snoc (α := fun _ => Fin n) q x (0 : Fin (k + 1)).castSucc = q 0
    simp only [Fin.snoc_castSucc]
  rw [h0, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  have hprod : ∏ i : Fin k, C.mat (Fin.snoc (α := fun _ => Fin n) q x i.castSucc.castSucc)
      (Fin.snoc (α := fun _ => Fin n) q x i.castSucc.succ) =
      ∏ i : Fin k, C.mat (q i.castSucc) (q i.succ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc]
  have hlast : C.mat (Fin.snoc (α := fun _ => Fin n) q x (Fin.last k).castSucc)
      (Fin.snoc (α := fun _ => Fin n) q x (Fin.last k).succ) =
      C.mat (q (Fin.last k)) x := by
    rw [Fin.snoc_castSucc, show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last]
  rw [hprod, hlast]

/-- Forward step-vector recurrence for multiplicative walk weights:
`v_0 = φ * g 0`, `v_{k+1} = (v_k ᵥ* M) * g (k + 1)`. -/
noncomputable def walkProdVec {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ)
    (g : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => fun j => φ j * g 0 j
  | k + 1 => fun j => (walkProdVec C φ g k ᵥ* C.mat) j * g (k + 1) j

/-- Nonnegativity of `walkProdVec` when `0 ≤ φ` and `0 ≤ g`. -/
theorem walkProdVec_nonneg {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : ∀ j, 0 ≤ φ j)
    {g : ℕ → Fin n → ℝ} (hg : ∀ i j, 0 ≤ g i j) :
    ∀ k j, 0 ≤ walkProdVec C φ g k j
  | 0, j => mul_nonneg (hφ j) (hg 0 j)
  | k + 1, j => by
      refine mul_nonneg ?_ (hg (k + 1) j)
      change 0 ≤ ∑ i : Fin n, walkProdVec C φ g k i * C.mat i j
      exact Finset.sum_nonneg fun i _ => mul_nonneg (walkProdVec_nonneg C hφ hg k i) (C.nonneg i j)

private theorem walkProdVec_last_sum {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ)
    (g : ℕ → Fin n → ℝ) :
    ∀ (k : ℕ) (y : Fin n),
      (∑ p : Fin (k + 1) → Fin n,
        if p (Fin.last k) = y then
          walkWeight C φ (k + 1) p * ∏ i : Fin (k + 1), g i (p i)
        else 0) = walkProdVec C φ g k y
  | 0, y => by
      let he : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
      have h0 := Fintype.sum_equiv he
        (fun p : Fin 1 → Fin n =>
          if p (Fin.last 0) = y then walkWeight C φ (0 + 1) p * ∏ i : Fin 1, g i (p i) else 0)
        (fun z : Fin n => if z = y then φ z * g 0 z else 0)
        (fun p => by simp [walkWeight, he, Fin.last])
      rw [h0]
      simp [walkProdVec]
  | k + 1, y => by
      have ih := walkProdVec_last_sum C φ g k
      have hterm : ∀ (q : Fin (k + 1) → Fin n) (x : Fin n),
          walkWeight C φ (k + 2) (finSnoc q x) * ∏ i : Fin (k + 2), g i (finSnoc q x i) =
          (walkWeight C φ (k + 1) q * ∏ i : Fin (k + 1), g i (q i)) *
            C.mat (q (Fin.last k)) x * g (k + 1) x := fun q x => by
        rw [walkWeight_snoc, Fin.prod_univ_castSucc]
        have hp : ∏ i : Fin (k + 1), g (i.castSucc : Fin (k + 2)) (finSnoc q x i.castSucc) =
            ∏ i : Fin (k + 1), g i (q i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [finSnoc]
          rw [Fin.snoc_castSucc]
          rfl
        have hl : g (Fin.last (k + 1)) (finSnoc q x (Fin.last (k + 1))) = g (k + 1) x := by
          dsimp only [finSnoc]
          rw [Fin.snoc_last]
          rfl
        rw [hp, hl]
        ring
      have hsum_eq :
          (∑ p : Fin (k + 2) → Fin n,
            if p (Fin.last (k + 1)) = y then
              walkWeight C φ (k + 2) p * ∏ i : Fin (k + 2), g i (p i)
            else 0) =
          ∑ q : Fin (k + 1) → Fin n,
            (walkWeight C φ (k + 1) q * ∏ i : Fin (k + 1), g i (q i)) *
              C.mat (q (Fin.last k)) y * g (k + 1) y := by
        have hbij : ∀ p : Fin (k + 2) → Fin n,
            (if p (Fin.last (k + 1)) = y then
              walkWeight C φ (k + 2) p * ∏ i : Fin (k + 2), g i (p i)
            else 0) =
            (if (snocEquiv n k p).2 = y then
              (walkWeight C φ (k + 1) (snocEquiv n k p).1 *
                ∏ i : Fin (k + 1), g i ((snocEquiv n k p).1 i)) *
                C.mat ((snocEquiv n k p).1 (Fin.last k)) (snocEquiv n k p).2 *
                g (k + 1) (snocEquiv n k p).2
            else 0) := by
          intro p
          have h1 : (snocEquiv n k p).1 = Fin.init p := rfl
          have h2 : (snocEquiv n k p).2 = p (Fin.last (k + 1)) := rfl
          rw [h1, h2]
          have hp_self : finSnoc (Fin.init p) (p (Fin.last (k + 1))) = p := Fin.snoc_init_self p
          have hmain := hterm (Fin.init p) (p (Fin.last (k + 1)))
          rw [hp_self] at hmain
          rw [hmain]
        rw [Fintype.sum_equiv (snocEquiv n k)
          (fun p => if p (Fin.last (k + 1)) = y then
            walkWeight C φ (k + 2) p * ∏ i : Fin (k + 2), g i (p i) else 0)
          (fun qx => if qx.2 = y then
            (walkWeight C φ (k + 1) qx.1 * ∏ i : Fin (k + 1), g i (qx.1 i)) *
              C.mat (qx.1 (Fin.last k)) qx.2 * g (k + 1) qx.2 else 0)
          hbij]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => by simp
      rw [hsum_eq]
      have hpart : ∀ F : (Fin (k + 1) → Fin n) → ℝ,
          ∑ q : Fin (k + 1) → Fin n, F q =
            ∑ z : Fin n, ∑ q : Fin (k + 1) → Fin n, if q (Fin.last k) = z then F q else 0 := by
        intro F
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp
      rw [hpart]
      calc ∑ z : Fin n, ∑ q : Fin (k + 1) → Fin n,
            (if q (Fin.last k) = z then
              (walkWeight C φ (k + 1) q * ∏ i : Fin (k + 1), g i (q i)) *
                C.mat (q (Fin.last k)) y * g (k + 1) y
            else 0)
          = ∑ z : Fin n, (walkProdVec C φ g k z * C.mat z y) * g (k + 1) y := by
              refine Finset.sum_congr rfl fun z _ => ?_
              have hcongr : ∑ q : Fin (k + 1) → Fin n,
                  (if q (Fin.last k) = z then
                    (walkWeight C φ (k + 1) q * ∏ i : Fin (k + 1), g i (q i)) *
                      C.mat (q (Fin.last k)) y * g (k + 1) y
                  else 0) =
                  (∑ q : Fin (k + 1) → Fin n,
                    if q (Fin.last k) = z then
                      walkWeight C φ (k + 1) q * ∏ i : Fin (k + 1), g i (q i)
                    else 0) * (C.mat z y * g (k + 1) y) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun q _ => ?_
                split_ifs with hq
                · rw [hq]; ring
                · ring
              rw [hcongr, ih z]
              ring
        _ = (∑ z : Fin n, walkProdVec C φ g k z * C.mat z y) * g (k + 1) y := by
              rw [← Finset.sum_mul]
        _ = walkProdVec C φ g (k + 1) y := rfl

/-- **Product Expectation Identity (`walkExpect_prod_eq_sum`):**
For every `k : ℕ` and step weight sequence `g : ℕ → Fin n → ℝ`,
`𝔼[∏ i : Fin (k + 1), g i (p i)] = ∑ y, walkProdVec C φ g k y`. -/
theorem walkExpect_prod_eq_sum {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ)
    (g : ℕ → Fin n → ℝ) (k : ℕ) :
    walkExpect C φ (k + 1) (fun p => ∏ i : Fin (k + 1), g i (p i)) =
      ∑ y : Fin n, walkProdVec C φ g k y := by
  unfold walkExpect
  calc ∑ p : Fin (k + 1) → Fin n, walkWeight C φ (k + 1) p * ∏ i : Fin (k + 1), g i (p i)
      = ∑ p : Fin (k + 1) → Fin n, ∑ y : Fin n,
          if p (Fin.last k) = y then
            walkWeight C φ (k + 1) p * ∏ i : Fin (k + 1), g i (p i)
          else 0 := by
          refine Finset.sum_congr rfl fun p _ => by simp
    _ = ∑ y : Fin n, ∑ p : Fin (k + 1) → Fin n,
          if p (Fin.last k) = y then
            walkWeight C φ (k + 1) p * ∏ i : Fin (k + 1), g i (p i)
          else 0 := Finset.sum_comm
    _ = ∑ y : Fin n, walkProdVec C φ g k y := by
          refine Finset.sum_congr rfl fun y _ => walkProdVec_last_sum C φ g k y

/-- Total walk mass equals `1` when `φ` is a probability distribution. -/
theorem walkWeight_sum_eq_one {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ) :
    ∀ t : ℕ, ∑ p : Fin t → Fin n, walkWeight C φ t p = 1
  | 0 => by
      have : Fintype.card (Fin 0 → Fin n) = 1 := by simp
      simp [walkWeight]
  | k + 1 => by
      have h1 : (∑ p : Fin (k + 1) → Fin n, walkWeight C φ (k + 1) p) =
          walkExpect C φ (k + 1) (fun p => ∏ i : Fin (k + 1), (fun _ _ => (1 : ℝ)) i (p i)) := by
        simp [walkExpect]
      rw [h1, walkExpect_prod_eq_sum C φ (fun _ _ => (1 : ℝ)) k]
      have hvec : ∀ m : ℕ, walkProdVec C φ (fun _ _ => (1 : ℝ)) m = φ ᵥ* C.mat ^ m := by
        intro m
        induction m with
        | zero => ext j; simp [walkProdVec]
        | succ m ih =>
            ext j
            simp only [walkProdVec, mul_one, ih, pow_succ, ← Matrix.vecMul_vecMul]
      rw [hvec k]
      have hs := (C.pow k).sum_vecMul φ
      change ∑ j : Fin n, (φ ᵥ* C.mat ^ k) j = ∑ i : Fin n, φ i at hs
      rw [hs, hφ.2]

/-- Marginal distribution identity: step `m < t` of a walk starting from `φ` has distribution
`φ ᵥ* M ^ m`. -/
theorem walkProb_coord_eq_vecMul_pow {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ)
    {t : ℕ} {m : ℕ} (hm : m < t) (y : Fin n) :
    walkProb C φ t (fun p => p ⟨m, hm⟩ = y) = (φ ᵥ* C.mat ^ m) y := by
  induction t generalizing m with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
      · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · omega
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
          have hwalk_step :
              walkProb C φ (k' + 2) (fun p => p ⟨m, hm⟩ = y) =
                walkProb C φ (k' + 1) (fun q => q ⟨m, hm'⟩ = y) := by
            unfold walkProb walkExpect
            have hbij : ∀ p : Fin (k' + 2) → Fin n,
                walkWeight C φ (k' + 2) p * (if p ⟨m, hm⟩ = y then (1 : ℝ) else 0) =
                walkWeight C φ (k' + 1) (snocEquiv n k' p).1 *
                  C.mat ((snocEquiv n k' p).1 (Fin.last k')) (snocEquiv n k' p).2 *
                  (if (snocEquiv n k' p).1 ⟨m, hm'⟩ = y then (1 : ℝ) else 0) := by
              intro p
              have h1 : (snocEquiv n k' p).1 = Fin.init p := rfl
              have h2 : (snocEquiv n k' p).2 = p (Fin.last (k' + 1)) := rfl
              rw [h1, h2]
              have hp_self : finSnoc (Fin.init p) (p (Fin.last (k' + 1))) = p := Fin.snoc_init_self p
              have hm_cast : (⟨m, hm⟩ : Fin (k' + 2)) = (⟨m, hm'⟩ : Fin (k' + 1)).castSucc :=
                Fin.ext rfl
              have hp_m : p ⟨m, hm⟩ = (Fin.init p) ⟨m, hm'⟩ := by
                conv_lhs => rw [← hp_self]
                dsimp only [finSnoc]
                rw [hm_cast, Fin.snoc_castSucc]
              simp only [hp_m]
              have hw_eq : walkWeight C φ (k' + 2) p =
                  walkWeight C φ (k' + 1) (Fin.init p) *
                    C.mat (Fin.init p (Fin.last k')) (p (Fin.last (k' + 1))) := by
                conv_lhs => rw [← hp_self, walkWeight_snoc]
              rw [hw_eq]
            rw [Fintype.sum_equiv (snocEquiv n k')
              (fun p => walkWeight C φ (k' + 2) p * (if p ⟨m, hm⟩ = y then (1 : ℝ) else 0))
              (fun qx => walkWeight C φ (k' + 1) qx.1 * C.mat (qx.1 (Fin.last k')) qx.2 *
                (if qx.1 ⟨m, hm'⟩ = y then (1 : ℝ) else 0))
              hbij]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q _ => ?_
            calc ∑ x : Fin n, walkWeight C φ (k' + 1) q * C.mat (q (Fin.last k')) x *
                  (if q ⟨m, hm'⟩ = y then (1 : ℝ) else 0)
                = (walkWeight C φ (k' + 1) q * (if q ⟨m, hm'⟩ = y then (1 : ℝ) else 0)) *
                    ∑ x : Fin n, C.mat (q (Fin.last k')) x := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => by ring
              _ = walkWeight C φ (k' + 1) q * (if q ⟨m, hm'⟩ = y then (1 : ℝ) else 0) := by
                  rw [C.row_sum, mul_one]
          exact hwalk_step.trans (ih hm')
      · have heq : walkProb C φ (m + 1) (fun p => p ⟨m, hm⟩ = y) =
            walkExpect C φ (m + 1)
              (fun p => ∏ i : Fin (m + 1),
                (fun i' z => if i' = m then (if z = y then (1 : ℝ) else 0) else 1) i (p i)) := by
          unfold walkProb walkExpect
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          dsimp only
          rw [Finset.prod_eq_single (Fin.last m)]
          · simp [Fin.last]
          · intro j _ hj
            have hjne : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
            simp [hjne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heq, walkExpect_prod_eq_sum C φ
          (fun i z => if i = m then (if z = y then (1 : ℝ) else 0) else 1) m]
        have hvec : ∀ m' : ℕ, m' ≤ m →
            walkProdVec C φ (fun i z =>
              if i = m then (if z = y then (1 : ℝ) else 0) else 1) m' =
            if m' < m then φ ᵥ* C.mat ^ m' else
              fun z => if z = y then (φ ᵥ* C.mat ^ m) y else 0 := by
          intro m' hm'
          induction m' with
          | zero =>
              by_cases h0 : 0 < m
              · simp only [walkProdVec, h0, ↓reduceIte, h0.ne, pow_zero, Matrix.vecMul_one, mul_one]
              · have hm0 : m = 0 := by omega
                subst hm0
                ext z
                simp only [walkProdVec, lt_irrefl, ↓reduceIte, pow_zero, Matrix.vecMul_one]
                split_ifs with hz
                · rw [hz, mul_one]
                · rw [mul_zero]
          | succ m'' ihm =>
              have ihm' := ihm (by omega)
              have hm''_lt : m'' < m := by omega
              simp only [hm''_lt, ↓reduceIte] at ihm'
              by_cases hlt : m'' + 1 < m
              · simp only [walkProdVec, ihm', hlt, ↓reduceIte, hlt.ne, mul_one, pow_succ,
                  ← Matrix.vecMul_vecMul]
              · have hmeq : m'' + 1 = m := by omega
                subst hmeq
                ext z
                simp only [walkProdVec, lt_irrefl, ↓reduceIte, ihm', pow_succ,
                  ← Matrix.vecMul_vecMul]
                split_ifs with hz
                · rw [hz, mul_one]
                · rw [mul_zero]
        have hv := hvec m le_rfl
        simp only [lt_irrefl m, ↓reduceIte] at hv
        rw [hv]
        simp

/-! ## Section 3: Diagonal Exponential Operators (`Lemma 3.4` & `Lemma B.1`) -/

/-- Pointwise exponential weight operator `(stepOp f s v)_j = v_j * exp (s * f_j)`. -/
noncomputable def stepOp {n : ℕ} (f : Fin n → ℝ) (s : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun j => v j * Real.exp (s * f j)

/-- Linearity (`+`) of `stepOp`. -/
theorem stepOp_add {n : ℕ} (f : Fin n → ℝ) (s : ℝ) (u v : Fin n → ℝ) :
    stepOp f s (u + v) = stepOp f s u + stepOp f s v := by
  ext j
  simp only [stepOp, Pi.add_apply]
  ring

/-- Homogeneity (`•`) of `stepOp`. -/
theorem stepOp_smul {n : ℕ} (f : Fin n → ℝ) (s c : ℝ) (u : Fin n → ℝ) :
    stepOp f s (c • u) = c • stepOp f s u := by
  ext j
  simp only [stepOp, Pi.smul_apply, smul_eq_mul]
  ring

/-- Nonnegativity preservation of `stepOp`. -/
theorem stepOp_nonneg {n : ℕ} (f : Fin n → ℝ) (s : ℝ) {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    ∀ j, 0 ≤ stepOp f s v j := fun j => mul_nonneg (hv j) (Real.exp_pos _).le

private theorem piNorm_par_stepOp_diff_orthog {n : ℕ} (C : MarkovChain n) {M μ : ℝ}
    (d : Fin n → ℝ) (hd_sq : ∑ j : Fin n, C.stat j * d j ^ 2 ≤ M ^ 2 * μ)
    (hM0 : 0 ≤ M) (hμ0 : 0 ≤ μ) :
    piNorm C.stat (piPerp C.stat (fun j => C.stat j * (1 + d j))) ≤ M * Real.sqrt μ ∧
    ∀ u : Fin n → ℝ, piInner C.stat u C.stat = 0 →
      piNorm C.stat (piPar C.stat (fun j => u j * (1 + d j))) ≤
        M * Real.sqrt μ * piNorm C.stat u := by
  let diff : Fin n → ℝ := fun j => C.stat j * d j
  have hdiff_norm_sq : piInner C.stat diff diff ≤ (M * Real.sqrt μ) ^ 2 := by
    calc piInner C.stat diff diff
        = ∑ j : Fin n, C.stat j * d j ^ 2 := by
          unfold piInner diff
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : C.stat j ≠ 0 := (C.stat_pos j).ne'
          field_simp [hj]
      _ ≤ M ^ 2 * μ := hd_sq
      _ = (M * Real.sqrt μ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hμ0]
  have hdiff_norm : piNorm C.stat diff ≤ M * Real.sqrt μ := by
    calc piNorm C.stat diff
        = Real.sqrt (piInner C.stat diff diff) := rfl
      _ ≤ Real.sqrt ((M * Real.sqrt μ) ^ 2) := Real.sqrt_le_sqrt hdiff_norm_sq
      _ = M * Real.sqrt μ := Real.sqrt_sq (mul_nonneg hM0 (Real.sqrt_nonneg _))
  refine ⟨?_, ?_⟩
  · have hvec : (fun j => C.stat j * (1 + d j)) = C.stat + diff := by
      ext j; simp only [Pi.add_apply, diff]; ring
    have hpi_perp : piPerp C.stat C.stat = 0 := by
      simpa only [one_smul] using (C.piPar_piPerp_smul_stat 1).2
    rw [hvec, piPerp_add, hpi_perp, zero_add]
    exact (C.piNorm_par_perp_le diff).2.trans hdiff_norm
  · intro u hu
    have hpar_eq : piNorm C.stat (piPar C.stat (fun j => u j * (1 + d j))) =
        |piInner C.stat u diff| := by
      rw [C.piNorm_par]
      have hsum_u : ∑ j : Fin n, u j = 0 := by
        rw [← piInner_stat_right C.stat_pos, hu]
      have hsum_eq : ∑ j : Fin n, u j * (1 + d j) = piInner C.stat u diff := by
        calc ∑ j : Fin n, u j * (1 + d j)
            = ∑ j : Fin n, u j + ∑ j : Fin n, u j * d j := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin n, u j * diff j / C.stat j := by
              rw [hsum_u, zero_add]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj : C.stat j ≠ 0 := (C.stat_pos j).ne'
              dsimp only [diff]
              field_simp [hj]
          _ = piInner C.stat u diff := rfl
      rw [hsum_eq]
    rw [hpar_eq]
    calc |piInner C.stat u diff|
        ≤ piNorm C.stat u * piNorm C.stat diff := abs_piInner_le C.stat_pos u diff
      _ ≤ piNorm C.stat u * (M * Real.sqrt μ) :=
          mul_le_mul_of_nonneg_left hdiff_norm (piNorm_nonneg _ _)
      _ = M * Real.sqrt μ * piNorm C.stat u := by ring

/-- **`CLLM '12` Lemma 3.4 (`lem:P-operator`, positive `r ≥ 0`):**
For `0 ≤ r`, `0 ≤ f j ≤ 1`, and `μ = ∑ j, π j * f j`:
1. `‖(π P)^∥‖_π ≤ 1 + (e^r - 1) μ`;
2. `‖(π P)^⊥‖_π ≤ (e^r - 1) √μ`;
3. `∀ y ⊥ π, ‖(y P)^∥‖_π ≤ (e^r - 1) √μ ‖y‖_π`;
4. `∀ y ⊥ π, ‖(y P)^⊥‖_π ≤ e^r ‖y‖_π`. -/
theorem lemma_3_4_P_operator {n : ℕ} (C : MarkovChain n) {f : Fin n → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) :
    let μ := ∑ j : Fin n, C.stat j * f j
    let y := Real.exp r - 1
    piNorm C.stat (piPar C.stat (stepOp f r C.stat)) ≤ 1 + y * μ ∧
    piNorm C.stat (piPerp C.stat (stepOp f r C.stat)) ≤ y * Real.sqrt μ ∧
    ∀ u : Fin n → ℝ, piInner C.stat u C.stat = 0 →
      piNorm C.stat (piPar C.stat (stepOp f r u)) ≤ y * Real.sqrt μ * piNorm C.stat u ∧
      piNorm C.stat (piPerp C.stat (stepOp f r u)) ≤ Real.exp r * piNorm C.stat u := by
  dsimp only
  set μ := ∑ j : Fin n, C.stat j * f j
  set y := Real.exp r - 1
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Real.one_le_exp hr0)
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun j _ => mul_nonneg (C.stat_nonneg j) (hf j).1
  let d : Fin n → ℝ := fun j => Real.exp (r * f j) - 1
  have hd_bnd : ∀ j : Fin n, 0 ≤ d j ∧ d j ≤ y * f j := fun j => by
    have hge : 1 ≤ Real.exp (r * f j) := Real.one_le_exp (mul_nonneg hr0 (hf j).1)
    have hle := exp_mul_le_linear (s := r) (hf j).1 (hf j).2
    dsimp only [d]
    constructor <;> linarith
  have hd_sq : ∑ j : Fin n, C.stat j * d j ^ 2 ≤ y ^ 2 * μ := by
    calc ∑ j : Fin n, C.stat j * d j ^ 2
        ≤ ∑ j : Fin n, C.stat j * (y ^ 2 * f j) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (C.stat_nonneg j)
          have h1 : d j ^ 2 ≤ (y * f j) ^ 2 :=
            pow_le_pow_left₀ (hd_bnd j).1 (hd_bnd j).2 2
          have h2 : f j ^ 2 ≤ f j := by nlinarith [(hf j).1, (hf j).2]
          calc d j ^ 2 ≤ y ^ 2 * f j ^ 2 := by linarith [show (y * f j) ^ 2 = y ^ 2 * f j ^ 2 by ring]
            _ ≤ y ^ 2 * f j := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = ∑ j : Fin n, y ^ 2 * (C.stat j * f j) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = y ^ 2 * μ := by rw [← Finset.mul_sum]
  have hstep_eq : ∀ v : Fin n → ℝ, stepOp f r v = fun j => v j * (1 + d j) := fun v => by
    ext j; simp only [stepOp, d]; ring
  obtain ⟨hperp, hpar_u⟩ := piNorm_par_stepOp_diff_orthog C d hd_sq hy0 hμ0
  have hstat_par : piNorm C.stat (piPar C.stat (stepOp f r C.stat)) ≤ 1 + y * μ := by
    rw [C.piNorm_par_of_nonneg (stepOp_nonneg f r C.stat_nonneg)]
    calc ∑ j : Fin n, stepOp f r C.stat j
        ≤ ∑ j : Fin n, C.stat j * (1 + y * f j) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (exp_mul_le_linear (hf j).1 (hf j).2) (C.stat_nonneg j)
      _ = ∑ j : Fin n, C.stat j + y * ∑ j : Fin n, C.stat j * f j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 1 + y * μ := by rw [C.stat_sum]
  refine ⟨hstat_par, ?_, fun u hu => ⟨?_, ?_⟩⟩
  · simpa [hstep_eq C.stat] using hperp
  · simpa [hstep_eq u] using hpar_u u hu
  · have hnorm_le : piNorm C.stat (stepOp f r u) ≤ Real.exp r * piNorm C.stat u := by
      have hsq : piInner C.stat (stepOp f r u) (stepOp f r u) ≤
          Real.exp r ^ 2 * piInner C.stat u u := by
        calc piInner C.stat (stepOp f r u) (stepOp f r u)
            = ∑ j : Fin n, (u j * u j / C.stat j) * Real.exp (r * f j) ^ 2 := by
              unfold piInner stepOp
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : Fin n, (u j * u j / C.stat j) * Real.exp r ^ 2 := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
                (div_nonneg (mul_self_nonneg _) (C.stat_pos j).le)
              exact pow_le_pow_left₀ (Real.exp_pos _).le
                (Real.exp_le_exp.mpr (by nlinarith [(hf j).2])) 2
          _ = Real.exp r ^ 2 * piInner C.stat u u := by
              rw [← Finset.sum_mul, mul_comm]; rfl
      calc piNorm C.stat (stepOp f r u)
          = Real.sqrt (piInner C.stat (stepOp f r u) (stepOp f r u)) := rfl
        _ ≤ Real.sqrt (Real.exp r ^ 2 * piInner C.stat u u) := Real.sqrt_le_sqrt hsq
        _ = Real.exp r * piNorm C.stat u := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]; rfl
    exact (C.piNorm_par_perp_le _).2.trans hnorm_le

/-- **`CLLM '12` Appendix B Lemma B.1 (`lem:ndop`, negative `-r`):**
For `0 ≤ r`, `0 ≤ f j ≤ 1`, and `μ = ∑ j, π j * f j`:
1. `‖(π P)^∥‖_π ≤ 1 - r μ + (r^2 / 2) μ`;
2. `‖(π P)^⊥‖_π ≤ r √μ`;
3. `∀ y ⊥ π, ‖(y P)^∥‖_π ≤ r √μ ‖y‖_π`;
4. `∀ y ⊥ π, ‖(y P)^⊥‖_π ≤ ‖y‖_π`. -/
theorem lemma_B_1_ndop {n : ℕ} (C : MarkovChain n) {f : Fin n → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) :
    let μ := ∑ j : Fin n, C.stat j * f j
    piNorm C.stat (piPar C.stat (stepOp f (-r) C.stat)) ≤ 1 - r * μ + (r ^ 2 / 2) * μ ∧
    piNorm C.stat (piPerp C.stat (stepOp f (-r) C.stat)) ≤ r * Real.sqrt μ ∧
    ∀ u : Fin n → ℝ, piInner C.stat u C.stat = 0 →
      piNorm C.stat (piPar C.stat (stepOp f (-r) u)) ≤ r * Real.sqrt μ * piNorm C.stat u ∧
      piNorm C.stat (piPerp C.stat (stepOp f (-r) u)) ≤ piNorm C.stat u := by
  dsimp only
  set μ := ∑ j : Fin n, C.stat j * f j
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun j _ => mul_nonneg (C.stat_nonneg j) (hf j).1
  let d : Fin n → ℝ := fun j => Real.exp (-r * f j) - 1
  have hd_bnd : ∀ j : Fin n, |d j| ≤ r * f j := fun j => by
    have hnonpos : Real.exp (-r * f j) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [(hf j).1])
    have hlow : 1 - r * f j ≤ Real.exp (-r * f j) := by
      linarith [Real.add_one_le_exp (-r * f j)]
    dsimp only [d]
    rw [abs_of_nonpos (sub_nonpos.mpr hnonpos)]
    linarith
  have hd_sq : ∑ j : Fin n, C.stat j * d j ^ 2 ≤ r ^ 2 * μ := by
    calc ∑ j : Fin n, C.stat j * d j ^ 2
        ≤ ∑ j : Fin n, C.stat j * (r ^ 2 * f j) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (C.stat_nonneg j)
          have h1 : d j ^ 2 ≤ (r * f j) ^ 2 := by
            rw [← sq_abs (d j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hd_bnd j) 2
          have h2 : f j ^ 2 ≤ f j := by nlinarith [(hf j).1, (hf j).2]
          calc d j ^ 2 ≤ r ^ 2 * f j ^ 2 := by linarith [show (r * f j) ^ 2 = r ^ 2 * f j ^ 2 by ring]
            _ ≤ r ^ 2 * f j := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = ∑ j : Fin n, r ^ 2 * (C.stat j * f j) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = r ^ 2 * μ := by rw [← Finset.mul_sum]
  have hstep_eq : ∀ v : Fin n → ℝ, stepOp f (-r) v = fun j => v j * (1 + d j) := fun v => by
    ext j; simp only [stepOp, d]; ring
  obtain ⟨hperp, hpar_u⟩ := piNorm_par_stepOp_diff_orthog C d hd_sq hr0 hμ0
  have hstat_par : piNorm C.stat (piPar C.stat (stepOp f (-r) C.stat)) ≤
      1 - r * μ + (r ^ 2 / 2) * μ := by
    rw [C.piNorm_par_of_nonneg (stepOp_nonneg f (-r) C.stat_nonneg)]
    calc ∑ j : Fin n, stepOp f (-r) C.stat j
        ≤ ∑ j : Fin n, C.stat j * (1 - r * f j + (r ^ 2 / 2) * f j) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (C.stat_nonneg j)
          have hle := exp_neg_le_one_sub_add_half_sq (mul_nonneg hr0 (hf j).1)
          have hfj2 : f j ^ 2 ≤ f j := by nlinarith [(hf j).1, (hf j).2]
          have : (r * f j) ^ 2 / 2 ≤ (r ^ 2 / 2) * f j := by
            linarith [show (r * f j) ^ 2 / 2 = (r ^ 2 / 2) * f j ^ 2 by ring,
              mul_le_mul_of_nonneg_left hfj2 (show (0 : ℝ) ≤ r ^ 2 / 2 by positivity)]
          linarith [show Real.exp (-r * f j) = Real.exp (-(r * f j)) by ring_nf]
      _ = ∑ j : Fin n, C.stat j - r * ∑ j : Fin n, C.stat j * f j +
            (r ^ 2 / 2) * ∑ j : Fin n, C.stat j * f j := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 1 - r * μ + (r ^ 2 / 2) * μ := by rw [C.stat_sum]
  refine ⟨hstat_par, ?_, fun u hu => ⟨?_, ?_⟩⟩
  · simpa [hstep_eq C.stat] using hperp
  · simpa [hstep_eq u] using hpar_u u hu
  · have hnorm_le : piNorm C.stat (stepOp f (-r) u) ≤ piNorm C.stat u := by
      have hsq : piInner C.stat (stepOp f (-r) u) (stepOp f (-r) u) ≤ piInner C.stat u u := by
        calc piInner C.stat (stepOp f (-r) u) (stepOp f (-r) u)
            = ∑ j : Fin n, (u j * u j / C.stat j) * Real.exp (-r * f j) ^ 2 := by
              unfold piInner stepOp
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : Fin n, (u j * u j / C.stat j) * 1 := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
                (div_nonneg (mul_self_nonneg _) (C.stat_pos j).le)
              have hexp : Real.exp (-r * f j) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [(hf j).1])
              nlinarith [Real.exp_pos (-r * f j)]
          _ = piInner C.stat u u := by simp [piInner]
      exact Real.sqrt_le_sqrt hsq
    exact (C.piNorm_par_perp_le _).2.trans hnorm_le

/-! ## Section 4: Unified Lyapunov Step Recurrence (Shared Across `Claim 3.2` & `Claim B.1`) -/

private theorem one_le_prod_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

private theorem geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ρ ^ k ≤ 1 / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [le_div_iff₀ h1mρ]
  have hmul : (∑ k ∈ Finset.range m, ρ ^ k) * (1 - ρ) = 1 - ρ ^ m :=
    geom_sum_mul_neg ρ m
  rw [hmul]
  linarith [pow_nonneg hρ0 m]

/-- **Shared Normalized Step Recurrence (`step_recurrence_bound`):**
For any normalized step-dependent system (`U i, V i, d i ≥ 0`, `0 ≤ ρ < 1`) satisfying
`U i ≤ U (i - 1) + d i * V (i - 1)` and `V i ≤ d i * U (i - 1) + ρ * V (i - 1)` for `i ≥ 1`,
and any `M0 ≥ U 0`, `Dmax` with `∀ i ∈ Icc 1 K, d i ≤ Dmax`, the Lyapunov potential
`L i = U i + Z i / (2 * (1 - ρ))` establishes
`U K ≤ (M0 + V 0 * (Dmax / (1 - ρ))) * Real.exp ((∑ j ∈ Icc 1 K, d j ^ 2) / (1 - ρ))`. -/
private theorem step_recurrence_bound (U V d : ℕ → ℝ) (ρ M0 Dmax : ℝ) (K : ℕ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hU0 : ∀ i, 0 ≤ U i) (hV0 : ∀ i, 0 ≤ V i) (hd0 : ∀ i, 0 ≤ d i)
    (hUM : U 0 ≤ M0) (hDmax : 0 ≤ Dmax) (hd_le : ∀ j ∈ Finset.Icc 1 K, d j ≤ Dmax)
    (hstepU : ∀ i, 1 ≤ i → U i ≤ U (i - 1) + d i * V (i - 1))
    (hstepV : ∀ i, 1 ≤ i → V i ≤ d i * U (i - 1) + ρ * V (i - 1)) :
    U K ≤ (M0 + V 0 * (Dmax / (1 - ρ))) *
      Real.exp ((∑ j ∈ Finset.Icc 1 K, d j ^ 2) / (1 - ρ)) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let S : ℕ → ℝ := fun i => ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * d j * U (j - 1)
  let Z : ℕ → ℝ := fun i => ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * d j ^ 2 * U (j - 1)
  have hS0 : S 0 = 0 := by simp [S]
  have hZ0 : Z 0 = 0 := by simp [Z]
  have hZ_nonneg : ∀ i, 0 ≤ Z i := fun i => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)) (hU0 _)
  have hS_succ : ∀ i, S (i + 1) = ρ * S i + d (i + 1) * U i := by
    intro i
    dsimp only [S]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1), Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ i := (Finset.mem_Icc.mp hj).2
    rw [show i + 1 - j = (i - j) + 1 by omega, pow_succ']
    ring
  have hZ_succ : ∀ i, Z (i + 1) = ρ * Z i + d (i + 1) ^ 2 * U i := by
    intro i
    dsimp only [Z]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1), Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ i := (Finset.mem_Icc.mp hj).2
    rw [show i + 1 - j = (i - j) + 1 by omega, pow_succ']
    ring
  have hV_unroll : ∀ i, V i ≤ ρ ^ i * V 0 + S i := by
    intro i
    induction i with
    | zero => simp [hS0]
    | succ i ih =>
        calc V (i + 1)
            ≤ d (i + 1) * U i + ρ * V i := hstepV (i + 1) (by omega)
          _ ≤ d (i + 1) * U i + ρ * (ρ ^ i * V 0 + S i) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hρ0)
          _ = ρ ^ (i + 1) * V 0 + (ρ * S i + d (i + 1) * U i) := by rw [pow_succ']; ring
          _ = ρ ^ (i + 1) * V 0 + S (i + 1) := by rw [hS_succ]
  let w : ℝ := 1 / (2 * (1 - ρ))
  have hw0 : 0 ≤ w := div_nonneg zero_le_one (by linarith)
  let L : ℕ → ℝ := fun i => U i + w * Z i
  let M : ℕ → ℝ := Nat.rec M0 (fun i prev =>
    (1 + d (i + 1) ^ 2 / (1 - ρ)) * prev + d (i + 1) * ρ ^ i * V 0)
  have hM0_nonneg : 0 ≤ M 0 := (hU0 0).trans hUM
  have hM_nonneg : ∀ i, 0 ≤ M i := by
    intro i
    induction i with
    | zero => exact hM0_nonneg
    | succ i ih =>
        dsimp only [M]
        refine add_nonneg (mul_nonneg (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) h1mρ.le)) ih)
          (mul_nonneg (mul_nonneg (hd0 _) (pow_nonneg hρ0 _)) (hV0 0))
  have hM_mono : ∀ a b, a ≤ b → M a ≤ M b := by
    intro a b hab
    induction b with
    | zero =>
        have : a = 0 := by omega
        subst this; exact le_rfl
    | succ b ih =>
        rcases Nat.le_succ_iff.mp hab with hle | rfl
        · have hb_le : M b ≤ M (b + 1) := by
            dsimp only [M]
            have h1 : 1 ≤ 1 + d (b + 1) ^ 2 / (1 - ρ) :=
              le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h1mρ.le)
            have h2 : M b ≤ (1 + d (b + 1) ^ 2 / (1 - ρ)) * M b :=
              le_mul_of_one_le_left (hM_nonneg b) h1
            linarith [mul_nonneg (mul_nonneg (hd0 (b + 1)) (pow_nonneg hρ0 b)) (hV0 0)]
          exact (ih hle).trans hb_le
        · exact le_rfl
  have hLM : ∀ i, L i ≤ M i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        rcases i with _ | i
        · simpa [L, M, hZ0] using hUM
        · have hU_le_M : ∀ j ≤ i, U j ≤ M i := fun j hj => by
            have hLj := ih j (by omega)
            have hUj_Lj : U j ≤ L j := le_add_of_nonneg_right (mul_nonneg hw0 (hZ_nonneg j))
            exact (hUj_Lj.trans hLj).trans (hM_mono j i hj)
          have hGeom_U : ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * U (j - 1) ≤ M i / (1 - ρ) := by
            calc ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * U (j - 1)
                ≤ ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * M i := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj_le : j - 1 ≤ i := by
                    have := (Finset.mem_Icc.mp hj).2
                    omega
                  exact mul_le_mul_of_nonneg_left (hU_le_M (j - 1) hj_le) (pow_nonneg hρ0 _)
              _ = (∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j)) * M i := by rw [Finset.sum_mul]
              _ ≤ (1 / (1 - ρ)) * M i := by
                  refine mul_le_mul_of_nonneg_right ?_ (hM_nonneg i)
                  have hsum_eq : ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) =
                      ∑ k ∈ Finset.range i, ρ ^ k := by
                    refine Finset.sum_bij (fun j _ => i - j) ?_ ?_ ?_ ?_
                    · intro j hj
                      rw [Finset.mem_Icc] at hj
                      rw [Finset.mem_range]
                      omega
                    · intro j₁ hj₁ j₂ hj₂ h
                      rw [Finset.mem_Icc] at hj₁ hj₂
                      omega
                    · intro k hk
                      rw [Finset.mem_range] at hk
                      exact ⟨i - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                    · intro _ _; rfl
                  rw [hsum_eq]
                  exact geom_sum_le_inv_one_sub hρ0 hρ1 i
              _ = M i / (1 - ρ) := by ring
          have hdS : d (i + 1) * S i ≤
              (d (i + 1) ^ 2 / (2 * (1 - ρ))) * M i + (1 / 2) * Z i := by
            dsimp only [S, Z]
            rw [Finset.mul_sum]
            calc ∑ j ∈ Finset.Icc 1 i, d (i + 1) * (ρ ^ (i - j) * d j * U (j - 1))
                ≤ ∑ j ∈ Finset.Icc 1 i,
                    ((1 / 2) * d (i + 1) ^ 2 * (ρ ^ (i - j) * U (j - 1)) +
                      (1 / 2) * (ρ ^ (i - j) * d j ^ 2 * U (j - 1))) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have hsq : d (i + 1) * d j ≤ (1 / 2) * d (i + 1) ^ 2 + (1 / 2) * d j ^ 2 := by
                    nlinarith [sq_nonneg (d (i + 1) - d j)]
                  have hm := mul_le_mul_of_nonneg_right hsq
                    (mul_nonneg (pow_nonneg hρ0 (i - j)) (hU0 (j - 1)))
                  linarith [show d (i + 1) * (ρ ^ (i - j) * d j * U (j - 1)) =
                    (d (i + 1) * d j) * (ρ ^ (i - j) * U (j - 1)) by ring,
                    show ((1 / 2) * d (i + 1) ^ 2 + (1 / 2) * d j ^ 2) *
                      (ρ ^ (i - j) * U (j - 1)) =
                      (1 / 2) * d (i + 1) ^ 2 * (ρ ^ (i - j) * U (j - 1)) +
                        (1 / 2) * (ρ ^ (i - j) * d j ^ 2 * U (j - 1)) by ring]
              _ = (1 / 2) * d (i + 1) ^ 2 * (∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * U (j - 1)) +
                    (1 / 2) * ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * d j ^ 2 * U (j - 1) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ ≤ (1 / 2) * d (i + 1) ^ 2 * (M i / (1 - ρ)) +
                    (1 / 2) * ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * d j ^ 2 * U (j - 1) :=
                  add_le_add (mul_le_mul_of_nonneg_left hGeom_U (by positivity)) le_rfl
              _ = (d (i + 1) ^ 2 / (2 * (1 - ρ))) * M i +
                    (1 / 2) * ∑ j ∈ Finset.Icc 1 i, ρ ^ (i - j) * d j ^ 2 * U (j - 1) := by
                  field_simp [h1mρ.ne']
          have hLi := ih i (by omega)
          have hUi := hU_le_M i le_rfl
          have hstep_Ui : U (i + 1) ≤ U i + d (i + 1) * V i := by
            have h := hstepU (i + 1) (by omega)
            simpa only [Nat.add_sub_cancel] using h
          calc L (i + 1)
              = U (i + 1) + w * Z (i + 1) := rfl
            _ ≤ (U i + d (i + 1) * V i) + w * (ρ * Z i + d (i + 1) ^ 2 * U i) := by
                rw [hZ_succ]
                exact add_le_add hstep_Ui le_rfl
            _ ≤ (U i + d (i + 1) * (ρ ^ i * V 0 + S i)) +
                  w * (ρ * Z i + d (i + 1) ^ 2 * M i) := by
                refine add_le_add ?_ ?_
                · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV_unroll i) (hd0 _))
                · exact mul_le_mul_of_nonneg_left
                    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hUi (sq_nonneg _))) hw0
            _ ≤ (U i + w * Z i) + (1 / 2 - w * (1 - ρ)) * Z i +
                  (d (i + 1) ^ 2 / (2 * (1 - ρ)) + w * d (i + 1) ^ 2) * M i +
                  d (i + 1) * ρ ^ i * V 0 := by
                linarith [hdS]
            _ = L i + (d (i + 1) ^ 2 / (1 - ρ)) * M i + d (i + 1) * ρ ^ i * V 0 := by
                have hc1 : 1 / 2 - w * (1 - ρ) = 0 := by
                  dsimp only [w]; field_simp [h1mρ.ne']; ring
                have hc2 : d (i + 1) ^ 2 / (2 * (1 - ρ)) + w * d (i + 1) ^ 2 =
                    d (i + 1) ^ 2 / (1 - ρ) := by
                  dsimp only [w]; field_simp [h1mρ.ne']; ring
                rw [hc1, hc2, zero_mul, add_zero]
            _ ≤ M i + (d (i + 1) ^ 2 / (1 - ρ)) * M i + d (i + 1) * ρ ^ i * V 0 := by
                linarith
            _ = M (i + 1) := by dsimp only [M]; ring
  have hM_prod : ∀ k ≤ K, M k ≤
      (∏ j ∈ Finset.Icc 1 k, (1 + d j ^ 2 / (1 - ρ))) *
        (M0 + V 0 * ∑ j ∈ Finset.Icc 1 k, d j * ρ ^ (j - 1)) := by
    intro k hk
    induction k with
    | zero => simp [M]
    | succ k ih =>
        have hk' := ih (by omega)
        have ha : 1 ≤ 1 + d (k + 1) ^ 2 / (1 - ρ) :=
          le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h1mρ.le)
        have hprod_ge : 1 ≤ ∏ j ∈ Finset.Icc 1 (k + 1), (1 + d j ^ 2 / (1 - ρ)) :=
          one_le_prod_ge_one _ _ fun j _ => le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h1mρ.le)
        have hprod_succ :
            ∏ j ∈ Finset.Icc 1 (k + 1), (1 + d j ^ 2 / (1 - ρ)) =
              (1 + d (k + 1) ^ 2 / (1 - ρ)) *
                ∏ j ∈ Finset.Icc 1 k, (1 + d j ^ 2 / (1 - ρ)) := by
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), mul_comm]
        have hsum_succ :
            ∑ j ∈ Finset.Icc 1 (k + 1), d j * ρ ^ (j - 1) =
              (∑ j ∈ Finset.Icc 1 k, d j * ρ ^ (j - 1)) + d (k + 1) * ρ ^ k := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
          simp
        dsimp only [M]
        calc (1 + d (k + 1) ^ 2 / (1 - ρ)) * M k + d (k + 1) * ρ ^ k * V 0
            ≤ (1 + d (k + 1) ^ 2 / (1 - ρ)) *
                ((∏ j ∈ Finset.Icc 1 k, (1 + d j ^ 2 / (1 - ρ))) *
                  (M0 + V 0 * ∑ j ∈ Finset.Icc 1 k, d j * ρ ^ (j - 1))) +
                (∏ j ∈ Finset.Icc 1 (k + 1), (1 + d j ^ 2 / (1 - ρ))) *
                  (V 0 * (d (k + 1) * ρ ^ k)) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left hk' (zero_le_one.trans ha)
              · calc d (k + 1) * ρ ^ k * V 0
                    = 1 * (V 0 * (d (k + 1) * ρ ^ k)) := by ring
                  _ ≤ (∏ j ∈ Finset.Icc 1 (k + 1), (1 + d j ^ 2 / (1 - ρ))) *
                        (V 0 * (d (k + 1) * ρ ^ k)) :=
                      mul_le_mul_of_nonneg_right hprod_ge
                        (mul_nonneg (hV0 0) (mul_nonneg (hd0 _) (pow_nonneg hρ0 _)))
          _ = (∏ j ∈ Finset.Icc 1 (k + 1), (1 + d j ^ 2 / (1 - ρ))) *
                (M0 + V 0 * ∑ j ∈ Finset.Icc 1 (k + 1), d j * ρ ^ (j - 1)) := by
              rw [hprod_succ, hsum_succ]; ring
  have hUK_M : U K ≤ M K := (le_add_of_nonneg_right (mul_nonneg hw0 (hZ_nonneg K))).trans (hLM K)
  have htail_le : ∑ j ∈ Finset.Icc 1 K, d j * ρ ^ (j - 1) ≤ Dmax / (1 - ρ) := by
    calc ∑ j ∈ Finset.Icc 1 K, d j * ρ ^ (j - 1)
        ≤ ∑ j ∈ Finset.Icc 1 K, Dmax * ρ ^ (j - 1) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hd_le j hj) (pow_nonneg hρ0 _)
      _ = Dmax * ∑ j ∈ Finset.Icc 1 K, ρ ^ (j - 1) := by rw [← Finset.mul_sum]
      _ = Dmax * ∑ k ∈ Finset.range K, ρ ^ k := by
          congr 1
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
      _ ≤ Dmax * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hρ0 hρ1 K) hDmax
      _ = Dmax / (1 - ρ) := by ring
  have hprod_exp :
      ∏ j ∈ Finset.Icc 1 K, (1 + d j ^ 2 / (1 - ρ)) ≤
        Real.exp ((∑ j ∈ Finset.Icc 1 K, d j ^ 2) / (1 - ρ)) := by
    calc ∏ j ∈ Finset.Icc 1 K, (1 + d j ^ 2 / (1 - ρ))
        ≤ ∏ j ∈ Finset.Icc 1 K, Real.exp (d j ^ 2 / (1 - ρ)) :=
          prod_le_prod_nonneg _ _ _ (fun j _ => by positivity) fun j _ =>
            by linarith [Real.add_one_le_exp (d j ^ 2 / (1 - ρ))]
      _ = Real.exp (∑ j ∈ Finset.Icc 1 K, d j ^ 2 / (1 - ρ)) := by rw [Real.exp_sum]
      _ = Real.exp ((∑ j ∈ Finset.Icc 1 K, d j ^ 2) / (1 - ρ)) := by rw [← Finset.sum_div]
  have hpref_nonneg : 0 ≤ M0 + V 0 * ∑ j ∈ Finset.Icc 1 K, d j * ρ ^ (j - 1) :=
    add_nonneg hM0_nonneg (mul_nonneg (hV0 0) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hd0 _) (pow_nonneg hρ0 _)))
  calc U K ≤ M K := hUK_M
    _ ≤ (∏ j ∈ Finset.Icc 1 K, (1 + d j ^ 2 / (1 - ρ))) *
          (M0 + V 0 * ∑ j ∈ Finset.Icc 1 K, d j * ρ ^ (j - 1)) := hM_prod K le_rfl
    _ ≤ Real.exp ((∑ j ∈ Finset.Icc 1 K, d j ^ 2) / (1 - ρ)) *
          (M0 + V 0 * (Dmax / (1 - ρ))) := by
        refine mul_le_mul hprod_exp ?_ hpref_nonneg (Real.exp_pos _).le
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_le (hV0 0))
    _ = (M0 + V 0 * (Dmax / (1 - ρ))) * Real.exp ((∑ j ∈ Finset.Icc 1 K, d j ^ 2) / (1 - ρ)) := by
        ring

/-! ## Section 5: Repaired Spectral MGF & Multiplicative Chernoff Bounds -/

/-- **Repaired Step-Dependent `CLLM '12` Claim 3.2 (Upper MGF Bound, `[CLLM12-E1, E5]`):**
For any `C : MarkovChain n` with `λ := spectralExp C < 1`, any `IsProbDist φ`, any `t ≥ 1`,
any step-dependent `[0, 1]`-bounded functions `f : Fin t → Fin n → ℝ`, and ANY `0 ≤ r ≤ (1 - λ) / 18`,
`𝔼[exp (r ∑ i, f i (X_i))] ≤ 2 * ‖φ‖_π * exp ((r + 9 r^2 / (1 - λ)) * M_sum)`. -/
theorem claim_3_2_mgf_step_dep {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin t → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 - spectralExp C) / 18) :
    let lam := spectralExp C
    let M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
    walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f i (p i))) ≤
      2 * piNorm C.stat φ * Real.exp ((r + 9 * r ^ 2 / (1 - lam)) * M_sum) := by
  dsimp only
  set lam := spectralExp C
  have hlam0 : 0 ≤ lam := spectralExp_nonneg C
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam
  have hr1 : r ≤ 1 := hr.trans (by linarith)
  have hr18 : r ≤ 1 / 18 := hr.trans (by linarith)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
  let fnat : ℕ → Fin n → ℝ := fun i j => if h : i < k + 1 then f ⟨i, h⟩ j else 0
  have hfnat : ∀ i j, 0 ≤ fnat i j ∧ fnat i j ≤ 1 := fun i j => by
    dsimp only [fnat]; split_ifs with hi
    · exact hf ⟨i, hi⟩ j
    · exact ⟨le_rfl, zero_le_one⟩
  let g : ℕ → Fin n → ℝ := fun i j => Real.exp (r * fnat i j)
  have hg_pos : ∀ i j, 0 ≤ g i j := fun i j => (Real.exp_pos _).le
  have hexpect : walkExpect C φ (k + 1) (fun p => Real.exp (r * ∑ i : Fin (k + 1), f i (p i))) =
      ∑ j : Fin n, walkProdVec C φ g k j := by
    have heq : (fun p : Fin (k + 1) → Fin n =>
          Real.exp (r * ∑ i : Fin (k + 1), f i (p i))) =
        (fun p : Fin (k + 1) → Fin n => ∏ i : Fin (k + 1), g i (p i)) := by
      ext p
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [g, fnat]
      split_ifs with hlt
      · rfl
      · exact absurd i.isLt hlt
    rw [heq]
    exact walkExpect_prod_eq_sum C φ g k
  rw [hexpect]
  let y : ℝ := Real.exp r - 1
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Real.one_le_exp hr0)
  have hy_quad : y ≤ r + r ^ 2 := exp_sub_one_le_add_sq hr0 hr1
  have hy_lin : y ≤ (19 / 18) * r := by
    have hr_sq : r ^ 2 ≤ (1 / 18) * r := by nlinarith
    linarith
  have hy_cap : y ≤ 19 / 324 := by nlinarith
  have hexp_cap : Real.exp r ≤ 343 / 324 := by dsimp only [y] at hy_cap; linarith
  let μ : ℕ → ℝ := fun i => ∑ j : Fin n, C.stat j * fnat i j
  have hμ_bnd : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1 := fun i => by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (C.stat_nonneg j) (hfnat i j).1, ?_⟩
    calc ∑ j : Fin n, C.stat j * fnat i j
        ≤ ∑ j : Fin n, C.stat j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfnat i j).2 (C.stat_nonneg j)
      _ = 1 := by simp [C.stat_sum]
  let A : ℕ → ℝ := fun i => 1 + y * μ i
  let B : ℕ → ℝ := fun i => y * Real.sqrt (μ i)
  have hA1 : ∀ i, 1 ≤ A i := fun i => le_add_of_nonneg_right (mul_nonneg hy0 (hμ_bnd i).1)
  have hA_pos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le zero_lt_one (hA1 i)
  have hB0 : ∀ i, 0 ≤ B i := fun i => mul_nonneg hy0 (Real.sqrt_nonneg _)
  let α : ℕ → ℝ := fun i => piNorm C.stat (piPar C.stat (walkProdVec C φ g i))
  let β : ℕ → ℝ := fun i => piNorm C.stat (piPerp C.stat (walkProdVec C φ g i))
  have hα_sum : α k = ∑ j : Fin n, walkProdVec C φ g k j :=
    C.piNorm_par_of_nonneg (walkProdVec_nonneg C hφ.1 hg_pos k)
  rw [← hα_sum]
  let ρ : ℝ := Real.sqrt lam
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hlam0 hlam
  have h1mρ_lb : (1 - lam) / 2 ≤ 1 - ρ := half_one_sub_le_one_sub_sqrt hlam0 hlam
  have hstep_rec : ∀ i, 1 ≤ i →
      α i ≤ A i * α (i - 1) + B i * β (i - 1) ∧
      β i ≤ B i * α (i - 1) + ρ * β (i - 1) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_sub_one]
    have hm_vec : walkProdVec C φ g (m + 1) =
        α m • stepOp (fnat (m + 1)) r C.stat +
          stepOp (fnat (m + 1)) r (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat) := by
      have hpar_eq : piPar C.stat (walkProdVec C φ g m) = α m • C.stat := by
        unfold piPar
        have hm_sum := C.piNorm_par_of_nonneg (walkProdVec_nonneg C hφ.1 hg_pos m)
        rw [piInner_stat_right C.stat_pos, ← hm_sum]
      have hdecomp : walkProdVec C φ g m ᵥ* C.mat =
          α m • C.stat + (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat) := by
        calc walkProdVec C φ g m ᵥ* C.mat
            = (piPar C.stat (walkProdVec C φ g m) +
                piPerp C.stat (walkProdVec C φ g m)) ᵥ* C.mat := by
              rw [piPar_add_piPerp]
          _ = (α m • C.stat) ᵥ* C.mat + piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat := by
              rw [hpar_eq, Matrix.add_vecMul]
          _ = α m • C.stat + piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat := by
              rw [Matrix.smul_vecMul, C.stat_inv]
      change stepOp (fnat (m + 1)) r (walkProdVec C φ g m ᵥ* C.mat) = _
      rw [hdecomp, stepOp_add, stepOp_smul]
    obtain ⟨hL1, hL2, hLu⟩ := lemma_3_4_P_operator C (hfnat (m + 1)) hr0
    have hy_orth := C.piInner_vecMul_stat_of_orthog (C.piPerp_orthog (walkProdVec C φ g m)).1
    have hy_norm : piNorm C.stat (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat) ≤
        lam * β m :=
      piNorm_vecMul_le_spectralExp_mul C (C.piPerp_orthog (walkProdVec C φ g m)).1
    obtain ⟨hu_par, hu_perp⟩ := hLu _ hy_orth
    have hα0 : 0 ≤ α m := piNorm_nonneg _ _
    have hβ0 : 0 ≤ β m := piNorm_nonneg _ _
    refine ⟨?_, ?_⟩
    · calc α (m + 1)
          = piNorm C.stat (α m • piPar C.stat (stepOp (fnat (m + 1)) r C.stat) +
              piPar C.stat (stepOp (fnat (m + 1)) r
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) := by
              dsimp only [α]; rw [hm_vec, piPar_add, piPar_smul]
        _ ≤ piNorm C.stat (α m • piPar C.stat (stepOp (fnat (m + 1)) r C.stat)) +
              piNorm C.stat (piPar C.stat (stepOp (fnat (m + 1)) r
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ α m * A (m + 1) + B (m + 1) * (lam * β m) := by
              rw [piNorm_smul C.stat_pos, abs_of_nonneg hα0]
              exact add_le_add (mul_le_mul_of_nonneg_left hL1 hα0)
                (hu_par.trans (mul_le_mul_of_nonneg_left hy_norm (hB0 (m + 1))))
        _ ≤ A (m + 1) * α m + B (m + 1) * β m := by
              have hlam_le : B (m + 1) * (lam * β m) ≤ B (m + 1) * β m :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hβ0 (spectralExp_le_one C))
                  (hB0 (m + 1))
              linarith
    · calc β (m + 1)
          = piNorm C.stat (α m • piPerp C.stat (stepOp (fnat (m + 1)) r C.stat) +
              piPerp C.stat (stepOp (fnat (m + 1)) r
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) := by
              dsimp only [β]; rw [hm_vec, piPerp_add, piPerp_smul]
        _ ≤ piNorm C.stat (α m • piPerp C.stat (stepOp (fnat (m + 1)) r C.stat)) +
              piNorm C.stat (piPerp C.stat (stepOp (fnat (m + 1)) r
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ α m * B (m + 1) + (Real.exp r * lam) * β m := by
              rw [piNorm_smul C.stat_pos, abs_of_nonneg hα0]
              have h1 := mul_le_mul_of_nonneg_left hL2 hα0
              have h2 := hu_perp.trans (mul_le_mul_of_nonneg_left hy_norm (Real.exp_pos _).le)
              linarith
        _ ≤ B (m + 1) * α m + ρ * β m := by
              have hexp_lam := exp_mul_le_sqrt_of_le hlam0 hlam hr0 hr
              linarith [mul_le_mul_of_nonneg_right hexp_lam hβ0]
  let β_init : ℝ := piNorm C.stat (piPerp C.stat φ)
  have hβ_init0 : 0 ≤ β_init := piNorm_nonneg _ _
  have hbase_step : α 0 ≤ A 0 + B 0 * β_init ∧ β 0 ≤ B 0 + Real.exp r * β_init := by
    have hvec0 : walkProdVec C φ g 0 =
        stepOp (fnat 0) r C.stat + stepOp (fnat 0) r (piPerp C.stat φ) := by
      have hdec := (probDist_decomp C hφ).1
      change stepOp (fnat 0) r φ = _
      conv_lhs => rw [hdec, one_smul, stepOp_add]
    obtain ⟨hL1, hL2, hLu⟩ := lemma_3_4_P_operator C (hfnat 0) hr0
    obtain ⟨hu_par, hu_perp⟩ := hLu _ (C.piPerp_orthog φ).1
    refine ⟨?_, ?_⟩
    · calc α 0
          = piNorm C.stat (piPar C.stat (stepOp (fnat 0) r C.stat) +
              piPar C.stat (stepOp (fnat 0) r (piPerp C.stat φ))) := by
              dsimp only [α]; rw [hvec0, piPar_add]
        _ ≤ piNorm C.stat (piPar C.stat (stepOp (fnat 0) r C.stat)) +
              piNorm C.stat (piPar C.stat (stepOp (fnat 0) r (piPerp C.stat φ))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ A 0 + B 0 * β_init := add_le_add hL1 hu_par
    · calc β 0
          = piNorm C.stat (piPerp C.stat (stepOp (fnat 0) r C.stat) +
              piPerp C.stat (stepOp (fnat 0) r (piPerp C.stat φ))) := by
              dsimp only [β]; rw [hvec0, piPerp_add]
        _ ≤ piNorm C.stat (piPerp C.stat (stepOp (fnat 0) r C.stat)) +
              piNorm C.stat (piPerp C.stat (stepOp (fnat 0) r (piPerp C.stat φ))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ B 0 + Real.exp r * β_init := add_le_add hL2 hu_perp
  let prodA : ℕ → ℝ := fun i => ∏ m ∈ Finset.range (i + 1), A m
  have hprodA_pos : ∀ i, 0 < prodA i := fun i =>
    Finset.prod_pos fun m _ => hA_pos m
  have hprodA_succ : ∀ i, prodA (i + 1) = prodA i * A (i + 1) := fun i => by
    dsimp only [prodA]; rw [Finset.prod_range_succ]
  let U : ℕ → ℝ := fun i => α i / prodA i
  let V : ℕ → ℝ := fun i => β i / prodA i
  let d : ℕ → ℝ := fun i => B i / A i
  have hd_bnd : ∀ i, d i ≤ y := fun i => by
    have hsqrt_le : Real.sqrt (μ i) ≤ 1 := Real.sqrt_le_one.mpr (hμ_bnd i).2
    calc B i / A i ≤ B i := div_le_self (hB0 i) (hA1 i)
      _ ≤ y := by simpa [B] using mul_le_mul_of_nonneg_left hsqrt_le hy0
  have hU_rec : ∀ i, 1 ≤ i → U i ≤ U (i - 1) + d i * V (i - 1) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_sub_one, U, V, d]
    rw [hprodA_succ, div_le_iff₀ (mul_pos (hprodA_pos m) (hA_pos (m + 1)))]
    have hstep := (hstep_rec (m + 1) (by omega)).1
    simp only [Nat.succ_sub_one] at hstep
    have hpr : prodA m ≠ 0 := (hprodA_pos m).ne'
    have hAm : A (m + 1) ≠ 0 := (hA_pos (m + 1)).ne'
    calc α (m + 1)
        ≤ A (m + 1) * α m + B (m + 1) * β m := hstep
      _ = (α m / prodA m + B (m + 1) / A (m + 1) * (β m / prodA m)) *
            (prodA m * A (m + 1)) := by field_simp [hpr, hAm]
  have hV_rec : ∀ i, 1 ≤ i → V i ≤ d i * U (i - 1) + ρ * V (i - 1) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_sub_one, U, V, d]
    rw [hprodA_succ, div_le_iff₀ (mul_pos (hprodA_pos m) (hA_pos (m + 1)))]
    have hstep := (hstep_rec (m + 1) (by omega)).2
    simp only [Nat.succ_sub_one] at hstep
    have hpr : prodA m ≠ 0 := (hprodA_pos m).ne'
    have hAm : A (m + 1) ≠ 0 := (hA_pos (m + 1)).ne'
    have hρ_Am : ρ * A (m + 1) ≥ ρ := le_mul_of_one_le_right hρ0 (hA1 (m + 1))
    calc β (m + 1)
        ≤ B (m + 1) * α m + ρ * β m := hstep
      _ ≤ B (m + 1) * α m + (ρ * A (m + 1)) * β m :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ_Am (piNorm_nonneg _ _))
      _ = (B (m + 1) / A (m + 1) * (α m / prodA m) + ρ * (β m / prodA m)) *
            (prodA m * A (m + 1)) := by field_simp [hpr, hAm]
  let M0 : ℝ := 1 + y * β_init
  have hUM0 : U 0 ≤ M0 := by
    dsimp only [U, prodA, M0]
    rw [Finset.prod_range_one, div_le_iff₀ (hA_pos 0)]
    have h1 : B 0 * β_init ≤ (y * β_init) * A 0 := by
      have hB_le : B 0 ≤ y := by
        simpa [B] using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (hμ_bnd 0).2) hy0
      calc B 0 * β_init ≤ y * β_init := mul_le_mul_of_nonneg_right hB_le hβ_init0
        _ ≤ (y * β_init) * A 0 := le_mul_of_one_le_right (mul_nonneg hy0 hβ_init0) (hA1 0)
    linarith [hbase_step.1, hA1 0]
  have hUk_bnd := step_recurrence_bound U V d ρ M0 y k hρ0 hρ1
    (fun i => div_nonneg (piNorm_nonneg _ _) (hprodA_pos i).le)
    (fun i => div_nonneg (piNorm_nonneg _ _) (hprodA_pos i).le)
    (fun i => div_nonneg (hB0 i) (hA_pos i).le)
    hUM0 hy0 (fun j _ => hd_bnd j) hU_rec hV_rec
  have hV0_le : V 0 ≤ y + Real.exp r * β_init := by
    dsimp only [V, prodA]
    rw [Finset.prod_range_one, div_le_iff₀ (hA_pos 0)]
    have hB_le : B 0 ≤ y := by
      simpa [B] using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (hμ_bnd 0).2) hy0
    calc β 0 ≤ B 0 + Real.exp r * β_init := hbase_step.2
      _ ≤ y + Real.exp r * β_init := add_le_add hB_le le_rfl
      _ ≤ (y + Real.exp r * β_init) * A 0 :=
          le_mul_of_one_le_right (add_nonneg hy0 (mul_nonneg (Real.exp_pos _).le hβ_init0)) (hA1 0)
  have hy_div_1mρ : y / (1 - ρ) ≤ 19 / 162 := by
    rw [div_le_iff₀ (sub_pos.mpr hρ1)]
    calc y ≤ (19 / 18) * r := hy_lin
      _ ≤ (19 / 18) * ((1 - lam) / 18) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = (19 / 162) * ((1 - lam) / 2) := by ring
      _ ≤ (19 / 162) * (1 - ρ) := mul_le_mul_of_nonneg_left h1mρ_lb (by norm_num)
  have hpref_le : M0 + V 0 * (y / (1 - ρ)) ≤ 2 * piNorm C.stat φ := by
    have h1 : M0 + V 0 * (y / (1 - ρ)) ≤
        (1 + (19 / 162) * (19 / 324)) + (19 / 324 + (19 / 162) * (343 / 324)) * β_init := by
      calc M0 + V 0 * (y / (1 - ρ))
          ≤ (1 + (19 / 324) * β_init) +
              ((19 / 324) + (343 / 324) * β_init) * (19 / 162) := by
            refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy_cap hβ_init0)) ?_
            exact mul_le_mul
              (hV0_le.trans (add_le_add hy_cap (mul_le_mul_of_nonneg_right hexp_cap hβ_init0)))
              hy_div_1mρ (div_nonneg hy0 (sub_pos.mpr hρ1).le) (by positivity)
        _ = (1 + (19 / 162) * (19 / 324)) +
              (19 / 324 + (19 / 162) * (343 / 324)) * β_init := by ring
    exact h1.trans (prefactor_le_two_piNorm C hφ (by norm_num) (by norm_num) (by norm_num))
  have hsum_d2 : (∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ) ≤
      (8 * r ^ 2 / (1 - lam)) * ∑ i ∈ Finset.range (k + 1), μ i := by
    have hd_sq_le : ∀ j, d j ^ 2 ≤ ((19 / 18) ^ 2 * r ^ 2) * μ j := fun j => by
      have h1 : d j ^ 2 ≤ B j ^ 2 := by
        have hle : d j ≤ B j := div_le_self (hB0 j) (hA1 j)
        exact pow_le_pow_left₀ (div_nonneg (hB0 j) (hA_pos j).le) hle 2
      have h2 : B j ^ 2 = y ^ 2 * μ j := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (hμ_bnd j).1]
      have h3 : y ^ 2 ≤ ((19 / 18) * r) ^ 2 := pow_le_pow_left₀ hy0 hy_lin 2
      calc d j ^ 2 ≤ y ^ 2 * μ j := h1.trans_eq h2
        _ ≤ ((19 / 18) * r) ^ 2 * μ j := mul_le_mul_of_nonneg_right h3 (hμ_bnd j).1
        _ = ((19 / 18) ^ 2 * r ^ 2) * μ j := by ring
    have hsum_sub : ∑ j ∈ Finset.Icc 1 k, μ j ≤ ∑ i ∈ Finset.range (k + 1), μ i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => (hμ_bnd i).1
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    calc (∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)
        ≤ (∑ j ∈ Finset.Icc 1 k, ((19 / 18) ^ 2 * r ^ 2) * μ j) / (1 - ρ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hd_sq_le j)
            (sub_pos.mpr hρ1).le
      _ = (((19 / 18) ^ 2 * r ^ 2) / (1 - ρ)) * ∑ j ∈ Finset.Icc 1 k, μ j := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (8 * r ^ 2 / (1 - lam)) * ∑ i ∈ Finset.range (k + 1), μ i := by
          refine mul_le_mul ?_ hsum_sub (Finset.sum_nonneg fun _ _ => (hμ_bnd _).1) (by positivity)
          rw [div_le_div_iff₀ (sub_pos.mpr hρ1) h1mlam]
          calc ((19 / 18) ^ 2 * r ^ 2) * (1 - lam)
              ≤ (8 * r ^ 2) * ((1 - lam) / 2) := by
                have hpos : 0 ≤ r ^ 2 * (1 - lam) := mul_nonneg (sq_nonneg r) h1mlam.le
                nlinarith
            _ ≤ (8 * r ^ 2) * (1 - ρ) :=
                mul_le_mul_of_nonneg_left h1mρ_lb (by positivity)
  have hprodA_exp : prodA k ≤ Real.exp ((r + r ^ 2) * ∑ i ∈ Finset.range (k + 1), μ i) := by
    calc prodA k
        ≤ ∏ m ∈ Finset.range (k + 1), Real.exp (y * μ m) :=
          prod_le_prod_nonneg _ _ _ (fun m _ => (hA_pos m).le) fun m _ =>
            by linarith [Real.add_one_le_exp (y * μ m)]
      _ = Real.exp (∑ m ∈ Finset.range (k + 1), y * μ m) := by rw [Real.exp_sum]
      _ = Real.exp (y * ∑ m ∈ Finset.range (k + 1), μ m) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp ((r + r ^ 2) * ∑ m ∈ Finset.range (k + 1), μ m) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy_quad
            (Finset.sum_nonneg fun _ _ => (hμ_bnd _).1))
  have hMsum_eq :
      ∑ m ∈ Finset.range (k + 1), μ m = ∑ i : Fin (k + 1), ∑ j : Fin n, C.stat j * f i j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [μ, fnat]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · rfl
    · exact absurd i.isLt hlt
  have hexp_comb :
      Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
          Real.exp ((r + r ^ 2) * ∑ m ∈ Finset.range (k + 1), μ m) ≤
        Real.exp ((r + 9 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hr2_le : r ^ 2 ≤ r ^ 2 / (1 - lam) := by
      rw [le_div_iff₀ h1mlam]
      exact mul_le_of_le_one_right (sq_nonneg r) (by linarith)
    have hms0 : 0 ≤ ∑ m ∈ Finset.range (k + 1), μ m :=
      Finset.sum_nonneg fun _ _ => (hμ_bnd _).1
    have hr9 : r + 9 * r ^ 2 / (1 - lam) = (8 * r ^ 2 / (1 - lam)) + (r + r ^ 2 / (1 - lam)) := by
      ring
    calc (∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ) +
          (r + r ^ 2) * ∑ m ∈ Finset.range (k + 1), μ m
        ≤ (8 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m +
            (r + r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m :=
          add_le_add hsum_d2 (mul_le_mul_of_nonneg_right (by linarith) hms0)
      _ = (r + 9 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m := by
          rw [hr9]; ring
  have hprod_exp_nonneg :
      0 ≤ Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
        Real.exp ((r + r ^ 2) * ∑ m ∈ Finset.range (k + 1), μ m) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpref_sum_nonneg : 0 ≤ M0 + V 0 * (y / (1 - ρ)) :=
    add_nonneg (by positivity) (mul_nonneg (div_nonneg (piNorm_nonneg _ _) (hprodA_pos 0).le)
      (div_nonneg hy0 (sub_pos.mpr hρ1).le))
  calc α k = U k * prodA k := by dsimp only [U]; field_simp [(hprodA_pos k).ne']
    _ ≤ ((M0 + V 0 * (y / (1 - ρ))) * Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ))) *
          Real.exp ((r + r ^ 2) * ∑ m ∈ Finset.range (k + 1), μ m) :=
        mul_le_mul hUk_bnd hprodA_exp (hprodA_pos k).le (mul_nonneg hpref_sum_nonneg (Real.exp_pos _).le)
    _ ≤ (2 * piNorm C.stat φ) *
          (Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
            Real.exp ((r + r ^ 2) * ∑ m ∈ Finset.range (k + 1), μ m)) := by
        calc _ = (M0 + V 0 * (y / (1 - ρ))) *
                  (Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
                    Real.exp ((r + r ^ 2) * ∑ m ∈ Finset.range (k + 1), μ m)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hpref_le hprod_exp_nonneg
    _ ≤ 2 * piNorm C.stat φ *
          Real.exp ((r + 9 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m) :=
        mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg zero_le_two (piNorm_nonneg _ _))
    _ = 2 * piNorm C.stat φ *
          Real.exp ((r + 9 * r ^ 2 / (1 - lam)) *
            ∑ i : Fin (k + 1), ∑ j : Fin n, C.stat j * f i j) := by
        rw [hMsum_eq]

/-- **Repaired Step-Dependent `CLLM '12` Claim 3.2 (Upper-Tail Spectral Chernoff, `[CLLM12-E1, E5]`):**
For any `0 ≤ δ` (both `δ ≤ 1` and `δ > 1`) and `λ = spectralExp C < 1`,
`Pr[∑ f_i(X_i) ≥ (1 + δ) M_sum] ≤ 2 * ‖φ‖_π * exp (-(min δ 1 * δ * (1 - λ) * M_sum / 36))`. -/
theorem claim_3_2_chernoff_step_dep {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin t → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let lam := spectralExp C
    let M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
    walkProb C φ t (fun p => (1 + δ) * M_sum ≤ ∑ i : Fin t, f i (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(min δ 1 * δ * (1 - lam) * M_sum / 36)) := by
  dsimp only
  set lam := spectralExp C
  set M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam
  have hM0 : 0 ≤ M_sum := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (C.stat_nonneg j) (hf i j).1
  let r : ℝ := min δ 1 * (1 - lam) / 18
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (le_min hδ zero_le_one) h1mlam.le) (by norm_num)
  have hr_le : r ≤ (1 - lam) / 18 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left h1mlam.le (min_le_right _ _)) (by norm_num)
  have hmk := walkProb_ge_le_exp C hφ.1 (fun p : Fin t → Fin n => ∑ i : Fin t, f i (p i))
    hr0 ((1 + δ) * M_sum)
  have hmgf := claim_3_2_mgf_step_dep C hlam hφ ht f hf hr0 hr_le
  have hexp_eq :
      -r * ((1 + δ) * M_sum) + (r + 9 * r ^ 2 / (1 - lam)) * M_sum ≤
        -(min δ 1 * δ * (1 - lam) * M_sum / 36) := by
    have hcoeff : 9 * r ^ 2 / (1 - lam) - r * δ ≤ -(min δ 1 * δ * (1 - lam) / 36) := by
      have h1 : 9 * r ^ 2 / (1 - lam) = r * (min δ 1 / 2) := by
        dsimp only [r]; field_simp [h1mlam.ne']; ring
      have h2 : r * (min δ 1 / 2 - δ) ≤ r * (δ / 2 - δ) :=
        mul_le_mul_of_nonneg_left (by linarith [min_le_left δ 1]) hr0
      have h3 : r * (δ / 2 - δ) = -(min δ 1 * δ * (1 - lam) / 36) := by
        dsimp only [r]; ring
      linarith
    calc -r * ((1 + δ) * M_sum) + (r + 9 * r ^ 2 / (1 - lam)) * M_sum
        = (9 * r ^ 2 / (1 - lam) - r * δ) * M_sum := by ring
      _ ≤ -(min δ 1 * δ * (1 - lam) / 36) * M_sum :=
          mul_le_mul_of_nonneg_right hcoeff hM0
      _ = -(min δ 1 * δ * (1 - lam) * M_sum / 36) := by ring
  calc walkProb C φ t (fun p => (1 + δ) * M_sum ≤ ∑ i : Fin t, f i (p i))
      ≤ Real.exp (-r * ((1 + δ) * M_sum)) *
          walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f i (p i))) := hmk
    _ ≤ Real.exp (-r * ((1 + δ) * M_sum)) *
          (2 * piNorm C.stat φ * Real.exp ((r + 9 * r ^ 2 / (1 - lam)) * M_sum)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = 2 * piNorm C.stat φ *
          Real.exp (-r * ((1 + δ) * M_sum) + (r + 9 * r ^ 2 / (1 - lam)) * M_sum) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ ≤ 2 * piNorm C.stat φ * Real.exp (-(min δ 1 * δ * (1 - lam) * M_sum / 36)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_eq)
          (mul_nonneg zero_le_two (piNorm_nonneg _ _))

/-- Small-deviation specialization (`0 ≤ δ ≤ 1`) of `claim_3_2_chernoff_step_dep`:
exponent `-(δ^2 * (1 - λ) * M_sum / 36)`. -/
theorem claim_3_2_chernoff_small {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin t → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let lam := spectralExp C
    let M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
    walkProb C φ t (fun p => (1 + δ) * M_sum ≤ ∑ i : Fin t, f i (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (1 - lam) * M_sum / 36)) := by
  have h := claim_3_2_chernoff_step_dep C hlam hφ ht f hf hδ0
  rw [min_eq_left hδ1] at h
  simpa [sq] using h

/-- Large-deviation specialization (`1 ≤ δ`) of `claim_3_2_chernoff_step_dep`:
linear exponent `-(δ * (1 - λ) * M_sum / 36)`. -/
theorem claim_3_2_chernoff_large {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin t → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    {δ : ℝ} (hδ1 : 1 ≤ δ) :
    let lam := spectralExp C
    let M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
    walkProb C φ t (fun p => (1 + δ) * M_sum ≤ ∑ i : Fin t, f i (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(δ * (1 - lam) * M_sum / 36)) := by
  have h := claim_3_2_chernoff_step_dep C hlam hφ ht f hf (zero_le_one.trans hδ1)
  rw [min_eq_right hδ1, one_mul] at h
  exact h

/-- **Repaired Step-Dependent `CLLM '12` Claim B.1 (Lower MGF Bound, `[CLLM12-E2]`):**
Uses normalized potential `U_i = α_i / ∏_{m≤i} A_m`, `ρ = λ / (1 - r)`, and the Lyapunov invariant
`L_i = U_i + Z_i / (2 (1 - ρ))` to prove
`𝔼[exp (-r ∑ f_i(X_i))] ≤ 2 * ‖φ‖_π * exp ((-r + 9 r^2 / (1 - λ)) * M_sum)` for all
`0 ≤ r ≤ (1 - λ) / 18`. -/
theorem claim_B_1_mgf_step_dep {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin t → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 - spectralExp C) / 18) :
    let lam := spectralExp C
    let M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
    walkExpect C φ t (fun p => Real.exp (-(r * ∑ i : Fin t, f i (p i)))) ≤
      2 * piNorm C.stat φ * Real.exp ((-r + 9 * r ^ 2 / (1 - lam)) * M_sum) := by
  dsimp only
  set lam := spectralExp C
  have hlam0 : 0 ≤ lam := spectralExp_nonneg C
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam
  have hr18 : r ≤ 1 / 18 := hr.trans (by linarith)
  have h1mr_lb : (17 / 18 : ℝ) ≤ 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
  let fnat : ℕ → Fin n → ℝ := fun i j => if h : i < k + 1 then f ⟨i, h⟩ j else 0
  have hfnat : ∀ i j, 0 ≤ fnat i j ∧ fnat i j ≤ 1 := fun i j => by
    dsimp only [fnat]; split_ifs with hi
    · exact hf ⟨i, hi⟩ j
    · exact ⟨le_rfl, zero_le_one⟩
  let g : ℕ → Fin n → ℝ := fun i j => Real.exp (-r * fnat i j)
  have hg_pos : ∀ i j, 0 ≤ g i j := fun i j => (Real.exp_pos _).le
  have hexpect : walkExpect C φ (k + 1) (fun p => Real.exp (-(r * ∑ i : Fin (k + 1), f i (p i)))) =
      ∑ j : Fin n, walkProdVec C φ g k j := by
    have heq : (fun p : Fin (k + 1) → Fin n =>
          Real.exp (-(r * ∑ i : Fin (k + 1), f i (p i)))) =
        (fun p : Fin (k + 1) → Fin n => ∏ i : Fin (k + 1), g i (p i)) := by
      ext p
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [g, fnat]
      split_ifs with hlt
      · congr 1; ring
      · exact absurd i.isLt hlt
    rw [heq]
    exact walkExpect_prod_eq_sum C φ g k
  rw [hexpect]
  let μ : ℕ → ℝ := fun i => ∑ j : Fin n, C.stat j * fnat i j
  have hμ_bnd : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1 := fun i => by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (C.stat_nonneg j) (hfnat i j).1, ?_⟩
    calc ∑ j : Fin n, C.stat j * fnat i j
        ≤ ∑ j : Fin n, C.stat j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfnat i j).2 (C.stat_nonneg j)
      _ = 1 := by simp [C.stat_sum]
  let A : ℕ → ℝ := fun i => 1 - r * μ i + (r ^ 2 / 2) * μ i
  let B : ℕ → ℝ := fun i => r * Real.sqrt (μ i)
  have hA_ge : ∀ i, 1 - r ≤ A i := fun i => by
    dsimp only [A]
    nlinarith [(hμ_bnd i).2, sq_nonneg r, (hμ_bnd i).1]
  have hA_pos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le h1mr_pos (hA_ge i)
  have hB0 : ∀ i, 0 ≤ B i := fun i => mul_nonneg hr0 (Real.sqrt_nonneg _)
  let α : ℕ → ℝ := fun i => piNorm C.stat (piPar C.stat (walkProdVec C φ g i))
  let β : ℕ → ℝ := fun i => piNorm C.stat (piPerp C.stat (walkProdVec C φ g i))
  have hα_sum : α k = ∑ j : Fin n, walkProdVec C φ g k j :=
    C.piNorm_par_of_nonneg (walkProdVec_nonneg C hφ.1 hg_pos k)
  rw [← hα_sum]
  let ρ : ℝ := lam / (1 - r)
  have hρ0 : 0 ≤ ρ := div_nonneg hlam0 h1mr_pos.le
  have h1mρ_lb : (17 / 18 : ℝ) * (1 - lam) ≤ 1 - ρ := by
    have hnum : (17 / 18 : ℝ) * (1 - lam) ≤ 1 - r - lam := by linarith
    have hnum_le : 1 - r - lam ≤ (1 - r - lam) / (1 - r) :=
      le_div_self (by linarith) h1mr_pos (by linarith)
    calc (17 / 18 : ℝ) * (1 - lam) ≤ (1 - r - lam) / (1 - r) := hnum.trans hnum_le
      _ = 1 - ρ := by dsimp only [ρ]; field_simp [h1mr_pos.ne']
  have hρ1 : ρ < 1 := by
    rw [div_lt_one h1mr_pos]
    linarith
  have hstep_rec : ∀ i, 1 ≤ i →
      α i ≤ A i * α (i - 1) + B i * β (i - 1) ∧
      β i ≤ B i * α (i - 1) + lam * β (i - 1) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_sub_one]
    have hm_vec : walkProdVec C φ g (m + 1) =
        α m • stepOp (fnat (m + 1)) (-r) C.stat +
          stepOp (fnat (m + 1)) (-r) (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat) := by
      have hpar_eq : piPar C.stat (walkProdVec C φ g m) = α m • C.stat := by
        unfold piPar
        have hm_sum := C.piNorm_par_of_nonneg (walkProdVec_nonneg C hφ.1 hg_pos m)
        rw [piInner_stat_right C.stat_pos, ← hm_sum]
      have hdecomp : walkProdVec C φ g m ᵥ* C.mat =
          α m • C.stat + (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat) := by
        calc walkProdVec C φ g m ᵥ* C.mat
            = (piPar C.stat (walkProdVec C φ g m) +
                piPerp C.stat (walkProdVec C φ g m)) ᵥ* C.mat := by
              rw [piPar_add_piPerp]
          _ = (α m • C.stat) ᵥ* C.mat + piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat := by
              rw [hpar_eq, Matrix.add_vecMul]
          _ = α m • C.stat + piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat := by
              rw [Matrix.smul_vecMul, C.stat_inv]
      change stepOp (fnat (m + 1)) (-r) (walkProdVec C φ g m ᵥ* C.mat) = _
      rw [hdecomp, stepOp_add, stepOp_smul]
    obtain ⟨hL1, hL2, hLu⟩ := lemma_B_1_ndop C (hfnat (m + 1)) hr0
    have hy_orth := C.piInner_vecMul_stat_of_orthog (C.piPerp_orthog (walkProdVec C φ g m)).1
    have hy_norm : piNorm C.stat (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat) ≤
        lam * β m :=
      piNorm_vecMul_le_spectralExp_mul C (C.piPerp_orthog (walkProdVec C φ g m)).1
    obtain ⟨hu_par, hu_perp⟩ := hLu _ hy_orth
    have hα0 : 0 ≤ α m := piNorm_nonneg _ _
    have hβ0 : 0 ≤ β m := piNorm_nonneg _ _
    refine ⟨?_, ?_⟩
    · calc α (m + 1)
          = piNorm C.stat (α m • piPar C.stat (stepOp (fnat (m + 1)) (-r) C.stat) +
              piPar C.stat (stepOp (fnat (m + 1)) (-r)
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) := by
              dsimp only [α]; rw [hm_vec, piPar_add, piPar_smul]
        _ ≤ piNorm C.stat (α m • piPar C.stat (stepOp (fnat (m + 1)) (-r) C.stat)) +
              piNorm C.stat (piPar C.stat (stepOp (fnat (m + 1)) (-r)
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ α m * A (m + 1) + B (m + 1) * (lam * β m) := by
              rw [piNorm_smul C.stat_pos, abs_of_nonneg hα0]
              exact add_le_add (mul_le_mul_of_nonneg_left hL1 hα0)
                (hu_par.trans (mul_le_mul_of_nonneg_left hy_norm (hB0 (m + 1))))
        _ ≤ A (m + 1) * α m + B (m + 1) * β m := by
              have hlam_le : B (m + 1) * (lam * β m) ≤ B (m + 1) * β m :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hβ0 (spectralExp_le_one C))
                  (hB0 (m + 1))
              linarith
    · calc β (m + 1)
          = piNorm C.stat (α m • piPerp C.stat (stepOp (fnat (m + 1)) (-r) C.stat) +
              piPerp C.stat (stepOp (fnat (m + 1)) (-r)
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) := by
              dsimp only [β]; rw [hm_vec, piPerp_add, piPerp_smul]
        _ ≤ piNorm C.stat (α m • piPerp C.stat (stepOp (fnat (m + 1)) (-r) C.stat)) +
              piNorm C.stat (piPerp C.stat (stepOp (fnat (m + 1)) (-r)
                (piPerp C.stat (walkProdVec C φ g m) ᵥ* C.mat))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ α m * B (m + 1) + lam * β m := by
              rw [piNorm_smul C.stat_pos, abs_of_nonneg hα0]
              exact add_le_add (mul_le_mul_of_nonneg_left hL2 hα0) (hu_perp.trans hy_norm)
        _ = B (m + 1) * α m + lam * β m := by ring
  let β_init : ℝ := piNorm C.stat (piPerp C.stat φ)
  have hβ_init0 : 0 ≤ β_init := piNorm_nonneg _ _
  have hbase_step : α 0 ≤ A 0 + B 0 * β_init ∧ β 0 ≤ B 0 + β_init := by
    have hvec0 : walkProdVec C φ g 0 =
        stepOp (fnat 0) (-r) C.stat + stepOp (fnat 0) (-r) (piPerp C.stat φ) := by
      have hdec := (probDist_decomp C hφ).1
      change stepOp (fnat 0) (-r) φ = _
      conv_lhs => rw [hdec, one_smul, stepOp_add]
    obtain ⟨hL1, hL2, hLu⟩ := lemma_B_1_ndop C (hfnat 0) hr0
    obtain ⟨hu_par, hu_perp⟩ := hLu _ (C.piPerp_orthog φ).1
    refine ⟨?_, ?_⟩
    · calc α 0
          = piNorm C.stat (piPar C.stat (stepOp (fnat 0) (-r) C.stat) +
              piPar C.stat (stepOp (fnat 0) (-r) (piPerp C.stat φ))) := by
              dsimp only [α]; rw [hvec0, piPar_add]
        _ ≤ piNorm C.stat (piPar C.stat (stepOp (fnat 0) (-r) C.stat)) +
              piNorm C.stat (piPar C.stat (stepOp (fnat 0) (-r) (piPerp C.stat φ))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ A 0 + B 0 * β_init := add_le_add hL1 hu_par
    · calc β 0
          = piNorm C.stat (piPerp C.stat (stepOp (fnat 0) (-r) C.stat) +
              piPerp C.stat (stepOp (fnat 0) (-r) (piPerp C.stat φ))) := by
              dsimp only [β]; rw [hvec0, piPerp_add]
        _ ≤ piNorm C.stat (piPerp C.stat (stepOp (fnat 0) (-r) C.stat)) +
              piNorm C.stat (piPerp C.stat (stepOp (fnat 0) (-r) (piPerp C.stat φ))) :=
              piNorm_add_le C.stat_pos _ _
        _ ≤ B 0 + β_init := add_le_add hL2 hu_perp
  let prodA : ℕ → ℝ := fun i => ∏ m ∈ Finset.range (i + 1), A m
  have hprodA_pos : ∀ i, 0 < prodA i := fun i =>
    Finset.prod_pos fun m _ => hA_pos m
  have hprodA_succ : ∀ i, prodA (i + 1) = prodA i * A (i + 1) := fun i => by
    dsimp only [prodA]; rw [Finset.prod_range_succ]
  let U : ℕ → ℝ := fun i => α i / prodA i
  let V : ℕ → ℝ := fun i => β i / prodA i
  let d : ℕ → ℝ := fun i => B i / A i
  let Dmax : ℝ := r / (1 - r)
  have hDmax0 : 0 ≤ Dmax := div_nonneg hr0 h1mr_pos.le
  have hd_bnd : ∀ i, d i ≤ Dmax := fun i => by
    have hB_le : B i ≤ r := by
      simpa [B] using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (hμ_bnd i).2) hr0
    exact div_le_div₀ hr0 hB_le h1mr_pos (hA_ge i)
  have hU_rec : ∀ i, 1 ≤ i → U i ≤ U (i - 1) + d i * V (i - 1) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_sub_one, U, V, d]
    rw [hprodA_succ, div_le_iff₀ (mul_pos (hprodA_pos m) (hA_pos (m + 1)))]
    have hstep := (hstep_rec (m + 1) (by omega)).1
    simp only [Nat.succ_sub_one] at hstep
    have hpr : prodA m ≠ 0 := (hprodA_pos m).ne'
    have hAm : A (m + 1) ≠ 0 := (hA_pos (m + 1)).ne'
    calc α (m + 1)
        ≤ A (m + 1) * α m + B (m + 1) * β m := hstep
      _ = (α m / prodA m + B (m + 1) / A (m + 1) * (β m / prodA m)) *
            (prodA m * A (m + 1)) := by field_simp [hpr, hAm]
  have hV_rec : ∀ i, 1 ≤ i → V i ≤ d i * U (i - 1) + ρ * V (i - 1) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_sub_one, U, V, d]
    rw [hprodA_succ, div_le_iff₀ (mul_pos (hprodA_pos m) (hA_pos (m + 1)))]
    have hstep := (hstep_rec (m + 1) (by omega)).2
    simp only [Nat.succ_sub_one] at hstep
    have hpr : prodA m ≠ 0 := (hprodA_pos m).ne'
    have hAm : A (m + 1) ≠ 0 := (hA_pos (m + 1)).ne'
    have hlam_le : lam ≤ ρ * A (m + 1) := by
      calc lam = (lam / (1 - r)) * (1 - r) := by field_simp [h1mr_pos.ne']
        _ ≤ ρ * A (m + 1) := mul_le_mul_of_nonneg_left (hA_ge (m + 1)) hρ0
    calc β (m + 1)
        ≤ B (m + 1) * α m + lam * β m := hstep
      _ ≤ B (m + 1) * α m + (ρ * A (m + 1)) * β m :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hlam_le (piNorm_nonneg _ _))
      _ = (B (m + 1) / A (m + 1) * (α m / prodA m) + ρ * (β m / prodA m)) *
            (prodA m * A (m + 1)) := by field_simp [hpr, hAm]
  let M0 : ℝ := 1 + Dmax * β_init
  have hUM0 : U 0 ≤ M0 := by
    dsimp only [U, prodA, M0]
    rw [Finset.prod_range_one, div_le_iff₀ (hA_pos 0)]
    have hB0_le : B 0 ≤ r := by
      simpa [B] using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (hμ_bnd 0).2) hr0
    have h1 : A 0 + B 0 * β_init ≤ (1 + Dmax * β_init) * A 0 := by
      have hB_div : B 0 * β_init ≤ (Dmax * A 0) * β_init := by
        have hBd : B 0 ≤ Dmax * A 0 := by
          calc B 0 ≤ r := hB0_le
            _ = (r / (1 - r)) * (1 - r) := by field_simp [h1mr_pos.ne']
            _ ≤ Dmax * A 0 := mul_le_mul_of_nonneg_left (hA_ge 0) hDmax0
        exact mul_le_mul_of_nonneg_right hBd hβ_init0
      linarith
    exact hbase_step.1.trans h1
  have hUk_bnd := step_recurrence_bound U V d ρ M0 Dmax k hρ0 hρ1
    (fun i => div_nonneg (piNorm_nonneg _ _) (hprodA_pos i).le)
    (fun i => div_nonneg (piNorm_nonneg _ _) (hprodA_pos i).le)
    (fun i => div_nonneg (hB0 i) (hA_pos i).le)
    hUM0 hDmax0 (fun j _ => hd_bnd j) hU_rec hV_rec
  have hV0_le : V 0 ≤ (18 / 17 : ℝ) * (r + β_init) := by
    dsimp only [V, prodA]
    rw [Finset.prod_range_one, div_le_iff₀ (hA_pos 0)]
    have hB0_le : B 0 ≤ r := by
      simpa [B] using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (hμ_bnd 0).2) hr0
    have hA0_lb : (17 / 18 : ℝ) ≤ A 0 := h1mr_lb.trans (hA_ge 0)
    calc β 0 ≤ r + β_init := hbase_step.2.trans (add_le_add hB0_le le_rfl)
      _ = ((18 / 17 : ℝ) * (r + β_init)) * (17 / 18) := by ring
      _ ≤ ((18 / 17 : ℝ) * (r + β_init)) * A 0 :=
          mul_le_mul_of_nonneg_left hA0_lb (by positivity)
  have hDmax_div : Dmax / (1 - ρ) ≤ 1 / 17 := by
    dsimp only [Dmax]
    rw [div_div, div_le_iff₀ (mul_pos h1mr_pos (sub_pos.mpr hρ1))]
    have hden_lb : (17 / 18 : ℝ) * (1 - lam) ≤ (1 - r) * (1 - ρ) := by
      calc (17 / 18 : ℝ) * (1 - lam) ≤ 1 - r - lam := by linarith
        _ = (1 - r) * (1 - ρ) := by dsimp only [ρ]; field_simp [h1mr_pos.ne']
    calc r ≤ (1 - lam) / 18 := hr
      _ = (1 / 17 : ℝ) * ((17 / 18) * (1 - lam)) := by ring
      _ ≤ (1 / 17 : ℝ) * ((1 - r) * (1 - ρ)) := mul_le_mul_of_nonneg_left hden_lb (by norm_num)
  have hDmax_cap : Dmax ≤ 1 / 17 := by
    dsimp only [Dmax]
    rw [div_le_iff₀ h1mr_pos]
    linarith
  have hpref_le : M0 + V 0 * (Dmax / (1 - ρ)) ≤ 2 * piNorm C.stat φ := by
    have h1 : M0 + V 0 * (Dmax / (1 - ρ)) ≤
        (1 + (18 / 17) * (1 / 18) * (1 / 17)) + (1 / 17 + (18 / 17) * (1 / 17)) * β_init := by
      calc M0 + V 0 * (Dmax / (1 - ρ))
          ≤ (1 + (1 / 17) * β_init) + ((18 / 17) * (1 / 18 + β_init)) * (1 / 17) := by
            refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hDmax_cap hβ_init0)) ?_
            exact mul_le_mul
              (hV0_le.trans (mul_le_mul_of_nonneg_left (add_le_add hr18 le_rfl) (by norm_num)))
              hDmax_div (div_nonneg hDmax0 (sub_pos.mpr hρ1).le) (by positivity)
        _ = (1 + (18 / 17) * (1 / 18) * (1 / 17)) +
              (1 / 17 + (18 / 17) * (1 / 17)) * β_init := by ring
    exact h1.trans (prefactor_le_two_piNorm C hφ (by norm_num) (by norm_num) (by norm_num))
  have hsum_d2 : (∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ) ≤
      (2 * r ^ 2 / (1 - lam)) * ∑ i ∈ Finset.range (k + 1), μ i := by
    have hd_sq_le : ∀ j, d j ^ 2 ≤ ((18 / 17) ^ 2 * r ^ 2) * μ j := fun j => by
      have hA_lb : (17 / 18 : ℝ) ≤ A j := h1mr_lb.trans (hA_ge j)
      have h1 : d j ≤ (18 / 17 : ℝ) * B j := by
        dsimp only [d]
        rw [div_le_iff₀ (hA_pos j)]
        calc B j = ((18 / 17 : ℝ) * B j) * (17 / 18) := by ring
          _ ≤ ((18 / 17 : ℝ) * B j) * A j := mul_le_mul_of_nonneg_left hA_lb (by positivity)
      have h2 : d j ^ 2 ≤ ((18 / 17) * B j) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (hB0 j) (hA_pos j).le) h1 2
      have h3 : ((18 / 17) * B j) ^ 2 = ((18 / 17) ^ 2 * r ^ 2) * μ j := by
        dsimp only [B]; rw [mul_pow, mul_pow, Real.sq_sqrt (hμ_bnd j).1]; ring
      exact h2.trans_eq h3
    have hsum_sub : ∑ j ∈ Finset.Icc 1 k, μ j ≤ ∑ i ∈ Finset.range (k + 1), μ i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => (hμ_bnd i).1
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    calc (∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)
        ≤ (∑ j ∈ Finset.Icc 1 k, ((18 / 17) ^ 2 * r ^ 2) * μ j) / (1 - ρ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hd_sq_le j)
            (sub_pos.mpr hρ1).le
      _ = (((18 / 17) ^ 2 * r ^ 2) / (1 - ρ)) * ∑ j ∈ Finset.Icc 1 k, μ j := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (2 * r ^ 2 / (1 - lam)) * ∑ i ∈ Finset.range (k + 1), μ i := by
          refine mul_le_mul ?_ hsum_sub (Finset.sum_nonneg fun _ _ => (hμ_bnd _).1) (by positivity)
          rw [div_le_div_iff₀ (sub_pos.mpr hρ1) h1mlam]
          calc ((18 / 17) ^ 2 * r ^ 2) * (1 - lam)
              ≤ (2 * r ^ 2) * ((17 / 18 : ℝ) * (1 - lam)) := by
                have hpos : 0 ≤ r ^ 2 * (1 - lam) := mul_nonneg (sq_nonneg r) h1mlam.le
                nlinarith
            _ ≤ (2 * r ^ 2) * (1 - ρ) :=
                mul_le_mul_of_nonneg_left h1mρ_lb (by positivity)
  have hprodA_exp : prodA k ≤ Real.exp ((-r + r ^ 2 / 2) * ∑ i ∈ Finset.range (k + 1), μ i) := by
    calc prodA k
        ≤ ∏ m ∈ Finset.range (k + 1), Real.exp ((-r + r ^ 2 / 2) * μ m) :=
          prod_le_prod_nonneg _ _ _ (fun m _ => (hA_pos m).le) fun m _ => by
            dsimp only [A]
            linarith [Real.add_one_le_exp ((-r + r ^ 2 / 2) * μ m)]
      _ = Real.exp (∑ m ∈ Finset.range (k + 1), (-r + r ^ 2 / 2) * μ m) := by rw [Real.exp_sum]
      _ = Real.exp ((-r + r ^ 2 / 2) * ∑ m ∈ Finset.range (k + 1), μ m) := by
          rw [← Finset.mul_sum]
  have hMsum_eq :
      ∑ m ∈ Finset.range (k + 1), μ m = ∑ i : Fin (k + 1), ∑ j : Fin n, C.stat j * f i j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [μ, fnat]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · rfl
    · exact absurd i.isLt hlt
  have hexp_comb :
      Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
          Real.exp ((-r + r ^ 2 / 2) * ∑ m ∈ Finset.range (k + 1), μ m) ≤
        Real.exp ((-r + 9 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hr2_le : r ^ 2 / 2 ≤ r ^ 2 / (1 - lam) := by
      have : r ^ 2 / 2 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
      have : r ^ 2 ≤ r ^ 2 / (1 - lam) := by
        rw [le_div_iff₀ h1mlam]; exact mul_le_of_le_one_right (sq_nonneg r) (by linarith)
      linarith
    have hms0 : 0 ≤ ∑ m ∈ Finset.range (k + 1), μ m :=
      Finset.sum_nonneg fun _ _ => (hμ_bnd _).1
    have hcoeff_le : (2 * r ^ 2 / (1 - lam)) + (-r + r ^ 2 / (1 - lam)) ≤
        -r + 9 * r ^ 2 / (1 - lam) := by
      have hnonneg : 0 ≤ r ^ 2 / (1 - lam) := div_nonneg (sq_nonneg r) h1mlam.le
      linarith [show 9 * r ^ 2 / (1 - lam) = 9 * (r ^ 2 / (1 - lam)) by ring,
        show 2 * r ^ 2 / (1 - lam) = 2 * (r ^ 2 / (1 - lam)) by ring]
    calc (∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ) +
          (-r + r ^ 2 / 2) * ∑ m ∈ Finset.range (k + 1), μ m
        ≤ (2 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m +
            (-r + r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m :=
          add_le_add hsum_d2 (mul_le_mul_of_nonneg_right (by linarith) hms0)
      _ = ((2 * r ^ 2 / (1 - lam)) + (-r + r ^ 2 / (1 - lam))) *
            ∑ m ∈ Finset.range (k + 1), μ m := by ring
      _ ≤ (-r + 9 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m :=
          mul_le_mul_of_nonneg_right hcoeff_le hms0
  have hprod_exp_nonneg :
      0 ≤ Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
        Real.exp ((-r + r ^ 2 / 2) * ∑ m ∈ Finset.range (k + 1), μ m) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpref_sum_nonneg : 0 ≤ M0 + V 0 * (Dmax / (1 - ρ)) :=
    add_nonneg (by positivity) (mul_nonneg (div_nonneg (piNorm_nonneg _ _) (hprodA_pos 0).le)
      (div_nonneg hDmax0 (sub_pos.mpr hρ1).le))
  calc α k = U k * prodA k := by dsimp only [U]; field_simp [(hprodA_pos k).ne']
    _ ≤ ((M0 + V 0 * (Dmax / (1 - ρ))) * Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ))) *
          Real.exp ((-r + r ^ 2 / 2) * ∑ m ∈ Finset.range (k + 1), μ m) :=
        mul_le_mul hUk_bnd hprodA_exp (hprodA_pos k).le (mul_nonneg hpref_sum_nonneg (Real.exp_pos _).le)
    _ ≤ (2 * piNorm C.stat φ) *
          (Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
            Real.exp ((-r + r ^ 2 / 2) * ∑ m ∈ Finset.range (k + 1), μ m)) := by
        calc _ = (M0 + V 0 * (Dmax / (1 - ρ))) *
                  (Real.exp ((∑ j ∈ Finset.Icc 1 k, d j ^ 2) / (1 - ρ)) *
                    Real.exp ((-r + r ^ 2 / 2) * ∑ m ∈ Finset.range (k + 1), μ m)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hpref_le hprod_exp_nonneg
    _ ≤ 2 * piNorm C.stat φ *
          Real.exp ((-r + 9 * r ^ 2 / (1 - lam)) * ∑ m ∈ Finset.range (k + 1), μ m) :=
        mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg zero_le_two (piNorm_nonneg _ _))
    _ = 2 * piNorm C.stat φ *
          Real.exp ((-r + 9 * r ^ 2 / (1 - lam)) *
            ∑ i : Fin (k + 1), ∑ j : Fin n, C.stat j * f i j) := by
        rw [hMsum_eq]

/-- **Repaired Step-Dependent `CLLM '12` Claim B.1 (Lower-Tail Spectral Chernoff, `[CLLM12-E2]`):**
For `0 ≤ δ ≤ 1` and `λ = spectralExp C < 1`,
`Pr[∑ f_i(X_i) ≤ (1 - δ) M_sum] ≤ 2 * ‖φ‖_π * exp (-(δ^2 * (1 - λ) * M_sum / 36))`. -/
theorem claim_B_1_chernoff_step_dep {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin t → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let lam := spectralExp C
    let M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
    walkProb C φ t (fun p => ∑ i : Fin t, f i (p i) ≤ (1 - δ) * M_sum) ≤
      2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (1 - lam) * M_sum / 36)) := by
  dsimp only
  set lam := spectralExp C
  set M_sum := ∑ i : Fin t, ∑ j : Fin n, C.stat j * f i j
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam
  have hM0 : 0 ≤ M_sum := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (C.stat_nonneg j) (hf i j).1
  let r : ℝ := δ * (1 - lam) / 18
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hδ0 h1mlam.le) (by norm_num)
  have hr_le : r ≤ (1 - lam) / 18 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left h1mlam.le hδ1) (by norm_num)
  have hmk := walkProb_le_le_exp C hφ.1 (fun p : Fin t → Fin n => ∑ i : Fin t, f i (p i))
    hr0 ((1 - δ) * M_sum)
  have hmgf := claim_B_1_mgf_step_dep C hlam hφ ht f hf hr0 hr_le
  have hexp_eq :
      r * ((1 - δ) * M_sum) + (-r + 9 * r ^ 2 / (1 - lam)) * M_sum =
        -(δ ^ 2 * (1 - lam) * M_sum / 36) := by
    dsimp only [r]
    field_simp [h1mlam.ne']
    ring
  calc walkProb C φ t (fun p => ∑ i : Fin t, f i (p i) ≤ (1 - δ) * M_sum)
      ≤ Real.exp (r * ((1 - δ) * M_sum)) *
          walkExpect C φ t (fun p => Real.exp (-(r * ∑ i : Fin t, f i (p i)))) := hmk
    _ ≤ Real.exp (r * ((1 - δ) * M_sum)) *
          (2 * piNorm C.stat φ * Real.exp ((-r + 9 * r ^ 2 / (1 - lam)) * M_sum)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = 2 * piNorm C.stat φ *
          Real.exp (r * ((1 - δ) * M_sum) + (-r + 9 * r ^ 2 / (1 - lam)) * M_sum) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ = 2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (1 - lam) * M_sum / 36)) := by
        rw [hexp_eq]

/-- Constant-weight upper-tail `Claim 3.2` alias for a single function `f : Fin n → [0, 1]`. -/
theorem claim_3_2_chernoff {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let lam := spectralExp C
    let μ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(min δ 1 * δ * (1 - lam) * (μ * t) / 36)) := by
  have h := claim_3_2_chernoff_step_dep C hlam hφ ht (fun _ => f) (fun _ => hf) hδ
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h

/-- Constant-weight lower-tail `Claim B.1` alias for a single function `f : Fin n → [0, 1]`. -/
theorem claim_B_1_chernoff {n : ℕ} (C : MarkovChain n) (hlam : spectralExp C < 1)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {t : ℕ} (ht : 1 ≤ t)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let lam := spectralExp C
    let μ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t)) ≤
      2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (1 - lam) * (μ * t) / 36)) := by
  have h := claim_B_1_chernoff_step_dep C hlam hφ ht (fun _ => f) (fun _ => hf) hδ0 hδ1
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h

/-! ## Section 6: Constructive Refutation Witnesses for Published `[CLLM12-E1, E2]` Bugs -/

/-- **`[CLLM12-E1]` Constructive Refutation:**
At `λ = 1/2` and `δ = 20`, the published `Claim 3.2` simplification
`min {1/2, ..., (1 - λ) δ / 18} = (1 - λ) δ / 18` gives `(1 - 1/2) * 20 / 18 = 5/9 > 1/2`,
violating `Lemma 3.4`'s `r ≤ 1/2` precondition, while `Real.log (1 / 0) = 0` degenerates at
`λ = 0`. -/
theorem published_claim32_r_exceeds_half :
    ((1 - (1 / 2 : ℝ)) * 20 / 18 > 1 / 2) ∧ Real.log (1 / (0 : ℝ)) = 0 := by
  constructor
  · norm_num
  · simp

/-- **`[CLLM12-E2]` Constructive Refutation (`Claim B.1` `∏ A_i` Factoring Bug):**
At `A₁ = A₂ = 1/2`, `λ = 1/2`, and `c := r √μ β₀ = 1/4` (`α₀ = 1`), the exact 2-step recurrence
`α₁ = A₁ α₀ + c`, `α₂ = A₂ α₁ + λ c` yields `α₂ = 1/2`, strictly exceeding BOTH published
bounds `A₁ A₂ (1 + c + λ c) = 11/32` and `A₁ A₂ (1 + c / (1 - λ)) = 3/8`. -/
theorem published_claimB1_factoring_false :
    let A1 : ℝ := 1 / 2
    let A2 : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let c : ℝ := 1 / 4
    let α1 : ℝ := A1 * 1 + c
    let α2 : ℝ := A2 * α1 + lam * c
    α2 = 1 / 2 ∧
    A1 * A2 * (1 + c + lam * c) = 11 / 32 ∧
    A1 * A2 * (1 + c / (1 - lam)) = 3 / 8 ∧
    A1 * A2 * (1 + c + lam * c) < α2 ∧
    A1 * A2 * (1 + c / (1 - lam)) < α2 := by
  norm_num

end PNP.CLLM12SpectralChernoffCore
