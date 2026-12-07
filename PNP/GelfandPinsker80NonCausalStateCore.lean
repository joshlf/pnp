/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KornerHypergraphEntropyCore
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Gel'fand–Pinsker Non-Causal State Coding Core
Formalizes the finite information-theoretic calculus, multi-letter Fano converse, random-binning achievability,
Shannon causal capacity separation, and Cover–Chiang channel–source duality for discrete memoryless channels with
non-causal encoder side information (state):
1. **Finite Random-Variable Information Calculus & Strict KL Positivity (`Sections 1–3`):** Pushforwards `finDistMap`,
   products `finDistProd` / `finDistPi`, strict KL positivity (`klDiv_finDist_eq_zero_iff`), `rvEntropy`,
   `rvCondEntropy`, `rvMutualInfo`, `rvCondMutualInfo`, data processing inequality, Fano's inequality
   (`fano_inequality`), and Csiszár's sum identity (`csiszar_sum_identity`).
2. **Gel'fand–Pinsker Non-Causal State Capacity (`Sections 4–5`):** Single-letter functional
   `gpRate ch tc = I(U; Y) - I(U; S)` for auxiliary Markov test channels `U - (X, S) - Y`, genie-aided upper bound
   `I(U; Y) - I(U; S) ≤ I(X; Y | S) ≤ H(Y | S)`, operational multi-letter Fano converse
   (`gelfand_pinsker_fano_converse`), and strong-typicality random-binning achievability
   (`gelfand_pinsker_binning_achievability`).
3. **Shannon '58 Causal Separation, Heegard–El Gamal '83 Stuck-At Memory, & Cover–Chiang '02 Duality (`Section 6`):**
   Shannon '58 causal strategy embedding `C_causal ≤ C_GP`, exact evaluations on binary stuck-at defective memory
   (`C_GP(p) = 1 - p` vs. `C_causal(p) = 1 - h₂(p / 2)`), strict separation `1 - h₂(p / 2) < 1 - p` for `p ∈ (0, 1)`,
   kernel-decidable 2-cell lookahead witness, and Cover–Chiang duality with Wyner–Ziv rate-distortion.
## Prior Art Attribution
- `https://github.com/google-deepmind/formal-papers` formalizes causal-only state-dependent channels (`CausalState*`)
  via Shannon strategies; this module formalizes non-causal encoder side information (Gel'fand–Pinsker binning,
  multi-letter Csiszár-sum Fano converse, and the strict separation `C_GP > C_causal` on stuck-at defective memory).
## References
- S. I. Gel'fand and M. S. Pinsker (1980), *Coding for channel with random parameters*,
  *Problems of Control and Information Theory* 9(1):19–31.
- C. Heegard and A. El Gamal (1983), *On the capacity of computer memory with defects*,
  *IEEE Trans. Inform. Theory* 29:731–739, `doi:10.1109/TIT.1983.1056723`.
- T. M. Cover and M. Chiang (2002), *Duality between channel capacity and rate distortion with two-sided state
  information*, *IEEE Trans. Inform. Theory* 48:1629–1638, `doi:10.1109/TIT.2002.1003843`.
- C. E. Shannon (1958), *Channels with Side Information at the Transmitter*,
  *IBM J. Res. Develop.* 2(4):289–293, `doi:10.1147/rd.24.0289`.
- A. El Gamal and Y.-H. Kim (2011), *Network Information Theory*, Cambridge Univ. Press, `doi:10.1017/CBO9781139030687`.
-/
set_option autoImplicit false
namespace PNP.GelfandPinsker80NonCausalStateCore
open Finset
open scoped BigOperators
open PNP.HypergraphEntropy
/-! ## Section 1: Pushforwards, Product Distributions, and Strict KL Positivity -/
section PushforwardsAndKL
/-- Extensionality for `FinDist`: two finite distributions with identical mass functions are equal. -/
theorem finDist_eq_of_prob_eq {V : Type*} [Fintype V] {P Q : FinDist V} (h : P.prob = Q.prob) : P = Q := by
  cases P; cases Q; congr
/-- Pushforward of a finite distribution `P` along a map `f : Ω → A`. -/
def finDistMap {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (P : FinDist Ω) (f : Ω → A) : FinDist A where
  prob a := ∑ ω : Ω, if f ω = a then P.prob ω else 0
  nonneg a := Finset.sum_nonneg fun ω _ => by split_ifs; exact P.nonneg ω; exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ ω : Ω, (∑ a : A, if f ω = a then P.prob ω else 0) = P.prob ω := by
      intro ω
      simp
    simp [hinner, P.sum_one]
/-- Mass of an outcome under `finDistMap`. -/
theorem finDistMap_prob {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (P : FinDist Ω) (f : Ω → A) (a : A) :
    (finDistMap P f).prob a = ∑ ω : Ω, if f ω = a then P.prob ω else 0 := rfl
/-- Pointwise sample mass is bounded above by its pushforward fiber mass. -/
theorem prob_le_finDistMap_prob {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (P : FinDist Ω) (X : Ω → A) (ω : Ω) :
    P.prob ω ≤ (finDistMap P X).prob (X ω) := by
  rw [finDistMap_prob]
  have h := Finset.single_le_sum
    (f := fun ω' : Ω => if X ω' = X ω then P.prob ω' else 0)
    (fun ω' _ => by split_ifs; exact P.nonneg ω'; exact le_rfl)
    (Finset.mem_univ ω)
  simpa using h
/-- Pushforward along a composition equals iterated pushforward. -/
theorem finDistMap_comp {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (f : Ω → A) (g : A → B) :
    finDistMap (finDistMap P f) g = finDistMap P (g ∘ f) := by
  apply finDist_eq_of_prob_eq
  funext b; simp only [finDistMap_prob, Function.comp_apply]
  have h1 : ∀ a : A, (if g a = b then ∑ ω : Ω, if f ω = a then P.prob ω else 0 else 0) =
      ∑ ω : Ω, if g a = b ∧ f ω = a then P.prob ω else 0 := by
    intro a
    split_ifs with hga
    · refine Finset.sum_congr rfl fun ω _ => ?_
      simp [hga]
    · simp [hga]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h2 : (∑ a : A, if g a = b ∧ f ω = a then P.prob ω else 0) = if g (f ω) = b then P.prob ω else 0 := by
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro a _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact h2
/-- Pushforward along the identity map leaves a distribution unchanged. -/
theorem finDistMap_id {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FinDist Ω) : finDistMap P id = P := by
  apply finDist_eq_of_prob_eq
  funext ω; simp [finDistMap_prob]
/-- Product of two independent finite probability distributions. -/
def finDistProd {A B : Type*} [Fintype A] [Fintype B] (P : FinDist A) (Q : FinDist B) : FinDist (A × B) where
  prob ab := P.prob ab.1 * Q.prob ab.2
  nonneg ab := mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, Q.sum_one, mul_one]; exact P.sum_one
/-- Mass of a pair under `finDistProd`. -/
@[simp] theorem finDistProd_prob {A B : Type*} [Fintype A] [Fintype B]
    (P : FinDist A) (Q : FinDist B) (a : A) (b : B) :
    (finDistProd P Q).prob (a, b) = P.prob a * Q.prob b := rfl
/-- Finite discrete memoryless channel (stochastic kernel) from `A` to `B`. -/
abbrev FinChannel (A B : Type*) [Fintype B] := A → FinDist B
/-- Joint distribution on `A × B` induced by an input distribution `P` and channel `W`. -/
def finDistBind {A B : Type*} [Fintype A] [Fintype B] (P : FinDist A) (W : FinChannel A B) : FinDist (A × B) where
  prob ab := P.prob ab.1 * (W ab.1).prob ab.2
  nonneg ab := mul_nonneg (P.nonneg ab.1) ((W ab.1).nonneg ab.2)
  sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (W _).sum_one, mul_one]; exact P.sum_one
/-- Mass of a pair under `finDistBind`. -/
@[simp] theorem finDistBind_prob {A B : Type*} [Fintype A] [Fintype B]
    (P : FinDist A) (W : FinChannel A B) (a : A) (b : B) :
    (finDistBind P W).prob (a, b) = P.prob a * (W a).prob b := rfl
/-- Independent product distribution over finite sequences `Fin n → A`. -/
def finDistPi {n : ℕ} {A : Type*} [Fintype A] (P : Fin n → FinDist A) : FinDist (Fin n → A) where
  prob x := ∏ i : Fin n, (P i).prob (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (P i).nonneg (x i)
  sum_one := by
    have h := (Fintype.prod_sum (fun (i : Fin n) (a : A) => (P i).prob a)).symm
    rw [h]; exact Finset.prod_eq_one fun i _ => (P i).sum_one
/-- Mass of a sequence under `finDistPi`. -/
@[simp] theorem finDistPi_prob {n : ℕ} {A : Type*} [Fintype A]
    (P : Fin n → FinDist A) (x : Fin n → A) :
    (finDistPi P).prob x = ∏ i : Fin n, (P i).prob (x i) := rfl
/-- I.i.d. product distribution of block length `n` with marginal `P`. -/
def finDistIID (n : ℕ) {A : Type*} [Fintype A] (P : FinDist A) : FinDist (Fin n → A) := finDistPi (fun _ => P)
/-- Pointwise Gibbs equality condition: `(x - y) / ln 2 = x * log₂(x / y)` iff `x = y`. -/
private lemma pointwise_gibbs_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x → 0 < y) :
    (x - y) / Real.log 2 = x * Real.logb 2 (x / y) ↔ x = y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; constructor
  · intro heq; rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp only [zero_sub, zero_mul] at heq
      have hneg : -y = 0 := (div_eq_zero_iff.mp heq).resolve_right hlog2.ne'; linarith
    · have hypos : 0 < y := hxy hxpos
      by_contra hne
      have ht : x / y ≠ 1 := by intro h1; exact hne ((div_eq_one_iff_eq hypos.ne').mp h1)
      have hlogne : Real.log (x / y) ≠ 0 := by
        intro h0
        have := congrArg Real.exp h0; rw [Real.exp_log (div_pos hxpos hypos), Real.exp_zero] at this; exact ht this
      have hlt : Real.log (y / x) < y / x - 1 := by
        have hpos : 0 < y / x := div_pos hypos hxpos
        have hne1 : Real.log (y / x) ≠ 0 := by
          intro h0
          have := congrArg Real.exp h0
          rw [Real.exp_log hpos, Real.exp_zero] at this; exact hne ((div_eq_one_iff_eq hxpos.ne').mp this).symm
        have hexp := Real.add_one_lt_exp hne1; rw [Real.exp_log hpos] at hexp; linarith
      have hlog_inv : Real.log (y / x) = -Real.log (x / y) := by
        rw [Real.log_div hypos.ne' hxpos.ne', Real.log_div hxpos.ne' hypos.ne']; ring
      rw [hlog_inv] at hlt
      have hmul : x * (1 - y / x) < x * Real.log (x / y) := by
        have hstep : 1 - y / x < Real.log (x / y) := by linarith
        exact mul_lt_mul_of_pos_left hstep hxpos
      have hlhs : x * (1 - y / x) = x - y := by field_simp [hxpos.ne']
      rw [hlhs] at hmul
      have hdiv := (div_lt_div_iff_of_pos_right hlog2).mpr hmul
      rw [mul_div_assoc] at hdiv; change (x - y) / Real.log 2 < x * Real.logb 2 (x / y) at hdiv; linarith
  · intro hxyeq; subst hxyeq
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp [div_self hx0]
/-- Pointwise Gibbs bound for real nonnegative numbers. -/
private lemma pointwise_gibbs_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x → 0 < y) :
    (x - y) / Real.log 2 ≤ x * Real.logb 2 (x / y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_sub, zero_mul]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) hlog2.le
  · have hypos : 0 < y := hxy hxpos
    have hself := Real.self_sub_one_le_mul_log (div_nonneg hxpos.le hypos.le)
    have hmul := mul_le_mul_of_nonneg_left hself hypos.le
    have h1 : y * (x / y - 1) = x - y := by field_simp [hypos.ne']
    have h2 : y * (x / y * Real.log (x / y)) = x * Real.log (x / y) := by field_simp [hypos.ne']
    rw [h1, h2] at hmul; rw [Real.logb, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hmul hlog2.le
/-- **Strict positivity of KL divergence (`klDiv_finDist_eq_zero_iff`):** For finite probability distributions `P`
and `Q` where `Q` dominates the support of `P`, `D_KL(P || Q) = 0` if and only if `P.prob = Q.prob`. -/
theorem klDiv_finDist_eq_zero_iff {V : Type*} [Fintype V] (P Q : FinDist V) (hdom : ∀ v, 0 < P.prob v → 0 < Q.prob v) :
    klDiv P.prob Q.prob = 0 ↔ P.prob = Q.prob := by
  constructor
  · intro hzero
    have hsum0 : ∑ v : V, (P.prob v - Q.prob v) / Real.log 2 = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self, zero_div]
    have hdiff : ∑ v : V, (P.prob v * Real.logb 2 (P.prob v / Q.prob v) - (P.prob v - Q.prob v) / Real.log 2) = 0 := by
      rw [Finset.sum_sub_distrib]; change klDiv P.prob Q.prob - ∑ v : V, (P.prob v - Q.prob v) / Real.log 2 = 0
      rw [hzero, hsum0, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
      sub_nonneg.mpr (pointwise_gibbs_le (P.nonneg v) (Q.nonneg v) (hdom v))).mp hdiff
    funext v
    have hv := sub_eq_zero.mp (hall v (Finset.mem_univ v))
    exact (pointwise_gibbs_eq_iff (P.nonneg v) (Q.nonneg v) (hdom v)).mp hv.symm
  · intro heq; unfold klDiv; rw [heq]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : Q.prob v = 0
    · simp [hv]
    · simp [div_self hv]
/-- **Maximum-entropy characterization (`shannonEntropy_eq_logb_card_iff`):** A finite distribution `P` on nonempty
`V` achieves `H(P) = log₂ |V|` if and only if `P` is uniform. -/
theorem shannonEntropy_eq_logb_card_iff {V : Type*} [Fintype V] [Nonempty V] (P : FinDist V) :
    shannonEntropy P = Real.logb 2 (Fintype.card V) ↔ P.prob = (FinDist.uniform V).prob := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrewrite : klDiv P.prob (FinDist.uniform V).prob = Real.logb 2 (Fintype.card V) - shannonEntropy P := by
    rw [shannonEntropy_eq_sum_logb_inv, klDiv]
    calc
      ∑ v : V, P.prob v * Real.logb 2 (P.prob v / (FinDist.uniform V).prob v)
          = ∑ v : V, (P.prob v * Real.logb 2 (Fintype.card V) - P.prob v * Real.logb 2 (1 / P.prob v)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : P.prob v = 0
            · simp [hv]
            · have hvpos : 0 < P.prob v := lt_of_le_of_ne (P.nonneg v) (Ne.symm hv)
              rw [FinDist.uniform_prob, div_inv_eq_mul, Real.logb_mul hvpos.ne' hcard, one_div, Real.logb_inv]; ring
      _ = ∑ v : V, P.prob v * Real.logb 2 (Fintype.card V) -
            ∑ v : V, P.prob v * Real.logb 2 (1 / P.prob v) := Finset.sum_sub_distrib _ _
      _ = Real.logb 2 (Fintype.card V) - ∑ v : V, P.prob v * Real.logb 2 (1 / P.prob v) := by
            rw [← Finset.sum_mul, P.sum_one, one_mul]
  rw [← klDiv_finDist_eq_zero_iff P (FinDist.uniform V) (fun v _ => FinDist.uniform_prob_pos v),
    hrewrite, sub_eq_zero, eq_comm]
end PushforwardsAndKL
/-! ## Section 2: Random-Variable Entropy, Mutual Information, DPI, and Fano's Inequality -/
section RandomVariableCalculus
/-- Shannon entropy `H(X)` of a random variable `X : Ω → A` under `P : FinDist Ω`. -/
noncomputable def rvEntropy {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (P : FinDist Ω) (X : Ω → A) : ℝ :=
  shannonEntropy (finDistMap P X)
/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def rvCondEntropy {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) : ℝ :=
  rvEntropy P (fun ω => (X ω, Y ω)) - rvEntropy P Y
/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)`. -/
noncomputable def rvMutualInfo {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) : ℝ :=
  rvEntropy P X + rvEntropy P Y - rvEntropy P (fun ω => (X ω, Y ω))
/-- Conditional mutual information `I(X; Y | Z) = H(X, Z) + H(Y, Z) - H(Z) - H(X, Y, Z)`. -/
noncomputable def rvCondMutualInfo {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : ℝ :=
  rvEntropy P (fun ω => (X ω, Z ω)) + rvEntropy P (fun ω => (Y ω, Z ω)) -
    rvEntropy P Z - rvEntropy P (fun ω => (X ω, Y ω, Z ω))
/-- Fundamental expansion of `rvEntropy P X` as an expectation over the underlying sample space `Ω`. -/
theorem rvEntropy_eq_sum_omega {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (P : FinDist Ω) (X : Ω → A) :
    rvEntropy P X = ∑ ω : Ω, -(P.prob ω * Real.logb 2 ((finDistMap P X).prob (X ω))) := by
  unfold rvEntropy shannonEntropy
  have h1 : ∀ a : A, -((finDistMap P X).prob a * Real.logb 2 ((finDistMap P X).prob a)) =
      ∑ ω : Ω, if X ω = a then -(P.prob ω * Real.logb 2 ((finDistMap P X).prob a)) else 0 := by
    intro a; rw [finDistMap_prob, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp
/-- Any two observables inducing the same equivalence relation on `Ω` have identical entropy. -/
theorem rvEntropy_eq_of_same_fibers {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B)
    (h : ∀ ω₁ ω₂ : Ω, X ω₁ = X ω₂ ↔ Y ω₁ = Y ω₂) :
    rvEntropy P X = rvEntropy P Y := by
  rw [rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hprob : (finDistMap P X).prob (X ω) = (finDistMap P Y).prob (Y ω) := by
    simp only [finDistMap_prob]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    simp [h ω' ω]
  rw [hprob]
/-- **Deterministic Data Processing for Entropy (`rvEntropy_le_of_refines`):** If `X` refines `Y` (i.e., `Y` is a
deterministic function of `X`), then `H(Y) ≤ H(X)`. -/
theorem rvEntropy_le_of_refines {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B)
    (h : ∀ ω₁ ω₂ : Ω, X ω₁ = X ω₂ → Y ω₁ = Y ω₂) :
    rvEntropy P Y ≤ rvEntropy P X := by
  rw [rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hp : P.prob ω = 0
  · simp [hp]
  · have hppos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
    have hpx_pos : 0 < (finDistMap P X).prob (X ω) := lt_of_lt_of_le hppos (prob_le_finDistMap_prob P X ω)
    have hle_prob : (finDistMap P X).prob (X ω) ≤ (finDistMap P Y).prob (Y ω) := by
      simp only [finDistMap_prob]
      refine Finset.sum_le_sum fun ω' _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h ω' ω h1) h2
      · exact P.nonneg ω'
      · exact le_rfl
    have hlog : Real.logb 2 ((finDistMap P X).prob (X ω)) ≤ Real.logb 2 ((finDistMap P Y).prob (Y ω)) :=
      Real.logb_le_logb_of_le one_lt_two hpx_pos hle_prob
    nlinarith
/-- Nonnegativity of random-variable entropy. -/
theorem rvEntropy_nonneg {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (P : FinDist Ω) (X : Ω → A) : 0 ≤ rvEntropy P X :=
  shannonEntropy_nonneg _
/-- Entropy of any constant observable is zero. -/
theorem rvEntropy_const {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (P : FinDist Ω) (c : A) : rvEntropy P (fun _ => c) = 0 := by
  rw [rvEntropy_eq_sum_omega]
  refine Finset.sum_eq_zero fun ω _ => ?_
  have h1 : (finDistMap P (fun _ => c)).prob c = 1 := by simp [finDistMap_prob, P.sum_one]
  simp [h1]
/-- Entropy never exceeds `log₂ |A|`. -/
theorem rvEntropy_le_logb_card {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A] [DecidableEq A]
    (P : FinDist Ω) (X : Ω → A) : rvEntropy P X ≤ Real.logb 2 (Fintype.card A) :=
  shannonEntropy_le_logb_card _
/-- Composing an observable with a function cannot increase entropy. -/
theorem rvEntropy_comp_le {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (f : A → B) :
    rvEntropy P (f ∘ X) ≤ rvEntropy P X :=
  rvEntropy_le_of_refines P X (f ∘ X) fun _ _ h => congrArg f h
/-- Conditional entropy is nonnegative: `0 ≤ H(X | Y)`. -/
theorem rvCondEntropy_nonneg {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    0 ≤ rvCondEntropy P X Y := by
  unfold rvCondEntropy
  have h := rvEntropy_le_of_refines P (fun ω => (X ω, Y ω)) Y (fun _ _ h => congrArg Prod.snd h); linarith
/-- Deterministic characterization of zero conditional entropy: `H(X | Y) = 0` iff `Y` uniquely determines `X` on
the support of `P`. -/
theorem rvCondEntropy_eq_zero_iff {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    rvCondEntropy P X Y = 0 ↔ ∀ x₁ x₂ : A, ∀ y : B, 0 < (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y) →
        0 < (finDistMap P (fun ω => (X ω, Y ω))).prob (x₂, y) →
        x₁ = x₂ := by
  have hexpand : rvCondEntropy P X Y = ∑ ω : Ω, P.prob ω * Real.logb 2
        ((finDistMap P Y).prob (Y ω) / (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω)) := by
    unfold rvCondEntropy; rw [rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : P.prob ω = 0
    · simp [hp]
    · have hppos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
      have hxy_pos : 0 < (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω) :=
        lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (X ω, Y ω)) ω)
      have hy_pos : 0 < (finDistMap P Y).prob (Y ω) := lt_of_lt_of_le hppos (prob_le_finDistMap_prob P Y ω)
      rw [Real.logb_div hy_pos.ne' hxy_pos.ne']; ring
  have hterm_nonneg : ∀ ω : Ω, 0 ≤ P.prob ω * Real.logb 2
      ((finDistMap P Y).prob (Y ω) / (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω)) := by
    intro ω
    by_cases hp : P.prob ω = 0
    · simp [hp]
    · have hppos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
      have hxy_pos : 0 < (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω) :=
        lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (X ω, Y ω)) ω)
      have hle : (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω) ≤ (finDistMap P Y).prob (Y ω) := by
        simp only [finDistMap_prob]
        refine Finset.sum_le_sum fun ω' _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (congrArg Prod.snd h1) h2
        · exact P.nonneg ω'
        · exact le_rfl
      have hge1 : 1 ≤ (finDistMap P Y).prob (Y ω) / (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω) :=
        (one_le_div hxy_pos).mpr hle
      exact mul_nonneg hppos.le (Real.logb_nonneg one_lt_two hge1)
  rw [hexpand, Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hterm_nonneg ω]; constructor
  · intro hall x₁ x₂ y h1 h2
    have hex1 : ∃ ω₁ : Ω, X ω₁ = x₁ ∧ Y ω₁ = y ∧ 0 < P.prob ω₁ := by
      by_contra hnone
      push Not at hnone
      have h0 : (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y) ≤ 0 := by
        rw [finDistMap_prob]
        refine Finset.sum_nonpos fun ω _ => ?_
        split_ifs with hxy
        · exact hnone ω (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
        · exact le_rfl
      linarith
    have hex2 : ∃ ω₂ : Ω, X ω₂ = x₂ ∧ Y ω₂ = y ∧ 0 < P.prob ω₂ := by
      by_contra hnone
      push Not at hnone
      have h0 : (finDistMap P (fun ω => (X ω, Y ω))).prob (x₂, y) ≤ 0 := by
        rw [finDistMap_prob]
        refine Finset.sum_nonpos fun ω _ => ?_
        split_ifs with hxy
        · exact hnone ω (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
        · exact le_rfl
      linarith
    rcases hex1 with ⟨ω₁, hx₁, hy₁, hp₁⟩; rcases hex2 with ⟨ω₂, hx₂, hy₂, hp₂⟩
    have hzero1 := hall ω₁ (Finset.mem_univ ω₁); rw [hx₁, hy₁] at hzero1
    have hlog1 : Real.logb 2 ((finDistMap P Y).prob y / (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y)) = 0 :=
      (mul_eq_zero.mp hzero1).resolve_left hp₁.ne'
    have hpos_div : 0 < (finDistMap P Y).prob y / (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y) := by
      refine div_pos ?_ h1
      rw [← hy₁]; exact lt_of_lt_of_le hp₁ (prob_le_finDistMap_prob P Y ω₁)
    have hdiv1 : (finDistMap P Y).prob y / (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y) = 1 := by
      have hln : Real.log ((finDistMap P Y).prob y / (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y)) = 0 := by
        rw [Real.logb] at hlog1; exact (div_eq_zero_iff.mp hlog1).resolve_right (Real.log_pos one_lt_two).ne'
      have := congrArg Real.exp hln; rwa [Real.exp_log hpos_div, Real.exp_zero] at this
    have heq_prob : (finDistMap P Y).prob y = (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y) :=
      (div_eq_one_iff_eq h1.ne').mp hdiv1
    by_contra hne
    have hsub : (finDistMap P (fun ω => (X ω, Y ω))).prob (x₁, y) +
        (finDistMap P (fun ω => (X ω, Y ω))).prob (x₂, y) ≤ (finDistMap P Y).prob y := by
      simp only [finDistMap_prob, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hy : Y ω = y
      · by_cases h1' : X ω = x₁
        · simp [hy, h1', hne]
        · by_cases h2' : X ω = x₂
          · simp [hy, h2', Ne.symm hne]
          · simp [hy, h1', h2', P.nonneg ω]
      · simp [hy]
    linarith
  · intro hdet ω _
    by_cases hp : P.prob ω = 0
    · simp [hp]
    · have hppos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
      have hxy_pos : 0 < (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω) :=
        lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (X ω, Y ω)) ω)
      have heq_prob : (finDistMap P Y).prob (Y ω) = (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω, Y ω) := by
        simp only [finDistMap_prob]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases hy' : Y ω' = Y ω
        · by_cases hp' : P.prob ω' = 0
          · simp [hy', hp']
          · have hp'pos : 0 < P.prob ω' := lt_of_le_of_ne (P.nonneg ω') (Ne.symm hp')
            have hxy'_pos : 0 < (finDistMap P (fun ω => (X ω, Y ω))).prob (X ω', Y ω) := by
              rw [← hy']; exact lt_of_lt_of_le hp'pos (prob_le_finDistMap_prob P (fun ω => (X ω, Y ω)) ω')
            have hx' : X ω' = X ω := hdet (X ω') (X ω) (Y ω) hxy'_pos hxy_pos; simp [hy', hx']
        · simp [hy']
      rw [heq_prob, div_self hxy_pos.ne', Real.logb_one, mul_zero]
/-- Conditional independence predicate `X ⊥ Y | Z`: on every triple `(x, y, z)`, `P(x, y, z) * P(z) = P(x, z) *
P(y, z)`. -/
def IsCondIndep {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : Prop :=
  ∀ (x : A) (y : B) (z : C), (finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob (x, y, z) * (finDistMap P Z).prob z =
      (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z) * (finDistMap P (fun ω => (Y ω, Z ω))).prob (y, z)
/-- Unconditional independence predicate `X ⊥ Y`: `P(x, y) = P(x) * P(y)`. -/
def IsIndep {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ (x : A) (y : B), (finDistMap P (fun ω => (X ω, Y ω))).prob (x, y) =
      (finDistMap P X).prob x * (finDistMap P Y).prob y
-- Auxiliary conditionally-independent reference distribution `q(x, y, z) = P(x,z) P(y,z) / P(z)`.
private noncomputable def condIndepRefDist {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : FinDist (A × B × C) where
  prob xyz := if (finDistMap P Z).prob xyz.2.2 = 0 then 0
    else (finDistMap P (fun ω => (X ω, Z ω))).prob (xyz.1, xyz.2.2) *
         (finDistMap P (fun ω => (Y ω, Z ω))).prob (xyz.2.1, xyz.2.2) /
         (finDistMap P Z).prob xyz.2.2
  nonneg xyz := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg
        (mul_nonneg ((finDistMap P _).nonneg _) ((finDistMap P _).nonneg _))
        ((finDistMap P Z).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hreord : (∑ x : A, ∑ y : B, ∑ z : C, if (finDistMap P Z).prob z = 0 then 0
          else (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z) *
               (finDistMap P (fun ω => (Y ω, Z ω))).prob (y, z) / (finDistMap P Z).prob z) =
        ∑ z : C, if (finDistMap P Z).prob z = 0 then 0
          else ((∑ x : A, (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z)) *
                (∑ y : B, (finDistMap P (fun ω => (Y ω, Z ω))).prob (y, z))) /
               (finDistMap P Z).prob z := by
      trans (∑ x : A, ∑ z : C, ∑ y : B, if (finDistMap P Z).prob z = 0 then 0
        else (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z) *
             (finDistMap P (fun ω => (Y ω, Z ω))).prob (y, z) / (finDistMap P Z).prob z)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · simp
      · simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hreord]
    have hmargX : ∀ z : C, (∑ x : A, (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z)) = (finDistMap P Z).prob z := by
      intro z; simp only [finDistMap_prob]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hz : Z ω = z
      · rw [Finset.sum_eq_single (X ω)]
        · simp [hz]
        · intro x _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hz]
    have hmargY : ∀ z : C, (∑ y : B, (finDistMap P (fun ω => (Y ω, Z ω))).prob (y, z)) = (finDistMap P Z).prob z := by
      intro z; simp only [finDistMap_prob]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hz : Z ω = z
      · rw [Finset.sum_eq_single (Y ω)]
        · simp [hz]
        · intro y _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hz]
    have hsimp : ∀ z : C, (if (finDistMap P Z).prob z = 0 then 0
         else ((∑ x : A, (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z)) *
               (∑ y : B, (finDistMap P (fun ω => (Y ω, Z ω))).prob (y, z))) /
              (finDistMap P Z).prob z) = (finDistMap P Z).prob z := by
      intro z; rw [hmargX z, hmargY z]
      split_ifs with hz
      · exact hz.symm
      · exact mul_div_cancel_right₀ _ hz
    simp_rw [hsimp]; exact (finDistMap P Z).sum_one
/-- Conditional mutual information equals the KL divergence from `P_{XYZ}` to the conditionally independent
reference distribution `P_{XZ} P_{YZ} / P_Z`. -/
theorem rvCondMutualInfo_eq_klDiv {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    rvCondMutualInfo P X Y Z =
      klDiv (finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob (condIndepRefDist P X Y Z).prob := by
  have hkl : klDiv (finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob (condIndepRefDist P X Y Z).prob =
      ∑ ω : Ω, P.prob ω * Real.logb 2
        ((finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob (X ω, Y ω, Z ω) /
          (condIndepRefDist P X Y Z).prob (X ω, Y ω, Z ω)) := by
    unfold klDiv
    have h1 : ∀ t : A × B × C, (finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob t *
          Real.logb 2 ((finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob t / (condIndepRefDist P X Y Z).prob t) =
        ∑ ω : Ω, if (X ω, Y ω, Z ω) = t then
          P.prob ω * Real.logb 2 ((finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob t /
            (condIndepRefDist P X Y Z).prob t) else 0 := by
      intro t; rw [finDistMap_prob, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => by simp
  rw [hkl]; unfold rvCondMutualInfo
  rw [rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : P.prob ω = 0
  · simp [hp]
  · have hppos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
    have hxyz : 0 < (finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob (X ω, Y ω, Z ω) :=
      lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (X ω, Y ω, Z ω)) ω)
    have hxz : 0 < (finDistMap P (fun ω => (X ω, Z ω))).prob (X ω, Z ω) :=
      lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (X ω, Z ω)) ω)
    have hyz : 0 < (finDistMap P (fun ω => (Y ω, Z ω))).prob (Y ω, Z ω) :=
      lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (Y ω, Z ω)) ω)
    have hz : 0 < (finDistMap P Z).prob (Z ω) := lt_of_lt_of_le hppos (prob_le_finDistMap_prob P Z ω)
    have href : (condIndepRefDist P X Y Z).prob (X ω, Y ω, Z ω) =
        (finDistMap P (fun ω => (X ω, Z ω))).prob (X ω, Z ω) *
        (finDistMap P (fun ω => (Y ω, Z ω))).prob (Y ω, Z ω) / (finDistMap P Z).prob (Z ω) := by
      simp [condIndepRefDist, hz.ne']
    rw [href]
    have hqpos : 0 < (finDistMap P (fun ω => (X ω, Z ω))).prob (X ω, Z ω) *
        (finDistMap P (fun ω => (Y ω, Z ω))).prob (Y ω, Z ω) / (finDistMap P Z).prob (Z ω) :=
      div_pos (mul_pos hxz hyz) hz
    rw [Real.logb_div hxyz.ne' hqpos.ne', Real.logb_div (mul_pos hxz hyz).ne' hz.ne', Real.logb_mul hxz.ne' hyz.ne']
    ring
/-- Support domination lemma for `condIndepRefDist`. -/
private lemma condIndepRefDist_dom {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    ∀ t : A × B × C, 0 < (finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob t → 0 < (condIndepRefDist P X Y Z).prob t := by
  rintro ⟨x, y, z⟩ ht
  have hxz : 0 < (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z) := by
    rw [show (fun ω => (X ω, Z ω)) = (fun t : A × B × C => (t.1, t.2.2)) ∘
      (fun ω => (X ω, Y ω, Z ω)) from rfl, ← finDistMap_comp]
    exact lt_of_lt_of_le ht (prob_le_finDistMap_prob _ (fun t : A × B × C => (t.1, t.2.2)) (x, y, z))
  have hyz : 0 < (finDistMap P (fun ω => (Y ω, Z ω))).prob (y, z) := by
    rw [show (fun ω => (Y ω, Z ω)) = (fun t : A × B × C => (t.2.1, t.2.2)) ∘
      (fun ω => (X ω, Y ω, Z ω)) from rfl, ← finDistMap_comp]
    exact lt_of_lt_of_le ht (prob_le_finDistMap_prob _ (fun t : A × B × C => (t.2.1, t.2.2)) (x, y, z))
  have hz : 0 < (finDistMap P Z).prob z := by
    rw [show Z = (fun t : A × B × C => t.2.2) ∘ (fun ω => (X ω, Y ω, Z ω)) from rfl, ← finDistMap_comp]
    exact lt_of_lt_of_le ht (prob_le_finDistMap_prob _ (fun t : A × B × C => t.2.2) (x, y, z))
  simp [condIndepRefDist, hz.ne']; exact div_pos (mul_pos hxz hyz) hz
/-- **Nonnegativity of Conditional Mutual Information (`rvCondMutualInfo_nonneg`):** `0 ≤ I(X; Y | Z)` for all
random variables `X, Y, Z`. -/
theorem rvCondMutualInfo_nonneg {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    0 ≤ rvCondMutualInfo P X Y Z := by
  rw [rvCondMutualInfo_eq_klDiv]; exact klDiv_finDist_nonneg _ _ (condIndepRefDist_dom P X Y Z)
/-- **Equality Condition for Conditional Mutual Information (`rvCondMutualInfo_eq_zero_iff`):** `I(X; Y | Z) = 0`
if and only if `X` and `Y` are conditionally independent given `Z`. -/
theorem rvCondMutualInfo_eq_zero_iff {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    rvCondMutualInfo P X Y Z = 0 ↔ IsCondIndep P X Y Z := by
  rw [rvCondMutualInfo_eq_klDiv, klDiv_finDist_eq_zero_iff _ _ (condIndepRefDist_dom P X Y Z)]; constructor
  · intro heq x y z
    have hpt := congrFun heq (x, y, z); dsimp only [condIndepRefDist] at hpt
    split_ifs at hpt with hz
    · rw [hz, mul_zero]
      have hxz0 : (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z) = 0 := by
        have hle : (finDistMap P (fun ω => (X ω, Z ω))).prob (x, z) ≤ (finDistMap P Z).prob z := by
          rw [show Z = Prod.snd ∘ (fun ω => (X ω, Z ω)) from rfl, ← finDistMap_comp]
          exact prob_le_finDistMap_prob _ Prod.snd (x, z)
        linarith [(finDistMap P (fun ω => (X ω, Z ω))).nonneg (x, z)]
      rw [hxz0, zero_mul]
    · rw [hpt, div_mul_cancel₀ _ hz]
  · intro hci; funext ⟨x, y, z⟩; dsimp only [condIndepRefDist]
    split_ifs with hz
    · have hle : (finDistMap P (fun ω => (X ω, Y ω, Z ω))).prob (x, y, z) ≤ (finDistMap P Z).prob z := by
        rw [show Z = (fun t : A × B × C => t.2.2) ∘ (fun ω => (X ω, Y ω, Z ω)) from rfl, ← finDistMap_comp]
        exact prob_le_finDistMap_prob _ (fun t : A × B × C => t.2.2) (x, y, z)
      linarith [(finDistMap P (fun ω => (X ω, Y ω, Z ω))).nonneg (x, y, z)]
    · exact (eq_div_iff hz).mpr (hci x y z)
/-- Mutual information equals conditional mutual information given a constant variable. -/
theorem rvMutualInfo_eq_condMutualInfo_unit {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    rvMutualInfo P X Y = rvCondMutualInfo P X Y (fun _ => ()) := by
  unfold rvMutualInfo rvCondMutualInfo
  have h1 : rvEntropy P (fun ω => (X ω, ())) = rvEntropy P X := rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
  have h2 : rvEntropy P (fun ω => (Y ω, ())) = rvEntropy P Y := rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
  have h3 : rvEntropy P (fun ω => (X ω, Y ω, ())) = rvEntropy P (fun ω => (X ω, Y ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
  have h4 : rvEntropy P (fun _ : Ω => ()) = 0 := rvEntropy_const P (); rw [h1, h2, h3, h4]; ring
/-- Nonnegativity of mutual information: `0 ≤ I(X; Y)`. -/
theorem rvMutualInfo_nonneg {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    0 ≤ rvMutualInfo P X Y := by
  rw [rvMutualInfo_eq_condMutualInfo_unit]; exact rvCondMutualInfo_nonneg _ _ _ _
/-- Mutual information vanishes if and only if `X` and `Y` are independent. -/
theorem rvMutualInfo_eq_zero_iff {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    rvMutualInfo P X Y = 0 ↔ IsIndep P X Y := by
  rw [rvMutualInfo_eq_condMutualInfo_unit, rvCondMutualInfo_eq_zero_iff]; unfold IsCondIndep IsIndep
  have hunit : (finDistMap P (fun _ : Ω => ())).prob () = 1 := by simp [finDistMap_prob, P.sum_one]
  have hxy : ∀ x y, (finDistMap P (fun ω => (X ω, Y ω, ()))).prob (x, y, ()) =
      (finDistMap P (fun ω => (X ω, Y ω))).prob (x, y) := by
    intro x y; simp [finDistMap_prob]
  have hx : ∀ x, (finDistMap P (fun ω => (X ω, ()))).prob (x, ()) = (finDistMap P X).prob x := by
    intro x; simp [finDistMap_prob]
  have hy : ∀ y, (finDistMap P (fun ω => (Y ω, ()))).prob (y, ()) = (finDistMap P Y).prob y := by
    intro y; simp [finDistMap_prob]
  constructor
  · intro h x y
    have h0 := h x y (); rwa [hunit, mul_one, hxy, hx, hy] at h0
  · intro h x y z; cases z; rw [hunit, mul_one, hxy, hx, hy]; exact h x y
/-- Symmetry of mutual information: `I(X; Y) = I(Y; X)`. -/
theorem rvMutualInfo_symm {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    rvMutualInfo P X Y = rvMutualInfo P Y X := by
  unfold rvMutualInfo
  have h := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, Y ω)) (fun ω => (Y ω, X ω))
    (fun _ _ => by simp [and_comm])
  rw [h]; ring
/-- Symmetry of conditional mutual information: `I(X; Y | Z) = I(Y; X | Z)`. -/
theorem rvCondMutualInfo_symm {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    rvCondMutualInfo P X Y Z = rvCondMutualInfo P Y X Z := by
  unfold rvCondMutualInfo
  have h := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, Y ω, Z ω)) (fun ω => (Y ω, X ω, Z ω))
    (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
  rw [h]; ring
/-- Conditioning reduces entropy: `H(X | Y) ≤ H(X)`. -/
theorem rvCondEntropy_le_entropy {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    rvCondEntropy P X Y ≤ rvEntropy P X := by
  have h := rvMutualInfo_nonneg P X Y; unfold rvMutualInfo at h; unfold rvCondEntropy; linarith
/-- Extra conditioning reduces conditional entropy: `H(X | Y, Z) ≤ H(X | Z)`. -/
theorem rvCondEntropy_pair_le {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    rvCondEntropy P X (fun ω => (Y ω, Z ω)) ≤ rvCondEntropy P X Z := by
  have h := rvCondMutualInfo_nonneg P X Y Z; unfold rvCondMutualInfo at h; unfold rvCondEntropy
  have h1 : rvEntropy P (fun ω => (X ω, (Y ω, Z ω))) = rvEntropy P (fun ω => (X ω, Y ω, Z ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
  rw [h1]; linarith
/-- Chain rule for mutual information: `I(X; Y, Z) = I(X; Z) + I(X; Y | Z)`. -/
theorem rvMutualInfo_chain_right {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    rvMutualInfo P X (fun ω => (Y ω, Z ω)) = rvMutualInfo P X Z + rvCondMutualInfo P X Y Z := by
  unfold rvMutualInfo rvCondMutualInfo
  have h1 : rvEntropy P (fun ω => (X ω, (Y ω, Z ω))) = rvEntropy P (fun ω => (X ω, Y ω, Z ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
  rw [h1]; ring
/-- Chain rule for conditional mutual information: `I(X; (Y₁, Y₂) | Z) = I(X; Y₂ | Z) + I(X; Y₁ | (Y₂, Z))`. -/
theorem rvCondMutualInfo_chain_right {Ω A B₁ B₂ C : Type*} [Fintype Ω] [Fintype A]
    [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y₁ : Ω → B₁) (Y₂ : Ω → B₂) (Z : Ω → C) :
    rvCondMutualInfo P X (fun ω => (Y₁ ω, Y₂ ω)) Z =
      rvCondMutualInfo P X Y₂ Z + rvCondMutualInfo P X Y₁ (fun ω => (Y₂ ω, Z ω)) := by
  unfold rvCondMutualInfo
  have h1 : rvEntropy P (fun ω => ((Y₁ ω, Y₂ ω), Z ω)) = rvEntropy P (fun ω => (Y₁ ω, (Y₂ ω, Z ω))) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_assoc]
  have h2 : rvEntropy P (fun ω => (X ω, (Y₁ ω, Y₂ ω), Z ω)) = rvEntropy P (fun ω => (X ω, Y₁ ω, (Y₂ ω, Z ω))) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_assoc]
  have h3 : rvEntropy P (fun ω => (X ω, (Y₂ ω, Z ω))) = rvEntropy P (fun ω => (X ω, Y₂ ω, Z ω)) :=
    rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
  rw [h1, h2, h3]; ring
/-- **Data Processing Inequality (`data_processing_ineq`):** If `X - Y - Z` is a Markov chain (`IsCondIndep P X Z
Y`), then `I(X; Z) ≤ I(X; Y)`. -/
theorem data_processing_ineq {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (hmarkov : IsCondIndep P X Z Y) :
    rvMutualInfo P X Z ≤ rvMutualInfo P X Y := by
  have h1 := rvMutualInfo_chain_right P X Y Z
  have h2 := rvMutualInfo_chain_right P X Z Y
  have hpair : rvMutualInfo P X (fun ω => (Y ω, Z ω)) = rvMutualInfo P X (fun ω => (Z ω, Y ω)) := by
    unfold rvMutualInfo
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => (Y ω, Z ω)) (fun ω => (Z ω, Y ω))
      (fun _ _ => by simp [and_comm])
    have hb := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, (Y ω, Z ω)))
      (fun ω => (X ω, (Z ω, Y ω))) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    rw [ha, hb]
  have hzero : rvCondMutualInfo P X Z Y = 0 := (rvCondMutualInfo_eq_zero_iff P X Z Y).mpr hmarkov
  have hnn : 0 ≤ rvCondMutualInfo P X Y Z := rvCondMutualInfo_nonneg P X Y Z; linarith
/-- Conditional Data Processing Inequality: if `X - (Y, W) - Z` is Markov (`IsCondIndep P X Z (Y, W)`), then `I(X;
Z | W) ≤ I(X; Y | W)`. -/
theorem cond_data_processing_ineq {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (W : Ω → D)
    (hmarkov : IsCondIndep P X Z (fun ω => (Y ω, W ω))) :
    rvCondMutualInfo P X Z W ≤ rvCondMutualInfo P X Y W := by
  have h1 := rvCondMutualInfo_chain_right P X Y Z W
  have h2 := rvCondMutualInfo_chain_right P X Z Y W
  have hpair : rvCondMutualInfo P X (fun ω => (Y ω, Z ω)) W = rvCondMutualInfo P X (fun ω => (Z ω, Y ω)) W := by
    unfold rvCondMutualInfo
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => ((Y ω, Z ω), W ω))
      (fun ω => ((Z ω, Y ω), W ω)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    have hb := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, (Y ω, Z ω), W ω))
      (fun ω => (X ω, (Z ω, Y ω), W ω)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    rw [ha, hb]
  have hzero : rvCondMutualInfo P X Z (fun ω => (Y ω, W ω)) = 0 :=
    (rvCondMutualInfo_eq_zero_iff P X Z (fun ω => (Y ω, W ω))).mpr hmarkov
  have hnn : 0 ≤ rvCondMutualInfo P X Y (fun ω => (Z ω, W ω)) := rvCondMutualInfo_nonneg _ _ _ _; linarith
/-- Deterministic processing reduces mutual information: `I(X; f(Y)) ≤ I(X; Y)`. -/
theorem rvMutualInfo_comp_right_le {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) (f : B → C) :
    rvMutualInfo P X (f ∘ Y) ≤ rvMutualInfo P X Y := by
  change rvMutualInfo P X (fun ω => f (Y ω)) ≤ rvMutualInfo P X Y
  have h1 := rvMutualInfo_chain_right P X (fun ω => f (Y ω)) Y
  have h2 := rvMutualInfo_chain_right P X Y (fun ω => f (Y ω))
  have hpair : rvMutualInfo P X (fun ω => (f (Y ω), Y ω)) = rvMutualInfo P X (fun ω => (Y ω, f (Y ω))) := by
    unfold rvMutualInfo
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => (f (Y ω), Y ω)) (fun ω => (Y ω, f (Y ω)))
      (fun _ _ => by simp [and_comm])
    have hb := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, (f (Y ω), Y ω)))
      (fun ω => (X ω, (Y ω, f (Y ω)))) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    rw [ha, hb]
  have hzero : rvCondMutualInfo P X (fun ω => f (Y ω)) Y = 0 := by
    unfold rvCondMutualInfo
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => (f (Y ω), Y ω)) Y
      (fun _ _ => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (congrArg f h) h⟩)
    have hb := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, f (Y ω), Y ω))
      (fun ω => (X ω, Y ω))
      (fun _ _ => ⟨fun h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2,
        fun h => Prod.ext (Prod.mk.inj h).1
          (Prod.ext (congrArg f (Prod.mk.inj h).2) (Prod.mk.inj h).2)⟩)
    rw [ha, hb]; ring
  have hnn : 0 ≤ rvCondMutualInfo P X Y (fun ω => f (Y ω)) := rvCondMutualInfo_nonneg _ _ _ _; linarith
/-- Error probability `P(M ≠ Mhat)` between two observables with values in `A`. -/
def errorProb {Ω A : Type*} [Fintype Ω] [DecidableEq A] (P : FinDist Ω) (M Mhat : Ω → A) : ℝ :=
  ∑ ω : Ω, if M ω ≠ Mhat ω then P.prob ω else 0
/-- Error probability lies in `[0, 1]`. -/
theorem errorProb_mem_Icc {Ω A : Type*} [Fintype Ω] [DecidableEq A] (P : FinDist Ω) (M Mhat : Ω → A) :
    0 ≤ errorProb P M Mhat ∧ errorProb P M Mhat ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun ω _ => by split_ifs; exact P.nonneg ω; exact le_rfl, ?_⟩
  calc errorProb P M Mhat ≤ ∑ ω : Ω, P.prob ω :=
        Finset.sum_le_sum fun ω _ => by split_ifs; exact le_rfl; exact P.nonneg ω
    _ = 1 := P.sum_one
/-- **Fano's Inequality (`fano_inequality`):** For any random variables `M, Mhat : Ω → A` on a finite alphabet with
`2 ≤ |A|`, `H(M | Mhat) ≤ h₂(P_e) + P_e * log₂(|A| - 1)` where `P_e = P(M ≠ Mhat)`. -/
theorem fano_inequality {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (hcard : 2 ≤ Fintype.card A) (P : FinDist Ω) (M Mhat : Ω → A) :
    rvCondEntropy P M Mhat ≤ binaryEntropy (errorProb P M Mhat) +
        errorProb P M Mhat * Real.logb 2 ((Fintype.card A : ℝ) - 1) := by
  set pe := errorProb P M Mhat
  have hpe := errorProb_mem_Icc P M Mhat
  let E : Ω → Bool := fun ω => decide (M ω ≠ Mhat ω)
  have hchain : rvCondEntropy P M Mhat ≤ rvEntropy P E + rvCondEntropy P M (fun ω => (E ω, Mhat ω)) := by
    have h1 : rvEntropy P (fun ω => (M ω, Mhat ω)) = rvEntropy P (fun ω => (M ω, (E ω, Mhat ω))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]; constructor
        · intro h
          exact ⟨h.1, by simp [E, h.1, h.2], h.2⟩
        · intro h; exact ⟨h.1, h.2.2⟩
    have h2 : rvEntropy P (fun ω => (E ω, Mhat ω)) - rvEntropy P Mhat ≤ rvEntropy P E :=
      rvCondEntropy_le_entropy P E Mhat
    unfold rvCondEntropy; linarith
  have hHE : rvEntropy P E = binaryEntropy pe := by
    rw [binaryEntropy_eq_shannonEntropy pe hpe.1 hpe.2]; unfold rvEntropy; congr 1; apply finDist_eq_of_prob_eq
    funext b; cases b
    · simp only [finDistMap_prob, E, decide_eq_false_iff_not, not_not]
      have hsplit : (∑ ω : Ω, if M ω = Mhat ω then P.prob ω else 0) + pe = 1 := by
        unfold pe errorProb; rw [← Finset.sum_add_distrib]
        have hpt : ∀ ω : Ω, (if M ω = Mhat ω then P.prob ω else 0) +
            (if M ω ≠ Mhat ω then P.prob ω else 0) = P.prob ω := by
          intro ω; by_cases h : M ω = Mhat ω <;> simp [h]
        simp_rw [hpt]; exact P.sum_one
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [finDistMap_prob, E, decide_eq_true_eq, ↓reduceIte]; rfl
  have hcond_le : rvCondEntropy P M (fun ω => (E ω, Mhat ω)) ≤ pe * Real.logb 2 ((Fintype.card A : ℝ) - 1) := by
    have hm1_pos : (0 : ℝ) < (Fintype.card A : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hcard
      linarith
    have hsum_form : rvCondEntropy P M (fun ω => (E ω, Mhat ω)) = ∑ p : Bool × A, ∑ m : A,
            -((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, p) *
              Real.logb 2 ((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, p) /
                (finDistMap P (fun ω => (E ω, Mhat ω))).prob p)) := by
      unfold rvCondEntropy; rw [rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega, ← Finset.sum_sub_distrib]
      have hterm_id : ∀ p : Bool × A, ∀ m : A, -((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, p) *
            Real.logb 2 ((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, p) /
              (finDistMap P (fun ω => (E ω, Mhat ω))).prob p)) =
          ∑ ω : Ω, if (M ω, (E ω, Mhat ω)) = (m, p) then
            -(P.prob ω * Real.logb 2 ((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, p) /
                (finDistMap P (fun ω => (E ω, Mhat ω))).prob p)) else 0 := by
        intro p m; rw [finDistMap_prob, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp
      simp_rw [hterm_id]; symm
      rw [← Fintype.sum_prod_type', Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single ((E ω, Mhat ω), M ω)]
      · simp only [↓reduceIte]
        by_cases hp : P.prob ω = 0
        · simp [hp]
        · have hppos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
          have h1 : 0 < (finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (M ω, (E ω, Mhat ω)) :=
            lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (M ω, (E ω, Mhat ω))) ω)
          have h2 : 0 < (finDistMap P (fun ω => (E ω, Mhat ω))).prob (E ω, Mhat ω) :=
            lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (fun ω => (E ω, Mhat ω)) ω)
          rw [Real.logb_div h1.ne' h2.ne']; ring
      · rintro ⟨p, m⟩ _ hne
        have hne' : (M ω, (E ω, Mhat ω)) ≠ (m, p) := fun hc =>
          hne (Prod.ext (Prod.mk.inj hc).2 (Prod.mk.inj hc).1).symm
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_form]
    have hpe_sum : pe = ∑ a : A, (finDistMap P (fun ω => (E ω, Mhat ω))).prob (true, a) := by
      unfold pe errorProb; simp only [finDistMap_prob, E]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hne : M ω = Mhat ω
      · simp [hne]
      · rw [Finset.sum_eq_single (Mhat ω)]
        · simp [hne]
        · intro a _ ha; simp [Ne.symm ha]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hpe_sum, Finset.sum_mul]
    have hfalse : ∀ a : A, (∑ m : A, -((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (false, a)) *
            Real.logb 2 ((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (false, a)) /
              (finDistMap P (fun ω => (E ω, Mhat ω))).prob (false, a)))) = 0 := by
      intro a
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hma : m = a
      · subst hma
        have heq : (finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (false, m)) =
            (finDistMap P (fun ω => (E ω, Mhat ω))).prob (false, m) := by
          simp only [finDistMap_prob, E]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h1 : M ω = Mhat ω <;> by_cases h2 : Mhat ω = m <;> simp [h1, h2]
        rw [heq]
        by_cases hz : (finDistMap P (fun ω => (E ω, Mhat ω))).prob (false, m) = 0
        · simp [hz]
        · simp [div_self hz]
      · have hz : (finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (false, a)) = 0 := by
          simp only [finDistMap_prob, E]
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exfalso
            have hm1 : M ω = m := congrArg Prod.fst h
            have he1 : decide (M ω ≠ Mhat ω) = false := congrArg (fun p => p.2.1) h
            have ha1 : Mhat ω = a := congrArg (fun p => p.2.2) h
            simp only [decide_eq_false_iff_not, not_not] at he1; exact hma (hm1.symm.trans (he1.trans ha1))
          · rfl
        simp [hz]
    have htrue : ∀ a : A, (∑ m : A, -((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (true, a)) *
            Real.logb 2 ((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (true, a)) /
              (finDistMap P (fun ω => (E ω, Mhat ω))).prob (true, a)))) ≤
        (finDistMap P (fun ω => (E ω, Mhat ω))).prob (true, a) * Real.logb 2 ((Fintype.card A : ℝ) - 1) := by
      intro a
      set pa := (finDistMap P (fun ω => (E ω, Mhat ω))).prob (true, a)
      set pma : A → ℝ := fun m => (finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (true, a))
      have hpa_nn : 0 ≤ pa := (finDistMap P _).nonneg _
      have hpma_a : pma a = 0 := by
        simp only [pma, finDistMap_prob, E]
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exfalso
          have hm1 : M ω = a := congrArg Prod.fst h
          have he1 : decide (M ω ≠ Mhat ω) = true := congrArg (fun p => p.2.1) h
          have ha1 : Mhat ω = a := congrArg (fun p => p.2.2) h
          simp only [decide_eq_true_eq] at he1; exact he1 (hm1.trans ha1.symm)
        · rfl
      have hsum_pma : ∑ m ∈ Finset.univ.erase a, pma m = pa := by
        have hall : ∑ m : A, pma m = pa := by
          simp only [pma, pa, finDistMap_prob]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : E ω = true ∧ Mhat ω = a
          · have hpair : (E ω, Mhat ω) = (true, a) := Prod.ext h.1 h.2
            simp only [hpair, ↓reduceIte]; rw [Finset.sum_eq_single (M ω)]
            · simp
            · intro m _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · have hnot : ¬((E ω, Mhat ω) = (true, a)) := fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
            simp only [hnot, ↓reduceIte]
            refine Finset.sum_eq_zero fun m _ => ?_
            split_ifs with h'
            · exact absurd (congrArg Prod.snd h') hnot
            · rfl
        rw [← Finset.add_sum_erase Finset.univ pma (Finset.mem_univ a), hpma_a, zero_add] at hall; exact hall
      have hcard_erase : ((Finset.univ.erase a).card : ℝ) = (Fintype.card A : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card A), Nat.cast_one]
      rcases eq_or_lt_of_le hpa_nn with hpa0 | hpapos
      · have hpma_nn : ∀ m : A, 0 ≤ pma m :=
          fun m => (finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).nonneg (m, (true, a))
        have hall0 : ∀ m : A, pma m = 0 := by
          intro m
          by_cases hm : m = a
          · rw [hm, hpma_a]
          · have hle : pma m ≤ ∑ m' ∈ Finset.univ.erase a, pma m' :=
              Finset.single_le_sum (f := pma) (fun m' _ => hpma_nn m')
                (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
            linarith [hpma_nn m]
        have hzero : (∑ m : A, -(pma m * Real.logb 2 (pma m / pa))) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [hall0 m]
        rw [hzero, ← hpa0, zero_mul]
      · -- Apply log-sum inequality on Finset.univ.erase a with q(m) = pa / (|A| - 1)
        let q : A → ℝ := fun _ => pa / ((Fintype.card A : ℝ) - 1)
        have hls := logSum_ineq (Finset.univ.erase a) pma q
          (fun m _ => (finDistMap P _).nonneg _)
          (fun _ _ => div_nonneg hpapos.le hm1_pos.le)
          (fun _ _ _ => div_pos hpapos hm1_pos)
        have hsum_q : ∑ m ∈ Finset.univ.erase a, q m = pa := by
          simp only [q, Finset.sum_const, nsmul_eq_mul, hcard_erase]; exact mul_div_cancel₀ _ hm1_pos.ne'
        rw [hsum_pma, hsum_q, div_self hpapos.ne', Real.logb_one, mul_zero] at hls
        have hstep : ∑ m ∈ Finset.univ.erase a, pma m * Real.logb 2 (pma m / q m) =
            (∑ m ∈ Finset.univ.erase a, pma m * Real.logb 2 (pma m / pa)) +
              pa * Real.logb 2 ((Fintype.card A : ℝ) - 1) := by
          have hpt : ∀ m ∈ Finset.univ.erase a, pma m * Real.logb 2 (pma m / q m) =
              pma m * Real.logb 2 (pma m / pa) + pma m * Real.logb 2 ((Fintype.card A : ℝ) - 1) := by
            intro m _
            by_cases hm0 : pma m = 0
            · simp [hm0]
            · have hmpos : 0 < pma m := lt_of_le_of_ne ((finDistMap P _).nonneg _) (Ne.symm hm0)
              have hdiv : pma m / q m = (pma m / pa) * ((Fintype.card A : ℝ) - 1) := by
                simp only [q]; field_simp [hpapos.ne', hm1_pos.ne']
              rw [hdiv, Real.logb_mul (div_pos hmpos hpapos).ne' hm1_pos.ne']; ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pma]
        rw [hstep] at hls
        have herase_eq : (∑ m : A, -(pma m * Real.logb 2 (pma m / pa))) =
            -(∑ m ∈ Finset.univ.erase a, pma m * Real.logb 2 (pma m / pa)) := by
          rw [← Finset.sum_neg_distrib,
            ← Finset.add_sum_erase Finset.univ (fun m => -(pma m * Real.logb 2 (pma m / pa)))
              (Finset.mem_univ a), hpma_a]
          simp
        rw [herase_eq]; linarith
    have hfalse_sum : (∑ a : A, ∑ m : A, -((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (false, a)) *
          Real.logb 2 ((finDistMap P (fun ω => (M ω, (E ω, Mhat ω)))).prob (m, (false, a)) /
            (finDistMap P (fun ω => (E ω, Mhat ω))).prob (false, a)))) = 0 :=
      Finset.sum_eq_zero fun a _ => hfalse a
    rw [hfalse_sum, add_zero]; exact Finset.sum_le_sum fun a _ => htrue a
  linarith
/-- **Decoder Fano Inequality (`fano_inequality_of_decoder`):** For any observation `Y : Ω → B` and decoder `dec :
B → A` (`2 ≤ |A|`), `H(M | Y) ≤ h₂(P_e) + P_e * log₂(|A| - 1)` where `P_e = P(M ≠ dec(Y))`. -/
theorem fano_inequality_of_decoder {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (hcard : 2 ≤ Fintype.card A)
    (P : FinDist Ω) (M : Ω → A) (Y : Ω → B) (dec : B → A) :
    rvCondEntropy P M Y ≤ binaryEntropy (errorProb P M (dec ∘ Y)) +
        errorProb P M (dec ∘ Y) * Real.logb 2 ((Fintype.card A : ℝ) - 1) := by
  have hdpi := rvMutualInfo_comp_right_le P M Y dec; unfold rvMutualInfo at hdpi
  have hcond : rvCondEntropy P M Y ≤ rvCondEntropy P M (dec ∘ Y) := by unfold rvCondEntropy; linarith
  exact hcond.trans (fano_inequality hcard P M (dec ∘ Y))
end RandomVariableCalculus
/-! ## Section 3: Sequence Chain Rules and Csiszár's Sum Identity -/
section SequenceChainAndCsiszar
/-- Fixed-type prefix mask of a length-`n` sequence keeping coordinates `< k`. -/
def prefMask {n : ℕ} {α : Type*} (f : Fin n → α) (k : ℕ) : Fin n → Option α :=
  fun j => if j.1 < k then some (f j) else none
/-- Fixed-type suffix mask of a length-`n` sequence keeping coordinates `≥ k`. -/
def suffMask {n : ℕ} {α : Type*} (f : Fin n → α) (k : ℕ) : Fin n → Option α :=
  fun j => if k ≤ j.1 then some (f j) else none
/-- Prefix mask at `k = 0` is identically `none`. -/
lemma prefMask_zero {n : ℕ} {α : Type*} (f : Fin n → α) : prefMask f 0 = fun _ => none := by funext j; simp [prefMask]
/-- Suffix mask at `k = n` is identically `none`. -/
lemma suffMask_self {n : ℕ} {α : Type*} (f : Fin n → α) : suffMask f n = fun _ => none := by
  funext j
  have h : ¬(n ≤ j.1) := Nat.not_le.mpr j.2; simp [suffMask, h]
/-- Prefix mask at `k = n` is injective (determines `f` completely). -/
lemma prefMask_self_eq_iff {n : ℕ} {α : Type*} (f g : Fin n → α) : prefMask f n = prefMask g n ↔ f = g := by
  constructor
  · intro h; funext j
    have hj := congrFun h j; simp [prefMask, j.2] at hj; exact hj
  · intro h; rw [h]
/-- Suffix mask at `k = 0` is injective (determines `f` completely). -/
lemma suffMask_zero_eq_iff {n : ℕ} {α : Type*} (f g : Fin n → α) : suffMask f 0 = suffMask g 0 ↔ f = g := by
  constructor
  · intro h; funext j
    have hj := congrFun h j; simp [suffMask] at hj; exact hj
  · intro h; rw [h]
/-- Extending a prefix mask by coordinate `i` recovers `prefMask f (i + 1)`. -/
lemma prefMask_succ_eq_iff {n : ℕ} {α : Type*} (f g : Fin n → α) (i : Fin n) :
    (prefMask f i.1 = prefMask g i.1 ∧ f i = g i) ↔ prefMask f (i.1 + 1) = prefMask g (i.1 + 1) := by
  constructor
  · rintro ⟨hp, hi⟩; funext j; simp only [prefMask]
    by_cases hlt : j.1 < i.1 + 1
    · simp only [hlt, ↓reduceIte]; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · have hj := congrFun hp j; simp [prefMask, hlt'] at hj; exact congrArg some hj
      · have hji : j = i := Fin.ext heq; rw [hji, hi]
    · simp only [hlt, ↓reduceIte]
  · intro h
    refine ⟨?_, ?_⟩
    · funext j; simp only [prefMask]
      by_cases hlt : j.1 < i.1
      · have hj := congrFun h j
        have hlt' : j.1 < i.1 + 1 := Nat.lt_succ_of_lt hlt; simp [prefMask, hlt'] at hj; simp [hlt, hj]
      · simp [hlt]
    · have hi := congrFun h i; simp [prefMask] at hi; exact hi
/-- Extending a suffix mask by coordinate `i` recovers `suffMask f i`. -/
lemma suffMask_succ_eq_iff {n : ℕ} {α : Type*} (f g : Fin n → α) (i : Fin n) :
    (suffMask f (i.1 + 1) = suffMask g (i.1 + 1) ∧ f i = g i) ↔ suffMask f i.1 = suffMask g i.1 := by
  constructor
  · rintro ⟨hs, hi⟩; funext j; simp only [suffMask]
    by_cases hge : i.1 ≤ j.1
    · simp only [hge, ↓reduceIte]; rcases eq_or_lt_of_le hge with heq | hlt
      · have hji : j = i := Fin.ext heq.symm; rw [hji, hi]
      · have hge' : i.1 + 1 ≤ j.1 := Nat.succ_le_of_lt hlt
        have hj := congrFun hs j; simp [suffMask, hge'] at hj; exact congrArg some hj
    · simp only [hge, ↓reduceIte]
  · intro h
    refine ⟨?_, ?_⟩
    · funext j; simp only [suffMask]
      by_cases hge : i.1 + 1 ≤ j.1
      · have hge' : i.1 ≤ j.1 := Nat.le_of_succ_le hge
        have hj := congrFun h j; simp [suffMask, hge'] at hj; simp [hge, hj]
      · simp [hge]
    · have hi := congrFun h i; simp [suffMask] at hi; exact hi
/-- Telescoping sum helper over `Fin n`. -/
private lemma sum_fin_sub {n : ℕ} (F : ℕ → ℝ) : ∑ i : Fin n, (F (i.1 + 1) - F i.1) = F n - F 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => F (k + 1) - F k)]; exact Finset.sum_range_sub F n
/-- Forward chain rule for conditional sequence entropy: `H(B^n | W) = ∑ i : Fin n, H(B_i | B_{<i}, W)`. -/
theorem rvCondEntropy_seq_chain {n : ℕ} {Ω β γ : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (P : FinDist Ω) (B : Ω → Fin n → β) (W : Ω → γ) :
    rvCondEntropy P B W = ∑ i : Fin n, rvCondEntropy P (fun ω => B ω i) (fun ω => (prefMask (B ω) i.1, W ω)) := by
  let F : ℕ → ℝ := fun k => rvEntropy P (fun ω => (prefMask (B ω) k, W ω))
  have hstep : ∀ i : Fin n, rvCondEntropy P (fun ω => B ω i) (fun ω => (prefMask (B ω) i.1, W ω)) =
        F (i.1 + 1) - F i.1 := by
    intro i; unfold rvCondEntropy F
    have h1 : rvEntropy P (fun ω => (B ω i, (prefMask (B ω) i.1, W ω))) =
        rvEntropy P (fun ω => (prefMask (B ω) (i.1 + 1), W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]; rw [← prefMask_succ_eq_iff (B ω₁) (B ω₂) i]; tauto
    rw [h1]
  simp_rw [hstep, sum_fin_sub]
  have hFn : F n = rvEntropy P (fun ω => (B ω, W ω)) := rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
      simp [prefMask_self_eq_iff]
  have hF0 : F 0 = rvEntropy P W := rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
      simp [prefMask_zero]
  rw [hFn, hF0]; rfl
/-- Reverse chain rule for conditional sequence entropy: `H(A^n | W) = ∑ i : Fin n, H(A_i | A_{>i}, W)`. -/
theorem rvCondEntropy_seq_chain_rev {n : ℕ} {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (P : FinDist Ω) (A : Ω → Fin n → α) (W : Ω → γ) :
    rvCondEntropy P A W =
      ∑ i : Fin n, rvCondEntropy P (fun ω => A ω i) (fun ω => (suffMask (A ω) (i.1 + 1), W ω)) := by
  let G : ℕ → ℝ := fun k => rvEntropy P (fun ω => (suffMask (A ω) k, W ω))
  have hstep : ∀ i : Fin n, rvCondEntropy P (fun ω => A ω i) (fun ω => (suffMask (A ω) (i.1 + 1), W ω)) =
        -(G (i.1 + 1) - G i.1) := by
    intro i; unfold rvCondEntropy G
    have h1 : rvEntropy P (fun ω => (A ω i, (suffMask (A ω) (i.1 + 1), W ω))) =
        rvEntropy P (fun ω => (suffMask (A ω) i.1, W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]; rw [← suffMask_succ_eq_iff (A ω₁) (A ω₂) i]; tauto
    rw [h1]; ring
  simp_rw [hstep, Finset.sum_neg_distrib, sum_fin_sub]
  have hGn : G n = rvEntropy P W := rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
      simp [suffMask_self]
  have hG0 : G 0 = rvEntropy P (fun ω => (A ω, W ω)) := rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
      simp [suffMask_zero_eq_iff]
  rw [hGn, hG0]; unfold rvCondEntropy; ring
/-- Forward chain rule for conditional mutual information with a sequence: `I(X; B^n | W) = ∑ i : Fin n, I(X; B_i |
B_{<i}, W)`. -/
theorem rvCondMutualInfo_seq_chain {n : ℕ} {Ω δ β γ : Type*} [Fintype Ω] [Fintype δ]
    [Fintype β] [Fintype γ] [DecidableEq δ] [DecidableEq β] [DecidableEq γ]
    (P : FinDist Ω) (X : Ω → δ) (B : Ω → Fin n → β) (W : Ω → γ) :
    rvCondMutualInfo P X B W = ∑ i : Fin n,
        rvCondMutualInfo P X (fun ω => B ω i) (fun ω => (prefMask (B ω) i.1, W ω)) := by
  have h1 := rvCondEntropy_seq_chain P B W
  have h2 := rvCondEntropy_seq_chain P B (fun ω => (X ω, W ω))
  have hlhs : rvCondMutualInfo P X B W = rvCondEntropy P B W - rvCondEntropy P B (fun ω => (X ω, W ω)) := by
    unfold rvCondMutualInfo rvCondEntropy
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => (B ω, (X ω, W ω)))
      (fun ω => (X ω, B ω, W ω)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    rw [ha]; ring
  have hrhs : ∀ i : Fin n, rvCondMutualInfo P X (fun ω => B ω i) (fun ω => (prefMask (B ω) i.1, W ω)) =
      rvCondEntropy P (fun ω => B ω i) (fun ω => (prefMask (B ω) i.1, W ω)) -
        rvCondEntropy P (fun ω => B ω i) (fun ω => (prefMask (B ω) i.1, (X ω, W ω))) := by
    intro i; unfold rvCondMutualInfo rvCondEntropy
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, (prefMask (B ω) i.1, W ω)))
      (fun ω => (prefMask (B ω) i.1, (X ω, W ω)))
      (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    have hb := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, B ω i, (prefMask (B ω) i.1, W ω)))
      (fun ω => (B ω i, (prefMask (B ω) i.1, (X ω, W ω))))
      (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    rw [ha, hb]; ring
  rw [hlhs, h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (hrhs i).symm
/-- Reverse chain rule for conditional mutual information with a sequence: `I(X; A^n | W) = ∑ i : Fin n, I(X; A_i |
A_{>i}, W)`. -/
theorem rvCondMutualInfo_seq_chain_rev {n : ℕ} {Ω δ α γ : Type*} [Fintype Ω] [Fintype δ]
    [Fintype α] [Fintype γ] [DecidableEq δ] [DecidableEq α] [DecidableEq γ]
    (P : FinDist Ω) (X : Ω → δ) (A : Ω → Fin n → α) (W : Ω → γ) :
    rvCondMutualInfo P X A W = ∑ i : Fin n,
        rvCondMutualInfo P X (fun ω => A ω i) (fun ω => (suffMask (A ω) (i.1 + 1), W ω)) := by
  have h1 := rvCondEntropy_seq_chain_rev P A W
  have h2 := rvCondEntropy_seq_chain_rev P A (fun ω => (X ω, W ω))
  have hlhs : rvCondMutualInfo P X A W = rvCondEntropy P A W - rvCondEntropy P A (fun ω => (X ω, W ω)) := by
    unfold rvCondMutualInfo rvCondEntropy
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => (A ω, (X ω, W ω)))
      (fun ω => (X ω, A ω, W ω)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    rw [ha]; ring
  have hrhs : ∀ i : Fin n, rvCondMutualInfo P X (fun ω => A ω i) (fun ω => (suffMask (A ω) (i.1 + 1), W ω)) =
      rvCondEntropy P (fun ω => A ω i) (fun ω => (suffMask (A ω) (i.1 + 1), W ω)) -
        rvCondEntropy P (fun ω => A ω i) (fun ω => (suffMask (A ω) (i.1 + 1), (X ω, W ω))) := by
    intro i; unfold rvCondMutualInfo rvCondEntropy
    have ha := rvEntropy_eq_of_same_fibers P (fun ω => (X ω, (suffMask (A ω) (i.1 + 1), W ω)))
      (fun ω => (suffMask (A ω) (i.1 + 1), (X ω, W ω)))
      (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    have hb := rvEntropy_eq_of_same_fibers P
      (fun ω => (X ω, A ω i, (suffMask (A ω) (i.1 + 1), W ω)))
      (fun ω => (A ω i, (suffMask (A ω) (i.1 + 1), (X ω, W ω))))
      (fun _ _ => by simp only [Prod.mk.injEq]; tauto)
    rw [ha, hb]; ring
  rw [hlhs, h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (hrhs i).symm
/-- **Csiszár's Sum Identity (`csiszar_sum_identity`):** For any joint distribution `P` on length-`n` sequences
`A^n, B^n` and auxiliary `W`, `∑ i, I(A_{i+1}^n; B_i | B_1^{i-1}, W) = ∑ i, I(B_1^{i-1}; A_i | A_{i+1}^n, W)`. -/
theorem csiszar_sum_identity {n : ℕ} {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinDist Ω) (A : Ω → Fin n → α) (B : Ω → Fin n → β) (W : Ω → γ) :
    (∑ i : Fin n, rvCondMutualInfo P (fun ω => suffMask (A ω) (i.1 + 1)) (fun ω => B ω i)
        (fun ω => (prefMask (B ω) i.1, W ω))) =
    (∑ i : Fin n, rvCondMutualInfo P (fun ω => prefMask (B ω) i.1) (fun ω => A ω i)
        (fun ω => (suffMask (A ω) (i.1 + 1), W ω))) := by
  let FB : ℕ → ℝ := fun k => rvEntropy P (fun ω => (prefMask (B ω) k, W ω))
  let FA : ℕ → ℝ := fun k => rvEntropy P (fun ω => (suffMask (A ω) k, W ω))
  let FT : ℕ → ℝ := fun k => rvEntropy P (fun ω => (prefMask (B ω) k, suffMask (A ω) k, W ω))
  have hdiff : ∀ i : Fin n, rvCondMutualInfo P (fun ω => suffMask (A ω) (i.1 + 1)) (fun ω => B ω i)
        (fun ω => (prefMask (B ω) i.1, W ω)) -
      rvCondMutualInfo P (fun ω => prefMask (B ω) i.1) (fun ω => A ω i)
        (fun ω => (suffMask (A ω) (i.1 + 1), W ω)) =
      (FB (i.1 + 1) - FB i.1) + (FA (i.1 + 1) - FA i.1) - (FT (i.1 + 1) - FT i.1) := by
    intro i; unfold rvCondMutualInfo FB FA FT
    have h1 : rvEntropy P (fun ω => (suffMask (A ω) (i.1 + 1), (prefMask (B ω) i.1, W ω))) =
        rvEntropy P (fun ω => (prefMask (B ω) i.1, (suffMask (A ω) (i.1 + 1), W ω))) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h2 : rvEntropy P (fun ω => (B ω i, (prefMask (B ω) i.1, W ω))) =
        rvEntropy P (fun ω => (prefMask (B ω) (i.1 + 1), W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]; rw [← prefMask_succ_eq_iff (B ω₁) (B ω₂) i]; tauto
    have h3 : rvEntropy P (fun ω => (A ω i, (suffMask (A ω) (i.1 + 1), W ω))) =
        rvEntropy P (fun ω => (suffMask (A ω) i.1, W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]; rw [← suffMask_succ_eq_iff (A ω₁) (A ω₂) i]; tauto
    have h4 : rvEntropy P (fun ω => (suffMask (A ω) (i.1 + 1), B ω i, (prefMask (B ω) i.1, W ω))) =
        rvEntropy P (fun ω => (prefMask (B ω) (i.1 + 1), suffMask (A ω) (i.1 + 1), W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]; rw [← prefMask_succ_eq_iff (B ω₁) (B ω₂) i]; tauto
    have h5 : rvEntropy P (fun ω => (prefMask (B ω) i.1, A ω i, (suffMask (A ω) (i.1 + 1), W ω))) =
        rvEntropy P (fun ω => (prefMask (B ω) i.1, suffMask (A ω) i.1, W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]; rw [← suffMask_succ_eq_iff (A ω₁) (A ω₂) i]; tauto
    rw [h1, h2, h3, h4, h5]; ring
  have hsum_zero : (∑ i : Fin n, rvCondMutualInfo P (fun ω => suffMask (A ω) (i.1 + 1)) (fun ω => B ω i)
          (fun ω => (prefMask (B ω) i.1, W ω))) -
      (∑ i : Fin n, rvCondMutualInfo P (fun ω => prefMask (B ω) i.1) (fun ω => A ω i)
          (fun ω => (suffMask (A ω) (i.1 + 1), W ω))) = 0 := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hdiff]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_fin_sub, sum_fin_sub, sum_fin_sub]
    have hFB0 : FB 0 = rvEntropy P W := rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [prefMask_zero]
    have hFBn : FB n = rvEntropy P (fun ω => (B ω, W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [prefMask_self_eq_iff]
    have hFA0 : FA 0 = rvEntropy P (fun ω => (A ω, W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [suffMask_zero_eq_iff]
    have hFAn : FA n = rvEntropy P W := rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [suffMask_self]
    have hFT0 : FT 0 = rvEntropy P (fun ω => (A ω, W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [prefMask_zero, suffMask_zero_eq_iff]
    have hFTn : FT n = rvEntropy P (fun ω => (B ω, W ω)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [prefMask_self_eq_iff, suffMask_self]
    rw [hFB0, hFBn, hFA0, hFAn, hFT0, hFTn]; ring
  linarith
end SequenceChainAndCsiszar
/-! ## Section 4: State-Dependent DMC, Gel'fand–Pinsker Functional, and Multi-Letter Fano Converse -/
section GelfandPinskerModelAndConverse
-- Local decidable equality on `Fin m → α` from `[DecidableEq α]`.
local instance decEqFinFun {m : ℕ} {α : Type*} [DecidableEq α] : DecidableEq (Fin m → α) := Fintype.decidablePiFintype
/-- Discrete memoryless channel with random state `S ~ stateDist` and transition kernel `W(y | x, s) = (channel (x,
s)).prob y`. -/
structure StateDMC (S X Y : Type*) [Fintype S] [Fintype Y] where
  -- Stationary memoryless distribution `P_S` of the channel state.
  stateDist : FinDist S
  -- Conditional output distribution `W(· | x, s)` given input `x` and state `s`.
  channel : X × S → FinDist Y
/-- Gel'fand–Pinsker single-letter auxiliary test channel `p(u, x | s)`. -/
structure GPTestChannel (S U X : Type*) [Fintype U] [Fintype X] where
  -- Conditional joint distribution of auxiliary `U` and channel input `X` given state `S`.
  auxKernel : S → FinDist (U × X)
/-- Induced four-variable joint distribution `P_{SUXY}(s, u, x, y) = P_S(s) p(u, x | s) W(y | x, s)` satisfying the
Markov chain `U - (X, S) - Y`. -/
noncomputable def gpJoint {S U X Y : Type*} [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X) : FinDist (S × U × X × Y) where
  prob ω := ch.stateDist.prob ω.1 * (tc.auxKernel ω.1).prob (ω.2.1, ω.2.2.1) * (ch.channel (ω.2.2.1, ω.1)).prob ω.2.2.2
  nonneg ω := mul_nonneg (mul_nonneg (ch.stateDist.nonneg _) ((tc.auxKernel _).nonneg _))
    ((ch.channel _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hy : ∀ s u x, (∑ y : Y, ch.stateDist.prob s * (tc.auxKernel s).prob (u, x) * (ch.channel (x, s)).prob y) =
        ch.stateDist.prob s * (tc.auxKernel s).prob (u, x) := by
      intro s u x; rw [← Finset.mul_sum, (ch.channel (x, s)).sum_one, mul_one]
    simp_rw [hy]
    have hux : ∀ s, (∑ u : U, ∑ x : X, ch.stateDist.prob s * (tc.auxKernel s).prob (u, x)) = ch.stateDist.prob s := by
      intro s; simp_rw [← Finset.mul_sum]
      have h1 : (∑ u : U, ∑ x : X, (tc.auxKernel s).prob (u, x)) = 1 := by
        rw [← Fintype.sum_prod_type]; exact (tc.auxKernel s).sum_one
      rw [h1, mul_one]
    simp_rw [hux]; exact ch.stateDist.sum_one
/-- Gel'fand–Pinsker single-letter achievable rate functional `I(U; Y) - I(U; S)`. -/
noncomputable def gpRate {S U X Y : Type*} [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq U] [DecidableEq Y]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X) : ℝ :=
  rvMutualInfo (gpJoint ch tc) (fun ω => ω.2.1) (fun ω => ω.2.2.2) -
    rvMutualInfo (gpJoint ch tc) (fun ω => ω.2.1) (fun ω => ω.1)
/-- Deterministic-encoder Gel'fand–Pinsker test channel specified by `p(u | s)` and `x = f(u, s)`. -/
def detGPTestChannel {S U X : Type*} [Fintype U] [Fintype X] [DecidableEq U] [DecidableEq X]
    (pU : S → FinDist U) (enc : U × S → X) : GPTestChannel S U X where
  auxKernel s := finDistMap (pU s) (fun u => (u, enc (u, s)))
/-- Under `gpJoint ch tc`, `U` and `Y` are conditionally independent given `(X, S)` (the Markov chain `U - (X, S) -
Y`). -/
theorem gpJoint_markov {S U X Y : Type*} [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq U] [DecidableEq X] [DecidableEq Y]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X) :
    IsCondIndep (gpJoint ch tc) (fun ω => ω.2.1) (fun ω => ω.2.2.2)
      (fun ω => (ω.2.2.1, ω.1)) := by
  intro u y ⟨x, s⟩
  have h1 : (finDistMap (gpJoint ch tc) (fun ω => (ω.2.1, ω.2.2.2, (ω.2.2.1, ω.1)))).prob (u, y, (x, s)) =
      ch.stateDist.prob s * (tc.auxKernel s).prob (u, x) * (ch.channel (x, s)).prob y := by
    rw [finDistMap_prob, Finset.sum_eq_single (s, u, x, y)]
    · simp [gpJoint]
    · rintro ⟨s', u', x', y'⟩ _ hne
      have hcond : ¬((u', y', (x', s')) = (u, y, (x, s))) := by
        intro hc; apply hne
        rcases Prod.mk.inj hc with ⟨hu, hyz⟩; rcases Prod.mk.inj hyz with ⟨hy, hxs⟩
        rcases Prod.mk.inj hxs with ⟨hx, hs⟩; simp [hs, hu, hx, hy]
      simp [hcond]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : (finDistMap (gpJoint ch tc) (fun ω => (ω.2.1, (ω.2.2.1, ω.1)))).prob (u, (x, s)) =
      ch.stateDist.prob s * (tc.auxKernel s).prob (u, x) := by
    rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, gpJoint, ← Finset.mul_sum, (ch.channel (x, s)).sum_one, mul_one]
        · intro x' _ hne
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hc : ¬((u, (x', s)) = (u, (x, s))) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1; simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u' _ hne
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
        have hc : ¬((u', (x', s)) = (u, (x, s))) := fun h => hne (Prod.mk.inj h).1; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro s' _ hne
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
      have hc : ¬((u', (x', s')) = (u, (x, s))) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h3 : (finDistMap (gpJoint ch tc) (fun ω => (ω.2.2.2, (ω.2.2.1, ω.1)))).prob (y, (x, s)) =
      (ch.stateDist.prob s * ∑ u' : U, (tc.auxKernel s).prob (u', x)) * (ch.channel (x, s)).prob y := by
    rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single s]
    · have hu : ∀ u' : U, (∑ x' : X, ∑ y' : Y,
            if (y', (x', s)) = (y, (x, s)) then (gpJoint ch tc).prob (s, u', x', y') else 0) =
          ch.stateDist.prob s * (tc.auxKernel s).prob (u', x) * (ch.channel (x, s)).prob y := by
        intro u'; rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp [gpJoint]
          · intro y' _ hne; have hc : ¬((y', (x, s)) = (y, (x, s))) := fun h => hne (Prod.mk.inj h).1; simp [hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x' _ hne
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hc : ¬((y', (x', s)) = (y, (x, s))) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1; simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hu, ← Finset.sum_mul, ← Finset.mul_sum]
    · intro s' _ hne
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
      have hc : ¬((y', (x', s')) = (y, (x, s))) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h4 : (finDistMap (gpJoint ch tc) (fun ω => (ω.2.2.1, ω.1))).prob (x, s) =
      ch.stateDist.prob s * ∑ u' : U, (tc.auxKernel s).prob (u', x) := by
    rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single s]
    · have hu : ∀ u' : U, (∑ x' : X, ∑ y' : Y, if (x', s) = (x, s) then (gpJoint ch tc).prob (s, u', x', y') else 0) =
          ch.stateDist.prob s * (tc.auxKernel s).prob (u', x) := by
        intro u'; rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, gpJoint, ← Finset.mul_sum, (ch.channel (x, s)).sum_one, mul_one]
        · intro x' _ hne
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hc : ¬((x', s) = (x, s)) := fun h => hne (Prod.mk.inj h).1; simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hu, ← Finset.mul_sum]
    · intro s' _ hne
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
      have hc : ¬((x', s') = (x, s)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1, h2, h3, h4]; ring
/-- **Genie-Aided State Converse Bound (`gpRate_le_condEntropy_state`):** For every `GPTestChannel`, `I(U; Y) -
I(U; S) ≤ I(U; Y | S) ≤ I(X; Y | S) ≤ H(Y | S)`. -/
theorem gpRate_le_condEntropy_state {S U X Y : Type*} [Fintype S] [Fintype U] [Fintype X]
    [Fintype Y] [DecidableEq S] [DecidableEq U] [DecidableEq X] [DecidableEq Y]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X) :
    gpRate ch tc ≤ rvCondMutualInfo (gpJoint ch tc) (fun ω => ω.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) ∧
    rvCondMutualInfo (gpJoint ch tc) (fun ω => ω.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) ≤
      rvCondMutualInfo (gpJoint ch tc) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) ∧
    rvCondMutualInfo (gpJoint ch tc) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) ≤
      rvCondEntropy (gpJoint ch tc) (fun ω => ω.2.2.2) (fun ω => ω.1) := by
  set P := gpJoint ch tc
  have h1 : gpRate ch tc ≤ rvCondMutualInfo P (fun ω => ω.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) := by
    have hnn := rvCondMutualInfo_nonneg P (fun ω => ω.2.1) (fun ω => ω.1) (fun ω => ω.2.2.2)
    unfold rvCondMutualInfo at hnn; unfold gpRate rvMutualInfo rvCondMutualInfo
    have heq : rvEntropy P (fun ω => (ω.2.1, ω.1, ω.2.2.2)) = rvEntropy P (fun ω => (ω.2.1, ω.2.2.2, ω.1)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have heq2 : rvEntropy P (fun ω => (ω.1, ω.2.2.2)) = rvEntropy P (fun ω => (ω.2.2.2, ω.1)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
    linarith
  have h2 : rvCondMutualInfo P (fun ω => ω.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) ≤
      rvCondMutualInfo P (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) := by
    rw [rvCondMutualInfo_symm P (fun ω => ω.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1),
      rvCondMutualInfo_symm P (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1)]
    have hm : IsCondIndep P (fun ω => ω.2.2.2) (fun ω => ω.2.1) (fun ω => (ω.2.2.1, ω.1)) := by
      rw [← rvCondMutualInfo_eq_zero_iff, rvCondMutualInfo_symm, rvCondMutualInfo_eq_zero_iff]
      exact gpJoint_markov ch tc
    exact cond_data_processing_ineq P (fun ω => ω.2.2.2) (fun ω => ω.2.2.1)
      (fun ω => ω.2.1) (fun ω => ω.1) hm
  have h3 : rvCondMutualInfo P (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) ≤
      rvCondEntropy P (fun ω => ω.2.2.2) (fun ω => ω.1) := by
    have hnn := rvCondEntropy_nonneg P (fun ω => ω.2.2.2) (fun ω => (ω.2.2.1, ω.1))
    unfold rvCondMutualInfo rvCondEntropy at hnn ⊢
    have heq : rvEntropy P (fun ω => (ω.2.2.2, (ω.2.2.1, ω.1))) = rvEntropy P (fun ω => (ω.2.2.1, ω.2.2.2, ω.1)) :=
      rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  exact ⟨h1, h2, h3⟩
/-- **Time-Sharing Conditional Entropy Identity (`rvCondEntropy_uniform_index`):** Under `P_time = Unif(Fin n) × P`
(`[Nonempty (Fin n)]`), conditioning on the time index `Q` averages the per-coordinate entropies: `H(A_Q | Q) = (1
/ n) * ∑ i : Fin n, H_P(A_i)`. -/
theorem rvCondEntropy_uniform_index {n : ℕ} [Nonempty (Fin n)] {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : FinDist Ω) (A : Fin n → Ω → α) :
    rvCondEntropy (finDistProd (FinDist.uniform (Fin n)) P)
      (fun qω => A qω.1 qω.2) Prod.fst =
    ((n : ℝ)⁻¹) * ∑ i : Fin n, rvEntropy P (A i) := by
  set Pt := finDistProd (FinDist.uniform (Fin n)) P
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < Fintype.card (Fin n) := Fintype.card_pos; rw [Fintype.card_fin] at this; exact Nat.cast_pos.mpr this
  have hmargQ : ∀ i : Fin n, (finDistMap Pt Prod.fst).prob i = (n : ℝ)⁻¹ := by
    intro i; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [Pt, finDistProd, FinDist.uniform, ← Finset.mul_sum, P.sum_one]
    · intro i' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmargAQ : ∀ (a : α) (i : Fin n), (finDistMap Pt (fun qω => (A qω.1 qω.2, qω.1))).prob (a, i) =
      (n : ℝ)⁻¹ * (finDistMap P (A i)).prob a := by
    intro a i; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Pt, finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin, finDistMap_prob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases ha : A i ω = a <;> simp [ha]
    · intro i' _ hne
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hc : ¬((A i' ω, i') = (a, i)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  unfold rvCondEntropy
  rw [rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega, ← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rvEntropy_eq_sum_omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only [Pt]; rw [finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin, hmargAQ, hmargQ]
  by_cases hp : P.prob ω = 0
  · simp [hp]
  · have hppos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
    have hAi : 0 < (finDistMap P (A i)).prob (A i ω) := lt_of_lt_of_le hppos (prob_le_finDistMap_prob P (A i) ω)
    rw [Real.logb_mul (inv_pos.mpr hn_pos).ne' hAi.ne']; ring
/-- **Time-Sharing Conditional Mutual Information Identity (`rvCondMutualInfo_uniform_index`):** Under `P_time =
Unif(Fin n) × P` (`[Nonempty (Fin n)]`), `I(A_Q; B_Q | Q) = (1 / n) * ∑ i, I_P(A_i; B_i)`. -/
theorem rvCondMutualInfo_uniform_index {n : ℕ} [Nonempty (Fin n)] {Ω α β : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : FinDist Ω) (A : Fin n → Ω → α) (B : Fin n → Ω → β) :
    rvCondMutualInfo (finDistProd (FinDist.uniform (Fin n)) P)
      (fun qω => A qω.1 qω.2) (fun qω => B qω.1 qω.2) Prod.fst =
    ((n : ℝ)⁻¹) * ∑ i : Fin n, rvMutualInfo P (A i) (B i) := by
  set Pt := finDistProd (FinDist.uniform (Fin n)) P
  have hA := rvCondEntropy_uniform_index P A
  have hB := rvCondEntropy_uniform_index P B
  have hAB := rvCondEntropy_uniform_index P (fun i ω => (A i ω, B i ω))
  have hlhs : rvCondMutualInfo Pt (fun qω => A qω.1 qω.2) (fun qω => B qω.1 qω.2) Prod.fst =
      rvCondEntropy Pt (fun qω => A qω.1 qω.2) Prod.fst +
      rvCondEntropy Pt (fun qω => B qω.1 qω.2) Prod.fst -
      rvCondEntropy Pt (fun qω => (A qω.1 qω.2, B qω.1 qω.2)) Prod.fst := by
    unfold rvCondMutualInfo rvCondEntropy
    have h1 : rvEntropy Pt (fun qω => ((A qω.1 qω.2, B qω.1 qω.2), qω.1)) =
        rvEntropy Pt (fun qω => (A qω.1 qω.2, B qω.1 qω.2, qω.1)) :=
      rvEntropy_eq_of_same_fibers Pt _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [h1]; ring
  rw [hlhs, hA, hB, hAB]; unfold rvMutualInfo; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
/-- Non-causal state-dependent block code of message count `M` and block length `n`: the encoder observes the
entire state vector `s : Fin n → S` non-causally before producing `x : Fin n → X`. -/
structure NonCausalBlockCode (S X Y : Type*) (M n : ℕ) where
  -- Non-causal block encoder `(m, s^n) ↦ x^n`.
  enc : Fin M → (Fin n → S) → (Fin n → X)
  -- Block decoder `y^n ↦ m̂`.
  dec : (Fin n → Y) → Fin M
/-- Induced block-code joint distribution on `Fin M × (Fin n → S) × (Fin n → Y)` for a uniform message `M ~
Unif(Fin M)` independent of `S^n ~ P_S^n`. -/
noncomputable def blockJoint {S X Y : Type*} [Fintype S] [Fintype Y]
    {M n : ℕ} (hM : 1 ≤ M) (ch : StateDMC S X Y) (code : NonCausalBlockCode S X Y M n) :
    FinDist (Fin M × (Fin n → S) × (Fin n → Y)) where
  prob ω := (M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (ω.2.1 j)) *
    (∏ j : Fin n, (ch.channel (code.enc ω.1 ω.2.1 j, ω.2.1 j)).prob (ω.2.2 j))
  nonneg ω := mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.prod_nonneg fun _ _ => ch.stateDist.nonneg _))
    (Finset.prod_nonneg fun _ _ => (ch.channel _).nonneg _)
  sum_one := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hy : ∀ (m : Fin M) (s : Fin n → S), (∑ y : Fin n → Y, (M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (s j)) *
          (∏ j : Fin n, (ch.channel (code.enc m s j, s j)).prob (y j))) =
        (M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (s j)) := by
      intro m s; rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : (∏ j : Fin n, ∑ yj : Y, (ch.channel (code.enc m s j, s j)).prob yj) = 1 :=
        Finset.prod_eq_one fun j _ => (ch.channel _).sum_one
      rw [h1, mul_one]
    simp_rw [hy]
    have hs : (∑ s : Fin n → S, (M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (s j))) = (M : ℝ)⁻¹ := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : (∏ _j : Fin n, ∑ sj : S, ch.stateDist.prob sj) = 1 :=
        Finset.prod_eq_one fun _ _ => ch.stateDist.sum_one
      rw [h1, mul_one]
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hM0]
/-- Average block decoding error probability `P(M ≠ dec(Y^n))`. -/
noncomputable def blockErrorProb {S X Y : Type*} [Fintype S] [Fintype Y]
    {M n : ℕ} (hM : 1 ≤ M) (ch : StateDMC S X Y) (code : NonCausalBlockCode S X Y M n) : ℝ :=
  errorProb (blockJoint hM ch code) Prod.fst (fun ω => code.dec ω.2.2)
/-- Equivalence splitting `Fin n → α` into coordinate `i` and the remaining coordinates `{j // j ≠ i}`. -/
private def splitAtCoord {n : ℕ} (i : Fin n) (α : Type*) : (Fin n → α) ≃ α × ({j : Fin n // j ≠ i} → α) where
  toFun f := (f i, fun j => f j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv := by
    rintro ⟨a, g⟩
    ext
    · simp
    · rename_i j
      simp [j.2]
/-- Marginal of `blockJoint` on `(M, S^n)` equals `Unif(Fin M) × P_S^n`. -/
private lemma blockJoint_marg_MS {S X Y : Type*} [Fintype S] [Fintype Y] [DecidableEq S]
    {M n : ℕ} (hM : 1 ≤ M) (ch : StateDMC S X Y) (code : NonCausalBlockCode S X Y M n)
    (m : Fin M) (s : Fin n → S) :
    (finDistMap (blockJoint hM ch code) (fun ω => (ω.1, ω.2.1))).prob (m, s) =
      (M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (s j)) := by
  rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, blockJoint, ← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : (∏ j : Fin n, ∑ yj : Y, (ch.channel (code.enc m s j, s j)).prob yj) = 1 :=
        Finset.prod_eq_one fun j _ => (ch.channel _).sum_one
      rw [h1, mul_one]
    · intro s' _ hne
      refine Finset.sum_eq_zero fun y _ => ?_
      have hc : ¬((m, s') = (m, s)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro m' _ hne
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun y _ => ?_
    have hc : ¬((m', s') = (m, s)) := fun h => hne (Prod.mk.inj h).1; simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Under `finDistIID n Q`, coordinate `i` has marginal `Q` and is independent of `suffMask · (i + 1)`. -/
private lemma finDistIID_coord_and_suffMask {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Q : FinDist S) (i : Fin n) :
    (∀ s₀ : S, (finDistMap (finDistIID n Q) (fun s => s i)).prob s₀ = Q.prob s₀) ∧
    IsIndep (finDistIID n Q) (fun s => suffMask s (i.1 + 1)) (fun s => s i) := by
  have hsum_rest : (∑ g : {j : Fin n // j ≠ i} → S, ∏ j : {j : Fin n // j ≠ i}, Q.prob (g j)) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => Q.sum_one
  have hprod_split : ∀ (a : S) (g : {j : Fin n // j ≠ i} → S),
      (∏ j : Fin n, Q.prob ((splitAtCoord i S).symm (a, g) j)) =
      Q.prob a * ∏ j : {j : Fin n // j ≠ i}, Q.prob (g j) := by
    intro a g; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (splitAtCoord i S).symm (a, g) i = a := by simp [splitAtCoord]
    rw [hi]; congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
      (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) ?_
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1; simp [splitAtCoord, hne]
  have h1 : ∀ s₀ : S, (finDistMap (finDistIID n Q) (fun s => s i)).prob s₀ = Q.prob s₀ := by
    intro s₀; rw [finDistMap_prob, ← Equiv.sum_comp (splitAtCoord i S).symm, Fintype.sum_prod_type]
    have hcoord : ∀ (a : S) (g : {j : Fin n // j ≠ i} → S),
        (splitAtCoord i S).symm (a, g) i = a := fun _ _ => by simp [splitAtCoord]
    simp_rw [hcoord, finDistIID, finDistPi_prob, hprod_split]; rw [Finset.sum_eq_single s₀]
    · simp [← Finset.mul_sum, hsum_rest]
    · intro a _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨h1, ?_⟩
  intro sm s₀
  let smRest : ({j : Fin n // j ≠ i} → S) → (Fin n → Option S) := fun g j =>
    if h : i.1 + 1 ≤ j.1 then some (g ⟨j, fun heq => by subst heq; omega⟩) else none
  have hsm_indep : ∀ (a : S) (g : {j : Fin n // j ≠ i} → S),
      suffMask ((splitAtCoord i S).symm (a, g)) (i.1 + 1) = smRest g := by
    intro a g; funext j
    by_cases h : i.1 + 1 ≤ j.1
    · have hne : j ≠ i := fun heq => by subst heq; omega
      simp only [suffMask, smRest, h, ↓reduceIte, ↓reduceDIte, splitAtCoord, Equiv.coe_fn_symm_mk, hne]
    · simp only [suffMask, smRest, h, ↓reduceIte, ↓reduceDIte]
  have hjoint : (finDistMap (finDistIID n Q) (fun s => (suffMask s (i.1 + 1), s i))).prob (sm, s₀) =
      Q.prob s₀ * ∑ g : {j : Fin n // j ≠ i} → S,
        if smRest g = sm then ∏ j : {j : Fin n // j ≠ i}, Q.prob (g j) else 0 := by
    rw [finDistMap_prob, ← Equiv.sum_comp (splitAtCoord i S).symm, Fintype.sum_prod_type]
    have hcoord : ∀ (a : S) (g : {j : Fin n // j ≠ i} → S),
        (splitAtCoord i S).symm (a, g) i = a := fun _ _ => by simp [splitAtCoord]
    simp_rw [hcoord, hsm_indep, finDistIID, finDistPi_prob, hprod_split]; rw [Finset.sum_eq_single s₀]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hsm : smRest g = sm <;> simp [hsm]
    · intro a _ hne
      refine Finset.sum_eq_zero fun g _ => ?_
      have hc : ¬((smRest g, a) = (sm, s₀)) := fun h => hne (Prod.mk.inj h).2; simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsm_marg : (finDistMap (finDistIID n Q) (fun s => suffMask s (i.1 + 1))).prob sm =
      ∑ g : {j : Fin n // j ≠ i} → S, if smRest g = sm then ∏ j : {j : Fin n // j ≠ i}, Q.prob (g j) else 0 := by
    rw [finDistMap_prob, ← Equiv.sum_comp (splitAtCoord i S).symm, Fintype.sum_prod_type]
    simp_rw [hsm_indep, finDistIID, finDistPi_prob, hprod_split]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hsm : smRest g = sm
    · simp [hsm, ← Finset.sum_mul, Q.sum_one]
    · simp [hsm]
  rw [hjoint, h1 s₀, hsm_marg, mul_comm]
/-- **Gel'fand–Pinsker (1980) Multi-Letter Fano Converse (`gelfand_pinsker_fano_converse`):** For every `StateDMC S
X Y` (`[Nonempty X]`), every message count `M ≥ 2`, block length `n ≥ 1`, and non-causal block code `code :
NonCausalBlockCode S X Y M n`, there exist a finite auxiliary cardinality `K : ℕ` (`1 ≤ K`) and a single-letter
test channel `tc : GPTestChannel S (Fin K) X` such that: `(log₂ M) / n ≤ gpRate ch tc + (h₂(P_e) + P_e * log₂(M -
1)) / n`. -/
theorem gelfand_pinsker_fano_converse {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq X] [DecidableEq Y] [Nonempty X]
    {M n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n)
    (ch : StateDMC S X Y) (code : NonCausalBlockCode S X Y M n) :
    ∃ (K : ℕ) (tc : GPTestChannel S (Fin K) X), 1 ≤ K ∧ Real.logb 2 (M : ℝ) / (n : ℝ) ≤ gpRate ch tc +
          (binaryEntropy (blockErrorProb (by omega) ch code) +
            blockErrorProb (by omega) ch code * Real.logb 2 ((M : ℝ) - 1)) / (n : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM1⟩⟩
  let P := blockJoint hM1 ch code
  let pe := blockErrorProb hM1 ch code
  let Uraw := Fin n × Fin M × (Fin n → Option Y) × (Fin n → Option S)
  let K := Fintype.card Uraw
  let eU : Uraw ≃ Fin K := Fintype.equivFin Uraw
  have hK1 : 1 ≤ K := by
    have : Nonempty Uraw := ⟨(⟨0, hn⟩, ⟨0, hM1⟩, fun _ => none, fun _ => none)⟩; exact Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP_S : finDistMap P (fun ω => ω.2.1) = finDistIID n ch.stateDist := by
    apply finDist_eq_of_prob_eq; funext s
    have hcomp : finDistMap P (fun ω => ω.2.1) = finDistMap (finDistMap P (fun ω => (ω.1, ω.2.1))) Prod.snd :=
      (finDistMap_comp P (fun ω => (ω.1, ω.2.1)) Prod.snd).symm
    rw [hcomp, finDistMap_prob, Fintype.sum_prod_type]
    have hinner : ∀ m : Fin M, (∑ s' : Fin n → S, if s' = s then
          (finDistMap P (fun ω => (ω.1, ω.2.1))).prob (m, s') else 0) =
        (M : ℝ)⁻¹ * ∏ j : Fin n, ch.stateDist.prob (s j) := by
      intro m; rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte]; exact blockJoint_marg_MS hM1 ch code m s
      · intro s' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [← mul_assoc, mul_inv_cancel₀ hM0, one_mul]; rfl
  have hP_M : finDistMap P Prod.fst = FinDist.uniform (Fin M) := by
    apply finDist_eq_of_prob_eq; funext m
    have hcomp : finDistMap P Prod.fst = finDistMap (finDistMap P (fun ω => (ω.1, ω.2.1))) Prod.fst :=
      (finDistMap_comp P (fun ω => (ω.1, ω.2.1)) Prod.fst).symm
    rw [hcomp, finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single m]
    · simp only [↓reduceIte]; dsimp only [P]; simp_rw [blockJoint_marg_MS hM1 ch code]
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : (∏ _j : Fin n, ∑ sj : S, ch.stateDist.prob sj) = 1 :=
        Finset.prod_eq_one fun _ _ => ch.stateDist.sum_one
      rw [h1, mul_one, FinDist.uniform_prob, Fintype.card_fin]
    · intro m' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hHM : rvEntropy P Prod.fst = Real.logb 2 (M : ℝ) := by
    unfold rvEntropy; rw [hP_M, shannonEntropy_uniform, Fintype.card_fin]
  have hMS_indep : rvMutualInfo P Prod.fst (fun ω => ω.2.1) = 0 := by
    rw [rvMutualInfo_eq_zero_iff]; intro m s
    rw [blockJoint_marg_MS hM1 ch code, hP_M, hP_S, FinDist.uniform_prob, Fintype.card_fin]; rfl
  have hfano : Real.logb 2 (M : ℝ) ≤
      rvMutualInfo P Prod.fst (fun ω => ω.2.2) - rvMutualInfo P Prod.fst (fun ω => ω.2.1) +
        (binaryEntropy pe + pe * Real.logb 2 ((M : ℝ) - 1)) := by
    have hf := fano_inequality_of_decoder (by simpa using hM : 2 ≤ Fintype.card (Fin M))
      P Prod.fst (fun ω => ω.2.2) code.dec
    simp only [Fintype.card_fin] at hf
    change rvCondEntropy P Prod.fst (fun ω => ω.2.2) ≤ binaryEntropy pe + pe * Real.logb 2 ((M : ℝ) - 1) at hf
    have hid : rvEntropy P Prod.fst =
        rvMutualInfo P Prod.fst (fun ω => ω.2.2) + rvCondEntropy P Prod.fst (fun ω => ω.2.2) := by
      unfold rvMutualInfo rvCondEntropy
      have hsym := rvEntropy_eq_of_same_fibers P (fun ω => (ω.1, ω.2.2)) (fun ω => (ω.2.2, ω.1))
        (fun _ _ => by simp [and_comm])
      linarith
    rw [hHM] at hid; rw [hMS_indep, sub_zero]; linarith
  let Ui : Fin n → (Fin M × (Fin n → S) × (Fin n → Y)) → Fin M × (Fin n → Option Y) × (Fin n → Option S) :=
    fun i ω => (ω.1, prefMask ω.2.2 i.1, suffMask ω.2.1 (i.1 + 1))
  have hmulti : rvMutualInfo P Prod.fst (fun ω => ω.2.2) - rvMutualInfo P Prod.fst (fun ω => ω.2.1) ≤ ∑ i : Fin n,
        (rvMutualInfo P (Ui i) (fun ω => ω.2.2 i) - rvMutualInfo P (Ui i) (fun ω => ω.2.1 i)) := by
    rw [rvMutualInfo_eq_condMutualInfo_unit P Prod.fst (fun ω => ω.2.2),
      rvMutualInfo_eq_condMutualInfo_unit P Prod.fst (fun ω => ω.2.1),
      rvCondMutualInfo_seq_chain P Prod.fst (fun ω => ω.2.2) (fun _ => ()),
      rvCondMutualInfo_seq_chain_rev P Prod.fst (fun ω => ω.2.1) (fun _ => ())]
    have hcs := csiszar_sum_identity P (fun ω => ω.2.1) (fun ω => ω.2.2) Prod.fst
    have hzero_diff : (∑ i : Fin n, rvCondMutualInfo P (fun ω => suffMask ω.2.1 (i.1 + 1)) (fun ω => ω.2.2 i)
          (fun ω => (prefMask ω.2.2 i.1, ω.1))) -
        (∑ i : Fin n, rvCondMutualInfo P (fun ω => prefMask ω.2.2 i.1) (fun ω => ω.2.1 i)
          (fun ω => (suffMask ω.2.1 (i.1 + 1), ω.1))) = 0 := sub_eq_zero.mpr hcs
    have hpt : ∀ i : Fin n, (rvCondMutualInfo P Prod.fst (fun ω => ω.2.2 i) (fun ω => (prefMask ω.2.2 i.1, ())) +
         rvCondMutualInfo P (fun ω => suffMask ω.2.1 (i.1 + 1)) (fun ω => ω.2.2 i)
          (fun ω => (prefMask ω.2.2 i.1, ω.1))) -
        (rvCondMutualInfo P Prod.fst (fun ω => ω.2.1 i) (fun ω => (suffMask ω.2.1 (i.1 + 1), ())) +
         rvCondMutualInfo P (fun ω => prefMask ω.2.2 i.1) (fun ω => ω.2.1 i)
          (fun ω => (suffMask ω.2.1 (i.1 + 1), ω.1))) ≤
        rvMutualInfo P (Ui i) (fun ω => ω.2.2 i) - rvMutualInfo P (Ui i) (fun ω => ω.2.1 i) := by
      intro i
      have hY_part : rvCondMutualInfo P Prod.fst (fun ω => ω.2.2 i) (fun ω => (prefMask ω.2.2 i.1, ())) +
          rvCondMutualInfo P (fun ω => suffMask ω.2.1 (i.1 + 1)) (fun ω => ω.2.2 i)
            (fun ω => (prefMask ω.2.2 i.1, ω.1)) ≤
          rvMutualInfo P (Ui i) (fun ω => ω.2.2 i) := by
        have hnn := rvMutualInfo_nonneg P (fun ω => prefMask ω.2.2 i.1) (fun ω => ω.2.2 i)
        unfold rvMutualInfo at hnn; unfold rvCondMutualInfo rvMutualInfo
        have e1 : rvEntropy P (fun ω => (ω.1, (prefMask ω.2.2 i.1, ()))) =
            rvEntropy P (fun ω => (prefMask ω.2.2 i.1, ω.1)) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
        have e2 : rvEntropy P (fun ω => (ω.2.2 i, (prefMask ω.2.2 i.1, ()))) =
            rvEntropy P (fun ω => (prefMask ω.2.2 i.1, ω.2.2 i)) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
        have e3 : rvEntropy P (fun ω => (prefMask ω.2.2 i.1, ())) = rvEntropy P (fun ω => prefMask ω.2.2 i.1) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
        have e4 : rvEntropy P (fun ω => (ω.1, ω.2.2 i, (prefMask ω.2.2 i.1, ()))) =
            rvEntropy P (fun ω => (ω.2.2 i, (prefMask ω.2.2 i.1, ω.1))) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        have e5 : rvEntropy P (fun ω => (suffMask ω.2.1 (i.1 + 1), (prefMask ω.2.2 i.1, ω.1))) = rvEntropy P (Ui i) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Ui, Prod.mk.injEq]; tauto
        have e6 : rvEntropy P (fun ω => (suffMask ω.2.1 (i.1 + 1), ω.2.2 i, (prefMask ω.2.2 i.1, ω.1))) =
            rvEntropy P (fun ω => (Ui i ω, ω.2.2 i)) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Ui, Prod.mk.injEq]; tauto
        linarith
      have hS_indep : rvMutualInfo P (fun ω => suffMask ω.2.1 (i.1 + 1)) (fun ω => ω.2.1 i) = 0 := by
        rw [rvMutualInfo_eq_zero_iff]; intro sm s₀
        have hind := (finDistIID_coord_and_suffMask ch.stateDist i).2 sm s₀
        have hm1 : finDistMap P (fun ω => (suffMask ω.2.1 (i.1 + 1), ω.2.1 i)) =
            finDistMap (finDistMap P (fun ω => ω.2.1)) (fun s => (suffMask s (i.1 + 1), s i)) :=
          (finDistMap_comp P (fun ω => ω.2.1) (fun s => (suffMask s (i.1 + 1), s i))).symm
        have hm2 : finDistMap P (fun ω => suffMask ω.2.1 (i.1 + 1)) =
            finDistMap (finDistMap P (fun ω => ω.2.1)) (fun s => suffMask s (i.1 + 1)) :=
          (finDistMap_comp P (fun ω => ω.2.1) (fun s => suffMask s (i.1 + 1))).symm
        have hm3 : finDistMap P (fun ω => ω.2.1 i) = finDistMap (finDistMap P (fun ω => ω.2.1)) (fun s => s i) :=
          (finDistMap_comp P (fun ω => ω.2.1) (fun s => s i)).symm
        rw [hm1, hm2, hm3, hP_S]; exact hind
      have hS_part : rvCondMutualInfo P Prod.fst (fun ω => ω.2.1 i) (fun ω => (suffMask ω.2.1 (i.1 + 1), ())) +
          rvCondMutualInfo P (fun ω => prefMask ω.2.2 i.1) (fun ω => ω.2.1 i)
            (fun ω => (suffMask ω.2.1 (i.1 + 1), ω.1)) =
          rvMutualInfo P (Ui i) (fun ω => ω.2.1 i) := by
        unfold rvMutualInfo at hS_indep; unfold rvCondMutualInfo rvMutualInfo
        have e1 : rvEntropy P (fun ω => (ω.1, (suffMask ω.2.1 (i.1 + 1), ()))) =
            rvEntropy P (fun ω => (suffMask ω.2.1 (i.1 + 1), ω.1)) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
        have e2 : rvEntropy P (fun ω => (ω.2.1 i, (suffMask ω.2.1 (i.1 + 1), ()))) =
            rvEntropy P (fun ω => (suffMask ω.2.1 (i.1 + 1), ω.2.1 i)) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp [and_comm]
        have e3 : rvEntropy P (fun ω => (suffMask ω.2.1 (i.1 + 1), ())) =
            rvEntropy P (fun ω => suffMask ω.2.1 (i.1 + 1)) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp
        have e4 : rvEntropy P (fun ω => (ω.1, ω.2.1 i, (suffMask ω.2.1 (i.1 + 1), ()))) =
            rvEntropy P (fun ω => (ω.2.1 i, (suffMask ω.2.1 (i.1 + 1), ω.1))) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        have e5 : rvEntropy P (fun ω => (prefMask ω.2.2 i.1, (suffMask ω.2.1 (i.1 + 1), ω.1))) = rvEntropy P (Ui i) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Ui, Prod.mk.injEq]; tauto
        have e6 : rvEntropy P (fun ω => (prefMask ω.2.2 i.1, ω.2.1 i, (suffMask ω.2.1 (i.1 + 1), ω.1))) =
            rvEntropy P (fun ω => (Ui i ω, ω.2.1 i)) :=
          rvEntropy_eq_of_same_fibers P _ _ fun _ _ => by simp only [Ui, Prod.mk.injEq]; tauto
        linarith
      linarith
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le; rw [Finset.sum_sub_distrib]; linarith
  let Pt := finDistProd (FinDist.uniform (Fin n)) P
  let SQ : Fin n × (Fin M × (Fin n → S) × (Fin n → Y)) → S := fun qω => qω.2.2.1 qω.1
  let UQ : Fin n × (Fin M × (Fin n → S) × (Fin n → Y)) → Fin K :=
    fun qω => eU (qω.1, qω.2.1, prefMask qω.2.2.2 qω.1.1, suffMask qω.2.2.1 (qω.1.1 + 1))
  let UiK : Fin n → (Fin M × (Fin n → S) × (Fin n → Y)) → Fin K := fun i ω => eU (i, Ui i ω)
  have hUi_iff : ∀ (i : Fin n) (x y : Fin M × (Fin n → S) × (Fin n → Y)),
      Ui i x = Ui i y ↔ UiK i x = UiK i y := fun i x y => by
    dsimp only [UiK]; rw [eU.injective.eq_iff]; exact ⟨fun h => congrArg (Prod.mk i) h, fun h => (Prod.mk.inj h).2⟩
  have hUiK_S : ∀ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.1 i) = rvMutualInfo P (UiK i) (fun ω => ω.2.1 i) := by
    intro i; unfold rvMutualInfo
    rw [rvEntropy_eq_of_same_fibers P (Ui i) (UiK i) (hUi_iff i),
      rvEntropy_eq_of_same_fibers P (fun ω => (Ui i ω, ω.2.1 i)) (fun ω => (UiK i ω, ω.2.1 i))
        fun x y => by simp only [Prod.mk.injEq, hUi_iff i x y]]
  have hUiK_Y : ∀ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.2 i) = rvMutualInfo P (UiK i) (fun ω => ω.2.2 i) := by
    intro i; unfold rvMutualInfo
    rw [rvEntropy_eq_of_same_fibers P (Ui i) (UiK i) (hUi_iff i),
      rvEntropy_eq_of_same_fibers P (fun ω => (Ui i ω, ω.2.2 i)) (fun ω => (UiK i ω, ω.2.2 i))
        fun x y => by simp only [Prod.mk.injEq, hUi_iff i x y]]
  have hUQ_pair_fibers : ∀ x y : Fin n × (Fin M × (Fin n → S) × (Fin n → Y)),
      UQ x = UQ y ↔ (UiK x.1 x.2, x.1) = (UiK y.1 y.2, y.1) := by
    intro x y; constructor
    · intro h
      have hfst : x.1 = y.1 := by
        have := congrArg (fun u => (eU.symm u).1) h
        simpa [UQ] using this
      exact Prod.ext h hfst
    · exact fun h => (Prod.mk.inj h).1
  let XQ : Fin n × (Fin M × (Fin n → S) × (Fin n → Y)) → X := fun qω => code.enc qω.2.1 qω.2.2.1 qω.1
  let YQ : Fin n × (Fin M × (Fin n → S) × (Fin n → Y)) → Y := fun qω => qω.2.2.2 qω.1
  have hQ_SQ : ∀ (i : Fin n) (s₀ : S), (finDistMap Pt (fun qω => (qω.1, SQ qω))).prob (i, s₀) =
      (n : ℝ)⁻¹ * ch.stateDist.prob s₀ := by
    intro i s₀; rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Pt, finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin, SQ]
      have h1 : (∑ ω : Fin M × (Fin n → S) × (Fin n → Y), if (i, ω.2.1 i) = (i, s₀) then (n : ℝ)⁻¹ * P.prob ω else 0) =
          (n : ℝ)⁻¹ * (finDistMap P (fun ω => ω.2.1 i)).prob s₀ := by
        rw [finDistMap_prob, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hs : ω.2.1 i = s₀ <;> simp [hs]
      rw [h1]
      have h2 : finDistMap P (fun ω => ω.2.1 i) = finDistMap (finDistMap P (fun ω => ω.2.1)) (fun s => s i) :=
        (finDistMap_comp P (fun ω => ω.2.1) (fun s => s i)).symm
      rw [h2, hP_S, (finDistIID_coord_and_suffMask ch.stateDist i).1 s₀]
    · intro i' _ hne
      refine Finset.sum_eq_zero fun ω _ => ?_
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hSQ_marg : ∀ s₀ : S, (finDistMap Pt SQ).prob s₀ = ch.stateDist.prob s₀ := by
    intro s₀
    have hcomp : finDistMap Pt SQ = finDistMap (finDistMap Pt (fun qω => (qω.1, SQ qω))) Prod.snd :=
      (finDistMap_comp Pt (fun qω => (qω.1, SQ qω)) Prod.snd).symm
    rw [hcomp, finDistMap_prob, Fintype.sum_prod_type]
    have hi : ∀ i : Fin n, (∑ s' : S, if s' = s₀ then (finDistMap Pt (fun qω => (qω.1, SQ qω))).prob (i, s') else 0) =
        (n : ℝ)⁻¹ * ch.stateDist.prob s₀ := by
      intro i; rw [Finset.sum_eq_single s₀]
      · simp [hQ_SQ]
      · intro s' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hQ_SQ_indep : rvMutualInfo Pt UQ SQ = ((n : ℝ)⁻¹) * ∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.1 i) := by
    have hQ0 : rvMutualInfo Pt Prod.fst SQ = 0 := by
      rw [rvMutualInfo_eq_zero_iff]; intro i s₀
      have hQmarg : (finDistMap Pt Prod.fst).prob i = (n : ℝ)⁻¹ := by
        rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp [Pt, finDistProd, FinDist.uniform, ← Finset.mul_sum, P.sum_one]
        · intro i' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hQ_SQ, hQmarg, hSQ_marg]
    simp_rw [hUiK_S]; rw [← rvCondMutualInfo_uniform_index P UiK (fun i ω => ω.2.1 i)]
    have hchain := rvMutualInfo_chain_right Pt SQ (fun qω => UiK qω.1 qω.2) Prod.fst
    rw [rvMutualInfo_symm Pt Prod.fst SQ] at hQ0
    have heq1 : rvMutualInfo Pt UQ SQ = rvMutualInfo Pt SQ (fun qω => (UiK qω.1 qω.2, qω.1)) := by
      rw [rvMutualInfo_symm]; unfold rvMutualInfo
      have ha : rvEntropy Pt UQ = rvEntropy Pt (fun qω => (UiK qω.1 qω.2, qω.1)) :=
        rvEntropy_eq_of_same_fibers Pt _ _ hUQ_pair_fibers
      have hb : rvEntropy Pt (fun qω => (SQ qω, UQ qω)) = rvEntropy Pt (fun qω => (SQ qω, (UiK qω.1 qω.2, qω.1))) :=
        rvEntropy_eq_of_same_fibers Pt _ _ fun x y => by
          simp only [Prod.mk.injEq, hUQ_pair_fibers x y]
      rw [ha, hb]
    rw [heq1, hchain, hQ0, zero_add, rvCondMutualInfo_symm]
  have hUQ_YQ_ge : ((n : ℝ)⁻¹) * ∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.2 i) ≤ rvMutualInfo Pt UQ YQ := by
    simp_rw [hUiK_Y]; rw [← rvCondMutualInfo_uniform_index P UiK (fun i ω => ω.2.2 i)]
    have hnn := rvMutualInfo_nonneg Pt YQ Prod.fst
    have hchain := rvMutualInfo_chain_right Pt YQ (fun qω => UiK qω.1 qω.2) Prod.fst
    have heq1 : rvMutualInfo Pt UQ YQ = rvMutualInfo Pt YQ (fun qω => (UiK qω.1 qω.2, qω.1)) := by
      rw [rvMutualInfo_symm]; unfold rvMutualInfo
      have ha : rvEntropy Pt UQ = rvEntropy Pt (fun qω => (UiK qω.1 qω.2, qω.1)) :=
        rvEntropy_eq_of_same_fibers Pt _ _ hUQ_pair_fibers
      have hb : rvEntropy Pt (fun qω => (YQ qω, UQ qω)) = rvEntropy Pt (fun qω => (YQ qω, (UiK qω.1 qω.2, qω.1))) :=
        rvEntropy_eq_of_same_fibers Pt _ _ fun x y => by
          simp only [Prod.mk.injEq, hUQ_pair_fibers x y]
      rw [ha, hb]
    rw [heq1, hchain, rvCondMutualInfo_symm]; linarith
  have defaultU : Fin K := ⟨0, hK1⟩
  have defaultX : X := Classical.arbitrary X
  let defaultUX : FinDist (Fin K × X) :=
    { prob := fun ux => if ux = (defaultU, defaultX) then 1 else 0
      nonneg := fun _ => by split_ifs <;> norm_num
      sum_one := by simp }
  let tc : GPTestChannel S (Fin K) X :=
    { auxKernel := fun s => if hs : ch.stateDist.prob s = 0 then defaultUX
        else
          { prob := fun ux => (finDistMap Pt (fun qω => (SQ qω, UQ qω, XQ qω))).prob (s, ux.1, ux.2) /
                ch.stateDist.prob s
            nonneg := fun _ => div_nonneg ((finDistMap Pt _).nonneg _) (ch.stateDist.nonneg s)
            sum_one := by
              rw [← Finset.sum_div, Fintype.sum_prod_type]
              have hsum_ux : (∑ u : Fin K, ∑ x : X, (finDistMap Pt (fun qω => (SQ qω, UQ qω, XQ qω))).prob (s, u, x)) =
                  (finDistMap Pt SQ).prob s := by
                simp only [finDistMap_prob]
                trans (∑ u : Fin K, ∑ qω, ∑ x : X, if (SQ qω, UQ qω, XQ qω) = (s, u, x) then Pt.prob qω else 0)
                · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun qω _ => ?_
                by_cases hsq : SQ qω = s
                · rw [Finset.sum_eq_single (UQ qω)]
                  · rw [Finset.sum_eq_single (XQ qω)]
                    · simp [hsq]
                    · intro x _ hne
                      have hc : ¬((SQ qω, UQ qω, XQ qω) = (s, UQ qω, x)) :=
                        fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2.symm
                      simp [hc]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro u _ hne
                    refine Finset.sum_eq_zero fun x _ => ?_
                    have hc : ¬((SQ qω, UQ qω, XQ qω) = (s, u, x)) :=
                      fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
                    simp [hc]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · simp only [hsq, ↓reduceIte]
                  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ => ?_
                  have hc : ¬((SQ qω, UQ qω, XQ qω) = (s, u, x)) := fun h => hsq (Prod.mk.inj h).1; simp [hc]
              rw [hsum_ux, hSQ_marg s, div_self hs] } }
  have hjoint_eq : gpJoint ch tc = finDistMap Pt (fun qω => (SQ qω, UQ qω, XQ qω, YQ qω)) := by
    apply finDist_eq_of_prob_eq; funext ⟨s₀, u₀, x₀, y₀⟩
    have hfactor : (finDistMap Pt (fun qω => (SQ qω, UQ qω, XQ qω, YQ qω))).prob (s₀, u₀, x₀, y₀) =
        (finDistMap Pt (fun qω => (SQ qω, UQ qω, XQ qω))).prob (s₀, u₀, x₀) * (ch.channel (x₀, s₀)).prob y₀ := by
      simp only [finDistMap_prob, Fintype.sum_prod_type]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Equiv.sum_comp (splitAtCoord i Y).symm, ← Equiv.sum_comp (splitAtCoord i Y).symm,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      let prefRest : ({j : Fin n // j ≠ i} → Y) → (Fin n → Option Y) := fun g j =>
        if h : j.1 < i.1 then some (g ⟨j, fun heq => by subst heq; omega⟩) else none
      have hpref_indep : ∀ (a : Y) (g : {j : Fin n // j ≠ i} → Y),
          prefMask ((splitAtCoord i Y).symm (a, g)) i.1 = prefRest g := by
        intro a g; funext j
        by_cases h : j.1 < i.1
        · have hne : j ≠ i := fun heq => by subst heq; omega
          simp only [prefMask, prefRest, h, ↓reduceIte, ↓reduceDIte, splitAtCoord, Equiv.coe_fn_symm_mk, hne]
        · simp only [prefMask, prefRest, h, ↓reduceIte, ↓reduceDIte]
      have hcoord : ∀ (a : Y) (g : {j : Fin n // j ≠ i} → Y),
          (splitAtCoord i Y).symm (a, g) i = a := fun _ _ => by simp [splitAtCoord]
      have hPt_split : ∀ (a : Y) (g : {j : Fin n // j ≠ i} → Y), Pt.prob (i, (m, s, (splitAtCoord i Y).symm (a, g))) =
          ((n : ℝ)⁻¹ * ((M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (s j)) * ∏ j : {j : Fin n // j ≠ i},
              (ch.channel (code.enc m s j.1, s j.1)).prob (g j))) *
            (ch.channel (code.enc m s i, s i)).prob a := by
        intro a g; simp only [Pt, finDistProd_prob, FinDist.uniform_prob, Fintype.card_fin, P, blockJoint]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j => (ch.channel (code.enc m s j, s j)).prob ((splitAtCoord i Y).symm (a, g) j))
          (Finset.mem_univ i), hcoord]
        have hrest : (∏ j ∈ Finset.univ.erase i,
            (ch.channel (code.enc m s j, s j)).prob ((splitAtCoord i Y).symm (a, g) j)) =
            ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m s j.1, s j.1)).prob (g j) := by
          refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
            (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) ?_
          intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1; simp [splitAtCoord, hne]
        rw [hrest]; ring
      simp only [SQ, UQ, XQ, YQ]; simp_rw [hpref_indep, hcoord, hPt_split]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Y))
          (t := (Finset.univ : Finset ({j : Fin n // j ≠ i} → Y))),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hcond : (s i, eU (i, m, prefRest g, suffMask s (i.1 + 1)), code.enc m s i) = (s₀, u₀, x₀)
      · rcases Prod.mk.inj hcond with ⟨hsi, hux⟩; rcases Prod.mk.inj hux with ⟨hu, hxi⟩; rw [Finset.sum_eq_single y₀]
        · simp only [hsi, hu, hxi, ↓reduceIte]; rw [← Finset.mul_sum, (ch.channel (x₀, s₀)).sum_one, mul_one]
        · intro a _ hne
          have hc : ¬((s₀, u₀, x₀, a) = (s₀, u₀, x₀, y₀)) :=
            fun h => hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
          simp [hsi, hu, hxi, hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hl : (∑ a : Y, if (s i, eU (i, m, prefRest g, suffMask s (i.1 + 1)),
            code.enc m s i, a) = (s₀, u₀, x₀, y₀) then
            ((n : ℝ)⁻¹ * ((M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (s j)) *
              ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m s j.1, s j.1)).prob (g j))) *
              (ch.channel (code.enc m s i, s i)).prob a else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hc : ¬((s i, eU (i, m, prefRest g, suffMask s (i.1 + 1)), code.enc m s i, a) = (s₀, u₀, x₀, y₀)) := by
            intro h; apply hcond
            rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2a, h3⟩
            rcases Prod.mk.inj h3 with ⟨h3a, _⟩; exact Prod.ext h1 (Prod.ext h2a h3a)
          simp [hc]
        have hr : (∑ a : Y, if (s i, eU (i, m, prefRest g, suffMask s (i.1 + 1)), code.enc m s i) = (s₀, u₀, x₀) then
            ((n : ℝ)⁻¹ * ((M : ℝ)⁻¹ * (∏ j : Fin n, ch.stateDist.prob (s j)) *
              ∏ j : {j : Fin n // j ≠ i}, (ch.channel (code.enc m s j.1, s j.1)).prob (g j))) *
              (ch.channel (code.enc m s i, s i)).prob a else 0) = 0 := by
          simp [hcond]
        rw [hl, hr, zero_mul]
    rw [hfactor]; dsimp only [gpJoint, tc]
    by_cases hs : ch.stateDist.prob s₀ = 0
    · simp only [hs, zero_mul, dite_true]
      have hle : (finDistMap Pt (fun qω => (SQ qω, UQ qω, XQ qω))).prob (s₀, u₀, x₀) ≤ (finDistMap Pt SQ).prob s₀ := by
        simp only [finDistMap_prob]
        refine Finset.sum_le_sum fun qω _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Prod.mk.inj h1).1 h2
        · exact Pt.nonneg qω
        · exact le_rfl
      rw [hSQ_marg s₀, hs] at hle
      have h0 : (finDistMap Pt (fun qω => (SQ qω, UQ qω, XQ qω))).prob (s₀, u₀, x₀) = 0 :=
        le_antisymm hle ((finDistMap Pt _).nonneg _)
      rw [h0, zero_mul]
    · simp only [hs, dite_false]; rw [mul_div_cancel₀ _ hs]
  have hgp_eq : gpRate ch tc = rvMutualInfo Pt UQ YQ - rvMutualInfo Pt UQ SQ := by
    unfold gpRate rvMutualInfo rvEntropy; rw [hjoint_eq]; simp only [finDistMap_comp]; rfl
  refine ⟨K, tc, hK1, ?_⟩
  rw [hgp_eq]
  have hsum_div : (rvMutualInfo P Prod.fst (fun ω => ω.2.2) - rvMutualInfo P Prod.fst (fun ω => ω.2.1)) / (n : ℝ) ≤
      rvMutualInfo Pt UQ YQ - rvMutualInfo Pt UQ SQ := by
    rw [Finset.sum_sub_distrib] at hmulti
    calc (rvMutualInfo P Prod.fst (fun ω => ω.2.2) - rvMutualInfo P Prod.fst (fun ω => ω.2.1)) /
            (n : ℝ)
        = (n : ℝ)⁻¹ * (rvMutualInfo P Prod.fst (fun ω => ω.2.2) -
            rvMutualInfo P Prod.fst (fun ω => ω.2.1)) := div_eq_inv_mul _ _
      _ ≤ (n : ℝ)⁻¹ * ((∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.2 i)) -
            (∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.1 i))) :=
          mul_le_mul_of_nonneg_left hmulti (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * (∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.2 i)) -
            (n : ℝ)⁻¹ * (∑ i : Fin n, rvMutualInfo P (Ui i) (fun ω => ω.2.1 i)) :=
          mul_sub _ _ _
      _ ≤ rvMutualInfo Pt UQ YQ - rvMutualInfo Pt UQ SQ := sub_le_sub hUQ_YQ_ge (le_of_eq hQ_SQ_indep)
  have hfano_div := (div_le_div_iff_of_pos_right hn_pos).mpr hfano; rw [add_div] at hfano_div; linarith
end GelfandPinskerModelAndConverse
/-! ## Section 5: Gel'fand–Pinsker Random-Binning Achievability via Strong Typicality -/
section GelfandPinskerBinningAchievability
open scoped Classical
/-- Every `FinDist` lives on a nonempty carrier because its masses sum to `1`. -/
private lemma nonempty_of_finDist {A : Type*} [Fintype A] (P : FinDist A) : Nonempty A := by
  by_contra h
  have : IsEmpty A := not_nonempty_iff.mp h
  have h1 := P.sum_one; simp at h1
/-- Empirical occurrence count of `a : A` in `x : Fin n → A`. -/
def empCount {n : ℕ} {A : Type*} [DecidableEq A] (x : Fin n → A) (a : A) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = a).card
/-- Empirical frequency `empCount x a / n` of `a : A` in `x : Fin n → A`. -/
noncomputable def empFreq {n : ℕ} {A : Type*} [DecidableEq A] (x : Fin n → A) (a : A) : ℝ :=
  (empCount x a : ℝ) / (n : ℝ)
/-- Strong `δ`-typicality of `x : Fin n → A` with respect to `Q : FinDist A`: every coordinate lies in `supp(Q)`
and every empirical frequency is within `δ` of `Q.prob`. -/
def IsTypical {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (δ : ℝ) (Q : FinDist A) (x : Fin n → A) : Prop :=
  (∀ i : Fin n, 0 < Q.prob (x i)) ∧ ∀ a : A, |empFreq x a - Q.prob a| ≤ δ
/-- Indicator-sum representation of `empCount`. -/
private lemma empCount_eq_sum {n : ℕ} {A : Type*} [DecidableEq A] (x : Fin n → A) (a : A) :
    (empCount x a : ℝ) = ∑ i : Fin n, if x i = a then (1 : ℝ) else 0 := by
  unfold empCount; rw [Finset.card_filter]
  push_cast
  rfl
/-- Indicator-sum representation of `empFreq` when `1 ≤ n`. -/
private lemma empFreq_eq_sum {n : ℕ} {A : Type*} [DecidableEq A] (x : Fin n → A) (a : A) :
    empFreq x a = ((n : ℝ)⁻¹) * ∑ i : Fin n, if x i = a then (1 : ℝ) else 0 := by
  unfold empFreq; rw [empCount_eq_sum, div_eq_inv_mul]
/-- Fiber summation identity: `∑ i : Fin n, g (x i) = ∑ a : A, (empCount x a : ℝ) * g a`. -/
private lemma sum_comp_eq_sum_empCount {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (x : Fin n → A) (g : A → ℝ) :
    (∑ i : Fin n, g (x i)) = ∑ a : A, (empCount x a : ℝ) * g a := by
  simp_rw [empCount_eq_sum, Finset.sum_mul, ite_mul, one_mul, zero_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (x i)]
  · simp
  · intro a _ hne; simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Strong typicality pushes forward along any map `f : A → B` with tolerance `(card A) * δ`. -/
theorem isTypical_map {n : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {δ : ℝ} (hδ : 0 ≤ δ) {Q : FinDist A} {x : Fin n → A}
    (htyp : IsTypical δ Q x) (f : A → B) :
    IsTypical ((Fintype.card A : ℝ) * δ) (finDistMap Q f) (fun i => f (x i)) := by
  refine ⟨fun i => lt_of_lt_of_le (htyp.1 i) (prob_le_finDistMap_prob Q f (x i)), fun b => ?_⟩
  have hfreq : empFreq (fun i => f (x i)) b = ∑ a : A, if f a = b then empFreq x a else 0 := by
    unfold empFreq
    have hite : ∀ a : A, (if f a = b then (empCount x a : ℝ) / (n : ℝ) else 0) =
        (if f a = b then (empCount x a : ℝ) else 0) / (n : ℝ) := fun a => by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_div]; congr 1
    rw [empCount_eq_sum, sum_comp_eq_sum_empCount x (fun a => if f a = b then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hfb : f a = b <;> simp [hfb]
  rw [hfreq, finDistMap_prob, ← Finset.sum_sub_distrib]
  calc |∑ a : A, ((if f a = b then empFreq x a else 0) - (if f a = b then Q.prob a else 0))|
      ≤ ∑ a : A, |(if f a = b then empFreq x a else 0) - (if f a = b then Q.prob a else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : A, δ := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hfb : f a = b
        · simp only [hfb, ↓reduceIte]; exact htyp.2 a
        · simp only [hfb, ↓reduceIte, sub_zero, abs_zero]; exact hδ
    _ = (Fintype.card A : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- Equivalence `(A × (Fin m → A)) ≃ (Fin (m + 1) → A)` via `Fin.cons` and `Fin.tail`. -/
private def finConsEquiv (m : ℕ) (A : Type*) : A × (Fin m → A) ≃ (Fin (m + 1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    rcases p with ⟨a, g⟩
    simp
  right_inv f := Fin.cons_self_tail f
/-- Exact second-moment variance bound `E[(∑_{i < m} (1_{X_i = a₀} - p_i))^2] ≤ m` for independent coordinates `X ~
finDistPi D`. -/
private lemma finDistPi_variance_sum_le : ∀ {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (D : Fin m → FinDist A) (a₀ : A),
    (∑ x : Fin m → A, (finDistPi D).prob x *
      (∑ i : Fin m, ((if x i = a₀ then (1 : ℝ) else 0) - (D i).prob a₀)) ^ 2) ≤ (m : ℝ)
  | 0, A, _, _, D, a₀ => by simp
  | m + 1, A, _, _, D, a₀ => by
    rw [← Equiv.sum_comp (finConsEquiv m A), Fintype.sum_prod_type]
    let D' : Fin m → FinDist A := fun i => D i.succ
    let z0 : A → ℝ := fun a => (if a = a₀ then (1 : ℝ) else 0) - (D 0).prob a₀
    let S' : (Fin m → A) → ℝ := fun g => ∑ i : Fin m, ((if g i = a₀ then (1 : ℝ) else 0) - (D' i).prob a₀)
    have hprob : ∀ (a : A) (g : Fin m → A), (finDistPi D).prob ((finConsEquiv m A) (a, g)) =
        (D 0).prob a * (finDistPi D').prob g := by
      intro a g; simp only [finDistPi_prob, finConsEquiv, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]; rfl
    have hsum : ∀ (a : A) (g : Fin m → A), (∑ i : Fin (m + 1),
          ((if (finConsEquiv m A) (a, g) i = a₀ then (1 : ℝ) else 0) - (D i).prob a₀)) =
        z0 a + S' g := by
      intro a g; rw [Fin.sum_univ_succ]; rfl
    simp_rw [hprob, hsum]
    have hmean0 : (∑ a : A, (D 0).prob a * z0 a) = 0 := by
      dsimp only [z0]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (D 0).sum_one, one_mul]
      rw [Finset.sum_eq_single a₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      simp
    have hz0_sq : (∑ a : A, (D 0).prob a * (z0 a) ^ 2) ≤ 1 := by
      calc (∑ a : A, (D 0).prob a * (z0 a) ^ 2)
          ≤ ∑ a : A, (D 0).prob a * 1 := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((D 0).nonneg a)
            have hp0 : 0 ≤ (D 0).prob a₀ := (D 0).nonneg a₀
            have hp1 : (D 0).prob a₀ ≤ 1 := by
              rw [← (D 0).sum_one]; exact Finset.single_le_sum (fun b _ => (D 0).nonneg b) (Finset.mem_univ a₀)
            dsimp only [z0]
            by_cases ha : a = a₀
            · simp only [ha, ↓reduceIte]; nlinarith
            · simp only [ha, ↓reduceIte]; nlinarith
        _ = 1 := by simp [(D 0).sum_one]
    have hexpand : (∑ a : A, ∑ g : Fin m → A, (D 0).prob a * (finDistPi D').prob g * (z0 a + S' g) ^ 2) =
        (∑ a : A, (D 0).prob a * (z0 a) ^ 2) * (∑ g : Fin m → A, (finDistPi D').prob g) +
        (∑ a : A, (D 0).prob a * z0 a) * (∑ g : Fin m → A, 2 * ((finDistPi D').prob g * S' g)) +
        (∑ a : A, (D 0).prob a) * (∑ g : Fin m → A, (finDistPi D').prob g * (S' g) ^ 2) := by
      have h1 : ∀ (a : A) (g : Fin m → A), (D 0).prob a * (finDistPi D').prob g * (z0 a + S' g) ^ 2 =
          ((D 0).prob a * (z0 a) ^ 2) * (finDistPi D').prob g +
          ((D 0).prob a * z0 a) * (2 * ((finDistPi D').prob g * S' g)) +
          (D 0).prob a * ((finDistPi D').prob g * (S' g) ^ 2) := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hexpand, (finDistPi D').sum_one, mul_one, hmean0, zero_mul, add_zero, (D 0).sum_one, one_mul, Nat.cast_succ]
    have hih := finDistPi_variance_sum_le D' a₀; linarith
/-- Unified Chebyshev strong-typicality concentration bound for independent coordinates `finDistPi D` whose
coordinate means are within `δ₀` of `Q` and whose supports lie in `supp(Q)`. -/
private lemma finDistPi_chebyshev_typical {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hn : 1 ≤ n) {δ₀ δ : ℝ} (_hδ₀ : 0 ≤ δ₀) (hδ : 0 < δ)
    (D : Fin n → FinDist A) (Q : FinDist A)
    (hsupp : ∀ (i : Fin n) (a : A), 0 < (D i).prob a → 0 < Q.prob a)
    (hmean : ∀ a : A, |((n : ℝ)⁻¹ * ∑ i : Fin n, (D i).prob a) - Q.prob a| ≤ δ₀) :
    (∑ x : Fin n → A, if ¬ IsTypical (δ₀ + δ) Q x then (finDistPi D).prob x else 0) ≤
      (Fintype.card A : ℝ) / ((n : ℝ) * δ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnden_pos : 0 < ((n : ℝ) * δ) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hδ)
  have hpt : ∀ x : Fin n → A, (if ¬ IsTypical (δ₀ + δ) Q x then (finDistPi D).prob x else 0) ≤
      ∑ a : A, (finDistPi D).prob x * ((∑ i : Fin n, ((if x i = a then (1 : ℝ) else 0) - (D i).prob a)) ^ 2 /
          ((n : ℝ) * δ) ^ 2) := by
    intro x
    have hsum_nn : 0 ≤ ∑ a : A, (finDistPi D).prob x *
        ((∑ i : Fin n, ((if x i = a then (1 : ℝ) else 0) - (D i).prob a)) ^ 2 / ((n : ℝ) * δ) ^ 2) :=
      Finset.sum_nonneg fun a _ => mul_nonneg ((finDistPi D).nonneg x) (div_nonneg (sq_nonneg _) hnden_pos.le)
    by_cases htyp : IsTypical (δ₀ + δ) Q x
    · simp only [htyp, not_true_eq_false, ↓reduceIte]; exact hsum_nn
    · simp only [htyp, not_false_eq_true, ↓reduceIte]
      by_cases hpos : ∀ i : Fin n, 0 < (D i).prob (x i)
      · have hQpos : ∀ i : Fin n, 0 < Q.prob (x i) := fun i => hsupp i (x i) (hpos i)
        have hex : ∃ a : A, δ₀ + δ < |empFreq x a - Q.prob a| := by
          by_contra hall
          push Not at hall; exact htyp ⟨hQpos, hall⟩
        rcases hex with ⟨a₀, ha₀⟩
        have hdiff_gt : δ < |empFreq x a₀ - ((n : ℝ)⁻¹ * ∑ i : Fin n, (D i).prob a₀)| := by
          have hm := hmean a₀
          have htri := abs_add_le (empFreq x a₀ - ((n : ℝ)⁻¹ * ∑ i : Fin n, (D i).prob a₀))
            (((n : ℝ)⁻¹ * ∑ i : Fin n, (D i).prob a₀) - Q.prob a₀)
          rw [sub_add_sub_cancel] at htri; linarith
        have hsum_gt : (n : ℝ) * δ < |∑ i : Fin n, ((if x i = a₀ then (1 : ℝ) else 0) - (D i).prob a₀)| := by
          rw [empFreq_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_pos (inv_pos.mpr hn_pos)] at hdiff_gt
          have := mul_lt_mul_of_pos_left hdiff_gt hn_pos
          rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
        have hsq_ge : ((n : ℝ) * δ) ^ 2 ≤ (∑ i : Fin n, ((if x i = a₀ then (1 : ℝ) else 0) - (D i).prob a₀)) ^ 2 := by
          have h1 : ((n : ℝ) * δ) ^ 2 ≤ |∑ i : Fin n, ((if x i = a₀ then (1 : ℝ) else 0) - (D i).prob a₀)| ^ 2 :=
            pow_le_pow_left₀ (mul_pos hn_pos hδ).le hsum_gt.le 2
          rwa [sq_abs] at h1
        have hone : 1 ≤ (∑ i : Fin n, ((if x i = a₀ then (1 : ℝ) else 0) - (D i).prob a₀)) ^ 2 /
              ((n : ℝ) * δ) ^ 2 := (one_le_div hnden_pos).mpr hsq_ge
        calc (finDistPi D).prob x
            ≤ (finDistPi D).prob x * ((∑ i : Fin n, ((if x i = a₀ then (1 : ℝ) else 0) - (D i).prob a₀)) ^ 2 /
                  ((n : ℝ) * δ) ^ 2) :=
              le_mul_of_one_le_right ((finDistPi D).nonneg x) hone
          _ ≤ ∑ a : A, (finDistPi D).prob x *
                ((∑ i : Fin n, ((if x i = a then (1 : ℝ) else 0) - (D i).prob a)) ^ 2 / ((n : ℝ) * δ) ^ 2) :=
              Finset.single_le_sum
                (f := fun a : A => (finDistPi D).prob x *
                  ((∑ i : Fin n, ((if x i = a then (1 : ℝ) else 0) - (D i).prob a)) ^ 2 / ((n : ℝ) * δ) ^ 2))
                (fun a _ => mul_nonneg ((finDistPi D).nonneg x) (div_nonneg (sq_nonneg _) hnden_pos.le))
                (Finset.mem_univ a₀)
      · push Not at hpos; rcases hpos with ⟨i₀, hi₀⟩
        have hz : (D i₀).prob (x i₀) = 0 := le_antisymm hi₀ ((D i₀).nonneg (x i₀))
        have hpz : ∏ i : Fin n, (D i).prob (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hz; simp [hpz]
  calc (∑ x : Fin n → A, if ¬ IsTypical (δ₀ + δ) Q x then (finDistPi D).prob x else 0)
      ≤ ∑ x : Fin n → A, ∑ a : A, (finDistPi D).prob x *
          ((∑ i : Fin n, ((if x i = a then (1 : ℝ) else 0) - (D i).prob a)) ^ 2 /
            ((n : ℝ) * δ) ^ 2) := Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ a : A, (∑ x : Fin n → A, (finDistPi D).prob x *
            (∑ i : Fin n, ((if x i = a then (1 : ℝ) else 0) - (D i).prob a)) ^ 2) /
          ((n : ℝ) * δ) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [← mul_div_assoc, Finset.sum_div]
    _ ≤ ∑ _a : A, (n : ℝ) / ((n : ℝ) * δ) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_right (finDistPi_variance_sum_le D a) hnden_pos.le
    _ = (Fintype.card A : ℝ) / ((n : ℝ) * δ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hn_pos.ne', hδ.ne']
/-- I.i.d. strong-typicality concentration: `P_{Q^n}(¬ IsTypical δ Q x) ≤ |A| / (n * δ^2)`. -/
theorem iid_typical_prob_le {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (Q : FinDist A) :
    (∑ x : Fin n → A, if ¬ IsTypical δ Q x then (finDistIID n Q).prob x else 0) ≤
      (Fintype.card A : ℝ) / ((n : ℝ) * δ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := finDistPi_chebyshev_typical hn le_rfl hδ (fun _ => Q) Q (fun _ _ hp => hp) (fun a => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn0, one_mul, sub_self, abs_zero])
  simpa only [zero_add, finDistIID] using h
/-- Conditional distribution `P(B = · | A = a)` of `P_{AB} : FinDist (A × B)` (defaulting to `FinDist.uniform B` on
zero-probability fibers `P_A(a) = 0`). -/
noncomputable def condDistRight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [Nonempty B] (P : FinDist (A × B)) (a : A) : FinDist B :=
  if ha : (finDistMap P Prod.fst).prob a = 0 then FinDist.uniform B
  else
    { prob := fun b => P.prob (a, b) / (finDistMap P Prod.fst).prob a
      nonneg := fun b => div_nonneg (P.nonneg (a, b)) ((finDistMap P Prod.fst).nonneg a)
      sum_one := by
        rw [← Finset.sum_div]
        have hsum : (∑ b : B, P.prob (a, b)) = (finDistMap P Prod.fst).prob a := by
          rw [finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp
          · intro a' _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsum, div_self ha] }
/-- Evaluation of `condDistRight P a` when `0 < P_A(a)`. -/
private lemma condDistRight_prob_of_pos {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [Nonempty B] (P : FinDist (A × B)) {a : A}
    (ha : 0 < (finDistMap P Prod.fst).prob a) (b : B) :
    (condDistRight P a).prob b = P.prob (a, b) / (finDistMap P Prod.fst).prob a := by
  unfold condDistRight; simp [ha.ne']
/-- Conditional strong-typicality concentration: for any `a : Fin n → A` with `IsTypical δ (finDistMap P Prod.fst)
a`, drawing `b_i ~ condDistRight P (a i)` independently fails `IsTypical (2 * δ) P (fun i => (a i, b i))` with
probability at most `|A × B| / (n * δ^2)`. -/
theorem cond_typical_prob_le {n : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty B]
    (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (P : FinDist (A × B))
    {a : Fin n → A} (ha : IsTypical δ (finDistMap P Prod.fst) a) :
    (∑ b : Fin n → B, if ¬ IsTypical (2 * δ) P (fun i => (a i, b i)) then
        (finDistPi fun i => condDistRight P (a i)).prob b
      else 0) ≤ (Fintype.card (A × B) : ℝ) / ((n : ℝ) * δ ^ 2) := by
  let Dj : Fin n → FinDist (A × B) := fun i => finDistMap (condDistRight P (a i)) (fun b => (a i, b))
  have hDj_prob : ∀ (i : Fin n) (ab : A × B),
      (Dj i).prob ab = if a i = ab.1 then (condDistRight P (a i)).prob ab.2 else 0 := by
    intro i ⟨a₀, b₀⟩; dsimp only [Dj]; rw [finDistMap_prob]
    by_cases hai : a i = a₀
    · rw [Finset.sum_eq_single b₀]
      · simp [hai]
      · intro b' _ hne; simp [hai, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hai, ↓reduceIte]
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [hai]
  have hsupp : ∀ (i : Fin n) (ab : A × B), 0 < (Dj i).prob ab → 0 < P.prob ab := by
    intro i ⟨a₀, b₀⟩ hpos; rw [hDj_prob] at hpos
    by_cases hai : a i = a₀
    · simp only [hai, ↓reduceIte] at hpos; subst hai; rw [condDistRight_prob_of_pos P (ha.1 i)] at hpos
      exact (div_pos_iff_of_pos_right (ha.1 i)).mp hpos
    · simp [hai] at hpos
  have hmean : ∀ ab : A × B, |((n : ℝ)⁻¹ * ∑ i : Fin n, (Dj i).prob ab) - P.prob ab| ≤ δ := by
    rintro ⟨a₀, b₀⟩; simp_rw [hDj_prob]
    by_cases hpA : (finDistMap P Prod.fst).prob a₀ = 0
    · have hno_i : ∀ i : Fin n, a i ≠ a₀ := by
        intro i heq
        have := ha.1 i; rw [heq, hpA] at this; exact lt_irrefl 0 this
      have hpAB : P.prob (a₀, b₀) = 0 := by
        have hle := prob_le_finDistMap_prob P Prod.fst (a₀, b₀)
        dsimp only at hle; rw [hpA] at hle; exact le_antisymm hle (P.nonneg _)
      simp [hno_i, hpAB, hδ.le]
    · have hpA_pos : 0 < (finDistMap P Prod.fst).prob a₀ :=
        lt_of_le_of_ne ((finDistMap P Prod.fst).nonneg a₀) (Ne.symm hpA)
      have hterm : ∀ i : Fin n, (if a i = a₀ then (condDistRight P (a i)).prob b₀ else 0) =
          (if a i = a₀ then (1 : ℝ) else 0) * (P.prob (a₀, b₀) / (finDistMap P Prod.fst).prob a₀) := by
        intro i
        by_cases hai : a i = a₀
        · subst hai; simp [condDistRight_prob_of_pos P hpA_pos]
        · simp [hai]
      simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc, ← empFreq_eq_sum]
      have hratio_le : P.prob (a₀, b₀) / (finDistMap P Prod.fst).prob a₀ ≤ 1 :=
        (div_le_one hpA_pos).mpr (prob_le_finDistMap_prob P Prod.fst (a₀, b₀))
      have hratio_nn : 0 ≤ P.prob (a₀, b₀) / (finDistMap P Prod.fst).prob a₀ := div_nonneg (P.nonneg _) hpA_pos.le
      have hrw : empFreq a a₀ * (P.prob (a₀, b₀) / (finDistMap P Prod.fst).prob a₀) - P.prob (a₀, b₀) =
          (empFreq a a₀ - (finDistMap P Prod.fst).prob a₀) * (P.prob (a₀, b₀) / (finDistMap P Prod.fst).prob a₀) := by
        rw [sub_mul, mul_div_cancel₀ _ hpA]
      rw [hrw, abs_mul, abs_of_nonneg hratio_nn]
      calc |empFreq a a₀ - (finDistMap P Prod.fst).prob a₀| *
              (P.prob (a₀, b₀) / (finDistMap P Prod.fst).prob a₀)
          ≤ δ * 1 := mul_le_mul (ha.2 a₀) hratio_le hratio_nn hδ.le
        _ = δ := mul_one δ
  have hcheb := finDistPi_chebyshev_typical hn hδ.le hδ Dj P hsupp hmean
  rw [show δ + δ = 2 * δ by ring] at hcheb
  have hsum_eq : (∑ b : Fin n → B, if ¬ IsTypical (2 * δ) P (fun i => (a i, b i)) then
          (finDistPi fun i => condDistRight P (a i)).prob b else 0) =
      ∑ ab : Fin n → A × B, if ¬ IsTypical (2 * δ) P ab then (finDistPi Dj).prob ab else 0 := by
    let emb : (Fin n → B) → (Fin n → A × B) := fun b i => (a i, b i)
    have hinj : Function.Injective emb := fun b1 b2 h => by
      funext i; exact (Prod.mk.inj (congrFun h i)).2
    have hprob_emb : ∀ b : Fin n → B,
        (finDistPi fun i => condDistRight P (a i)).prob b = (finDistPi Dj).prob (emb b) := by
      intro b; simp only [finDistPi_prob, emb, hDj_prob, ↓reduceIte]
    simp_rw [hprob_emb]
    change (∑ b : Fin n → B, if ¬ IsTypical (2 * δ) P (emb b) then (finDistPi Dj).prob (emb b) else 0) = _
    rw [← Finset.sum_image (f := fun ab => if ¬ IsTypical (2 * δ) P ab then (finDistPi Dj).prob ab else 0)
      (s := Finset.univ) (fun x _ y _ h => hinj h)]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro ab _ hnot
    by_cases hall : ∀ i : Fin n, (ab i).1 = a i
    · exfalso; apply hnot
      rw [Finset.mem_image]
      refine ⟨fun i => (ab i).2, Finset.mem_univ _, ?_⟩
      funext i; exact Prod.ext (hall i).symm rfl
    · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      have hz : (Dj i₀).prob (ab i₀) = 0 := by rw [hDj_prob]; simp [Ne.symm hi₀]
      have hpz : ∏ i : Fin n, (Dj i).prob (ab i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hz; simp [hpz]
  rw [hsum_eq]; exact hcheb
/-- Lipschitz sensitivity constant `∑_{P(a,b) > 0} |log₂(P(a,b) / (P_A(a) P_B(b)))|` for the joint-to-marginal
likelihood ratio on `P : FinDist (A × B)`. -/
noncomputable def infoLipConst {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist (A × B)) : ℝ :=
  ∑ ab : A × B, if 0 < P.prob ab then
      |Real.logb 2 (P.prob ab / ((finDistMap P Prod.fst).prob ab.1 * (finDistMap P Prod.snd).prob ab.2))|
    else 0
/-- `infoLipConst P` is nonnegative. -/
private lemma infoLipConst_nonneg {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist (A × B)) :
    0 ≤ infoLipConst P :=
  Finset.sum_nonneg fun ab _ => by split_ifs <;> positivity
/-- **Joint-to-Product Likelihood Ratio Sandwich (`typical_joint_iid_ratio_bounds`):**
Whenever `(a^n, b^n)` is `δ`-strongly typical for `P : FinDist (A × B)` (`n ≥ 1`, `δ ≥ 0`),
the i.i.d. marginal probability `P_B^n(b^n)` and conditional product probability
`∏_i P_{B|A}(b_i | a_i)` satisfy:
1. `2^{-n (I(A; B) + δ · infoLipConst P)} · ∏_i P_{B|A}(b_i | a_i) ≤ P_B^n(b^n)`,
2. `P_B^n(b^n) ≤ 2^{-n (I(A; B) - δ · infoLipConst P)} · ∏_i P_{B|A}(b_i | a_i)`. -/
theorem typical_joint_iid_ratio_bounds {n : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty B]
    (hn : 1 ≤ n) {δ : ℝ} (P : FinDist (A × B))
    {a : Fin n → A} {b : Fin n → B} (htyp : IsTypical δ P (fun i => (a i, b i))) :
    (2 : ℝ) ^ (-(n : ℝ) * (rvMutualInfo P Prod.fst Prod.snd + δ * infoLipConst P)) *
        (finDistPi fun i => condDistRight P (a i)).prob b ≤
      (finDistIID n (finDistMap P Prod.snd)).prob b ∧
    (finDistIID n (finDistMap P Prod.snd)).prob b ≤
      (2 : ℝ) ^ (-(n : ℝ) * (rvMutualInfo P Prod.fst Prod.snd - δ * infoLipConst P)) *
        (finDistPi fun i => condDistRight P (a i)).prob b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let PA := finDistMap P Prod.fst
  let PB := finDistMap P Prod.snd
  let Lfn : A × B → ℝ := fun ab => if 0 < P.prob ab then Real.logb 2 (P.prob ab / (PA.prob ab.1 * PB.prob ab.2)) else 0
  have hPA_pos : ∀ ab : A × B, 0 < P.prob ab → 0 < PA.prob ab.1 := fun ab hp =>
    lt_of_lt_of_le hp (prob_le_finDistMap_prob P Prod.fst ab)
  have hPB_pos : ∀ ab : A × B, 0 < P.prob ab → 0 < PB.prob ab.2 := fun ab hp =>
    lt_of_lt_of_le hp (prob_le_finDistMap_prob P Prod.snd ab)
  have hMI : rvMutualInfo P Prod.fst Prod.snd = ∑ ab : A × B, P.prob ab * Lfn ab := by
    unfold rvMutualInfo; rw [rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega, rvEntropy_eq_sum_omega]
    have hid_map : finDistMap P (fun ω : A × B => (ω.1, ω.2)) = P := by
      apply finDist_eq_of_prob_eq; funext ab; rw [finDistMap_prob, Finset.sum_eq_single ab]
      · simp
      · intro ab' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hid_map, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    dsimp only [PA, PB, Lfn]
    by_cases hp : 0 < P.prob ab
    · simp only [hp, ↓reduceIte]
      have hA := hPA_pos ab hp
      have hB := hPB_pos ab hp; rw [Real.logb_div hp.ne' (mul_pos hA hB).ne', Real.logb_mul hA.ne' hB.ne']; ring
    · have hp0 : P.prob ab = 0 := le_antisymm (not_lt.mp hp) (P.nonneg ab); simp [hp0]
  have hp_iid_pos : 0 < (finDistIID n PB).prob b := by
    simp only [finDistIID, finDistPi_prob]; exact Finset.prod_pos fun i _ => hPB_pos (a i, b i) (htyp.1 i)
  have hp_cond_eq : ∀ i : Fin n, (condDistRight P (a i)).prob (b i) = P.prob (a i, b i) / PA.prob (a i) :=
    fun i => condDistRight_prob_of_pos P (hPA_pos (a i, b i) (htyp.1 i)) (b i)
  have hp_cond_pos : 0 < (finDistPi fun i => condDistRight P (a i)).prob b := by
    simp only [finDistPi_prob]
    exact Finset.prod_pos fun i _ => by
      rw [hp_cond_eq i]; exact div_pos (htyp.1 i) (hPA_pos (a i, b i) (htyp.1 i))
  have hlog_ratio : Real.logb 2 ((finDistIID n PB).prob b / (finDistPi fun i => condDistRight P (a i)).prob b) =
      -(n : ℝ) * ∑ ab : A × B, empFreq (fun i => (a i, b i)) ab * Lfn ab := by
    rw [Real.logb_div hp_iid_pos.ne' hp_cond_pos.ne']
    have hlog_prod : ∀ {f : Fin n → ℝ}, (∀ i, 0 < f i) →
        Real.logb 2 (∏ i : Fin n, f i) = ∑ i : Fin n, Real.logb 2 (f i) := by
      intro f hf; unfold Real.logb; rw [Real.log_prod (fun i _ => (hf i).ne'), Finset.sum_div]
    have hl1 : Real.logb 2 ((finDistIID n PB).prob b) = ∑ i : Fin n, Real.logb 2 (PB.prob (b i)) :=
      hlog_prod fun i => hPB_pos (a i, b i) (htyp.1 i)
    have hl2 : Real.logb 2 ((finDistPi fun i => condDistRight P (a i)).prob b) =
        ∑ i : Fin n, Real.logb 2 (P.prob (a i, b i) / PA.prob (a i)) := by
      simp only [finDistPi_prob]; simp_rw [hp_cond_eq]
      exact hlog_prod fun i => div_pos (htyp.1 i) (hPA_pos (a i, b i) (htyp.1 i))
    rw [hl1, hl2, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n, Real.logb 2 (PB.prob (b i)) - Real.logb 2 (P.prob (a i, b i) / PA.prob (a i)) =
        -Lfn (a i, b i) := by
      intro i
      have hp := htyp.1 i
      have hA := hPA_pos (a i, b i) hp
      have hB := hPB_pos (a i, b i) hp; dsimp only [Lfn]; simp only [hp, ↓reduceIte]
      rw [Real.logb_div hp.ne' hA.ne', Real.logb_div hp.ne' (mul_pos hA hB).ne', Real.logb_mul hA.ne' hB.ne']; ring
    simp_rw [hterm]; rw [sum_comp_eq_sum_empCount (fun i => (a i, b i)) (fun ab => -Lfn ab)]; unfold empFreq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    field_simp [hn_pos.ne']
  have hdiff : |(∑ ab : A × B, empFreq (fun i => (a i, b i)) ab * Lfn ab) -
        rvMutualInfo P Prod.fst Prod.snd| ≤ δ * infoLipConst P := by
    rw [hMI, ← Finset.sum_sub_distrib]
    calc |∑ ab : A × B, (empFreq (fun i => (a i, b i)) ab * Lfn ab - P.prob ab * Lfn ab)|
        ≤ ∑ ab : A × B, |empFreq (fun i => (a i, b i)) ab * Lfn ab - P.prob ab * Lfn ab| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ab : A × B, δ * (if 0 < P.prob ab then
            |Real.logb 2 (P.prob ab / (PA.prob ab.1 * PB.prob ab.2))| else 0) := by
          refine Finset.sum_le_sum fun ab _ => ?_
          rw [← sub_mul, abs_mul]; dsimp only [Lfn]
          by_cases hp : 0 < P.prob ab
          · simp only [hp, ↓reduceIte]; exact mul_le_mul_of_nonneg_right (htyp.2 ab) (abs_nonneg _)
          · simp [hp]
      _ = δ * infoLipConst P := by rw [← Finset.mul_sum]; rfl
  have hbd := abs_sub_le_iff.mp hdiff
  have hlog_lo : -(n : ℝ) * (rvMutualInfo P Prod.fst Prod.snd + δ * infoLipConst P) ≤
      Real.logb 2 ((finDistIID n PB).prob b / (finDistPi fun i => condDistRight P (a i)).prob b) := by
    rw [hlog_ratio]; nlinarith [hbd.1, hn_pos]
  have hlog_hi : Real.logb 2 ((finDistIID n PB).prob b / (finDistPi fun i => condDistRight P (a i)).prob b) ≤
      -(n : ℝ) * (rvMutualInfo P Prod.fst Prod.snd - δ * infoLipConst P) := by
    rw [hlog_ratio]; nlinarith [hbd.2, hn_pos]
  have hrpow_id : (2 : ℝ) ^ Real.logb 2 ((finDistIID n PB).prob b /
      (finDistPi fun i => condDistRight P (a i)).prob b) =
      (finDistIID n PB).prob b / (finDistPi fun i => condDistRight P (a i)).prob b :=
    Real.rpow_logb zero_lt_two (by norm_num) (div_pos hp_iid_pos hp_cond_pos)
  have hlo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_lo
  have hhi := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_hi
  rw [hrpow_id, le_div_iff₀ hp_cond_pos] at hlo; rw [hrpow_id, div_le_iff₀ hp_cond_pos] at hhi; exact ⟨hlo, hhi⟩
/-- Equivalence splitting `I → α` at coordinate `i₀ : I`. -/
private def piSplitAt {I : Type*} [DecidableEq I] (i₀ : I) (α : Type*) : (I → α) ≃ α × ({i : I // i ≠ i₀} → α) where
  toFun f := (f i₀, fun j => f j.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by funext i; by_cases h : i = i₀ <;> simp [h]
  right_inv := by
    rintro ⟨a, g⟩; apply Prod.ext
    · simp
    · funext j; simp [j.2]
/-- Product factorization of `∏ i : I, w ((piSplitAt i₀ α).symm (a, g) i)`. -/
private lemma prod_piSplitAt_symm {I α : Type*} [Fintype I] [DecidableEq I]
    (i₀ : I) (w : α → ℝ) (a : α) (g : {i : I // i ≠ i₀} → α) :
    (∏ i : I, w ((piSplitAt i₀ α).symm (a, g) i)) = w a * ∏ j : {i : I // i ≠ i₀}, w (g j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi : (piSplitAt i₀ α).symm (a, g) i₀ = a := by simp [piSplitAt]
  rw [hi]; congr 1
  refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
    (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) ?_
  intro j hj; simp [piSplitAt, (Finset.mem_erase.mp hj).1]
/-- Probability of `∀ l : Fin L, E (f l)` under `finDistIID L Q` equals `(P_Q(E)) ^ L`. -/
private lemma finDistIID_forall_prob {L : ℕ} {A : Type*} [Fintype A] (Q : FinDist A) (E : A → Prop) :
    (∑ f : Fin L → A, if ∀ l : Fin L, E (f l) then (finDistIID L Q).prob f else 0) =
      (∑ a : A, if E a then Q.prob a else 0) ^ L := by
  have hpt : ∀ f : Fin L → A, (if ∀ l : Fin L, E (f l) then (finDistIID L Q).prob f else 0) =
      ∏ l : Fin L, (if E (f l) then Q.prob (f l) else 0) := by
    intro f
    by_cases hall : ∀ l : Fin L, E (f l)
    · simp [hall, finDistIID, finDistPi_prob]
    · simp only [hall, ↓reduceIte]; push Not at hall; rcases hall with ⟨l₀, hl₀⟩; symm
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])
  simp_rw [hpt]
  rw [(Fintype.prod_sum (fun (_ : Fin L) (a : A) => if E a then Q.prob a else 0)).symm,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- Union-bound expectation over all non-`m` bins `Crest : {j : Fin M // j ≠ m} → (Fin L → A)`. -/
private lemma finDistIID_other_bins_union_le {M L : ℕ} {A : Type*} [Fintype A]
    (m : Fin M) (Q : FinDist A) (E : A → Prop) :
    (∑ Crest : {j : Fin M // j ≠ m} → (Fin L → A), if ∃ j : {j : Fin M // j ≠ m}, ∃ l : Fin L, E (Crest j l) then
        ∏ j : {j : Fin M // j ≠ m}, (finDistIID L Q).prob (Crest j) else 0) ≤
      (M : ℝ) * (L : ℝ) * (∑ a : A, if E a then Q.prob a else 0) := by
  let W : ({j : Fin M // j ≠ m} → (Fin L → A)) → ℝ :=
    fun Crest => ∏ j : {j : Fin M // j ≠ m}, (finDistIID L Q).prob (Crest j)
  have hW_nn : ∀ Crest, 0 ≤ W Crest := fun Crest => Finset.prod_nonneg fun j _ => (finDistIID L Q).nonneg (Crest j)
  have hsingle : ∀ (j₀ : {j : Fin M // j ≠ m}) (l₀ : Fin L), (∑ Crest, if E (Crest j₀ l₀) then W Crest else 0) =
        ∑ a : A, if E a then Q.prob a else 0 := by
    intro j₀ l₀; rw [← Equiv.sum_comp (piSplitAt j₀ (Fin L → A)).symm, Fintype.sum_prod_type]
    have h1 : ∀ (bin₀ : Fin L → A) (rest : {k : {j : Fin M // j ≠ m} // k ≠ j₀} → (Fin L → A)),
        (if E ((piSplitAt j₀ (Fin L → A)).symm (bin₀, rest) j₀ l₀) then
          W ((piSplitAt j₀ (Fin L → A)).symm (bin₀, rest)) else 0) =
        (if E (bin₀ l₀) then (finDistIID L Q).prob bin₀ else 0) * ∏ k, (finDistIID L Q).prob (rest k) := by
      intro bin₀ rest; dsimp only [W]; rw [prod_piSplitAt_symm]
      have hcoord : (piSplitAt j₀ (Fin L → A)).symm (bin₀, rest) j₀ = bin₀ := by simp [piSplitAt]
      rw [hcoord]
      split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hrest1 : (∏ _k : {k : {j : Fin M // j ≠ m} // k ≠ j₀}, ∑ b : Fin L → A, (finDistIID L Q).prob b) = 1 :=
      Finset.prod_eq_one fun _ _ => (finDistIID L Q).sum_one
    simp_rw [hrest1, mul_one]; rw [← Equiv.sum_comp (piSplitAt l₀ A).symm, Fintype.sum_prod_type]
    have h2 : ∀ (a₀ : A) (brest : {l : Fin L // l ≠ l₀} → A), (if E ((piSplitAt l₀ A).symm (a₀, brest) l₀) then
          (finDistIID L Q).prob ((piSplitAt l₀ A).symm (a₀, brest)) else 0) =
        (if E a₀ then Q.prob a₀ else 0) * ∏ l, Q.prob (brest l) := by
      intro a₀ brest; simp only [finDistIID, finDistPi_prob]; rw [prod_piSplitAt_symm]
      have hcoord : (piSplitAt l₀ A).symm (a₀, brest) l₀ = a₀ := by simp [piSplitAt]
      rw [hcoord]
      split_ifs <;> ring
    simp_rw [h2, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hbrest1 : (∏ _l : {l : Fin L // l ≠ l₀}, ∑ a : A, Q.prob a) = 1 := Finset.prod_eq_one fun _ _ => Q.sum_one
    simp_rw [hbrest1, mul_one]
  calc (∑ Crest, if ∃ j, ∃ l, E (Crest j l) then W Crest else 0)
      ≤ ∑ Crest, ∑ j : {j : Fin M // j ≠ m}, ∑ l : Fin L, (if E (Crest j l) then W Crest else 0) := by
        refine Finset.sum_le_sum fun Crest _ => ?_
        by_cases hex : ∃ j, ∃ l, E (Crest j l)
        · simp only [hex, ↓reduceIte]; rcases hex with ⟨j₀, l₀, hjl⟩
          calc W Crest
              ≤ ∑ l : Fin L, if E (Crest j₀ l) then W Crest else 0 := by
                have := Finset.single_le_sum
                  (f := fun l : Fin L => if E (Crest j₀ l) then W Crest else 0)
                  (fun l _ => by split_ifs; exact hW_nn Crest; exact le_rfl)
                  (Finset.mem_univ l₀)
                simpa [hjl] using this
            _ ≤ ∑ j : {j : Fin M // j ≠ m}, ∑ l : Fin L, if E (Crest j l) then W Crest else 0 :=
                Finset.single_le_sum
                  (f := fun j : {j : Fin M // j ≠ m} => ∑ l : Fin L, if E (Crest j l) then W Crest else 0)
                  (fun j _ => Finset.sum_nonneg fun l _ => by
                    split_ifs; exact hW_nn Crest; exact le_rfl)
                  (Finset.mem_univ j₀)
        · simp only [hex, ↓reduceIte]
          exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => by
            split_ifs; exact hW_nn Crest; exact le_rfl
    _ = ∑ j : {j : Fin M // j ≠ m}, ∑ l : Fin L, (∑ Crest, if E (Crest j l) then W Crest else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = (Fintype.card {j : Fin M // j ≠ m} : ℝ) * (L : ℝ) * (∑ a : A, if E a then Q.prob a else 0) := by
        simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    _ ≤ (M : ℝ) * (L : ℝ) * (∑ a : A, if E a then Q.prob a else 0) := by
        have hcard : (Fintype.card {j : Fin M // j ≠ m} : ℝ) ≤ (M : ℝ) := by
          have := Fintype.card_subtype_le (fun j : Fin M => j ≠ m); rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hnn : 0 ≤ (∑ a : A, if E a then Q.prob a else 0) :=
          Finset.sum_nonneg fun a _ => by split_ifs; exact Q.nonneg a; exact le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg L)) hnn
/-- Elementary exponential bound `(1 - p)^L ≤ 1 / t` when `0 ≤ p ≤ 1` and `0 < t ≤ L * p`. -/
private lemma one_sub_pow_le_inv {L : ℕ} {p t : ℝ} (hp1 : p ≤ 1) (ht : 0 < t) (htLp : t ≤ (L : ℝ) * p) :
    (1 - p) ^ L ≤ 1 / t := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow : (1 - p) ^ L ≤ Real.exp (-(L : ℝ) * p) := by
    calc (1 - p) ^ L ≤ (Real.exp (-p)) ^ L := pow_le_pow_left₀ (by linarith) h1 L
      _ = Real.exp ((L : ℝ) * (-p)) := (Real.exp_nat_mul (-p) L).symm
      _ = Real.exp (-(L : ℝ) * p) := by ring_nf
  have hexp_le : Real.exp (-(L : ℝ) * p) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hexp_inv : Real.exp (-t) ≤ 1 / t := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ ht (by linarith [Real.add_one_le_exp t])
  exact (hpow.trans hexp_le).trans hexp_inv
/-- Elementary base-2 decay bound `2^{-y} ≤ 1 / (y * ln 2)` for `y > 0`. -/
private lemma two_rpow_neg_le_inv {y : ℝ} (hy : 0 < y) : (2 : ℝ) ^ (-y) ≤ 1 / (y * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hylog : 0 < y * Real.log 2 := mul_pos hy hlog2; rw [Real.rpow_neg zero_le_two, one_div]
  refine inv_anti₀ hylog ?_
  rw [Real.rpow_def_of_pos zero_lt_two y, mul_comm y (Real.log 2)]; linarith [Real.add_one_le_exp (Real.log 2 * y)]
/-- Lower bound `(y * ln 2) ≤ 2^y` for `0 ≤ y`. -/
private lemma mul_log_two_le_two_rpow {y : ℝ} : y * Real.log 2 ≤ (2 : ℝ) ^ y := by
  rw [Real.rpow_def_of_pos zero_lt_two y, mul_comm y (Real.log 2)]; linarith [Real.add_one_le_exp (Real.log 2 * y)]
/-- **Gel'fand–Pinsker (1980) Random-Binning Achievability (`gelfand_pinsker_binning_achievability`):** For every
discrete memoryless state channel `ch : StateDMC S X Y`, every finite auxiliary alphabet `U`, every single-letter
test channel `tc : GPTestChannel S U X`, every target rate `R` with `0 ≤ R < gpRate ch tc`, and every error
tolerance `0 < ε`, there exist a block length `n ≥ 1`, a message cardinality `M ≥ 2`, and a deterministic
non-causal block code `code : NonCausalBlockCode S X Y M n` achieving rate `R ≤ (log₂ M) / n` and average error
probability `blockErrorProb _ ch code ≤ ε`. -/
theorem gelfand_pinsker_binning_achievability {S U X Y : Type*} [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq U] [DecidableEq X] [DecidableEq Y]
    [Nonempty U] [Nonempty X]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X)
    {R ε : ℝ} (hR0 : 0 ≤ R) (hR : R < gpRate ch tc) (hε : 0 < ε) :
    ∃ (n M : ℕ) (hM : 2 ≤ M) (code : NonCausalBlockCode S X Y M n), 1 ≤ n ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      blockErrorProb (by omega) ch code ≤ ε := by
  have : Nonempty S := nonempty_of_finDist ch.stateDist
  have : Nonempty Y := nonempty_of_finDist (ch.channel (Classical.arbitrary X, Classical.arbitrary S))
  let P := gpJoint ch tc
  let P_SU : FinDist (S × U) := finDistMap P (fun ω => (ω.1, ω.2.1))
  let P_SUX : FinDist ((S × U) × X) := finDistMap P (fun ω => ((ω.1, ω.2.1), ω.2.2.1))
  let P_SUY : FinDist ((S × U) × Y) := finDistMap P (fun ω => ((ω.1, ω.2.1), ω.2.2.2))
  let P_YU : FinDist (Y × U) := finDistMap P (fun ω => (ω.2.2.2, ω.2.1))
  let P_U : FinDist U := finDistMap P (fun ω => ω.2.1)
  have hPSU_fst : finDistMap P_SU Prod.fst = ch.stateDist := by
    apply finDist_eq_of_prob_eq; funext s₀; dsimp only [P_SU]
    rw [finDistMap_comp, finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
    simp only [Function.comp_apply, ↓reduceIte, P, gpJoint]
    have hy : ∀ u x, (∑ y : Y, ch.stateDist.prob s₀ * (tc.auxKernel s₀).prob (u, x) * (ch.channel (x, s₀)).prob y) =
        ch.stateDist.prob s₀ * (tc.auxKernel s₀).prob (u, x) := fun u x => by
      rw [← Finset.mul_sum, (ch.channel (x, s₀)).sum_one, mul_one]
    simp_rw [hy, ← Finset.mul_sum]
    have hux : (∑ u : U, ∑ x : X, (tc.auxKernel s₀).prob (u, x)) = 1 := by
      rw [← Fintype.sum_prod_type]; exact (tc.auxKernel s₀).sum_one
    rw [hux, mul_one]
  have hPSU_snd : finDistMap P_SU Prod.snd = P_U := by dsimp [P_SU, P_U]; rw [finDistMap_comp]; rfl
  have hPYU_snd : finDistMap P_YU Prod.snd = P_U := by dsimp [P_YU, P_U]; rw [finDistMap_comp]; rfl
  have hPSUY_fst : finDistMap P_SUY Prod.fst = P_SU := by dsimp [P_SUY, P_SU]; rw [finDistMap_comp]; rfl
  have hPSUY_to_PYU : finDistMap P_SUY (fun t => (t.2, t.1.2)) = P_YU := by
    dsimp [P_SUY, P_YU]; rw [finDistMap_comp]; rfl
  have hchan_cons : ∀ (s₀ : S) (u₀ : U) (y₀ : Y), 0 < P_SU.prob (s₀, u₀) →
      (∑ x₀ : X, (condDistRight P_SUX (s₀, u₀)).prob x₀ * (ch.channel (x₀, s₀)).prob y₀) =
        (condDistRight P_SUY (s₀, u₀)).prob y₀ := by
    intro s₀ u₀ y₀ hpos
    have hPSUX_fst : finDistMap P_SUX Prod.fst = P_SU := by dsimp [P_SUX, P_SU]; rw [finDistMap_comp]; rfl
    have hposX : 0 < (finDistMap P_SUX Prod.fst).prob (s₀, u₀) := by rwa [hPSUX_fst]
    have hposY : 0 < (finDistMap P_SUY Prod.fst).prob (s₀, u₀) := by rwa [hPSUY_fst]
    simp_rw [condDistRight_prob_of_pos P_SUX hposX, condDistRight_prob_of_pos P_SUY hposY,
      hPSUX_fst, hPSUY_fst, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    have hnumX : ∀ x₀ : X, P_SUX.prob ((s₀, u₀), x₀) = ch.stateDist.prob s₀ * (tc.auxKernel s₀).prob (u₀, x₀) := by
      intro x₀; dsimp only [P_SUX]; rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      rw [Finset.sum_eq_single u₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      rw [Finset.sum_eq_single x₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      simp only [↓reduceIte, P, gpJoint, ← Finset.mul_sum, (ch.channel (x₀, s₀)).sum_one, mul_one]
    have hnumY : P_SUY.prob ((s₀, u₀), y₀) = ∑ x₀ : X, ch.stateDist.prob s₀ * (tc.auxKernel s₀).prob (u₀, x₀) *
          (ch.channel (x₀, s₀)).prob y₀ := by
      dsimp only [P_SUY]; rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      rw [Finset.sum_eq_single u₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      rw [Finset.sum_eq_single y₀ (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      simp [P, gpJoint]
    simp_rw [hnumX, hnumY]
  let I_SU := rvMutualInfo P_SU Prod.fst Prod.snd
  let I_YU := rvMutualInfo P_YU Prod.fst Prod.snd
  have hISU_nn : 0 ≤ I_SU := rvMutualInfo_nonneg P_SU Prod.fst Prod.snd
  have hgp_eq : gpRate ch tc = I_YU - I_SU := by
    have h1 : I_YU = rvMutualInfo P (fun ω => ω.2.1) (fun ω => ω.2.2.2) := by
      dsimp only [I_YU]; rw [rvMutualInfo_symm]; unfold rvMutualInfo rvEntropy; simp only [P_YU, finDistMap_comp]; rfl
    have h2 : I_SU = rvMutualInfo P (fun ω => ω.2.1) (fun ω => ω.1) := by
      dsimp only [I_SU]; rw [rvMutualInfo_symm]; unfold rvMutualInfo rvEntropy; simp only [P_SU, finDistMap_comp]; rfl
    unfold gpRate; rw [← h1, ← h2]
  let Δ := gpRate ch tc - R
  have hΔ : 0 < Δ := sub_pos.mpr hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let cSUY : ℝ := Fintype.card ((S × U) × Y)
  let Clip : ℝ := 2 * infoLipConst P_SU + 4 * cSUY * infoLipConst P_YU + 1
  have hClip_pos : 0 < Clip := by
    have := infoLipConst_nonneg P_SU
    have := infoLipConst_nonneg P_YU
    have : (0 : ℝ) ≤ cSUY := Nat.cast_nonneg _; dsimp only [Clip]; nlinarith
  let δ₀ : ℝ := (Δ / 6) / Clip
  have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) hClip_pos
  let δ₂ : ℝ := cSUY * (4 * δ₀)
  have hlip_SU : 2 * δ₀ * infoLipConst P_SU ≤ Δ / 6 := by
    dsimp only [δ₀]
    rw [show 2 * ((Δ / 6) / Clip) * infoLipConst P_SU = (Δ / 6) * ((2 * infoLipConst P_SU) / Clip) by ring]
    refine mul_le_of_le_one_right (by linarith) ((div_le_one hClip_pos).mpr ?_)
    have := infoLipConst_nonneg P_YU
    have : (0 : ℝ) ≤ cSUY := Nat.cast_nonneg _; dsimp only [Clip]; nlinarith
  have hlip_YU : δ₂ * infoLipConst P_YU ≤ Δ / 6 := by
    dsimp only [δ₂, δ₀]; rw [show cSUY * (4 * ((Δ / 6) / Clip)) * infoLipConst P_YU =
      (Δ / 6) * ((4 * cSUY * infoLipConst P_YU) / Clip) by ring]
    refine mul_le_of_le_one_right (by linarith) ((div_le_one hClip_pos).mpr ?_)
    have := infoLipConst_nonneg P_SU; dsimp only [Clip]; linarith
  let K_tot : ℝ := (Fintype.card S : ℝ) / δ₀ ^ 2 + 12 / (Δ * Real.log 2) + cSUY / (4 * δ₀ ^ 2) + 8 / (Δ * Real.log 2)
  let n : ℕ := max 1 (max (Nat.ceil (2 * (Fintype.card (S × U) : ℝ) / δ₀ ^ 2)) (Nat.ceil (K_tot / ε)))
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_cov : 2 * (Fintype.card (S × U) : ℝ) / δ₀ ^ 2 ≤ (n : ℝ) := by
    calc 2 * (Fintype.card (S × U) : ℝ) / δ₀ ^ 2
        ≤ (Nat.ceil (2 * (Fintype.card (S × U) : ℝ) / δ₀ ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right 1 _))
  have hn_err : K_tot / (n : ℝ) ≤ ε := by
    have hK_nn : 0 ≤ K_tot := by dsimp only [K_tot, cSUY]; positivity
    have hceil : K_tot / ε ≤ (n : ℝ) := by
      calc K_tot / ε ≤ (Nat.ceil (K_tot / ε) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right 1 _))
    rw [div_le_iff₀ hn_pos]
    have := mul_le_mul_of_nonneg_left hceil hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at this
  let M : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)))
  let L : ℕ := max 1 (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3))))
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hM1 : 1 ≤ M := by omega
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hM_lo : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hR_ach : R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos zero_lt_two _) hM_lo
    rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
  have hM_hi : (M : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.one_le_rpow one_le_two (mul_nonneg hn_pos.le hR0)
    have hc : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)); linarith
    dsimp only [M]; push_cast; exact max_le (by linarith) hc
  have hL_lo : (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3)) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hL_hi : (L : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3)) := by
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3)) :=
      Real.one_le_rpow one_le_two (mul_nonneg hn_pos.le (by linarith))
    have hc : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3))) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3)) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3))); linarith
    dsimp only [L]; push_cast; exact max_le (by linarith) hc
  let binDist : FinDist (Fin L → (Fin n → U)) := finDistIID L (finDistIID n P_U)
  let cbDist : FinDist (Fin M → Fin L → (Fin n → U)) := finDistIID M binDist
  let rowSel : (Fin L → (Fin n → U)) → (Fin n → S) → Fin L := fun Cm s =>
    if h : ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) then
      Classical.choose h
    else ⟨0, hL1⟩
  let typDec : (Fin M → Fin L → (Fin n → U)) → (Fin n → Y) → Fin M := fun C y =>
    if h : ∃ m : Fin M, ∃ l : Fin L, IsTypical δ₂ P_YU (fun i => (y i, C m l i)) then
      Classical.choose h
    else ⟨0, hM1⟩
  let errX : (Fin M → Fin L → (Fin n → U)) → Fin M → (Fin n → S) → (Fin n → X) → ℝ := fun C m s x =>
      ∑ y : Fin n → Y, if typDec C y ≠ m then ∏ i : Fin n, (ch.channel (x i, s i)).prob (y i) else 0
  let bestEnc : (Fin M → Fin L → (Fin n → U)) → Fin M → (Fin n → S) → (Fin n → X) := fun C m s =>
      Classical.choose (Finset.exists_min_image Finset.univ (errX C m s) Finset.univ_nonempty)
  let codeOf : (Fin M → Fin L → (Fin n → U)) → NonCausalBlockCode S X Y M n := fun C => ⟨bestEnc C, typDec C⟩
  have herrX_le_one : ∀ C m s x, errX C m s x ≤ 1 := by
    intro C m s x
    calc errX C m s x
        ≤ ∑ y : Fin n → Y, ∏ i : Fin n, (ch.channel (x i, s i)).prob (y i) := Finset.sum_le_sum fun y _ => by
            split_ifs
            · exact le_rfl
            · exact Finset.prod_nonneg fun i _ => (ch.channel _).nonneg _
      _ = 1 := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (ch.channel _).sum_one
  have herrX_best_le_cond : ∀ C m s (u : Fin n → U), (∀ i : Fin n, 0 < P_SU.prob (s i, u i)) →
      errX C m s (bestEnc C m s) ≤ ∑ y : Fin n → Y,
          if typDec C y ≠ m then (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y
          else 0 := by
    intro C m s u hpos
    let QX : FinDist (Fin n → X) := finDistPi fun i => condDistRight P_SUX (s i, u i)
    have hmin : ∀ x : Fin n → X, errX C m s (bestEnc C m s) ≤ errX C m s x := fun x => (Classical.choose_spec
        (Finset.exists_min_image Finset.univ (errX C m s) Finset.univ_nonempty)).2
        x (Finset.mem_univ x)
    calc errX C m s (bestEnc C m s)
        = (∑ x : Fin n → X, QX.prob x) * errX C m s (bestEnc C m s) := by rw [QX.sum_one, one_mul]
      _ = ∑ x : Fin n → X, QX.prob x * errX C m s (bestEnc C m s) := Finset.sum_mul _ _ _
      _ ≤ ∑ x : Fin n → X, QX.prob x * errX C m s x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmin x) (QX.nonneg x)
      _ = ∑ y : Fin n → Y, if typDec C y ≠ m then (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y
            else 0 := by
          dsimp only [errX, QX]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hdec : typDec C y = m
          · simp [hdec]
          · simp only [ne_eq, hdec, not_false_eq_true, ↓reduceIte, finDistPi_prob]; simp_rw [← Finset.prod_mul_distrib]
            rw [(Fintype.prod_sum (fun (i : Fin n) (x₀ : X) =>
              (condDistRight P_SUX (s i, u i)).prob x₀ * (ch.channel (x₀, s i)).prob (y i))).symm]
            exact Finset.prod_congr rfl fun i _ => hchan_cons (s i) (u i) (y i) (hpos i)
  have hblock_eq : ∀ C, blockErrorProb hM1 ch (codeOf C) = (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ s : Fin n → S,
        (finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s) := by
    intro C; unfold blockErrorProb errorProb; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [blockJoint, codeOf, errX, finDistIID, finDistPi_prob]; rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hdec : typDec C y ≠ m
    · have hne : m ≠ typDec C y := Ne.symm hdec; simp [hdec, hne]
    · push Not at hdec; simp [hdec]
  have hper_typ_s : ∀ (m : Fin M) (s : Fin n → S), IsTypical δ₀ ch.stateDist s →
      (∑ C, cbDist.prob C * errX C m s (bestEnc C m s)) ≤ 12 / (Δ * Real.log 2) / (n : ℝ) +
        cSUY / (4 * δ₀ ^ 2) / (n : ℝ) +
        8 / (Δ * Real.log 2) / (n : ℝ) := by
    intro m s hs_typ
    have hpack_y : ∀ y : Fin n → Y, (∑ u' : Fin n → U,
          if IsTypical δ₂ P_YU (fun i => (y i, u' i)) then (finDistIID n P_U).prob u' else 0) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6)) := by
      intro y
      calc (∑ u' : Fin n → U,
              if IsTypical δ₂ P_YU (fun i => (y i, u' i)) then (finDistIID n P_U).prob u' else 0)
          ≤ ∑ u' : Fin n → U, (2 : ℝ) ^ (-(n : ℝ) * (I_YU - δ₂ * infoLipConst P_YU)) *
                (finDistPi fun i => condDistRight P_YU (y i)).prob u' := by
            refine Finset.sum_le_sum fun u' _ => ?_
            by_cases hty : IsTypical δ₂ P_YU (fun i => (y i, u' i))
            · simp only [hty, ↓reduceIte]
              have hhi := (typical_joint_iid_ratio_bounds hn1 P_YU hty).2; rwa [hPYU_snd] at hhi
            · simp only [hty, ↓reduceIte]; exact mul_nonneg (Real.rpow_nonneg zero_le_two _) ((finDistPi _).nonneg u')
        _ = (2 : ℝ) ^ (-(n : ℝ) * (I_YU - δ₂ * infoLipConst P_YU)) := by
            rw [← Finset.mul_sum, (finDistPi _).sum_one, mul_one]
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6)) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            nlinarith [hlip_YU, hn_pos]
    let pcov : ℝ := ∑ u : Fin n → U,
      if IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) then (finDistIID n P_U).prob u else 0
    have hcov_fail : (∑ Cm : Fin L → (Fin n → U),
          if ¬ ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) then
            binDist.prob Cm else 0) ≤
        12 / (Δ * Real.log 2) / (n : ℝ) := by
      have heq_pow : (∑ Cm : Fin L → (Fin n → U),
            if ¬ ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) then
              binDist.prob Cm else 0) = (1 - pcov) ^ L := by
        have hfw := finDistIID_forall_prob (L := L) (finDistIID n P_U)
          (fun u : Fin n → U => ¬ IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)))
        refine (Finset.sum_congr rfl fun Cm _ => ?_).trans (hfw.trans ?_)
        · by_cases hex : ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i))
          · rcases hex with ⟨l₀, hl₀⟩
            have hall : ¬ ∀ l : Fin L, ¬ IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) := fun h => h l₀ hl₀
            have hex' : ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) := ⟨l₀, hl₀⟩; simp [hex', hall]
          · have hall : ∀ l : Fin L, ¬ IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) := fun l hl => hex ⟨l, hl⟩
            simp [hall, binDist]
        · congr 1; dsimp only [pcov]; rw [← (finDistIID n P_U).sum_one, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h : IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) <;> simp [h]
      have hpcov_le1 : pcov ≤ 1 := by
        calc pcov ≤ ∑ u : Fin n → U, (finDistIID n P_U).prob u :=
              Finset.sum_le_sum fun u _ => by
                split_ifs; exact le_rfl; exact (finDistIID n P_U).nonneg u
          _ = 1 := (finDistIID n P_U).sum_one
      have hs_typ' : IsTypical δ₀ (finDistMap P_SU Prod.fst) s := by rwa [hPSU_fst]
      have hcond_cov := cond_typical_prob_le hn1 hδ₀_pos P_SU hs_typ'
      have hcond_ge : (1 : ℝ) / 2 ≤ ∑ u : Fin n → U, if IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) then
              (finDistPi fun i => condDistRight P_SU (s i)).prob u else 0 := by
        have hhalf : (Fintype.card (S × U) : ℝ) / ((n : ℝ) * δ₀ ^ 2) ≤ 1 / 2 := by
          rw [div_le_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ₀_pos))]
          have h1 := (div_le_iff₀ (sq_pos_of_pos hδ₀_pos)).mp hn_cov; linarith
        have hsum1 : (∑ u : Fin n → U, if IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) then
                (finDistPi fun i => condDistRight P_SU (s i)).prob u else 0) +
            (∑ u : Fin n → U, if ¬ IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) then
                (finDistPi fun i => condDistRight P_SU (s i)).prob u else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ u : Fin n → U, (if IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) then
                (finDistPi fun i => condDistRight P_SU (s i)).prob u else 0) +
              (if ¬ IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) then
                (finDistPi fun i => condDistRight P_SU (s i)).prob u else 0) =
              (finDistPi fun i => condDistRight P_SU (s i)).prob u := by
            intro u; by_cases h : IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) <;> simp [h]
          simp_rw [hpt]; exact (finDistPi _).sum_one
        linarith
      have hpcov_lo : (1 / 2) * (2 : ℝ) ^ (-(n : ℝ) * (I_SU + Δ / 6)) ≤ pcov := by
        calc (1 / 2) * (2 : ℝ) ^ (-(n : ℝ) * (I_SU + Δ / 6))
            ≤ (1 / 2) * (2 : ℝ) ^ (-(n : ℝ) * (I_SU + 2 * δ₀ * infoLipConst P_SU)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
                (by norm_num)
              nlinarith [hlip_SU, hn_pos]
          _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (I_SU + 2 * δ₀ * infoLipConst P_SU)) *
                (∑ u : Fin n → U, if IsTypical (2 * δ₀) P_SU (fun i => (s i, u i)) then
                    (finDistPi fun i => condDistRight P_SU (s i)).prob u else 0) := by
              rw [mul_comm (1 / 2 : ℝ)]; exact mul_le_mul_of_nonneg_left hcond_ge (Real.rpow_nonneg zero_le_two _)
          _ ≤ pcov := by
              dsimp only [pcov]; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases h : IsTypical (2 * δ₀) P_SU (fun i => (s i, u i))
              · simp only [h, ↓reduceIte]
                have hlo := (typical_joint_iid_ratio_bounds hn1 P_SU h).1; rwa [hPSU_snd] at hlo
              · simp [h]
      have ht_pos : 0 < (n : ℝ) * (Δ / 12) * Real.log 2 := mul_pos (mul_pos hn_pos (by linarith)) hlog2
      have ht_le_Lp : (n : ℝ) * (Δ / 12) * Real.log 2 ≤ (L : ℝ) * pcov := by
        have h1 : (n : ℝ) * (Δ / 6) * Real.log 2 ≤ (2 : ℝ) ^ ((n : ℝ) * (Δ / 6)) := mul_log_two_le_two_rpow
        have h2 : (1 / 2) * (2 : ℝ) ^ ((n : ℝ) * (Δ / 6)) ≤ (L : ℝ) * pcov := by
          calc (1 / 2) * (2 : ℝ) ^ ((n : ℝ) * (Δ / 6))
              = (1 / 2) * ((2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (I_SU + Δ / 6))) := by
                rw [← Real.rpow_add zero_lt_two]; ring_nf
            _ = (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3)) * ((1 / 2) * (2 : ℝ) ^ (-(n : ℝ) * (I_SU + Δ / 6))) := by ring
            _ ≤ (L : ℝ) * pcov :=
                mul_le_mul hL_lo hpcov_lo
                  (mul_nonneg (by norm_num) (Real.rpow_nonneg zero_le_two _))
                  (Nat.cast_nonneg L)
        linarith
      rw [heq_pow]
      have hinv := one_sub_pow_le_inv hpcov_le1 ht_pos ht_le_Lp
      have hrw : 1 / ((n : ℝ) * (Δ / 12) * Real.log 2) = 12 / (Δ * Real.log 2) / (n : ℝ) := by
        field_simp [hn_pos.ne', hΔ.ne', hlog2.ne']
      rwa [hrw] at hinv
    rw [← Equiv.sum_comp (piSplitAt m (Fin L → (Fin n → U))).symm, Fintype.sum_prod_type]
    let Wrest : ({j : Fin M // j ≠ m} → (Fin L → (Fin n → U))) → ℝ :=
      fun Crest => ∏ j : {j : Fin M // j ≠ m}, binDist.prob (Crest j)
    have hWrest_sum : ∑ Crest, Wrest Crest = 1 := by
      dsimp only [Wrest]; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => binDist.sum_one
    have hWrest_nn : ∀ Crest, 0 ≤ Wrest Crest := fun Crest => Finset.prod_nonneg fun j _ => binDist.nonneg (Crest j)
    have hcb_split : ∀ Cm Crest, cbDist.prob ((piSplitAt m (Fin L → (Fin n → U))).symm (Cm, Crest)) =
        binDist.prob Cm * Wrest Crest := by
      intro Cm Crest; dsimp only [cbDist, finDistIID, finDistPi_prob, Wrest]
      exact prod_piSplitAt_symm m binDist.prob Cm Crest
    simp_rw [hcb_split]
    have hCm_bound : ∀ Cm : Fin L → (Fin n → U), (∑ Crest, binDist.prob Cm * Wrest Crest *
          errX ((piSplitAt m _).symm (Cm, Crest)) m s
            (bestEnc ((piSplitAt m _).symm (Cm, Crest)) m s)) ≤
        (if ¬ ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) then binDist.prob Cm else 0) +
        binDist.prob Cm * (cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ)) := by
      intro Cm
      by_cases hcov : ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i))
      · simp only [hcov, not_true_eq_false, ↓reduceIte, zero_add]
        let lStar : Fin L := rowSel Cm s
        have hlStar : IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm lStar i)) := by
          dsimp only [lStar, rowSel]; simp only [hcov, ↓reduceDIte]; exact Classical.choose_spec hcov
        let u : Fin n → U := Cm lStar
        have hu_typ : IsTypical (2 * δ₀) (finDistMap P_SUY Prod.fst) (fun i => (s i, u i)) := by rwa [hPSUY_fst]
        have hstep1 : (∑ Crest, binDist.prob Cm * Wrest Crest * errX ((piSplitAt m _).symm (Cm, Crest)) m s
                (bestEnc ((piSplitAt m _).symm (Cm, Crest)) m s)) ≤
            binDist.prob Cm * ∑ y : Fin n → Y, (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y *
                ∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then Wrest Crest else 0 := by
          calc (∑ Crest, binDist.prob Cm * Wrest Crest *
                  errX ((piSplitAt m _).symm (Cm, Crest)) m s
                    (bestEnc ((piSplitAt m _).symm (Cm, Crest)) m s))
              ≤ ∑ Crest, binDist.prob Cm * (Wrest Crest * ∑ y : Fin n → Y,
                    if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then
                      (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y else 0) := by
                refine Finset.sum_le_sum fun Crest _ => ?_
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (herrX_best_le_cond _ m s u hlStar.1) (hWrest_nn Crest))
                  (binDist.nonneg Cm)
            _ = binDist.prob Cm * ∑ y : Fin n → Y, (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y *
                    ∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then
                      Wrest Crest else 0 := by
                rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun Crest _ => by split_ifs <;> ring
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (binDist.nonneg Cm))
        have hy_split : ∀ y : Fin n → Y, (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y *
              (∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then Wrest Crest else 0) ≤
            (if ¬ IsTypical (4 * δ₀) P_SUY (fun i => ((s i, u i), y i)) then
              (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y else 0) +
            (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y *
              ((M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6))) := by
          intro y
          by_cases hty : IsTypical (4 * δ₀) P_SUY (fun i => ((s i, u i), y i))
          · simp only [hty, not_true_eq_false, ↓reduceIte, zero_add]
            refine mul_le_mul_of_nonneg_left ?_ ((finDistPi _).nonneg y)
            have hYU_typ : IsTypical δ₂ P_YU (fun i => (y i, Cm lStar i)) := by
              have hm := isTypical_map (by positivity : 0 ≤ 4 * δ₀) hty (fun t => (t.2, t.1.2))
              rwa [hPSUY_to_PYU] at hm
            have himp : ∀ Crest, typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m →
                ∃ j : {j : Fin M // j ≠ m}, ∃ l' : Fin L, IsTypical δ₂ P_YU (fun i => (y i, Crest j l' i)) := by
              intro Crest hne
              let Cfull := (piSplitAt m (Fin L → (Fin n → U))).symm (Cm, Crest)
              have hex_any : ∃ m₀ : Fin M, ∃ l₀ : Fin L, IsTypical δ₂ P_YU (fun i => (y i, Cfull m₀ l₀ i)) := by
                refine ⟨m, lStar, ?_⟩
                have hCm : Cfull m = Cm := by simp [Cfull, piSplitAt]
                rwa [hCm]
              have hchoose : ∃ l₀ : Fin L, IsTypical δ₂ P_YU (fun i => (y i, Cfull (typDec Cfull y) l₀ i)) := by
                have htd : typDec Cfull y = Classical.choose hex_any := by
                  dsimp only [typDec]; exact dite_eq_left_of_eq_true (eq_true hex_any)
                rw [htd]; exact Classical.choose_spec hex_any
              rcases hchoose with ⟨l₀, hl₀⟩
              refine ⟨⟨typDec Cfull y, hne⟩, l₀, ?_⟩
              have hCr : Cfull (typDec Cfull y) = Crest ⟨typDec Cfull y, hne⟩ := by
                dsimp only [Cfull, piSplitAt]; exact dite_eq_right_of_eq_false (eq_false hne)
              rwa [← hCr]
            calc (∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then
                    Wrest Crest else 0)
                ≤ ∑ Crest, if ∃ j : {j : Fin M // j ≠ m}, ∃ l' : Fin L,
                    IsTypical δ₂ P_YU (fun i => (y i, Crest j l' i)) then
                    Wrest Crest else 0 := by
                  refine Finset.sum_le_sum fun Crest _ => ?_
                  by_cases h1 : typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m
                  · simp [h1, himp Crest h1]
                  · simp only [h1, ↓reduceIte]
                    split_ifs; exact hWrest_nn Crest; exact le_rfl
              _ ≤ (M : ℝ) * (L : ℝ) * (∑ u' : Fin n → U, if IsTypical δ₂ P_YU (fun i => (y i, u' i)) then
                        (finDistIID n P_U).prob u' else 0) :=
                  finDistIID_other_bins_union_le m (finDistIID n P_U)
                    (fun u' : Fin n → U => IsTypical δ₂ P_YU (fun i => (y i, u' i)))
              _ ≤ (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6)) :=
                  mul_le_mul_of_nonneg_left (hpack_y y)
                    (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg L))
          · simp only [hty, not_false_eq_true, ↓reduceIte]
            have hle1 : (∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then Wrest Crest else 0) ≤ 1 := by
              calc (∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then
                      Wrest Crest else 0)
                  ≤ ∑ Crest, Wrest Crest := Finset.sum_le_sum fun Crest _ => by
                      split_ifs; exact le_rfl; exact hWrest_nn Crest
                _ = 1 := hWrest_sum
            have hpack_nn : 0 ≤ (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y *
                ((M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6))) :=
              mul_nonneg ((finDistPi _).nonneg y)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg L)) (Real.rpow_nonneg zero_le_two _))
            calc (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y *
                    (∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then Wrest Crest else 0)
                ≤ (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y * 1 :=
                  mul_le_mul_of_nonneg_left hle1 ((finDistPi _).nonneg y)
              _ ≤ _ := by linarith
        calc (∑ y : Fin n → Y,
                (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y *
                  ∑ Crest, if typDec ((piSplitAt m _).symm (Cm, Crest)) y ≠ m then
                    Wrest Crest else 0)
            ≤ (∑ y : Fin n → Y, if ¬ IsTypical (4 * δ₀) P_SUY (fun i => ((s i, u i), y i)) then
                  (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y else 0) +
              (∑ y : Fin n → Y, (finDistPi fun i => condDistRight P_SUY (s i, u i)).prob y) *
                ((M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6))) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun y _ => hy_split y
          _ ≤ cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ) := by
              rw [(finDistPi _).sum_one, one_mul]
              refine add_le_add ?_ ?_
              · have hc := cond_typical_prob_le hn1 (by positivity : 0 < 2 * δ₀) P_SUY hu_typ
                rw [show 2 * (2 * δ₀) = 4 * δ₀ by ring] at hc
                refine hc.trans (le_of_eq ?_)
                dsimp only [cSUY]; field_simp [hn_pos.ne', hδ₀_pos.ne']; norm_num
              · -- Bound M * L * 2^{-n(I_YU - Δ/6)} ≤ 4 * 2^{-n Δ / 2} ≤ (8 / (Δ ln 2)) / n
                have hML : (M : ℝ) * (L : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R + I_SU + Δ / 3)) := by
                  calc (M : ℝ) * (L : ℝ)
                      ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R)) * (2 * (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3))) :=
                        mul_le_mul hM_hi hL_hi (Nat.cast_nonneg L) (by positivity)
                    _ = 4 * ((2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ ((n : ℝ) * (I_SU + Δ / 3))) := by ring
                    _ = 4 * (2 : ℝ) ^ ((n : ℝ) * (R + I_SU + Δ / 3)) := by rw [← Real.rpow_add zero_lt_two]; ring_nf
                have hexp_pack : (2 : ℝ) ^ ((n : ℝ) * (R + I_SU + Δ / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6)) =
                    (2 : ℝ) ^ (-((n : ℝ) * (Δ / 2))) := by
                  rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp only [Δ]; rw [hgp_eq]; ring
                calc (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6))
                    ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R + I_SU + Δ / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (I_YU - Δ / 6)) :=
                      mul_le_mul_of_nonneg_right hML (Real.rpow_nonneg zero_le_two _)
                  _ = 4 * (2 : ℝ) ^ (-((n : ℝ) * (Δ / 2))) := by rw [mul_assoc, hexp_pack]
                  _ ≤ 4 * (1 / (((n : ℝ) * (Δ / 2)) * Real.log 2)) :=
                      mul_le_mul_of_nonneg_left
                        (two_rpow_neg_le_inv (mul_pos hn_pos (by linarith))) (by norm_num)
                  _ = 8 / (Δ * Real.log 2) / (n : ℝ) := by field_simp [hn_pos.ne', hΔ.ne', hlog2.ne']; norm_num
      · simp only [hcov, not_false_eq_true, ↓reduceIte]
        have h1 : (∑ Crest, binDist.prob Cm * Wrest Crest * errX ((piSplitAt m _).symm (Cm, Crest)) m s
              (bestEnc ((piSplitAt m _).symm (Cm, Crest)) m s)) ≤ binDist.prob Cm := by
          calc (∑ Crest, binDist.prob Cm * Wrest Crest *
                  errX ((piSplitAt m _).symm (Cm, Crest)) m s
                    (bestEnc ((piSplitAt m _).symm (Cm, Crest)) m s))
              ≤ ∑ Crest, binDist.prob Cm * Wrest Crest * 1 := Finset.sum_le_sum fun Crest _ =>
                  mul_le_mul_of_nonneg_left (herrX_le_one _ m s _)
                    (mul_nonneg (binDist.nonneg Cm) (hWrest_nn Crest))
            _ = binDist.prob Cm := by simp_rw [mul_one, ← Finset.mul_sum, hWrest_sum, mul_one]
        have hnn : 0 ≤ binDist.prob Cm * (cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ)) := by
          refine mul_nonneg (binDist.nonneg Cm) ?_
          dsimp only [cSUY]; positivity
        linarith
    calc (∑ Cm, ∑ Crest, binDist.prob Cm * Wrest Crest *
            errX ((piSplitAt m _).symm (Cm, Crest)) m s
              (bestEnc ((piSplitAt m _).symm (Cm, Crest)) m s))
        ≤ (∑ Cm, if ¬ ∃ l : Fin L, IsTypical (2 * δ₀) P_SU (fun i => (s i, Cm l i)) then binDist.prob Cm else 0) +
          (∑ Cm, binDist.prob Cm) * (cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun Cm _ => hCm_bound Cm
      _ ≤ 12 / (Δ * Real.log 2) / (n : ℝ) + (cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ)) := by
          rw [binDist.sum_one, one_mul]; exact add_le_add hcov_fail le_rfl
      _ = _ := by ring
  have hexp_err : (∑ C, cbDist.prob C * blockErrorProb hM1 ch (codeOf C)) ≤ ε := by
    simp_rw [hblock_eq, ← mul_assoc, mul_comm (cbDist.prob _) (M : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hper_m : ∀ m : Fin M, (∑ C, cbDist.prob C * ∑ s : Fin n → S,
          (finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s)) ≤
        K_tot / (n : ℝ) := by
      intro m; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hs_split : ∀ s : Fin n → S, (∑ C, cbDist.prob C * ((finDistIID n ch.stateDist).prob s *
            errX C m s (bestEnc C m s))) ≤
          (if ¬ IsTypical δ₀ ch.stateDist s then (finDistIID n ch.stateDist).prob s else 0) +
          (finDistIID n ch.stateDist).prob s * (12 / (Δ * Real.log 2) / (n : ℝ) + cSUY / (4 * δ₀ ^ 2) / (n : ℝ) +
              8 / (Δ * Real.log 2) / (n : ℝ)) := by
        intro s
        have hrw : (∑ C, cbDist.prob C * ((finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s))) =
            (finDistIID n ch.stateDist).prob s * (∑ C, cbDist.prob C * errX C m s (bestEnc C m s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun C _ => by ring
        rw [hrw]
        by_cases hst : IsTypical δ₀ ch.stateDist s
        · simp only [hst, not_true_eq_false, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left (hper_typ_s m s hst) ((finDistIID n ch.stateDist).nonneg s)
        · simp only [hst, not_false_eq_true, ↓reduceIte]
          have hle1 : (∑ C, cbDist.prob C * errX C m s (bestEnc C m s)) ≤ 1 := by
            calc (∑ C, cbDist.prob C * errX C m s (bestEnc C m s))
                ≤ ∑ C, cbDist.prob C * 1 := Finset.sum_le_sum fun C _ =>
                    mul_le_mul_of_nonneg_left (herrX_le_one C m s _) (cbDist.nonneg C)
              _ = 1 := by simp [cbDist.sum_one]
          have hnn : 0 ≤ (finDistIID n ch.stateDist).prob s *
              (12 / (Δ * Real.log 2) / (n : ℝ) + cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ)) := by
            refine mul_nonneg ((finDistIID n ch.stateDist).nonneg s) ?_
            dsimp only [cSUY]; positivity
          calc (finDistIID n ch.stateDist).prob s *
                  (∑ C, cbDist.prob C * errX C m s (bestEnc C m s))
              ≤ (finDistIID n ch.stateDist).prob s * 1 :=
                mul_le_mul_of_nonneg_left hle1 ((finDistIID n ch.stateDist).nonneg s)
            _ ≤ _ := by linarith
      calc (∑ s : Fin n → S, ∑ C, cbDist.prob C *
              ((finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s)))
          ≤ (∑ s : Fin n → S, if ¬ IsTypical δ₀ ch.stateDist s then (finDistIID n ch.stateDist).prob s else 0) +
            (∑ s : Fin n → S, (finDistIID n ch.stateDist).prob s) *
              (12 / (Δ * Real.log 2) / (n : ℝ) + cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun s _ => hs_split s
        _ ≤ (Fintype.card S : ℝ) / ((n : ℝ) * δ₀ ^ 2) +
              (12 / (Δ * Real.log 2) / (n : ℝ) + cSUY / (4 * δ₀ ^ 2) / (n : ℝ) + 8 / (Δ * Real.log 2) / (n : ℝ)) := by
            rw [(finDistIID n ch.stateDist).sum_one, one_mul]
            exact add_le_add (iid_typical_prob_le hn1 hδ₀_pos ch.stateDist) le_rfl
        _ = K_tot / (n : ℝ) := by dsimp only [K_tot]; field_simp [hn_pos.ne', hδ₀_pos.ne']; ring
    have hsum_m : (∑ C, cbDist.prob C * ∑ m : Fin M, ∑ s : Fin n → S,
          (finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s)) ≤
        (M : ℝ) * (K_tot / (n : ℝ)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc (∑ m : Fin M, ∑ C, ∑ s : Fin n → S,
              cbDist.prob C * ((finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s)))
          = ∑ m : Fin M, ∑ C, cbDist.prob C * ∑ s : Fin n → S,
              (finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun C _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ _m : Fin M, K_tot / (n : ℝ) := Finset.sum_le_sum fun m _ => hper_m m
        _ = (M : ℝ) * (K_tot / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (M : ℝ)⁻¹ * (∑ C, cbDist.prob C * ∑ m : Fin M, ∑ s : Fin n → S,
            (finDistIID n ch.stateDist).prob s * errX C m s (bestEnc C m s))
        ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (K_tot / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_m (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ = K_tot / (n : ℝ) := inv_mul_cancel_left₀ hM0 _
      _ ≤ ε := hn_err
  have hcb_ne : (Finset.univ : Finset (Fin M → Fin L → (Fin n → U))).Nonempty := Finset.univ_nonempty
  rcases Finset.exists_min_image Finset.univ
    (fun C => blockErrorProb hM1 ch (codeOf C)) hcb_ne with ⟨CStar, _, hCStar_min⟩
  have hCStar_le : blockErrorProb hM1 ch (codeOf CStar) ≤ ε := by
    calc blockErrorProb hM1 ch (codeOf CStar)
        = (∑ C, cbDist.prob C) * blockErrorProb hM1 ch (codeOf CStar) := by rw [cbDist.sum_one, one_mul]
      _ = ∑ C, cbDist.prob C * blockErrorProb hM1 ch (codeOf CStar) := Finset.sum_mul _ _ _
      _ ≤ ∑ C, cbDist.prob C * blockErrorProb hM1 ch (codeOf C) :=
          Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (hCStar_min C (Finset.mem_univ C)) (cbDist.nonneg C)
      _ ≤ ε := hexp_err
  exact ⟨n, M, hM2, codeOf CStar, hn1, hR_ach, hCStar_le⟩
end GelfandPinskerBinningAchievability
/-! ## Section 6: Shannon '58 Causal Separation, Stuck-At Memory, and Cover–Chiang '02 Duality -/
section ShannonCausalStuckAtAndDuality
-- Local decidable equality on Shannon strategy functions `S → X`.
local instance decEqStrategyFun {S X : Type*} [Fintype S] [DecidableEq X] :
    DecidableEq (S → X) := Fintype.decidablePiFintype
/-- Embeds a Shannon (1958) causal strategy distribution `T : FinDist (S → X)` as a single-letter Gel'fand–Pinsker
test channel with `U = S → X` independent of `S` and `X = U(S)`. -/
def shannonStrategyTC {S X : Type*} [Fintype S] [Fintype X] [DecidableEq S] [DecidableEq X]
    (T : FinDist (S → X)) : GPTestChannel S (S → X) X where
  auxKernel s := finDistMap T (fun f => (f, f s))
/-- Single-letter Shannon (1958) causal side-information achievable rate `I(T; Y)`. -/
noncomputable def shannonStrategyRate {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq X] [DecidableEq Y]
    (ch : StateDMC S X Y) (T : FinDist (S → X)) : ℝ :=
  rvMutualInfo (gpJoint ch (shannonStrategyTC T)) (fun ω => ω.2.1) (fun ω => ω.2.2.2)
/-- Every Shannon (1958) causal strategy rate equals `gpRate ch (shannonStrategyTC T)` because `T` is independent
of `S` (`I(T; S) = 0`), establishing `C_causal ≤ C_GP`. -/
theorem shannon_causal_eq_gpRate {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    [DecidableEq S] [DecidableEq X] [DecidableEq Y]
    (ch : StateDMC S X Y) (T : FinDist (S → X)) :
    shannonStrategyRate ch T = gpRate ch (shannonStrategyTC T) := by
  unfold shannonStrategyRate gpRate
  suffices h0 : rvMutualInfo (gpJoint ch (shannonStrategyTC T)) (fun ω => ω.2.1) (fun ω => ω.1) = 0 by
    linarith
  rw [rvMutualInfo_eq_zero_iff]
  have haux : ∀ (f : S → X) (s : S) (x : X), ((shannonStrategyTC T).auxKernel s).prob (f, x) =
      if x = f s then T.prob f else 0 := by
    intro f s x; change (finDistMap T (fun g => (g, g s))).prob (f, x) = if x = f s then T.prob f else 0
    rw [finDistMap_prob]
    by_cases hx : x = f s
    · rw [Finset.sum_eq_single f]
      · simp [hx]
      · intro g _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun g _ => ?_
      by_cases hg : g = f
      · subst hg; simp [Ne.symm hx]
      · simp [hg]
  have hjoint : ∀ (f : S → X) (s : S),
      (finDistMap (gpJoint ch (shannonStrategyTC T)) (fun ω => (ω.2.1, ω.1))).prob (f, s) =
      T.prob f * ch.stateDist.prob s := by
    intro f s; rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single f (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
    simp only [↓reduceIte, gpJoint, haux]; rw [Finset.sum_eq_single (f s)]
    · simp only [↓reduceIte, ← Finset.mul_sum, (ch.channel (f s, s)).sum_one, mul_one]; ring
    · intro x _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  intro f s
  have hmT : (finDistMap (gpJoint ch (shannonStrategyTC T)) (fun ω => ω.2.1)).prob f = T.prob f := by
    rw [show (fun ω : S × (S → X) × X × Y => ω.2.1) = Prod.fst ∘ (fun ω => (ω.2.1, ω.1)) from rfl,
      ← finDistMap_comp, finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single f]
    · simp only [↓reduceIte]; simp_rw [hjoint, ← Finset.mul_sum, ch.stateDist.sum_one, mul_one]
    · intro g _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmS : (finDistMap (gpJoint ch (shannonStrategyTC T)) (fun ω => ω.1)).prob s = ch.stateDist.prob s := by
    rw [show (fun ω : S × (S → X) × X × Y => ω.1) = Prod.snd ∘ (fun ω => (ω.2.1, ω.1)) from rfl,
      ← finDistMap_comp, finDistMap_prob, Fintype.sum_prod_type]
    have h1 : ∀ g : S → X, (∑ s' : S, if s' = s then
        (finDistMap (gpJoint ch (shannonStrategyTC T)) (fun ω => (ω.2.1, ω.1))).prob (g, s') else 0) =
        T.prob g * ch.stateDist.prob s := fun g => by simp [hjoint]
    simp_rw [h1, ← Finset.sum_mul, T.sum_one, one_mul]
  rw [hjoint, hmT, hmS]
/-- Deterministic output of the binary stuck-at defective memory cell (`s = 0` stuck-at-`false`, `s = 1`
stuck-at-`true`, `s = 2` clean cell outputting `x`). -/
def stuckAtOut (x : Bool) (s : Fin 3) : Bool := if s = 0 then false else if s = 1 then true else x
/-- Concrete 2-cell non-causal parity-masking encoder sending `1` bit with zero error across any single stuck-at
defect (`s 0 = 2 ∨ s 1 = 2`). -/
def stuckAt2CellEnc (m : Bool) (s : Fin 2 → Fin 3) : Fin 2 → Bool := fun i =>
  if s 0 = 2 then (if i = 0 then xor m (stuckAtOut false (s 1)) else false)
  else (if i = 1 then xor m (stuckAtOut false (s 0)) else false)
/-- **Kernel-Checked Zero-Error Separation (`witness_stuckAt_2cell_noncausal_vs_causal_decide`):** In `n = 2`
defective memory cells with at most `1` stuck-at cell (`s₀ = 2 ∨ s₁ = 2`), `stuckAt2CellEnc` + XOR decoding
recovers every message `m : Bool` with zero error, whereas **every** causal first-step encoder `f₀ : Bool → Fin 3 →
Bool` and decoder `dec : Bool × Bool → Bool` suffers a guaranteed decoding error on some single-defect pattern
regardless of `x₁`. -/
theorem witness_stuckAt_2cell_noncausal_vs_causal_decide : (∀ (m : Bool) (s₀ s₁ : Fin 3), (s₀ = 2 ∨ s₁ = 2) →
      let s : Fin 2 → Fin 3 := fun i => if i = 0 then s₀ else s₁
      xor (stuckAtOut (stuckAt2CellEnc m s 0) (s 0))
          (stuckAtOut (stuckAt2CellEnc m s 1) (s 1)) = m) ∧
    (∀ (dec : Bool × Bool → Bool) (f₀ : Bool → Fin 3 → Bool), ∃ (m : Bool) (s₀ s₁ : Fin 3), (s₀ = 2 ∨ s₁ = 2) ∧
        ∀ x₁ : Bool, dec (stuckAtOut (f₀ m s₀) s₀, stuckAtOut x₁ s₁) ≠ m) := by
  decide
/-- Heegard–El Gamal (1983) binary stuck-at defective memory channel with defect probability `p`: `P(S = 0) = p /
2`, `P(S = 1) = p / 2`, `P(S = 2) = 1 - p`. -/
noncomputable def stuckAtChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StateDMC (Fin 3) Bool Bool where
  stateDist :=
    { prob := fun s => if s = 0 then p / 2 else if s = 1 then p / 2 else 1 - p
      nonneg := fun s => by fin_cases s <;> simp <;> linarith
      sum_one := by rw [Fin.sum_univ_three]; simp }
  channel xs :=
    { prob := fun y => if y = stuckAtOut xs.1 xs.2 then 1 else 0
      nonneg := fun _ => by split_ifs <;> norm_num
      sum_one := by cases stuckAtOut xs.1 xs.2 <;> simp }
/-- Optimal Gel'fand–Pinsker test channel for `stuckAtChannel`: matches stuck state on `s ∈ {0, 1}` and transmits
uniform `Bool` on clean state `s = 2`. -/
noncomputable def stuckAtOptimalTC : GPTestChannel (Fin 3) Bool Bool where
  auxKernel s :=
    { prob := fun ux => if s = 0 then (if ux = (false, false) then 1 else 0)
        else if s = 1 then (if ux = (true, true) then 1 else 0)
        else (if ux.1 = ux.2 then (1 : ℝ) / 2 else 0)
      nonneg := fun ⟨u, x⟩ => by fin_cases s <;> cases u <;> cases x <;> norm_num
      sum_one := by fin_cases s <;> simp [Fintype.sum_prod_type] }
/-- **Heegard–El Gamal Non-Causal Converse (`stuckAt_gp_upper`):** For every finite auxiliary alphabet `U` and test
channel `tc : GPTestChannel (Fin 3) U Bool`, `gpRate (stuckAtChannel p hp0 hp1) tc ≤ 1 - p`. -/
theorem stuckAt_gp_upper {U : Type*} [Fintype U] [DecidableEq U]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (tc : GPTestChannel (Fin 3) U Bool) :
    gpRate (stuckAtChannel p hp0 hp1) tc ≤ 1 - p := by
  let ch := stuckAtChannel p hp0 hp1
  let P := gpJoint ch tc
  have hbound := gpRate_le_condEntropy_state ch tc
  refine (hbound.1.trans (hbound.2.1.trans hbound.2.2)).trans ?_
  let PYS := finDistMap P (fun ω => (ω.2.2.2, ω.1))
  let PS := finDistMap P (fun ω => ω.1)
  have hPS_eq : PS = ch.stateDist := by
    apply finDist_eq_of_prob_eq; funext s
    dsimp only [PS]; rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
    simp only [↓reduceIte, P, gpJoint]
    have hy : ∀ u x, (∑ y : Bool, ch.stateDist.prob s * (tc.auxKernel s).prob (u, x) *
        (ch.channel (x, s)).prob y) = ch.stateDist.prob s * (tc.auxKernel s).prob (u, x) :=
      fun u x => by rw [← Finset.mul_sum, (ch.channel (x, s)).sum_one, mul_one]
    simp_rw [hy, ← Finset.mul_sum]
    have hux : (∑ u : U, ∑ x : Bool, (tc.auxKernel s).prob (u, x)) = 1 := by
      rw [← Fintype.sum_prod_type]; exact (tc.auxKernel s).sum_one
    rw [hux, mul_one]
  have hPYS_0 : PYS.prob (false, 0) = p / 2 ∧ PYS.prob (true, 0) = 0 := by
    have hsum : PYS.prob (false, 0) + PYS.prob (true, 0) = PS.prob 0 := by
      dsimp only [PYS, PS]; simp only [finDistMap_prob, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by cases ω.2.2.2 <;> by_cases h : ω.1 = 0 <;> simp [h]
    have ht0 : PYS.prob (true, 0) = 0 := by
      dsimp only [PYS]; rw [finDistMap_prob]
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases h : (ω.2.2.2, ω.1) = (true, 0)
      · rcases Prod.mk.inj h with ⟨hy, hs⟩; simp [P, gpJoint, ch, stuckAtChannel, stuckAtOut, hy, hs]
      · simp [h]
    rw [hPS_eq] at hsum; simp only [ch, stuckAtChannel, ↓reduceIte] at hsum; exact ⟨by linarith, ht0⟩
  have hPYS_1 : PYS.prob (false, 1) = 0 ∧ PYS.prob (true, 1) = p / 2 := by
    have hsum : PYS.prob (false, 1) + PYS.prob (true, 1) = PS.prob 1 := by
      dsimp only [PYS, PS]; simp only [finDistMap_prob, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by cases ω.2.2.2 <;> by_cases h : ω.1 = 1 <;> simp [h]
    have hf1 : PYS.prob (false, 1) = 0 := by
      dsimp only [PYS]; rw [finDistMap_prob]
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases h : (ω.2.2.2, ω.1) = (false, 1)
      · rcases Prod.mk.inj h with ⟨hy, hs⟩
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        simp [P, gpJoint, ch, stuckAtChannel, stuckAtOut, hy, hs, h10]
      · simp [h]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    rw [hPS_eq] at hsum; simp only [ch, stuckAtChannel, h10, ↓reduceIte] at hsum
    exact ⟨hf1, by linarith⟩
  have hPYS_2 : PYS.prob (false, 2) + PYS.prob (true, 2) = 1 - p := by
    have hsum : PYS.prob (false, 2) + PYS.prob (true, 2) = PS.prob 2 := by
      dsimp only [PYS, PS]; simp only [finDistMap_prob, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by cases ω.2.2.2 <;> by_cases h : ω.1 = 2 <;> simp [h]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    rw [hPS_eq] at hsum; simp only [ch, stuckAtChannel, h20, h21, ↓reduceIte] at hsum; exact hsum
  change shannonEntropy PYS - shannonEntropy PS ≤ 1 - p; rw [hPS_eq]; unfold shannonEntropy
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp only [hPYS_0.1, hPYS_0.2, hPYS_1.1, hPYS_1.2, ch, stuckAtChannel, h10, h20, h21, ↓reduceIte]
  by_cases hp_one : 1 - p = 0
  · have hqF0 : PYS.prob (false, 2) = 0 := le_antisymm (by linarith [PYS.nonneg (true, 2)]) (PYS.nonneg _)
    have hqT0 : PYS.prob (true, 2) = 0 := le_antisymm (by linarith [PYS.nonneg (false, 2)]) (PYS.nonneg _)
    rw [hqF0, hqT0, hp_one]; norm_num
  · have hp_pos : 0 < 1 - p := lt_of_le_of_ne (sub_nonneg.mpr hp1) (Ne.symm hp_one)
    let r : ℝ := PYS.prob (true, 2) / (1 - p)
    have hr0 : 0 ≤ r := div_nonneg (PYS.nonneg _) hp_pos.le
    have hr1 : r ≤ 1 := (div_le_one hp_pos).mpr (by linarith [PYS.nonneg (false, 2)])
    have hqT : PYS.prob (true, 2) = (1 - p) * r := by dsimp [r]; rw [mul_div_cancel₀ _ hp_one]
    have hqF : PYS.prob (false, 2) = (1 - p) * (1 - r) := by linarith
    have hbe : -(((1 - p) * r) * Real.logb 2 ((1 - p) * r) + ((1 - p) * (1 - r)) * Real.logb 2 ((1 - p) * (1 - r))) +
        (1 - p) * Real.logb 2 (1 - p) = (1 - p) * binaryEntropy r := by
      unfold binaryEntropy
      have ht : ((1 - p) * r) * Real.logb 2 ((1 - p) * r) =
          (1 - p) * r * Real.logb 2 (1 - p) + (1 - p) * (r * Real.logb 2 r) := by
        by_cases hr : r = 0
        · simp [hr]
        · rw [Real.logb_mul hp_one hr]; ring
      have hf : ((1 - p) * (1 - r)) * Real.logb 2 ((1 - p) * (1 - r)) =
          (1 - p) * (1 - r) * Real.logb 2 (1 - p) + (1 - p) * ((1 - r) * Real.logb 2 (1 - r)) := by
        by_cases hr' : 1 - r = 0
        · simp [hr']
        · rw [Real.logb_mul hp_one hr']; ring
      rw [ht, hf]; ring
    have hle1 := mul_le_of_le_one_right hp_pos.le (binaryEntropy_le_one hr0 hr1); rw [hqT, hqF]; linarith
/-- **Heegard–El Gamal Non-Causal Achievability (`stuckAt_gp_achievable`):** `stuckAtOptimalTC` achieves `gpRate
(stuckAtChannel p hp0 hp1) stuckAtOptimalTC = 1 - p`. -/
theorem stuckAt_gp_achievable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gpRate (stuckAtChannel p hp0 hp1) stuckAtOptimalTC = 1 - p := by
  let ch := stuckAtChannel p hp0 hp1
  let P := gpJoint ch stuckAtOptimalTC
  have hlog_half : Real.logb 2 ((1 : ℝ) / 2) = -1 := by rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hPU : ∀ b : Bool, (finDistMap P (fun ω => ω.2.1)).prob b = 1 / 2 := fun b => by
    cases b <;>
      simp [P, ch, finDistMap_prob, Fintype.sum_prod_type, Fin.sum_univ_three,
        gpJoint, stuckAtChannel, stuckAtOptimalTC, stuckAtOut, h10, h20, h21] <;> ring
  have hPY : ∀ b : Bool, (finDistMap P (fun ω => ω.2.2.2)).prob b = 1 / 2 := fun b => by
    cases b <;>
      simp [P, ch, finDistMap_prob, Fintype.sum_prod_type, Fin.sum_univ_three,
        gpJoint, stuckAtChannel, stuckAtOptimalTC, stuckAtOut, h10, h20, h21] <;> ring
  have hPUY : ∀ b1 b2 : Bool, (finDistMap P (fun ω => (ω.2.1, ω.2.2.2))).prob (b1, b2) =
      if b1 = b2 then 1 / 2 else 0 := fun b1 b2 => by
    cases b1 <;> cases b2 <;>
      simp [P, ch, finDistMap_prob, Fintype.sum_prod_type, Fin.sum_univ_three,
        gpJoint, stuckAtChannel, stuckAtOptimalTC, stuckAtOut, h10, h20, h21] <;> ring
  have hPS : ∀ s : Fin 3, (finDistMap P (fun ω => ω.1)).prob s = ch.stateDist.prob s := fun s => by
    fin_cases s <;>
      simp [P, ch, finDistMap_prob, Fintype.sum_prod_type,
        gpJoint, stuckAtChannel, stuckAtOptimalTC, stuckAtOut, h10, h20, h21]; ring
  have hPUS : (finDistMap P (fun ω => (ω.2.1, ω.1))).prob (false, 0) = p / 2 ∧
      (finDistMap P (fun ω => (ω.2.1, ω.1))).prob (true, 0) = 0 ∧
      (finDistMap P (fun ω => (ω.2.1, ω.1))).prob (false, 1) = 0 ∧
      (finDistMap P (fun ω => (ω.2.1, ω.1))).prob (true, 1) = p / 2 ∧
      (finDistMap P (fun ω => (ω.2.1, ω.1))).prob (false, 2) = (1 - p) / 2 ∧
      (finDistMap P (fun ω => (ω.2.1, ω.1))).prob (true, 2) = (1 - p) / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [P, ch, finDistMap_prob, Fintype.sum_prod_type,
        gpJoint, stuckAtChannel, stuckAtOptimalTC, stuckAtOut, h10, h20, h21]; try ring)
  change rvMutualInfo P (fun ω => ω.2.1) (fun ω => ω.2.2.2) - rvMutualInfo P (fun ω => ω.2.1) (fun ω => ω.1) = 1 - p
  unfold rvMutualInfo rvEntropy shannonEntropy
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    hPU, hPY, hPUY, hPS, hPUS.1, hPUS.2.1, hPUS.2.2.1, hPUS.2.2.2.1, hPUS.2.2.2.2.1,
    hPUS.2.2.2.2.2, ch, stuckAtChannel, h10, h20, h21, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte, hlog_half]
  by_cases hp_one : 1 - p = 0
  · rw [hp_one]; norm_num
  · have hdiv : (1 - p) / 2 = (1 - p) * ((1 : ℝ) / 2) := by ring
    rw [hdiv, Real.logb_mul hp_one (by norm_num), hlog_half]; ring
/-- Joint `(T, Y)` law and exact output-minus-noise identity for any Shannon strategy `T` on `stuckAtChannel`:
`shannonStrategyRate = H(Y) - binaryEntropy (p / 2)`. -/
private lemma stuckAt_causal_rate_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : FinDist (Fin 3 → Bool)) :
    (∀ (f : Fin 3 → Bool) (b : Bool), (finDistMap (gpJoint (stuckAtChannel p hp0 hp1) (shannonStrategyTC T))
        (fun ω => (ω.2.1, ω.2.2.2))).prob (f, b) =
        T.prob f * (if b = f 2 then 1 - p / 2 else p / 2)) ∧
    shannonStrategyRate (stuckAtChannel p hp0 hp1) T =
      rvEntropy (gpJoint (stuckAtChannel p hp0 hp1) (shannonStrategyTC T)) (fun ω => ω.2.2.2) -
        binaryEntropy (p / 2) := by
  let ch := stuckAtChannel p hp0 hp1
  let P := gpJoint ch (shannonStrategyTC T)
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hPT_Y : ∀ (f : Fin 3 → Bool) (b : Bool), (finDistMap P (fun ω => (ω.2.1, ω.2.2.2))).prob (f, b) =
        T.prob f * (if b = f 2 then 1 - p / 2 else p / 2) := by
    intro f b; rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hs : ∀ s : Fin 3, (∑ g : Fin 3 → Bool, ∑ x : Bool, ∑ y : Bool,
        if (g, y) = (f, b) then P.prob (s, g, x, y) else 0) =
        ch.stateDist.prob s * T.prob f * (if b = stuckAtOut (f s) s then 1 else 0) := fun s => by
      rw [Finset.sum_eq_single f (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      rw [Finset.sum_eq_single (f s)]
      · rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, P, gpJoint]
          change ch.stateDist.prob s * (finDistMap T (fun g => (g, g s))).prob (f, f s) *
            (ch.channel (f s, s)).prob b = _
          rw [finDistMap_prob, Finset.sum_eq_single f]
          · simp [ch, stuckAtChannel]
          · intro g _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hne
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [P, gpJoint]
        change (if (f, y) = (f, b) then ch.stateDist.prob s *
          (finDistMap T (fun g => (g, g s))).prob (f, x) * (ch.channel (x, s)).prob y else 0) = 0
        rw [finDistMap_prob]
        have hz : (∑ g : Fin 3 → Bool, if (g, g s) = (f, x) then T.prob g else 0) = 0 := by
          refine Finset.sum_eq_zero fun g _ => ?_
          by_cases hg : g = f
          · subst hg; simp [Ne.symm hne]
          · simp [hg]
        rw [hz]; simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hs]; rw [Fin.sum_univ_three]
    cases b <;> cases f 2 <;>
      simp [ch, stuckAtChannel, stuckAtOut, h10, h20, h21] <;> ring
  have hPT : ∀ f : Fin 3 → Bool, (finDistMap P (fun ω => ω.2.1)).prob f = T.prob f := fun f => by
    rw [show (fun ω : Fin 3 × (Fin 3 → Bool) × Bool × Bool => ω.2.1) = Prod.fst ∘ (fun ω => (ω.2.1, ω.2.2.2)) from rfl,
      ← finDistMap_comp, finDistMap_prob, Fintype.sum_prod_type, Finset.sum_eq_single f]
    · simp only [↓reduceIte, Fintype.sum_bool, hPT_Y]
      cases f 2 <;> simp <;> ring
    · intro g _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨hPT_Y, ?_⟩
  have hHY_given_T : rvEntropy P (fun ω => (ω.2.1, ω.2.2.2)) - rvEntropy P (fun ω => ω.2.1) =
      binaryEntropy (p / 2) := by
    unfold rvEntropy shannonEntropy; rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    have hper_f : ∀ f : Fin 3 → Bool, ((∑ b : Bool, -((finDistMap P (fun ω => (ω.2.1, ω.2.2.2))).prob (f, b) *
          Real.logb 2 ((finDistMap P (fun ω => (ω.2.1, ω.2.2.2))).prob (f, b)))) -
        -((finDistMap P (fun ω => ω.2.1)).prob f * Real.logb 2 ((finDistMap P (fun ω => ω.2.1)).prob f))) =
        T.prob f * binaryEntropy (p / 2) := by
      intro f; simp only [Fintype.sum_bool, hPT_Y, hPT]
      by_cases hf0 : T.prob f = 0
      · simp [hf0]
      · have hlog_prod : ∀ q : ℝ, -(T.prob f * q * Real.logb 2 (T.prob f * q)) =
            -(T.prob f * q * Real.logb 2 (T.prob f)) - T.prob f * (q * Real.logb 2 q) := fun q => by
          by_cases hq : q = 0
          · simp [hq]
          · rw [Real.logb_mul hf0 hq]; ring
        cases f 2 <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
          rw [hlog_prod, hlog_prod] <;> unfold binaryEntropy <;> ring
    simp_rw [hper_f, ← Finset.sum_mul, T.sum_one, one_mul]
  unfold shannonStrategyRate rvMutualInfo; change rvEntropy P _ + rvEntropy P _ - rvEntropy P _ = rvEntropy P _ - _
  linarith
/-- **Shannon '58 Causal Converse on Stuck-At Memory (`stuckAt_causal_upper`):** For every causal Shannon strategy
distribution `T : FinDist (Fin 3 → Bool)`, `shannonStrategyRate (stuckAtChannel p hp0 hp1) T ≤ 1 - binaryEntropy (p
/ 2)`. -/
theorem stuckAt_causal_upper {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : FinDist (Fin 3 → Bool)) :
    shannonStrategyRate (stuckAtChannel p hp0 hp1) T ≤ 1 - binaryEntropy (p / 2) := by
  rw [(stuckAt_causal_rate_eq hp0 hp1 T).2]
  have h := rvEntropy_le_logb_card
    (gpJoint (stuckAtChannel p hp0 hp1) (shannonStrategyTC T)) (fun ω => ω.2.2.2)
  rw [Fintype.card_bool, Nat.cast_two, Real.logb_self_eq_one one_lt_two] at h; linarith
/-- Optimal Shannon causal strategy `Unif({const false, const true})` achieving `1 - h₂(p / 2)`. -/
noncomputable def stuckAtOptimalCausalStrategy : FinDist (Fin 3 → Bool) where
  prob f := if f = (fun _ => false) then 1 / 2 else if f = (fun _ => true) then 1 / 2 else 0
  nonneg f := by split_ifs <;> norm_num
  sum_one := by
    have hne : (fun _ : Fin 3 => true) ≠ (fun _ : Fin 3 => false) := fun h => by
      have := congrFun h 0; simp at this
    rw [Finset.sum_eq_add (fun _ => false) (fun _ => true) hne.symm
      (fun f _ hf => by simp [hf.1, hf.2])
      (fun hm => absurd (Finset.mem_univ _) hm)
      (fun hm => absurd (Finset.mem_univ _) hm)]
    simp [hne]; norm_num
/-- **Shannon '58 Causal Achievability (`stuckAt_causal_achievable`):** `stuckAtOptimalCausalStrategy` achieves
`shannonStrategyRate = 1 - binaryEntropy (p / 2)`. -/
theorem stuckAt_causal_achievable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shannonStrategyRate (stuckAtChannel p hp0 hp1) stuckAtOptimalCausalStrategy = 1 - binaryEntropy (p / 2) := by
  have hrate := stuckAt_causal_rate_eq hp0 hp1 stuckAtOptimalCausalStrategy; rw [hrate.2]
  let P := gpJoint (stuckAtChannel p hp0 hp1) (shannonStrategyTC stuckAtOptimalCausalStrategy)
  have hne : (fun _ : Fin 3 => true) ≠ (fun _ : Fin 3 => false) := fun h => by
    have := congrFun h 0; simp at this
  have hPY : ∀ b : Bool, (finDistMap P (fun ω => ω.2.2.2)).prob b = 1 / 2 := fun b => by
    rw [show (fun ω : Fin 3 × (Fin 3 → Bool) × Bool × Bool => ω.2.2.2) =
        Prod.snd ∘ (fun ω => (ω.2.1, ω.2.2.2)) from rfl,
      ← finDistMap_comp, finDistMap_prob, Fintype.sum_prod_type]
    have h1 : ∀ f : Fin 3 → Bool, (∑ b' : Bool, if b' = b then
        (finDistMap P (fun ω => (ω.2.1, ω.2.2.2))).prob (f, b') else 0) =
        stuckAtOptimalCausalStrategy.prob f * (if b = f 2 then 1 - p / 2 else p / 2) :=
      fun f => by rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; exact hrate.1 f b
    simp_rw [h1]
    rw [Finset.sum_eq_add (fun _ => false) (fun _ => true) hne.symm
      (fun f _ hf => by simp [stuckAtOptimalCausalStrategy, hf.1, hf.2])
      (fun hm => absurd (Finset.mem_univ _) hm)
      (fun hm => absurd (Finset.mem_univ _) hm)]
    cases b <;> simp [stuckAtOptimalCausalStrategy, hne] <;> ring
  have hlog_half : Real.logb 2 ((1 : ℝ) / 2) = -1 := by rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have hHY : rvEntropy P (fun ω => ω.2.2.2) = 1 := by
    unfold rvEntropy shannonEntropy; rw [Fintype.sum_bool]; simp only [hPY, hlog_half]; ring
  change rvEntropy P (fun ω => ω.2.2.2) - binaryEntropy (p / 2) = 1 - binaryEntropy (p / 2); rw [hHY]
/-- **Strict Jensen–Shannon Binary-Entropy Inequality (`binaryEntropy_half_gt_self`):** For every `p ∈ (0, 1)`, `p
< binaryEntropy (p / 2)`. -/
theorem binaryEntropy_half_gt_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : p < binaryEntropy (p / 2) := by
  let P0 : FinDist Bool :=
    { prob := fun b => if b then 0 else 1
      nonneg := fun b => by cases b <;> norm_num
      sum_one := by simp }
  let P1 : FinDist Bool :=
    { prob := fun _ => 1 / 2
      nonneg := fun _ => by norm_num
      sum_one := by simp }
  let M : FinDist Bool :=
    { prob := fun b => if b then p / 2 else 1 - p / 2
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by simp }
  have hM_pos : ∀ b : Bool, 0 < M.prob b := fun b => by cases b <;> simp [M] <;> linarith
  have hkl0 : 0 ≤ klDiv P0.prob M.prob := klDiv_finDist_nonneg P0 M (fun b _ => hM_pos b)
  have hkl1 : 0 < klDiv P1.prob M.prob := by
    have hnn := klDiv_finDist_nonneg P1 M (fun b _ => hM_pos b)
    have hne : klDiv P1.prob M.prob ≠ 0 := by
      rw [ne_eq, klDiv_finDist_eq_zero_iff P1 M (fun b _ => hM_pos b)]; intro heq
      have ht := congrFun heq true; simp only [P1, M, ↓reduceIte] at ht; linarith
    exact lt_of_le_of_ne hnn hne.symm
  have hpos : 0 < (1 - p) * klDiv P0.prob M.prob + p * klDiv P1.prob M.prob :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hkl0) (mul_pos hp0 hkl1)
  have hlog_half : Real.logb 2 ((1 : ℝ) / 2) = -1 := by rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have hmF : 1 - p / 2 ≠ 0 := by linarith
  have hmT : p / 2 ≠ 0 := by linarith
  have hid : (1 - p) * klDiv P0.prob M.prob + p * klDiv P1.prob M.prob = binaryEntropy (p / 2) - p := by
    unfold klDiv binaryEntropy
    simp only [Fintype.sum_bool, P0, P1, M, ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add]
    rw [Real.logb_div one_ne_zero hmF, Real.logb_one, zero_sub,
      Real.logb_div (by norm_num) hmT, Real.logb_div (by norm_num) hmF, hlog_half]
    ring
  linarith
/-- **Strict Non-Causal vs. Causal Separation (`stuckAt_gp_strictly_beats_causal`):** For every `p ∈ (0, 1)` and
every causal Shannon strategy `T : FinDist (Fin 3 → Bool)`, `shannonStrategyRate (stuckAtChannel p hp0.le hp1.le) T
< gpRate (stuckAtChannel p hp0.le hp1.le) stuckAtOptimalTC`, with `1 - binaryEntropy (p / 2) < 1 - p`. -/
theorem stuckAt_gp_strictly_beats_causal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T : FinDist (Fin 3 → Bool)) :
    shannonStrategyRate (stuckAtChannel p hp0.le hp1.le) T ≤ 1 - binaryEntropy (p / 2) ∧
    1 - binaryEntropy (p / 2) < 1 - p ∧
    1 - p = gpRate (stuckAtChannel p hp0.le hp1.le) stuckAtOptimalTC :=
  ⟨stuckAt_causal_upper hp0.le hp1.le T, by linarith [binaryEntropy_half_gt_self hp0 hp1],
   (stuckAt_gp_achievable hp0.le hp1.le).symm⟩
/-- Wyner–Ziv side-information rate-distortion test scheme on correlated source `(X, Y) ~ P_{XY}` with encoder
quantization kernel `q(u | x)` satisfying `U - X - Y`. -/
structure WynerZivScheme (X Y U : Type*) [Fintype X] [Fintype Y] [Fintype U] where
  -- Joint source and decoder-side-information distribution `P_{XY}`.
  sourceDist : FinDist (X × Y)
  -- Encoder auxiliary quantization kernel `q(u | x)`.
  quantKernel : X → FinDist U
/-- Induced Wyner–Ziv joint distribution `P_{XYU}(x, y, u) = P_{XY}(x, y) q(u | x)`. -/
noncomputable def wynerZivJoint {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U]
    (wz : WynerZivScheme X Y U) : FinDist (X × Y × U) where
  prob ω := wz.sourceDist.prob (ω.1, ω.2.1) * (wz.quantKernel ω.1).prob ω.2.2
  nonneg ω := mul_nonneg (wz.sourceDist.nonneg _) ((wz.quantKernel _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (wz.quantKernel _).sum_one, mul_one]
    rw [← Fintype.sum_prod_type]; exact wz.sourceDist.sum_one
/-- Wyner–Ziv rate functional `I(U; X) - I(U; Y)`. -/
noncomputable def wynerZivRate {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U]
    [DecidableEq X] [DecidableEq Y] [DecidableEq U] (wz : WynerZivScheme X Y U) : ℝ :=
  rvMutualInfo (wynerZivJoint wz) (fun ω => ω.2.2) (fun ω => ω.1) -
    rvMutualInfo (wynerZivJoint wz) (fun ω => ω.2.2) (fun ω => ω.2.1)
/-- **Cover–Chiang (2002) Channel–Source Duality (`cover_chiang_gp_wz_duality`):**
1. Under `wynerZivJoint wz`, `U - X - Y` is Markov (`IsCondIndep`), so `wynerZivRate wz = I(U; X | Y) ≥ 0`.
2. Under the Cover–Chiang `(S_GP, U, Y_GP) ↔ (Y_WZ, U, X_WZ)` marginal correspondence
   (`finDistMap (gpJoint ch tc) (S, U, Y) = finDistMap (wynerZivJoint wz) (Y, U, X)`),
   the Gel'fand–Pinsker rate functional and Wyner–Ziv rate functional are algebraically identical:
   `gpRate ch tc = wynerZivRate wz`. -/
theorem cover_chiang_gp_wz_duality {S X Y U : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype U]
    [DecidableEq S] [DecidableEq X] [DecidableEq Y] [DecidableEq U]
    (ch : StateDMC S X Y) (tc : GPTestChannel S U X) (wz : WynerZivScheme Y S U) :
    (IsCondIndep (wynerZivJoint wz) (fun ω => ω.2.2) (fun ω => ω.2.1) (fun ω => ω.1) ∧ wynerZivRate wz =
        rvCondMutualInfo (wynerZivJoint wz) (fun ω => ω.2.2) (fun ω => ω.1) (fun ω => ω.2.1) ∧
      0 ≤ wynerZivRate wz) ∧
    (finDistMap (gpJoint ch tc) (fun ω => (ω.1, ω.2.1, ω.2.2.2)) =
        finDistMap (wynerZivJoint wz) (fun ω => (ω.2.1, ω.2.2, ω.1)) →
      gpRate ch tc = wynerZivRate wz) := by
  let Q := wynerZivJoint wz
  have hmarkov : IsCondIndep Q (fun ω => ω.2.2) (fun ω => ω.2.1) (fun ω => ω.1) := by
    intro u s y
    have h1 : (finDistMap Q (fun ω => (ω.2.2, ω.2.1, ω.1))).prob (u, s, y) =
        wz.sourceDist.prob (y, s) * (wz.quantKernel y).prob u := by
      rw [finDistMap_prob, Finset.sum_eq_single (y, s, u)]
      · simp [Q, wynerZivJoint]
      · rintro ⟨y', s', u'⟩ _ hne
        have hc : ¬((u', s', y') = (u, s, y)) := fun h => hne (by
          rcases Prod.mk.inj h with ⟨hu, hsy⟩; rcases Prod.mk.inj hsy with ⟨hs', hy'⟩; simp [hy', hs', hu])
        simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : (finDistMap Q (fun ω => (ω.2.2, ω.1))).prob (u, y) =
        (∑ s' : S, wz.sourceDist.prob (y, s')) * (wz.quantKernel y).prob u := by
      rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single y]
      · have hs : ∀ s' : S, (∑ u' : U, if (u', y) = (u, y) then Q.prob (y, s', u') else 0) =
            wz.sourceDist.prob (y, s') * (wz.quantKernel y).prob u := fun s' => by
          rw [Finset.sum_eq_single u (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
          simp [Q, wynerZivJoint]
        simp_rw [hs, ← Finset.sum_mul]
      · intro y' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h3 : ∀ s' : S, (finDistMap Q (fun ω => (ω.2.1, ω.1))).prob (s', y) = wz.sourceDist.prob (y, s') := by
      intro s'; rw [finDistMap_prob, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      rw [Finset.sum_eq_single s' (fun _ _ hne => by simp [hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
      simp [Q, wynerZivJoint, ← Finset.mul_sum, (wz.quantKernel y).sum_one]
    have h4 : (finDistMap Q (fun ω => ω.1)).prob y = ∑ s' : S, wz.sourceDist.prob (y, s') := by
      rw [show (fun ω : Y × S × U => ω.1) = Prod.snd ∘ (fun ω => (ω.2.1, ω.1)) from rfl,
        ← finDistMap_comp, finDistMap_prob, Fintype.sum_prod_type]
      have hs : ∀ s' : S, (∑ y' : Y, if y' = y then (finDistMap Q (fun ω => (ω.2.1, ω.1))).prob (s', y') else 0) =
          wz.sourceDist.prob (y, s') := fun s' => by simp [h3]
      simp_rw [hs]
    rw [h1, h2, h3 s, h4]; ring
  have hci0 : rvCondMutualInfo Q (fun ω => ω.2.2) (fun ω => ω.2.1) (fun ω => ω.1) = 0 :=
    (rvCondMutualInfo_eq_zero_iff Q _ _ _).mpr hmarkov
  have hrate_eq : wynerZivRate wz = rvCondMutualInfo Q (fun ω => ω.2.2) (fun ω => ω.1) (fun ω => ω.2.1) := by
    have hc1 := rvMutualInfo_chain_right Q (fun ω => ω.2.2) (fun ω => ω.2.1) (fun ω => ω.1)
    have hc2 := rvMutualInfo_chain_right Q (fun ω => ω.2.2) (fun ω => ω.1) (fun ω => ω.2.1)
    have hpair : rvMutualInfo Q (fun ω => ω.2.2) (fun ω => (ω.2.1, ω.1)) =
        rvMutualInfo Q (fun ω => ω.2.2) (fun ω => (ω.1, ω.2.1)) := by
      unfold rvMutualInfo
      rw [rvEntropy_eq_of_same_fibers Q (fun ω => (ω.2.1, ω.1)) (fun ω => (ω.1, ω.2.1))
          (fun _ _ => by simp [and_comm]),
        rvEntropy_eq_of_same_fibers Q (fun ω => (ω.2.2, (ω.2.1, ω.1)))
          (fun ω => (ω.2.2, (ω.1, ω.2.1))) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)]
    unfold wynerZivRate; change rvMutualInfo Q _ _ - rvMutualInfo Q _ _ = _; linarith
  refine ⟨⟨hmarkov, hrate_eq, by rw [hrate_eq]; exact rvCondMutualInfo_nonneg Q _ _ _⟩, fun hm => ?_⟩
  unfold gpRate wynerZivRate rvMutualInfo rvEntropy
  have h_uy : finDistMap (gpJoint ch tc) (fun ω => (ω.2.1, ω.2.2.2)) =
      finDistMap (wynerZivJoint wz) (fun ω => (ω.2.2, ω.1)) := by
    have h := congrArg (fun D => finDistMap D (fun t : S × U × Y => (t.2.1, t.2.2))) hm
    rw [finDistMap_comp, finDistMap_comp] at h; exact h
  have h_us : finDistMap (gpJoint ch tc) (fun ω => (ω.2.1, ω.1)) =
      finDistMap (wynerZivJoint wz) (fun ω => (ω.2.2, ω.2.1)) := by
    have h := congrArg (fun D => finDistMap D (fun t : S × U × Y => (t.2.1, t.1))) hm
    rw [finDistMap_comp, finDistMap_comp] at h; exact h
  have h_u : finDistMap (gpJoint ch tc) (fun ω => ω.2.1) = finDistMap (wynerZivJoint wz) (fun ω => ω.2.2) := by
    have h := congrArg (fun D => finDistMap D (fun t : S × U × Y => t.2.1)) hm
    rw [finDistMap_comp, finDistMap_comp] at h; exact h
  have h_y : finDistMap (gpJoint ch tc) (fun ω => ω.2.2.2) = finDistMap (wynerZivJoint wz) (fun ω => ω.1) := by
    have h := congrArg (fun D => finDistMap D (fun t : S × U × Y => t.2.2)) hm
    rw [finDistMap_comp, finDistMap_comp] at h; exact h
  have h_s : finDistMap (gpJoint ch tc) (fun ω => ω.1) = finDistMap (wynerZivJoint wz) (fun ω => ω.2.1) := by
    have h := congrArg (fun D => finDistMap D (fun t : S × U × Y => t.1)) hm
    rw [finDistMap_comp, finDistMap_comp] at h; exact h
  rw [h_u, h_y, h_uy, h_s, h_us]
end ShannonCausalStuckAtAndDuality
end PNP.GelfandPinsker80NonCausalStateCore
