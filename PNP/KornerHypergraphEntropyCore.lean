/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Korner Hypergraph Entropy Core

Formalizes finite probability distributions, Shannon entropy, Kullback-Leibler divergence, Gibbs'
and log-sum inequalities, binary entropy, hypergraph vertex-packing polytopes `VP(G)`, and Korner
hypergraph entropy `H(G, P)` following Korner (1973/1986) and Newman-Wigderson (*SIAM J. Discrete
Math.*, 1995).

## Main results

- `gibbs_ineq_general` and `klDiv_nonneg`: nonnegativity of KL divergence even against sub-normalized
  measures, plus `logSum_ineq` for finite nonnegative families.
- `hypergraphEntropy`: defined via the vertex-packing polytope `VP(G)` on the support of `P`.
- `hypergraphEntropy_eq_mutualInfoHypergraphEntropy`: exact equivalence between the vertex-packing
  polytope definition and Korner's mutual-information infimum `inf_{X in Y in IS(G)} I(X ; Y)`.
- `hypergraphEntropy_union_le` and `hypergraphEntropy_biUnion_le`: exact subadditivity
  `H(G₁ ∪ G₂, P) ≤ H(G₁, P) + H(G₂, P)` proved via coordinatewise products in `VP(G₁ ∪ G₂)`.
- Exact evaluations and bounds for complete graphs (`hypergraphEntropy_completeGraph_eq_shannonEntropy`,
  `hypergraphEntropy_completeGraph_uniform`), complete `k`-uniform hypergraphs
  (`hypergraphEntropy_completeKHypergraph_uniform`), Turan-complement / bounded-independence
  hypergraphs (`hypergraphEntropy_ge_of_indepCard_le`), bipartite graphs via exact binary entropy
  (`hypergraphEntropy_bipartite_eq_binaryEntropy`), `k`-colorable hypergraphs, and `k`-partite
  hypergraphs (`hypergraphEntropy_isKPartiteOn_le`, giving the sharp `log₂(k / (k - 1))` factor).
-/

namespace PNP

namespace HypergraphEntropy

open Finset

section Distributions

/-- A finite probability distribution on a finite type `V`. -/
structure FinDist (V : Type*) [Fintype V] where
  -- Probability mass assigned to each element of `V`.
  prob : V → ℝ
  -- Every probability mass is nonnegative.
  nonneg : ∀ v, 0 ≤ prob v
  -- Probability masses sum to `1`.
  sum_one : ∑ v : V, prob v = 1

/-- Every entry of a finite probability distribution is at most `1`. -/
theorem FinDist.le_one {V : Type*} [Fintype V] (P : FinDist V) (v : V) : P.prob v ≤ 1 := by
  calc
    P.prob v ≤ ∑ w : V, P.prob w :=
      Finset.single_le_sum (fun w _ => P.nonneg w) (Finset.mem_univ v)
    _ = 1 := P.sum_one

/-- The probability mass `P(S)` assigned by `P` to a finset `S`. -/
def FinDist.weight {V : Type*} [Fintype V] (P : FinDist V) (S : Finset V) : ℝ :=
  ∑ v ∈ S, P.prob v

/-- The subset weight `P(S)` is nonnegative. -/
theorem FinDist.weight_nonneg {V : Type*} [Fintype V] (P : FinDist V) (S : Finset V) :
    0 ≤ P.weight S :=
  Finset.sum_nonneg fun v _ => P.nonneg v

/-- The subset weight `P(S)` is at most `1`. -/
theorem FinDist.weight_le_one {V : Type*} [Fintype V] (P : FinDist V) (S : Finset V) :
    P.weight S ≤ 1 := by
  calc
    P.weight S ≤ ∑ v : V, P.prob v :=
      Finset.sum_le_univ_sum_of_nonneg fun v => P.nonneg v
    _ = 1 := P.sum_one

/-- Subset weights split additively across disjoint sets. -/
theorem FinDist.weight_union_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (P : FinDist V) {S T : Finset V} (hST : Disjoint S T) :
    P.weight (S ∪ T) = P.weight S + P.weight T :=
  Finset.sum_union hST

/-- The uniform probability distribution on a nonempty finite type `V`. -/
noncomputable def FinDist.uniform (V : Type*) [Fintype V] [Nonempty V] : FinDist V where
  prob _ := (Fintype.card V : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Evaluating the uniform distribution on any vertex yields `1 / |V|`. -/
theorem FinDist.uniform_prob {V : Type*} [Fintype V] [Nonempty V] (v : V) :
    (FinDist.uniform V).prob v = (Fintype.card V : ℝ)⁻¹ :=
  rfl

/-- Every vertex has strictly positive probability under the uniform distribution. -/
theorem FinDist.uniform_prob_pos {V : Type*} [Fintype V] [Nonempty V] (v : V) :
    0 < (FinDist.uniform V).prob v := by
  rw [FinDist.uniform_prob]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- The uniform probability distribution supported on a nonempty finset `S`. -/
noncomputable def FinDist.finsetUniform {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (hS : S.Nonempty) : FinDist V where
  prob v := if v ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg v := by
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  sum_one := by
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    simp [Finset.sum_ite_mem, nsmul_eq_mul, hcard]

end Distributions

section EntropyAndInequalities

/-- Base-2 Shannon entropy `H(P) = ∑_v (- P(v) * log₂ P(v))`. -/
noncomputable def shannonEntropy {V : Type*} [Fintype V] (P : FinDist V) : ℝ :=
  ∑ v : V, -(P.prob v * Real.logb 2 (P.prob v))

/-- Equivalent form of Shannon entropy using `log₂(1 / P(v))`. -/
theorem shannonEntropy_eq_sum_logb_inv {V : Type*} [Fintype V] (P : FinDist V) :
    shannonEntropy P = ∑ v : V, P.prob v * Real.logb 2 (1 / P.prob v) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : P.prob v = 0
  · simp [hv]
  · rw [one_div, Real.logb_inv, mul_neg]

/-- Shannon entropy is nonnegative. -/
theorem shannonEntropy_nonneg {V : Type*} [Fintype V] (P : FinDist V) :
    0 ≤ shannonEntropy P := by
  refine Finset.sum_nonneg fun v _ => ?_
  rw [neg_nonneg]
  have h0 : 0 ≤ P.prob v := P.nonneg v
  have h1 : P.prob v ≤ 1 := P.le_one v
  exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.logb_nonpos one_lt_two h0 h1)

/-- Shannon entropy of the uniform distribution on `V` equals `log₂ |V|`. -/
theorem shannonEntropy_uniform (V : Type*) [Fintype V] [Nonempty V] :
    shannonEntropy (FinDist.uniform V) = Real.logb 2 (Fintype.card V) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [shannonEntropy, FinDist.uniform, Real.logb_inv, Finset.sum_const,
    nsmul_eq_mul, hcard]

/-- Shannon entropy of `finsetUniform S` equals `log₂ |S|`. -/
theorem shannonEntropy_finsetUniform {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (hS : S.Nonempty) :
    shannonEntropy (FinDist.finsetUniform S hS) = Real.logb 2 S.card := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hterm : ∀ x : V,
      -((if x ∈ S then (S.card : ℝ)⁻¹ else 0) *
          Real.logb 2 (if x ∈ S then (S.card : ℝ)⁻¹ else 0)) =
        if x ∈ S then -((S.card : ℝ)⁻¹ * Real.logb 2 (S.card : ℝ)⁻¹) else 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  unfold shannonEntropy FinDist.finsetUniform
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_mem, Finset.univ_inter]
  simp [Real.logb_inv, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Base-2 Kullback-Leibler divergence `∑_v p(v) * log₂(p(v) / q(v))`. -/
noncomputable def klDiv {V : Type*} [Fintype V] (p q : V → ℝ) : ℝ :=
  ∑ v : V, p v * Real.logb 2 (p v / q v)

/-- Pointwise information-inequality step: for `0 ≤ x`, `0 ≤ y`, and `x > 0 → y > 0`,
`(x - y) / ln 2 ≤ x * log₂(x / y)`. -/
private lemma pointwise_gibbs_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x → 0 < y) :
    (x - y) / Real.log 2 ≤ x * Real.logb 2 (x / y) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_sub, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (Real.log_pos one_lt_two).le
  · have hypos : 0 < y := hxy hxpos
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hself := Real.self_sub_one_le_mul_log (div_nonneg hxpos.le hypos.le)
    have h5 := mul_le_mul_of_nonneg_left hself hypos.le
    have h6 : y * (x / y - 1) = x - y := by field_simp [hypos.ne']
    have h7 : y * (x / y * Real.log (x / y)) = x * Real.log (x / y) := by
      field_simp [hypos.ne']
    have hmain : x - y ≤ x * Real.log (x / y) := by linarith
    rw [Real.logb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmain hlog2.le

/-- Generalized Gibbs' inequality: `(∑ p - ∑ q) / ln 2 ≤ D_KL(p || q)` whenever `q` dominates
the support of `p`. -/
theorem gibbs_ineq_general {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) (hdom : ∀ v, 0 < p v → 0 < q v) :
    ((∑ v : V, p v) - ∑ v : V, q v) / Real.log 2 ≤ klDiv p q := by
  calc
    ((∑ v : V, p v) - ∑ v : V, q v) / Real.log 2
        = (∑ v : V, (p v - q v)) / Real.log 2 := by rw [Finset.sum_sub_distrib]
    _ = ∑ v : V, (p v - q v) / Real.log 2 := Finset.sum_div _ _ _
    _ ≤ ∑ v : V, p v * Real.logb 2 (p v / q v) :=
      Finset.sum_le_sum fun v _ => pointwise_gibbs_bound (hp v) (hq v) (hdom v)
    _ = klDiv p q := rfl

/-- Gibbs' inequality: KL divergence is nonnegative whenever `∑ q ≤ ∑ p` and `q` dominates the
support of `p`. -/
theorem klDiv_nonneg {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) (hdom : ∀ v, 0 < p v → 0 < q v)
    (hsum : ∑ v : V, q v ≤ ∑ v : V, p v) :
    0 ≤ klDiv p q := by
  have hnum : 0 ≤ ((∑ v : V, p v) - ∑ v : V, q v) / Real.log 2 :=
    div_nonneg (sub_nonneg.mpr hsum) (Real.log_pos one_lt_two).le
  exact hnum.trans (gibbs_ineq_general p q hp hq hdom)

/-- Gibbs' inequality specialized to finite probability distributions. -/
theorem klDiv_finDist_nonneg {V : Type*} [Fintype V] (P Q : FinDist V)
    (hdom : ∀ v, 0 < P.prob v → 0 < Q.prob v) :
    0 ≤ klDiv P.prob Q.prob :=
  klDiv_nonneg P.prob Q.prob P.nonneg Q.nonneg hdom (by rw [P.sum_one, Q.sum_one])

/-- Shannon entropy never exceeds `log₂ |V|`. -/
theorem shannonEntropy_le_logb_card {V : Type*} [Fintype V] [Nonempty V] (P : FinDist V) :
    shannonEntropy P ≤ Real.logb 2 (Fintype.card V) := by
  have hkl := klDiv_finDist_nonneg P (FinDist.uniform V) fun v _ =>
    FinDist.uniform_prob_pos v
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrewrite : klDiv P.prob (FinDist.uniform V).prob =
      Real.logb 2 (Fintype.card V) - shannonEntropy P := by
    rw [shannonEntropy_eq_sum_logb_inv, klDiv]
    calc
      ∑ v : V, P.prob v * Real.logb 2 (P.prob v / (FinDist.uniform V).prob v)
          = ∑ v : V, (P.prob v * Real.logb 2 (Fintype.card V) -
              P.prob v * Real.logb 2 (1 / P.prob v)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : P.prob v = 0
            · simp [hv]
            · have hvpos : 0 < P.prob v := lt_of_le_of_ne (P.nonneg v) (Ne.symm hv)
              rw [FinDist.uniform_prob, div_inv_eq_mul,
                Real.logb_mul hvpos.ne' hcard, one_div, Real.logb_inv]
              ring
      _ = ∑ v : V, P.prob v * Real.logb 2 (Fintype.card V) -
            ∑ v : V, P.prob v * Real.logb 2 (1 / P.prob v) := by rw [Finset.sum_sub_distrib]
      _ = Real.logb 2 (Fintype.card V) -
            ∑ v : V, P.prob v * Real.logb 2 (1 / P.prob v) := by
            rw [← Finset.sum_mul, P.sum_one, one_mul]
  linarith

/-- Log-sum inequality on a finset `s`: `(∑ p) * log₂((∑ p) / (∑ q)) ≤ ∑ p_i log₂(p_i / q_i)`. -/
theorem logSum_ineq {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hdom : ∀ i ∈ s, 0 < p i → 0 < q i) :
    (∑ i ∈ s, p i) * Real.logb 2 ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, p i * Real.logb 2 (p i / q i) := by
  set Psum := ∑ i ∈ s, p i
  set Qsum := ∑ i ∈ s, q i
  have hP0 : 0 ≤ Psum := Finset.sum_nonneg hp
  rcases eq_or_lt_of_le hP0 with hPz | hPpos
  · have hpz : ∀ i ∈ s, p i = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg hp |>.mp hPz.symm
    rw [← hPz, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by simp [hpz i hi]).symm
  · have hex : ∃ i ∈ s, 0 < p i := by
      by_contra hnone
      push Not at hnone
      have hle0 : Psum ≤ 0 := Finset.sum_nonpos fun i hi => hnone i hi
      linarith
    rcases hex with ⟨i₀, hi₀, hpi₀⟩
    have hqi₀ : 0 < q i₀ := hdom i₀ hi₀ hpi₀
    have hQpos : 0 < Qsum :=
      lt_of_lt_of_le hqi₀ (Finset.single_le_sum hq hi₀)
    have hp' : ∀ i : s, 0 ≤ p i.1 / Psum := fun i => div_nonneg (hp i.1 i.2) hPpos.le
    have hq' : ∀ i : s, 0 ≤ q i.1 / Qsum := fun i => div_nonneg (hq i.1 i.2) hQpos.le
    have hdom' : ∀ i : s, 0 < p i.1 / Psum → 0 < q i.1 / Qsum := by
      intro i hi
      have hpi : 0 < p i.1 := by
        by_contra hle
        push Not at hle
        have := div_nonpos_of_nonpos_of_nonneg hle hPpos.le
        linarith
      exact div_pos (hdom i.1 i.2 hpi) hQpos
    have hsum1 : ∑ i : s, p i.1 / Psum = 1 := by
      rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach s p]
      exact div_self hPpos.ne'
    have hsum2 : ∑ i : s, q i.1 / Qsum = 1 := by
      rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach s q]
      exact div_self hQpos.ne'
    have hgibbs := klDiv_nonneg (fun i : s => p i.1 / Psum) (fun i : s => q i.1 / Qsum)
      hp' hq' hdom' (by rw [hsum1, hsum2])
    have hsplit : klDiv (fun i : s => p i.1 / Psum) (fun i : s => q i.1 / Qsum) =
        (∑ i ∈ s, p i * Real.logb 2 (p i / q i)) / Psum -
          Real.logb 2 (Psum / Qsum) := by
      unfold klDiv
      rw [Finset.univ_eq_attach, Finset.sum_attach s (fun i =>
        (p i / Psum) * Real.logb 2 ((p i / Psum) / (q i / Qsum)))]
      have hterm : ∑ i ∈ s, (p i / Psum) * Real.logb 2 ((p i / Psum) / (q i / Qsum)) =
          ∑ i ∈ s, (p i * Real.logb 2 (p i / q i) / Psum -
            (p i / Psum) * Real.logb 2 (Psum / Qsum)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases hpi : p i = 0
        · simp [hpi]
        · have hpipos : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hpi)
          have hqipos : 0 < q i := hdom i hi hpipos
          have hfrac : (p i / Psum) / (q i / Qsum) = (p i / q i) / (Psum / Qsum) := by
            field_simp [hPpos.ne', hQpos.ne', hqipos.ne']
          rw [hfrac, Real.logb_div (div_pos hpipos hqipos).ne'
            (div_pos hPpos hQpos).ne']
          ring
      rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        ← Finset.sum_div]
      change (∑ i ∈ s, p i * Real.logb 2 (p i / q i)) / Psum -
        Psum / Psum * Real.logb 2 (Psum / Qsum) = _
      rw [div_self hPpos.ne', one_mul]
    rw [hsplit] at hgibbs
    have hmul := mul_le_mul_of_nonneg_left hgibbs hPpos.le
    have hcalc : Psum * ((∑ i ∈ s, p i * Real.logb 2 (p i / q i)) / Psum -
        Real.logb 2 (Psum / Qsum)) =
        (∑ i ∈ s, p i * Real.logb 2 (p i / q i)) - Psum * Real.logb 2 (Psum / Qsum) := by
      field_simp [hPpos.ne']
    rw [mul_zero, hcalc] at hmul
    linarith

/-- Binary entropy function `h₂(p) = -p log₂ p - (1 - p) log₂(1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

/-- Symmetry of binary entropy: `h₂(1 - p) = h₂(p)`. -/
theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp [binaryEntropy, sub_sub_cancel, add_comm]

/-- `h₂(0) = 0`. -/
@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-- `h₂(1) = 0`. -/
@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

/-- `h₂(1 / 2) = 1`. -/
@[simp] theorem binaryEntropy_half : binaryEntropy (1 / 2 : ℝ) = 1 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  rw [binaryEntropy, h1, hlog]
  ring

/-- Binary entropy agrees with the Shannon entropy of a `Bool`-valued `FinDist`. -/
theorem binaryEntropy_eq_shannonEntropy (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p = shannonEntropy
      ⟨fun b : Bool => if b then p else 1 - p,
       fun b => by cases b <;> simp [hp0, sub_nonneg.mpr hp1],
       by simp⟩ := by
  simp [shannonEntropy, binaryEntropy]

/-- Binary entropy is nonnegative on `[0, 1]`. -/
theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  rw [binaryEntropy_eq_shannonEntropy p hp0 hp1]
  exact shannonEntropy_nonneg _

/-- Binary entropy is at most `1` on `[0, 1]`. -/
theorem binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 := by
  rw [binaryEntropy_eq_shannonEntropy p hp0 hp1]
  have h := shannonEntropy_le_logb_card
    (⟨fun b : Bool => if b then p else 1 - p,
      fun b => by cases b <;> simp [hp0, sub_nonneg.mpr hp1],
      by simp⟩ : FinDist Bool)
  simpa using h

/-- Cross-entropy dominates binary entropy: for `p ∈ [0, 1]` and `0 ≤ α ≤ 1` matching `p`'s
support (`0 < p → 0 < α` and `0 < 1 - p → α < 1`), `h₂(p) ≤ -(p log₂ α + (1 - p) log₂(1 - α))`. -/
theorem binaryEntropy_le_crossEntropy {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hdom0 : 0 < p → 0 < α) (hdom1 : 0 < 1 - p → α < 1) :
    binaryEntropy p ≤ -(p * Real.logb 2 α + (1 - p) * Real.logb 2 (1 - α)) := by
  let P : FinDist Bool := ⟨fun b : Bool => if b then p else 1 - p,
    fun b => by cases b <;> simp [hp0, sub_nonneg.mpr hp1], by simp⟩
  let Q : FinDist Bool := ⟨fun b : Bool => if b then α else 1 - α,
    fun b => by cases b <;> simp [hα0, sub_nonneg.mpr hα1], by simp⟩
  have hdom : ∀ b, 0 < P.prob b → 0 < Q.prob b := by
    intro b hb
    cases b
    · simp only [P, Q, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      exact sub_pos.mpr (hdom1 hb)
    · simp only [P, Q, ↓reduceIte] at hb ⊢
      exact hdom0 hb
  have hkl := klDiv_finDist_nonneg P Q hdom
  rw [klDiv, Fintype.sum_bool] at hkl
  have hexpand : P.prob true * Real.logb 2 (P.prob true / Q.prob true) +
      P.prob false * Real.logb 2 (P.prob false / Q.prob false) =
      -(p * Real.logb 2 α + (1 - p) * Real.logb 2 (1 - α)) - binaryEntropy p := by
    simp only [P, Q, ↓reduceIte, Bool.false_eq_true]
    have ht : p * Real.logb 2 (p / α) = p * Real.logb 2 p - p * Real.logb 2 α := by
      by_cases hpz : p = 0
      · simp [hpz]
      · have hpp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
        rw [Real.logb_div hpp.ne' (hdom0 hpp).ne']
        ring
    have hf : (1 - p) * Real.logb 2 ((1 - p) / (1 - α)) =
        (1 - p) * Real.logb 2 (1 - p) - (1 - p) * Real.logb 2 (1 - α) := by
      by_cases hp1z : 1 - p = 0
      · simp [hp1z]
      · have hp1p : 0 < 1 - p := lt_of_le_of_ne (sub_nonneg.mpr hp1) (Ne.symm hp1z)
        rw [Real.logb_div hp1p.ne' (sub_pos.mpr (hdom1 hp1p)).ne']
        ring
    rw [ht, hf, binaryEntropy]
    ring
  linarith

end EntropyAndInequalities

section HypergraphPolytope

/-- A loop-free finite hypergraph on vertex type `V` (every edge has cardinality at least `2`). -/
structure Hypergraph (V : Type*) [Fintype V] where
  -- The finite collection of hyperedges.
  edges : Finset (Finset V)
  -- Every hyperedge contains at least two vertices, so singletons are independent.
  edge_nontrivial : ∀ e ∈ edges, 2 ≤ e.card

/-- Extensionality for `Hypergraph`: equality reduces to equality of edge sets. -/
@[ext] theorem Hypergraph.ext {V : Type*} [Fintype V] {G₁ G₂ : Hypergraph V}
    (h : G₁.edges = G₂.edges) : G₁ = G₂ := by
  cases G₁; cases G₂; congr

/-- Subgraph / sub-hypergraph relation `G₁ ≤ G₂` (`G₁.edges ⊆ G₂.edges`). -/
instance {V : Type*} [Fintype V] : LE (Hypergraph V) where
  le G₁ G₂ := G₁.edges ⊆ G₂.edges

/-- A vertex set `I` is independent in `G` when it contains no hyperedge `e ∈ G.edges`. -/
def IsIndepSet {V : Type*} [Fintype V] (G : Hypergraph V) (I : Finset V) : Prop :=
  ∀ e ∈ G.edges, ¬ e ⊆ I

/-- Every singleton `{v}` is independent in a loop-free hypergraph. -/
theorem isIndepSet_singleton {V : Type*} [Fintype V] (G : Hypergraph V) (v : V) :
    IsIndepSet G {v} := by
  intro e he hsub
  have h2 := G.edge_nontrivial e he
  have h1 : e.card ≤ ({v} : Finset V).card := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at h1
  omega

/-- The empty vertex set is independent in `G`. -/
theorem isIndepSet_empty {V : Type*} [Fintype V] (G : Hypergraph V) :
    IsIndepSet G ∅ := by
  intro e he hsub
  have h2 := G.edge_nontrivial e he
  have h0 : e.card = 0 := Nat.le_zero.mp (Finset.card_le_card hsub)
  omega

/-- Any subset of an independent set is independent. -/
theorem IsIndepSet.subset {V : Type*} [Fintype V] {G : Hypergraph V} {I J : Finset V}
    (hI : IsIndepSet G I) (hJI : J ⊆ I) : IsIndepSet G J :=
  fun e he hsub => hI e he (hsub.trans hJI)

/-- Independence is contravariant with respect to adding hyperedges. -/
theorem IsIndepSet.of_le {V : Type*} [Fintype V] {G₁ G₂ : Hypergraph V}
    (hle : G₁ ≤ G₂) {I : Finset V} (hI : IsIndepSet G₂ I) : IsIndepSet G₁ I :=
  fun e he => hI e (hle he)

/-- Decidable finite set of all independent vertex subsets of `G`. -/
def indepSets {V : Type*} [Fintype V] [DecidableEq V] (G : Hypergraph V) :
    Finset (Finset V) :=
  Finset.univ.filter (fun I => ∀ e ∈ G.edges, ¬ e ⊆ I)

/-- Membership characterization for `indepSets G`. -/
@[simp] theorem mem_indepSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {I : Finset V} :
    I ∈ indepSets G ↔ IsIndepSet G I := by
  simp [indepSets, IsIndepSet]

/-- Real-valued `{0, 1}` indicator vector of a vertex set `I`. -/
noncomputable def indVec {V : Type*} [DecidableEq V] (I : Finset V) (v : V) : ℝ :=
  if v ∈ I then 1 else 0

/-- Indicator vector of an intersection equals the coordinatewise product of indicators. -/
theorem indVec_inter {V : Type*} [DecidableEq V] (I J : Finset V) (v : V) :
    indVec (I ∩ J) v = indVec I v * indVec J v := by
  unfold indVec
  by_cases hI : v ∈ I <;> by_cases hJ : v ∈ J <;> simp [hI, hJ]

/-- The vertex-packing polytope `VP(G)`: convex hull of indicator vectors of independent sets of `G`. -/
def vertexPackingPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) : Set (V → ℝ) :=
  convexHull ℝ (indVec '' { I : Finset V | IsIndepSet G I })

/-- The indicator vector of any independent set lies in `VP(G)`. -/
theorem indVec_mem_vertexPackingPolytope {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {I : Finset V} (hI : IsIndepSet G I) :
    indVec I ∈ vertexPackingPolytope G :=
  subset_convexHull ℝ _ ⟨I, hI, rfl⟩

/-- `VP(G)` is convex. -/
theorem vertexPackingPolytope_convex {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) :
    Convex ℝ (vertexPackingPolytope G) :=
  convex_convexHull ℝ _

/-- `VP(G)` is the set of convex combinations of indicators over `indepSets G`. -/
theorem mem_vertexPackingPolytope_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {a : V → ℝ} :
    a ∈ vertexPackingPolytope G ↔
      ∃ w : Finset V → ℝ, (∀ I ∈ indepSets G, 0 ≤ w I) ∧
        (∑ I ∈ indepSets G, w I = 1) ∧
        (∀ v, a v = ∑ I ∈ indepSets G, w I * indVec I v) := by
  let S : Set (V → ℝ) := { a' | ∃ w : Finset V → ℝ, (∀ I ∈ indepSets G, 0 ≤ w I) ∧
    (∑ I ∈ indepSets G, w I = 1) ∧ (∀ v, a' v = ∑ I ∈ indepSets G, w I * indVec I v) }
  have hsub : vertexPackingPolytope G ⊆ S := by
    refine convexHull_min ?_ ?_
    · rintro a' ⟨I, hI, rfl⟩
      refine ⟨fun J => if J = I then 1 else 0, ?_, ?_, ?_⟩
      · intro J _
        dsimp
        split_ifs <;> norm_num
      · simp [mem_indepSets.mpr hI]
      · intro v
        simp [mem_indepSets.mpr hI]
    · rintro x ⟨wx, hwx0, hwx1, hxe⟩ y ⟨wy, hwy0, hwy1, hye⟩ c d hc hd hcd
      refine ⟨fun I => c * wx I + d * wy I, ?_, ?_, ?_⟩
      · intro I hI
        exact add_nonneg (mul_nonneg hc (hwx0 I hI)) (mul_nonneg hd (hwy0 I hI))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwx1, hwy1]
        linarith
      · intro v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxe v, hye v]
        simp_rw [add_mul, mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨fun ha => hsub ha, ?_⟩
  rintro ⟨w, hw0, hw1, ha⟩
  have hcm : (indepSets G).centerMass w indVec = a := by
    funext v
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (ha v).symm
  rw [← hcm]
  refine Finset.centerMass_mem_convexHull (indepSets G) hw0 (by rw [hw1]; exact zero_lt_one) ?_
  intro I hI
  exact ⟨I, mem_indepSets.mp hI, rfl⟩

/-- Every coordinate of `a ∈ VP(G)` is nonnegative. -/
theorem vertexPackingPolytope_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {a : V → ℝ} (ha : a ∈ vertexPackingPolytope G) (v : V) :
    0 ≤ a v := by
  rcases mem_vertexPackingPolytope_iff.mp ha with ⟨w, hw0, _, heq⟩
  rw [heq v]
  refine Finset.sum_nonneg fun I hI => mul_nonneg (hw0 I hI) ?_
  unfold indVec
  split_ifs <;> norm_num

/-- Every coordinate of `a ∈ VP(G)` is at most `1`. -/
theorem vertexPackingPolytope_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {a : V → ℝ} (ha : a ∈ vertexPackingPolytope G) (v : V) :
    a v ≤ 1 := by
  rcases mem_vertexPackingPolytope_iff.mp ha with ⟨w, hw0, hw1, heq⟩
  rw [heq v]
  calc
    ∑ I ∈ indepSets G, w I * indVec I v
        ≤ ∑ I ∈ indepSets G, w I * 1 := by
          refine Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_left ?_ (hw0 I hI)
          unfold indVec
          split_ifs <;> norm_num
    _ = 1 := by simp [hw1]

/-- Adding hyperedges shrinks the vertex-packing polytope. -/
theorem vertexPackingPolytope_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : Hypergraph V} (hle : G₁ ≤ G₂) :
    vertexPackingPolytope G₂ ⊆ vertexPackingPolytope G₁ :=
  convexHull_mono fun _ ⟨I, hI, hvec⟩ => ⟨I, hI.of_le hle, hvec⟩

/-- Every finite distribution `P` lies in `VP(G)` because singletons `{v}` are independent. -/
theorem finDist_mem_vertexPackingPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) :
    P.prob ∈ vertexPackingPolytope G := by
  have hcm : (Finset.univ : Finset V).centerMass P.prob (fun w => indVec ({w} : Finset V)) =
      P.prob := by
    funext v
    rw [Finset.centerMass_eq_of_sum_1 _ _ P.sum_one]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indVec]
    have hterm : ∀ w : V, P.prob w * (if v ∈ ({w} : Finset V) then (1 : ℝ) else 0) =
        if w = v then P.prob v else 0 := by
      intro w
      by_cases hw : w = v
      · subst hw; simp
      · have hvw : v ≠ w := Ne.symm hw
        simp [hw, hvw]
    rw [Finset.sum_congr rfl fun w _ => hterm w]
    simp
  rw [← hcm]
  refine Finset.centerMass_mem_convexHull Finset.univ (fun v _ => P.nonneg v)
    (by rw [P.sum_one]; exact zero_lt_one) ?_
  intro v _
  exact ⟨{v}, isIndepSet_singleton G v, rfl⟩

/-- If every independent set of `G` has cardinality at most `α`, then `∑_v a(v) ≤ α` for every
`a ∈ VP(G)`. -/
theorem vertexPackingPolytope_sum_le_of_indepCard_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {α : ℝ} (hα : ∀ I : Finset V, IsIndepSet G I → (I.card : ℝ) ≤ α)
    {a : V → ℝ} (ha : a ∈ vertexPackingPolytope G) :
    ∑ v : V, a v ≤ α := by
  rcases mem_vertexPackingPolytope_iff.mp ha with ⟨w, hw0, hw1, heq⟩
  calc
    ∑ v : V, a v
        = ∑ v : V, ∑ I ∈ indepSets G, w I * indVec I v := by
          refine Finset.sum_congr rfl fun v _ => heq v
    _ = ∑ I ∈ indepSets G, ∑ v : V, w I * indVec I v := Finset.sum_comm
    _ = ∑ I ∈ indepSets G, w I * (I.card : ℝ) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp [indVec]
    _ ≤ ∑ I ∈ indepSets G, w I * α := by
          refine Finset.sum_le_sum fun I hI => ?_
          exact mul_le_mul_of_nonneg_left (hα I (mem_indepSets.mp hI)) (hw0 I hI)
    _ = α := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The edge union `G₁ ∪ G₂` of two loop-free hypergraphs. -/
def Hypergraph.union {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : Hypergraph V) : Hypergraph V where
  edges := G₁.edges ∪ G₂.edges
  edge_nontrivial e he := by
    rw [Finset.mem_union] at he
    rcases he with he | he
    · exact G₁.edge_nontrivial e he
    · exact G₂.edge_nontrivial e he

/-- The empty loop-free hypergraph with no edges. -/
def Hypergraph.empty (V : Type*) [Fintype V] : Hypergraph V where
  edges := ∅
  edge_nontrivial _ he := (Finset.notMem_empty _ he).elim

/-- Indexed edge union `⋃_{i ∈ s} G(i)` of loop-free hypergraphs. -/
def Hypergraph.biUnion {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : Finset ι) (G : ι → Hypergraph V) : Hypergraph V where
  edges := s.biUnion fun i => (G i).edges
  edge_nontrivial e he := by
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
    exact (G i).edge_nontrivial e hi

/-- Intersecting independent sets of `G₁` and `G₂` yields an independent set of `G₁ ∪ G₂`. -/
theorem IsIndepSet.inter_union {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : Hypergraph V} {I₁ I₂ : Finset V}
    (h1 : IsIndepSet G₁ I₁) (h2 : IsIndepSet G₂ I₂) :
    IsIndepSet (G₁.union G₂) (I₁ ∩ I₂) := by
  intro e he hsub
  simp only [Hypergraph.union, Finset.mem_union] at he
  rcases he with he | he
  · exact h1 e he (hsub.trans Finset.inter_subset_left)
  · exact h2 e he (hsub.trans Finset.inter_subset_right)

/-- Coordinatewise product of vectors in `VP(G₁)` and `VP(G₂)` belongs to `VP(G₁ ∪ G₂)`. -/
theorem vertexPackingPolytope_mul_mem_union {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : Hypergraph V} {a b : V → ℝ}
    (ha : a ∈ vertexPackingPolytope G₁) (hb : b ∈ vertexPackingPolytope G₂) :
    (fun v => a v * b v) ∈ vertexPackingPolytope (G₁.union G₂) := by
  rcases mem_vertexPackingPolytope_iff.mp ha with ⟨w₁, hw₁0, hw₁1, haeq⟩
  rcases mem_vertexPackingPolytope_iff.mp hb with ⟨w₂, hw₂0, hw₂1, hbeq⟩
  let S := indepSets G₁ ×ˢ indepSets G₂
  have hsum : ∑ p ∈ S, w₁ p.1 * w₂ p.2 = 1 := by
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_congr rfl fun I₁ _ => (Finset.mul_sum _ _ _).symm,
      ← Finset.sum_mul, hw₁1, hw₂1, mul_one]
  have hcm : S.centerMass (fun p => w₁ p.1 * w₂ p.2) (fun p => indVec (p.1 ∩ p.2)) =
      fun v => a v * b v := by
    funext v
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S]
    rw [Finset.sum_product]
    dsimp only
    simp_rw [indVec_inter, ← mul_assoc]
    rw [haeq v, hbeq v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I₂ _ => ?_
    ring
  rw [← hcm]
  refine Finset.centerMass_mem_convexHull S ?_ (by rw [hsum]; exact zero_lt_one) ?_
  · rintro ⟨I₁, I₂⟩ hp
    rw [Finset.mem_product] at hp
    exact mul_nonneg (hw₁0 I₁ hp.1) (hw₂0 I₂ hp.2)
  · rintro ⟨I₁, I₂⟩ hp
    rw [Finset.mem_product, mem_indepSets, mem_indepSets] at hp
    exact ⟨I₁ ∩ I₂, IsIndepSet.inter_union hp.1 hp.2, rfl⟩

end HypergraphPolytope

section KornerEntropy

/-- Positivity of `a` on the support of `P`. -/
def PosOnSupport {V : Type*} (P_prob a : V → ℝ) : Prop :=
  ∀ v, 0 < P_prob v → 0 < a v

/-- Set of packing-polytope objective values `∑_v P(v) log₂(1 / a(v))` over `a ∈ VP(G)` strictly
positive on the support of `P`. -/
def entropyCandidateSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) : Set ℝ :=
  { x : ℝ | ∃ a : V → ℝ, a ∈ vertexPackingPolytope G ∧ PosOnSupport P.prob a ∧
    x = ∑ v : V, P.prob v * Real.logb 2 (1 / a v) }

/-- The entropy candidate set is always nonempty (witnessed by `a = P.prob`). -/
theorem entropyCandidateSet_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) :
    (entropyCandidateSet G P).Nonempty :=
  ⟨shannonEntropy P, P.prob, finDist_mem_vertexPackingPolytope G P, fun _ hv => hv,
    shannonEntropy_eq_sum_logb_inv P⟩

/-- Every element of `entropyCandidateSet G P` is nonnegative. -/
theorem entropyCandidateSet_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {P : FinDist V} {x : ℝ} (hx : x ∈ entropyCandidateSet G P) :
    0 ≤ x := by
  rcases hx with ⟨a, haVP, hpos, rfl⟩
  refine Finset.sum_nonneg fun v _ => ?_
  rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
  · simp [← hv0]
  · have havpos : 0 < a v := hpos v hvpos
    have havle1 : a v ≤ 1 := vertexPackingPolytope_le_one haVP v
    have hinv1 : 1 ≤ 1 / a v := (one_le_div havpos).mpr havle1
    exact mul_nonneg hvpos.le (Real.logb_nonneg one_lt_two hinv1)

/-- `entropyCandidateSet G P` is bounded below by `0`. -/
theorem entropyCandidateSet_bddBelow {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) :
    BddBelow (entropyCandidateSet G P) :=
  ⟨0, fun _ hx => entropyCandidateSet_nonneg hx⟩

/-- Korner hypergraph entropy `H(G, P) = inf_{a ∈ VP(G), supp(P) ⊆ supp(a)} ∑ P(v) log₂(1/a(v))`. -/
noncomputable def hypergraphEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) : ℝ :=
  sInf (entropyCandidateSet G P)

/-- Convenient upper-bound introduction rule for `hypergraphEntropy G P`. -/
theorem hypergraphEntropy_le_of_mem_VP {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {P : FinDist V} {a : V → ℝ}
    (ha : a ∈ vertexPackingPolytope G) (hpos : PosOnSupport P.prob a) :
    hypergraphEntropy G P ≤ ∑ v : V, P.prob v * Real.logb 2 (1 / a v) :=
  csInf_le (entropyCandidateSet_bddBelow G P) ⟨a, ha, hpos, rfl⟩

/-- Convenient lower-bound introduction rule for `hypergraphEntropy G P`. -/
theorem le_hypergraphEntropy {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {P : FinDist V} {c : ℝ}
    (hc : ∀ a, a ∈ vertexPackingPolytope G → PosOnSupport P.prob a →
      c ≤ ∑ v : V, P.prob v * Real.logb 2 (1 / a v)) :
    c ≤ hypergraphEntropy G P := by
  refine le_csInf (entropyCandidateSet_nonempty G P) ?_
  rintro x ⟨a, ha, hpos, rfl⟩
  exact hc a ha hpos

/-- Korner hypergraph entropy is nonnegative. -/
theorem hypergraphEntropy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) :
    0 ≤ hypergraphEntropy G P :=
  le_hypergraphEntropy fun _ ha hpos =>
    entropyCandidateSet_nonneg ⟨_, ha, hpos, rfl⟩

/-- Korner hypergraph entropy never exceeds Shannon entropy. -/
theorem hypergraphEntropy_le_shannonEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) :
    hypergraphEntropy G P ≤ shannonEntropy P := by
  rw [shannonEntropy_eq_sum_logb_inv]
  exact hypergraphEntropy_le_of_mem_VP (finDist_mem_vertexPackingPolytope G P) fun _ hv => hv

/-- Monotonicity of hypergraph entropy with respect to adding hyperedges. -/
theorem hypergraphEntropy_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : Hypergraph V} (hle : G₁ ≤ G₂) (P : FinDist V) :
    hypergraphEntropy G₁ P ≤ hypergraphEntropy G₂ P := by
  refine le_hypergraphEntropy fun a ha hpos => ?_
  exact hypergraphEntropy_le_of_mem_VP (vertexPackingPolytope_mono hle ha) hpos

/-- Hypergraph entropy of the empty hypergraph is `0`. -/
@[simp] theorem hypergraphEntropy_empty {V : Type*} [Fintype V] [DecidableEq V]
    (P : FinDist V) :
    hypergraphEntropy (Hypergraph.empty V) P = 0 := by
  refine le_antisymm ?_ (hypergraphEntropy_nonneg _ _)
  have huniv : IsIndepSet (Hypergraph.empty V) Finset.univ := fun e he =>
    (Finset.notMem_empty e he).elim
  have ha : indVec (Finset.univ : Finset V) ∈ vertexPackingPolytope (Hypergraph.empty V) :=
    indVec_mem_vertexPackingPolytope huniv
  have hle := hypergraphEntropy_le_of_mem_VP ha (P := P) fun v _ => by simp [indVec]
  simpa [indVec] using hle

/-- Exact subadditivity of Korner hypergraph entropy under hyperedge union:
`H(G₁ ∪ G₂, P) ≤ H(G₁, P) + H(G₂, P)`. -/
theorem hypergraphEntropy_union_le {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : Hypergraph V) (P : FinDist V) :
    hypergraphEntropy (G₁.union G₂) P ≤
      hypergraphEntropy G₁ P + hypergraphEntropy G₂ P := by
  have hpair : ∀ x ∈ entropyCandidateSet G₁ P, ∀ y ∈ entropyCandidateSet G₂ P,
      hypergraphEntropy (G₁.union G₂) P ≤ x + y := by
    rintro x ⟨a, haVP, hapos, rfl⟩ y ⟨b, hbVP, hbpos, rfl⟩
    have habVP : (fun v => a v * b v) ∈ vertexPackingPolytope (G₁.union G₂) :=
      vertexPackingPolytope_mul_mem_union haVP hbVP
    have habpos : PosOnSupport P.prob (fun v => a v * b v) :=
      fun v hv => mul_pos (hapos v hv) (hbpos v hv)
    have hle := hypergraphEntropy_le_of_mem_VP habVP habpos
    have hsum : ∑ v : V, P.prob v * Real.logb 2 (1 / (a v * b v)) =
        (∑ v : V, P.prob v * Real.logb 2 (1 / a v)) +
        ∑ v : V, P.prob v * Real.logb 2 (1 / b v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : P.prob v = 0
      · simp [hv]
      · have hvpos : 0 < P.prob v := lt_of_le_of_ne (P.nonneg v) (Ne.symm hv)
        have ha0 : a v ≠ 0 := (hapos v hvpos).ne'
        have hb0 : b v ≠ 0 := (hbpos v hvpos).ne'
        have h1 : 1 / (a v * b v) = (1 / a v) * (1 / b v) := by ring
        rw [h1, Real.logb_mul (one_div_ne_zero ha0) (one_div_ne_zero hb0)]
        ring
    exact hle.trans_eq hsum
  have h1 : ∀ x ∈ entropyCandidateSet G₁ P,
      hypergraphEntropy (G₁.union G₂) P - x ≤ hypergraphEntropy G₂ P := by
    intro x hx
    refine le_csInf (entropyCandidateSet_nonempty G₂ P) ?_
    intro y hy
    linarith [hpair x hx y hy]
  have h2 : hypergraphEntropy (G₁.union G₂) P - hypergraphEntropy G₂ P ≤
      hypergraphEntropy G₁ P := by
    refine le_csInf (entropyCandidateSet_nonempty G₁ P) ?_
    intro x hx
    linarith [h1 x hx]
  linarith

/-- Finite subadditivity of Korner hypergraph entropy over any finset of hypergraphs. -/
theorem hypergraphEntropy_biUnion_le {V ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] (s : Finset ι) (G : ι → Hypergraph V) (P : FinDist V) :
    hypergraphEntropy (Hypergraph.biUnion s G) P ≤ ∑ i ∈ s, hypergraphEntropy (G i) P := by
  induction s using Finset.induction_on with
  | empty =>
    have hem : Hypergraph.biUnion (∅ : Finset ι) G = Hypergraph.empty V := by
      ext e; simp [Hypergraph.biUnion, Hypergraph.empty]
    simp [hem]
  | insert a s ha ih =>
    have hun : Hypergraph.biUnion (insert a s) G = (G a).union (Hypergraph.biUnion s G) := by
      ext e; simp [Hypergraph.biUnion, Hypergraph.union]
    rw [hun, Finset.sum_insert ha]
    have hstep := hypergraphEntropy_union_le (G a) (Hypergraph.biUnion s G) P
    linarith

end KornerEntropy

section MutualInformationEquivalence

/-- A Markov channel from vertices `V` to independent sets of `G` satisfying `v ∈ I` almost
surely. -/
structure AdmissibleChannel {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) where
  -- Transition weight `W(v, I)` assigned to vertex `v` and independent set `I`.
  trans : V → Finset V → ℝ
  -- Transition weights are nonnegative.
  nonneg : ∀ v I, 0 ≤ trans v I
  -- For each vertex `v`, transition weights over `indepSets G` sum to `1`.
  row_sum_one : ∀ v, ∑ I ∈ indepSets G, trans v I = 1
  -- Positive transition weight requires `I` to be independent and contain `v`.
  supported_on_indep : ∀ v I, 0 < trans v I → I ∈ indepSets G ∧ v ∈ I

/-- Output marginal distribution `q(I) = ∑_v P(v) * W(v, I)` on independent sets of `G`. -/
noncomputable def AdmissibleChannel.outMarginal {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} (W : AdmissibleChannel G) (P : FinDist V) (I : Finset V) : ℝ :=
  ∑ v : V, P.prob v * W.trans v I

/-- Mutual information `I(X ; Y)` induced by `P` and channel `W`. -/
noncomputable def channelMutualInfo {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} (P : FinDist V) (W : AdmissibleChannel G) : ℝ :=
  ∑ v : V, ∑ I ∈ indepSets G,
    (P.prob v * W.trans v I) * Real.logb 2 (W.trans v I / W.outMarginal P I)

/-- Korner's mutual-information definition of hypergraph entropy:
`inf_{X ~ P, X ∈ Y ∈ IS(G)} I(X ; Y)`. -/
noncomputable def mutualInfoHypergraphEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) : ℝ :=
  sInf { x : ℝ | ∃ W : AdmissibleChannel G, x = channelMutualInfo P W }

/-- Every hypergraph has a deterministic singleton channel `v ↦ {v}`. -/
def singletonChannel {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) : AdmissibleChannel G where
  trans v I := if I = ({v} : Finset V) then 1 else 0
  nonneg v I := by split_ifs <;> norm_num
  row_sum_one v := by
    have hmem : ({v} : Finset V) ∈ indepSets G :=
      mem_indepSets.mpr (isIndepSet_singleton G v)
    simp [hmem]
  supported_on_indep v I hpos := by
    have hI : I = {v} := by
      by_contra hne
      simp [hne] at hpos
    subst hI
    exact ⟨mem_indepSets.mpr (isIndepSet_singleton G v), Finset.mem_singleton_self v⟩

/-- Helper lemma: the output marginal of an admissible channel is nonnegative and sums to `1` over
`indepSets G`. -/
private lemma outMarginal_nonneg_sum_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} (W : AdmissibleChannel G) (P : FinDist V) :
    (∀ I, 0 ≤ W.outMarginal P I) ∧ (∑ I ∈ indepSets G, W.outMarginal P I = 1) := by
  refine ⟨fun I => Finset.sum_nonneg fun v _ => mul_nonneg (P.nonneg v) (W.nonneg v I), ?_⟩
  calc
    ∑ I ∈ indepSets G, W.outMarginal P I
        = ∑ I ∈ indepSets G, ∑ v : V, P.prob v * W.trans v I := rfl
    _ = ∑ v : V, ∑ I ∈ indepSets G, P.prob v * W.trans v I := Finset.sum_comm
    _ = ∑ v : V, P.prob v * ∑ I ∈ indepSets G, W.trans v I := by
          refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ v : V, P.prob v := by simp [W.row_sum_one]
    _ = 1 := P.sum_one

/-- Equivalence between `hypergraphEntropy` (vertex-packing polytope) and
`mutualInfoHypergraphEntropy` (Korner's mutual-information definition). -/
theorem hypergraphEntropy_eq_mutualInfoHypergraphEntropy
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V) :
    hypergraphEntropy G P = mutualInfoHypergraphEntropy G P := by
  have hlower : ∀ W : AdmissibleChannel G, hypergraphEntropy G P ≤ channelMutualInfo P W := by
    intro W
    obtain ⟨hq0, hq1⟩ := outMarginal_nonneg_sum_one W P
    let q := W.outMarginal P
    let a : V → ℝ := fun v => ∑ I ∈ indepSets G, q I * indVec I v
    have haVP : a ∈ vertexPackingPolytope G :=
      mem_vertexPackingPolytope_iff.mpr ⟨q, fun I _ => hq0 I, hq1, fun _ => rfl⟩
    have ha_eq_filter : ∀ v, a v = ∑ I ∈ indepSets G with v ∈ I, q I := by
      intro v
      simp only [a, indVec, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
    have hapos : PosOnSupport P.prob a := by
      intro v hv
      have hex : ∃ I ∈ indepSets G, 0 < W.trans v I := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ I ∈ indepSets G, W.trans v I ≤ 0 :=
          Finset.sum_nonpos fun I hI => hnone I hI
        linarith [W.row_sum_one v]
      rcases hex with ⟨I, hI, hWI⟩
      have hvI : v ∈ I := (W.supported_on_indep v I hWI).2
      have hqI : 0 < q I :=
        lt_of_lt_of_le (mul_pos hv hWI)
          (Finset.single_le_sum (fun u _ => mul_nonneg (P.nonneg u) (W.nonneg u I))
            (Finset.mem_univ v))
      have ha_ge : q I ≤ a v := by
        rw [ha_eq_filter]
        exact Finset.single_le_sum (fun J _ => hq0 J) (Finset.mem_filter.mpr ⟨hI, hvI⟩)
      exact lt_of_lt_of_le hqI ha_ge
    have hpt : ∀ v, 0 < P.prob v →
        P.prob v * Real.logb 2 (1 / a v) ≤
          ∑ I ∈ indepSets G,
            (P.prob v * W.trans v I) * Real.logb 2 (W.trans v I / q I) := by
      intro v hv
      have havpos : 0 < a v := hapos v hv
      let qv : Finset V → ℝ := fun I => if v ∈ I then q I / a v else 0
      have hqv0 : ∀ I : indepSets G, 0 ≤ qv I.1 := by
        intro I
        dsimp [qv]
        split_ifs
        · exact div_nonneg (hq0 I.1) havpos.le
        · exact le_rfl
      have hqv1 : ∑ I : indepSets G, qv I.1 = 1 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (indepSets G) qv]
        simp only [qv, ← Finset.sum_filter, ← Finset.sum_div, ← ha_eq_filter v]
        exact div_self havpos.ne'
      have hw1 : ∑ I : indepSets G, W.trans v I.1 = 1 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (indepSets G) (W.trans v)]
        exact W.row_sum_one v
      have hdom : ∀ I : indepSets G, 0 < W.trans v I.1 → 0 < qv I.1 := by
        intro I hWI
        have hvI : v ∈ I.1 := (W.supported_on_indep v I.1 hWI).2
        have hqI : 0 < q I.1 :=
          lt_of_lt_of_le (mul_pos hv hWI)
            (Finset.single_le_sum (fun u _ => mul_nonneg (P.nonneg u) (W.nonneg u I.1))
              (Finset.mem_univ v))
        dsimp [qv]
        simp only [hvI, ↓reduceIte]
        exact div_pos hqI havpos
      have hgibbs := klDiv_nonneg (fun I : indepSets G => W.trans v I.1)
        (fun I : indepSets G => qv I.1)
        (fun I => W.nonneg v I.1) hqv0 hdom (by rw [hw1, hqv1])
      rw [klDiv, Finset.univ_eq_attach,
        Finset.sum_attach (indepSets G) (fun I => W.trans v I * Real.logb 2 (W.trans v I / qv I))]
        at hgibbs
      have hsplit : ∑ I ∈ indepSets G, W.trans v I * Real.logb 2 (W.trans v I / qv I) =
          (∑ I ∈ indepSets G, W.trans v I * Real.logb 2 (W.trans v I / q I)) -
            Real.logb 2 (1 / a v) := by
        have hterm : ∑ I ∈ indepSets G, W.trans v I * Real.logb 2 (W.trans v I / qv I) =
            ∑ I ∈ indepSets G, (W.trans v I * Real.logb 2 (W.trans v I / q I) -
              W.trans v I * Real.logb 2 (1 / a v)) := by
          refine Finset.sum_congr rfl fun I hI => ?_
          by_cases hWz : W.trans v I = 0
          · simp [hWz]
          · have hWpos : 0 < W.trans v I :=
              lt_of_le_of_ne (W.nonneg v I) (Ne.symm hWz)
            have hvI : v ∈ I := (W.supported_on_indep v I hWpos).2
            have hqI : 0 < q I :=
              lt_of_lt_of_le (mul_pos hv hWpos)
                (Finset.single_le_sum (fun u _ => mul_nonneg (P.nonneg u) (W.nonneg u I))
                  (Finset.mem_univ v))
            have hqv_eq : qv I = q I / a v := by simp [qv, hvI]
            have hfrac : W.trans v I / qv I = (W.trans v I / q I) * (1 / (1 / a v)) := by
              rw [hqv_eq]
              field_simp [hqI.ne', havpos.ne']
            rw [hfrac, one_div_one_div,
              Real.logb_mul (div_pos hWpos hqI).ne' havpos.ne', one_div, Real.logb_inv]
            ring
        rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, W.row_sum_one v, one_mul]
      rw [hsplit] at hgibbs
      have hmul := mul_le_mul_of_nonneg_left hgibbs hv.le
      rw [mul_zero, mul_sub, Finset.mul_sum] at hmul
      have hmatch : ∑ I ∈ indepSets G, P.prob v * (W.trans v I * Real.logb 2 (W.trans v I / q I)) =
          ∑ I ∈ indepSets G, (P.prob v * W.trans v I) * Real.logb 2 (W.trans v I / q I) := by
        refine Finset.sum_congr rfl fun I _ => by ring
      rw [hmatch] at hmul
      linarith
    have hsum_le : ∑ v : V, P.prob v * Real.logb 2 (1 / a v) ≤ channelMutualInfo P W := by
      refine Finset.sum_le_sum fun v _ => ?_
      rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
      · simp [← hv0]
      · exact hpt v hvpos
    exact (hypergraphEntropy_le_of_mem_VP haVP hapos).trans hsum_le
  have hupper : ∀ x ∈ entropyCandidateSet G P, mutualInfoHypergraphEntropy G P ≤ x := by
    rintro x ⟨a, haVP, hapos, rfl⟩
    rcases mem_vertexPackingPolytope_iff.mp haVP with ⟨q, hq0, hq1, haeq⟩
    let W : AdmissibleChannel G :=
      { trans := fun v I =>
          if 0 < P.prob v then (if I ∈ indepSets G ∧ v ∈ I then q I / a v else 0)
          else if I = ({v} : Finset V) then 1 else 0
        nonneg := fun v I => by
          split_ifs with hp hi
          · exact div_nonneg (hq0 I hi.1) (hapos v hp).le
          · exact le_rfl
          · exact zero_le_one
          · exact le_rfl
        row_sum_one := fun v => by
          by_cases hp : 0 < P.prob v
          · have havpos : 0 < a v := hapos v hp
            have hterm : ∑ I ∈ indepSets G,
                (if 0 < P.prob v then (if I ∈ indepSets G ∧ v ∈ I then q I / a v else 0)
                 else if I = ({v} : Finset V) then 1 else 0) =
                ∑ I ∈ indepSets G, (q I * indVec I v) / a v := by
              refine Finset.sum_congr rfl fun I hI => ?_
              by_cases hvI : v ∈ I
              · simp [hp, hI, hvI, indVec]
              · simp [hp, hvI, indVec]
            rw [hterm, ← Finset.sum_div, ← haeq v]
            exact div_self havpos.ne'
          · have hmem : ({v} : Finset V) ∈ indepSets G :=
              mem_indepSets.mpr (isIndepSet_singleton G v)
            have hterm : ∑ I ∈ indepSets G,
                (if 0 < P.prob v then (if I ∈ indepSets G ∧ v ∈ I then q I / a v else 0)
                 else if I = ({v} : Finset V) then 1 else 0) =
                ∑ I ∈ indepSets G, if I = ({v} : Finset V) then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun I _ => by simp [hp]
            rw [hterm, Finset.sum_ite_eq']
            simp [hmem]
        supported_on_indep := fun v I hpos => by
          by_cases hp : 0 < P.prob v
          · simp only [hp, ↓reduceIte] at hpos
            by_cases hi : I ∈ indepSets G ∧ v ∈ I
            · exact hi
            · simp only [hi, ↓reduceIte] at hpos
              exact False.elim (lt_irrefl 0 hpos)
          · simp only [hp, ↓reduceIte] at hpos
            have hI : I = {v} := by
              by_contra hne
              simp [hne] at hpos
            subst hI
            exact ⟨mem_indepSets.mpr (isIndepSet_singleton G v), Finset.mem_singleton_self v⟩ }
    obtain ⟨hq'0, hq'1⟩ := outMarginal_nonneg_sum_one W P
    let q' := W.outMarginal P
    have hq'_dom : ∀ I : indepSets G, 0 < q' I.1 → 0 < q I.1 := by
      intro I hqI
      have hex : ∃ v : V, 0 < P.prob v * W.trans v I.1 := by
        by_contra hnone
        push Not at hnone
        have hle0 : q' I.1 ≤ 0 := Finset.sum_nonpos fun v _ => hnone v
        linarith
      rcases hex with ⟨v, hv⟩
      have hPv : 0 < P.prob v := by
        by_contra hle
        push Not at hle
        have h0 : P.prob v = 0 := le_antisymm hle (P.nonneg v)
        simp [h0] at hv
      have hWI : 0 < W.trans v I.1 := by
        by_contra hle
        push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (P.nonneg v) hle
        linarith
      have hvI : v ∈ I.1 := (W.supported_on_indep v I.1 hWI).2
      have hWeq : W.trans v I.1 = q I.1 / a v := by
        simp [W, hPv, I.2, hvI]
      rw [hWeq] at hWI
      by_contra hqle
      push Not at hqle
      have := div_nonpos_of_nonpos_of_nonneg hqle (hapos v hPv).le
      linarith
    have hsum_eq : ∑ I : indepSets G, q I.1 ≤ ∑ I : indepSets G, q' I.1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (indepSets G) q,
        Finset.sum_attach (indepSets G) q', hq1, hq'1]
    have hkl_ge : 0 ≤ klDiv (fun I : indepSets G => q' I.1) (fun I : indepSets G => q I.1) :=
      klDiv_nonneg _ _ (fun I => hq'0 I.1) (fun I => hq0 I.1 I.2) hq'_dom hsum_eq
    have hmi_eq : channelMutualInfo P W =
        (∑ v : V, P.prob v * Real.logb 2 (1 / a v)) -
          klDiv (fun I : indepSets G => q' I.1) (fun I : indepSets G => q I.1) := by
      unfold channelMutualInfo
      have hsplit : ∑ v : V, ∑ I ∈ indepSets G,
          (P.prob v * W.trans v I) * Real.logb 2 (W.trans v I / q' I) =
          ∑ v : V, ∑ I ∈ indepSets G,
            ((P.prob v * W.trans v I) * Real.logb 2 (1 / a v) -
              (P.prob v * W.trans v I) * Real.logb 2 (q' I / q I)) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun I hI => ?_
        by_cases hpwi : P.prob v * W.trans v I = 0
        · simp [hpwi]
        · have hpwi_pos : 0 < P.prob v * W.trans v I :=
            lt_of_le_of_ne (mul_nonneg (P.nonneg v) (W.nonneg v I)) (Ne.symm hpwi)
          have hPv : 0 < P.prob v := by
            by_contra hle
            push Not at hle
            have h0 : P.prob v = 0 := le_antisymm hle (P.nonneg v)
            simp [h0] at hpwi_pos
          have hWI : 0 < W.trans v I := by
            by_contra hle
            push Not at hle
            have := mul_nonpos_of_nonneg_of_nonpos hPv.le hle
            linarith
          have hvI : v ∈ I := (W.supported_on_indep v I hWI).2
          have hWeq : W.trans v I = q I / a v := by simp [W, hPv, hI, hvI]
          have hqI : 0 < q I := by
            by_contra hle
            push Not at hle
            have : q I / a v ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (hapos v hPv).le
            linarith
          have hq'I : 0 < q' I :=
            lt_of_lt_of_le hpwi_pos
              (Finset.single_le_sum (fun u _ => mul_nonneg (P.nonneg u) (W.nonneg u I))
                (Finset.mem_univ v))
          have hfrac : W.trans v I / q' I = (1 / a v) / (q' I / q I) := by
            rw [hWeq]
            field_simp [(hapos v hPv).ne', hqI.ne', hq'I.ne']
          rw [hfrac, Real.logb_div (one_div_pos.mpr (hapos v hPv)).ne'
            (div_pos hq'I hqI).ne']
          ring
      have hsplit2 :
          ∑ v : V, ∑ I ∈ indepSets G,
            ((P.prob v * W.trans v I) * Real.logb 2 (1 / a v) -
              (P.prob v * W.trans v I) * Real.logb 2 (q' I / q I)) =
          (∑ v : V, ∑ I ∈ indepSets G, (P.prob v * W.trans v I) * Real.logb 2 (1 / a v)) -
            ∑ v : V, ∑ I ∈ indepSets G, (P.prob v * W.trans v I) * Real.logb 2 (q' I / q I) := by
        simp_rw [Finset.sum_sub_distrib]
      rw [hsplit, hsplit2]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        have h1 : ∀ I ∈ indepSets G, (P.prob v * W.trans v I) * Real.logb 2 (1 / a v) =
            W.trans v I * (P.prob v * Real.logb 2 (1 / a v)) := fun I _ => by ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, W.row_sum_one v, one_mul]
      · rw [Finset.sum_comm, klDiv, Finset.univ_eq_attach,
          Finset.sum_attach (indepSets G) (fun I => q' I * Real.logb 2 (q' I / q I))]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_mul]
        rfl
    have hmi_le : channelMutualInfo P W ≤ ∑ v : V, P.prob v * Real.logb 2 (1 / a v) := by
      linarith
    have hbdd : BddBelow { y : ℝ | ∃ W' : AdmissibleChannel G, y = channelMutualInfo P W' } :=
      ⟨0, by
        rintro y ⟨W', rfl⟩
        have hge := hlower W'
        have h0 := hypergraphEntropy_nonneg G P
        linarith⟩
    have hmin : mutualInfoHypergraphEntropy G P ≤ channelMutualInfo P W :=
      csInf_le hbdd ⟨W, rfl⟩
    exact hmin.trans hmi_le
  have hmi_ne : { y : ℝ | ∃ W' : AdmissibleChannel G, y = channelMutualInfo P W' }.Nonempty :=
    ⟨channelMutualInfo P (singletonChannel G), singletonChannel G, rfl⟩
  exact le_antisymm (le_csInf hmi_ne (by rintro y ⟨W, rfl⟩; exact hlower W))
    (le_csInf (entropyCandidateSet_nonempty G P) hupper)

end MutualInformationEquivalence

section CompleteAndTuranHypergraphs

/-- The complete `k`-uniform hypergraph `K_n^{(k)}` on `V` (`2 ≤ k`). -/
def Hypergraph.completeKHypergraph (V : Type*) [Fintype V] [DecidableEq V]
    (k : ℕ) (hk : 2 ≤ k) : Hypergraph V where
  edges := Finset.univ.powersetCard k
  edge_nontrivial e he := by
    rw [Finset.mem_powersetCard] at he
    rw [he.2]
    exact hk

/-- The complete graph `K_n` on `V`. -/
def Hypergraph.completeGraph (V : Type*) [Fintype V] [DecidableEq V] : Hypergraph V :=
  Hypergraph.completeKHypergraph V 2 le_rfl

/-- Independent sets of `K_n^{(k)}` are precisely vertex sets of cardinality `≤ k - 1`. -/
theorem isIndepSet_completeKHypergraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) {I : Finset V} :
    IsIndepSet (Hypergraph.completeKHypergraph V k hk) I ↔ I.card ≤ k - 1 := by
  constructor
  · intro hI
    by_contra hlt
    push Not at hlt
    have hkI : k ≤ I.card := by omega
    obtain ⟨e, heI, hecard⟩ := Finset.exists_subset_card_eq hkI
    have hemem : e ∈ (Hypergraph.completeKHypergraph V k hk).edges := by
      simp [Hypergraph.completeKHypergraph, Finset.mem_powersetCard, hecard]
    exact hI e hemem heI
  · intro hI e he hsub
    simp only [Hypergraph.completeKHypergraph, Finset.mem_powersetCard] at he
    have hle := Finset.card_le_card hsub
    rw [he.2] at hle
    omega

/-- General independence-number lower bound: if every independent set of `G` has size at most `α`
(`1 ≤ α`), then `H(G, P) ≥ H(P) - log₂ α`. -/
theorem hypergraphEntropy_ge_of_indepCard_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {α : ℝ} (hα1 : 1 ≤ α)
    (hα : ∀ I : Finset V, IsIndepSet G I → (I.card : ℝ) ≤ α) (P : FinDist V) :
    shannonEntropy P - Real.logb 2 α ≤ hypergraphEntropy G P := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  refine le_hypergraphEntropy fun a ha hpos => ?_
  let q : V → ℝ := fun v => a v / α
  have hq0 : ∀ v, 0 ≤ q v := fun v =>
    div_nonneg (vertexPackingPolytope_nonneg ha v) hαpos.le
  have hqsum : ∑ v : V, q v ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one hαpos).mpr (vertexPackingPolytope_sum_le_of_indepCard_le hα ha)
  have hdom : ∀ v, 0 < P.prob v → 0 < q v := fun v hv => div_pos (hpos v hv) hαpos
  have hkl := klDiv_nonneg P.prob q P.nonneg hq0 hdom (by rw [P.sum_one]; exact hqsum)
  have hexpand : klDiv P.prob q =
      (∑ v : V, P.prob v * Real.logb 2 (1 / a v)) - shannonEntropy P + Real.logb 2 α := by
    rw [shannonEntropy_eq_sum_logb_inv, klDiv]
    have hterm : ∑ v : V, P.prob v * Real.logb 2 (P.prob v / q v) =
        ∑ v : V, (P.prob v * Real.logb 2 (1 / a v) -
          P.prob v * Real.logb 2 (1 / P.prob v) + P.prob v * Real.logb 2 α) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : P.prob v = 0
      · simp [hv]
      · have hvpos : 0 < P.prob v := lt_of_le_of_ne (P.nonneg v) (Ne.symm hv)
        have havpos : 0 < a v := hpos v hvpos
        have hfrac : P.prob v / q v = ((1 / a v) * α) / (1 / P.prob v) := by
          dsimp [q]
          field_simp [havpos.ne', hαpos.ne', hvpos.ne']
        rw [hfrac, Real.logb_div (mul_pos (one_div_pos.mpr havpos) hαpos).ne'
          (one_div_pos.mpr hvpos).ne',
          Real.logb_mul (one_div_pos.mpr havpos).ne' hαpos.ne']
        ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one,
      one_mul]
  linarith

/-- Uniform distribution lower bound under bounded independence number: if every independent set of
`G` has size at most `α` (`1 ≤ α`), then `H(G, U) ≥ log₂(|V| / α)`. -/
theorem hypergraphEntropy_uniform_ge_of_indepCard_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : Hypergraph V} {α : ℝ} (hα1 : 1 ≤ α)
    (hα : ∀ I : Finset V, IsIndepSet G I → (I.card : ℝ) ≤ α) :
    Real.logb 2 ((Fintype.card V : ℝ) / α) ≤ hypergraphEntropy G (FinDist.uniform V) := by
  have hge := hypergraphEntropy_ge_of_indepCard_le hα1 hα (FinDist.uniform V)
  rw [shannonEntropy_uniform] at hge
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  rwa [← Real.logb_div hcard hαpos.ne'] at hge

/-- Turan-complement hypergraph entropy bound: if every `(α + 1)`-subset of `V` contains an edge of
`G` (`1 ≤ α`), then every independent set has size at most `α`, so
`H(G, U) ≥ log₂(|V| / α)`. -/
theorem hypergraphEntropy_ge_of_turanComplement {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : Hypergraph V} {α : ℕ} (hα : 1 ≤ α)
    (hturan : ∀ S : Finset V, S.card = α + 1 → ∃ e ∈ G.edges, e ⊆ S) :
    Real.logb 2 ((Fintype.card V : ℝ) / (α : ℝ)) ≤ hypergraphEntropy G (FinDist.uniform V) := by
  have hcard_le : ∀ I : Finset V, IsIndepSet G I → (I.card : ℝ) ≤ (α : ℝ) := by
    intro I hI
    have hI_nat : I.card ≤ α := by
      by_contra hlt
      push Not at hlt
      obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hlt
      obtain ⟨e, heG, heS⟩ := hturan S hScard
      exact hI e heG (heS.trans hSI)
    exact_mod_cast hI_nat
  have hα1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  exact hypergraphEntropy_uniform_ge_of_indepCard_le hα1 hcard_le

/-- Complete `k`-uniform hypergraph lower bound for any distribution `P`:
`H(K_n^{(k)}, P) ≥ H(P) - log₂(k - 1)`. -/
theorem hypergraphEntropy_completeKHypergraph_ge {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) (P : FinDist V) :
    shannonEntropy P - Real.logb 2 (k - 1 : ℝ) ≤
      hypergraphEntropy (Hypergraph.completeKHypergraph V k hk) P := by
  have hk1 : (1 : ℝ) ≤ (k - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hα : ∀ I : Finset V, IsIndepSet (Hypergraph.completeKHypergraph V k hk) I →
      (I.card : ℝ) ≤ (k - 1 : ℝ) := by
    intro I hI
    have hnat : I.card ≤ k - 1 := (isIndepSet_completeKHypergraph_iff hk).mp hI
    have hcast : (I.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  exact hypergraphEntropy_ge_of_indepCard_le hk1 hα P

/-- Exact evaluation on any complete graph: `H(K_n, P) = H(P)` for every `P`. -/
theorem hypergraphEntropy_completeGraph_eq_shannonEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (P : FinDist V) :
    hypergraphEntropy (Hypergraph.completeGraph V) P = shannonEntropy P := by
  refine le_antisymm (hypergraphEntropy_le_shannonEntropy _ _) ?_
  have hge := hypergraphEntropy_completeKHypergraph_ge (V := V) (k := 2) le_rfl P
  have heq : Hypergraph.completeKHypergraph V 2 le_rfl = Hypergraph.completeGraph V := rfl
  rw [heq] at hge
  norm_num at hge
  exact hge

/-- Exact uniform evaluation on the complete graph: `H(K_n, U) = log₂ |V|`. -/
theorem hypergraphEntropy_completeGraph_uniform (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] :
    hypergraphEntropy (Hypergraph.completeGraph V) (FinDist.uniform V) =
      Real.logb 2 (Fintype.card V) := by
  rw [hypergraphEntropy_completeGraph_eq_shannonEntropy, shannonEntropy_uniform]

/-- Exact uniform evaluation on the complete `k`-uniform hypergraph (`2 ≤ k ≤ |V|`):
`H(K_n^{(k)}, U) = log₂(|V| / (k - 1))`. -/
theorem hypergraphEntropy_completeKHypergraph_uniform (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    hypergraphEntropy (Hypergraph.completeKHypergraph V k hk) (FinDist.uniform V) =
      Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlower : Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) ≤
      hypergraphEntropy (Hypergraph.completeKHypergraph V k hk) (FinDist.uniform V) := by
    have hge := hypergraphEntropy_completeKHypergraph_ge hk (FinDist.uniform V)
    rw [shannonEntropy_uniform, ← Real.logb_div hcard_pos.ne' hk1_pos.ne'] at hge
    exact hge
  refine le_antisymm ?_ hlower
  let F := (Finset.univ : Finset V).powersetCard (k - 1)
  have hFne : F.Nonempty := by
    have hm : k - 1 ≤ Fintype.card V := by omega
    rcases Finset.exists_subset_card_eq hm with ⟨S, _, hS⟩
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
  have hFcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
  let w : Finset V → ℝ := fun _ => (F.card : ℝ)⁻¹
  let a : V → ℝ := fun v => ∑ I ∈ F, w I * indVec I v
  have hwsum : ∑ I ∈ F, w I = 1 := by
    dsimp only [w]
    simp [Finset.sum_const, nsmul_eq_mul, hFcard_pos.ne']
  have hcm : F.centerMass w indVec = a := by
    funext v
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a]
  have haVP : a ∈ vertexPackingPolytope (Hypergraph.completeKHypergraph V k hk) := by
    rw [← hcm]
    refine Finset.centerMass_mem_convexHull F
      (fun _ _ => inv_nonneg.mpr hFcard_pos.le)
      (by rw [hwsum]; exact zero_lt_one) ?_
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    exact ⟨I, (isIndepSet_completeKHypergraph_iff hk).mpr (le_of_eq hI.2), rfl⟩
  have ha_symm : ∀ u v : V, a u = a v := by
    intro u v
    let σ : Equiv.Perm V := Equiv.swap u v
    have hbij : F.image (Finset.map σ.toEmbedding) = F := by
      ext J
      simp only [Finset.mem_image, F, Finset.mem_powersetCard]
      constructor
      · rintro ⟨I, ⟨_, hIc⟩, rfl⟩
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hIc]⟩
      · rintro ⟨_, hJc⟩
        refine ⟨J.map σ.symm.toEmbedding, ⟨Finset.subset_univ _, by rw [Finset.card_map, hJc]⟩, ?_⟩
        ext x
        simp [σ]
    have hinj : ∀ I ∈ F, ∀ I' ∈ F,
        I.map σ.toEmbedding = I'.map σ.toEmbedding → I = I' := by
      intro I _ I' _ hEq
      ext x
      have hx : σ x ∈ I.map σ.toEmbedding ↔ σ x ∈ I'.map σ.toEmbedding := by rw [hEq]
      simpa using hx
    have hsum_eq : ∑ I ∈ F, indVec I v = ∑ I ∈ F, indVec I u := by
      calc
        ∑ I ∈ F, indVec I v
            = ∑ J ∈ F.image (Finset.map σ.toEmbedding), indVec J v := by rw [hbij]
        _ = ∑ I ∈ F, indVec (I.map σ.toEmbedding) v := Finset.sum_image hinj
        _ = ∑ I ∈ F, indVec I u := by
            refine Finset.sum_congr rfl fun I _ => ?_
            simp only [indVec, Finset.mem_map, Equiv.toEmbedding_apply]
            have hiff : (∃ x ∈ I, σ x = v) ↔ u ∈ I := by
              constructor
              · rintro ⟨x, hxI, hxv⟩
                have hx' : x = σ.symm v := by rw [← hxv]; simp
                have hsv : σ.symm v = u := by simp [σ]
                rwa [hx', hsv] at hxI
              · intro hu
                exact ⟨u, hu, by simp [σ]⟩
            simp [hiff]
    simp only [a, w, ← Finset.mul_sum]
    exact congrArg (fun t => (F.card : ℝ)⁻¹ * t) hsum_eq.symm
  have ha_sum : ∑ v : V, a v = (k - 1 : ℝ) := by
    calc
      ∑ v : V, a v = ∑ v : V, ∑ I ∈ F, (F.card : ℝ)⁻¹ * indVec I v := rfl
      _ = ∑ I ∈ F, ∑ v : V, (F.card : ℝ)⁻¹ * indVec I v := Finset.sum_comm
      _ = ∑ I ∈ F, (F.card : ℝ)⁻¹ * (I.card : ℝ) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp [indVec]
      _ = ∑ _I ∈ F, (F.card : ℝ)⁻¹ * (k - 1 : ℝ) := by
          refine Finset.sum_congr rfl fun I hI => ?_
          rw [Finset.mem_powersetCard] at hI
          rw [hI.2, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      _ = (k - 1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hFcard_pos.ne', one_mul]
  have ha_val : ∀ v : V, a v = (k - 1 : ℝ) / (Fintype.card V : ℝ) := by
    intro v
    have hsum' : ∑ u : V, a v = (k - 1 : ℝ) := by
      calc
        ∑ u : V, a v = ∑ u : V, a u := Finset.sum_congr rfl fun u _ => ha_symm v u
        _ = (k - 1 : ℝ) := ha_sum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum'
    exact eq_div_of_mul_eq hcard_pos.ne' (by linarith)
  have hapos : PosOnSupport (FinDist.uniform V).prob a := by
    intro v _
    rw [ha_val v]
    exact div_pos hk1_pos hcard_pos
  have hle := hypergraphEntropy_le_of_mem_VP haVP hapos
  have heval : ∑ v : V, (FinDist.uniform V).prob v * Real.logb 2 (1 / a v) =
      Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) := by
    have hterm : ∀ v : V,
        (FinDist.uniform V).prob v * Real.logb 2 (1 / a v) =
          (Fintype.card V : ℝ)⁻¹ * Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) := by
      intro v
      rw [FinDist.uniform_prob, ha_val v, one_div_div]
    rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  exact hle.trans_eq heval

end CompleteAndTuranHypergraphs

section BipartiteAndKPartiteBounds

/-- Complete bipartite graph on disjoint sets `L` and `R` inside vertex type `V`. -/
def Hypergraph.bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (L R : Finset V) (hLR : Disjoint L R) : Hypergraph V where
  edges := (L ×ˢ R).image fun p => ({p.1, p.2} : Finset V)
  edge_nontrivial e he := by
    rcases Finset.mem_image.mp he with ⟨p, hmem, rfl⟩
    rw [Finset.mem_product] at hmem
    have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hLR hmem.1 (h ▸ hmem.2)
    rw [Finset.card_pair hne]

/-- Predicate asserting that `G` is a bipartite graph whose edges join `L` and `R`. -/
def IsBipartiteOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (L R : Finset V) : Prop :=
  Disjoint L R ∧ ∀ e ∈ G.edges, ∃ l ∈ L, ∃ r ∈ R, e = {l, r}

/-- A `BipartiteOn` graph is a subgraph of `Hypergraph.bipartite L R hLR`. -/
theorem IsBipartiteOn.le_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {L R : Finset V} (hB : IsBipartiteOn G L R) :
    G ≤ Hypergraph.bipartite L R hB.1 := by
  intro e he
  rcases hB.2 e he with ⟨l, hl, r, hr, rfl⟩
  exact Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩

/-- The complement of `L` is independent in `Hypergraph.bipartite L R hLR`. -/
theorem isIndepSet_bipartite_compl_left {V : Type*} [Fintype V] [DecidableEq V]
    (L R : Finset V) (hLR : Disjoint L R) :
    IsIndepSet (Hypergraph.bipartite L R hLR) Lᶜ := by
  intro e he hsub
  rcases Finset.mem_image.mp he with ⟨⟨l, r⟩, hmem, rfl⟩
  rw [Finset.mem_product] at hmem
  have hl : l ∈ Lᶜ := hsub (by simp)
  exact (Finset.mem_compl.mp hl) hmem.1

/-- The complement of `R` is independent in `Hypergraph.bipartite L R hLR`. -/
theorem isIndepSet_bipartite_compl_right {V : Type*} [Fintype V] [DecidableEq V]
    (L R : Finset V) (hLR : Disjoint L R) :
    IsIndepSet (Hypergraph.bipartite L R hLR) Rᶜ := by
  intro e he hsub
  rcases Finset.mem_image.mp he with ⟨⟨l, r⟩, hmem, rfl⟩
  rw [Finset.mem_product] at hmem
  have hr : r ∈ Rᶜ := hsub (by simp)
  exact (Finset.mem_compl.mp hr) hmem.2

/-- Exact Korner entropy of a complete bipartite graph:
`H(K_{L,R}, P) = P(L ∪ R) * h₂(P(L) / P(L ∪ R))` for every distribution `P`. -/
theorem hypergraphEntropy_bipartite_eq_binaryEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (L R : Finset V) (hLR : Disjoint L R) (P : FinDist V) :
    hypergraphEntropy (Hypergraph.bipartite L R hLR) P =
      P.weight (L ∪ R) * binaryEntropy (P.weight L / P.weight (L ∪ R)) := by
  set pL := P.weight L
  set pR := P.weight R
  set pLR := P.weight (L ∪ R)
  have hpLR_eq : pLR = pL + pR := P.weight_union_disjoint hLR
  have hpL0 : 0 ≤ pL := P.weight_nonneg L
  have hpR0 : 0 ≤ pR := P.weight_nonneg R
  have hpLR0 : 0 ≤ pLR := P.weight_nonneg (L ∪ R)
  have hupper : hypergraphEntropy (Hypergraph.bipartite L R hLR) P ≤
      pLR * binaryEntropy (pL / pLR) := by
    by_cases hpL_pos : 0 < pL
    · by_cases hpR_pos : 0 < pR
      · have hpLR_pos : 0 < pLR := by linarith
        let α := pL / pLR
        have hα0 : 0 < α := div_pos hpL_pos hpLR_pos
        have h1mα_eq : 1 - α = pR / pLR := by
          dsimp [α]
          field_simp [hpLR_pos.ne']
          linarith [hpLR_eq]
        have h1mα0 : 0 < 1 - α := by
          rw [h1mα_eq]
          exact div_pos hpR_pos hpLR_pos
        let a : V → ℝ := fun v => (1 - α) * indVec Lᶜ v + α * indVec Rᶜ v
        have haVP : a ∈ vertexPackingPolytope (Hypergraph.bipartite L R hLR) := by
          have hconv := (vertexPackingPolytope_convex (Hypergraph.bipartite L R hLR))
            (indVec_mem_vertexPackingPolytope (isIndepSet_bipartite_compl_left L R hLR))
            (indVec_mem_vertexPackingPolytope (isIndepSet_bipartite_compl_right L R hLR))
            h1mα0.le hα0.le (by ring)
          have ha_eq : (1 - α) • indVec Lᶜ + α • indVec Rᶜ = a := by
            funext v; simp [a]
          rwa [ha_eq] at hconv
        have haL : ∀ v ∈ L, a v = α := by
          intro v hv
          have hvR : v ∉ R := Finset.disjoint_left.mp hLR hv
          simp [a, indVec, hv, hvR]
        have haR : ∀ v ∈ R, a v = 1 - α := by
          intro v hv
          have hvL : v ∉ L := Finset.disjoint_right.mp hLR hv
          simp [a, indVec, hv, hvL]
        have haO : ∀ v ∉ L ∪ R, a v = 1 := by
          intro v hv
          rw [Finset.mem_union, not_or] at hv
          simp [a, indVec, hv.1, hv.2]
        have hapos : PosOnSupport P.prob a := by
          intro v _
          by_cases hvL : v ∈ L
          · rw [haL v hvL]; exact hα0
          · by_cases hvR : v ∈ R
            · rw [haR v hvR]; exact h1mα0
            · have hvLR : v ∉ L ∪ R := by simp [hvL, hvR]
              rw [haO v hvLR]; exact zero_lt_one
        have hle := hypergraphEntropy_le_of_mem_VP haVP hapos
        have hcalc : ∑ v : V, P.prob v * Real.logb 2 (1 / a v) =
            pLR * binaryEntropy (pL / pLR) := by
          have hsplit : ∑ v : V, P.prob v * Real.logb 2 (1 / a v) =
              ∑ v ∈ L ∪ R, P.prob v * Real.logb 2 (1 / a v) +
              ∑ v ∈ (L ∪ R)ᶜ, P.prob v * Real.logb 2 (1 / a v) :=
            (Finset.sum_add_sum_compl (L ∪ R) _).symm
          have hcompl0 : ∑ v ∈ (L ∪ R)ᶜ, P.prob v * Real.logb 2 (1 / a v) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            rw [haO v (Finset.mem_compl.mp hv)]
            simp
          rw [hsplit, hcompl0, add_zero, Finset.sum_union hLR]
          have hLterm : ∑ v ∈ L, P.prob v * Real.logb 2 (1 / a v) =
              pL * Real.logb 2 (1 / α) := by
            rw [← Finset.sum_congr rfl fun v hv => by rw [haL v hv]]
            rw [← Finset.sum_mul]
            rfl
          have hRterm : ∑ v ∈ R, P.prob v * Real.logb 2 (1 / a v) =
              pR * Real.logb 2 (1 / (1 - α)) := by
            rw [← Finset.sum_congr rfl fun v hv => by rw [haR v hv]]
            rw [← Finset.sum_mul]
            rfl
          rw [hLterm, hRterm, one_div, Real.logb_inv, one_div, Real.logb_inv]
          have hpL_eq : pL = pLR * α := by
            dsimp [α]; field_simp [hpLR_pos.ne']
          have hpR_eq : pR = pLR * (1 - α) := by
            rw [h1mα_eq]; field_simp [hpLR_pos.ne']
          have hbin : binaryEntropy (pL / pLR) =
              -(α * Real.logb 2 α + (1 - α) * Real.logb 2 (1 - α)) := rfl
          rw [hbin, hpL_eq, hpR_eq]
          ring
        exact hle.trans_eq hcalc
      · have hpR0_eq : pR = 0 := le_antisymm (not_lt.mp hpR_pos) hpR0
        have hpR_all0 : ∀ v ∈ R, P.prob v = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun v _ => P.nonneg v).mp hpR0_eq
        have hapos : PosOnSupport P.prob (indVec Rᶜ) := by
          intro v hv
          have hvR : v ∉ R := fun h => by linarith [hpR_all0 v h]
          have hvc : v ∈ Rᶜ := Finset.mem_compl.mpr hvR
          simp [indVec, hvc]
        have hle := hypergraphEntropy_le_of_mem_VP
          (indVec_mem_vertexPackingPolytope (isIndepSet_bipartite_compl_right L R hLR)) hapos
        have hsum0 : ∑ v : V, P.prob v * Real.logb 2 (1 / indVec Rᶜ v) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hv : v ∈ R
          · simp [hpR_all0 v hv]
          · have hvc : v ∈ Rᶜ := Finset.mem_compl.mpr hv
            simp [indVec, hvc]
        have hrhs0 : pLR * binaryEntropy (pL / pLR) = 0 := by
          by_cases h0 : pLR = 0
          · simp [h0]
          · have hdiv : pL / pLR = 1 := by
              rw [hpLR_eq, hpR0_eq, add_zero]
              exact div_self (by linarith)
            simp [hdiv]
        linarith
    · have hpL0_eq : pL = 0 := le_antisymm (not_lt.mp hpL_pos) hpL0
      have hpL_all0 : ∀ v ∈ L, P.prob v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => P.nonneg v).mp hpL0_eq
      have hapos : PosOnSupport P.prob (indVec Lᶜ) := by
        intro v hv
        have hvL : v ∉ L := fun h => by linarith [hpL_all0 v h]
        have hvc : v ∈ Lᶜ := Finset.mem_compl.mpr hvL
        simp [indVec, hvc]
      have hle := hypergraphEntropy_le_of_mem_VP
        (indVec_mem_vertexPackingPolytope (isIndepSet_bipartite_compl_left L R hLR)) hapos
      have hsum0 : ∑ v : V, P.prob v * Real.logb 2 (1 / indVec Lᶜ v) = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv : v ∈ L
        · simp [hpL_all0 v hv]
        · have hvc : v ∈ Lᶜ := Finset.mem_compl.mpr hv
          simp [indVec, hvc]
      have hrhs0 : pLR * binaryEntropy (pL / pLR) = 0 := by
        simp [hpL0_eq]
      linarith
  have hlower : pLR * binaryEntropy (pL / pLR) ≤
      hypergraphEntropy (Hypergraph.bipartite L R hLR) P := by
    rcases eq_or_lt_of_le hpLR0 with hLRz | hLRpos
    · rw [← hLRz, zero_mul]
      exact hypergraphEntropy_nonneg _ _
    · have hp : 0 ≤ pL / pLR := div_nonneg hpL0 hLRpos.le
      have hp1 : pL / pLR ≤ 1 := (div_le_one hLRpos).mpr (by linarith)
      have h1mp_eq : 1 - pL / pLR = pR / pLR := by
        field_simp [hLRpos.ne']; linarith [hpLR_eq]
      refine le_hypergraphEntropy fun a ha hapos => ?_
      rcases mem_vertexPackingPolytope_iff.mp ha with ⟨w, hw0, hw1, haeq⟩
      let S_L := (indepSets (Hypergraph.bipartite L R hLR)).filter fun I => (I ∩ L).Nonempty
      let S_R := (indepSets (Hypergraph.bipartite L R hLR)).filter fun I => (I ∩ R).Nonempty
      have hdisj_SR : Disjoint S_L S_R := by
        rw [Finset.disjoint_left]
        intro I hIL hIR
        rw [Finset.mem_filter, mem_indepSets] at hIL hIR
        rcases hIL.2 with ⟨l, hl⟩
        rcases hIR.2 with ⟨r, hr⟩
        rw [Finset.mem_inter] at hl hr
        have hemem : ({l, r} : Finset V) ∈ (Hypergraph.bipartite L R hLR).edges :=
          Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr ⟨hl.2, hr.2⟩, rfl⟩
        have hesub : ({l, r} : Finset V) ⊆ I := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hl.1
          · exact hr.1
        exact hIL.1 _ hemem hesub
      set lam := ∑ I ∈ S_L, w I
      set mu := ∑ I ∈ S_R, w I
      have hlam0 : 0 ≤ lam :=
        Finset.sum_nonneg fun I hI => hw0 I (Finset.mem_filter.mp hI).1
      have hmu0 : 0 ≤ mu :=
        Finset.sum_nonneg fun I hI => hw0 I (Finset.mem_filter.mp hI).1
      have hlam_mu_le1 : lam + mu ≤ 1 := by
        rw [← Finset.sum_union hdisj_SR]
        calc
          ∑ I ∈ S_L ∪ S_R, w I ≤ ∑ I ∈ indepSets (Hypergraph.bipartite L R hLR), w I := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I hI _ => hw0 I hI
            intro I hI
            rcases Finset.mem_union.mp hI with hI | hI <;> exact (Finset.mem_filter.mp hI).1
          _ = 1 := hw1
      have ha_le_lam : ∀ v ∈ L, a v ≤ lam := by
        intro v hv
        rw [haeq v]
        calc
          ∑ I ∈ indepSets (Hypergraph.bipartite L R hLR), w I * indVec I v
              = ∑ I ∈ S_L, w I * indVec I v := by
                rw [← Finset.sum_filter_add_sum_filter_not
                  (indepSets (Hypergraph.bipartite L R hLR))
                  (fun I => (I ∩ L).Nonempty)]
                have hrest0 : ∑ I ∈ (indepSets (Hypergraph.bipartite L R hLR)).filter
                    (fun I => ¬ (I ∩ L).Nonempty), w I * indVec I v = 0 := by
                  refine Finset.sum_eq_zero fun I hI => ?_
                  have hnot : ¬ (I ∩ L).Nonempty := (Finset.mem_filter.mp hI).2
                  have hvI : v ∉ I := fun hvI => hnot ⟨v, Finset.mem_inter.mpr ⟨hvI, hv⟩⟩
                  simp [indVec, hvI]
                rw [hrest0, add_zero]
          _ ≤ ∑ I ∈ S_L, w I := by
              refine Finset.sum_le_sum fun I hI => ?_
              have hle1 : indVec I v ≤ 1 := by unfold indVec; split_ifs <;> norm_num
              simpa using mul_le_mul_of_nonneg_left hle1 (hw0 I (Finset.mem_filter.mp hI).1)
      have ha_le_mu : ∀ v ∈ R, a v ≤ mu := by
        intro v hv
        rw [haeq v]
        calc
          ∑ I ∈ indepSets (Hypergraph.bipartite L R hLR), w I * indVec I v
              = ∑ I ∈ S_R, w I * indVec I v := by
                rw [← Finset.sum_filter_add_sum_filter_not
                  (indepSets (Hypergraph.bipartite L R hLR))
                  (fun I => (I ∩ R).Nonempty)]
                have hrest0 : ∑ I ∈ (indepSets (Hypergraph.bipartite L R hLR)).filter
                    (fun I => ¬ (I ∩ R).Nonempty), w I * indVec I v = 0 := by
                  refine Finset.sum_eq_zero fun I hI => ?_
                  have hnot : ¬ (I ∩ R).Nonempty := (Finset.mem_filter.mp hI).2
                  have hvI : v ∉ I := fun hvI => hnot ⟨v, Finset.mem_inter.mpr ⟨hvI, hv⟩⟩
                  simp [indVec, hvI]
                rw [hrest0, add_zero]
          _ ≤ ∑ I ∈ S_R, w I := by
              refine Finset.sum_le_sum fun I hI => ?_
              have hle1 : indVec I v ≤ 1 := by unfold indVec; split_ifs <;> norm_num
              simpa using mul_le_mul_of_nonneg_left hle1 (hw0 I (Finset.mem_filter.mp hI).1)
      have hsplit :
          ∑ v ∈ L ∪ R, P.prob v * Real.logb 2 (1 / a v) ≤
            ∑ v : V, P.prob v * Real.logb 2 (1 / a v) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun v => ?_
        rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
        · simp [← hv0]
        · have havpos := hapos v hvpos
          have havle1 := vertexPackingPolytope_le_one ha v
          exact mul_nonneg hvpos.le (Real.logb_nonneg one_lt_two ((one_le_div havpos).mpr havle1))
      have hlam_dom : 0 < pL → 0 < lam := by
        intro hpL_pos
        have hex : ∃ v ∈ L, 0 < P.prob v := by
          by_contra hnone
          push Not at hnone
          have : pL ≤ 0 := Finset.sum_nonpos fun v hv => hnone v hv
          linarith
        rcases hex with ⟨v, hvL, hvpos⟩
        exact lt_of_lt_of_le (hapos v hvpos) (ha_le_lam v hvL)
      have hmu_dom : 0 < pR → 0 < mu := by
        intro hpR_pos
        have hex : ∃ v ∈ R, 0 < P.prob v := by
          by_contra hnone
          push Not at hnone
          have : pR ≤ 0 := Finset.sum_nonpos fun v hv => hnone v hv
          linarith
        rcases hex with ⟨v, hvR, hvpos⟩
        exact lt_of_lt_of_le (hapos v hvpos) (ha_le_mu v hvR)
      have h1mlam_pos : 0 < 1 - pL / pLR → lam < 1 := by
        intro hp1pos
        rw [h1mp_eq] at hp1pos
        have hpRpos : 0 < pR := by
          by_contra hle
          push Not at hle
          have := div_nonpos_of_nonpos_of_nonneg hle hLRpos.le
          linarith
        have hmupos := hmu_dom hpRpos
        linarith
      have hL_bound : pL * Real.logb 2 (1 / lam) ≤ ∑ v ∈ L, P.prob v * Real.logb 2 (1 / a v) := by
        by_cases hpL_pos : 0 < pL
        · have hlam_pos := hlam_dom hpL_pos
          calc
            pL * Real.logb 2 (1 / lam)
                = ∑ v ∈ L, P.prob v * Real.logb 2 (1 / lam) := Finset.sum_mul _ _ _
            _ ≤ ∑ v ∈ L, P.prob v * Real.logb 2 (1 / a v) := by
                refine Finset.sum_le_sum fun v hv => ?_
                rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
                · simp [← hv0]
                · have havpos := hapos v hvpos
                  refine mul_le_mul_of_nonneg_left ?_ hvpos.le
                  exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hlam_pos)
                    (one_div_le_one_div_of_le havpos (ha_le_lam v hv))
        · have hpL0_eq : pL = 0 := le_antisymm (not_lt.mp hpL_pos) hpL0
          rw [hpL0_eq, zero_mul]
          refine Finset.sum_nonneg fun v _ => ?_
          rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
          · simp [← hv0]
          · exact mul_nonneg hvpos.le (Real.logb_nonneg one_lt_two
              ((one_le_div (hapos v hvpos)).mpr (vertexPackingPolytope_le_one ha v)))
      have hR_bound :
          pR * Real.logb 2 (1 / (1 - lam)) ≤ ∑ v ∈ R, P.prob v * Real.logb 2 (1 / a v) := by
        by_cases hpR_pos : 0 < pR
        · have hmupos := hmu_dom hpR_pos
          have h1mlam : 0 < 1 - lam := lt_of_lt_of_le hmupos (by linarith)
          calc
            pR * Real.logb 2 (1 / (1 - lam))
                = ∑ v ∈ R, P.prob v * Real.logb 2 (1 / (1 - lam)) := Finset.sum_mul _ _ _
            _ ≤ ∑ v ∈ R, P.prob v * Real.logb 2 (1 / a v) := by
                refine Finset.sum_le_sum fun v hv => ?_
                rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
                · simp [← hv0]
                · have havpos := hapos v hvpos
                  refine mul_le_mul_of_nonneg_left ?_ hvpos.le
                  exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr h1mlam)
                    (one_div_le_one_div_of_le havpos ((ha_le_mu v hv).trans (by linarith)))
        · have hpR0_eq : pR = 0 := le_antisymm (not_lt.mp hpR_pos) hpR0
          rw [hpR0_eq, zero_mul]
          refine Finset.sum_nonneg fun v _ => ?_
          rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
          · simp [← hv0]
          · exact mul_nonneg hvpos.le (Real.logb_nonneg one_lt_two
              ((one_le_div (hapos v hvpos)).mpr (vertexPackingPolytope_le_one ha v)))
      have hlam1 : lam ≤ 1 := by linarith
      have hcross := binaryEntropy_le_crossEntropy hp hp1 hlam0 hlam1
        (fun h => hlam_dom (by
          by_contra hpLle
          push Not at hpLle
          have := div_nonpos_of_nonpos_of_nonneg hpLle hLRpos.le
          linarith))
        h1mlam_pos
      have hmul := mul_le_mul_of_nonneg_left hcross hLRpos.le
      have hrhs_eq :
          pLR * (-((pL / pLR) * Real.logb 2 lam +
            (1 - pL / pLR) * Real.logb 2 (1 - lam))) =
            pL * Real.logb 2 (1 / lam) + pR * Real.logb 2 (1 / (1 - lam)) := by
        rw [h1mp_eq, one_div, Real.logb_inv, one_div, Real.logb_inv]
        have heqL : pLR * (pL / pLR) = pL := by field_simp [hLRpos.ne']
        have heqR : pLR * (pR / pLR) = pR := by field_simp [hLRpos.ne']
        calc
          pLR * -(pL / pLR * Real.logb 2 lam + pR / pLR * Real.logb 2 (1 - lam))
              = -(pLR * (pL / pLR) * Real.logb 2 lam +
                  pLR * (pR / pLR) * Real.logb 2 (1 - lam)) := by ring
          _ = pL * -Real.logb 2 lam + pR * -Real.logb 2 (1 - lam) := by
              rw [heqL, heqR]; ring
      rw [hrhs_eq] at hmul
      rw [Finset.sum_union hLR] at hsplit
      linarith
  exact le_antisymm hupper hlower

/-- Sharp binary-entropy upper bound for any bipartite graph on `(L, R)`:
`H(B, P) ≤ P(L ∪ R) * h₂(P(L) / P(L ∪ R))`. -/
theorem hypergraphEntropy_isBipartiteOn_le_binaryEntropy {V : Type*} [Fintype V] [DecidableEq V]
    {B : Hypergraph V} {L R : Finset V} (hB : IsBipartiteOn B L R) (P : FinDist V) :
    hypergraphEntropy B P ≤ P.weight (L ∪ R) * binaryEntropy (P.weight L / P.weight (L ∪ R)) :=
  (hypergraphEntropy_mono hB.le_bipartite P).trans
    (hypergraphEntropy_bipartite_eq_binaryEntropy L R hB.1 P).le

/-- Linear vertex-weight upper bound for any bipartite graph on `(L, R)`: `H(B, P) ≤ P(L ∪ R)`. -/
theorem hypergraphEntropy_isBipartiteOn_le_weight {V : Type*} [Fintype V] [DecidableEq V]
    {B : Hypergraph V} {L R : Finset V} (hB : IsBipartiteOn B L R) (P : FinDist V) :
    hypergraphEntropy B P ≤ P.weight (L ∪ R) := by
  have h1 := hypergraphEntropy_isBipartiteOn_le_binaryEntropy hB P
  have hpLR0 : 0 ≤ P.weight (L ∪ R) := P.weight_nonneg _
  rcases eq_or_lt_of_le hpLR0 with h0 | hpos
  · simpa [← h0] using h1
  · have hp0 : 0 ≤ P.weight L / P.weight (L ∪ R) := div_nonneg (P.weight_nonneg L) hpos.le
    have hp1 : P.weight L / P.weight (L ∪ R) ≤ 1 :=
      (div_le_one hpos).mpr (by
        rw [P.weight_union_disjoint hB.1]
        linarith [P.weight_nonneg R])
    have hbin : binaryEntropy (P.weight L / P.weight (L ∪ R)) ≤ 1 :=
      binaryEntropy_le_one hp0 hp1
    exact h1.trans (mul_le_of_le_one_right hpLR0 hbin)

/-- Global upper bound `H(B, P) ≤ 1` for every bipartite graph. -/
theorem hypergraphEntropy_isBipartiteOn_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {B : Hypergraph V} {L R : Finset V} (hB : IsBipartiteOn B L R) (P : FinDist V) :
    hypergraphEntropy B P ≤ 1 :=
  (hypergraphEntropy_isBipartiteOn_le_weight hB P).trans (P.weight_le_one (L ∪ R))

/-- A hypergraph `G` is `k`-colorable on active vertex support `S` if every edge lies inside `S`
and `S` is covered by `k` independent color classes `C 0, ..., C (k-1)`. -/
def IsKColorableOn {V : Type*} [Fintype V] [DecidableEq V] (G : Hypergraph V) (S : Finset V)
    {k : ℕ} (C : Fin k → Finset V) : Prop :=
  (∀ e ∈ G.edges, e ⊆ S) ∧ (S ⊆ Finset.univ.biUnion C) ∧ (∀ r, IsIndepSet G (C r))

/-- Hypergraph entropy upper bound for `k`-colorable hypergraphs (`1 ≤ k`):
`H(G, P) ≤ P(S) * log₂ k`. -/
theorem hypergraphEntropy_isKColorableOn_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {S : Finset V} {k : ℕ} (hk : 1 ≤ k) {C : Fin k → Finset V}
    (hC : IsKColorableOn G S C) (P : FinDist V) :
    hypergraphEntropy G P ≤ P.weight S * Real.logb 2 (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let Iext : Fin k → Finset V := fun r => Sᶜ ∪ C r
  have hIext_indep : ∀ r, IsIndepSet G (Iext r) := by
    intro r e he hsub
    have heS : e ⊆ S := hC.1 e he
    have heCr : e ⊆ C r := by
      intro v hv
      have hv1 := hsub hv
      have hv2 := heS hv
      simp only [Iext, Finset.mem_union, Finset.mem_compl] at hv1
      exact hv1.resolve_left (not_not.mpr hv2)
    exact hC.2.2 r e he heCr
  let w : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  let a : V → ℝ := fun v => ∑ r : Fin k, w r * indVec (Iext r) v
  have hwsum : ∑ r : Fin k, w r = 1 := by
    dsimp only [w]
    simp [Finset.sum_const, nsmul_eq_mul, hkpos.ne']
  have haVP : a ∈ vertexPackingPolytope G := by
    have hcm : Finset.univ.centerMass w (fun r => indVec (Iext r)) = a := by
      funext v
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a]
    rw [← hcm]
    refine Finset.centerMass_mem_convexHull Finset.univ
      (fun _ _ => inv_nonneg.mpr hkpos.le)
      (by rw [hwsum]; exact zero_lt_one) ?_
    intro r _
    exact ⟨Iext r, hIext_indep r, rfl⟩
  have ha_ge_on_S : ∀ v ∈ S, (k : ℝ)⁻¹ ≤ a v := by
    intro v hv
    have hvU : v ∈ Finset.univ.biUnion C := hC.2.1 hv
    rcases Finset.mem_biUnion.mp hvU with ⟨r₀, _, hr₀⟩
    have hvI : v ∈ Iext r₀ := Finset.mem_union_right _ hr₀
    have hterm : (k : ℝ)⁻¹ = w r₀ * indVec (Iext r₀) v := by
      simp [w, indVec, hvI]
    have hle : w r₀ * indVec (Iext r₀) v ≤ ∑ r : Fin k, w r * indVec (Iext r) v :=
      Finset.single_le_sum (f := fun r : Fin k => w r * indVec (Iext r) v)
        (fun r _ => mul_nonneg (inv_nonneg.mpr hkpos.le) (by
          unfold indVec; split_ifs <;> norm_num))
        (Finset.mem_univ r₀)
    rw [hterm]
    exact hle
  have ha_out : ∀ v ∉ S, a v = 1 := by
    intro v hv
    have hvc : v ∈ Sᶜ := Finset.mem_compl.mpr hv
    have hall : ∀ r, indVec (Iext r) v = 1 := fun r => by
      simp [indVec, Iext, Finset.mem_union, hvc]
    dsimp only [a, w]
    simp [hall, Finset.sum_const, nsmul_eq_mul, hkpos.ne']
  have hapos : PosOnSupport P.prob a := by
    intro v _
    by_cases hv : v ∈ S
    · exact lt_of_lt_of_le (inv_pos.mpr hkpos) (ha_ge_on_S v hv)
    · rw [ha_out v hv]; exact zero_lt_one
  have hle := hypergraphEntropy_le_of_mem_VP haVP hapos
  calc
    hypergraphEntropy G P ≤ ∑ v : V, P.prob v * Real.logb 2 (1 / a v) := hle
    _ = ∑ v ∈ S, P.prob v * Real.logb 2 (1 / a v) +
        ∑ v ∈ Sᶜ, P.prob v * Real.logb 2 (1 / a v) := (Finset.sum_add_sum_compl S _).symm
    _ = ∑ v ∈ S, P.prob v * Real.logb 2 (1 / a v) := by
        have h0 : ∑ v ∈ Sᶜ, P.prob v * Real.logb 2 (1 / a v) = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [ha_out v (Finset.mem_compl.mp hv)]; simp
        rw [h0, add_zero]
    _ ≤ ∑ v ∈ S, P.prob v * Real.logb 2 (k : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
        · simp [← hv0]
        · refine mul_le_mul_of_nonneg_left ?_ hvpos.le
          have havpos : 0 < a v := hapos v hvpos
          have hinv_le : 1 / a v ≤ (k : ℝ) := by
            rw [div_le_iff₀ havpos]
            calc
              (1 : ℝ) = (k : ℝ) * (k : ℝ)⁻¹ := (mul_inv_cancel₀ hkpos.ne').symm
              _ ≤ (k : ℝ) * a v := mul_le_mul_of_nonneg_left (ha_ge_on_S v hv) hkpos.le
          exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr havpos) hinv_le
    _ = P.weight S * Real.logb 2 (k : ℝ) := (Finset.sum_mul _ _ _).symm

/-- Global bound `H(G, P) ≤ log₂ k` for `k`-colorable hypergraphs (`1 ≤ k`). -/
theorem hypergraphEntropy_isKColorableOn_le_logb {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {S : Finset V} {k : ℕ} (hk : 1 ≤ k) {C : Fin k → Finset V}
    (hC : IsKColorableOn G S C) (P : FinDist V) :
    hypergraphEntropy G P ≤ Real.logb 2 (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact (hypergraphEntropy_isKColorableOn_le hk hC P).trans
    (mul_le_of_le_one_left (Real.logb_nonneg one_lt_two hk1) (P.weight_le_one S))

/-- A hypergraph `G` is `k`-partite on pairwise disjoint parts `parts 0, ..., parts (k-1)` when
every edge intersects every part. -/
def IsKPartiteOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) {k : ℕ} (parts : Fin k → Finset V) : Prop :=
  (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
    ∀ e ∈ G.edges, ∀ r, (e ∩ parts r).Nonempty

/-- Sharp `k`-partite hypergraph entropy bound (`2 ≤ k`):
`H(G, P) ≤ P(⋃_r parts r) * log₂(k / (k - 1))`. -/
theorem hypergraphEntropy_isKPartiteOn_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {k : ℕ} (hk : 2 ≤ k) {parts : Fin k → Finset V}
    (hP : IsKPartiteOn G parts) (P : FinDist V) :
    hypergraphEntropy G P ≤
      P.weight (Finset.univ.biUnion parts) * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  let S := Finset.univ.biUnion parts
  let I : Fin k → Finset V := fun r => (parts r)ᶜ
  have hI_indep : ∀ r, IsIndepSet G (I r) := by
    intro r e he hsub
    rcases hP.2 e he r with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    have hvI : v ∈ (parts r)ᶜ := hsub hv.1
    exact (Finset.mem_compl.mp hvI) hv.2
  let w : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  let a : V → ℝ := fun v => ∑ r : Fin k, w r * indVec (I r) v
  have hwsum : ∑ r : Fin k, w r = 1 := by
    dsimp only [w]
    simp [Finset.sum_const, nsmul_eq_mul, hkpos.ne']
  have haVP : a ∈ vertexPackingPolytope G := by
    have hcm : Finset.univ.centerMass w (fun r => indVec (I r)) = a := by
      funext v
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a]
    rw [← hcm]
    refine Finset.centerMass_mem_convexHull Finset.univ
      (fun _ _ => inv_nonneg.mpr hkpos.le)
      (by rw [hwsum]; exact zero_lt_one) ?_
    intro r _
    exact ⟨I r, hI_indep r, rfl⟩
  have ha_ge_on_S : ∀ v ∈ S, (k - 1 : ℝ) / (k : ℝ) ≤ a v := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨r₀, _, hr₀⟩
    have hnot : ∀ r : Fin k, r ≠ r₀ → v ∈ I r := by
      intro r hr
      exact Finset.mem_compl.mpr (Finset.disjoint_right.mp (hP.1 r r₀ hr) hr₀)
    have hsub : (Finset.univ.erase r₀ : Finset (Fin k)) ⊆ Finset.univ := Finset.erase_subset _ _
    have hsum_le : ∑ r ∈ Finset.univ.erase r₀, w r * indVec (I r) v ≤ a v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
        mul_nonneg (inv_nonneg.mpr hkpos.le) (by unfold indVec; split_ifs <;> norm_num)
    have hsum_eq : ∑ r ∈ Finset.univ.erase r₀, w r * indVec (I r) v = (k - 1 : ℝ) / (k : ℝ) := by
      have hterm : ∀ r ∈ Finset.univ.erase r₀, w r * indVec (I r) v = (k : ℝ)⁻¹ := by
        intro r hr
        have hrne : r ≠ r₀ := Finset.ne_of_mem_erase hr
        simp [w, indVec, hnot r hrne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    linarith
  have ha_out : ∀ v ∉ S, a v = 1 := by
    intro v hv
    have hall : ∀ r, v ∈ I r := fun r =>
      Finset.mem_compl.mpr fun hmem => hv (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hmem⟩)
    dsimp only [a, w]
    simp [indVec, hall, Finset.sum_const, nsmul_eq_mul, hkpos.ne']
  have hapos : PosOnSupport P.prob a := by
    intro v _
    by_cases hv : v ∈ S
    · exact lt_of_lt_of_le (div_pos hk1pos hkpos) (ha_ge_on_S v hv)
    · rw [ha_out v hv]; exact zero_lt_one
  have hle := hypergraphEntropy_le_of_mem_VP haVP hapos
  calc
    hypergraphEntropy G P ≤ ∑ v : V, P.prob v * Real.logb 2 (1 / a v) := hle
    _ = ∑ v ∈ S, P.prob v * Real.logb 2 (1 / a v) +
        ∑ v ∈ Sᶜ, P.prob v * Real.logb 2 (1 / a v) := (Finset.sum_add_sum_compl S _).symm
    _ = ∑ v ∈ S, P.prob v * Real.logb 2 (1 / a v) := by
        have h0 : ∑ v ∈ Sᶜ, P.prob v * Real.logb 2 (1 / a v) = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [ha_out v (Finset.mem_compl.mp hv)]; simp
        rw [h0, add_zero]
    _ ≤ ∑ v ∈ S, P.prob v * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ)) := by
        refine Finset.sum_le_sum fun v hv => ?_
        rcases eq_or_lt_of_le (P.nonneg v) with hv0 | hvpos
        · simp [← hv0]
        · refine mul_le_mul_of_nonneg_left ?_ hvpos.le
          have havpos : 0 < a v := hapos v hvpos
          have hinv_le : 1 / a v ≤ (k : ℝ) / (k - 1 : ℝ) := by
            rw [← one_div_div (k - 1 : ℝ) (k : ℝ)]
            exact one_div_le_one_div_of_le (div_pos hk1pos hkpos) (ha_ge_on_S v hv)
          exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr havpos) hinv_le
    _ = P.weight S * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ)) := (Finset.sum_mul _ _ _).symm

/-- Coarse `k`-partite entropy bound `H(G, P) ≤ P(⋃_r parts r) * log₂ k` and `≤ log₂ k` (`2 ≤ k`). -/
theorem hypergraphEntropy_isKPartiteOn_le_logb_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {k : ℕ} (hk : 2 ≤ k) {parts : Fin k → Finset V}
    (hP : IsKPartiteOn G parts) (P : FinDist V) :
    hypergraphEntropy G P ≤ P.weight (Finset.univ.biUnion parts) * Real.logb 2 (k : ℝ) ∧
      hypergraphEntropy G P ≤ Real.logb 2 (k : ℝ) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k - 1 : ℝ) := by linarith
  have hk1pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  have hlog_le : Real.logb 2 ((k : ℝ) / (k - 1 : ℝ)) ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two (div_pos hkpos hk1pos) (div_le_self hkpos.le hk1)
  have hbase := hypergraphEntropy_isKPartiteOn_le hk hP P
  have hw_bound : hypergraphEntropy G P ≤
      P.weight (Finset.univ.biUnion parts) * Real.logb 2 (k : ℝ) :=
    hbase.trans (mul_le_mul_of_nonneg_left hlog_le (P.weight_nonneg _))
  have hglob : hypergraphEntropy G P ≤ Real.logb 2 (k : ℝ) :=
    hw_bound.trans (mul_le_of_le_one_left (Real.logb_nonneg one_lt_two (by linarith))
      (P.weight_le_one _))
  exact ⟨hw_bound, hglob⟩

end BipartiteAndKPartiteBounds

end HypergraphEntropy

end PNP
