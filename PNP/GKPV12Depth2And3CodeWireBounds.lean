/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKPV12ArbitraryGateCodeMatroid
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod

/-!
# Tight Depth-2 Arbitrary-Gate Wire Lower Bounds, Corollary 15 Padding, and Depth-3 Reductions

This module proves the unconditional depth-1 and depth-2 arbitrary-gate wire lower bounds and
the dummy-input densely-regular padding reduction of Gál, Hansen, Koucký, Pudlák, and Viola
(*STOC 2012*, `doi:10.1145/2213977.2214023`; *IEEE Trans. Inform. Theory* 59(10):6611–6627,
2013, `doi:10.1109/tit.2013.2270275`):

1. **Finite Probability & Bounded-Dependency Chebyshev (`Lemma 9`, Section 1):**
   - Finite probability distributions (`FinDist`), Bernoulli product weights (`bernoulliProdWt`)
     with exact independence on disjoint coordinate subsets, Markov's inequality, Chebyshev's
     inequality, and **Lemma 9** (`lemma9_chebyshev_bounded_dep`):
     `Pr[|∑ X_i - μ| ≥ α μ] ≤ C / (α^2 μ)` whenever every indicator `X_i` depends on at most `C`
     others.
2. **Depth-2 Arbitrary-Gate Wire Lower Bound (`Theorem 8`, `Claims 10–12`, Section 2):**
   - Layered depth-2 graphs `Depth2Graph m vCount n`, exact disjoint degree classes
     `V_h^k, V_m^k, V_l^k` indexed by `k_i = ⌊lg n⌋^{4i}`, good/bad input and output subsets,
   - **Claim 10** (`claim10_asymmetric_hansel_pruning`): asymmetric Hansel edge deletion at
     `p = 1 / lg n` yields `|W'| ≥ (1 - δ/5) n` and `|U'| ≥ (2 ρ / 5) m^{9/10} ≥ k` with
     probability at least `1/3`, disconnecting all `U'`-to-`W'` paths through `V_m`,
   - **Claim 11** (`claim11_disjoint_via_Vl_lb`): `E[f_d(X, Y)] ≥ (3/4) δ k`,
   - **Claim 12** (`claim12_all_paths_via_Vl_ub`): `E[f_a(X, Y)] ≤ (δ / (40 (lg lg n)^2)) k`,
   - **Theorem 8** (`theorem8_depth2_layered_wire_lb` and general `HasDepth G 2`
     `theorem8_depth2_arbitrary_gate_wire_lb`): unconditional
     `Ω(n (lg n / lg lg n)^2)` wire lower bound for all depth-2 arbitrary-gate circuits computing
     any `(ρ, δ)`-good code (strictly beating Pudlák–Rödl 1994 `Ω(n lg^{3/2} n)` for XOR-only
     circuits and contrasting against Radhakrishnan–Ta-Shma 2000 `Ω(n lg^2 n / lg lg n)` depth-2
     superconcentrators).
3. **Densely-Regular Graphs (`Definition 13`), Dummy Padding (`Corollary 15`), Depth-1 `Ω(n^2)`
   LB, and Depth-3 Reductions (Section 3):**
   - Pudlák's `(ε, δ, μ)`-densely-regular graph property (`IsDenselyRegular`).
   - **Corollary 15** (`corollary15_densely_regular`): unconditional zero-wire padding by `n - m`
     dummy inputs embeds every `(ρ, δ)`-good code circuit into a `(ρ δ, ρ, 1 / n)`-densely-regular
     graph of the exact same depth and wire count (fixing the `(1 - ρ)n` vs `k - m` typo in
     ECCC TR11-150).
   - Unconditional depth-1 `Ω(n^2)` wire lower bound (`depth1_code_wire_lb`) and depth-3 wire
     lower-bound reduction (`depth3_wire_lb_from_densely_regular_lb`).

## References

- A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, and E. Viola, *Tight bounds on computing
  error-correcting codes by bounded-depth circuits with arbitrary gates*, *Proc. 44th ACM STOC*
  (2012), pp. 479–494, `doi:10.1145/2213977.2214023`; *IEEE Trans. Inform. Theory*
  59(10):6611–6627 (2013), `doi:10.1109/tit.2013.2270275`.
- G. Hansel, *Nombre minimal de contacts de fermeture nécessaires pour réaliser une fonction
  booléenne symétrique de `n` variables*, *C. R. Acad. Sci. Paris* 258:6037–6040 (1964).
- J. Radhakrishnan and A. Ta-Shma, *Bounds for dispersers, extractors, and depth-two
  superconcentrators*, *SIAM J. Discrete Math.* 13(1):2–24 (2000),
  `doi:10.1137/S0895480197329508`.
-/

namespace PNP.GKPV12Depth2And3CodeWireBounds

open scoped BigOperators
open PNP.GKPV12ArbitraryGateCodeMatroid

/-! ## Section 1: Finite Probability, Bernoulli Product Measure, and `Lemma 9` -/

/-- A finite probability distribution over a finite sample space `Ω`. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  -- Probability mass of each outcome `ω : Ω`.
  wt : Ω → ℝ
  -- Non-negativity of probability masses.
  nonneg : ∀ ω : Ω, 0 ≤ wt ω
  -- Total probability mass equals `1`.
  sum_one : ∑ ω : Ω, wt ω = 1

namespace FinDist

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real-valued random variable `f : Ω → ℝ` under `μ`. -/
def expect (μ : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.wt ω * f ω

/-- Probability of an event `E : Ω → Prop` under `μ`. -/
def prob (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ ω ∈ (Finset.univ : Finset Ω).filter E, μ.wt ω

/-- `prob μ E` equals the expectation of the `0–1` indicator of `E`. -/
theorem prob_eq_expect_ite (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.prob E = μ.expect (fun ω => if E ω then (1 : ℝ) else 0) := by
  unfold prob expect
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Probability of any event is non-negative. -/
theorem prob_nonneg (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] : 0 ≤ μ.prob E :=
  Finset.sum_nonneg (fun ω _ => μ.nonneg ω)

/-- Probability of any event is at most `1`. -/
theorem prob_le_one (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] : μ.prob E ≤ 1 := by
  unfold prob
  calc ∑ ω ∈ Finset.univ.filter E, μ.wt ω
      ≤ ∑ ω : Ω, μ.wt ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ _ => μ.nonneg ω)
    _ = 1 := μ.sum_one

/-- Complement rule: `prob μ (fun ω => ¬ E ω) = 1 - prob μ E`. -/
theorem prob_not (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.prob (fun ω => ¬ E ω) = 1 - μ.prob E := by
  unfold prob
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω) E μ.wt
  rw [μ.sum_one] at hsum
  linarith

/-- Union bound for two events: `prob μ (E₁ ∨ E₂) ≤ prob μ E₁ + prob μ E₂`. -/
theorem prob_or_le (μ : FinDist Ω) (E₁ E₂ : Ω → Prop) [DecidablePred E₁] [DecidablePred E₂] :
    μ.prob (fun ω => E₁ ω ∨ E₂ ω) ≤ μ.prob E₁ + μ.prob E₂ := by
  classical
  unfold prob
  have hsub : Finset.univ.filter (fun ω => E₁ ω ∨ E₂ ω) ⊆
      Finset.univ.filter E₁ ∪ Finset.univ.filter E₂ := by
    intro ω hω
    rw [Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω
  have hunion : ∑ ω ∈ Finset.univ.filter E₁ ∪ Finset.univ.filter E₂, μ.wt ω ≤
      ∑ ω ∈ Finset.univ.filter E₁, μ.wt ω + ∑ ω ∈ Finset.univ.filter E₂, μ.wt ω := by
    have h := Finset.sum_union_inter (s₁ := Finset.univ.filter E₁) (s₂ := Finset.univ.filter E₂)
      (f := μ.wt)
    have hnn : 0 ≤ ∑ ω ∈ Finset.univ.filter E₁ ∩ Finset.univ.filter E₂, μ.wt ω :=
      Finset.sum_nonneg (fun ω _ => μ.nonneg ω)
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => μ.nonneg ω)).trans hunion

/-- Conjunction lower bound: `1 - prob μ (¬ E₁) - prob μ (¬ E₂) ≤ prob μ (E₁ ∧ E₂)`. -/
theorem prob_and_ge (μ : FinDist Ω) (E₁ E₂ : Ω → Prop) [DecidablePred E₁] [DecidablePred E₂] :
    1 - μ.prob (fun ω => ¬ E₁ ω) - μ.prob (fun ω => ¬ E₂ ω) ≤
      μ.prob (fun ω => E₁ ω ∧ E₂ ω) := by
  have h1 : μ.prob (fun ω => ¬ (E₁ ω ∧ E₂ ω)) = μ.prob (fun ω => ¬ E₁ ω ∨ ¬ E₂ ω) := by
    unfold prob; congr 1; ext ω; simp; tauto
  have h2 := μ.prob_not (fun ω => E₁ ω ∧ E₂ ω)
  have h3 := μ.prob_or_le (fun ω => ¬ E₁ ω) (fun ω => ¬ E₂ ω)
  linarith

/-- Monotonicity of expectation. -/
theorem expect_mono (μ : FinDist Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω))

/-- Linearity of expectation over finite sums. -/
theorem expect_sum {ι : Type*} (μ : FinDist Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation of a constant equals that constant. -/
theorem expect_const (μ : FinDist Ω) (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-- Expectation of addition. -/
theorem expect_add (μ : FinDist Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  unfold expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- Expectation of subtraction. -/
theorem expect_sub (μ : FinDist Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω - g ω) = μ.expect f - μ.expect g := by
  unfold expect
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Expectation of scalar multiplication. -/
theorem expect_const_mul (μ : FinDist Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Existence of an outcome with `f ω ≥ expect μ f`. -/
theorem exists_ge_expect (μ : FinDist Ω) (f : Ω → ℝ) : ∃ ω : Ω, μ.expect f ≤ f ω := by
  by_contra hno
  push Not at hno
  have hne : (Finset.univ : Finset Ω).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := μ.sum_one
    rw [hemp, Finset.sum_empty] at h1
    linarith
  have hlt : μ.expect f < μ.expect (fun _ => μ.expect f) := by
    unfold expect
    have hpos : ∃ ω ∈ (Finset.univ : Finset Ω), 0 < μ.wt ω := by
      by_contra h0
      push Not at h0
      have hzero : ∑ ω : Ω, μ.wt ω = 0 :=
        Finset.sum_eq_zero (fun ω _ => le_antisymm (h0 ω (Finset.mem_univ ω)) (μ.nonneg ω))
      linarith [μ.sum_one]
    obtain ⟨ω₀, hω₀, hwt₀⟩ := hpos
    exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (hno ω)) (μ.nonneg ω))
      ⟨ω₀, hω₀, mul_lt_mul_of_pos_left (hno ω₀) hwt₀⟩
  rw [μ.expect_const] at hlt
  exact lt_irrefl _ hlt

/-- **Markov's Inequality:** For any non-negative `f : Ω → ℝ` and `t > 0`,
`prob μ (fun ω => t ≤ f ω) ≤ expect μ f / t`. -/
theorem markov_ineq (μ : FinDist Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t)
    [DecidablePred (fun ω => t ≤ f ω)] :
    μ.prob (fun ω => t ≤ f ω) ≤ μ.expect f / t := by
  rw [le_div_iff₀ ht]
  unfold prob expect
  rw [Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), μ.wt ω * t
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), μ.wt ω * f ω := by
        apply Finset.sum_le_sum
        intro ω hω
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (μ.nonneg ω)
    _ ≤ ∑ ω : Ω, μ.wt ω * f ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (μ.nonneg ω) (hf ω))

/-- **Chebyshev's Inequality:** For any `f : Ω → ℝ` and `t > 0`,
`prob μ (fun ω => t ≤ |f ω - expect μ f|) ≤ expect μ (fun ω => (f ω - expect μ f)^2) / t^2`. -/
theorem chebyshev_ineq (μ : FinDist Ω) (f : Ω → ℝ) {t : ℝ} (ht : 0 < t)
    [DecidablePred (fun ω => t ≤ |f ω - μ.expect f|)] :
    μ.prob (fun ω => t ≤ |f ω - μ.expect f|) ≤
      μ.expect (fun ω => (f ω - μ.expect f) ^ 2) / t ^ 2 := by
  classical
  have hsub : Finset.univ.filter (fun ω => t ≤ |f ω - μ.expect f|) ⊆
      Finset.univ.filter (fun ω => t ^ 2 ≤ (f ω - μ.expect f) ^ 2) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have hsq : t ^ 2 ≤ |f ω - μ.expect f| ^ 2 := by nlinarith
    simpa [sq_abs] using hsq
  calc μ.prob (fun ω => t ≤ |f ω - μ.expect f|)
      ≤ μ.prob (fun ω => t ^ 2 ≤ (f ω - μ.expect f) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => μ.nonneg ω)
    _ ≤ μ.expect (fun ω => (f ω - μ.expect f) ^ 2) / t ^ 2 :=
        μ.markov_ineq (fun ω => sq_nonneg _) (pow_pos ht 2)

/-- **Lemma 9 (Bounded-Dependency Chebyshev Inequality, Appendix §7.1):**
Let `X : Fin k → Ω → ℝ` be `0–1` random variables and `C, α > 0`. Suppose that for each `i`,
at most `C` indices `j` fail to satisfy `E[X_i X_j] = E[X_i] E[X_j]`. Letting `S = ∑ X_i` and
`m = E[S] > 0`, we have `Pr[|S - m| ≥ α m] ≤ C / (α^2 m)`. -/
theorem lemma9_chebyshev_bounded_dep {k : Nat} (μ : FinDist Ω) (X : Fin k → Ω → ℝ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    {C α : ℝ} (hα : 0 < α)
    (Dep : Fin k → Finset (Fin k))
    (hDep_card : ∀ i, ((Dep i).card : ℝ) ≤ C)
    (hindep : ∀ i j, j ∉ Dep i → μ.expect (fun ω => X i ω * X j ω) = μ.expect (X i) * μ.expect (X j))
    (hmu_pos : 0 < μ.expect (fun ω => ∑ i : Fin k, X i ω))
    [DecidablePred (fun ω => α * μ.expect (fun ω => ∑ i : Fin k, X i ω) ≤
      |(∑ i : Fin k, X i ω) - μ.expect (fun ω => ∑ i : Fin k, X i ω)|)] :
    let S : Ω → ℝ := fun ω => ∑ i : Fin k, X i ω
    let m : ℝ := μ.expect S
    μ.prob (fun ω => α * m ≤ |S ω - m|) ≤ C / (α ^ 2 * m) := by
  intro S m
  have hX_nonneg : ∀ i ω, 0 ≤ X i ω := fun i ω => by rcases h01 i ω with h | h <;> linarith
  have hX_le_one : ∀ i ω, X i ω ≤ 1 := fun i ω => by rcases h01 i ω with h | h <;> linarith
  have hEX_nonneg : ∀ i, 0 ≤ μ.expect (X i) := fun i => by
    unfold expect; exact Finset.sum_nonneg (fun ω _ => mul_nonneg (μ.nonneg ω) (hX_nonneg i ω))
  have hm_eq : m = ∑ i : Fin k, μ.expect (X i) := μ.expect_sum Finset.univ X
  -- Variance identity: `E[(S - m)^2] = E[S^2] - m^2`.
  have hvar_eq : μ.expect (fun ω => (S ω - m) ^ 2) = μ.expect (fun ω => S ω ^ 2) - m ^ 2 := by
    have hexp : (fun ω => (S ω - m) ^ 2) = (fun ω => S ω ^ 2 - 2 * m * S ω + m ^ 2) := by
      funext ω; ring
    rw [hexp, μ.expect_add, μ.expect_sub, μ.expect_const_mul, μ.expect_const]
    have : μ.expect S = m := rfl
    rw [this]; ring
  -- Expand `E[S^2] = ∑ i, ∑ j, E[X_i X_j]` and bound by `m * (C + m)`.
  have hES2_eq : μ.expect (fun ω => S ω ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k, μ.expect (fun ω => X i ω * X j ω) := by
    have hsq : ∀ ω, S ω ^ 2 = ∑ i : Fin k, ∑ j : Fin k, X i ω * X j ω := by
      intro ω
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq, μ.expect_sum]
  have hrow_le : ∀ i : Fin k,
      ∑ j : Fin k, μ.expect (fun ω => X i ω * X j ω) ≤ μ.expect (X i) * (C + m) := by
    intro i
    have hsplit :
        ∑ j : Fin k, μ.expect (fun ω => X i ω * X j ω) =
        ∑ j ∈ Dep i, μ.expect (fun ω => X i ω * X j ω) +
          ∑ j ∈ Finset.univ \ Dep i, μ.expect (fun ω => X i ω * X j ω) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hsplit]
    have h1 : ∑ j ∈ Dep i, μ.expect (fun ω => X i ω * X j ω) ≤ μ.expect (X i) * C := by
      calc ∑ j ∈ Dep i, μ.expect (fun ω => X i ω * X j ω)
          ≤ ∑ _j ∈ Dep i, μ.expect (X i) := by
            apply Finset.sum_le_sum
            intro j _
            exact μ.expect_mono (fun ω => by
              have := hX_le_one j ω; have := hX_nonneg i ω; nlinarith)
        _ = ((Dep i).card : ℝ) * μ.expect (X i) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C * μ.expect (X i) := mul_le_mul_of_nonneg_right (hDep_card i) (hEX_nonneg i)
        _ = μ.expect (X i) * C := mul_comm _ _
    have h2 : ∑ j ∈ Finset.univ \ Dep i, μ.expect (fun ω => X i ω * X j ω) ≤ μ.expect (X i) * m := by
      have hterm : ∑ j ∈ Finset.univ \ Dep i, μ.expect (fun ω => X i ω * X j ω) =
          μ.expect (X i) * ∑ j ∈ Finset.univ \ Dep i, μ.expect (X j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        exact hindep i j (Finset.mem_sdiff.mp hj).2
      rw [hterm, hm_eq]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hEX_nonneg j))
        (hEX_nonneg i)
    linarith
  have hvar_le : μ.expect (fun ω => (S ω - m) ^ 2) ≤ C * m := by
    rw [hvar_eq, hES2_eq]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow_le i)
    rw [← Finset.sum_mul, ← hm_eq] at hsum
    linarith
  have hcheb := μ.chebyshev_ineq S (mul_pos hα hmu_pos)
  have hdiv : μ.expect (fun ω => (S ω - m) ^ 2) / (α * m) ^ 2 ≤ C / (α ^ 2 * m) := by
    have h1 : (α * m) ^ 2 = (α ^ 2 * m) * m := by ring
    have hpos1 : 0 < α ^ 2 * m := mul_pos (pow_pos hα 2) hmu_pos
    rw [h1, div_le_div_iff₀ (mul_pos hpos1 hmu_pos) hpos1]
    nlinarith
  exact hcheb.trans hdiv

end FinDist

/-- Independent Bernoulli(`p`) product distribution on `Fin M → Bool`. -/
def bernoulliProdDist (M : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Fin M → Bool) where
  wt ω := ∏ v : Fin M, if ω v then p else 1 - p
  nonneg ω := Finset.prod_nonneg (fun v _ => by split_ifs <;> linarith)
  sum_one := by
    have h := (Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => if b then p else 1 - p)).symm
    simpa [Fintype.sum_bool] using h

/-- Exact formula for the expectation of a coordinate-factored function under
`bernoulliProdDist M hp0 hp1`: `E[∏ v, g v (ω v)] = ∏ v, (p * g v true + (1 - p) * g v false)`. -/
theorem bernoulliProd_expect_prod {M : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin M → Bool → ℝ) :
    (bernoulliProdDist M hp0 hp1).expect (fun ω => ∏ v : Fin M, g v (ω v)) =
      ∏ v : Fin M, (p * g v true + (1 - p) * g v false) := by
  unfold FinDist.expect bernoulliProdDist
  dsimp only
  simp_rw [← Finset.prod_mul_distrib]
  have h := (Fintype.prod_sum (fun (v : Fin M) (b : Bool) =>
    (if b then p else 1 - p) * g v b)).symm
  simpa [Fintype.sum_bool] using h

/-- Probability that all coordinates in `S` equal `true` under `bernoulliProdDist` is `p ^ |S|`. -/
theorem bernoulliProd_prob_all_true {M : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin M)) :
    (bernoulliProdDist M hp0 hp1).prob (fun ω => ∀ v ∈ S, ω v = true) = p ^ S.card := by
  rw [FinDist.prob_eq_expect_ite]
  let g : Fin M → Bool → ℝ := fun v b => if v ∈ S then (if b then 1 else 0) else 1
  have hfn : (fun ω : Fin M → Bool => if (∀ v ∈ S, ω v = true) then (1 : ℝ) else 0) =
      (fun ω => ∏ v : Fin M, g v (ω v)) := by
    funext ω
    split_ifs with hall
    · symm
      apply Finset.prod_eq_one
      intro v _
      by_cases hv : v ∈ S
      · simp [g, hv, hall v hv]
      · simp [g, hv]
    · push Not at hall
      obtain ⟨v₀, hv₀S, hv₀f⟩ := hall
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ v₀)
      have hv₀b : ω v₀ = false := by cases h : ω v₀ <;> simp_all
      simp [g, hv₀S, hv₀b]
  rw [hfn, bernoulliProd_expect_prod]
  have hprod : (∏ v : Fin M, (p * g v true + (1 - p) * g v false)) =
      ∏ v : Fin M, if v ∈ S then p else 1 := by
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [g, hv]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  exact congrArg Finset.card (by ext v; simp)

/-- Probability that all coordinates in `S` equal `false` under `bernoulliProdDist` is
`(1 - p) ^ |S|`. -/
theorem bernoulliProd_prob_all_false {M : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin M)) :
    (bernoulliProdDist M hp0 hp1).prob (fun ω => ∀ v ∈ S, ω v = false) = (1 - p) ^ S.card := by
  rw [FinDist.prob_eq_expect_ite]
  let g : Fin M → Bool → ℝ := fun v b => if v ∈ S then (if b then 0 else 1) else 1
  have hfn : (fun ω : Fin M → Bool => if (∀ v ∈ S, ω v = false) then (1 : ℝ) else 0) =
      (fun ω => ∏ v : Fin M, g v (ω v)) := by
    funext ω
    split_ifs with hall
    · symm
      apply Finset.prod_eq_one
      intro v _
      by_cases hv : v ∈ S
      · simp [g, hv, hall v hv]
      · simp [g, hv]
    · push Not at hall
      obtain ⟨v₀, hv₀S, hv₀t⟩ := hall
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ v₀)
      have hv₀b : ω v₀ = true := by cases h : ω v₀ <;> simp_all
      simp [g, hv₀S, hv₀b]
  rw [hfn, bernoulliProd_expect_prod]
  have hprod : (∏ v : Fin M, (p * g v true + (1 - p) * g v false)) =
      ∏ v : Fin M, if v ∈ S then 1 - p else 1 := by
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [g, hv]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  exact congrArg Finset.card (by ext v; simp)

/-- Product-indicator independence: for disjoint coordinate subsets `S₁, S₂`, the events
`∀ v ∈ S₁, ω v = true` and `∀ v ∈ S₂, ω v = true` are independent under `bernoulliProdDist`. -/
theorem bernoulliProd_all_true_indep {M : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S₁ S₂ : Finset (Fin M)} (hdisj : Disjoint S₁ S₂) :
    (bernoulliProdDist M hp0 hp1).expect (fun ω =>
      (if ∀ v ∈ S₁, ω v = true then (1 : ℝ) else 0) *
      (if ∀ v ∈ S₂, ω v = true then (1 : ℝ) else 0)) =
    (bernoulliProdDist M hp0 hp1).expect (fun ω => if ∀ v ∈ S₁, ω v = true then (1 : ℝ) else 0) *
    (bernoulliProdDist M hp0 hp1).expect (fun ω => if ∀ v ∈ S₂, ω v = true then (1 : ℝ) else 0) := by
  have hmul : (fun ω : Fin M → Bool =>
      (if ∀ v ∈ S₁, ω v = true then (1 : ℝ) else 0) *
      (if ∀ v ∈ S₂, ω v = true then (1 : ℝ) else 0)) =
      (fun ω => if ∀ v ∈ S₁ ∪ S₂, ω v = true then (1 : ℝ) else 0) := by
    funext ω
    have hu_iff : (∀ v ∈ S₁ ∪ S₂, ω v = true) ↔
        (∀ v ∈ S₁, ω v = true) ∧ (∀ v ∈ S₂, ω v = true) := by
      simp only [Finset.mem_union]
      exact ⟨fun h => ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩,
        fun ⟨h1, h2⟩ v hv => hv.elim (h1 v) (h2 v)⟩
    simp only [hu_iff]
    by_cases h1 : ∀ v ∈ S₁, ω v = true
    · by_cases h2 : ∀ v ∈ S₂, ω v = true
      · have h12 : (∀ v ∈ S₁, ω v = true) ∧ (∀ v ∈ S₂, ω v = true) := ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
            ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
            ite_eq_left_iff.mpr (fun hn => absurd h12 hn), mul_one]
      · have h12 : ¬ ((∀ v ∈ S₁, ω v = true) ∧ (∀ v ∈ S₂, ω v = true)) := fun h => h2 h.2
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
            ite_eq_right_iff.mpr (fun hp => absurd hp h2),
            ite_eq_right_iff.mpr (fun hp => absurd hp h12), mul_zero]
    · have h12 : ¬ ((∀ v ∈ S₁, ω v = true) ∧ (∀ v ∈ S₂, ω v = true)) := fun h => h1 h.1
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
          ite_eq_right_iff.mpr (fun hp => absurd hp h12), zero_mul]
  rw [hmul, ← FinDist.prob_eq_expect_ite, ← FinDist.prob_eq_expect_ite, ← FinDist.prob_eq_expect_ite,
    bernoulliProd_prob_all_true, bernoulliProd_prob_all_true, bernoulliProd_prob_all_true,
    Finset.card_union_of_disjoint hdisj, pow_add]

/-! ## Section 2: Tight Depth-2 Arbitrary-Gate Wire Lower Bound (`Theorem 8`, `Claims 10–12`) -/

/-- Elementary logarithmic growth bound: for any `ε > 0` and `x > 0`, `Real.log x ≤ x ^ ε / ε`. -/
theorem real_log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

/-- Base-2 logarithm `lg x = Real.logb 2 x` satisfies `Real.logb 2 x ≤ 2 * Real.log x` for `x ≥ 1`. -/
theorem logb2_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * Real.log x := by
  unfold Real.logb
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h2
      linarith
    have h1 := Real.log_le_log (Real.exp_pos _) hexp
    simpa [Real.log_exp] using h1
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
  nlinarith

/-- Bernoulli inequality `(1 - p) ^ d ≥ 1 - d * p` for `0 ≤ p ≤ 1` and `d : Nat`. -/
theorem one_sub_mul_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ d : Nat, 1 - (d : ℝ) * p ≤ (1 - p) ^ d
  | 0 => by simp
  | d + 1 => by
      have ih := one_sub_mul_le_one_sub_pow hp0 hp1 d
      have h1 : 0 ≤ 1 - p := by linarith
      have hdp : 0 ≤ (d : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg p)
      rw [pow_succ]
      push_cast
      nlinarith

/-- A layered depth-2 directed graph `(U, V, W, eUV, eVW)` with `m` input vertices, `vCount`
middle-layer gates, and `n` output gates, where all wires go either `U → V` or `V → W`. -/
structure Depth2Graph (m vCount n : Nat) where
  -- Wires from inputs `Fin m` to middle layer `Fin vCount`.
  eUV : Fin m → Fin vCount → Bool
  -- Wires from middle layer `Fin vCount` to outputs `Fin n`.
  eVW : Fin vCount → Fin n → Bool

namespace Depth2Graph

variable {m vCount n : Nat}

/-- Number of incoming wires to middle vertex `v` from `U`. -/
def degU (G : Depth2Graph m vCount n) (v : Fin vCount) : Nat :=
  ((Finset.univ : Finset (Fin m)).filter (fun u => G.eUV u v = true)).card

/-- Number of outgoing wires from middle vertex `v` to `W`. -/
def degW (G : Depth2Graph m vCount n) (v : Fin vCount) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter (fun w => G.eVW v w = true)).card

/-- Total degree `deg(v) = degU(v) + degW(v)` of a middle-layer vertex `v`. -/
def deg (G : Depth2Graph m vCount n) (v : Fin vCount) : Nat :=
  G.degU v + G.degW v

/-- Out-degree of input `u` into middle-layer subset `A ⊆ V`. -/
def degIn (G : Depth2Graph m vCount n) (A : Finset (Fin vCount)) (u : Fin m) : Nat :=
  (A.filter (fun v => G.eUV u v = true)).card

/-- In-degree of output `w` from middle-layer subset `A ⊆ V`. -/
def degOut (G : Depth2Graph m vCount n) (A : Finset (Fin vCount)) (w : Fin n) : Nat :=
  (A.filter (fun v => G.eVW v w = true)).card

/-- Total number of wires incident to middle-layer subset `A ⊆ V`. -/
def edgesIncident (G : Depth2Graph m vCount n) (A : Finset (Fin vCount)) : Nat :=
  ∑ v ∈ A, G.deg v

/-- Total wire count of `G`: sum of all `U → V` and `V → W` wires. -/
def wireCount (G : Depth2Graph m vCount n) : Nat :=
  G.edgesIncident Finset.univ

/-- Double counting `U → A` wires: `∑ u, degIn A u = ∑ v ∈ A, degU v`. -/
theorem sum_degIn_eq_sum_degU (G : Depth2Graph m vCount n) (A : Finset (Fin vCount)) :
    ∑ u : Fin m, G.degIn A u = ∑ v ∈ A, G.degU v := by
  unfold degIn degU
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- Double counting `A → W` wires: `∑ w, degOut A w = ∑ v ∈ A, degW v`. -/
theorem sum_degOut_eq_sum_degW (G : Depth2Graph m vCount n) (A : Finset (Fin vCount)) :
    ∑ w : Fin n, G.degOut A w = ∑ v ∈ A, G.degW v := by
  unfold degOut degW
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- `∑ u, degIn A u ≤ edgesIncident A`. -/
theorem sum_degIn_le_edgesIncident (G : Depth2Graph m vCount n) (A : Finset (Fin vCount)) :
    ∑ u : Fin m, G.degIn A u ≤ G.edgesIncident A := by
  rw [G.sum_degIn_eq_sum_degU]
  exact Finset.sum_le_sum (fun v _ => Nat.le_add_right _ _)

/-- `∑ w, degOut A w ≤ edgesIncident A`. -/
theorem sum_degOut_le_edgesIncident (G : Depth2Graph m vCount n) (A : Finset (Fin vCount)) :
    ∑ w : Fin n, G.degOut A w ≤ G.edgesIncident A := by
  rw [G.sum_degOut_eq_sum_degW]
  exact Finset.sum_le_sum (fun v _ => Nat.le_add_left _ _)

/-- Canonical vertex-index embeddings of `U`, `V`, `W` into `Fin (m + vCount + n)`. -/
def inEmb (m vCount n : Nat) : Fin m ↪ Fin (m + vCount + n) :=
  ⟨fun u => ⟨u.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Canonical middle-layer embedding `Fin vCount ↪ Fin (m + vCount + n)`. -/
def midEmb (m vCount n : Nat) : Fin vCount ↪ Fin (m + vCount + n) :=
  ⟨fun v => ⟨m + v.val, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Canonical output-layer embedding `Fin n ↪ Fin (m + vCount + n)`. -/
def outEmb (m vCount n : Nat) : Fin n ↪ Fin (m + vCount + n) :=
  ⟨fun w => ⟨m + vCount + w.val, by omega⟩,
    fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Value of `inEmb`. -/
@[simp] theorem inEmb_val (m vCount n : Nat) (u : Fin m) : (inEmb m vCount n u).val = u.val := rfl

/-- Value of `midEmb`. -/
@[simp] theorem midEmb_val (m vCount n : Nat) (v : Fin vCount) :
    (midEmb m vCount n v).val = m + v.val := rfl

/-- Value of `outEmb`. -/
@[simp] theorem outEmb_val (m vCount n : Nat) (w : Fin n) :
    (outEmb m vCount n w).val = m + vCount + w.val := rfl

/-- Underlying directed graph of `G : Depth2Graph m vCount n` on `Fin (m + vCount + n)`. -/
def toDiGraph (G : Depth2Graph m vCount n) : DiGraph (Fin (m + vCount + n)) where
  edge x y :=
    if hx : x.val < m then
      if hy1 : m ≤ y.val ∧ y.val < m + vCount then
        G.eUV ⟨x.val, hx⟩ ⟨y.val - m, by omega⟩
      else false
    else if hx2 : x.val < m + vCount then
      if hy2 : m + vCount ≤ y.val then
        G.eVW ⟨x.val - m, by omega⟩ ⟨y.val - (m + vCount), by omega⟩
      else false
    else false

/-- Disjointness of `inEmb` and `midEmb`. -/
theorem inEmb_ne_midEmb (m vCount n : Nat) (u : Fin m) (v : Fin vCount) :
    inEmb m vCount n u ≠ midEmb m vCount n v := by
  intro h; have hv := congrArg Fin.val h; simp at hv; have := u.isLt; omega

/-- Disjointness of `inEmb` and `outEmb`. -/
theorem inEmb_ne_outEmb (m vCount n : Nat) (u : Fin m) (w : Fin n) :
    inEmb m vCount n u ≠ outEmb m vCount n w := by
  intro h; have hv := congrArg Fin.val h; simp at hv; have := u.isLt; omega

/-- Disjointness of `midEmb` and `outEmb`. -/
theorem midEmb_ne_outEmb (m vCount n : Nat) (v : Fin vCount) (w : Fin n) :
    midEmb m vCount n v ≠ outEmb m vCount n w := by
  intro h; have hv := congrArg Fin.val h; simp at hv; have := v.isLt; omega

/-- Directed edge lookup from input layer to middle layer in `toDiGraph`. -/
theorem toDiGraph_edge_in_mid (G : Depth2Graph m vCount n) (u : Fin m) (v : Fin vCount) :
    G.toDiGraph.edge (inEmb m vCount n u) (midEmb m vCount n v) = G.eUV u v := by
  simp [toDiGraph]

/-- Directed edge lookup from middle layer to output layer in `toDiGraph`. -/
theorem toDiGraph_edge_mid_out (G : Depth2Graph m vCount n) (v : Fin vCount) (w : Fin n) :
    G.toDiGraph.edge (midEmb m vCount n v) (outEmb m vCount n w) = G.eVW v w := by
  simp [toDiGraph]

/-- Every simple directed path in `G.toDiGraph` from `X.map inEmb` to `Y.map outEmb` has exact
form `[inEmb u, midEmb v, outEmb w]` with `u ∈ X`, `w ∈ Y`, `eUV u v = true`, `eVW v w = true`. -/
theorem path_triple_form (G : Depth2Graph m vCount n) {X : Finset (Fin m)} {Y : Finset (Fin n)}
    {p : List (Fin (m + vCount + n))}
    (hp : G.toDiGraph.IsXYPath (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) p) :
    ∃ (u : Fin m) (v : Fin vCount) (w : Fin n),
      u ∈ X ∧ w ∈ Y ∧ G.eUV u v = true ∧ G.eVW v w = true ∧
      p = [inEmb m vCount n u, midEmb m vCount n v, outEmb m vCount n w] := by
  obtain ⟨hw, _, hhd, hlast⟩ := hp
  cases p with
  | nil => exact False.elim hw
  | cons a rest =>
      have haX : a ∈ X.map (inEmb m vCount n) := by simpa using hhd
      rcases Finset.mem_map.mp haX with ⟨u, huX, rfl⟩
      cases rest with
      | nil =>
          have hY : inEmb m vCount n u ∈ Y.map (outEmb m vCount n) := by simpa using hlast
          rcases Finset.mem_map.mp hY with ⟨w, _, heq⟩
          have hv : (outEmb m vCount n w).val = (inEmb m vCount n u).val := congrArg Fin.val heq
          simp only [outEmb_val, inEmb_val] at hv
          omega
      | cons b rest2 =>
          have hab : G.toDiGraph.edge (inEmb m vCount n u) b = true := hw.1
          simp only [toDiGraph, inEmb_val, u.isLt, ↓reduceDIte] at hab
          split_ifs at hab with hb_mid
          let v : Fin vCount := ⟨b.val - m, by omega⟩
          have hb_eq : b = midEmb m vCount n v := Fin.ext (by rw [midEmb_val]; dsimp [v]; omega)
          have heUV : G.eUV u v = true := by simpa [v] using hab
          cases rest2 with
          | nil =>
              have hY : b ∈ Y.map (outEmb m vCount n) := by simpa using hlast
              rcases Finset.mem_map.mp hY with ⟨w, _, heq⟩
              have hv : (outEmb m vCount n w).val = b.val := congrArg Fin.val heq
              simp only [outEmb_val] at hv
              omega
          | cons c rest3 =>
              have hbc : G.toDiGraph.edge b c = true := hw.2.1
              simp only [toDiGraph, show ¬(b.val < m) by omega, hb_mid.2, ↓reduceDIte] at hbc
              split_ifs at hbc with hc_out
              let w : Fin n := ⟨c.val - (m + vCount), by omega⟩
              have hc_eq : c = outEmb m vCount n w := Fin.ext (by rw [outEmb_val]; dsimp [w]; omega)
              have heVW : G.eVW v w = true := by simpa [v, w] using hbc
              cases rest3 with
              | nil =>
                  have hY : c ∈ Y.map (outEmb m vCount n) := by simpa using hlast
                  rcases Finset.mem_map.mp hY with ⟨w', hw'Y, heq⟩
                  have hww' : w' = w := (outEmb m vCount n).injective (heq.trans hc_eq)
                  subst hww'
                  exact ⟨u, v, w, huX, hw'Y, heUV, heVW, by rw [hb_eq, hc_eq]⟩
              | cons d rest4 =>
                  have hcd : G.toDiGraph.edge c d = true := hw.2.2.1
                  simp only [toDiGraph, show ¬(c.val < m) by omega,
                    show ¬(c.val < m + vCount) by omega, ↓reduceDIte] at hcd
                  exact False.elim (Bool.noConfusion hcd)

/-- Number of all 2-hop paths `(u, v, w)` connecting `X` and `Y` through middle subset `Vl`. -/
def allPathsVia (G : Depth2Graph m vCount n) (Vl : Finset (Fin vCount))
    (X : Finset (Fin m)) (Y : Finset (Fin n)) : Nat :=
  ((X ×ˢ (Vl ×ˢ Y)).filter (fun t => G.eUV t.1 t.2.1 = true ∧ G.eVW t.2.1 t.2.2 = true)).card

/-- **Path Decomposition Inequality:** If `Vh, Vm, Vl` partition `Fin vCount` and no `2`-hop path
connects `U'` to `W'` via `Vm`, then for every `X ⊆ U'` and every `Y ⊆ W`:
`maxDisjointPaths G X Y ≤ |Vh| + |Y \ W'| + allPathsVia G Vl X Y`. -/
theorem maxDisjointPaths_le_decomp (G : Depth2Graph m vCount n)
    (Vh Vm Vl : Finset (Fin vCount)) (hcover : ∀ v : Fin vCount, v ∈ Vh ∨ v ∈ Vm ∨ v ∈ Vl)
    {U' : Finset (Fin m)} {W' : Finset (Fin n)}
    (hno_Vm : ∀ u ∈ U', ∀ v ∈ Vm, ∀ w ∈ W', ¬ (G.eUV u v = true ∧ G.eVW v w = true))
    {X : Finset (Fin m)} (hXU : X ⊆ U') (Y : Finset (Fin n)) :
    G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) ≤
      Vh.card + (Y \ W').card + G.allPathsVia Vl X Y := by
  set r := G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n))
  obtain ⟨P, hP, hdisj⟩ :=
    G.toDiGraph.hasDisjointPaths_maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n))
  have htri : ∀ i : Fin r, ∃ (u : Fin m) (v : Fin vCount) (w : Fin n),
      u ∈ X ∧ w ∈ Y ∧ G.eUV u v = true ∧ G.eVW v w = true ∧
      P i = [inEmb m vCount n u, midEmb m vCount n v, outEmb m vCount n w] :=
    fun i => G.path_triple_form (hP i)
  choose uP vP wP huX hwY heUV heVW hPeq using htri
  -- Partition `Fin r` into `Ih` (`vP i ∈ Vh`), `Im` (`vP i ∈ Vm`), `Il` (`vP i ∈ Vl`).
  let Ih : Finset (Fin r) := Finset.univ.filter (fun i => vP i ∈ Vh)
  let Im : Finset (Fin r) := Finset.univ.filter (fun i => vP i ∈ Vm)
  let Il : Finset (Fin r) := Finset.univ.filter (fun i => vP i ∈ Vl)
  have hcov : (Finset.univ : Finset (Fin r)) ⊆ Ih ∪ Im ∪ Il := by
    intro i _
    rcases hcover (vP i) with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
  have hr_le : r ≤ Ih.card + Im.card + Il.card := by
    calc r = (Finset.univ : Finset (Fin r)).card := by simp
      _ ≤ (Ih ∪ Im ∪ Il).card := Finset.card_le_card hcov
      _ ≤ (Ih ∪ Im).card + Il.card := Finset.card_union_le _ _
      _ ≤ Ih.card + Im.card + Il.card := by linarith [Finset.card_union_le Ih Im]
  -- `|Ih| ≤ |Vh|` since `vP` is injective (vertex-disjoint paths!).
  have hvP_inj : Function.Injective vP := by
    intro i j hij
    by_contra hne
    have hm1 : midEmb m vCount n (vP i) ∈ P i := by rw [hPeq i]; simp
    have hm2 : midEmb m vCount n (vP i) ∈ P j := by rw [hPeq j, hij]; simp
    exact hdisj i j hne _ hm1 hm2
  have hIh_le : Ih.card ≤ Vh.card := by
    calc Ih.card = (Ih.image vP).card := (Finset.card_image_of_injective Ih hvP_inj).symm
      _ ≤ Vh.card := Finset.card_le_card (by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
  -- `|Im| ≤ |Y \ W'|` since `wP` is injective and maps `Im` into `Y \ W'`.
  have hwP_inj : Function.Injective wP := by
    intro i j hij
    by_contra hne
    have hm1 : outEmb m vCount n (wP i) ∈ P i := by rw [hPeq i]; simp
    have hm2 : outEmb m vCount n (wP i) ∈ P j := by rw [hPeq j, hij]; simp
    exact hdisj i j hne _ hm1 hm2
  have hIm_le : Im.card ≤ (Y \ W').card := by
    calc Im.card = (Im.image wP).card := (Finset.card_image_of_injective Im hwP_inj).symm
      _ ≤ (Y \ W').card := Finset.card_le_card (by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
          have hvVm : vP i ∈ Vm := (Finset.mem_filter.mp hi).2
          have hw_not_W' : wP i ∉ W' := fun hwW' =>
            hno_Vm (uP i) (hXU (huX i)) (vP i) hvVm (wP i) hwW' ⟨heUV i, heVW i⟩
          exact Finset.mem_sdiff.mpr ⟨hwY i, hw_not_W'⟩)
  -- `|Il| ≤ allPathsVia G Vl X Y` since `i ↦ (uP i, vP i, wP i)` is injective into valid triples.
  have hIl_le : Il.card ≤ G.allPathsVia Vl X Y := by
    let trip : Fin r → Fin m × Fin vCount × Fin n := fun i => (uP i, vP i, wP i)
    have htrip_inj : Function.Injective trip := fun i j hij => hvP_inj (congrArg (fun t => t.2.1) hij)
    calc Il.card = (Il.image trip).card := (Finset.card_image_of_injective Il htrip_inj).symm
      _ ≤ G.allPathsVia Vl X Y := Finset.card_le_card (by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huX i,
            Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, hwY i⟩⟩, heUV i, heVW i⟩)
  omega

/-- Exact identity for summing `|Y \ W'|` over all `k`-element subsets `Y ⊆ Fin n`:
`n * ∑ Y ∈ powersetCard k univ, |Y \ W'| = k * |univ \ W'| * Nat.choose n k`. -/
theorem sum_sdiff_powersetCard {n k : Nat} (hkn : k ≤ n) (W' : Finset (Fin n)) :
    n * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (Y \ W').card =
      k * ((Finset.univ : Finset (Fin n)) \ W').card * Nat.choose n k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hsum_swap :
        ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (Y \ W').card =
        ∑ w ∈ (Finset.univ : Finset (Fin n)) \ W',
          ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => w ∈ Y)).card := by
      simp_rw [Finset.card_eq_sum_ones]
      have h1 : ∀ Y : Finset (Fin n),
          (∑ _w ∈ Y \ W', (1 : Nat)) = ∑ w ∈ Finset.univ \ W', if w ∈ Y then 1 else 0 := by
        intro Y
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr
        · ext w; simp [and_comm]
        · intro _ _; rfl
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      simp
    have hcard_mem : ∀ w : Fin n,
        ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => w ∈ Y)).card =
          Nat.choose (n - 1) (k - 1) := by
      intro w
      have hbij :
          ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => w ∈ Y)).card =
          (((Finset.univ : Finset (Fin n)).erase w).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun Y _ => Y.erase w) ?_ ?_ ?_
        · intro Y hY
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hY
          refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
          rw [Finset.card_erase_of_mem hY.2, hY.1]
        · intro Y₁ h₁ Y₂ h₂ heq
          have hw₁ := (Finset.mem_filter.mp h₁).2
          have hw₂ := (Finset.mem_filter.mp h₂).2
          rw [← Finset.insert_erase hw₁, ← Finset.insert_erase hw₂, heq]
        · intro Z hZ
          obtain ⟨hZsub, hZcard⟩ := Finset.mem_powersetCard.mp hZ
          have hwZ : w ∉ Z := fun hw => (Finset.mem_erase.mp (hZsub hw)).1 rfl
          refine ⟨insert w Z, ?_, Finset.erase_insert hwZ⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨by rw [Finset.card_insert_of_notMem hwZ, hZcard]; omega, Finset.mem_insert_self w Z⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ, Fintype.card_fin]
    rw [hsum_swap]
    simp_rw [hcard_mem]
    rw [Finset.sum_const, smul_eq_mul]
    have hbinom : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hn1 : 1 ≤ n := by omega
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h
      linarith
    calc n * ((Finset.univ \ W').card * Nat.choose (n - 1) (k - 1))
        = (Finset.univ \ W').card * (n * Nat.choose (n - 1) (k - 1)) := by ring
      _ = (Finset.univ \ W').card * (k * Nat.choose n k) := by rw [hbinom]
      _ = k * (Finset.univ \ W').card * Nat.choose n k := by ring

/-- Exact identity for summing `allPathsVia G Vl X Y` over `X ∈ powersetCard k U'` and
`Y ∈ powersetCard k univ`:
`|U'| * n * ∑ X, ∑ Y, allPathsVia G Vl X Y = k^2 * allPathsVia G Vl U' univ * C(|U'|, k) * C(n, k)`. -/
theorem sum_allPathsVia_powersetCard (G : Depth2Graph m vCount n)
    (Vl : Finset (Fin vCount)) (U' : Finset (Fin m)) {k : Nat}
    (hkU : k ≤ U'.card) (hkn : k ≤ n) :
    U'.card * n *
        ∑ X ∈ U'.powersetCard k,
          ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, G.allPathsVia Vl X Y =
      k * k * G.allPathsVia Vl U' Finset.univ * Nat.choose U'.card k * Nat.choose n k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.zero_mul, Finset.powersetCard_zero, Finset.sum_singleton, allPathsVia,
      Finset.empty_product, Finset.filter_empty, Finset.card_empty, mul_zero]
  · let T := (U' ×ˢ (Vl ×ˢ (Finset.univ : Finset (Fin n)))).filter
      (fun t => G.eUV t.1 t.2.1 = true ∧ G.eVW t.2.1 t.2.2 = true)
    have hTcard : T.card = G.allPathsVia Vl U' Finset.univ := rfl
    have hpath_eq : ∀ X ∈ U'.powersetCard k, ∀ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.allPathsVia Vl X Y = ∑ t ∈ T, if t.1 ∈ X ∧ t.2.2 ∈ Y then 1 else 0 := by
      intro X hX Y hY
      have hXsub : X ⊆ U' := (Finset.mem_powersetCard.mp hX).1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      unfold allPathsVia
      congr 1
      ext ⟨u, v, w⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨hu, hv, hw⟩, he⟩; exact ⟨⟨⟨hXsub hu, hv⟩, he⟩, hu, hw⟩
      · rintro ⟨⟨⟨_, hv⟩, he⟩, hu, hw⟩; exact ⟨⟨hu, hv, hw⟩, he⟩
    have hsum_eq :
        ∑ X ∈ U'.powersetCard k,
          ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, G.allPathsVia Vl X Y =
        ∑ t ∈ T,
          (U'.powersetCard k |>.filter (fun X => t.1 ∈ X)).card *
          ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => t.2.2 ∈ Y)).card := by
      calc ∑ X ∈ U'.powersetCard k,
            ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, G.allPathsVia Vl X Y
          = ∑ X ∈ U'.powersetCard k,
              ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                ∑ t ∈ T, if t.1 ∈ X ∧ t.2.2 ∈ Y then 1 else 0 := by
            apply Finset.sum_congr rfl; intro X hX
            apply Finset.sum_congr rfl; intro Y hY
            exact hpath_eq X hX Y hY
        _ = ∑ X ∈ U'.powersetCard k,
              ∑ t ∈ T,
                ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  if t.1 ∈ X ∧ t.2.2 ∈ Y then 1 else 0 := by
            apply Finset.sum_congr rfl; intro X _
            exact Finset.sum_comm
        _ = ∑ t ∈ T,
              ∑ X ∈ U'.powersetCard k,
                ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  if t.1 ∈ X ∧ t.2.2 ∈ Y then 1 else 0 := Finset.sum_comm
        _ = ∑ t ∈ T,
              (U'.powersetCard k |>.filter (fun X => t.1 ∈ X)).card *
              ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => t.2.2 ∈ Y)).card := by
            apply Finset.sum_congr rfl
            intro t _
            have hinner : ∀ X : Finset (Fin m),
                (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  if t.1 ∈ X ∧ t.2.2 ∈ Y then 1 else 0) =
                if t.1 ∈ X then
                  ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => t.2.2 ∈ Y)).card
                else 0 := by
              intro X
              by_cases h1 : t.1 ∈ X
              · simp [h1]
              · simp [h1]
            simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              smul_eq_mul]
    have hcard_mem_set : ∀ {α : Type} [DecidableEq α] (S : Finset α) (x : α), x ∈ S →
        (S.powersetCard k |>.filter (fun A => x ∈ A)).card = Nat.choose (S.card - 1) (k - 1) := by
      intro α _ S x hxS
      have hbij :
          (S.powersetCard k |>.filter (fun A => x ∈ A)).card =
          ((S.erase x).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun A _ => A.erase x) ?_ ?_ ?_
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
          refine Finset.mem_powersetCard.mpr ⟨fun y hy => Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hy).1, hA.1.1 (Finset.mem_of_mem_erase hy)⟩, ?_⟩
          rw [Finset.card_erase_of_mem hA.2, hA.1.2]
        · intro A₁ h₁ A₂ h₂ heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq]
        · intro Z hZ
          obtain ⟨hZsub, hZcard⟩ := Finset.mem_powersetCard.mp hZ
          have hxZ : x ∉ Z := fun hx => (Finset.mem_erase.mp (hZsub hx)).1 rfl
          refine ⟨insert x Z, ?_, Finset.erase_insert hxZ⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨fun y hy => ?_, by rw [Finset.card_insert_of_notMem hxZ, hZcard]; omega⟩,
            Finset.mem_insert_self x Z⟩
          rcases Finset.mem_insert.mp hy with rfl | hyZ
          · exact hxS
          · exact Finset.mem_of_mem_erase (hZsub hyZ)
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hxS]
    rw [hsum_eq]
    have hTsum :
        ∑ t ∈ T,
          (U'.powersetCard k |>.filter (fun X => t.1 ∈ X)).card *
          ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => t.2.2 ∈ Y)).card =
        T.card * (Nat.choose (U'.card - 1) (k - 1) * Nat.choose (n - 1) (k - 1)) := by
      calc ∑ t ∈ T, _
          = ∑ _t ∈ T, Nat.choose (U'.card - 1) (k - 1) * Nat.choose (n - 1) (k - 1) := by
            apply Finset.sum_congr rfl
            intro t ht
            have ht1 : t.1 ∈ U' := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
            have h1 : (U'.powersetCard k |>.filter (fun X => t.1 ∈ X)).card =
                Nat.choose (U'.card - 1) (k - 1) := hcard_mem_set U' t.1 ht1
            have h2 : ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun Y => t.2.2 ∈ Y)).card =
                Nat.choose (n - 1) (k - 1) := by
              simpa [Finset.card_univ, Fintype.card_fin] using
                hcard_mem_set (Finset.univ : Finset (Fin n)) t.2.2 (Finset.mem_univ _)
            rw [h1, h2]
        _ = T.card * (Nat.choose (U'.card - 1) (k - 1) * Nat.choose (n - 1) (k - 1)) := by
            simp [Finset.sum_const, smul_eq_mul]
    rw [hTsum, hTcard]
    have hbU : U'.card * Nat.choose (U'.card - 1) (k - 1) = k * Nat.choose U'.card k := by
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hU1 : 1 ≤ U'.card := by omega
      have h := Nat.add_one_mul_choose_eq (U'.card - 1) (k - 1)
      rw [show U'.card - 1 + 1 = U'.card by omega, show k - 1 + 1 = k by omega] at h
      linarith
    have hbN : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hn1 : 1 ≤ n := by omega
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h
      linarith
    calc U'.card * n * (G.allPathsVia Vl U' Finset.univ *
            (Nat.choose (U'.card - 1) (k - 1) * Nat.choose (n - 1) (k - 1)))
        = G.allPathsVia Vl U' Finset.univ *
            ((U'.card * Nat.choose (U'.card - 1) (k - 1)) * (n * Nat.choose (n - 1) (k - 1))) := by ring
      _ = G.allPathsVia Vl U' Finset.univ *
            ((k * Nat.choose U'.card k) * (k * Nat.choose n k)) := by rw [hbU, hbN]
      _ = k * k * G.allPathsVia Vl U' Finset.univ * Nat.choose U'.card k * Nat.choose n k := by ring

/-- Upper bound on `allPathsVia G Vl U' univ` from maximum out-degree on `U'` and maximum
`W`-degree on `Vl`. -/
theorem allPathsVia_le_mul_bounds (G : Depth2Graph m vCount n) (Vl : Finset (Fin vCount))
    (U' : Finset (Fin m)) {Du Dv : ℝ} (hDv : 0 ≤ Dv)
    (hu_bd : ∀ u ∈ U', (G.degIn Finset.univ u : ℝ) ≤ Du)
    (hv_bd : ∀ v ∈ Vl, (G.degW v : ℝ) ≤ Dv) :
    (G.allPathsVia Vl U' Finset.univ : ℝ) ≤ (U'.card : ℝ) * Du * Dv := by
  have hnat : G.allPathsVia Vl U' Finset.univ =
      ∑ u ∈ U', ∑ v ∈ Vl.filter (fun v => G.eUV u v = true), G.degW v := by
    unfold allPathsVia degW
    simp only [Finset.card_filter]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_product]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases huv : G.eUV u v = true
    · simp [huv]
    · simp [huv]
  rw [hnat, Nat.cast_sum]
  calc ∑ u ∈ U', ((∑ v ∈ Vl.filter (fun v => G.eUV u v = true), G.degW v : Nat) : ℝ)
      ≤ ∑ u ∈ U', Du * Dv := by
        apply Finset.sum_le_sum
        intro u hu
        rw [Nat.cast_sum]
        calc ∑ v ∈ Vl.filter (fun v => G.eUV u v = true), (G.degW v : ℝ)
            ≤ ∑ _v ∈ Vl.filter (fun v => G.eUV u v = true), Dv :=
              Finset.sum_le_sum (fun v hv => hv_bd v (Finset.mem_filter.mp hv).1)
          _ = ((Vl.filter (fun v => G.eUV u v = true)).card : ℝ) * Dv := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (G.degIn Finset.univ u : ℝ) * Dv := by
              apply mul_le_mul_of_nonneg_right _ hDv
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ ≤ Du * Dv := mul_le_mul_of_nonneg_right (hu_bd u hu) hDv
    _ = (U'.card : ℝ) * Du * Dv := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Claim 10 (Asymmetric Hansel Edge Deletion — Parametric Deterministic Form):**
Given a middle-layer subset `Vm`, good subsets `Ugood ⊆ U`, `Wgood ⊆ W`, probability `p ∈ (0, 1)`,
and degree caps `dU_max, dW_max, C_dep` satisfying the Markov (`(3 * p * dW_max) * |Wgood| ≤ ...`)
and Chebyshev (`C_dep / ((1/4) * μ_lb) < 1/3`) conditions, there exist subsets `U' ⊆ Ugood` and
`W' ⊆ Wgood` with NO `2`-hop paths from `U'` to `W'` through `Vm` such that simultaneously:
`((1 - 3 * p * dW_max) * |Wgood|) ≤ |W'|` and `(1 / 2) * μ_lb ≤ |U'|`. -/
theorem claim10_asymmetric_hansel_pruning (G : Depth2Graph m vCount n)
    (Vm : Finset (Fin vCount)) (Ugood : Finset (Fin m)) (Wgood : Finset (Fin n))
    {p dW_max C_dep mu_lb : ℝ}
    (hUgood_ne : Ugood.Nonempty)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hdW0 : 0 ≤ dW_max) (hC0 : 0 ≤ C_dep) (hmu_pos : 0 < mu_lb)
    (hW_deg : ∀ w ∈ Wgood, (G.degOut Vm w : ℝ) ≤ dW_max)
    (hU_prob_lb : ∀ u ∈ Ugood, mu_lb ≤ (Ugood.card : ℝ) * p ^ G.degIn Vm u)
    (hDep_bd : ∀ u ∈ Ugood,
      ((Ugood.filter (fun u' => ∃ v ∈ Vm, G.eUV u v = true ∧ G.eUV u' v = true)).card : ℝ) ≤ C_dep)
    (hCheb : C_dep / ((1 / 2 : ℝ) ^ 2 * mu_lb) < 1 / 3) :
    ∃ (U' : Finset (Fin m)) (W' : Finset (Fin n)),
      U' ⊆ Ugood ∧ W' ⊆ Wgood ∧
      (∀ u ∈ U', ∀ v ∈ Vm, ∀ w ∈ W', ¬ (G.eUV u v = true ∧ G.eVW v w = true)) ∧
      (1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ (W'.card : ℝ) ∧
      (1 / 2 : ℝ) * mu_lb ≤ (U'.card : ℝ) := by
  classical
  -- Random outcome `ω : Fin vCount → Bool`:
  -- `ω v = true` removes all `V → W` edges from `v` (prob `p`);
  -- `ω v = false` removes all `U → V` edges to `v` (prob `1 - p`).
  let dist := bernoulliProdDist vCount (le_of_lt hp0) hp1
  let Wsurv (ω : Fin vCount → Bool) : Finset (Fin n) :=
    Wgood.filter (fun w => ∀ v ∈ Vm, G.eVW v w = true → ω v = false)
  let Usurv (ω : Fin vCount → Bool) : Finset (Fin m) :=
    Ugood.filter (fun u => ∀ v ∈ Vm, G.eUV u v = true → ω v = true)
  -- For EVERY outcome `ω`, no 2-hop path connects `Usurv ω` to `Wsurv ω` via `Vm`!
  have hno_path : ∀ ω u, u ∈ Usurv ω → ∀ v ∈ Vm, ∀ w, w ∈ Wsurv ω →
      ¬ (G.eUV u v = true ∧ G.eVW v w = true) := by
    intro ω u hu v hv w hw ⟨huv, hvw⟩
    have ht : ω v = true := (Finset.mem_filter.mp hu).2 v hv huv
    have hf : ω v = false := (Finset.mem_filter.mp hw).2 v hv hvw
    exact Bool.noConfusion (ht.symm.trans hf)
  -- Part 1: Markov bound on `|Wgood \ Wsurv ω|`.
  let Wlost (ω : Fin vCount → Bool) : ℝ := ((Wgood \ Wsurv ω).card : ℝ)
  have hEWlost : dist.expect Wlost ≤ p * dW_max * (Wgood.card : ℝ) := by
    have hWlost_eq : ∀ ω, Wlost ω =
        ∑ w ∈ Wgood, if ¬ (∀ v ∈ Vm.filter (fun v => G.eVW v w = true), ω v = false) then (1 : ℝ) else 0 := by
      intro ω
      unfold Wlost
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact congrArg Finset.card (by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_filter, Wsurv]
        constructor
        · rintro ⟨hw, hnot⟩
          refine ⟨hw, fun hall => hnot ⟨hw, fun v hv hvw => hall v ⟨hv, hvw⟩⟩⟩
        · rintro ⟨hw, hnot⟩
          refine ⟨hw, fun ⟨_, hall⟩ => hnot (fun v hv => hall v hv.1 hv.2)⟩)
    have hWlost_fn : Wlost = fun ω =>
        ∑ w ∈ Wgood, if ¬ (∀ v ∈ Vm.filter (fun v => G.eVW v w = true), ω v = false) then (1 : ℝ) else 0 :=
      funext hWlost_eq
    rw [hWlost_fn, dist.expect_sum]
    calc ∑ w ∈ Wgood, dist.expect (fun ω =>
            if ¬ (∀ v ∈ Vm.filter (fun v => G.eVW v w = true), ω v = false) then (1 : ℝ) else 0)
        ≤ ∑ _w ∈ Wgood, p * dW_max := by
          apply Finset.sum_le_sum
          intro w hw
          rw [← FinDist.prob_eq_expect_ite, FinDist.prob_not,
            bernoulliProd_prob_all_false (le_of_lt hp0) hp1]
          have hbern := one_sub_mul_le_one_sub_pow (le_of_lt hp0) hp1 (G.degOut Vm w)
          have hdeg : ((Vm.filter (fun v => G.eVW v w = true)).card : ℝ) ≤ dW_max := hW_deg w hw
          have hcard_eq : (Vm.filter (fun v => G.eVW v w = true)).card = G.degOut Vm w := rfl
          rw [hcard_eq] at hdeg ⊢
          have hmul := mul_le_mul_of_nonneg_left hdeg (le_of_lt hp0)
          linarith
      _ = p * dW_max * (Wgood.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hProbW_fail : dist.prob (fun ω => ¬ ((1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ ((Wsurv ω).card : ℝ))) ≤
      1 / 3 := by
    by_cases hzero : p * dW_max * (Wgood.card : ℝ) = 0
    · -- If `dW_max = 0` or `Wgood = ∅`, then `Wlost ω = 0` everywhere so failure prob is `0`.
      have hsub : Finset.univ.filter
          (fun ω => ¬ ((1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ ((Wsurv ω).card : ℝ))) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
        rcases mul_eq_zero.mp hzero with hpd | hWc
        · rcases mul_eq_zero.mp hpd with hpz | hd0
          · linarith
          · have hsubW : Wsurv ω = Wgood := by
              ext w
              simp only [Wsurv, Finset.mem_filter, and_iff_left_iff_imp]
              intro hw v hv hvw
              have hpos : 0 < G.degOut Vm w := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hvw⟩⟩
              have hle := hW_deg w hw
              rw [hd0] at hle
              have : (1 : ℝ) ≤ (G.degOut Vm w : ℝ) := by exact_mod_cast hpos
              linarith
            rw [hsubW, hd0]; ring_nf; exact le_rfl
        · have hW0 : Wgood.card = 0 := by exact_mod_cast hWc
          rw [hW0]; simp
      unfold FinDist.prob
      rw [hsub, Finset.sum_empty]
      norm_num
    · have hpos_t : 0 < 3 * p * dW_max * (Wgood.card : ℝ) := by
        have hnn : 0 ≤ p * dW_max * (Wgood.card : ℝ) :=
          mul_nonneg (mul_nonneg (le_of_lt hp0) hdW0) (Nat.cast_nonneg _)
        have hlt : 0 < p * dW_max * (Wgood.card : ℝ) := lt_of_le_of_ne hnn (Ne.symm hzero)
        linarith
      have hsub : Finset.univ.filter
            (fun ω => ¬ ((1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ ((Wsurv ω).card : ℝ))) ⊆
          Finset.univ.filter (fun ω => 3 * p * dW_max * (Wgood.card : ℝ) ≤ Wlost ω) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        have hcard_add : (Wsurv ω).card + (Wgood \ Wsurv ω).card = Wgood.card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hcard_r : ((Wsurv ω).card : ℝ) + Wlost ω = (Wgood.card : ℝ) := by
          unfold Wlost; exact_mod_cast hcard_add
        linarith
      calc dist.prob (fun ω => ¬ ((1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ ((Wsurv ω).card : ℝ)))
          ≤ dist.prob (fun ω => 3 * p * dW_max * (Wgood.card : ℝ) ≤ Wlost ω) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => dist.nonneg ω)
        _ ≤ dist.expect Wlost / (3 * p * dW_max * (Wgood.card : ℝ)) :=
            dist.markov_ineq (fun ω => Nat.cast_nonneg _) hpos_t
        _ ≤ (p * dW_max * (Wgood.card : ℝ)) / (3 * p * dW_max * (Wgood.card : ℝ)) :=
            div_le_div_of_nonneg_right hEWlost (le_of_lt hpos_t)
        _ = 1 / 3 := by
            rw [show 3 * p * dW_max * (Wgood.card : ℝ) = 3 * (p * dW_max * (Wgood.card : ℝ)) by ring,
              mul_comm (3 : ℝ), ← div_div, div_self hzero]
  -- Part 2: Chebyshev (`Lemma 9`) bound on `|Usurv ω|`.
  let eU : Fin Ugood.card ≃ {u : Fin m // u ∈ Ugood} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Ugood)).symm
  let Xind : Fin Ugood.card → (Fin vCount → Bool) → ℝ :=
    fun i ω => if ∀ v ∈ Vm.filter (fun v => G.eUV (eU i).val v = true), ω v = true then 1 else 0
  let Dep : Fin Ugood.card → Finset (Fin Ugood.card) :=
    fun i => Finset.univ.filter (fun j =>
      ∃ v ∈ Vm, G.eUV (eU i).val v = true ∧ G.eUV (eU j).val v = true)
  have hS_eq : ∀ ω, (∑ i : Fin Ugood.card, Xind i ω) = ((Usurv ω).card : ℝ) := by
    intro ω
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun i _ => (eU i).val) ?_ ?_ ?_
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨(eU i).property, fun v hv huv => h1 v (Finset.mem_filter.mpr ⟨hv, huv⟩)⟩
    · intro i₁ _ i₂ _ h; exact eU.injective (Subtype.ext h)
    · intro u hu
      obtain ⟨huG, huP⟩ := Finset.mem_filter.mp hu
      refine ⟨eU.symm ⟨u, huG⟩, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      have h1 := Finset.mem_filter.mp hv
      have heq : (eU (eU.symm ⟨u, huG⟩)).val = u := by simp
      exact huP v h1.1 (heq ▸ h1.2)
  have hmu_ge : mu_lb ≤ dist.expect (fun ω => ∑ i : Fin Ugood.card, Xind i ω) := by
    rw [dist.expect_sum]
    have hUpos : 0 < Ugood.card := hUgood_ne.card_pos
    calc mu_lb = (1 / (Ugood.card : ℝ)) * ∑ _i : Fin Ugood.card, mu_lb := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hne : (Ugood.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hUpos
          field_simp
      _ ≤ (1 / (Ugood.card : ℝ)) * ∑ i : Fin Ugood.card, (Ugood.card : ℝ) * dist.expect (Xind i) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro i _
          have hprob : dist.expect (Xind i) = p ^ G.degIn Vm (eU i).val := by
            rw [← FinDist.prob_eq_expect_ite, bernoulliProd_prob_all_true (le_of_lt hp0) hp1]
            rfl
          rw [hprob]
          exact hU_prob_lb (eU i).val (eU i).property
      _ = ∑ i : Fin Ugood.card, dist.expect (Xind i) := by
          rw [← Finset.mul_sum]
          have hne : (Ugood.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hUpos
          field_simp
  have hDep_card : ∀ i : Fin Ugood.card, ((Dep i).card : ℝ) ≤ C_dep := by
    intro i
    have hcard_eq : (Dep i).card =
        (Ugood.filter (fun u' => ∃ v ∈ Vm, G.eUV (eU i).val v = true ∧ G.eUV u' v = true)).card := by
      refine Finset.card_bij (fun j _ => (eU j).val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(eU j).property, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact eU.injective (Subtype.ext h)
      · intro u' hu'
        obtain ⟨hu'G, hex⟩ := Finset.mem_filter.mp hu'
        refine ⟨eU.symm ⟨u', hu'G⟩, ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa using hex
    rw [hcard_eq]
    exact hDep_bd (eU i).val (eU i).property
  have hindep : ∀ i j, j ∉ Dep i →
      dist.expect (fun ω => Xind i ω * Xind j ω) = dist.expect (Xind i) * dist.expect (Xind j) := by
    intro i j hj
    apply bernoulliProd_all_true_indep (le_of_lt hp0) hp1
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, v, (Finset.mem_filter.mp hv₁).1,
      (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2⟩)
  have hmu_actual_pos : 0 < dist.expect (fun ω => ∑ i : Fin Ugood.card, Xind i ω) :=
    lt_of_lt_of_le hmu_pos hmu_ge
  have hlem9 := dist.lemma9_chebyshev_bounded_dep Xind
    (fun i ω => by dsimp only [Xind]; split_ifs <;> simp)
    (by norm_num : (0 : ℝ) < 1 / 2) Dep hDep_card hindep hmu_actual_pos
  have hProbU_fail : dist.prob (fun ω => ¬ ((1 / 2 : ℝ) * mu_lb ≤ ((Usurv ω).card : ℝ))) < 1 / 3 := by
    set mu_act := dist.expect (fun ω => ∑ i : Fin Ugood.card, Xind i ω)
    have hsub : Finset.univ.filter (fun ω => ¬ ((1 / 2 : ℝ) * mu_lb ≤ ((Usurv ω).card : ℝ))) ⊆
        Finset.univ.filter (fun ω => (1 / 2 : ℝ) * mu_act ≤ |(∑ i, Xind i ω) - mu_act|) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rw [hS_eq ω]
      have h1 : mu_act - ((Usurv ω).card : ℝ) ≥ (1 / 2 : ℝ) * mu_act := by linarith
      have h2 : mu_act - ((Usurv ω).card : ℝ) ≤ |((Usurv ω).card : ℝ) - mu_act| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hle1 : dist.prob (fun ω => ¬ ((1 / 2 : ℝ) * mu_lb ≤ ((Usurv ω).card : ℝ))) ≤
        C_dep / ((1 / 2 : ℝ) ^ 2 * mu_act) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => dist.nonneg ω)).trans hlem9
    have hle2 : C_dep / ((1 / 2 : ℝ) ^ 2 * mu_act) ≤ C_dep / ((1 / 2 : ℝ) ^ 2 * mu_lb) :=
      div_le_div_of_nonneg_left hC0 (by positivity) (by nlinarith)
    exact lt_of_le_of_lt (hle1.trans hle2) hCheb
  -- Combine both events: `prob (E₁ ∧ E₂) ≥ 1 - 1/3 - (< 1/3) > 1/3 > 0`, so an outcome `ω` exists!
  have hboth_pos : 0 < dist.prob (fun ω =>
      (1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ ((Wsurv ω).card : ℝ) ∧
      (1 / 2 : ℝ) * mu_lb ≤ ((Usurv ω).card : ℝ)) := by
    have h := dist.prob_and_ge
      (fun ω => (1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ ((Wsurv ω).card : ℝ))
      (fun ω => (1 / 2 : ℝ) * mu_lb ≤ ((Usurv ω).card : ℝ))
    linarith
  have hnonemp : (Finset.univ.filter (fun ω =>
      (1 - 3 * p * dW_max) * (Wgood.card : ℝ) ≤ ((Wsurv ω).card : ℝ) ∧
      (1 / 2 : ℝ) * mu_lb ≤ ((Usurv ω).card : ℝ))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    unfold FinDist.prob at hboth_pos
    rw [hemp, Finset.sum_empty] at hboth_pos
    linarith
  obtain ⟨ω, hω⟩ := hnonemp
  have hcond := (Finset.mem_filter.mp hω).2
  exact ⟨Usurv ω, Wsurv ω, Finset.filter_subset _ _, Finset.filter_subset _ _,
    hno_path ω, hcond.1, hcond.2⟩

/-- **Claim 11 & Claim 12 Combined Contradiction Core:**
Given Property 2 with constant `δ > 0`, a middle-layer partition `(Vh, Vm, Vl)`, pruned subsets
`U' ⊆ U` (`|U'| ≥ k ≥ 1`) and `W' ⊆ W` (`|W'| ≥ (1 - δ/5) n`) with no `2`-hop paths via `Vm`,
degree bounds `Du` on `U'` and `Dv` on `Vl`, and `|Vh| ≤ (δ / 20) * k` and
`k * Du * Dv / n ≤ (δ / 40) * k`, we obtain a contradiction. -/
theorem claims11_12_contradiction (G : Depth2Graph m vCount n)
    (Vh Vm Vl : Finset (Fin vCount)) (hcover : ∀ v : Fin vCount, v ∈ Vh ∨ v ∈ Vm ∨ v ∈ Vl)
    {U' : Finset (Fin m)} {W' : Finset (Fin n)} {k : Nat} {δ Du Dv : ℝ}
    (hk1 : 1 ≤ k) (hkU : k ≤ U'.card) (hkn : k ≤ n) (hδ0 : 0 < δ) (hDv : 0 ≤ Dv)
    (hprop2 : ∀ X : Finset (Fin m), X.card = k →
      δ * (k : ℝ) * (Nat.choose n k : ℝ) ≤
        ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) : ℝ))
    (hno_Vm : ∀ u ∈ U', ∀ v ∈ Vm, ∀ w ∈ W', ¬ (G.eUV u v = true ∧ G.eVW v w = true))
    (hW'_lb : (1 - δ / 5) * (n : ℝ) ≤ (W'.card : ℝ))
    (hVh_ub : (Vh.card : ℝ) ≤ (δ / 20) * (k : ℝ))
    (hu_bd : ∀ u ∈ U', (G.degIn Finset.univ u : ℝ) ≤ Du)
    (hv_bd : ∀ v ∈ Vl, (G.degW v : ℝ) ≤ Dv)
    (hfa_ub : (k : ℝ) * Du * Dv / (n : ℝ) ≤ δ / 40) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hU'_pos : (0 : ℝ) < (U'.card : ℝ) := by exact_mod_cast (by omega : 0 < U'.card)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcU_pos : (0 : ℝ) < (Nat.choose U'.card k : ℝ) := by exact_mod_cast Nat.choose_pos hkU
  have hcN_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  -- Lower bound: sum `maxDisjointPaths` over all `X ∈ U'.powersetCard k` and `Y ∈ univ.powersetCard k`.
  have hLB :
      δ * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) ≤
      ∑ X ∈ U'.powersetCard k, ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) : ℝ) := by
    calc δ * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ)
        = ∑ _X ∈ U'.powersetCard k, δ * (k : ℝ) * (Nat.choose n k : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
      _ ≤ ∑ X ∈ U'.powersetCard k, ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) : ℝ) :=
          Finset.sum_le_sum (fun X hX => hprop2 X (Finset.mem_powersetCard.mp hX).2)
  -- Upper bound via `maxDisjointPaths_le_decomp`.
  have hUB_decomp :
      ∑ X ∈ U'.powersetCard k, ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) : ℝ) ≤
      (Vh.card : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) +
      (Nat.choose U'.card k : ℝ) *
        (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ)) +
      ∑ X ∈ U'.powersetCard k, ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G.allPathsVia Vl X Y : ℝ) := by
    have hpt : ∀ X ∈ U'.powersetCard k,
        ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) : ℝ) ≤
        (Vh.card : ℝ) * (Nat.choose n k : ℝ) +
        (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ)) +
        ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (G.allPathsVia Vl X Y : ℝ) := by
      intro X hX
      have hXU : X ⊆ U' := (Finset.mem_powersetCard.mp hX).1
      calc ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (G.toDiGraph.maxDisjointPaths (X.map (inEmb m vCount n)) (Y.map (outEmb m vCount n)) : ℝ)
          ≤ ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((Vh.card : ℝ) + ((Y \ W').card : ℝ) + (G.allPathsVia Vl X Y : ℝ)) := by
            apply Finset.sum_le_sum; intro Y _
            exact_mod_cast G.maxDisjointPaths_le_decomp Vh Vm Vl hcover hno_Vm hXU Y
        _ = (Vh.card : ℝ) * (Nat.choose n k : ℝ) +
            (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ)) +
            ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (G.allPathsVia Vl X Y : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (Nat.choose n k : ℝ)]
    calc ∑ X ∈ U'.powersetCard k, _
        ≤ ∑ X ∈ U'.powersetCard k,
            ((Vh.card : ℝ) * (Nat.choose n k : ℝ) +
             (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ)) +
             ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (G.allPathsVia Vl X Y : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          ring
  -- Bound the `|Y \ W'|` term via `sum_sdiff_powersetCard` (`Claim 11`).
  have hWloss_ub :
      ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ) ≤
      (δ / 5) * (k : ℝ) * (Nat.choose n k : ℝ) := by
    have hnat : (n : ℝ) * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ) =
        (k : ℝ) * (((Finset.univ : Finset (Fin n)) \ W').card : ℝ) * (Nat.choose n k : ℝ) := by
      exact_mod_cast sum_sdiff_powersetCard hkn W'
    have hcompl : (((Finset.univ : Finset (Fin n)) \ W').card : ℝ) ≤ (δ / 5) * (n : ℝ) := by
      have hc : (Finset.univ \ W').card + W'.card = n := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W')
        simpa [Finset.card_univ, Fintype.card_fin] using this
      have hcr : (((Finset.univ : Finset (Fin n)) \ W').card : ℝ) + (W'.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hc
      linarith
    have hmul : (n : ℝ) * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ) ≤
        (n : ℝ) * ((δ / 5) * (k : ℝ) * (Nat.choose n k : ℝ)) := by
      rw [hnat]
      have h1 : (k : ℝ) * (((Finset.univ : Finset (Fin n)) \ W').card : ℝ) * (Nat.choose n k : ℝ) ≤
          (k : ℝ) * ((δ / 5) * (n : ℝ)) * (Nat.choose n k : ℝ) := by
        nlinarith [mul_nonneg (le_of_lt hk_pos) (le_of_lt hcN_pos)]
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  -- Bound the `allPathsVia` term via `sum_allPathsVia_powersetCard` (`Claim 12`).
  have hfa_sum_ub :
      ∑ X ∈ U'.powersetCard k, ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G.allPathsVia Vl X Y : ℝ) ≤
      (δ / 40) * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) := by
    have hnat : (U'.card : ℝ) * (n : ℝ) *
        ∑ X ∈ U'.powersetCard k, ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (G.allPathsVia Vl X Y : ℝ) =
        (k : ℝ) * (k : ℝ) * (G.allPathsVia Vl U' Finset.univ : ℝ) *
          (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) := by
      exact_mod_cast G.sum_allPathsVia_powersetCard Vl U' hkU hkn
    have hT := G.allPathsVia_le_mul_bounds Vl U' hDv hu_bd hv_bd
    have hfa_mul : (k : ℝ) * Du * Dv ≤ (δ / 40) * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp hfa_ub
    have hmul : (U'.card : ℝ) * (n : ℝ) *
        ∑ X ∈ U'.powersetCard k, ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (G.allPathsVia Vl X Y : ℝ) ≤
        (U'.card : ℝ) * (n : ℝ) *
          ((δ / 40) * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ)) := by
      rw [hnat]
      have hpos_c : 0 ≤ (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) :=
        mul_nonneg (le_of_lt hcU_pos) (le_of_lt hcN_pos)
      have hstep1 : (k : ℝ) * (k : ℝ) * (G.allPathsVia Vl U' Finset.univ : ℝ) ≤
          (U'.card : ℝ) * (n : ℝ) * ((δ / 40) * (k : ℝ)) := by
        have h1 : (k : ℝ) * (k : ℝ) * (G.allPathsVia Vl U' Finset.univ : ℝ) ≤
            (k : ℝ) * (k : ℝ) * ((U'.card : ℝ) * Du * Dv) :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg (le_of_lt hk_pos) (le_of_lt hk_pos))
        have h2 : (k : ℝ) * (k : ℝ) * ((U'.card : ℝ) * Du * Dv) =
            (U'.card : ℝ) * (k : ℝ) * ((k : ℝ) * Du * Dv) := by ring
        have h3 : (U'.card : ℝ) * (k : ℝ) * ((k : ℝ) * Du * Dv) ≤
            (U'.card : ℝ) * (k : ℝ) * ((δ / 40) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hfa_mul (mul_nonneg (le_of_lt hU'_pos) (le_of_lt hk_pos))
        linarith
      calc (k : ℝ) * (k : ℝ) * (G.allPathsVia Vl U' Finset.univ : ℝ) *
              (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ)
          = ((k : ℝ) * (k : ℝ) * (G.allPathsVia Vl U' Finset.univ : ℝ)) *
              ((Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ)) := by ring
        _ ≤ ((U'.card : ℝ) * (n : ℝ) * ((δ / 40) * (k : ℝ))) *
              ((Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ)) :=
            mul_le_mul_of_nonneg_right hstep1 hpos_c
        _ = (U'.card : ℝ) * (n : ℝ) *
              ((δ / 40) * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul (mul_pos hU'_pos hn_pos)
  have h1 : (Vh.card : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) ≤
      (δ / 20) * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) := by
    nlinarith [mul_nonneg (le_of_lt hcU_pos) (le_of_lt hcN_pos)]
  have h2 : (Nat.choose U'.card k : ℝ) *
      (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((Y \ W').card : ℝ)) ≤
      (δ / 5) * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) := by
    nlinarith [le_of_lt hcU_pos]
  have htot : δ * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) ≤
      (11 / 40 : ℝ) * δ * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) := by
    linarith
  have hpos_all : 0 < δ * (k : ℝ) * (Nat.choose U'.card k : ℝ) * (Nat.choose n k : ℝ) :=
    mul_pos (mul_pos (mul_pos hδ0 hk_pos) hcU_pos) hcN_pos
  linarith

/-- Elementary asymptotic threshold helper for **Theorem 8**: given `0 < ρ ≤ 1` and `0 < δ ≤ 1`,
provides an explicit `N₀` such that for every `n ≥ N₀` and `m` with `ρ * n ≤ m ≤ n`, all
logarithmic and power inequalities required by Claims 10–12 hold simultaneously. -/
theorem theorem8_asymptotic_threshold {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ1 : δ ≤ 1) :
    ∃ N₀ : Nat, ∀ {m n : Nat}, N₀ ≤ n → ρ * (n : ℝ) ≤ (m : ℝ) → m ≤ n →
      let L : ℝ := Real.logb 2 (n : ℝ)
      let LL : ℝ := Real.logb 2 L
      let B : Nat := Nat.floor L
      (65536 : ℝ) ≤ L ∧
      (16 : ℝ) ≤ LL ∧
      (512 : ℝ) ≤ L / LL ∧
      (L / 2 ≤ (B : ℝ)) ∧
      ((B : ℝ) ≤ L) ∧
      ((15 / 16 : ℝ) * LL ≤ Real.logb 2 (B : ℝ)) ∧
      (Real.logb 2 (B : ℝ) ≤ LL) ∧
      ((n : ℝ) ^ (4 / 7 : ℝ) ≤ (2 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ)) ∧
      ((m : ℝ) ^ (4 / 5 : ℝ) / ((1 / 2 : ℝ) ^ 2 * ((4 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ))) < 1 / 3) ∧
      (1 + (δ / 10) * (L / LL) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) ≤ (m : ℝ) ^ (4 / 5 : ℝ)) := by
  let N₁ : Nat := Nat.ceil ((2 : ℝ) ^ (65536 : ℝ))
  let N₂ : Nat := Nat.ceil ((16 / ρ) ^ (11 : ℝ))
  let N₃ : Nat := Nat.ceil ((5 / (2 * ρ ^ 2)) ^ (4 : ℝ))
  let N₄ : Nat := Nat.ceil ((100000000 / ρ) ^ (50 : ℝ))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro m n hn hm_lb hm_ub
  have hn1 : (2 : ℝ) ^ (65536 : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hn))
  have hn2 : (16 / ρ) ^ (11 : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hn))
  have hn3 : (5 / (2 * ρ ^ 2)) ^ (4 : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_left N₃ N₄) (le_max_right _ _)) hn))
  have hn4 : (100000000 / ρ) ^ (50 : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_right N₃ N₄) (le_max_right _ _)) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) hn1
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hρ0 hn_pos) hm_lb
  set L : ℝ := Real.logb 2 (n : ℝ)
  set LL : ℝ := Real.logb 2 L
  set B : Nat := Nat.floor L
  -- (1) `65536 ≤ L`
  have hL_ge : (65536 : ℝ) ≤ L := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hn1
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    exact hlog
  have hL_pos : 0 < L := by linarith
  -- (2) `16 ≤ LL`
  have hLL_ge : (16 : ℝ) ≤ LL := by
    have h216 : (2 : ℝ) ^ (16 : Nat) ≤ L := by norm_num at hL_ge ⊢; exact hL_ge
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h216
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    exact hlog
  have hLL_pos : 0 < LL := by linarith
  -- (3) `512 ≤ L / LL` via `LL ≤ 2 * log L ≤ 8 * L^(1/4)` -> `L / LL ≥ (1/8) * L^(3/4) ≥ 512`.
  have hL_div_LL : (512 : ℝ) ≤ L / LL := by
    have hLL_ub : LL ≤ 8 * L ^ (1 / 4 : ℝ) := by
      have h1 := logb2_le_two_mul_log (by linarith : (1 : ℝ) ≤ L)
      have h2 := real_log_le_rpow_div hL_pos (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hL34 : (4096 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
      have hpow : (65536 : ℝ) ^ (3 / 4 : ℝ) ≤ L ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hL_ge (by norm_num)
      have h4096 : (65536 : ℝ) ^ (3 / 4 : ℝ) = 4096 := by
        have h16 : (65536 : ℝ) = (16 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
        norm_num
      linarith
    have hmul : L = L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    rw [le_div_iff₀ hLL_pos]
    have hL14_pos : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    nlinarith
  -- (4)-(5) `L / 2 ≤ B ≤ L`.
  have hB_le : (B : ℝ) ≤ L := Nat.floor_le (le_of_lt hL_pos)
  have hB_ge : L / 2 ≤ (B : ℝ) := by
    have hlt : L - 1 < (B : ℝ) := by linarith [Nat.lt_floor_add_one L]
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  -- (6)-(7) `(15/16) * LL ≤ logb 2 B ≤ LL`.
  have hlogB_le : Real.logb 2 (B : ℝ) ≤ LL :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hB_pos hB_le
  have hlogB_ge : (15 / 16 : ℝ) * LL ≤ Real.logb 2 (B : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < L / 2) hB_ge
    rw [Real.logb_div (ne_of_gt hL_pos) (by norm_num : (2 : ℝ) ≠ 0),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    linarith
  -- (8) `n^(4/7) ≤ (2 ρ / 5) * m^(9/10)`.
  have hU'_vs_k : (n : ℝ) ^ (4 / 7 : ℝ) ≤ (2 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ) := by
    have hρ_pow : ρ ≤ ρ ^ (9 / 10 : ℝ) := by
      calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
        _ ≤ ρ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)
    have hm_pow : ρ * (n : ℝ) ^ (9 / 10 : ℝ) ≤ (m : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : (ρ * (n : ℝ)) ^ (9 / 10 : ℝ) ≤ (m : ℝ) ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg (le_of_lt hρ0) (le_of_lt hn_pos)) hm_lb (by norm_num)
      rw [Real.mul_rpow (le_of_lt hρ0) (le_of_lt hn_pos)] at h1
      nlinarith [Real.rpow_pos_of_pos hn_pos (9 / 10 : ℝ)]
    have hn14 : 5 / (2 * ρ ^ 2) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((5 / (2 * ρ ^ 2)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn3 (by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hn_exp : (n : ℝ) ^ (4 / 7 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hmul_pos : 0 < (n : ℝ) ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hstep : (n : ℝ) ^ (4 / 7 : ℝ) ≤ (2 * ρ ^ 2 / 5) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : (5 / (2 * ρ ^ 2)) * (n : ℝ) ^ (4 / 7 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ρ ^ 2 / 5)
      have hcancel : (2 * ρ ^ 2 / 5) * ((5 / (2 * ρ ^ 2)) * (n : ℝ) ^ (4 / 7 : ℝ)) =
          (n : ℝ) ^ (4 / 7 : ℝ) := by
        have hne : ρ ≠ 0 := ne_of_gt hρ0
        field_simp
      linarith
    nlinarith
  -- (9) Chebyshev ratio `< 1 / 3`.
  have hCheb : (m : ℝ) ^ (4 / 5 : ℝ) / ((1 / 2 : ℝ) ^ 2 * ((4 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ))) < 1 / 3 := by
    have hm_ge : (16 : ℝ) ^ (10 : Nat) / ρ ^ (10 : Nat) < (m : ℝ) := by
      have hn2' : (16 / ρ) ^ (11 : Nat) ≤ (n : ℝ) := by
        simpa [Real.rpow_natCast] using hn2
      have h1 : ρ * (16 / ρ) ^ (11 : Nat) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_left hn2' (le_of_lt hρ0)).trans hm_lb
      have h2 : (16 : ℝ) ^ (10 : Nat) / ρ ^ (10 : Nat) < ρ * (16 / ρ) ^ (11 : Nat) := by
        rw [div_pow]
        have hpos_r10 : 0 < ρ ^ (10 : Nat) := pow_pos hρ0 10
        have hrew : ρ * ((16 : ℝ) ^ (11 : Nat) / ρ ^ (11 : Nat)) =
            (16 : ℝ) ^ (11 : Nat) / ρ ^ (10 : Nat) := by
          rw [pow_succ]; have hne : ρ ≠ 0 := ne_of_gt hρ0; field_simp
        rw [hrew, div_lt_div_iff_of_pos_right hpos_r10]
        norm_num
      linarith
    have hm110 : 16 / ρ < (m : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : ((16 / ρ) ^ (10 : Nat)) ^ (1 / 10 : ℝ) < (m : ℝ) ^ (1 / 10 : ℝ) := by
        apply Real.rpow_lt_rpow (by positivity)
        · rw [div_pow]; exact hm_ge
        · norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hsplit : (m : ℝ) ^ (9 / 10 : ℝ) = (m : ℝ) ^ (4 / 5 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hdenom_pos : 0 < (1 / 2 : ℝ) ^ 2 * ((4 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ)) := by positivity
    rw [div_lt_iff₀ hdenom_pos, hsplit]
    have hm45_pos : 0 < (m : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    have h15 : 15 / ρ < (m : ℝ) ^ (1 / 10 : ℝ) := by
      have : (15 : ℝ) / ρ < 16 / ρ := by
        rw [div_lt_div_iff_of_pos_right hρ0]; norm_num
      linarith
    have h15_mul : (15 : ℝ) < ρ * (m : ℝ) ^ (1 / 10 : ℝ) := by
      have := mul_lt_mul_of_pos_left h15 hρ0
      rwa [mul_div_cancel₀ _ (ne_of_gt hρ0)] at this
    nlinarith
  -- (10) Dependency bound `1 + (δ / 10) * (L / LL) * (n^(3/4) * L^2) ≤ m^(4/5)`.
  have hDep : 1 + (δ / 10) * (L / LL) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) ≤ (m : ℝ) ^ (4 / 5 : ℝ) := by
    have hL_ub : L ≤ 200 * (n : ℝ) ^ (1 / 100 : ℝ) := by
      have h1 := logb2_le_two_mul_log hn_ge1
      have h2 := real_log_le_rpow_div hn_pos (by norm_num : (0 : ℝ) < 1 / 100)
      linarith
    have hL3_ub : L ^ 3 ≤ 8 * 10 ^ 6 * (n : ℝ) ^ (3 / 100 : ℝ) := by
      have hpow : L ^ 3 ≤ (200 * (n : ℝ) ^ (1 / 100 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hL_pos) hL_ub 3
      have hrw : (200 * (n : ℝ) ^ (1 / 100 : ℝ)) ^ 3 = 8 * 10 ^ 6 * (n : ℝ) ^ (3 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 100 : ℝ)) 3,
          ← Real.rpow_mul (le_of_lt hn_pos)]
        norm_num
      linarith
    have hterm_le : 1 + (δ / 10) * (L / LL) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) ≤
        10 ^ 7 * (n : ℝ) ^ (78 / 100 : ℝ) := by
      have hdiv_le : (δ / 10) * (L / LL) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) ≤
          L ^ 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have h1 : (δ / 10) / LL ≤ 1 := by
          rw [div_le_one hLL_pos]; linarith
        have hrew : (δ / 10) * (L / LL) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) =
            ((δ / 10) / LL) * (L ^ 3 * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
        rw [hrew]
        have hnn : 0 ≤ L ^ 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
        nlinarith
      have hprod : L ^ 3 * (n : ℝ) ^ (3 / 4 : ℝ) ≤ 8 * 10 ^ 6 * (n : ℝ) ^ (78 / 100 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hL3_ub (le_of_lt (Real.rpow_pos_of_pos hn_pos (3 / 4 : ℝ)))
        have h2 : (n : ℝ) ^ (3 / 100 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (78 / 100 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        linarith
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (78 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      linarith
    have hm45_ge : ρ * (n : ℝ) ^ (4 / 5 : ℝ) ≤ (m : ℝ) ^ (4 / 5 : ℝ) := by
      have h1 : (ρ * (n : ℝ)) ^ (4 / 5 : ℝ) ≤ (m : ℝ) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg (le_of_lt hρ0) (le_of_lt hn_pos)) hm_lb (by norm_num)
      rw [Real.mul_rpow (le_of_lt hρ0) (le_of_lt hn_pos)] at h1
      have hρ45 : ρ ≤ ρ ^ (4 / 5 : ℝ) := by
        calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
          _ ≤ ρ ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)
      nlinarith [Real.rpow_pos_of_pos hn_pos (4 / 5 : ℝ)]
    have hn150 : 100000000 / ρ ≤ (n : ℝ) ^ (1 / 50 : ℝ) := by
      have h1 : ((100000000 / ρ) ^ (50 : ℝ)) ^ (1 / 50 : ℝ) ≤ (n : ℝ) ^ (1 / 50 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn4 (by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hsplit_n : (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) ^ (78 / 100 : ℝ) * (n : ℝ) ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hρn : (100000000 : ℝ) ≤ ρ * (n : ℝ) ^ (1 / 50 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn150 (le_of_lt hρ0)
      rwa [mul_div_cancel₀ _ (ne_of_gt hρ0)] at this
    have hn78_pos : 0 < (n : ℝ) ^ (78 / 100 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hmul_step : (10 ^ 7 : ℝ) * (n : ℝ) ^ (78 / 100 : ℝ) ≤ ρ * (n : ℝ) ^ (4 / 5 : ℝ) := by
      rw [hsplit_n]
      have h1 : (10 ^ 7 : ℝ) ≤ ρ * (n : ℝ) ^ (1 / 50 : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn78_pos)
      calc (10 ^ 7 : ℝ) * (n : ℝ) ^ (78 / 100 : ℝ)
          ≤ (ρ * (n : ℝ) ^ (1 / 50 : ℝ)) * (n : ℝ) ^ (78 / 100 : ℝ) := h2
        _ = ρ * ((n : ℝ) ^ (78 / 100 : ℝ) * (n : ℝ) ^ (1 / 50 : ℝ)) := by ring
    exact le_trans hterm_le (le_trans hmul_step hm45_ge)
  exact ⟨hL_ge, hLL_ge, hL_div_LL, hB_ge, hB_le, hlogB_ge, hlogB_le, hU'_vs_k, hCheb, hDep⟩

/-- Fixed-bucket contradiction engine for **Theorem 8**: given a single scale `k` with
`n^(1/4) ≤ k ≤ n^(4/7)` whose middle-degree bucket `Vm` carries fewer than
`(δ * min ρ δ / 100) * n * (L / LL)` edges while the whole graph carries fewer than
`(δ * min ρ δ / 1600) * n * (L / LL)^2` edges, executes Steps 3–5 (good sets, Claim 10 asymmetric
Hansel pruning, and Claims 11–12 contradiction) to derive `False`. -/
theorem theorem8_fixed_k_contradiction {m vCount n : Nat} (G : Depth2Graph m vCount n)
    {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {B k : Nat}
    (hm_lb : ρ * (n : ℝ) ≤ (m : ℝ)) (hm_ub : m ≤ n)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hL_ge : (65536 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hLL_ge : (16 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)))
    (hB_ge : Real.logb 2 (n : ℝ) / 2 ≤ (B : ℝ))
    (hB_le : (B : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hU'_vs_k : (n : ℝ) ^ (4 / 7 : ℝ) ≤ (2 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ))
    (hCheb : (m : ℝ) ^ (4 / 5 : ℝ) /
      ((1 / 2 : ℝ) ^ 2 * ((4 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ))) < 1 / 3)
    (hDep : 1 + (δ / 10) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) *
      ((n : ℝ) ^ (3 / 4 : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) ≤ (m : ℝ) ^ (4 / 5 : ℝ))
    (hk1 : 1 ≤ k) (hk_lb : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ)) (hk_ub : (k : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ))
    (hlt_wire : (G.wireCount : ℝ) < (δ * min ρ δ / 1600) * (n : ℝ) *
      (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2)
    (hVm_lt : (G.edgesIncident (Finset.univ.filter (fun v =>
        (n : ℝ) / ((k : ℝ) * (B : ℝ) ^ 2) ≤ (G.deg v : ℝ) ∧
        (G.deg v : ℝ) < (n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2)) : ℝ) <
      (δ * min ρ δ / 100) * (n : ℝ) *
        (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))))
    (hprop2 : ∀ (k' : Nat), k' ≤ m → ∀ (X : Finset (Fin m)), X.card = k' →
      δ * (k' : ℝ) * (Nat.choose n k' : ℝ) ≤
        ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k',
          (G.toDiGraph.maxDisjointPaths
            (X.map (Depth2Graph.inEmb m vCount n))
            (Y.map (Depth2Graph.outEmb m vCount n)) : ℝ)) :
    False := by
  set L : ℝ := Real.logb 2 (n : ℝ)
  set LL : ℝ := Real.logb 2 L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let Vh : Finset (Fin vCount) :=
    Finset.univ.filter (fun v => (n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2 ≤ (G.deg v : ℝ))
  let Vm : Finset (Fin vCount) :=
    Finset.univ.filter (fun v =>
      (n : ℝ) / ((k : ℝ) * (B : ℝ) ^ 2) ≤ (G.deg v : ℝ) ∧
      (G.deg v : ℝ) < (n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2)
  let Vl : Finset (Fin vCount) :=
    Finset.univ.filter (fun v => (G.deg v : ℝ) < (n : ℝ) / ((k : ℝ) * (B : ℝ) ^ 2))
  -- Step 3: Good sets `Wgood` (`≥ (1 - δ/10) n`) and `Ugood` (`≥ (4/5) m`).
  let Wgood : Finset (Fin n) :=
    Finset.univ.filter (fun w => (G.degOut Vm w : ℝ) ≤ (δ / 10) * (L / LL))
  let Ugood : Finset (Fin m) :=
    Finset.univ.filter (fun u =>
      (G.degIn Vm u : ℝ) ≤ (δ / 10) * (L / LL) ∧
      (G.degIn Finset.univ u : ℝ) ≤ (δ / 160) * (L / LL) ^ 2)
  have hWgood_lb : (1 - δ / 10) * (n : ℝ) ≤ (Wgood.card : ℝ) := by
    let Wbad := (Finset.univ : Finset (Fin n)) \ Wgood
    have hsum_bad : (Wbad.card : ℝ) * ((δ / 10) * (L / LL)) ≤ (G.edgesIncident Vm : ℝ) := by
      calc (Wbad.card : ℝ) * ((δ / 10) * (L / LL))
          = ∑ _w ∈ Wbad, (δ / 10) * (L / LL) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ Wbad, (G.degOut Vm w : ℝ) := by
            apply Finset.sum_le_sum; intro w hw
            have hnot : ¬ ((G.degOut Vm w : ℝ) ≤ (δ / 10) * (L / LL)) := by
              intro h; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            linarith
        _ ≤ ∑ w : Fin n, (G.degOut Vm w : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (G.edgesIncident Vm : ℝ) := by
            exact_mod_cast G.sum_degOut_le_edgesIncident Vm
    have hbad_le : (Wbad.card : ℝ) ≤ (δ / 10) * (n : ℝ) := by
      have hmin_le_d : min ρ δ ≤ δ := min_le_right ρ δ
      have h1 : (δ * min ρ δ / 100) * (n : ℝ) * (L / LL) ≤
          ((δ / 10) * (n : ℝ)) * ((δ / 10) * (L / LL)) := by
        have hl : (δ * min ρ δ / 100) * (n : ℝ) * (L / LL) =
            min ρ δ * ((δ / 100) * (n : ℝ) * (L / LL)) := by ring
        have hr : ((δ / 10) * (n : ℝ)) * ((δ / 10) * (L / LL)) =
            δ * ((δ / 100) * (n : ℝ) * (L / LL)) := by ring
        rw [hl, hr]
        exact mul_le_mul_of_nonneg_right hmin_le_d (by positivity)
      have hstep : (Wbad.card : ℝ) * ((δ / 10) * (L / LL)) ≤
          ((δ / 10) * (n : ℝ)) * ((δ / 10) * (L / LL)) :=
        le_trans hsum_bad (le_trans (le_of_lt hVm_lt) h1)
      exact le_of_mul_le_mul_right hstep (by positivity)
    have hadd : (Wbad.card : ℝ) + (Wgood.card : ℝ) = (n : ℝ) := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Wgood)
      simpa [Wbad, Finset.card_univ, Fintype.card_fin] using (congrArg (fun t : Nat => (t : ℝ)) h)
    linarith
  have hUgood_lb : (4 / 5 : ℝ) * (m : ℝ) ≤ (Ugood.card : ℝ) := by
    let Ubad1 := (Finset.univ : Finset (Fin m)).filter (fun u => ¬ ((G.degIn Vm u : ℝ) ≤ (δ / 10) * (L / LL)))
    let Ubad2 := (Finset.univ : Finset (Fin m)).filter
      (fun u => ¬ ((G.degIn Finset.univ u : ℝ) ≤ (δ / 160) * (L / LL) ^ 2))
    have h1_le : (Ubad1.card : ℝ) ≤ (m : ℝ) / 10 := by
      have hsum : (Ubad1.card : ℝ) * ((δ / 10) * (L / LL)) ≤ (G.edgesIncident Vm : ℝ) := by
        calc (Ubad1.card : ℝ) * ((δ / 10) * (L / LL))
            = ∑ _u ∈ Ubad1, (δ / 10) * (L / LL) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ Ubad1, (G.degIn Vm u : ℝ) := by
              apply Finset.sum_le_sum; intro u hu; linarith [(Finset.mem_filter.mp hu).2]
          _ ≤ ∑ u : Fin m, (G.degIn Vm u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ (G.edgesIncident Vm : ℝ) := by exact_mod_cast G.sum_degIn_le_edgesIncident Vm
      have hmin_le_r : min ρ δ ≤ ρ := min_le_left ρ δ
      have h1 : (δ * min ρ δ / 100) * (n : ℝ) * (L / LL) ≤
          (δ * ρ / 100) * (n : ℝ) * (L / LL) := by
        have hl : (δ * min ρ δ / 100) * (n : ℝ) * (L / LL) =
            min ρ δ * ((δ / 100) * (n : ℝ) * (L / LL)) := by ring
        have hr : (δ * ρ / 100) * (n : ℝ) * (L / LL) =
            ρ * ((δ / 100) * (n : ℝ) * (L / LL)) := by ring
        rw [hl, hr]
        exact mul_le_mul_of_nonneg_right hmin_le_r (by positivity)
      have h2 : (δ * ρ / 100) * (n : ℝ) * (L / LL) ≤ ((m : ℝ) / 10) * ((δ / 10) * (L / LL)) := by
        have hl : (δ * ρ / 100) * (n : ℝ) * (L / LL) = (ρ * (n : ℝ)) * ((δ / 100) * (L / LL)) := by ring
        have hr : ((m : ℝ) / 10) * ((δ / 10) * (L / LL)) = (m : ℝ) * ((δ / 100) * (L / LL)) := by ring
        rw [hl, hr]
        exact mul_le_mul_of_nonneg_right hm_lb (by positivity)
      exact le_of_mul_le_mul_right (le_trans hsum (le_trans (le_of_lt hVm_lt) (le_trans h1 h2))) (by positivity)
    have h2_le : (Ubad2.card : ℝ) ≤ (m : ℝ) / 10 := by
      have hsum : (Ubad2.card : ℝ) * ((δ / 160) * (L / LL) ^ 2) ≤ (G.wireCount : ℝ) := by
        calc (Ubad2.card : ℝ) * ((δ / 160) * (L / LL) ^ 2)
            = ∑ _u ∈ Ubad2, (δ / 160) * (L / LL) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ Ubad2, (G.degIn Finset.univ u : ℝ) := by
              apply Finset.sum_le_sum; intro u hu; linarith [(Finset.mem_filter.mp hu).2]
          _ ≤ ∑ u : Fin m, (G.degIn Finset.univ u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ (G.wireCount : ℝ) := by exact_mod_cast G.sum_degIn_le_edgesIncident Finset.univ
      have hmin_le_r : min ρ δ ≤ ρ := min_le_left ρ δ
      have h1 : (δ * min ρ δ / 1600) * (n : ℝ) * (L / LL) ^ 2 ≤
          (δ * ρ / 1600) * (n : ℝ) * (L / LL) ^ 2 := by
        have hl : (δ * min ρ δ / 1600) * (n : ℝ) * (L / LL) ^ 2 =
            min ρ δ * ((δ / 1600) * (n : ℝ) * (L / LL) ^ 2) := by ring
        have hr : (δ * ρ / 1600) * (n : ℝ) * (L / LL) ^ 2 =
            ρ * ((δ / 1600) * (n : ℝ) * (L / LL) ^ 2) := by ring
        rw [hl, hr]
        exact mul_le_mul_of_nonneg_right hmin_le_r (by positivity)
      have h2 : (δ * ρ / 1600) * (n : ℝ) * (L / LL) ^ 2 ≤
          ((m : ℝ) / 10) * ((δ / 160) * (L / LL) ^ 2) := by
        have hl : (δ * ρ / 1600) * (n : ℝ) * (L / LL) ^ 2 =
            (ρ * (n : ℝ)) * ((δ / 1600) * (L / LL) ^ 2) := by ring
        have hr : ((m : ℝ) / 10) * ((δ / 160) * (L / LL) ^ 2) =
            (m : ℝ) * ((δ / 1600) * (L / LL) ^ 2) := by ring
        rw [hl, hr]
        exact mul_le_mul_of_nonneg_right hm_lb (by positivity)
      exact le_of_mul_le_mul_right (le_trans hsum (le_trans (le_of_lt hlt_wire) (le_trans h1 h2))) (by positivity)
    have hcov : (Finset.univ : Finset (Fin m)) \ Ugood ⊆ Ubad1 ∪ Ubad2 := by
      intro u hu
      have hnot := (Finset.mem_sdiff.mp hu).2
      rw [Finset.mem_union]
      by_cases ha : (G.degIn Vm u : ℝ) ≤ (δ / 10) * (L / LL)
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hb => hnot ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hbad_tot : (((Finset.univ : Finset (Fin m)) \ Ugood).card : ℝ) ≤
        (Ubad1.card : ℝ) + (Ubad2.card : ℝ) := by
      have hnat : ((Finset.univ : Finset (Fin m)) \ Ugood).card ≤ Ubad1.card + Ubad2.card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le Ubad1 Ubad2)
      exact_mod_cast hnat
    have hadd : (((Finset.univ : Finset (Fin m)) \ Ugood).card : ℝ) + (Ugood.card : ℝ) = (m : ℝ) := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Ugood)
      simpa [Finset.card_univ, Fintype.card_fin] using (congrArg (fun t : Nat => (t : ℝ)) h)
    linarith
  have hUgood_ne : Ugood.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (Ugood.card : ℝ) := by linarith
    exact_mod_cast this
  -- Step 4: Apply Claim 10 (`claim10_asymmetric_hansel_pruning`) with `p = 1 / L`.
  let p : ℝ := 1 / L
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by unfold p; rw [div_le_one hL_pos]; linarith
  have hU_prob_lb : ∀ u ∈ Ugood,
      (4 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ) ≤ (Ugood.card : ℝ) * p ^ G.degIn Vm u := by
    intro u hu
    have hdeg_u : (G.degIn Vm u : ℝ) ≤ (δ / 10) * (L / LL) := (Finset.mem_filter.mp hu).2.1
    have hp_pow_ge : (n : ℝ) ^ (-(δ / 10) : ℝ) ≤ p ^ G.degIn Vm u := by
      have hL_rpow : L = (2 : ℝ) ^ LL := (Real.rpow_logb (by norm_num) (by norm_num) hL_pos).symm
      have hp_eq : p ^ G.degIn Vm u = (2 : ℝ) ^ (-(G.degIn Vm u : ℝ) * LL) := by
        calc p ^ G.degIn Vm u
            = ((1 / L) ^ ((G.degIn Vm u : Nat) : ℝ)) := (Real.rpow_natCast _ _).symm
          _ = (((2 : ℝ) ^ (-LL)) ^ (G.degIn Vm u : ℝ)) := by
              rw [one_div, hL_rpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          _ = (2 : ℝ) ^ (-(G.degIn Vm u : ℝ) * LL) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      have hn_eq : (n : ℝ) ^ (-(δ / 10) : ℝ) = (2 : ℝ) ^ (-(δ / 10) * L) := by
        have hn_rpow : (n : ℝ) = (2 : ℝ) ^ L :=
          (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
        conv_lhs => rw [hn_rpow]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      rw [hp_eq, hn_eq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hmul : (G.degIn Vm u : ℝ) * LL ≤ (δ / 10) * L := by
        have h1 := mul_le_mul_of_nonneg_right hdeg_u (le_of_lt hLL_pos)
        have h2 : (δ / 10) * (L / LL) * LL = (δ / 10) * L := by
          have hne : LL ≠ 0 := ne_of_gt hLL_pos; field_simp
        linarith
      linarith
    have hn_ge_m : ρ * (m : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (n : ℝ) ^ (-(δ / 10) : ℝ) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
        have h1 : (2 : ℝ) ^ (65536 : ℝ) ≤ (n : ℝ) := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hL_ge
          rwa [Real.rpow_logb (by norm_num) (by norm_num) hn_pos] at h
        exact le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) h1
      have h1 : (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (n : ℝ) ^ (-(δ / 10) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have h2 : (m / ρ) ^ (-(1 / 10 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
        have hnm : (n : ℝ) ≤ (m : ℝ) / ρ := (le_div_iff₀ hρ0).mpr (by linarith)
        rw [Real.rpow_neg (le_of_lt (div_pos hm_pos hρ0)), Real.rpow_neg (le_of_lt hn_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
          (Real.rpow_le_rpow (le_of_lt hn_pos) hnm (by norm_num))
      have h3 : ρ * (m : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (m / ρ) ^ (-(1 / 10 : ℝ)) := by
        have hρ_le : ρ ≤ ρ ^ (1 / 10 : ℝ) := by
          calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
            _ ≤ ρ ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)
        calc ρ * (m : ℝ) ^ (-(1 / 10 : ℝ))
            ≤ ρ ^ (1 / 10 : ℝ) * (m : ℝ) ^ (-(1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hρ_le (le_of_lt (Real.rpow_pos_of_pos hm_pos _))
          _ = (m / ρ) ^ (-(1 / 10 : ℝ)) := by
              rw [Real.div_rpow (le_of_lt hm_pos) (le_of_lt hρ0),
                Real.rpow_neg (le_of_lt hρ0), div_inv_eq_mul, mul_comm]
      exact le_trans h3 (le_trans h2 h1)
    have hm_split : (m : ℝ) ^ (9 / 10 : ℝ) = (m : ℝ) * (m : ℝ) ^ (-(1 / 10 : ℝ)) := by
      calc (m : ℝ) ^ (9 / 10 : ℝ)
          = (m : ℝ) ^ ((1 : ℝ) + -(1 / 10 : ℝ)) := by norm_num
        _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_add hm_pos _ _
        _ = (m : ℝ) * (m : ℝ) ^ (-(1 / 10 : ℝ)) := by rw [Real.rpow_one]
    rw [hm_split]
    calc (4 * ρ / 5) * ((m : ℝ) * (m : ℝ) ^ (-(1 / 10 : ℝ)))
        = ((4 / 5 : ℝ) * (m : ℝ)) * (ρ * (m : ℝ) ^ (-(1 / 10 : ℝ))) := by ring
      _ ≤ (Ugood.card : ℝ) * (p ^ G.degIn Vm u) :=
          mul_le_mul hUgood_lb (hn_ge_m.trans hp_pow_ge) (by positivity) (Nat.cast_nonneg _)
  have hDep_bd : ∀ u ∈ Ugood,
      ((Ugood.filter (fun u' => ∃ v ∈ Vm, G.eUV u v = true ∧ G.eUV u' v = true)).card : ℝ) ≤
        (m : ℝ) ^ (4 / 5 : ℝ) := by
    intro u hu
    let Nv := Vm.filter (fun v => G.eUV u v = true)
    have hsub : Ugood.filter (fun u' => ∃ v ∈ Vm, G.eUV u v = true ∧ G.eUV u' v = true) ⊆
        Nv.biUnion (fun v => Finset.univ.filter (fun u' => G.eUV u' v = true)) := by
      intro u' hu'
      rcases (Finset.mem_filter.mp hu').2 with ⟨v, hvVm, huv, hu'v⟩
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hvVm, huv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'v⟩⟩
    have hcard_le : (Ugood.filter (fun u' => ∃ v ∈ Vm, G.eUV u v = true ∧ G.eUV u' v = true)).card ≤
        ∑ v ∈ Nv, G.degU v :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_r : (∑ v ∈ Nv, (G.degU v : ℝ)) ≤ (δ / 10) * (L / LL) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) := by
      have hterm : ∀ v ∈ Nv, (G.degU v : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
        intro v hv
        have hvVm : v ∈ Vm := (Finset.mem_filter.mp hv).1
        have hdeg_lt : (G.deg v : ℝ) < (n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2 := (Finset.mem_filter.mp hvVm).2.2
        have hdegU_le : (G.degU v : ℝ) ≤ (G.deg v : ℝ) := by exact_mod_cast Nat.le_add_right _ _
        have hnk : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [div_le_iff₀ hk_pos]
          have h1 : (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := h1
            _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) :=
                mul_le_mul_of_nonneg_left hk_lb (le_of_lt (Real.rpow_pos_of_pos hn_pos _))
        have hB2 : (B : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (le_of_lt hB_pos) hB_le 2
        have hprod : (n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 :=
          mul_le_mul hnk hB2 (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hn_pos _))
        exact le_trans hdegU_le (le_trans (le_of_lt hdeg_lt) hprod)
      calc ∑ v ∈ Nv, (G.degU v : ℝ)
          ≤ ∑ _v ∈ Nv, (n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := Finset.sum_le_sum hterm
        _ = (Nv.card : ℝ) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((δ / 10) * (L / LL)) * ((n : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) :=
            mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hu).2.1 (by positivity)
    have hcard_r : ((Ugood.filter (fun u' => ∃ v ∈ Vm, G.eUV u v = true ∧ G.eUV u' v = true)).card : ℝ) ≤
        ∑ v ∈ Nv, (G.degU v : ℝ) := by exact_mod_cast hcard_le
    exact le_trans hcard_r (le_trans hsum_r
      (le_trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) hDep))
  obtain ⟨U', W', hU'_sub, hW'_sub, hno_Vm, hW'_card, hU'_card⟩ :=
    G.claim10_asymmetric_hansel_pruning Vm Ugood Wgood hUgood_ne hp0 hp1
      (by positivity) (by positivity) (by positivity)
      (fun w hw => (Finset.mem_filter.mp hw).2) hU_prob_lb hDep_bd hCheb
  -- Step 5: Verify hypotheses of `claims11_12_contradiction` and derive `False`!
  have hW'_lb : (1 - δ / 5) * (n : ℝ) ≤ (W'.card : ℝ) := by
    have hfactor : 1 - δ / 10 ≤ 1 - 3 * p * ((δ / 10) * (L / LL)) := by
      have hpL : p * ((δ / 10) * (L / LL)) = δ / (10 * LL) := by
        unfold p; have hne : L ≠ 0 := ne_of_gt hL_pos; field_simp
      rw [mul_assoc, hpL]
      have h3LL : 3 * (δ / (10 * LL)) ≤ δ / 10 := by
        rw [show 3 * (δ / (10 * LL)) = (3 / LL) * (δ / 10) by ring]
        have h1 : 3 / LL ≤ 1 := by rw [div_le_one hLL_pos]; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ / 10)
        simpa [one_mul] using h2
      linarith
    have h1d_nn : 0 ≤ 1 - δ / 10 := by linarith
    have hmul : (1 - δ / 10) * ((1 - δ / 10) * (n : ℝ)) ≤
        (1 - 3 * p * ((δ / 10) * (L / LL))) * (Wgood.card : ℝ) :=
      mul_le_mul hfactor hWgood_lb (mul_nonneg h1d_nn (le_of_lt hn_pos)) (by linarith)
    have hsq : (1 - δ / 5) * (n : ℝ) ≤ (1 - δ / 10) * ((1 - δ / 10) * (n : ℝ)) := by
      have hnn : 0 ≤ (δ / 10) ^ 2 * (n : ℝ) := by positivity
      have hid : (1 - δ / 10) * ((1 - δ / 10) * (n : ℝ)) =
          (1 - δ / 5) * (n : ℝ) + (δ / 10) ^ 2 * (n : ℝ) := by ring
      linarith
    exact le_trans hsq (le_trans hmul hW'_card)
  have hkU : k ≤ U'.card := by
    have h2 : (1 / 2 : ℝ) * ((4 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ)) =
        (2 * ρ / 5) * (m : ℝ) ^ (9 / 10 : ℝ) := by ring
    have h1 : (k : ℝ) ≤ (U'.card : ℝ) :=
      le_trans hk_ub (le_trans hU'_vs_k (h2 ▸ hU'_card))
    exact_mod_cast h1
  have hkm : k ≤ m := hkU.trans (Finset.card_le_univ U' |>.trans (by simp))
  have hkn : k ≤ n := hkm.trans hm_ub
  have hLB_ratio : L ^ 2 ≤ 4 * (B : ℝ) ^ 2 := by
    have h1 : L ≤ 2 * (B : ℝ) := by linarith
    have h2 : L ^ 2 ≤ (2 * (B : ℝ)) ^ 2 := pow_le_pow_left₀ (le_of_lt hL_pos) h1 2
    linarith
  have hVh_ub : (Vh.card : ℝ) ≤ (δ / 20) * (k : ℝ) := by
    have hsum_Vh : (Vh.card : ℝ) * ((n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2) ≤ (G.wireCount : ℝ) := by
      calc (Vh.card : ℝ) * ((n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2)
          = ∑ _v ∈ Vh, (n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Vh, (G.deg v : ℝ) :=
            Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ (G.wireCount : ℝ) := by
            exact_mod_cast Finset.sum_le_sum_of_subset (Finset.subset_univ Vh)
    have hmin_le : min ρ δ ≤ 1 := (min_le_right ρ δ).trans hδ1
    have hdiv : (L / LL) ^ 2 ≤ 4 * (B : ℝ) ^ 2 / 256 := by
      rw [div_pow]
      have hLL2 : (256 : ℝ) ≤ LL ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hLL_ge 2
        norm_num at h; exact h
      exact le_trans (div_le_div_of_nonneg_right hLB_ratio (sq_nonneg _))
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hLL2)
    have hwire_1 : (δ * min ρ δ / 1600) * (n : ℝ) * (L / LL) ^ 2 ≤
        (δ / 1600) * (n : ℝ) * (L / LL) ^ 2 := by
      have hl : (δ * min ρ δ / 1600) * (n : ℝ) * (L / LL) ^ 2 =
          min ρ δ * ((δ / 1600) * (n : ℝ) * (L / LL) ^ 2) := by ring
      rw [hl]
      have h := mul_le_mul_of_nonneg_right hmin_le (by positivity : 0 ≤ (δ / 1600) * (n : ℝ) * (L / LL) ^ 2)
      rwa [one_mul] at h
    have hwire_2 : (δ / 1600) * (n : ℝ) * (L / LL) ^ 2 ≤
        (δ / 1600) * (n : ℝ) * (4 * (B : ℝ) ^ 2 / 256) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hcmp : (δ / 1600) * (n : ℝ) * (4 * (B : ℝ) ^ 2 / 256) ≤
        (δ / 20) * (n : ℝ) * (B : ℝ) ^ 2 := by
      have hl : (δ / 1600) * (n : ℝ) * (4 * (B : ℝ) ^ 2 / 256) =
          (1 / 102400 : ℝ) * (δ * (n : ℝ) * (B : ℝ) ^ 2) := by ring
      have hr : (δ / 20) * (n : ℝ) * (B : ℝ) ^ 2 =
          (1 / 20 : ℝ) * (δ * (n : ℝ) * (B : ℝ) ^ 2) := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hrhs : ((δ / 20) * (k : ℝ)) * ((n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2) =
        (δ / 20) * (n : ℝ) * (B : ℝ) ^ 2 := by
      have hne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos; field_simp
    have hstep : (Vh.card : ℝ) * ((n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2) ≤
        ((δ / 20) * (k : ℝ)) * ((n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2) := by
      rw [hrhs]
      exact le_trans hsum_Vh (le_trans (le_of_lt hlt_wire) (le_trans hwire_1 (le_trans hwire_2 hcmp)))
    exact le_of_mul_le_mul_right hstep (by positivity)
  have hfa_ub :
      (k : ℝ) * ((δ / 160) * (L / LL) ^ 2) * ((n : ℝ) / ((k : ℝ) * (B : ℝ) ^ 2)) / (n : ℝ) ≤ δ / 40 := by
    have hsimp :
        (k : ℝ) * ((δ / 160) * (L / LL) ^ 2) * ((n : ℝ) / ((k : ℝ) * (B : ℝ) ^ 2)) / (n : ℝ) =
        (δ / 160) * (L ^ 2 / ((B : ℝ) ^ 2 * LL ^ 2)) := by
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
      have hLL_ne : LL ≠ 0 := ne_of_gt hLL_pos
      field_simp
    rw [hsimp]
    have hratio : L ^ 2 / ((B : ℝ) ^ 2 * LL ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hLL1 : (1 : ℝ) ≤ LL ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ LL) 2
        simpa using h
      have h1 : 4 * (B : ℝ) ^ 2 ≤ 4 * ((B : ℝ) ^ 2 * LL ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hLL1 (by positivity : 0 ≤ 4 * (B : ℝ) ^ 2)
        linarith
      exact le_trans hLB_ratio h1
    have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ δ / 160)
    linarith
  have hcover : ∀ v : Fin vCount, v ∈ Vh ∨ v ∈ Vm ∨ v ∈ Vl := by
    intro v
    by_cases h1 : (n : ℝ) / (k : ℝ) * (B : ℝ) ^ 2 ≤ (G.deg v : ℝ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · by_cases h2 : (n : ℝ) / ((k : ℝ) * (B : ℝ) ^ 2) ≤ (G.deg v : ℝ)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, lt_of_not_ge h1⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h2⟩))
  exact G.claims11_12_contradiction Vh Vm Vl hcover hk1 hkU hkn hδ0 (by positivity)
    (fun X hX => hprop2 k hkm X hX) hno_Vm hW'_lb hVh_ub
    (fun u hu => (Finset.mem_filter.mp (hU'_sub hu)).2.2)
    (fun v hv => le_trans (by exact_mod_cast Nat.le_add_left _ _)
      (le_of_lt (Finset.mem_filter.mp hv).2))
    hfa_ub

/-- **Theorem 8 (Tight Depth-2 Arbitrary-Gate Wire Lower Bound — Layered Form, GKPV 2012/2013):**
For any constants `0 < ρ ≤ 1` and `0 < δ ≤ 1`, there exists `N₀` such that for every `n ≥ N₀`,
every `m` with `ρ * n ≤ m ≤ n`, and every layered depth-2 graph `G : Depth2Graph m vCount n`
satisfying Property 2 (`Lemma 3`) with parameter `δ`, the total number of wires satisfies
`((δ * min ρ δ) / 1600) * n * (lg n / lg lg n)^2 ≤ G.wireCount`. -/
theorem theorem8_depth2_layered_wire_lb {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N₀ : Nat, ∀ {m vCount n : Nat} (G : Depth2Graph m vCount n),
      N₀ ≤ n → ρ * (n : ℝ) ≤ (m : ℝ) → m ≤ n →
      (∀ (k : Nat), k ≤ m → ∀ (X : Finset (Fin m)), X.card = k →
        δ * (k : ℝ) * (Nat.choose n k : ℝ) ≤
          ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (G.toDiGraph.maxDisjointPaths
              (X.map (Depth2Graph.inEmb m vCount n))
              (Y.map (Depth2Graph.outEmb m vCount n)) : ℝ)) →
      (δ * min ρ δ / 1600) * (n : ℝ) *
        (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (G.wireCount : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := theorem8_asymptotic_threshold hρ0 hρ1 hδ1
  refine ⟨N₀, ?_⟩
  intro m vCount n G hn hm_lb hm_ub hprop2
  obtain ⟨hL_ge, hLL_ge, hL_div_LL, hB_ge, hB_le, hlogB_ge, hlogB_le, hU'_vs_k, hCheb, hDep⟩ :=
    hN₀ hn hm_lb hm_ub
  set L : ℝ := Real.logb 2 (n : ℝ)
  set LL : ℝ := Real.logb 2 L
  set B : Nat := Nat.floor L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hB_ge2 : 2 ≤ B := by
    have : (2 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; simp [L] at hL_ge; norm_num at hL_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hρ0 hn_pos) hm_lb
  have hmin_pos : 0 < min ρ δ := lt_min hρ0 hδ0
  by_contra hlt_wire
  push Not at hlt_wire
  -- Step 1: Construct `≥ (1/16) * (L / LL)` pairwise-disjoint middle-layer degree buckets `Vm i`.
  let iLo : Nat := Nat.ceil (L / (15 * LL))
  let iHi : Nat := Nat.floor (L / (7 * LL))
  let I : Finset Nat := Finset.Icc iLo iHi
  have hI_card_lb : (1 / 16 : ℝ) * (L / LL) ≤ (I.card : ℝ) := by
    have hlo_ub : (iLo : ℝ) < L / (15 * LL) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_lb : L / (7 * LL) - 1 < (iHi : ℝ) := by linarith [Nat.lt_floor_add_one (L / (7 * LL))]
    have hle_i : iLo ≤ iHi := by
      have hdiff : (iLo : ℝ) < (iHi : ℝ) := by
        have : L / (7 * LL) - L / (15 * LL) = (8 / 105 : ℝ) * (L / LL) := by ring
        linarith
      exact_mod_cast le_of_lt hdiff
    have hcard_eq : I.card = iHi + 1 - iLo := Nat.card_Icc iLo iHi
    have hcard_r : (I.card : ℝ) = (iHi : ℝ) + 1 - (iLo : ℝ) := by
      rw [hcard_eq, Nat.cast_sub (by omega)]; push_cast; ring
    have hdiff_eq : L / (7 * LL) - L / (15 * LL) = (8 / 105 : ℝ) * (L / LL) := by ring
    linarith
  let kOf (i : Nat) : Nat := B ^ (4 * i)
  let Vm (i : Nat) : Finset (Fin vCount) :=
    Finset.univ.filter (fun v =>
      (n : ℝ) / ((kOf i : ℝ) * (B : ℝ) ^ 2) ≤ (G.deg v : ℝ) ∧
      (G.deg v : ℝ) < (n : ℝ) / (kOf i : ℝ) * (B : ℝ) ^ 2)
  have hVm_disj : ∀ i₁ i₂ : Nat, i₁ ≠ i₂ → Disjoint (Vm i₁) (Vm i₂) := by
    intro i₁ i₂ hne
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact (this i₂ i₁ hne.symm (by omega)).symm
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := (Finset.mem_filter.mp hv₁).2.1
    have h2 := (Finset.mem_filter.mp hv₂).2.2
    have hk_pos₁ : (0 : ℝ) < (kOf i₁ : ℝ) := by positivity
    have hk_pos₂ : (0 : ℝ) < (kOf i₂ : ℝ) := by positivity
    have hpow_le : (kOf i₁ : ℝ) * (B : ℝ) ^ 4 ≤ (kOf i₂ : ℝ) := by
      have hnat : B ^ (4 * i₁) * B ^ 4 ≤ B ^ (4 * i₂) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega : 1 ≤ B) (by omega)
      exact_mod_cast hnat
    have hcmp : (n : ℝ) / (kOf i₂ : ℝ) * (B : ℝ) ^ 2 ≤ (n : ℝ) / ((kOf i₁ : ℝ) * (B : ℝ) ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hk_pos₂ (by positivity)]
      have : (n : ℝ) * (B : ℝ) ^ 2 * ((kOf i₁ : ℝ) * (B : ℝ) ^ 2) =
          (n : ℝ) * ((kOf i₁ : ℝ) * (B : ℝ) ^ 4) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hn_pos)
    linarith
  have hsum_Vm_le : ∑ i ∈ I, (G.edgesIncident (Vm i) : ℝ) ≤ (G.wireCount : ℝ) := by
    have hnat : ∑ i ∈ I, G.edgesIncident (Vm i) ≤ G.wireCount := by
      unfold Depth2Graph.edgesIncident Depth2Graph.wireCount
      rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hVm_disj i₁ i₂ hne)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact_mod_cast hnat
  have hex_i₀ : ∃ i₀ ∈ I, (G.edgesIncident (Vm i₀) : ℝ) < (δ * min ρ δ / 100) * (n : ℝ) * (L / LL) := by
    by_contra hno
    push Not at hno
    have hsum_lb : (I.card : ℝ) * ((δ * min ρ δ / 100) * (n : ℝ) * (L / LL)) ≤
        ∑ i ∈ I, (G.edgesIncident (Vm i) : ℝ) := by
      calc (I.card : ℝ) * ((δ * min ρ δ / 100) * (n : ℝ) * (L / LL))
          = ∑ _i ∈ I, (δ * min ρ δ / 100) * (n : ℝ) * (L / LL) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ I, (G.edgesIncident (Vm i) : ℝ) := Finset.sum_le_sum hno
    have h1 : (δ * min ρ δ / 1600) * (n : ℝ) * (L / LL) ^ 2 ≤
        (I.card : ℝ) * ((δ * min ρ δ / 100) * (n : ℝ) * (L / LL)) := by
      have hfactor : (δ * min ρ δ / 1600) * (n : ℝ) * (L / LL) ^ 2 =
          ((1 / 16 : ℝ) * (L / LL)) * ((δ * min ρ δ / 100) * (n : ℝ) * (L / LL)) := by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right hI_card_lb (by positivity)
    linarith
  obtain ⟨i₀, hi₀I, hVm_lt⟩ := hex_i₀
  -- Step 2: Fix `k = kOf i₀` and verify `n^(1/4) ≤ k ≤ n^(4/7)`.
  set k := kOf i₀
  have hi₀_lo : L / (15 * LL) ≤ (i₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hi₀I).1)
  have hi₀_hi : (i₀ : ℝ) ≤ L / (7 * LL) :=
    (by exact_mod_cast (Finset.mem_Icc.mp hi₀I).2 : (i₀ : ℝ) ≤ (iHi : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hk_eq : (k : ℝ) = (2 : ℝ) ^ (4 * (i₀ : ℝ) * Real.logb 2 (B : ℝ)) := by
    have hB_rpow : (B : ℝ) = (2 : ℝ) ^ Real.logb 2 (B : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hB_pos).symm
    calc (k : ℝ) = (B : ℝ) ^ (4 * i₀ : Nat) := by simp [k, kOf]
      _ = (B : ℝ) ^ ((4 * i₀ : Nat) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = ((2 : ℝ) ^ Real.logb 2 (B : ℝ)) ^ (4 * (i₀ : ℝ)) := by rw [← hB_rpow]; push_cast; rfl
      _ = (2 : ℝ) ^ (4 * (i₀ : ℝ) * Real.logb 2 (B : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have hk_lb : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) := by
    have hn_eq : (n : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (L / 4) := by
      have hn_rpow : (n : ℝ) = (2 : ℝ) ^ L :=
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      conv_lhs => rw [hn_rpow]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    rw [hk_eq, hn_eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hprod : (L / (15 * LL)) * ((15 / 16 : ℝ) * LL) ≤ (i₀ : ℝ) * Real.logb 2 (B : ℝ) :=
      mul_le_mul hi₀_lo hlogB_ge (by positivity) (by linarith)
    have hsimp : (L / (15 * LL)) * ((15 / 16 : ℝ) * LL) = L / 16 := by
      have hne : LL ≠ 0 := ne_of_gt hLL_pos; field_simp
    linarith
  have hk_ub : (k : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ) := by
    have hn_eq : (n : ℝ) ^ (4 / 7 : ℝ) = (2 : ℝ) ^ (4 * L / 7) := by
      have hn_rpow : (n : ℝ) = (2 : ℝ) ^ L :=
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      conv_lhs => rw [hn_rpow]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    rw [hk_eq, hn_eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlogB_nn : 0 ≤ Real.logb 2 (B : ℝ) := by linarith
    have hprod : (i₀ : ℝ) * Real.logb 2 (B : ℝ) ≤ (L / (7 * LL)) * LL :=
      mul_le_mul hi₀_hi hlogB_le hlogB_nn (by positivity)
    have hsimp : (L / (7 * LL)) * LL = L / 7 := by
      have hne : LL ≠ 0 := ne_of_gt hLL_pos; field_simp
    linarith
  have hk1 : 1 ≤ k := Nat.one_le_pow (4 * i₀) B (by omega)
  exact G.theorem8_fixed_k_contradiction hρ0 hρ1 hδ0 hδ1 hm_lb hm_ub hn_pos hm_pos
    hL_ge hLL_ge hB_ge hB_le hU'_vs_k hCheb hDep hk1 hk_lb hk_ub hlt_wire hVm_lt hprop2

end Depth2Graph

/-! ### General Depth-2 Arbitrary-Gate Circuit Subdivision & Theorem 8 -/

/-- Layering subdivision of an arbitrary-gate circuit `G : ArbitraryGateCircuit m n N` into a
strictly 3-layer `Depth2Graph m (N + m) n`: the first `N` middle vertices replicate `G`'s vertices,
and the last `m` middle vertices act as per-input bypass relays handling length-0 (`input = output`)
and length-1 (direct `input → output`) paths without distorting vertex-disjointness. -/
def subdivideDepth2 {m n N : Nat} (G : ArbitraryGateCircuit m n N) : Depth2Graph m (N + m) n where
  eUV i v :=
    if h : v.val < N then G.edge (G.inputs i) ⟨v.val, h⟩
    else decide (i.val = v.val - N)
  eVW v j :=
    if h : v.val < N then G.edge ⟨v.val, h⟩ (G.outputs j)
    else
      let i₀ : Fin m := ⟨v.val - N, by omega⟩
      decide (G.inputs i₀ = G.outputs j) || G.edge (G.inputs i₀) (G.outputs j)

/-- Wire-count overhead bound for `subdivideDepth2`: subdividing any circuit `G` produces at most
`3 * G.wireCount + 2 * m` wires. -/
theorem subdivideDepth2_wireCount_le {m n N : Nat} (G : ArbitraryGateCircuit m n N) :
    (subdivideDepth2 G).wireCount ≤ 3 * G.wireCount + 2 * m := by
  let H := subdivideDepth2 G
  have hsplit : H.wireCount =
      (∑ v : Fin N, H.degU (Fin.castAdd m v)) + (∑ i₀ : Fin m, H.degU (Fin.natAdd N i₀)) +
      ((∑ v : Fin N, H.degW (Fin.castAdd m v)) + (∑ i₀ : Fin m, H.degW (Fin.natAdd N i₀))) := by
    unfold Depth2Graph.wireCount Depth2Graph.edgesIncident Depth2Graph.deg
    rw [Finset.sum_add_distrib, Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∑ v : Fin N, H.degU (Fin.castAdd m v) ≤ G.wireCount := by
    have heq : ∑ v : Fin N, H.degU (Fin.castAdd m v) =
        ∑ u ∈ Finset.univ.image G.inputs, ∑ v : Fin N, if G.edge u v = true then 1 else 0 := by
      rw [Finset.sum_image (fun a _ b _ hab => G.inputs.injective hab), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      unfold Depth2Graph.degU
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro i _
      simp [H, subdivideDepth2, v.isLt]
    rw [heq]
    have hwire : G.wireCount =
        ∑ u : Fin N, ∑ v : Fin N, if G.edge u v = true then 1 else 0 := by
      unfold ArbitraryGateCircuit.wireCount DiGraph.edgeCount ArbitraryGateCircuit.toDiGraph
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hwire]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∑ i₀ : Fin m, H.degU (Fin.natAdd N i₀) = m := by
    calc ∑ i₀ : Fin m, H.degU (Fin.natAdd N i₀)
        = ∑ i₀ : Fin m, 1 := by
          apply Finset.sum_congr rfl; intro i₀ _
          unfold Depth2Graph.degU
          have hfilt : Finset.univ.filter (fun i : Fin m => H.eUV i (Fin.natAdd N i₀) = true) =
              {i₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              H, subdivideDepth2, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right N i₀.val),
              ↓reduceDIte, Nat.add_sub_cancel_left, decide_eq_true_eq]
            exact Fin.ext_iff.symm
          rw [hfilt, Finset.card_singleton]
      _ = m := by simp [Finset.sum_const, smul_eq_mul]
  have h3 : ∑ v : Fin N, H.degW (Fin.castAdd m v) ≤ G.wireCount := by
    have heq : ∑ v : Fin N, H.degW (Fin.castAdd m v) =
        ∑ v : Fin N, ∑ w ∈ Finset.univ.image G.outputs, if G.edge v w = true then 1 else 0 := by
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_image (fun a _ b _ hab => G.outputs.injective hab)]
      unfold Depth2Graph.degW
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro j _
      simp [H, subdivideDepth2, v.isLt]
    rw [heq]
    have hwire : G.wireCount =
        ∑ v : Fin N, ∑ w : Fin N, if G.edge v w = true then 1 else 0 := by
      unfold ArbitraryGateCircuit.wireCount DiGraph.edgeCount ArbitraryGateCircuit.toDiGraph
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hwire]
    exact Finset.sum_le_sum (fun v _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have h4 : ∑ i₀ : Fin m, H.degW (Fin.natAdd N i₀) ≤ m + G.wireCount := by
    have hper : ∀ i₀ : Fin m, H.degW (Fin.natAdd N i₀) ≤
        1 + ∑ j : Fin n, if G.edge (G.inputs i₀) (G.outputs j) = true then 1 else 0 := by
      intro i₀
      unfold Depth2Graph.degW
      rw [Finset.card_filter]
      have hterm : ∀ j : Fin n,
          (if H.eVW (Fin.natAdd N i₀) j = true then 1 else 0) ≤
          (if G.inputs i₀ = G.outputs j then 1 else 0) +
          (if G.edge (G.inputs i₀) (G.outputs j) = true then 1 else 0) := by
        intro j
        have heq : H.eVW (Fin.natAdd N i₀) j =
            (decide (G.inputs i₀ = G.outputs j) || G.edge (G.inputs i₀) (G.outputs j)) := by
          simp [H, subdivideDepth2, Nat.not_lt.mpr (Nat.le_add_right N i₀.val)]
        rw [heq]
        by_cases ha : G.inputs i₀ = G.outputs j <;> by_cases hb : G.edge (G.inputs i₀) (G.outputs j) = true <;>
          simp [ha, hb]
      have hsum_eq : ∑ j : Fin n, (if G.inputs i₀ = G.outputs j then 1 else 0) ≤ 1 := by
        rw [← Finset.card_filter]
        exact Finset.card_le_one.mpr (fun j₁ hj₁ j₂ hj₂ =>
          G.outputs.injective ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
      have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hterm j)
      rw [Finset.sum_add_distrib] at htot
      omega
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i₀ _ => hper i₀)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum1
    have hsum_e : ∑ i₀ : Fin m, ∑ j : Fin n,
        (if G.edge (G.inputs i₀) (G.outputs j) = true then 1 else 0) ≤ G.wireCount := by
      have h1' : ∑ i₀ : Fin m, ∑ j : Fin n,
          (if G.edge (G.inputs i₀) (G.outputs j) = true then 1 else 0) =
          ∑ u ∈ Finset.univ.image G.inputs, ∑ w ∈ Finset.univ.image G.outputs,
            if G.edge u w = true then 1 else 0 := by
        rw [Finset.sum_image (fun a _ b _ hab => G.inputs.injective hab)]
        apply Finset.sum_congr rfl; intro i₀ _
        rw [Finset.sum_image (fun a _ b _ hab => G.outputs.injective hab)]
      rw [h1']
      have hwire : G.wireCount =
          ∑ u : Fin N, ∑ w : Fin N, if G.edge u w = true then 1 else 0 := by
        unfold ArbitraryGateCircuit.wireCount DiGraph.edgeCount ArbitraryGateCircuit.toDiGraph
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [hwire]
      exact (Finset.sum_le_sum (fun u _ =>
        Finset.sum_le_sum_of_subset (Finset.subset_univ _))).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    omega
  change H.wireCount ≤ 3 * G.wireCount + 2 * m
  omega

/-- Path-preservation lemma for `subdivideDepth2`: whenever `G` has depth at most `2`, every
family of `r` vertex-disjoint `X`-to-`Y` paths in `G` maps injectively to `r` vertex-disjoint
paths in `subdivideDepth2 G`. -/
theorem subdivideDepth2_maxDisjointPaths_ge {m n N : Nat} (G : ArbitraryGateCircuit m n N)
    (hdepth : G.HasDepth 2) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs) ≤
      (subdivideDepth2 G).toDiGraph.maxDisjointPaths
        (X.map (Depth2Graph.inEmb m (N + m) n))
        (Y.map (Depth2Graph.outEmb m (N + m) n)) := by
  classical
  rcases hdepth with ⟨layer, hstep, hle2⟩
  set r := G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs)
  obtain ⟨paths, hpaths, hdisj⟩ :=
    G.toDiGraph.hasDisjointPaths_maxDisjointPaths (X.map G.inputs) (Y.map G.outputs)
  have hlen_le3 : ∀ t : Fin r, (paths t).length ≤ 3 := by
    intro t
    have hwalk := (hpaths t).1
    match hpt : paths t with
    | [] => simp
    | [_] => simp
    | [_, _] => simp
    | [_, _, _] => simp
    | a :: b :: c :: d :: _ =>
        rw [hpt] at hwalk
        have h1 : layer a < layer b := hstep a b hwalk.1
        have h2 : layer b < layer c := hstep b c hwalk.2.1
        have h3 : layer c < layer d := hstep c d hwalk.2.2.1
        have h4 : layer d ≤ 2 := hle2 d
        omega
  -- Extract unique input/output indices for each path `paths t`.
  have hhead_in : ∀ t : Fin r, ∃ i ∈ X, (paths t).head (hpaths t).ne_nil = G.inputs i := by
    intro t
    have hmem := (hpaths t).2.2.1
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨i, hiX, hi_eq⟩
    exact ⟨i, hiX, hi_eq.symm⟩
  have hlast_out : ∀ t : Fin r, ∃ j ∈ Y, (paths t).getLast (hpaths t).ne_nil = G.outputs j := by
    intro t
    have hmem := (hpaths t).2.2.2
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨j, hjY, hj_eq⟩
    exact ⟨j, hjY, hj_eq.symm⟩
  let inpIdx (t : Fin r) : Fin m := (hhead_in t).choose
  let outIdx (t : Fin r) : Fin n := (hlast_out t).choose
  have hinp_mem : ∀ t, inpIdx t ∈ X := fun t => (hhead_in t).choose_spec.1
  have hinp_eq : ∀ t, (paths t).head (hpaths t).ne_nil = G.inputs (inpIdx t) :=
    fun t => (hhead_in t).choose_spec.2
  have hout_mem : ∀ t, outIdx t ∈ Y := fun t => (hlast_out t).choose_spec.1
  have hout_eq : ∀ t, (paths t).getLast (hpaths t).ne_nil = G.outputs (outIdx t) :=
    fun t => (hlast_out t).choose_spec.2
  let midOf (t : Fin r) : Fin (N + m) :=
    match paths t with
    | [_, v, _] => Fin.castAdd m v
    | _ => Fin.natAdd N (inpIdx t)
  let newPaths (t : Fin r) : List (Fin (m + (N + m) + n)) :=
    [Depth2Graph.inEmb m (N + m) n (inpIdx t),
     Depth2Graph.midEmb m (N + m) n (midOf t),
     Depth2Graph.outEmb m (N + m) n (outIdx t)]
  apply DiGraph.le_maxDisjointPaths_of_hasDisjointPaths
  refine ⟨newPaths, ?_, ?_⟩
  · intro t
    have hnew_walk : (subdivideDepth2 G).toDiGraph.IsWalk (newPaths t) := by
      have hwalk := (hpaths t).1
      have hhe := hinp_eq t
      have hla := hout_eq t
      have hlen := hlen_le3 t
      simp only [newPaths, DiGraph.IsWalk, Depth2Graph.toDiGraph_edge_in_mid,
        Depth2Graph.toDiGraph_edge_mid_out]
      match hpt : paths t with
      | [] => exact absurd hpt (hpaths t).ne_nil
      | [a] =>
          simp only [hpt, List.head_cons] at hhe
          simp only [hpt, List.getLast_singleton] at hla
          have hio : G.inputs (inpIdx t) = G.outputs (outIdx t) := hhe.symm.trans hla
          have hmid : midOf t = Fin.natAdd N (inpIdx t) := by simp [midOf, hpt]
          rw [hmid]
          refine ⟨?_, ?_, trivial⟩
          · simp [subdivideDepth2, Nat.not_lt.mpr (Nat.le_add_right N (inpIdx t).val)]
          · simp [subdivideDepth2, Nat.not_lt.mpr (Nat.le_add_right N (inpIdx t).val), hio]
      | [a, b] =>
          rw [hpt] at hwalk
          simp only [hpt, List.head_cons] at hhe
          simp only [hpt, List.getLast_cons_cons, List.getLast_singleton] at hla
          have hab : G.edge (G.inputs (inpIdx t)) (G.outputs (outIdx t)) = true := by
            rw [← hhe, ← hla]; exact hwalk.1
          have hmid : midOf t = Fin.natAdd N (inpIdx t) := by simp [midOf, hpt]
          rw [hmid]
          refine ⟨?_, ?_, trivial⟩
          · simp [subdivideDepth2, Nat.not_lt.mpr (Nat.le_add_right N (inpIdx t).val)]
          · simp [subdivideDepth2, Nat.not_lt.mpr (Nat.le_add_right N (inpIdx t).val), hab]
      | [a, v, b] =>
          rw [hpt] at hwalk
          simp only [hpt, List.head_cons] at hhe
          simp only [hpt, List.getLast_cons_cons, List.getLast_singleton] at hla
          have hav : G.edge (G.inputs (inpIdx t)) v = true := by rw [← hhe]; exact hwalk.1
          have hvb : G.edge v (G.outputs (outIdx t)) = true := by rw [← hla]; exact hwalk.2.1
          have hmid : midOf t = Fin.castAdd m v := by simp [midOf, hpt]
          rw [hmid]
          refine ⟨?_, ?_, trivial⟩
          · simp [subdivideDepth2, v.isLt, hav]
          · simp [subdivideDepth2, v.isLt, hvb]
      | a :: b :: c :: d :: rest =>
          rw [hpt] at hlen; simp at hlen; omega
    refine ⟨hnew_walk, ?_, ?_, ?_⟩
    · -- `Nodup` of the 3-element path (distinct layers).
      have h1 : Depth2Graph.inEmb m (N + m) n (inpIdx t) ≠
          Depth2Graph.midEmb m (N + m) n (midOf t) :=
        Depth2Graph.inEmb_ne_midEmb m (N + m) n _ _
      have h2 : Depth2Graph.inEmb m (N + m) n (inpIdx t) ≠
          Depth2Graph.outEmb m (N + m) n (outIdx t) :=
        Depth2Graph.inEmb_ne_outEmb m (N + m) n _ _
      have h3 : Depth2Graph.midEmb m (N + m) n (midOf t) ≠
          Depth2Graph.outEmb m (N + m) n (outIdx t) :=
        Depth2Graph.midEmb_ne_outEmb m (N + m) n _ _
      simp [newPaths, h1, h2, h3]
    · simp only [newPaths, List.head_cons, Finset.mem_map]
      exact ⟨inpIdx t, hinp_mem t, rfl⟩
    · simp only [newPaths, List.getLast_cons_cons, List.getLast_singleton, Finset.mem_map]
      exact ⟨outIdx t, hout_mem t, rfl⟩
  · -- Pairwise vertex-disjointness of `newPaths`.
    intro t₁ t₂ hne z hz₁ hz₂
    simp only [newPaths, List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    have hinp_ne : inpIdx t₁ ≠ inpIdx t₂ := by
      intro heq
      have hv : G.inputs (inpIdx t₁) ∈ paths t₁ := by
        rw [← hinp_eq t₁]; exact List.head_mem (hpaths t₁).ne_nil
      have hv2 : G.inputs (inpIdx t₁) ∈ paths t₂ := by
        rw [heq, ← hinp_eq t₂]; exact List.head_mem (hpaths t₂).ne_nil
      exact hdisj t₁ t₂ hne _ hv hv2
    have hout_ne : outIdx t₁ ≠ outIdx t₂ := by
      intro heq
      have hv : G.outputs (outIdx t₁) ∈ paths t₁ := by
        rw [← hout_eq t₁]; exact List.getLast_mem (hpaths t₁).ne_nil
      have hv2 : G.outputs (outIdx t₁) ∈ paths t₂ := by
        rw [heq, ← hout_eq t₂]; exact List.getLast_mem (hpaths t₂).ne_nil
      exact hdisj t₁ t₂ hne _ hv hv2
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h | h
    · exact hinp_ne ((Depth2Graph.inEmb m (N + m) n).injective h)
    · exact Depth2Graph.inEmb_ne_midEmb m (N + m) n _ _ h
    · exact Depth2Graph.inEmb_ne_outEmb m (N + m) n _ _ h
    · exact Depth2Graph.inEmb_ne_midEmb m (N + m) n _ _ h.symm
    · have hmid_eq : midOf t₁ = midOf t₂ := (Depth2Graph.midEmb m (N + m) n).injective h
      cases hpt₁ : paths t₁ with
      | nil => exact absurd hpt₁ (hpaths t₁).ne_nil
      | cons a₁ r₁ =>
        cases r₁ with
        | nil =>
          cases hpt₂ : paths t₂ with
          | nil => exact absurd hpt₂ (hpaths t₂).ne_nil
          | cons a₂ r₂ =>
            cases r₂ with
            | nil =>
              simp only [midOf, hpt₁, hpt₂] at hmid_eq
              exact hinp_ne (Fin.ext (by have := congrArg Fin.val hmid_eq; simp at this; exact this))
            | cons b₂ r₂' =>
              cases r₂' with
              | nil =>
                simp only [midOf, hpt₁, hpt₂] at hmid_eq
                exact hinp_ne (Fin.ext (by have := congrArg Fin.val hmid_eq; simp at this; exact this))
              | cons c₂ r₂'' =>
                cases r₂'' with
                | nil =>
                  simp only [midOf, hpt₁, hpt₂] at hmid_eq
                  have hv := congrArg Fin.val hmid_eq; simp at hv; have := b₂.isLt; omega
                | cons _ _ =>
                  have := hlen_le3 t₂; rw [hpt₂] at this; simp at this; omega
        | cons b₁ r₁' =>
          cases r₁' with
          | nil =>
            cases hpt₂ : paths t₂ with
            | nil => exact absurd hpt₂ (hpaths t₂).ne_nil
            | cons a₂ r₂ =>
              cases r₂ with
              | nil =>
                simp only [midOf, hpt₁, hpt₂] at hmid_eq
                exact hinp_ne (Fin.ext (by have := congrArg Fin.val hmid_eq; simp at this; exact this))
              | cons b₂ r₂' =>
                cases r₂' with
                | nil =>
                  simp only [midOf, hpt₁, hpt₂] at hmid_eq
                  exact hinp_ne (Fin.ext (by have := congrArg Fin.val hmid_eq; simp at this; exact this))
                | cons c₂ r₂'' =>
                  cases r₂'' with
                  | nil =>
                    simp only [midOf, hpt₁, hpt₂] at hmid_eq
                    have hv := congrArg Fin.val hmid_eq; simp at hv; have := b₂.isLt; omega
                  | cons _ _ =>
                    have := hlen_le3 t₂; rw [hpt₂] at this; simp at this; omega
          | cons c₁ r₁'' =>
            cases r₁'' with
            | nil =>
              cases hpt₂ : paths t₂ with
              | nil => exact absurd hpt₂ (hpaths t₂).ne_nil
              | cons a₂ r₂ =>
                cases r₂ with
                | nil =>
                  simp only [midOf, hpt₁, hpt₂] at hmid_eq
                  have hv := congrArg Fin.val hmid_eq; simp at hv; have := b₁.isLt; omega
                | cons b₂ r₂' =>
                  cases r₂' with
                  | nil =>
                    simp only [midOf, hpt₁, hpt₂] at hmid_eq
                    have hv := congrArg Fin.val hmid_eq; simp at hv; have := b₁.isLt; omega
                  | cons c₂ r₂'' =>
                    cases r₂'' with
                    | nil =>
                      simp only [midOf, hpt₁, hpt₂] at hmid_eq
                      have hb : b₁ = b₂ := Fin.castAdd_inj.mp hmid_eq
                      exact hdisj t₁ t₂ hne b₁ (by rw [hpt₁]; simp) (by rw [hpt₂, ← hb]; simp)
                    | cons _ _ =>
                      have := hlen_le3 t₂; rw [hpt₂] at this; simp at this; omega
            | cons _ _ =>
              have := hlen_le3 t₁; rw [hpt₁] at this; simp at this; omega
    · exact Depth2Graph.midEmb_ne_outEmb m (N + m) n _ _ h
    · exact Depth2Graph.inEmb_ne_outEmb m (N + m) n _ _ h.symm
    · exact Depth2Graph.midEmb_ne_outEmb m (N + m) n _ _ h.symm
    · exact hout_ne ((Depth2Graph.outEmb m (N + m) n).injective h)

/-- **Theorem 8 (Tight Depth-2 Arbitrary-Gate Wire Lower Bound — General Circuit Form, GKPV '12):**
For any rate `0 < ρ ≤ 1` and relative distance `0 < δ ≤ 1`, there exists `N₀` such that every
depth-`2` unbounded-fan-in arbitrary-gate circuit `G : ArbitraryGateCircuit m n N` (`n ≥ N₀`,
`m ≤ n`) computing a `(ρ, δ)`-good code uses at least
`((δ * min ρ δ) / 9600) * n * (lg n / lg lg n)^2` wires. -/
theorem theorem8_depth2_arbitrary_gate_wire_lb {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N₀ : Nat, ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
      N₀ ≤ n → m ≤ n → G.HasDepth 2 → IsGoodCode G.eval ρ δ →
      (δ * min ρ δ / 9600) * (n : ℝ) *
        (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (G.wireCount : ℝ) := by
  obtain ⟨N_lay, hN_lay⟩ := Depth2Graph.theorem8_depth2_layered_wire_lb hρ0 hρ1 hδ0 hδ1
  have hmin_pos : 0 < min ρ δ := lt_min hρ0 hδ0
  let C : ℝ := 1 + Real.sqrt (6400 / (δ * min ρ δ))
  let N_extra : Nat := Nat.ceil ((2 : ℝ) ^ ((8 * C) ^ 2 : ℝ))
  let N_base : Nat := Nat.ceil ((2 : ℝ) ^ (65536 : ℝ))
  refine ⟨max N_lay (max N_extra N_base), ?_⟩
  intro m n N G hn hmn hdepth hgood
  have hn_lay : N_lay ≤ n := le_trans (le_max_left _ _) hn
  have hn_extra : (2 : ℝ) ^ ((8 * C) ^ 2 : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have hn_base : (2 : ℝ) ^ (65536 : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hn_base
  set L : ℝ := Real.logb 2 (n : ℝ)
  set LL : ℝ := Real.logb 2 L
  have hL_ge_base : (65536 : ℝ) ≤ L := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hn_base
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  have hL_ge_C : (8 * C) ^ 2 ≤ L := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hn_extra
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by
    have h1 : (16 : ℝ) ≤ LL := by
      have h216 : (2 : ℝ) ^ (16 : Nat) ≤ L := by norm_num at hL_ge_base ⊢; exact hL_ge_base
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h216
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    linarith
  have hLL_ub : LL ≤ 8 * L ^ (1 / 4 : ℝ) := by
    have h1 := logb2_le_two_mul_log (by linarith : (1 : ℝ) ≤ L)
    have h2 := real_log_le_rpow_div hL_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hC_pos : 0 < C := by unfold C; positivity
  have hL_div_C : C ≤ L / LL := by
    have hL12 : 8 * C ≤ L ^ (1 / 2 : ℝ) := by
      have h1 : ((8 * C) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        simpa [Real.rpow_natCast] using hL_ge_C
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hL34 : 8 * C ≤ L ^ (3 / 4 : ℝ) :=
      hL12.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num))
    have hsplit : L = L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    rw [le_div_iff₀ hLL_pos]
    calc C * LL ≤ C * (8 * L ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hLL_ub (le_of_lt hC_pos)
      _ = L ^ (1 / 4 : ℝ) * (8 * C) := by ring
      _ ≤ L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hL34 (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ = L := hsplit.symm
  have h2n_le : 2 * (n : ℝ) ≤ (δ * min ρ δ / 3200) * (n : ℝ) * (L / LL) ^ 2 := by
    have hsq_C : 6400 / (δ * min ρ δ) ≤ C ^ 2 := by
      have h1 : Real.sqrt (6400 / (δ * min ρ δ)) ≤ C := by unfold C; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hsq_L : 6400 / (δ * min ρ δ) ≤ (L / LL) ^ 2 :=
      hsq_C.trans (pow_le_pow_left₀ (le_of_lt hC_pos) hL_div_C 2)
    have hmul := mul_le_mul_of_nonneg_left hsq_L (by positivity : 0 ≤ (δ * min ρ δ / 3200) * (n : ℝ))
    have hcancel : (δ * min ρ δ / 3200) * (n : ℝ) * (6400 / (δ * min ρ δ)) = 2 * (n : ℝ) := by
      have hne : δ * min ρ δ ≠ 0 := ne_of_gt (mul_pos hδ0 hmin_pos)
      field_simp; ring
    linarith
  have hlay_lb := hN_lay (subdivideDepth2 G) hn_lay hgood.1 hmn (fun k hkm X hX => by
    have h3 := lemma3_property2_expected_paths G (le_of_lt hδ0) hgood (hkm.trans hmn) X hX
    exact h3.trans (Finset.sum_le_sum (fun Y _ => by
      exact_mod_cast subdivideDepth2_maxDisjointPaths_ge G hdepth X Y)))
  have hwire_sub : ((subdivideDepth2 G).wireCount : ℝ) ≤ 3 * (G.wireCount : ℝ) + 2 * (n : ℝ) := by
    have h1 : (subdivideDepth2 G).wireCount ≤ 3 * G.wireCount + 2 * m := subdivideDepth2_wireCount_le G
    have h2 : 3 * G.wireCount + 2 * m ≤ 3 * G.wireCount + 2 * n := by omega
    exact_mod_cast h1.trans h2
  linarith

/-! ## Section 3: Densely-Regular Graphs (`Def 13`), Dummy Padding (`Cor 15`), Depth-1 & Depth-3 -/

/-- Depth predicate for a general directed graph `G : DiGraph V`: `G` has depth at most `d` if its
vertices admit a strictly increasing layer assignment into `{0, ..., d}`. -/
def GraphHasDepth {V : Type} (G : DiGraph V) (d : Nat) : Prop :=
  ∃ layer : V → Nat, (∀ u v : V, G.edge u v = true → layer u < layer v) ∧ (∀ v : V, layer v ≤ d)

/-- Monotonicity of `maxDisjointPaths` in the source set `X`. -/
theorem maxDisjointPaths_mono_left {V : Type} [Fintype V] [DecidableEq V] (G : DiGraph V)
    {X₁ X₂ : Finset V} (Y : Finset V) (hX : X₁ ⊆ X₂) :
    G.maxDisjointPaths X₁ Y ≤ G.maxDisjointPaths X₂ Y := by
  obtain ⟨paths, hpaths, hdisj⟩ := G.hasDisjointPaths_maxDisjointPaths X₁ Y
  exact DiGraph.le_maxDisjointPaths_of_hasDisjointPaths
    ⟨paths, fun t => (hpaths t).mono (fun _ _ h => h) hX (Finset.Subset.refl _), hdisj⟩

/-- **Definition 13 (`(ε, δ, μ)`-Densely-Regular Graph, Pudlák 1994; GKPV 2012/2013):**
A directed graph `G` with `n` designated inputs and `n` designated outputs is `(ε, δ, μ)`-densely
regular if for every `k` with `μ * n ≤ k ≤ n`, there exist distributions `𝒟X` and `𝒟Y` supported
on `k`-element subsets of inputs and outputs respectively such that every single input and output
has marginal inclusion probability at most `k / (δ * n)`, while the expected number of
vertex-disjoint paths from `X ~ 𝒟X` to `Y ~ 𝒟Y` is at least `ε * k`. -/
def IsDenselyRegular {V : Type} [Fintype V] [DecidableEq V] (G : DiGraph V) {n : Nat}
    (inputs outputs : Fin n ↪ V) (ε δ μ : ℝ) : Prop :=
  ∀ k : Nat, μ * (n : ℝ) ≤ (k : ℝ) → k ≤ n →
    ∃ (𝒟X 𝒟Y : FinDist (Finset (Fin n))),
      (∀ X : Finset (Fin n), 0 < 𝒟X.wt X → X.card = k) ∧
      (∀ Y : Finset (Fin n), 0 < 𝒟Y.wt Y → Y.card = k) ∧
      (∀ i : Fin n, 𝒟X.prob (fun X => i ∈ X) ≤ (k : ℝ) / (δ * (n : ℝ))) ∧
      (∀ j : Fin n, 𝒟Y.prob (fun Y => j ∈ Y) ≤ (k : ℝ) / (δ * (n : ℝ))) ∧
      ε * (k : ℝ) ≤ ∑ X : Finset (Fin n), ∑ Y : Finset (Fin n),
        𝒟X.wt X * 𝒟Y.wt Y * (G.maxDisjointPaths (X.map inputs) (Y.map outputs) : ℝ)

/-- Uniform probability distribution over `k`-element subsets of a finite set `S` (`k ≤ S.card`). -/
noncomputable def uniformPowersetCardDist {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : Nat) (hk : k ≤ S.card) : FinDist (Finset α) where
  wt T := if T ∈ S.powersetCard k then 1 / (Nat.choose S.card k : ℝ) else 0
  nonneg T := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    have hcpos : (0 : ℝ) < (Nat.choose S.card k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun T : Finset α => T ∈ S.powersetCard k) = S.powersetCard k := by
      ext T; simp
    rw [hfilt, Finset.card_powersetCard]
    field_simp

/-- Marginal inclusion probability of a fixed element under `uniformPowersetCardDist`: equals
`k / S.card` for `a ∈ S` (when `S.card > 0`) and `0` for `a ∉ S`. -/
theorem uniformPowersetCardDist_prob_mem {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : Nat) (hk : k ≤ S.card) (a : α) :
    (uniformPowersetCardDist S k hk).prob (fun T => a ∈ T) =
      if a ∈ S then (k : ℝ) / (S.card : ℝ) else 0 := by
  unfold FinDist.prob uniformPowersetCardDist
  simp only
  split_ifs with ha
  · by_cases hk0 : k = 0
    · subst hk0
      have hzero : ∀ T : Finset α, a ∈ T → T ∈ S.powersetCard 0 → False := by
        intro T haT hT
        have hcard : T.card = 0 := (Finset.mem_powersetCard.mp hT).2
        exact Finset.notMem_empty a (Finset.card_eq_zero.mp hcard ▸ haT)
      have hsum : ∑ T ∈ Finset.univ.filter (fun T : Finset α => a ∈ T),
          (if T ∈ S.powersetCard 0 then 1 / (Nat.choose S.card 0 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun T hT => ite_eq_right_iff.mpr (fun h =>
          absurd h (fun h' => hzero T (Finset.mem_filter.mp hT).2 h')))
      rw [hsum]; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hS1 : 1 ≤ S.card := le_trans hk1 hk
      have hcard_mem : ((S.powersetCard k).filter (fun T => a ∈ T)).card =
          Nat.choose (S.card - 1) (k - 1) := by
        have hbij : ((S.powersetCard k).filter (fun T => a ∈ T)).card =
            ((S.erase a).powersetCard (k - 1)).card := by
          refine Finset.card_bij (fun T _ => T.erase a) ?_ ?_ ?_
          · intro T hT
            have hT' := Finset.mem_filter.mp hT
            have hTp := Finset.mem_powersetCard.mp hT'.1
            rw [Finset.mem_powersetCard]
            exact ⟨fun x hx => Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hx).1, hTp.1 (Finset.mem_of_mem_erase hx)⟩,
              by rw [Finset.card_erase_of_mem hT'.2, hTp.2]⟩
          · intro T₁ hT₁ T₂ hT₂ heq
            rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
          · intro U hU
            have hUp := Finset.mem_powersetCard.mp hU
            have haU : a ∉ U := fun h => (Finset.mem_erase.mp (hUp.1 h)).1 rfl
            refine ⟨insert a U, ?_, Finset.erase_insert haU⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨fun x hx => ?_, ?_⟩, Finset.mem_insert_self a U⟩
            · rcases Finset.mem_insert.mp hx with rfl | hxU
              · exact ha
              · exact Finset.mem_of_mem_erase (hUp.1 hxU)
            · rw [Finset.card_insert_of_notMem haU, hUp.2]; omega
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha]
      have hsum_eq : ∑ T ∈ Finset.univ.filter (fun T : Finset α => a ∈ T),
          (if T ∈ S.powersetCard k then 1 / (Nat.choose S.card k : ℝ) else 0) =
          (Nat.choose (S.card - 1) (k - 1) : ℝ) / (Nat.choose S.card k : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.filter (fun T : Finset α => a ∈ T)).filter
            (fun T => T ∈ S.powersetCard k) = (S.powersetCard k).filter (fun T => a ∈ T) := by
          ext T; simp [and_comm]
        rw [hfilt, hcard_mem, mul_one_div]
      rw [hsum_eq]
      have hcpos : (0 : ℝ) < (Nat.choose S.card k : ℝ) := by exact_mod_cast Nat.choose_pos hk
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
      have hnat : S.card * Nat.choose (S.card - 1) (k - 1) = k * Nat.choose S.card k := by
        obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le' hS1
        obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk1
        rw [hs', hk', Nat.add_sub_cancel, Nat.add_sub_cancel]
        simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq s' k'
      have hr : (S.card : ℝ) * (Nat.choose (S.card - 1) (k - 1) : ℝ) =
          (k : ℝ) * (Nat.choose S.card k : ℝ) := by exact_mod_cast hnat
      rw [div_eq_div_iff (ne_of_gt hcpos) (ne_of_gt hSpos)]
      linarith
  · apply Finset.sum_eq_zero
    intro T hT
    have haT : a ∈ T := (Finset.mem_filter.mp hT).2
    exact ite_eq_right_iff.mpr (fun h => absurd ((Finset.mem_powersetCard.mp h).1 haT) ha)

/-- Shifted uniform distribution selecting `A ∪ D` where `A` is fixed and `D` is a uniform
`r`-element subset of `B` (disjoint from `A`, `r ≤ B.card`). Used in **Corollary 15** for
`k > m` to pick all `m` real inputs plus `k - m` uniform dummy inputs. -/
noncomputable def shiftedUniformPowersetCardDist {α : Type} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hdisj : Disjoint A B) (r : Nat) (hr : r ≤ B.card) :
    FinDist (Finset α) where
  wt T :=
    if A ⊆ T ∧ T \ A ∈ B.powersetCard r then 1 / (Nat.choose B.card r : ℝ) else 0
  nonneg T := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    have hcpos : (0 : ℝ) < (Nat.choose B.card r : ℝ) := by exact_mod_cast Nat.choose_pos hr
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hbij : (Finset.univ.filter (fun T : Finset α => A ⊆ T ∧ T \ A ∈ B.powersetCard r)).card =
        (B.powersetCard r).card := by
      refine Finset.card_bij (fun T _ => T \ A) ?_ ?_ ?_
      · intro T hT; exact (Finset.mem_filter.mp hT).2.2
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := (Finset.mem_filter.mp hT₁).2.1
        have h2 := (Finset.mem_filter.mp hT₂).2.1
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro D hD
        have hDB : D ⊆ B := (Finset.mem_powersetCard.mp hD).1
        have hdisjAD : Disjoint A D := Disjoint.mono_right hDB hdisj
        refine ⟨A ∪ D, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.subset_union_left, ?_⟩
          have hsdiff : (A ∪ D) \ A = D := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hna⟩ => h.resolve_left hna,
              fun hxD => ⟨Or.inr hxD, fun hxA => Finset.disjoint_left.mp hdisjAD hxA hxD⟩⟩
          rwa [hsdiff]
        · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hna⟩ => h.resolve_left hna,
            fun hxD => ⟨Or.inr hxD, fun hxA => Finset.disjoint_left.mp hdisjAD hxA hxD⟩⟩
    rw [hbij, Finset.card_powersetCard]
    field_simp

/-- Marginal inclusion probability under `shiftedUniformPowersetCardDist`: `1` on `A`,
`r / B.card` on `B`, and `0` outside `A ∪ B`. -/
theorem shiftedUniformPowersetCardDist_prob_mem {α : Type} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hdisj : Disjoint A B) (r : Nat) (hr : r ≤ B.card) (a : α) :
    (shiftedUniformPowersetCardDist A B hdisj r hr).prob (fun T => a ∈ T) =
      if a ∈ A then 1 else if a ∈ B then (r : ℝ) / (B.card : ℝ) else 0 := by
  by_cases haA : a ∈ A
  · simp only [haA, ↓reduceIte]
    have hprob1 : (shiftedUniformPowersetCardDist A B hdisj r hr).prob (fun T => a ∈ T) =
        ∑ T : Finset α, (shiftedUniformPowersetCardDist A B hdisj r hr).wt T := by
      unfold FinDist.prob
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro T _ hnot
      have haT : a ∉ T := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [shiftedUniformPowersetCardDist]
      exact ite_eq_right_iff.mpr (fun h => absurd (h.1 haA) haT)
    rw [hprob1, (shiftedUniformPowersetCardDist A B hdisj r hr).sum_one]
  · simp only [haA, ↓reduceIte]
    have heq : (shiftedUniformPowersetCardDist A B hdisj r hr).prob (fun T => a ∈ T) =
        (uniformPowersetCardDist B r hr).prob (fun D => a ∈ D) := by
      unfold FinDist.prob shiftedUniformPowersetCardDist uniformPowersetCardDist
      simp only
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact congrArg (fun k : Nat => (k : ℝ)) (by
        refine Finset.card_bij (fun T _ => T \ A) ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          exact ⟨Finset.mem_sdiff.mpr ⟨hT.1, haA⟩, hT.2.2⟩
        · intro T₁ hT₁ T₂ hT₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
          rw [← Finset.sdiff_union_of_subset hT₁.2.1, ← Finset.sdiff_union_of_subset hT₂.2.1, heq]
        · intro D hD
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
          have hdisjAD : Disjoint A D :=
            Disjoint.mono_right (Finset.mem_powersetCard.mp hD.2).1 hdisj
          have hsdiff : (A ∪ D) \ A = D := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hna⟩ => h.resolve_left hna,
              fun hxD => ⟨Or.inr hxD, fun hxA => Finset.disjoint_left.mp hdisjAD hxA hxD⟩⟩
          refine ⟨A ∪ D, ?_, hsdiff⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Finset.mem_union_right A hD.1, Finset.subset_union_left, by rw [hsdiff]; exact hD.2⟩)
    rw [heq, uniformPowersetCardDist_prob_mem]

/-- Monotone subset-average inequality across sizes `m ≤ k ≤ n`: for any monotone `f : Finset (Fin n) → Nat`,
the uniform average of `f` over `k`-subsets is at least its uniform average over `m`-subsets. -/
theorem sum_powersetCard_mono_ge {n m k : Nat} (hmk : m ≤ k) (hkn : k ≤ n)
    (f : Finset (Fin n) → Nat) (hmono : ∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) :
    Nat.choose n k * (∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y') ≤
      Nat.choose n m * (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f Y) := by
  have hdouble :
      Nat.choose (n - m) (k - m) *
          (∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y') ≤
      Nat.choose k m * (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f Y) := by
    let P := ((Finset.univ : Finset (Fin n)).powersetCard m ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard k).filter (fun p => p.1 ⊆ p.2)
    have hlhs : ∑ p ∈ P, f p.1 =
        Nat.choose (n - m) (k - m) *
          (∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y') := by
      rw [Finset.mul_sum]
      calc ∑ p ∈ P, f p.1
          = ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              ∑ Y ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun Y => Y' ⊆ Y),
                f Y' := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
            · intro ⟨Y', Y⟩ hp
              simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
              exact ⟨hp.1.1, hp.1.2, hp.2⟩
            · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              exact Prod.ext h.1 h.2
            · intro ⟨Y', Y⟩ hp
              simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
              exact ⟨(Y', Y), ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, rfl⟩
            · intro _ _; rfl
        _ = ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              Nat.choose (n - m) (k - m) * f Y' := by
            apply Finset.sum_congr rfl; intro Y' hY'
            rw [Finset.sum_const, smul_eq_mul]
            congr 1
            have hY'card : Y'.card = m := (Finset.mem_powersetCard.mp hY').2
            have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
                (fun Y => Y' ⊆ Y)).card = (((Finset.univ : Finset (Fin n)) \ Y').powersetCard (k - m)).card := by
              refine Finset.card_bij (fun Y _ => Y \ Y') ?_ ?_ ?_
              · intro Y hY
                have hY' := Finset.mem_filter.mp hY
                have hYc : Y.card = k := (Finset.mem_powersetCard.mp hY'.1).2
                rw [Finset.mem_powersetCard]
                exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _),
                  by rw [Finset.card_sdiff_of_subset hY'.2, hYc, hY'card]⟩
              · intro Y₁ hY₁ Y₂ hY₂ heq
                rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hY₁).2,
                  ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hY₂).2, heq]
              · intro D hD
                have hDp := Finset.mem_powersetCard.mp hD
                have hdisj : Disjoint Y' D := by
                  rw [Finset.disjoint_left]
                  intro x hxY' hxD
                  exact (Finset.mem_sdiff.mp (hDp.1 hxD)).2 hxY'
                have hsdiff : (Y' ∪ D) \ Y' = D := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                  exact ⟨fun ⟨h, hna⟩ => h.resolve_left hna,
                    fun hxD => ⟨Or.inr hxD, fun hxA => Finset.disjoint_left.mp hdisj hxA hxD⟩⟩
                refine ⟨Y' ∪ D, ?_, hsdiff⟩
                rw [Finset.mem_filter, Finset.mem_powersetCard]
                exact ⟨⟨Finset.subset_univ _, by
                  rw [Finset.card_union_of_disjoint hdisj, hY'card, hDp.2]; omega⟩,
                  Finset.subset_union_left⟩
            rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
              Finset.card_univ, Fintype.card_fin, hY'card]
    have hrhs : ∑ p ∈ P, f p.1 ≤
        Nat.choose k m * (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f Y) := by
      rw [Finset.mul_sum]
      calc ∑ p ∈ P, f p.1
          = ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ Y' ∈ Y.powersetCard m, f Y' := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro ⟨Y', Y⟩ hp
              simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
                Finset.mem_powersetCard] at hp ⊢
              exact ⟨hp.1.2, hp.2, hp.1.1.2⟩
            · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              exact Prod.ext h.2 h.1
            · intro ⟨Y, Y'⟩ hp
              simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
                Finset.mem_powersetCard] at hp ⊢
              exact ⟨(Y', Y), ⟨⟨⟨Finset.subset_univ _, hp.2.2⟩, hp.1⟩, hp.2.1⟩, rfl⟩
            · intro _ _; rfl
        _ ≤ ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ _Y' ∈ Y.powersetCard m, f Y :=
            Finset.sum_le_sum (fun Y _ => Finset.sum_le_sum (fun Y' hY' =>
              hmono Y' Y (Finset.mem_powersetCard.mp hY').1))
        _ = ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, Nat.choose k m * f Y := by
            apply Finset.sum_congr rfl; intro Y hY
            rw [Finset.sum_const, Finset.card_powersetCard,
              (Finset.mem_powersetCard.mp hY).2, smul_eq_mul]
    exact hlhs ▸ hrhs
  have hbinom : Nat.choose n k * Nat.choose k m = Nat.choose n m * Nat.choose (n - m) (k - m) :=
    Nat.choose_mul (n := n) hmk
  have hpos : 0 < Nat.choose (n - m) (k - m) := Nat.choose_pos (by omega)
  have hmul := Nat.mul_le_mul_left (Nat.choose n m) hdouble
  have hl : Nat.choose (n - m) (k - m) *
      (Nat.choose n k * ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y') ≤
      Nat.choose (n - m) (k - m) *
      (Nat.choose n m * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f Y) := by
    have hstep : Nat.choose n m * (Nat.choose (n - m) (k - m) *
        ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y') =
      Nat.choose k m * (Nat.choose n k *
        ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y') := by
      have : Nat.choose n m * Nat.choose (n - m) (k - m) = Nat.choose k m * Nat.choose n k := by
        linarith
      calc Nat.choose n m * (Nat.choose (n - m) (k - m) * _)
          = (Nat.choose n m * Nat.choose (n - m) (k - m)) * _ := (Nat.mul_assoc _ _ _).symm
        _ = (Nat.choose k m * Nat.choose n k) * _ := by rw [this]
        _ = Nat.choose k m * (Nat.choose n k * _) := Nat.mul_assoc _ _ _
    have hpos_km : 0 < Nat.choose k m := Nat.choose_pos hmk
    have hcancel : Nat.choose n k *
        ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y' ≤
        Nat.choose n m * ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f Y := by
      apply Nat.le_of_mul_le_mul_left _ hpos_km
      rw [← hstep]
      calc Nat.choose n m * (Nat.choose (n - m) (k - m) *
              ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f Y')
          ≤ Nat.choose n m * (Nat.choose k m *
              ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f Y) := hmul
        _ = Nat.choose k m * (Nat.choose n m *
              ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f Y) := by ring
    exact Nat.mul_le_mul_left _ hcancel
  exact Nat.le_of_mul_le_mul_left hl hpos

/-- Pad a circuit `G : ArbitraryGateCircuit m n N` (`m ≤ n`) with `n - m` isolated dummy input
vertices (`Fin (N + (n - m))`), preserving wire count and depth verbatim while giving `n` inputs
and `n` outputs. -/
def paddedDiGraph {m n N : Nat} (G : ArbitraryGateCircuit m n N) : DiGraph (Fin (N + (n - m))) where
  edge u v :=
    if hu : u.val < N then
      if hv : v.val < N then G.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else false

/-- Input injection of `paddedDiGraph`: indices `i < m` map to `G.inputs i`, and indices
`m ≤ i < n` map to the isolated dummy vertices `N + (i - m)`. -/
def paddedInputs {m n N : Nat} (G : ArbitraryGateCircuit m n N) (hmn : m ≤ n) :
    Fin n ↪ Fin (N + (n - m)) where
  toFun i :=
    if h : i.val < m then Fin.castAdd (n - m) (G.inputs ⟨i.val, h⟩)
    else Fin.natAdd N ⟨i.val - m, by omega⟩
  inj' := by
    intro i₁ i₂ heq
    by_cases h1 : i₁.val < m <;> by_cases h2 : i₂.val < m
    · simp only [h1, h2, ↓reduceDIte] at heq
      have h' := G.inputs.injective (Fin.castAdd_inj.mp heq)
      exact Fin.ext (congrArg (Fin.val : Fin m → Nat) h')
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq; simp at hv; have := (G.inputs ⟨i₁.val, h1⟩).isLt; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq; simp at hv; have := (G.inputs ⟨i₂.val, h2⟩).isLt; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq; simp at hv; exact Fin.ext (by omega)

/-- Output injection of `paddedDiGraph`: maps `j : Fin n` to `G.outputs j` in the original block. -/
def paddedOutputs {m n N : Nat} (G : ArbitraryGateCircuit m n N) :
    Fin n ↪ Fin (N + (n - m)) where
  toFun j := Fin.castAdd (n - m) (G.outputs j)
  inj' := fun _ _ h => G.outputs.injective (Fin.castAdd_inj.mp h)

/-- Zero-wire padding: adding `n - m` isolated dummy inputs does not change `edgeCount`. -/
theorem paddedDiGraph_edgeCount {m n N : Nat} (G : ArbitraryGateCircuit m n N) :
    (paddedDiGraph G).edgeCount = G.wireCount := by
  unfold ArbitraryGateCircuit.wireCount ArbitraryGateCircuit.toDiGraph DiGraph.edgeCount
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]
  have hdummy : ∑ u : Fin (n - m), ∑ v : Fin (N + (n - m)),
      (if (paddedDiGraph G).edge (Fin.natAdd N u) v = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => by
      simp [paddedDiGraph, Nat.not_lt.mpr (Nat.le_add_right N u.val)]))
  rw [hdummy, add_zero]
  apply Finset.sum_congr rfl; intro u _
  rw [Fin.sum_univ_add]
  have hdummy2 : ∑ v : Fin (n - m),
      (if (paddedDiGraph G).edge (Fin.castAdd (n - m) u) (Fin.natAdd N v) = true then 1 else 0) =
      0 :=
    Finset.sum_eq_zero (fun v _ => by
      simp [paddedDiGraph, u.isLt, Nat.not_lt.mpr (Nat.le_add_right N v.val)])
  rw [hdummy2, add_zero]
  apply Finset.sum_congr rfl; intro v _
  simp [paddedDiGraph, u.isLt, v.isLt]

/-- Padding with isolated dummy inputs preserves circuit depth `d`. -/
theorem paddedDiGraph_hasDepth {m n N d : Nat} (G : ArbitraryGateCircuit m n N)
    (hdepth : G.HasDepth d) : GraphHasDepth (paddedDiGraph G) d := by
  rcases hdepth with ⟨layer, hstep, hle⟩
  refine ⟨fun v => if hv : v.val < N then layer ⟨v.val, hv⟩ else 0, ?_, ?_⟩
  · intro u v he
    simp only [paddedDiGraph] at he
    split_ifs at he with hu hv
    simp only [hu, hv, ↓reduceDIte]
    exact hstep ⟨u.val, hu⟩ ⟨v.val, hv⟩ he
  · intro v
    dsimp only
    split_ifs with hv
    · exact hle ⟨v.val, hv⟩
    · exact Nat.zero_le d

/-- Embedding disjoint paths from `G` into `paddedDiGraph G` along `Fin.castAdd (n - m)`. -/
theorem paddedDiGraph_maxDisjointPaths_ge {m n N : Nat} (G : ArbitraryGateCircuit m n N)
    (hmn : m ≤ n) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs) ≤
      (paddedDiGraph G).maxDisjointPaths
        ((X.map (Fin.castLEEmb hmn)).map (paddedInputs G hmn))
        (Y.map (paddedOutputs G)) := by
  set r := G.toDiGraph.maxDisjointPaths (X.map G.inputs) (Y.map G.outputs)
  obtain ⟨paths, hpaths, hdisj⟩ :=
    G.toDiGraph.hasDisjointPaths_maxDisjointPaths (X.map G.inputs) (Y.map G.outputs)
  apply DiGraph.le_maxDisjointPaths_of_hasDisjointPaths
  refine ⟨fun t => (paths t).map (Fin.castAdd (n - m)), ?_, ?_⟩
  · intro t
    have ht := hpaths t
    have hwalk : ∀ l : List (Fin N), G.toDiGraph.IsWalk l →
        (paddedDiGraph G).IsWalk (l.map (Fin.castAdd (n - m))) := by
      intro l
      induction l with
      | nil => intro hw; exact False.elim hw
      | cons a tl ih =>
        cases tl with
        | nil => intro _; simp [DiGraph.IsWalk]
        | cons b rest =>
          intro hw
          refine ⟨?_, ih hw.2⟩
          simp [paddedDiGraph, a.isLt, b.isLt]
          exact hw.1
    refine ⟨hwalk (paths t) ht.1, ht.2.1.map (fun _ _ h => Fin.castAdd_inj.mp h), ?_, ?_⟩
    · rw [List.head_map]
      rcases Finset.mem_map.mp ht.2.2.1 with ⟨i, hiX, hi_eq⟩
      rw [← hi_eq, Finset.mem_map]
      refine ⟨Fin.castLEEmb hmn i, Finset.mem_map.mpr ⟨i, hiX, rfl⟩, ?_⟩
      simp [paddedInputs, i.isLt]
    · rw [List.getLast_map]
      rcases Finset.mem_map.mp ht.2.2.2 with ⟨j, hjY, hj_eq⟩
      rw [← hj_eq, Finset.mem_map]
      exact ⟨j, hjY, rfl⟩
  · intro t₁ t₂ hne z hz₁ hz₂
    rcases List.mem_map.mp hz₁ with ⟨v₁, hv₁, rfl⟩
    rcases List.mem_map.mp hz₂ with ⟨v₂, hv₂, hveq⟩
    have hv : v₁ = v₂ := Fin.castAdd_inj.mp hveq.symm
    exact hdisj t₁ t₂ hne v₁ hv₁ (hv ▸ hv₂)

/-- **Corollary 15 (Dummy-Input Padding to `(ρ δ, ρ, 1/n)`-Densely-Regular Graph, GKPV '12):**
Extending any arbitrary-gate circuit `G : ArbitraryGateCircuit m n N` (`m ≤ n`) computing a
`(ρ, δ)`-good code (`0 < ρ ≤ 1`, `0 < δ ≤ 1`) by `n - m` isolated dummy inputs produces a
`(ρ * δ, ρ, 1 / n)`-densely-regular graph with identical wire count and depth. -/
theorem corollary15_densely_regular {m n N : Nat} (G : ArbitraryGateCircuit m n N)
    {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ) (hmn : m ≤ n) (hn0 : 0 < n)
    (hgood : IsGoodCode G.eval ρ δ) :
    IsDenselyRegular (paddedDiGraph G) (paddedInputs G hmn) (paddedOutputs G)
      (ρ * δ) ρ (1 / (n : ℝ)) := by
  intro k hk_lo hk_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hk1 : 1 ≤ k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hn_pos)
      linarith
    exact_mod_cast h1
  let realSet : Finset (Fin n) := (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmn)
  let dummySet : Finset (Fin n) := Finset.univ \ realSet
  have hreal_card : realSet.card = m := by simp [realSet]
  have hdummy_card : dummySet.card = n - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hreal_card]
  have hdisj_rd : Disjoint realSet dummySet := Finset.disjoint_sdiff
  let 𝒟Y := uniformPowersetCardDist (Finset.univ : Finset (Fin n)) k (by simpa using hk_hi)
  have hY_supp : ∀ Y : Finset (Fin n), 0 < 𝒟Y.wt Y → Y.card = k := by
    intro Y hY
    simp only [𝒟Y, uniformPowersetCardDist] at hY
    by_cases hmem : Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k
    · exact (Finset.mem_powersetCard.mp hmem).2
    · simp [hmem] at hY
  have hY_marg : ∀ j : Fin n, 𝒟Y.prob (fun Y => j ∈ Y) ≤ (k : ℝ) / (ρ * (n : ℝ)) := by
    intro j
    rw [uniformPowersetCardDist_prob_mem]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
    have hρn : ρ * (n : ℝ) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hρ1 (le_of_lt hn_pos); rwa [one_mul] at this
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (mul_pos hρ0 hn_pos) hρn
  by_cases hkm : k ≤ m
  · -- Case 1: `k ≤ m`. Sample `X` uniformly from `k`-subsets of `realSet`.
    let 𝒟X := uniformPowersetCardDist realSet k (hreal_card.symm ▸ hkm)
    refine ⟨𝒟X, 𝒟Y, ?_, hY_supp, ?_, hY_marg, ?_⟩
    · intro X hX
      simp only [𝒟X, uniformPowersetCardDist] at hX
      by_cases hmem : X ∈ realSet.powersetCard k
      · exact (Finset.mem_powersetCard.mp hmem).2
      · simp [hmem] at hX
    · intro i
      rw [uniformPowersetCardDist_prob_mem]
      split_ifs
      · rw [hreal_card]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (mul_pos hρ0 hn_pos) hgood.1
      · positivity
    · -- Expected paths: for every `X ∈ realSet.powersetCard k`, `E_Y[f(X, Y)] ≥ δ k ≥ ρ δ k`.
      have hinner : ∀ X : Finset (Fin n),
          𝒟X.wt X * ((ρ * δ) * (k : ℝ)) ≤
            ∑ Y : Finset (Fin n), 𝒟X.wt X * 𝒟Y.wt Y *
              ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                (Y.map (paddedOutputs G)) : ℝ) := by
        intro X
        by_cases hmem : X ∈ realSet.powersetCard k
        · have hXsub : X ⊆ realSet := (Finset.mem_powersetCard.mp hmem).1
          have hXcard : X.card = k := (Finset.mem_powersetCard.mp hmem).2
          -- Pull `X` back to `X₀ : Finset (Fin m)`.
          let X₀ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => Fin.castLEEmb hmn i ∈ X)
          have hX_eq : X₀.map (Fin.castLEEmb hmn) = X := by
            ext x
            simp only [Finset.mem_map, X₀, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              rcases Finset.mem_map.mp (hXsub hx) with ⟨i, _, rfl⟩
              exact ⟨i, hx, rfl⟩
          have hX₀_card : X₀.card = k := by
            have := congrArg Finset.card hX_eq
            rwa [Finset.card_map, hXcard] at this
          have hlem3 := lemma3_property2_expected_paths G (le_of_lt hδ0) hgood hk_hi X₀ hX₀_card
          have hsum_Y : δ * (k : ℝ) ≤
              ∑ Y : Finset (Fin n), 𝒟Y.wt Y *
                ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                  (Y.map (paddedOutputs G)) : ℝ) := by
            have hcpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hk_hi
            have heq : ∑ Y : Finset (Fin n), 𝒟Y.wt Y *
                ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                  (Y.map (paddedOutputs G)) : ℝ) =
              (1 / (Nat.choose n k : ℝ)) *
                ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                    (Y.map (paddedOutputs G)) : ℝ) := by
              rw [Finset.mul_sum]
              have hsplit : ∑ Y : Finset (Fin n), 𝒟Y.wt Y *
                  ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                    (Y.map (paddedOutputs G)) : ℝ) =
                ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, 𝒟Y.wt Y *
                  ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                    (Y.map (paddedOutputs G)) : ℝ) := by
                symm
                apply Finset.sum_subset (Finset.subset_univ _)
                intro Y _ hnot
                change (if Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k then _ else 0) * _ = 0
                simp only [hnot, ↓reduceIte, zero_mul]
              rw [hsplit]
              apply Finset.sum_congr rfl; intro Y hY
              change (if Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k then _ else 0) * _ = _
              simp only [hY, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
            rw [heq]
            have hge : δ * (k : ℝ) * (Nat.choose n k : ℝ) ≤
                ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                    (Y.map (paddedOutputs G)) : ℝ) := by
              refine hlem3.trans (Finset.sum_le_sum (fun Y _ => ?_))
              rw [← hX_eq]
              exact_mod_cast paddedDiGraph_maxDisjointPaths_ge G hmn X₀ Y
            have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 1 / (Nat.choose n k : ℝ))
            have hcancel : 1 / (Nat.choose n k : ℝ) * (δ * (k : ℝ) * (Nat.choose n k : ℝ)) =
                δ * (k : ℝ) := by field_simp
            linarith
          have hρδ : (ρ * δ) * (k : ℝ) ≤ δ * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg (le_of_lt hδ0) (Nat.cast_nonneg k))
            simpa [mul_assoc] using this
          have hmul := mul_le_mul_of_nonneg_left (hρδ.trans hsum_Y) (𝒟X.nonneg X)
          simpa [Finset.mul_sum, mul_assoc] using hmul
        · have hz : 𝒟X.wt X = 0 := by
            change (if X ∈ realSet.powersetCard k then _ else 0) = 0
            simp only [hmem, ↓reduceIte]
          simp [hz]
      have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Fin n))))
        (fun X _ => hinner X)
      rw [← Finset.sum_mul, 𝒟X.sum_one, one_mul] at htot
      exact htot
  · -- Case 2: `m < k ≤ n`. Pick all `m` real inputs plus `k - m` uniform dummy inputs.
    have hmk : m ≤ k := by omega
    have hr_le : k - m ≤ dummySet.card := by omega
    let 𝒟X := shiftedUniformPowersetCardDist realSet dummySet hdisj_rd (k - m) hr_le
    refine ⟨𝒟X, 𝒟Y, ?_, hY_supp, ?_, hY_marg, ?_⟩
    · intro X hX
      by_cases hcond : realSet ⊆ X ∧ X \ realSet ∈ dummySet.powersetCard (k - m)
      · have hcard := Finset.card_sdiff_add_card_eq_card hcond.1
        have hsd : (X \ realSet).card = k - m := (Finset.mem_powersetCard.mp hcond.2).2
        omega
      · have h0 : 𝒟X.wt X = 0 := by
          change (if realSet ⊆ X ∧ X \ realSet ∈ dummySet.powersetCard (k - m) then _ else 0) = 0
          simp only [hcond, ↓reduceIte]
        linarith
    · intro i
      rw [shiftedUniformPowersetCardDist_prob_mem]
      split_ifs with h1 h2
      · -- `i ∈ realSet`: `1 ≤ k / (ρ * n)` because `ρ * n ≤ m ≤ k`.
        rw [le_div_iff₀ (mul_pos hρ0 hn_pos), one_mul]
        exact hgood.1.trans (by exact_mod_cast hmk)
      · -- `i ∈ dummySet`: `(k - m) / (n - m) ≤ k / n ≤ k / (ρ * n)`.
        rw [hdummy_card]
        have hnm_pos : (0 : ℝ) < ((n - m : Nat) : ℝ) := by
          have : 0 < n - m := by omega
          exact_mod_cast this
        have h1' : ((k - m : Nat) : ℝ) / ((n - m : Nat) : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hnm_pos hn_pos]
          have hnat : (k - m) * n ≤ k * (n - m) := by
            have hleft : (k - m) * n + m * n = k * n := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hmk]
            have hright : k * (n - m) + k * m = k * n := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hmn]
            have hmk_le : k * m ≤ m * n := by
              rw [Nat.mul_comm k m]; exact Nat.mul_le_mul_left m hk_hi
            omega
          exact_mod_cast hnat
        have h2' : (k : ℝ) / (n : ℝ) ≤ (k : ℝ) / (ρ * (n : ℝ)) := by
          have hρn : ρ * (n : ℝ) ≤ (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right hρ1 (le_of_lt hn_pos); rwa [one_mul] at this
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (mul_pos hρ0 hn_pos) hρn
        exact h1'.trans h2'
      · positivity
    · -- Expected paths: for every `X ⊇ realSet`, `E_{|Y|=k}[f(X,Y)] ≥ E_{|Y'|=m}[f(realSet,Y')] ≥ δ m ≥ ρ δ k`.
      have hmono_avg : δ * (m : ℝ) ≤
          ∑ Y : Finset (Fin n), 𝒟Y.wt Y *
            ((paddedDiGraph G).maxDisjointPaths (realSet.map (paddedInputs G hmn))
              (Y.map (paddedOutputs G)) : ℝ) := by
        let f (Y : Finset (Fin n)) : Nat :=
          (paddedDiGraph G).maxDisjointPaths (realSet.map (paddedInputs G hmn))
            (Y.map (paddedOutputs G))
        have hf_mono : ∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B := fun A B hAB =>
          DiGraph.maxDisjointPaths_mono_right _ _ (Finset.map_subset_map.mpr hAB)
        have hmon := sum_powersetCard_mono_ge hmk hk_hi f hf_mono
        have hmon_r : (Nat.choose n k : ℝ) *
            (∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (f Y' : ℝ)) ≤
            (Nat.choose n m : ℝ) *
            (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (f Y : ℝ)) := by
          exact_mod_cast hmon
        have hlem3 := lemma3_property2_expected_paths G (le_of_lt hδ0) hgood hmn
          (Finset.univ : Finset (Fin m)) (by simp)
        have hlem3_pad : δ * (m : ℝ) * (Nat.choose n m : ℝ) ≤
            ∑ Y' ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (f Y' : ℝ) :=
          hlem3.trans (Finset.sum_le_sum (fun Y' _ => by
            exact_mod_cast paddedDiGraph_maxDisjointPaths_ge G hmn Finset.univ Y'))
        have hcm_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
        have hck_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hk_hi
        have hcomb : δ * (m : ℝ) * (Nat.choose n k : ℝ) ≤
            ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (f Y : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hlem3_pad (le_of_lt hck_pos)
          have h2 : (Nat.choose n m : ℝ) * (δ * (m : ℝ) * (Nat.choose n k : ℝ)) ≤
              (Nat.choose n m : ℝ) *
              (∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (f Y : ℝ)) := by
            have hrew : (Nat.choose n m : ℝ) * (δ * (m : ℝ) * (Nat.choose n k : ℝ)) =
                (Nat.choose n k : ℝ) * (δ * (m : ℝ) * (Nat.choose n m : ℝ)) := by ring
            linarith
          exact le_of_mul_le_mul_left h2 hcm_pos
        have heq : ∑ Y : Finset (Fin n), 𝒟Y.wt Y * (f Y : ℝ) =
            (1 / (Nat.choose n k : ℝ)) *
              ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (f Y : ℝ) := by
          rw [Finset.mul_sum]
          have hsplit : ∑ Y : Finset (Fin n), 𝒟Y.wt Y * (f Y : ℝ) =
              ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k, 𝒟Y.wt Y * (f Y : ℝ) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro Y _ hnot
            change (if Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k then _ else 0) * _ = 0
            simp only [hnot, ↓reduceIte, zero_mul]
          rw [hsplit]
          apply Finset.sum_congr rfl; intro Y hY
          change (if Y ∈ (Finset.univ : Finset (Fin n)).powersetCard k then _ else 0) * _ = _
          simp only [hY, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (Nat.choose n k : ℝ))
        have hcancel : 1 / (Nat.choose n k : ℝ) * (δ * (m : ℝ) * (Nat.choose n k : ℝ)) =
            δ * (m : ℝ) := by field_simp
        linarith
      have hρδ_le : (ρ * δ) * (k : ℝ) ≤ δ * (m : ℝ) := by
        have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_hi
        have hρk : ρ * (k : ℝ) ≤ (m : ℝ) :=
          (mul_le_mul_of_nonneg_left hkn_r (le_of_lt hρ0)).trans hgood.1
        have hmul := mul_le_mul_of_nonneg_left hρk (le_of_lt hδ0)
        linarith
      have hinner : ∀ X : Finset (Fin n),
          𝒟X.wt X * ((ρ * δ) * (k : ℝ)) ≤
            ∑ Y : Finset (Fin n), 𝒟X.wt X * 𝒟Y.wt Y *
              ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                (Y.map (paddedOutputs G)) : ℝ) := by
        intro X
        by_cases hcond : realSet ⊆ X ∧ X \ realSet ∈ dummySet.powersetCard (k - m)
        · have hge : ∑ Y : Finset (Fin n), 𝒟Y.wt Y *
              ((paddedDiGraph G).maxDisjointPaths (realSet.map (paddedInputs G hmn))
                (Y.map (paddedOutputs G)) : ℝ) ≤
            ∑ Y : Finset (Fin n), 𝒟Y.wt Y *
              ((paddedDiGraph G).maxDisjointPaths (X.map (paddedInputs G hmn))
                (Y.map (paddedOutputs G)) : ℝ) := by
            apply Finset.sum_le_sum; intro Y _
            apply mul_le_mul_of_nonneg_left _ (𝒟Y.nonneg Y)
            exact_mod_cast maxDisjointPaths_mono_left (paddedDiGraph G) (Y.map (paddedOutputs G))
              (Finset.map_subset_map.mpr hcond.1)
          have hmul := mul_le_mul_of_nonneg_left ((hρδ_le.trans hmono_avg).trans hge) (𝒟X.nonneg X)
          simpa [Finset.mul_sum, mul_assoc] using hmul
        · have hz : 𝒟X.wt X = 0 := by
            change (if realSet ⊆ X ∧ X \ realSet ∈ dummySet.powersetCard (k - m) then _ else 0) = 0
            simp only [hcond, ↓reduceIte]
          simp [hz]
      have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Fin n))))
        (fun X _ => hinner X)
      rw [← Finset.sum_mul, 𝒟X.sum_one, one_mul] at htot
      exact htot

/-- **Unconditional Depth-1 Quadratic Wire Lower Bound (`Ω(n²)`):**
In any depth-`1` arbitrary-gate circuit `G : ArbitraryGateCircuit m n N` computing a
`(ρ, δ)`-good code (`0 < ρ`, `0 < δ`, `n ≥ 1`), every input reaches at least `δ * n` outputs
via paths of length `0` or `1`, forcing `(m : ℝ) * (δ * n - 1) ≤ G.wireCount` and hence
`(ρ * δ / 2) * n^2 ≤ G.wireCount` whenever `2 ≤ δ * n`. -/
theorem depth1_code_wire_lb {m n N : Nat} (G : ArbitraryGateCircuit m n N)
    {ρ δ : ℝ} (hδ0 : 0 < δ) (hn1 : 1 ≤ n)
    (hdepth : G.HasDepth 1) (hgood : IsGoodCode G.eval ρ δ) :
    (m : ℝ) * (δ * (n : ℝ) - 1) ≤ (G.wireCount : ℝ) ∧
      (2 ≤ δ * (n : ℝ) → (ρ * δ / 2) * (n : ℝ) ^ 2 ≤ (G.wireCount : ℝ)) := by
  rcases hdepth with ⟨layer, hstep, hle1⟩
  have hper_in : ∀ i : Fin m, δ * (n : ℝ) ≤
      1 + (∑ j : Fin n, if G.edge (G.inputs i) (G.outputs j) = true then (1 : ℝ) else 0) := by
    intro i
    have hlem3 := lemma3_property2_expected_paths G (le_of_lt hδ0) hgood hn1 {i} (by simp)
    have hchoose : Nat.choose n 1 = n := Nat.choose_one_right n
    rw [hchoose, Nat.cast_one, mul_one] at hlem3
    have hbij : ∑ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard 1,
        (G.toDiGraph.maxDisjointPaths (({i} : Finset (Fin m)).map G.inputs)
          (Y.map G.outputs) : ℝ) =
        ∑ j : Fin n, (G.toDiGraph.maxDisjointPaths {G.inputs i} {G.outputs j} : ℝ) := by
      refine Finset.sum_bij (fun Y _ =>
        (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (by assumption)).2).choose) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro Y₁ hY₁ Y₂ hY₂ heq
        have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hY₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hY₂).2).choose_spec
        rw [h1, h2, heq]
      · intro j _
        refine ⟨{j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩, ?_⟩
        have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton j⟩)).2).choose_spec
        exact Finset.singleton_injective h1.symm
      · intro Y hY
        have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hY).2).choose_spec
        conv_lhs => rw [h1]
        simp [Finset.map_singleton]
    rw [hbij] at hlem3
    have hterm : ∀ j : Fin n,
        (G.toDiGraph.maxDisjointPaths {G.inputs i} {G.outputs j} : ℝ) ≤
        (if G.inputs i = G.outputs j then (1 : ℝ) else 0) +
        (if G.edge (G.inputs i) (G.outputs j) = true then (1 : ℝ) else 0) := by
      intro j
      by_cases h0 : G.toDiGraph.maxDisjointPaths {G.inputs i} {G.outputs j} = 0
      · rw [h0, Nat.cast_zero]; positivity
      · have hle1_p : G.toDiGraph.maxDisjointPaths {G.inputs i} {G.outputs j} ≤ 1 := by
          have := G.toDiGraph.maxDisjointPaths_le_minVertexCut {G.inputs i} {G.outputs j}
          have hcut := DiGraph.minVertexCut_le_of_isVertexCut
            (G.toDiGraph.isVertexCut_left {G.inputs i} {G.outputs j})
          simp at hcut; omega
        have hpos : 0 < G.toDiGraph.maxDisjointPaths {G.inputs i} {G.outputs j} :=
          Nat.pos_of_ne_zero h0
        obtain ⟨paths, hpaths, _⟩ :=
          G.toDiGraph.hasDisjointPaths_maxDisjointPaths {G.inputs i} {G.outputs j}
        let p := paths ⟨0, hpos⟩
        have hp := hpaths ⟨0, hpos⟩
        have hh : p.head hp.ne_nil = G.inputs i := Finset.mem_singleton.mp hp.2.2.1
        have hl : p.getLast hp.ne_nil = G.outputs j := Finset.mem_singleton.mp hp.2.2.2
        have hw : G.toDiGraph.IsWalk p := hp.1
        have hor : G.inputs i = G.outputs j ∨ G.edge (G.inputs i) (G.outputs j) = true := by
          match hp_eq : p with
          | [] => exact absurd hp_eq hp.ne_nil
          | [a] =>
              simp only [hp_eq, List.head_cons] at hh
              simp only [hp_eq, List.getLast_singleton] at hl
              exact Or.inl (hh.symm.trans hl)
          | [a, b] =>
              rw [hp_eq] at hw
              simp only [hp_eq, List.head_cons] at hh
              simp only [hp_eq, List.getLast_cons_cons, List.getLast_singleton] at hl
              exact Or.inr (by rw [← hh, ← hl]; exact hw.1)
          | a :: b :: c :: _ =>
              rw [hp_eq] at hw
              have h1 := hstep a b hw.1
              have h2 := hstep b c hw.2.1
              have h3 := hle1 c
              omega
        have hr1 : (G.toDiGraph.maxDisjointPaths {G.inputs i} {G.outputs j} : ℝ) ≤ 1 := by
          exact_mod_cast hle1_p
        rcases hor with heq | hedge
        · have h1 : (if G.inputs i = G.outputs j then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr (fun h => absurd heq h)
          rw [h1]
          have hnn : (0 : ℝ) ≤ if G.edge (G.inputs i) (G.outputs j) = true then 1 else 0 := by
            positivity
          linarith
        · have h1 : (if G.edge (G.inputs i) (G.outputs j) = true then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr (fun h => absurd hedge h)
          rw [h1]
          have hnn : (0 : ℝ) ≤ if G.inputs i = G.outputs j then 1 else 0 := by positivity
          linarith
    have hsum_eq : ∑ j : Fin n, (if G.inputs i = G.outputs j then (1 : ℝ) else 0) ≤ 1 := by
      have hnat : ∑ j : Fin n, (if G.inputs i = G.outputs j then 1 else 0) ≤ 1 := by
        rw [← Finset.card_filter]
        exact Finset.card_le_one.mpr (fun j₁ hj₁ j₂ hj₂ =>
          G.outputs.injective ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
      exact_mod_cast hnat
    have htot := hlem3.trans (Finset.sum_le_sum (fun j _ => hterm j))
    rw [Finset.sum_add_distrib] at htot
    linarith
  have hsum_m : (m : ℝ) * (δ * (n : ℝ) - 1) ≤ (G.wireCount : ℝ) := by
    have h1 : ∑ i : Fin m, (δ * (n : ℝ) - 1) ≤
        ∑ i : Fin m, ∑ j : Fin n, if G.edge (G.inputs i) (G.outputs j) = true then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun i _ => by linarith [hper_in i])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : ∑ i : Fin m, ∑ j : Fin n,
        (if G.edge (G.inputs i) (G.outputs j) = true then 1 else 0) ≤ G.wireCount := by
      have heq : ∑ i : Fin m, ∑ j : Fin n,
          (if G.edge (G.inputs i) (G.outputs j) = true then 1 else 0) =
          ∑ u ∈ Finset.univ.image G.inputs, ∑ w ∈ Finset.univ.image G.outputs,
            if G.edge u w = true then 1 else 0 := by
        rw [Finset.sum_image (fun a _ b _ hab => G.inputs.injective hab)]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_image (fun a _ b _ hab => G.outputs.injective hab)]
      rw [heq]
      have hwire : G.wireCount =
          ∑ u : Fin N, ∑ w : Fin N, if G.edge u w = true then 1 else 0 := by
        unfold ArbitraryGateCircuit.wireCount DiGraph.edgeCount ArbitraryGateCircuit.toDiGraph
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [hwire]
      exact (Finset.sum_le_sum (fun u _ =>
        Finset.sum_le_sum_of_subset (Finset.subset_univ _))).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    exact h1.trans (by exact_mod_cast h2)
  refine ⟨hsum_m, ?_⟩
  intro h2
  have hhalf : δ * (n : ℝ) / 2 ≤ δ * (n : ℝ) - 1 := by linarith
  have hmul : (ρ * (n : ℝ)) * (δ * (n : ℝ) / 2) ≤ (m : ℝ) * (δ * (n : ℝ) - 1) :=
    mul_le_mul hgood.1 hhalf (by positivity) (Nat.cast_nonneg m)
  have hrew : (ρ * (n : ℝ)) * (δ * (n : ℝ) / 2) = (ρ * δ / 2) * (n : ℝ) ^ 2 := by ring
  linarith

/-- **General Depth-`d` Densely-Regular Reduction Bridge:**
Any wire lower bound `lb n` holding for every depth-`d` `(ρ * δ, ρ, 1 / n)`-densely-regular
`n`-input `n`-output graph transfers verbatim (with zero constant loss!) to every depth-`d`
arbitrary-gate circuit `G : ArbitraryGateCircuit m n N` (`m ≤ n`, `n ≥ 1`) computing a
`(ρ, δ)`-good code. -/
theorem depth_d_code_wire_lb_of_densely_regular_lb {d : Nat} {ρ δ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ) (lb : Nat → ℝ)
    (hdr : ∀ {V : Type} [Fintype V] [DecidableEq V] {n : Nat}
      (H : DiGraph V) (ins outs : Fin n ↪ V),
      0 < n → GraphHasDepth H d → IsDenselyRegular H ins outs (ρ * δ) ρ (1 / (n : ℝ)) →
      lb n ≤ (H.edgeCount : ℝ)) :
    ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
      m ≤ n → 0 < n → G.HasDepth d → IsGoodCode G.eval ρ δ →
      lb n ≤ (G.wireCount : ℝ) := by
  intro m n N G hmn hn0 hdepth hgood
  have hreg := corollary15_densely_regular G hρ0 hρ1 hδ0 hmn hn0 hgood
  have hdep := paddedDiGraph_hasDepth G hdepth
  have hlb := hdr (paddedDiGraph G) (paddedInputs G hmn) (paddedOutputs G) hn0 hdep hreg
  rwa [paddedDiGraph_edgeCount] at hlb

/-- **Depth-3 Densely-Regular Reduction Specialization:**
Specializes `depth_d_code_wire_lb_of_densely_regular_lb` to `d = 3`, showing that Pudlák's
`Ω(n lg lg n)` lower bound on depth-3 `(ρ δ, ρ, 1/n)`-densely-regular graphs transfers directly
to every depth-3 arbitrary-gate circuit computing a `(ρ, δ)`-good code. -/
theorem depth3_code_wire_lb_of_densely_regular_lb {ρ δ c : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ)
    (hdr3 : ∀ {V : Type} [Fintype V] [DecidableEq V] {n : Nat}
      (H : DiGraph V) (ins outs : Fin n ↪ V),
      0 < n → GraphHasDepth H 3 → IsDenselyRegular H ins outs (ρ * δ) ρ (1 / (n : ℝ)) →
      c * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (H.edgeCount : ℝ)) :
    ∀ {m n N : Nat} (G : ArbitraryGateCircuit m n N),
      m ≤ n → 0 < n → G.HasDepth 3 → IsGoodCode G.eval ρ δ →
      c * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (G.wireCount : ℝ) :=
  depth_d_code_wire_lb_of_densely_regular_lb hρ0 hρ1 hδ0
    (fun n => c * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))) hdr3

end PNP.GKPV12Depth2And3CodeWireBounds
