/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS07MonotoneDTInfluenceCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Donnell–Servedio (2007) Fourier Concentration, `L₁` Norm, & OSSS Inequality

This module builds the spectral concentration and variable-discovery engine behind
Ryan O'Donnell and Rocco A. Servedio, *"Learning Monotone Decision Trees in Polynomial Time"*,
*SIAM Journal on Computing* 37(3):827–844 (2007), `doi:10.1137/060669309` (preliminary
*CCC 2006*, pp. 213–225, `doi:10.1109/ccc.2006.25`), together with the O'Donnell–Saks–Schramm–Servedio (OSSS)
decision-tree variance inequality (*FOCS 2005*, pp. 235–244, `doi:10.1109/SFCS.2005.34`).

## Main Results

1. **Fourier `L₂` Tail Concentration & Low-Degree Approximation:**
   - Exact Parseval error formula `fourierTrunc_l2_err` and sign-threshold error bound
     `disagreeProb_signHyp_le_l2_sq`.
   - Markov Fourier degree tail bound `fourier_tail_le_inf_div` (`∑_{|S| > d} f̂(S)² ≤ I(f) / d`),
     specialized via `PNP.OS07MonotoneDTInfluenceCore` to both
     `os07_monotone_dt_fourier_tail_log2` (`≤ √(log₂ s) / d`) and
     `os07_monotone_dt_fourier_tail_sqrt_size` (`≤ √s / d`), with exact `ε`-approximation
     corollaries (`os07_monotone_dt_low_degree_approx_log2`,
     `os07_monotone_dt_low_degree_approx_sqrt_size`).
2. **Decision-Tree Fourier `L₁` Norm (`L₁(T) ≤ s`) & Heavy-Coefficient Sparsity:**
   - Exact structural induction `dt_fourier_l1_le_leafSize`: for EVERY (even non-monotone)
     decision tree `T` of leaf size `s`, `∑_S |f̂(S)| ≤ s`.
   - Heavy-coefficient cardinality bounds `heavySet_card_le_l1` (`≤ L₁ / τ`) and
     `heavySet_card_le_parseval` (`≤ 1 / τ²`), yielding `dt_heavy_fourier_approx`: restricting to
     `|f̂(S)| ≥ ε / s` keeps at most `s² / ε` coefficients and achieves `L₂²` and sign error `≤ ε`.
3. **Full OSSS Inequality (`Var(T) ≤ ∑_i δ_i(T) Inf_i(T)`) & High-Influence Variables:**
   - Elementary reverse-order path coupling `DecTree.coup` with uniform marginal preservation
     (`unifExpect2_coup_eq`) and inductive coupling bound (`osss_coupling_bound`), proving the
     unconditional OSSS inequality `osss_inequality` for every decision tree `T`.
   - Combined with `dt_avgDepth_simplify_le_log2_leafSize`, yields
     `os07_exists_high_influence_var`: every size-`s` (`s ≥ 2`) decision tree has a coordinate
     with `Inf_i(T) ≥ Var(T) / log₂ s`, and for monotone `T`, `f̂({i}) ≥ Var(T) / log₂ s`
     (`os07_monotone_exists_large_deg1_fourier`).
   - Exact monotone split variance drop `monotone_split_variance_drop`:
     `Var(f) - (Var(f₀) + Var(f₁)) / 2 = (Inf_i(f))²`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PNP.OS07MonotoneDT

open Finset

/-! ## Section 1: Fourier `L₂` Tail Concentration & Low-Degree Approximation -/

/-- Total squared Fourier weight strictly above degree `d`. -/
noncomputable def fourierWeightAbove {n : ℕ} (g : BoolInput n → ℝ) (d : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => d < S.card),
    (fourierCoeff g S) ^ 2

/-- Truncated Fourier expansion of `g` supported on a coefficient family `𝒞`. -/
noncomputable def fourierTrunc {n : ℕ} (g : BoolInput n → ℝ)
    (𝒞 : Finset (Finset (Fin n))) (x : BoolInput n) : ℝ :=
  ∑ S ∈ 𝒞, fourierCoeff g S * chi S x

/-- All subsets of `Fin n` of cardinality at most `d`. -/
def degLeSet (n d : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d)

/-- Sign-threshold Boolean hypothesis `decide (0 ≤ h x)` associated with a real-valued predictor. -/
noncomputable def signHyp {n : ℕ} (h : BoolInput n → ℝ) (x : BoolInput n) : Bool :=
  decide (0 ≤ h x)

/-- Uniform disagreement probability `Pr_x[f(x) ≠ g(x)]` between two Boolean functions. -/
noncomputable def disagreeProb {n : ℕ} (f g : BoolInput n → Bool) : ℝ :=
  unifExpect (fun x => if f x ≠ g x then (1 : ℝ) else 0)

/-- Fourier coefficient of a linear combination `∑ S ∈ 𝒞, c S * χ_S` at `T` equals `c T` if
`T ∈ 𝒞` and `0` otherwise. -/
theorem fourierCoeff_sum_chi {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ S ∈ 𝒞, c S * chi S x) T = if T ∈ 𝒞 then c T else 0 := by
  unfold fourierCoeff
  have hexp : (fun x => (∑ S ∈ 𝒞, c S * chi S x) * chi T x) =
      fun x => ∑ S ∈ 𝒞, c S * (chi S x * chi T x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hexp, unifExpect_finset_sum]
  have hterm : ∀ S ∈ 𝒞, unifExpect (fun x => c S * (chi S x * chi T x)) =
      if S = T then c S else 0 := by
    intro S _
    rw [unifExpect_const_mul, chi_orthonormal]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq']

/-- Exact Parseval `L₂²` error of an arbitrary Fourier approximation `∑ S ∈ 𝒞, c S * χ_S`:
`𝔼[(g - h)²] = ∑_{S ∉ 𝒞} ĝ(S)² + ∑_{S ∈ 𝒞} (ĝ(S) - c(S))²`. -/
theorem fourier_approx_l2_err {n : ℕ} (g : BoolInput n → ℝ)
    (𝒞 : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) :
    unifExpect (fun x => (g x - ∑ S ∈ 𝒞, c S * chi S x) ^ 2) =
      (∑ S ∈ Finset.univ \ 𝒞, (fourierCoeff g S) ^ 2) +
        (∑ S ∈ 𝒞, (fourierCoeff g S - c S) ^ 2) := by
  rw [parseval]
  have hcoeff : ∀ S : Finset (Fin n),
      (fourierCoeff (fun x => g x - ∑ T ∈ 𝒞, c T * chi T x) S) ^ 2 =
        if S ∈ 𝒞 then (fourierCoeff g S - c S) ^ 2 else (fourierCoeff g S) ^ 2 := by
    intro S
    rw [fourierCoeff_sub, fourierCoeff_sum_chi]
    split_ifs <;> simp
  simp_rw [hcoeff]
  have hsplit := Finset.sum_sdiff (Finset.subset_univ 𝒞)
    (f := fun S : Finset (Fin n) =>
      if S ∈ 𝒞 then (fourierCoeff g S - c S) ^ 2 else (fourierCoeff g S) ^ 2)
  rw [← hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    simp only [(Finset.mem_sdiff.mp hS).2, ↓reduceIte]
  · refine Finset.sum_congr rfl fun S hS => ?_
    simp only [hS, ↓reduceIte]

/-- Exact Parseval `L₂²` error of truncating `g` to Fourier coefficients in `𝒞`. -/
theorem fourierTrunc_l2_err {n : ℕ} (g : BoolInput n → ℝ) (𝒞 : Finset (Finset (Fin n))) :
    unifExpect (fun x => (g x - fourierTrunc g 𝒞 x) ^ 2) =
      ∑ S ∈ Finset.univ \ 𝒞, (fourierCoeff g S) ^ 2 := by
  have h := fourier_approx_l2_err g 𝒞 (fourierCoeff g)
  have hzero : ∑ S ∈ 𝒞, (fourierCoeff g S - fourierCoeff g S) ^ 2 = 0 := by simp
  rw [hzero, add_zero] at h
  exact h

/-- Sign disagreement probability is bounded by squared `L₂` error:
`Pr_x[f(x) ≠ signHyp h x] ≤ 𝔼_x[(sgnFn f x - h x)²]`. -/
theorem disagreeProb_signHyp_le_l2_sq {n : ℕ} (f : BoolInput n → Bool) (h : BoolInput n → ℝ) :
    disagreeProb f (signHyp h) ≤ unifExpect (fun x => (sgnFn f x - h x) ^ 2) := by
  apply unifExpect_mono
  intro x
  by_cases h0 : 0 ≤ h x
  · cases hfx : f x
    · simp only [signHyp, sgnFn, boolToPM, h0, hfx, decide_true, ne_eq, Bool.false_eq_true,
        not_false_eq_true, ↓reduceIte]
      nlinarith
    · simp only [signHyp, sgnFn, boolToPM, h0, hfx, decide_true, ne_eq, not_true_eq_false,
        ↓reduceIte]
      exact sq_nonneg _
  · cases hfx : f x
    · simp only [signHyp, sgnFn, boolToPM, h0, hfx, decide_false, ne_eq, not_true_eq_false,
        ↓reduceIte]
      exact sq_nonneg _
    · simp only [signHyp, sgnFn, boolToPM, h0, hfx, decide_false, ne_eq, Bool.true_eq_false,
        not_false_eq_true, ↓reduceIte]
      nlinarith

/-- Exact relation between `Finset.univ \ degLeSet n d` and the strict degree tail filter. -/
theorem sdiff_degLeSet_eq_filter_gt (n d : ℕ) :
    (Finset.univ : Finset (Finset (Fin n))) \ degLeSet n d =
      (Finset.univ : Finset (Finset (Fin n))).filter (fun S => d < S.card) := by
  ext S
  simp [degLeSet]

/-- Markov Fourier degree tail bound: `(d + 1) * ∑_{|S| > d} f̂(S)² ≤ I(f)`. -/
theorem succ_mul_fourierWeightAbove_le_totalInf {n : ℕ} (f : BoolInput n → Bool) (d : ℕ) :
    ((d + 1 : ℕ) : ℝ) * fourierWeightAbove (sgnFn f) d ≤ totalInf f := by
  rw [totalInf_eq_fourier]
  unfold fourierWeightAbove
  rw [Finset.mul_sum]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
        ((d + 1 : ℕ) : ℝ) * (fourierCoeff (sgnFn f) S) ^ 2
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
          (S.card : ℝ) * (fourierCoeff (sgnFn f) S) ^ 2 := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hgt : d < S.card := (Finset.mem_filter.mp hS).2
        have hle : ((d + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hgt
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (sgnFn f) S) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => ?_
        positivity

/-- Markov Fourier degree tail bound for `0 < d`: `∑_{|S| > d} f̂(S)² ≤ I(f) / d`. -/
theorem fourier_tail_le_inf_div {n : ℕ} (f : BoolInput n → Bool) {d : ℕ} (hd : 0 < d) :
    fourierWeightAbove (sgnFn f) d ≤ totalInf f / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_pos]
  have h1 := succ_mul_fourierWeightAbove_le_totalInf f d
  have hnn : 0 ≤ fourierWeightAbove (sgnFn f) d :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
  calc fourierWeightAbove (sgnFn f) d * (d : ℝ)
      = (d : ℝ) * fourierWeightAbove (sgnFn f) d := by ring
    _ ≤ ((d + 1 : ℕ) : ℝ) * fourierWeightAbove (sgnFn f) d :=
        mul_le_mul_of_nonneg_right hle hnn
    _ ≤ totalInf f := h1

/-- **OS07 Monotone DT Fourier Tail (`√(log₂ s)` form):**
Every monotone size-`s` decision tree has Fourier weight above degree `d` at most
`√(log₂ s) / d`. -/
theorem os07_monotone_dt_fourier_tail_log2 {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) {d : ℕ} (hd : 0 < d) :
    fourierWeightAbove (sgnFn T.eval) d ≤ Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact le_trans (fourier_tail_le_inf_div T.eval hd)
    (div_le_div_of_nonneg_right (os07_monotone_dt_influence_le_sqrt_log2_size T hmono) hd_pos.le)

/-- **OS07 Monotone DT Fourier Tail (`√s` form):**
Every monotone size-`s` decision tree has Fourier weight above degree `d` at most `√s / d`. -/
theorem os07_monotone_dt_fourier_tail_sqrt_size {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) {d : ℕ} (hd : 0 < d) :
    fourierWeightAbove (sgnFn T.eval) d ≤ Real.sqrt (T.leafSize : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact le_trans (fourier_tail_le_inf_div T.eval hd)
    (div_le_div_of_nonneg_right (os07_monotone_dt_influence_le_sqrt_size T hmono) hd_pos.le)

/-- **Low-Degree Approximation of Monotone Decision Trees (`√(log₂ s) / ε` cutoff):**
Truncating a monotone size-`s` decision tree at degree `d ≥ √(log₂ s) / ε` (`d ≥ 1`) achieves
`L₂²` error and sign-classification error at most `ε`. -/
theorem os07_monotone_dt_low_degree_approx_log2 {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (hd_ge : Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε ≤ (d : ℝ)) :
    unifExpect (fun x => (sgnFn T.eval x - fourierTrunc (sgnFn T.eval) (degLeSet n d) x) ^ 2) ≤ ε ∧
    disagreeProb T.eval (signHyp (fourierTrunc (sgnFn T.eval) (degLeSet n d))) ≤ ε := by
  have hl2 :
      unifExpect (fun x => (sgnFn T.eval x - fourierTrunc (sgnFn T.eval) (degLeSet n d) x) ^ 2) ≤
        ε := by
    rw [fourierTrunc_l2_err, sdiff_degLeSet_eq_filter_gt]
    change fourierWeightAbove (sgnFn T.eval) d ≤ ε
    have htail := os07_monotone_dt_fourier_tail_log2 T hmono hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hmul : Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) ≤ (d : ℝ) * ε := by
      rwa [div_le_iff₀ hε] at hd_ge
    have hdiv : Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / (d : ℝ) ≤ ε := by
      rw [div_le_iff₀ hd_pos]; linarith
    exact le_trans htail hdiv
  exact ⟨hl2, le_trans (disagreeProb_signHyp_le_l2_sq _ _) hl2⟩

/-- **Low-Degree Approximation of Monotone Decision Trees (`√s / ε` cutoff):**
Truncating a monotone size-`s` decision tree at degree `d ≥ √s / ε` (`d ≥ 1`) achieves
`L₂²` error and sign-classification error at most `ε`. -/
theorem os07_monotone_dt_low_degree_approx_sqrt_size {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (hd_ge : Real.sqrt (T.leafSize : ℝ) / ε ≤ (d : ℝ)) :
    unifExpect (fun x => (sgnFn T.eval x - fourierTrunc (sgnFn T.eval) (degLeSet n d) x) ^ 2) ≤ ε ∧
    disagreeProb T.eval (signHyp (fourierTrunc (sgnFn T.eval) (degLeSet n d))) ≤ ε := by
  have hl2 :
      unifExpect (fun x => (sgnFn T.eval x - fourierTrunc (sgnFn T.eval) (degLeSet n d) x) ^ 2) ≤
        ε := by
    rw [fourierTrunc_l2_err, sdiff_degLeSet_eq_filter_gt]
    change fourierWeightAbove (sgnFn T.eval) d ≤ ε
    have htail := os07_monotone_dt_fourier_tail_sqrt_size T hmono hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hmul : Real.sqrt (T.leafSize : ℝ) ≤ (d : ℝ) * ε := by
      rwa [div_le_iff₀ hε] at hd_ge
    have hdiv : Real.sqrt (T.leafSize : ℝ) / (d : ℝ) ≤ ε := by
      rw [div_le_iff₀ hd_pos]; linarith
    exact le_trans htail hdiv
  exact ⟨hl2, le_trans (disagreeProb_signHyp_le_l2_sq _ _) hl2⟩

/-! ## Section 2: Decision-Tree Fourier `L₁` Norm (`L₁(T) ≤ s`) & Heavy-Coefficient Sparsity -/

/-- The Fourier `L₁` spectral norm `L₁(g) = ∑_S |ĝ(S)|`. -/
noncomputable def fourierL1 {n : ℕ} (g : BoolInput n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), |fourierCoeff g S|

/-- The set of `τ`-heavy Fourier coefficients `{S : τ ≤ |ĝ(S)|}`. -/
noncomputable def heavySet {n : ℕ} (g : BoolInput n → ℝ) (τ : ℝ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun S => τ ≤ |fourierCoeff g S|)

/-- Fourier `L₁` norm is nonnegative. -/
theorem fourierL1_nonneg {n : ℕ} (g : BoolInput n → ℝ) : 0 ≤ fourierL1 g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Triangle inequality for the Fourier `L₁` norm. -/
theorem fourierL1_add_le {n : ℕ} (g h : BoolInput n → ℝ) :
    fourierL1 (fun x => g x + h x) ≤ fourierL1 g + fourierL1 h := by
  unfold fourierL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- Homogeneity of the Fourier `L₁` norm under scalar multiplication. -/
theorem fourierL1_const_mul {n : ℕ} (c : ℝ) (g : BoolInput n → ℝ) :
    fourierL1 (fun x => c * g x) = |c| * fourierL1 g := by
  unfold fourierL1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_const_mul, abs_mul]

/-- Multiplying a function by a singleton character `boolToPM (x i)` preserves its Fourier `L₁`
norm (it permutes Fourier coefficients by `S ↦ symmDiff S {i}`). -/
theorem fourierL1_mul_chi_singleton {n : ℕ} (i : Fin n) (g : BoolInput n → ℝ) :
    fourierL1 (fun x => boolToPM (x i) * g x) = fourierL1 g := by
  unfold fourierL1
  refine Finset.sum_bij (fun S _ => symmDiff S {i}) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro S₁ _ S₂ _ h
    have := congrArg (fun U => symmDiff U {i}) h
    simpa [symmDiff_assoc] using this
  · intro T _
    exact ⟨symmDiff T {i}, Finset.mem_univ _, by simp⟩
  · intro S _
    congr 1
    unfold fourierCoeff
    congr 1; funext x
    dsimp only
    rw [← chi_mul_chi S {i} x, chi_singleton]
    ring

/-- **Decision-Tree Fourier `L₁` Norm Bound (`L₁(T) ≤ leafSize T`):**
For EVERY finite Boolean decision tree `T` (monotone or non-monotone),
`∑_S |f̂(S)| ≤ leafSize T`. -/
theorem dt_fourier_l1_le_leafSize {n : ℕ} (T : DecTree n) :
    fourierL1 (sgnFn T.eval) ≤ (T.leafSize : ℝ) := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    cases T with
    | leaf b =>
      have hcoeff : ∀ S : Finset (Fin n),
          |fourierCoeff (sgnFn (DecTree.leaf b : DecTree n).eval) S| = if S = ∅ then 1 else 0 := by
        intro S
        by_cases hS : S = ∅
        · subst hS
          simp only [↓reduceIte, fourierCoeff_empty]
          have hconst : sgnFn (DecTree.leaf b : DecTree n).eval = fun _ => boolToPM b := rfl
          rw [hconst, unifExpect_const, abs_boolToPM]
        · simp only [hS, ↓reduceIte]
          unfold fourierCoeff
          have hfn : (fun x : BoolInput n => sgnFn (DecTree.leaf b).eval x * chi S x) =
              fun x => boolToPM b * chi S x := rfl
          rw [hfn, unifExpect_const_mul, unifExpect_chi_eq_zero hS, mul_zero, abs_zero]
      unfold fourierL1
      simp_rw [hcoeff]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [DecTree.leafSize, ← hsz]
    | branch i t0 t1 =>
      let t0' := t0.restrictTree i false
      let t1' := t1.restrictTree i true
      have he0 : ∀ x, t0'.eval x = t0.eval (setBit x i false) := t0.restrictTree_eval i false
      have he1 : ∀ x, t1'.eval x = t1.eval (setBit x i true) := t1.restrictTree_eval i true
      have hs0le : t0'.leafSize ≤ t0.leafSize := t0.restrictTree_leafSize_le i false
      have hs1le : t1'.leafSize ≤ t1.leafSize := t1.restrictTree_leafSize_le i true
      have hp0 := t0.leafSize_pos
      have hp1 := t1.leafSize_pos
      simp only [DecTree.leafSize] at hsz
      have ih0 := ih t0'.leafSize (by omega) t0' rfl
      have ih1 := ih t1'.leafSize (by omega) t1' rfl
      have hdecomp : sgnFn (DecTree.branch i t0 t1).eval =
          fun x =>
            ((1 / 2 : ℝ) * sgnFn t0'.eval x + (1 / 2 : ℝ) * sgnFn t1'.eval x) +
            ((1 / 2 : ℝ) * (boolToPM (x i) * sgnFn t1'.eval x) +
              (-1 / 2 : ℝ) * (boolToPM (x i) * sgnFn t0'.eval x)) := by
        funext x
        simp only [sgnFn, DecTree.eval]
        cases hxi : x i
        · have hset : setBit x i false = x := by rw [← hxi, setBit_same]
          simp only [Bool.false_eq_true, ↓reduceIte, boolToPM, he0 x, hset]
          ring
        · have hset : setBit x i true = x := by rw [← hxi, setBit_same]
          simp only [↓reduceIte, boolToPM, he1 x, hset]
          ring
      have htri :
          fourierL1 (sgnFn (DecTree.branch i t0 t1).eval) ≤
            fourierL1 (sgnFn t0'.eval) + fourierL1 (sgnFn t1'.eval) := by
        rw [hdecomp]
        have h1 := fourierL1_add_le
          (fun x => (1 / 2 : ℝ) * sgnFn t0'.eval x + (1 / 2 : ℝ) * sgnFn t1'.eval x)
          (fun x => (1 / 2 : ℝ) * (boolToPM (x i) * sgnFn t1'.eval x) +
            (-1 / 2 : ℝ) * (boolToPM (x i) * sgnFn t0'.eval x))
        have h2 := fourierL1_add_le (fun x => (1 / 2 : ℝ) * sgnFn t0'.eval x)
          (fun x => (1 / 2 : ℝ) * sgnFn t1'.eval x)
        have h3 := fourierL1_add_le (fun x => (1 / 2 : ℝ) * (boolToPM (x i) * sgnFn t1'.eval x))
          (fun x => (-1 / 2 : ℝ) * (boolToPM (x i) * sgnFn t0'.eval x))
        rw [fourierL1_const_mul, fourierL1_const_mul] at h2
        rw [fourierL1_const_mul, fourierL1_const_mul,
          fourierL1_mul_chi_singleton, fourierL1_mul_chi_singleton] at h3
        have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        have hmhalf : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [hhalf] at h2
        rw [hhalf, hmhalf] at h3
        linarith
      have hcast : (t0'.leafSize : ℝ) + (t1'.leafSize : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : t0'.leafSize + t1'.leafSize ≤ m)
      linarith

/-- `L₁` cardinality bound on `τ`-heavy Fourier coefficients: `|heavySet g τ| ≤ L₁(g) / τ`. -/
theorem heavySet_card_le_l1 {n : ℕ} (g : BoolInput n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((heavySet g τ).card : ℝ) ≤ fourierL1 g / τ := by
  rw [le_div_iff₀ hτ]
  calc ((heavySet g τ).card : ℝ) * τ
      = ∑ _S ∈ heavySet g τ, τ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ heavySet g τ, |fourierCoeff g S| :=
        Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2
    _ ≤ ∑ S : Finset (Fin n), |fourierCoeff g S| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- Parseval cardinality bound on `τ`-heavy Fourier coefficients of any Boolean function:
`|heavySet (sgnFn f) τ| ≤ 1 / τ²`. -/
theorem heavySet_card_le_parseval {n : ℕ} (f : BoolInput n → Bool) {τ : ℝ} (hτ : 0 < τ) :
    ((heavySet (sgnFn f) τ).card : ℝ) ≤ 1 / τ ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hτ)]
  calc ((heavySet (sgnFn f) τ).card : ℝ) * τ ^ 2
      = ∑ _S ∈ heavySet (sgnFn f) τ, τ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ heavySet (sgnFn f) τ, (fourierCoeff (sgnFn f) S) ^ 2 := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hge : τ ≤ |fourierCoeff (sgnFn f) S| := (Finset.mem_filter.mp hS).2
        rw [← sq_abs (fourierCoeff (sgnFn f) S)]
        nlinarith [abs_nonneg (fourierCoeff (sgnFn f) S)]
    _ ≤ ∑ S : Finset (Fin n), (fourierCoeff (sgnFn f) S) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = 1 := parseval_bool f

/-- Squared Fourier weight outside the `τ`-heavy set is at most `τ · L₁(g)`. -/
theorem heavySet_l2_tail_le {n : ℕ} (g : BoolInput n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ S ∈ Finset.univ \ heavySet g τ, (fourierCoeff g S) ^ 2 ≤ τ * fourierL1 g := by
  unfold fourierL1
  rw [Finset.mul_sum]
  calc ∑ S ∈ Finset.univ \ heavySet g τ, (fourierCoeff g S) ^ 2
      ≤ ∑ S ∈ Finset.univ \ heavySet g τ, τ * |fourierCoeff g S| := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hnot : ¬ (τ ≤ |fourierCoeff g S|) := by
          have hmem := (Finset.mem_sdiff.mp hS).2
          simpa [heavySet] using hmem
        have hlt : |fourierCoeff g S| ≤ τ := le_of_not_ge hnot
        calc (fourierCoeff g S) ^ 2 = |fourierCoeff g S| * |fourierCoeff g S| := by
              rw [← sq_abs, sq]
          _ ≤ τ * |fourierCoeff g S| := mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
    _ ≤ ∑ S : Finset (Fin n), τ * |fourierCoeff g S| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          mul_nonneg hτ (abs_nonneg _)

/-- **Kushilevitz–Mansour / Mansour Heavy-Coefficient Approximation for Decision Trees:**
For EVERY decision tree `T` of leaf size `s` and `ε > 0`, taking `τ = ε / s`, the heavy Fourier
set `heavySet (sgnFn T.eval) τ` has at most `s² / ε` coefficients and achieves `L₂²` and sign
approximation error at most `ε`. -/
theorem dt_heavy_fourier_approx {n : ℕ} (T : DecTree n) {ε : ℝ} (hε : 0 < ε) :
    let τ : ℝ := ε / (T.leafSize : ℝ)
    let H := heavySet (sgnFn T.eval) τ
    (H.card : ℝ) ≤ (T.leafSize : ℝ) ^ 2 / ε ∧
    unifExpect (fun x => (sgnFn T.eval x - fourierTrunc (sgnFn T.eval) H x) ^ 2) ≤ ε ∧
    disagreeProb T.eval (signHyp (fourierTrunc (sgnFn T.eval) H)) ≤ ε := by
  intro τ H
  have hs_pos : (0 : ℝ) < (T.leafSize : ℝ) := T.leafSize_cast_pos
  have hτ_pos : 0 < τ := div_pos hε hs_pos
  have hl1 : fourierL1 (sgnFn T.eval) ≤ (T.leafSize : ℝ) := dt_fourier_l1_le_leafSize T
  have hcard : (H.card : ℝ) ≤ (T.leafSize : ℝ) ^ 2 / ε := by
    calc (H.card : ℝ) ≤ fourierL1 (sgnFn T.eval) / τ := heavySet_card_le_l1 _ hτ_pos
      _ ≤ (T.leafSize : ℝ) / (ε / (T.leafSize : ℝ)) :=
          div_le_div_of_nonneg_right hl1 hτ_pos.le
      _ = (T.leafSize : ℝ) ^ 2 / ε := by field_simp [hε.ne', hs_pos.ne']
  have hl2 :
      unifExpect (fun x => (sgnFn T.eval x - fourierTrunc (sgnFn T.eval) H x) ^ 2) ≤ ε := by
    rw [fourierTrunc_l2_err]
    calc ∑ S ∈ Finset.univ \ H, (fourierCoeff (sgnFn T.eval) S) ^ 2
        ≤ τ * fourierL1 (sgnFn T.eval) := heavySet_l2_tail_le _ hτ_pos.le
      _ ≤ (ε / (T.leafSize : ℝ)) * (T.leafSize : ℝ) :=
          mul_le_mul_of_nonneg_left hl1 hτ_pos.le
      _ = ε := by field_simp [hs_pos.ne']
  exact ⟨hcard, hl2, le_trans (disagreeProb_signHyp_le_l2_sq _ _) hl2⟩

/-! ## Section 3: Full OSSS Inequality (`Var(T) ≤ ∑_i δ_i(T) Inf_i(T)`) & High-Influence Variables -/

/-- Uniform expectation over two independent Boolean inputs `(x, y) ∈ {0, 1}^n × {0, 1}^n`. -/
noncomputable def unifExpect2 {n : ℕ} (Φ : BoolInput n → BoolInput n → ℝ) : ℝ :=
  unifExpect (fun x => unifExpect (fun y => Φ x y))

/-- Reverse-order OSSS path coupling: runs `T` on `x` and overwrites each queried coordinate `i`
of `y` with `x i`, performing the root assignment `setBit ... i (x i)` on the outside so that
recursive sub-couplings act on the untouched independent input `y`. -/
def DecTree.coup {n : ℕ} : DecTree n → BoolInput n → BoolInput n → BoolInput n
  | .leaf _, _, y => y
  | .branch i t0 t1, x, y => setBit (if x i then t1.coup x y else t0.coup x y) i (x i)

/-- If `T.NotQueries i`, then `T.coup x y` does not depend on `x i`. -/
theorem DecTree.coup_setBit_left_of_notQueries {n : ℕ} {i : Fin n} :
    ∀ {T : DecTree n}, T.NotQueries i →
      ∀ x y b, T.coup (setBit x i b) y = T.coup x y
  | .leaf _, _, _, _, _ => rfl
  | .branch j t0 t1, ⟨hji, h0, h1⟩, x, y, b => by
      simp only [DecTree.coup, setBit_ne x b hji]
      cases x j <;>
        simp [t0.coup_setBit_left_of_notQueries h0, t1.coup_setBit_left_of_notQueries h1]

/-- For a `NoRepeat` tree `T`, `T.eval (T.coup x y) = T.eval x`. -/
theorem DecTree.coup_eval_of_noRepeat {n : ℕ} :
    ∀ {T : DecTree n}, T.NoRepeat → ∀ x y, T.eval (T.coup x y) = T.eval x
  | .leaf _, _, _, _ => rfl
  | .branch i t0 t1, ⟨h0, h1, hr0, hr1⟩, x, y => by
      simp only [DecTree.coup, DecTree.eval, setBit_self]
      cases hxi : x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [t0.eval_setBit_of_notQueries h0, t0.coup_eval_of_noRepeat hr0]
      · simp only [↓reduceIte]
        rw [t1.eval_setBit_of_notQueries h1, t1.coup_eval_of_noRepeat hr1]

/-- For every `NoRepeat` tree `T`, the coupled vector `T.coup x y` has uniform marginal
distribution on `{0, 1}^n`: `𝔼_{x,y}[h(T.coup x y)] = 𝔼_z[h(z)]`. -/
theorem unifExpect2_coup_eq {n : ℕ} :
    ∀ {T : DecTree n}, T.NoRepeat → ∀ h : BoolInput n → ℝ,
      unifExpect2 (fun x y => h (T.coup x y)) = unifExpect h
  | .leaf _, _, h => by
      unfold unifExpect2 DecTree.coup
      exact unifExpect_const _
  | .branch i t0 t1, ⟨h0, h1, hr0, hr1⟩, h => by
      unfold unifExpect2
      rw [unifExpect_cond _ i]
      have hf0 :
          (fun x => unifExpect fun y => h ((DecTree.branch i t0 t1).coup (setBit x i false) y)) =
            fun x => unifExpect fun y => h (setBit (t0.coup x y) i false) := by
        funext x; congr 1; funext y
        simp only [DecTree.coup, setBit_self, Bool.false_eq_true, ↓reduceIte]
        rw [t0.coup_setBit_left_of_notQueries h0]
      have hf1 :
          (fun x => unifExpect fun y => h ((DecTree.branch i t0 t1).coup (setBit x i true) y)) =
            fun x => unifExpect fun y => h (setBit (t1.coup x y) i true) := by
        funext x; congr 1; funext y
        simp only [DecTree.coup, setBit_self, ↓reduceIte]
        rw [t1.coup_setBit_left_of_notQueries h1]
      rw [hf0, hf1]
      have ih0 := unifExpect2_coup_eq hr0 (fun z => h (setBit z i false))
      have ih1 := unifExpect2_coup_eq hr1 (fun z => h (setBit z i true))
      unfold unifExpect2 at ih0 ih1
      rw [ih0, ih1, ← unifExpect_cond h i]

/-- Reveal probability of a `NoRepeat` branch: `δ_i = 1`, and for `j ≠ i`,
`δ_j = (δ_j(t0) + δ_j(t1)) / 2`. -/
theorem DecTree.revealProb_branch_self {n : ℕ} (i : Fin n) (t0 t1 : DecTree n) :
    (DecTree.branch i t0 t1).revealProb i = 1 := by
  unfold DecTree.revealProb
  have h : (fun x => if (DecTree.branch i t0 t1).queriesOn x i = true then (1 : ℝ) else 0) =
      fun _ => (1 : ℝ) := by
    funext x; simp [DecTree.queriesOn]
  rw [h, unifExpect_const]

/-- Reveal probability of coordinate `j ≠ i` in a `NoRepeat` branch `branch i t0 t1`. -/
theorem DecTree.revealProb_branch_other {n : ℕ} {i j : Fin n} (hji : j ≠ i)
    {t0 t1 : DecTree n} (h0 : t0.NotQueries i) (h1 : t1.NotQueries i) :
    (DecTree.branch i t0 t1).revealProb j = (t0.revealProb j + t1.revealProb j) / 2 := by
  unfold DecTree.revealProb
  rw [unifExpect_cond _ i]
  have hf0 :
      (fun x => if (DecTree.branch i t0 t1).queriesOn (setBit x i false) j = true
        then (1 : ℝ) else 0) =
        fun x => if t0.queriesOn x j = true then (1 : ℝ) else 0 := by
    funext x
    simp only [DecTree.queriesOn, beq_eq_false_iff_ne.mpr hji.symm, Bool.false_or, setBit_self,
      Bool.false_eq_true, ↓reduceIte, t0.queriesOn_setBit_of_notQueries h0]
  have hf1 :
      (fun x => if (DecTree.branch i t0 t1).queriesOn (setBit x i true) j = true
        then (1 : ℝ) else 0) =
        fun x => if t1.queriesOn x j = true then (1 : ℝ) else 0 := by
    funext x
    simp only [DecTree.queriesOn, beq_eq_false_iff_ne.mpr hji.symm, Bool.false_or, setBit_self,
      ↓reduceIte, t1.queriesOn_setBit_of_notQueries h1]
  rw [hf0, hf1]

/-- Reveal probability of an unqueried coordinate is zero. -/
theorem DecTree.revealProb_eq_zero_of_notQueries {n : ℕ} {i : Fin n} {T : DecTree n}
    (hT : T.NotQueries i) : T.revealProb i = 0 := by
  unfold DecTree.revealProb
  have h : (fun x => if T.queriesOn x i = true then (1 : ℝ) else 0) = fun _ => 0 := by
    funext x; simp [T.queriesOn_eq_false_of_notQueries hT]
  rw [h, unifExpect_const]

/-- **OSSS Coupling Bound (Core Induction):**
For every `NoRepeat` tree `T` and EVERY Boolean function `f : BoolInput n → Bool`,
`Pr_{x,y}[f(T.coup x y) ≠ f(y)] ≤ (1 / 2) * ∑ j, δ_j(T) · Inf_j(f)`. -/
theorem osss_coupling_bound {n : ℕ} :
    ∀ {T : DecTree n}, T.NoRepeat → ∀ f : BoolInput n → Bool,
      unifExpect2 (fun x y => if f (T.coup x y) ≠ f y then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) * ∑ j : Fin n, T.revealProb j * coordInf f j
  | .leaf b, _, f => by
      have hlhs :
          unifExpect2 (fun x y => if f ((DecTree.leaf b).coup x y) ≠ f y then (1 : ℝ) else 0) =
            0 := by
        unfold unifExpect2 DecTree.coup
        simp
      rw [hlhs]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
      exact mul_nonneg (unifExpect_nonneg fun _ => by split_ifs <;> norm_num) (coordInf_nonneg f j)
  | .branch i t0 t1, ⟨h0, h1, hr0, hr1⟩, f => by
      have ih0 := osss_coupling_bound hr0 f
      have ih1 := osss_coupling_bound hr1 f
      let mid : BoolInput n → BoolInput n → BoolInput n :=
        fun x y => if x i then t1.coup x y else t0.coup x y
      have htri :
          unifExpect2 (fun x y =>
            if f ((DecTree.branch i t0 t1).coup x y) ≠ f y then (1 : ℝ) else 0) ≤
            unifExpect2 (fun x y => if f (mid x y) ≠ f y then (1 : ℝ) else 0) +
            unifExpect2 (fun x y =>
              if f (setBit (mid x y) i (x i)) ≠ f (mid x y) then (1 : ℝ) else 0) := by
        unfold unifExpect2
        rw [← unifExpect_add]
        refine unifExpect_mono fun x => ?_
        rw [← unifExpect_add]
        refine unifExpect_mono fun y => ?_
        dsimp only [DecTree.coup, mid]
        rcases Bool.eq_false_or_eq_true
            (f (setBit (if x i = true then t1.coup x y else t0.coup x y) i (x i))) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true
            (f (if x i = true then t1.coup x y else t0.coup x y)) with hb | hb <;>
          rcases Bool.eq_false_or_eq_true (f y) with hc | hc <;>
          simp [ha, hb, hc]
      have htermA :
          unifExpect2 (fun x y => if f (mid x y) ≠ f y then (1 : ℝ) else 0) =
            (unifExpect2 (fun x y => if f (t0.coup x y) ≠ f y then (1 : ℝ) else 0) +
             unifExpect2 (fun x y => if f (t1.coup x y) ≠ f y then (1 : ℝ) else 0)) / 2 := by
        unfold unifExpect2
        rw [unifExpect_cond _ i]
        congr 1; congr 1
        · congr 1; funext x; congr 1; funext y
          simp only [mid, setBit_self, Bool.false_eq_true, ↓reduceIte,
            t0.coup_setBit_left_of_notQueries h0]
        · congr 1; funext x; congr 1; funext y
          simp only [mid, setBit_self, ↓reduceIte, t1.coup_setBit_left_of_notQueries h1]
      have htermB :
          unifExpect2 (fun x y =>
            if f (setBit (mid x y) i (x i)) ≠ f (mid x y) then (1 : ℝ) else 0) =
            (1 / 2 : ℝ) * coordInf f i := by
        unfold unifExpect2
        rw [unifExpect_cond _ i]
        have hf0 :
            (fun x => unifExpect fun y =>
              if f (setBit (mid (setBit x i false) y) i (setBit x i false i)) ≠
                f (mid (setBit x i false) y) then (1 : ℝ) else 0) =
              fun x => unifExpect fun y =>
                if f (setBit (t0.coup x y) i false) ≠ f (t0.coup x y) then (1 : ℝ) else 0 := by
          funext x; congr 1; funext y
          simp only [mid, setBit_self, Bool.false_eq_true, ↓reduceIte,
            t0.coup_setBit_left_of_notQueries h0]
        have hf1 :
            (fun x => unifExpect fun y =>
              if f (setBit (mid (setBit x i true) y) i (setBit x i true i)) ≠
                f (mid (setBit x i true) y) then (1 : ℝ) else 0) =
              fun x => unifExpect fun y =>
                if f (setBit (t1.coup x y) i true) ≠ f (t1.coup x y) then (1 : ℝ) else 0 := by
          funext x; congr 1; funext y
          simp only [mid, setBit_self, ↓reduceIte, t1.coup_setBit_left_of_notQueries h1]
        rw [hf0, hf1]
        have hm0 := unifExpect2_coup_eq hr0 (fun z => if f (setBit z i false) ≠ f z then (1 : ℝ) else 0)
        have hm1 := unifExpect2_coup_eq hr1 (fun z => if f (setBit z i true) ≠ f z then (1 : ℝ) else 0)
        unfold unifExpect2 at hm0 hm1
        rw [hm0, hm1, ← unifExpect_add]
        have hsum_ind :
            (fun z : BoolInput n =>
              (if f (setBit z i false) ≠ f z then (1 : ℝ) else 0) +
              (if f (setBit z i true) ≠ f z then (1 : ℝ) else 0)) =
              fun z => if f z ≠ f (flipBit z i) then (1 : ℝ) else 0 := by
          funext z
          cases hzi : z i
          · have hsf : setBit z i false = z := by rw [← hzi, setBit_same]
            have hst : setBit z i true = flipBit z i := by
              funext k; by_cases hk : k = i
              · subst hk; simp [setBit, flipBit, hzi]
              · simp [setBit, flipBit, hk]
            rw [hsf, hst]
            by_cases hne : f z ≠ f (flipBit z i)
            · simp [hne, ne_comm]
            · push Not at hne; simp [hne]
          · have hst : setBit z i true = z := by rw [← hzi, setBit_same]
            have hsf : setBit z i false = flipBit z i := by
              funext k; by_cases hk : k = i
              · subst hk; simp [setBit, flipBit, hzi]
              · simp [setBit, flipBit, hk]
            rw [hsf, hst]
            by_cases hne : f z ≠ f (flipBit z i)
            · simp [hne, ne_comm]
            · push Not at hne; simp [hne]
        rw [hsum_ind]
        unfold coordInf; ring
      have hsum_rhs :
          (1 / 2 : ℝ) * ∑ j : Fin n, (DecTree.branch i t0 t1).revealProb j * coordInf f j =
            (1 / 2 : ℝ) * coordInf f i +
              ((1 / 2 : ℝ) * ∑ j : Fin n, t0.revealProb j * coordInf f j +
               (1 / 2 : ℝ) * ∑ j : Fin n, t1.revealProb j * coordInf f j) / 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), DecTree.revealProb_branch_self, one_mul]
        rw [← Finset.add_sum_erase Finset.univ (fun j => t0.revealProb j * coordInf f j)
          (Finset.mem_univ i), t0.revealProb_eq_zero_of_notQueries h0, zero_mul, zero_add]
        rw [← Finset.add_sum_erase Finset.univ (fun j => t1.revealProb j * coordInf f j)
          (Finset.mem_univ i), t1.revealProb_eq_zero_of_notQueries h1, zero_mul, zero_add]
        have herase :
            ∑ j ∈ Finset.univ.erase i, (DecTree.branch i t0 t1).revealProb j * coordInf f j =
              (∑ j ∈ Finset.univ.erase i, t0.revealProb j * coordInf f j +
               ∑ j ∈ Finset.univ.erase i, t1.revealProb j * coordInf f j) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [DecTree.revealProb_branch_other (Finset.ne_of_mem_erase hj) h0 h1]
          ring
        rw [herase]; ring
      rw [hsum_rhs]
      linarith

/-- Two-sample disagreement probability equals half the Boolean variance:
`Pr_{x,y}[f(x) ≠ f(y)] = Var(sgnFn f) / 2`. -/
theorem unifExpect2_ne_eq_half_variance {n : ℕ} (f : BoolInput n → Bool) :
    unifExpect2 (fun x y => if f x ≠ f y then (1 : ℝ) else 0) = variance (sgnFn f) / 2 := by
  rw [variance_sgnFn_eq]
  unfold unifExpect2
  have hinner : ∀ x : BoolInput n,
      unifExpect (fun y => if f x ≠ f y then (1 : ℝ) else 0) =
        if f x then 1 - acceptProb f else acceptProb f := by
    intro x
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold acceptProb; congr 1; funext y
      cases fy : f y <;> simp
    · simp only [↓reduceIte]
      have hcomp :
          (fun y => if true ≠ f y then (1 : ℝ) else 0) =
            fun y => (1 : ℝ) - (if f y then (1 : ℝ) else 0) := by
        funext y; cases f y <;> norm_num
      rw [hcomp, unifExpect_sub, unifExpect_const]; rfl
  simp_rw [hinner]
  have houter :
      (fun x : BoolInput n => if f x then 1 - acceptProb f else acceptProb f) =
        fun x => acceptProb f + (1 - 2 * acceptProb f) * (if f x then (1 : ℝ) else 0) := by
    funext x
    cases f x
    · simp
    · simp; ring
  rw [houter, unifExpect_add, unifExpect_const, unifExpect_const_mul]
  change acceptProb f + (1 - 2 * acceptProb f) * acceptProb f =
    4 * acceptProb f * (1 - acceptProb f) / 2
  ring

/-- **Full OSSS Inequality (O'Donnell–Saks–Schramm–Servedio, FOCS 2005):**
For EVERY finite Boolean decision tree `T` (monotone or non-monotone, even with repeated queries),
`Var(sgnFn T.eval) ≤ ∑_j δ_j(T) · Inf_j(T.eval)`. -/
theorem osss_inequality {n : ℕ} (T : DecTree n) :
    variance (sgnFn T.eval) ≤ ∑ j : Fin n, T.revealProb j * coordInf T.eval j := by
  let S := T.simplify
  have heq : S.eval = T.eval := funext T.simplify_eval
  have hSrep : S.NoRepeat := T.simplify_noRepeat
  have hcoup := osss_coupling_bound hSrep S.eval
  have hlhs :
      unifExpect2 (fun x y => if S.eval (S.coup x y) ≠ S.eval y then (1 : ℝ) else 0) =
        variance (sgnFn S.eval) / 2 := by
    rw [← unifExpect2_ne_eq_half_variance S.eval]
    unfold unifExpect2
    congr 1; funext x; congr 1; funext y
    simp only [S.coup_eval_of_noRepeat hSrep]
  rw [hlhs] at hcoup
  have hS_bound : variance (sgnFn S.eval) ≤ ∑ j : Fin n, S.revealProb j * coordInf S.eval j := by
    linarith
  rw [heq] at hS_bound
  refine le_trans hS_bound (Finset.sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_right (T.simplify_revealProb_le j) (coordInf_nonneg T.eval j)

/-- **OSSS High-Influence Variable Theorem (Average-Depth Form):**
For every decision tree `T` on `n > 0` variables, there exists a coordinate `i` such that
`Var(sgnFn T.eval) ≤ avgDepth T · Inf_i(T.eval)`. -/
theorem osss_exists_high_influence_var_avgDepth {n : ℕ} (hn : 0 < n) (T : DecTree n) :
    ∃ i : Fin n, variance (sgnFn T.eval) ≤ T.avgDepth * coordInf T.eval i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (coordInf T.eval) hne
  refine ⟨i, ?_⟩
  calc variance (sgnFn T.eval)
      ≤ ∑ j : Fin n, T.revealProb j * coordInf T.eval j := osss_inequality T
    _ ≤ ∑ j : Fin n, T.revealProb j * coordInf T.eval i := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hr_nn : 0 ≤ T.revealProb j := unifExpect_nonneg fun _ => by split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) hr_nn
    _ = (∑ j : Fin n, T.revealProb j) * coordInf T.eval i := by rw [← Finset.sum_mul]
    _ ≤ T.avgDepth * coordInf T.eval i :=
        mul_le_mul_of_nonneg_right (sum_revealProb_le_avgDepth T) (coordInf_nonneg T.eval i)

/-- **OS07 / OSSS High-Influence Variable Theorem (`log₂ s` Form):**
Every decision tree `T` of leaf size `s ≥ 2` on `n > 0` variables has a coordinate `i` with
`Inf_i(T.eval) ≥ Var(sgnFn T.eval) / log₂ s`. -/
theorem os07_exists_high_influence_var {n : ℕ} (hn : 0 < n) (T : DecTree n)
    (hs : 2 ≤ T.leafSize) :
    ∃ i : Fin n,
      variance (sgnFn T.eval) / Real.logb 2 (T.leafSize : ℝ) ≤ coordInf T.eval i := by
  let S := T.simplify
  have heq : S.eval = T.eval := funext T.simplify_eval
  obtain ⟨i, hi⟩ := osss_exists_high_influence_var_avgDepth hn S
  rw [heq] at hi
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (T.leafSize : ℝ) := by
    have h2 : (2 : ℝ) ≤ (T.leafSize : ℝ) := by exact_mod_cast hs
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) h2
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hlog_pos : 0 < Real.logb 2 (T.leafSize : ℝ) := by linarith
  refine ⟨i, ?_⟩
  rw [div_le_iff₀ hlog_pos]
  calc variance (sgnFn T.eval)
      ≤ S.avgDepth * coordInf T.eval i := hi
    _ ≤ Real.logb 2 (T.leafSize : ℝ) * coordInf T.eval i :=
        mul_le_mul_of_nonneg_right (dt_avgDepth_simplify_le_log2_leafSize T)
          (coordInf_nonneg T.eval i)
    _ = coordInf T.eval i * Real.logb 2 (T.leafSize : ℝ) := by ring

/-- **OS07 Monotone Degree-1 Fourier Variable Discovery:**
Every monotone decision tree `T` of leaf size `s ≥ 2` on `n > 0` variables has a coordinate `i`
whose degree-1 Fourier coefficient satisfies `f̂({i}) ≥ Var(sgnFn T.eval) / log₂ s`. -/
theorem os07_monotone_exists_large_deg1_fourier {n : ℕ} (hn : 0 < n) (T : DecTree n)
    (hmono : IsMonotone T.eval) (hs : 2 ≤ T.leafSize) :
    ∃ i : Fin n,
      variance (sgnFn T.eval) / Real.logb 2 (T.leafSize : ℝ) ≤
        fourierCoeff (sgnFn T.eval) {i} := by
  obtain ⟨i, hi⟩ := os07_exists_high_influence_var hn T hs
  exact ⟨i, by rwa [← coordInf_eq_fourier_singleton_of_monotone hmono i]⟩

/-- **Exact Monotone Split Variance Drop:**
Splitting a monotone Boolean function `f` on coordinate `i` decreases conditional variance by
exactly `(Inf_i(f))² = (f̂({i}))²`. -/
theorem monotone_split_variance_drop {n : ℕ} {f : BoolInput n → Bool}
    (hf : IsMonotone f) (i : Fin n) :
    variance (sgnFn f) -
      (variance (sgnFn (restrictFn f i false)) + variance (sgnFn (restrictFn f i true))) / 2 =
        (coordInf f i) ^ 2 := by
  rw [variance_cond_decomp f i, coordInf_cond_self_of_monotone hf i]
  ring

end PNP.OS07MonotoneDT
