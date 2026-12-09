/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RobustSunflowerEncodingLemma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper-Lifting Stochastic Comparison & Robust Clique Sunflower Bounds (Błasiok–Meierhöfer 2025)

This module formalizes the stochastic-process comparison principle and robust clique-sunflower
reduction of Jarosław Błasiok and Linus Meierhöfer (*CCC 2025*, LIPIcs Vol. 339, Art. 4,
pp. 4:1–4:20, `doi:10.4230/LIPIcs.CCC.2025.4`), bridging directly to the live ALWZ / Rao spread
lemma (`PNP.RobustSunflowerEncodingLemma.alwz_rao_spread_lemma`):

1. **Finite Product Expectations & Bernoulli Marginal Infrastructure (Section 1):**
   - Defines general finite product probability weights `prodWeight` and expectations `prodExpect`
     over arbitrary finite alphabets `(Ω, μ)`, proving coordinate-permutation invariance
     (`prodExpect_comp_equiv`) and Fubini coordinate splitting (`prodExpect_sum_equiv`).
   - Proves exact equality between `bernoulliProb (p ^ ℓ)` on vertex subsets and `bernoulliProb p`
     of all-one rows in an `n × ℓ` Bernoulli matrix (`bernoulliProb_allTrue_rows`), and constructs
     the `σ`-ordered lower-triangular matrix-to-graph projection `graphOfMatrix` whose pushforward
     under i.i.d. `Bernoulli(p)` matrix entries equals `erProb n p` (`bernoulliProb_graphOfMatrix`).

2. **Proper Liftings & Talagrand-Style Comparison Principle (Section 2):**
   - Defines `IsProperLifting n k ℓ φ` (Definition 26) and the canonical standard lifting
     `stdLifting n ℓ S = S × [ℓ]`.
   - Proves **Claim 29** (`bm25_claim29_single_row_comparison`) with a complete three-way case
     split (all-empty, all-nonempty, and mixed) eliminating the undefined-`b₀` gap in the
     all-nonempty case, together with a concrete rational strict-inequality witness (`13/4 > 3`).
   - Proves **Lemma 27** (`bm25_lemma27_proper_lifting_comparison`) by hybrid induction along
     `hybridLifting n ℓ φ t` from `t = 0` (`φ`) to `t = n` (`S × [ℓ]`), fixing the endpoint order
     and row-index alignment across every step `t → t + 1`.

3. **Robust Clique Sunflowers, `RCB ≤ RB` Reduction, and ALWZ Bridge (Section 3):**
   - Defines `familyCore`, `IsRobustSunflowerWithCore` (Definition 7), `IsRobustCliqueSunflowerWithCore`
     (Definition 6), and extremal threshold numbers `RB ℓ p ε` and `RCB ℓ p ε` (Definition 8) for
     non-trivial (`≥ 2`-set) uniform families, together with exact monotonicity in `p` and `ε` and
     the non-triviality floors `2 ≤ RB ℓ p ε` and `2 ≤ RCB ℓ p ε`.
   - Proves **Lemma 28** (`bm25_lemma28_robust_sunflower_to_clique`) for every core size `|C| ≤ ℓ`
     (handling `k = ℓ - |C| = 0` deterministically without dividing by zero, and handling empty and
     singleton cores `|C| ≤ 1` uniformly via `K_C = ∅`).
   - Proves **Theorem 11** (`bm25_thm11_alwz_rb_upper_bound`) directly from `alwz_rao_spread_lemma`
     and `spread_reduction_core_width`, **Theorem 12** (`bm25_thm12_rcb_le_rb`:
     `RCB ℓ p ε ≤ RB ℓ (p ^ ℓ) (ε / ℓ ^ 2)`), **Corollary 13** (`bm25_cor13_rcb_upper_bound`:
     `(RCB ℓ p ε : ℝ) ≤ (1048576 * (Real.log ((ℓ + 1) / ε) + 1) / p ^ ℓ) ^ ℓ`), and **Lemma 10**
     (`bm25_lemma10_sunflower_robust_clique`).

## References

- Jarosław Błasiok and Linus Meierhöfer (2025), *"Hardness of Clique Approximation for Monotone
  Circuits"*, *40th Computational Complexity Conference (CCC 2025)*, LIPIcs Vol. 339, Art. 4,
  pp. 4:1–4:20, `doi:10.4230/LIPIcs.CCC.2025.4`.
- Anup Rao (2020), *"Coding for Sunflowers"*, *Discrete Analysis*, `doi:10.19086/da.11887`.
- Michel Talagrand (1993), *"Regularity of Infinitely Divisible Processes"*, *The Annals of
  Probability* 21(1):362–432, `doi:10.1214/aop/1176989409`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BM25ProperLiftingComparisonCore

open scoped BigOperators
open PNP.RossmanThresholdGraphPatternCore
open PNP.ALWZSpreadDistributionCore
open PNP.RobustSunflowerEncodingLemma
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Finite Product Expectations & Bernoulli Marginal Infrastructure -/

/-- Product probability weight of an assignment `x : ι → Ω` under coordinate law `μ : Ω → ℝ`. -/
def prodWeight {ι Ω : Type*} [Fintype ι] (μ : Ω → ℝ) (x : ι → Ω) : ℝ :=
  ∏ i : ι, μ (x i)

/-- Product expectation of `X : (ι → Ω) → ℝ` under coordinate law `μ : Ω → ℝ`. -/
def prodExpect {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (μ : Ω → ℝ)
    (X : (ι → Ω) → ℝ) : ℝ :=
  ∑ x : ι → Ω, prodWeight μ x * X x

/-- Nonnegativity of `prodWeight μ` when `μ` is nonnegative. -/
theorem prodWeight_nonneg {ι Ω : Type*} [Fintype ι] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (x : ι → Ω) : 0 ≤ prodWeight μ x :=
  Finset.prod_nonneg fun i _ => hμ0 (x i)

/-- Product weights sum to `1` when coordinate weights `μ` sum to `1`. -/
theorem sum_prodWeight {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ1 : ∑ ω : Ω, μ ω = 1) :
    ∑ x : ι → Ω, prodWeight μ x = 1 := by
  classical
  have h := (Fintype.prod_sum (fun (_ : ι) (ω : Ω) => μ ω)).symm
  simpa [prodWeight, hμ1] using h

/-- Pointwise monotonicity of `prodExpect μ`. -/
theorem prodExpect_mono {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) {X Y : (ι → Ω) → ℝ} (hXY : ∀ x, X x ≤ Y x) :
    prodExpect μ X ≤ prodExpect μ Y :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hXY x) (prodWeight_nonneg hμ0 x)

/-- Coordinate-reindexing invariance of `prodExpect μ` under any equivalence `e : ι ≃ ι'`. -/
theorem prodExpect_comp_equiv {ι ι' Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype Ω]
    (e : ι ≃ ι') (μ : Ω → ℝ) (X : (ι' → Ω) → ℝ) :
    prodExpect μ (fun x : ι → Ω => X (fun j => x (e.symm j))) = prodExpect μ X := by
  let φ : (ι → Ω) ≃ (ι' → Ω) := Equiv.arrowCongr e (Equiv.refl Ω)
  unfold prodExpect
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hφ : φ x = fun j => x (e.symm j) := rfl
  have hw : prodWeight μ (φ x) = prodWeight μ x := by
    unfold prodWeight
    rw [hφ, Equiv.prod_comp e.symm (fun i => μ (x i))]
  rw [hw, hφ]

/-- Fubini decomposition of `prodExpect μ` along a coordinate split `e : ι ≃ ι₁ ⊕ ι₂`. -/
theorem prodExpect_sum_equiv {ι ι₁ ι₂ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Ω] (e : ι ≃ ι₁ ⊕ ι₂) (μ : Ω → ℝ) (X : (ι → Ω) → ℝ) :
    prodExpect μ X =
      ∑ x₁ : ι₁ → Ω, prodWeight μ x₁ *
        prodExpect μ (fun x₂ : ι₂ → Ω => X (fun i => Sum.elim x₁ x₂ (e i))) := by
  let φ : ((ι₁ → Ω) × (ι₂ → Ω)) ≃ (ι → Ω) :=
    (Equiv.sumArrowEquivProdArrow ι₁ ι₂ Ω).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl Ω))
  unfold prodExpect
  rw [← Equiv.sum_comp φ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  have hφ : φ (x₁, x₂) = fun i => Sum.elim x₁ x₂ (e i) := by
    funext i
    simp [φ, Equiv.sumArrowEquivProdArrow]
  have hw : prodWeight μ (φ (x₁, x₂)) = prodWeight μ x₁ * prodWeight μ x₂ := by
    unfold prodWeight
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i₁ _ => ?_; simp [hφ]
    · refine Finset.prod_congr rfl fun i₂ _ => ?_; simp [hφ]
  rw [hφ, ← hφ, hw, mul_assoc, hφ]

/-- Coordinate law on `Bool` for a Bernoulli(`p`) variable. -/
def bernLaw (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- `bernLaw p` is nonnegative for `0 ≤ p ≤ 1`. -/
theorem bernLaw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bernLaw p b := by
  cases b <;> simp [bernLaw, hp0, sub_nonneg.mpr hp1]

/-- `bernLaw p` sums to `1` over `Bool`. -/
theorem sum_bernLaw (p : ℝ) : ∑ b : Bool, bernLaw p b = 1 := by
  simp [bernLaw]

/-- `prodWeight (bernLaw p)` coincides identically with `bernoulliWeight p`. -/
theorem prodWeight_bernLaw {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) :
    prodWeight (bernLaw p) x = bernoulliWeight p x := rfl

/-- `prodExpect (bernLaw p)` coincides identically with `bernoulliExpect p`. -/
theorem prodExpect_bernLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (X : (ι → Bool) → ℝ) :
    prodExpect (bernLaw p) X = bernoulliExpect p X := rfl

/-- Marginalization of `prodExpect μ` when `X` depends only on the left summand of `ι ≃ ι₁ ⊕ ι₂`. -/
theorem prodExpect_proj_left {ι ι₁ ι₂ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Ω] (e : ι ≃ ι₁ ⊕ ι₂) {μ : Ω → ℝ} (hμ1 : ∑ ω : Ω, μ ω = 1)
    (X : (ι₁ → Ω) → ℝ) :
    prodExpect μ (fun x : ι → Ω => X (fun i₁ => x (e.symm (Sum.inl i₁)))) = prodExpect μ X := by
  rw [prodExpect_sum_equiv e μ]
  unfold prodExpect
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  have hconst : ∀ x₂ : ι₂ → Ω,
      X (fun i₁ => Sum.elim x₁ x₂ (e (e.symm (Sum.inl i₁)))) = X x₁ := by
    intro x₂; simp
  simp_rw [hconst, ← Finset.sum_mul, sum_prodWeight hμ1, one_mul]

/-- Marginalization of `bernoulliProb p` when an event depends only on the left summand of
`ι ≃ ι₁ ⊕ ι₂`. -/
theorem bernoulliProb_proj_left {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι ≃ ι₁ ⊕ ι₂) (p : ℝ) (E : (ι₁ → Bool) → Prop) :
    bernoulliProb p (fun x : ι → Bool => E (fun i₁ => x (e.symm (Sum.inl i₁)))) =
      bernoulliProb p E := by
  classical
  have h1 : bernoulliProb p (fun x : ι → Bool => E (fun i₁ => x (e.symm (Sum.inl i₁)))) =
      prodExpect (bernLaw p) (fun x : ι → Bool =>
        if E (fun i₁ => x (e.symm (Sum.inl i₁))) then (1 : ℝ) else 0) := by
    unfold bernoulliProb prodExpect
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : E (fun i₁ => x (e.symm (Sum.inl i₁))) <;> simp [h, prodWeight_bernLaw]
  have h2 : bernoulliProb p E =
      prodExpect (bernLaw p) (fun x₁ : ι₁ → Bool => if E x₁ then (1 : ℝ) else 0) := by
    unfold bernoulliProb prodExpect
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases h : E x₁ <;> simp [h, prodWeight_bernLaw]
  rw [h1, h2]
  exact prodExpect_proj_left e (sum_bernLaw p) (fun x₁ => if E x₁ then (1 : ℝ) else 0)

/-- Row-wise all-one indicator of an `n × ℓ` Boolean matrix `A`. -/
def allTrueRow {n ℓ : Nat} (A : Fin n × Fin ℓ → Bool) : Fin n → Bool :=
  fun i => decide (∀ j : Fin ℓ, A (i, j) = true)

/-- Exact pushforward identity: the row-wise all-one vector `allTrueRow A` of an i.i.d.
`Bernoulli(p)` matrix `A : Fin n × Fin ℓ → Bool` has distribution `Bernoulli(p ^ ℓ)` on `Fin n`. -/
theorem bernoulliProb_allTrue_rows {n ℓ : Nat} (p : ℝ) (E : (Fin n → Bool) → Prop) :
    bernoulliProb p (fun A : Fin n × Fin ℓ → Bool => E (allTrueRow A)) =
      bernoulliProb (p ^ ℓ) E := by
  classical
  let curry : (Fin n × Fin ℓ → Bool) ≃ (Fin n → (Fin ℓ → Bool)) := Equiv.curry (Fin n) (Fin ℓ) Bool
  let rowAll (r : Fin ℓ → Bool) : Bool := decide (∀ j : Fin ℓ, r j = true)
  have hrow_true :
      ∑ r ∈ (Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = true),
        bernoulliWeight p r = p ^ ℓ := by
    have hfilt : (Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = true) =
        {fun _ : Fin ℓ => true} := by
      ext r
      simp [rowAll, funext_iff]
    rw [hfilt, Finset.sum_singleton]
    simp [bernoulliWeight]
  have hrow_false :
      ∑ r ∈ (Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = false),
        bernoulliWeight p r = 1 - p ^ ℓ := by
    have hpart :
        (∑ r ∈ (Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = true),
            bernoulliWeight p r) +
        (∑ r ∈ (Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = false),
            bernoulliWeight p r) = ∑ r : Fin ℓ → Bool, bernoulliWeight p r := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = true))
          ((Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = false)) := by
        rw [Finset.disjoint_filter]
        intro r _ h1 h2; rw [h1] at h2; cases h2
      rw [← Finset.sum_union hdisj]
      congr 1
      ext r
      cases h : rowAll r <;> simp [h]
    rw [hrow_true, sum_bernoulliWeight] at hpart
    linarith
  have hrow_law : ∀ b : Bool,
      (∑ r ∈ (Finset.univ : Finset (Fin ℓ → Bool)).filter (fun r => rowAll r = b),
        bernoulliWeight p r) = if b then p ^ ℓ else 1 - p ^ ℓ := by
    intro b; cases b
    · simpa using hrow_false
    · simpa using hrow_true
  unfold bernoulliProb
  rw [← Equiv.sum_comp curry.symm]
  have hcurry_w : ∀ f : Fin n → (Fin ℓ → Bool),
      bernoulliWeight p (curry.symm f) = ∏ i : Fin n, bernoulliWeight p (f i) := by
    intro f
    unfold bernoulliWeight
    rw [Fintype.prod_prod_type]
    rfl
  have hcurry_row : ∀ f : Fin n → (Fin ℓ → Bool),
      allTrueRow (curry.symm f) = fun i => rowAll (f i) := by
    intro f; funext i; rfl
  simp_rw [hcurry_w, hcurry_row]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n → Bool)))
    (g := fun f : Fin n → (Fin ℓ → Bool) => fun i => rowAll (f i))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : E w
  · simp only [hw, ↓reduceIte]
    have hcongr :
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → (Fin ℓ → Bool) =>
            (fun i => rowAll (f i)) = w),
          if E (fun i => rowAll (f i)) then ∏ i : Fin n, bernoulliWeight p (f i) else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → (Fin ℓ → Bool) =>
            (fun i => rowAll (f i)) = w),
          ∏ i : Fin n, bernoulliWeight p (f i) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      have heq := (Finset.mem_filter.mp hf).2
      simp [heq, hw]
    rw [hcongr]
    let fib (i : Fin n) : Finset (Fin ℓ → Bool) :=
      Finset.univ.filter (fun r => rowAll r = w i)
    have hfib_eq :
        (Finset.univ.filter (fun f : Fin n → (Fin ℓ → Bool) => (fun i => rowAll (f i)) = w)) =
        Fintype.piFinset fib := by
      ext f
      simp [fib, Fintype.mem_piFinset, funext_iff]
    rw [hfib_eq, ← Finset.prod_univ_sum (t := fib) (f := fun _ r => bernoulliWeight p r)]
    unfold bernoulliWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hrow_law (w i)
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun f hf => ?_
    have heq := (Finset.mem_filter.mp hf).2
    simp [heq, hw]

/-- `σ`-ordered lower-triangular projection mapping an `n × n` Boolean matrix `A` to an undirected
graph on `Fin n`: for each edge `{u, v}`, reads entry `(hi, lo)` where `σ lo < σ hi`. -/
def graphOfMatrix {n : Nat} (σ : Equiv.Perm (Fin n)) (A : Fin n × Fin n → Bool) : UGraph n :=
  fun e =>
    if σ e.val.1 < σ e.val.2 then A (e.val.2, e.val.1) else A (e.val.1, e.val.2)

/-- The canonical injection from `UndirEdge n` into `σ`-strictly-lower-triangular pairs
`(hi, lo) : Fin n × Fin n` with `σ lo < σ hi`. -/
def lowerTriPair {n : Nat} (σ : Equiv.Perm (Fin n)) (e : UndirEdge n) : Fin n × Fin n :=
  if σ e.val.1 < σ e.val.2 then (e.val.2, e.val.1) else (e.val.1, e.val.2)

/-- Every `lowerTriPair σ e` satisfies `σ p.2 < σ p.1`. -/
theorem lowerTriPair_lt {n : Nat} (σ : Equiv.Perm (Fin n)) (e : UndirEdge n) :
    σ (lowerTriPair σ e).2 < σ (lowerTriPair σ e).1 := by
  unfold lowerTriPair
  by_cases h : σ e.val.1 < σ e.val.2
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hne : σ e.val.1 ≠ σ e.val.2 := σ.injective.ne (ne_of_lt e.property)
    exact lt_of_le_of_ne (le_of_not_gt h) hne.symm

/-- `lowerTriPair σ` is injective on `UndirEdge n`. -/
theorem lowerTriPair_injective {n : Nat} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (lowerTriPair σ) := by
  intro e₁ e₂ heq
  have hrec : ∀ e : UndirEdge n,
      mkUndirEdge (lowerTriPair σ e).1 (lowerTriPair σ e).2
        (fun h => ne_of_lt (lowerTriPair_lt σ e) (congrArg σ h.symm)) = e := by
    intro e
    unfold lowerTriPair
    by_cases h : σ e.val.1 < σ e.val.2
    · simp only [h, ↓reduceIte]
      rw [mkUndirEdge_symm, mkUndirEdge_endpoints]
    · simp only [h, ↓reduceIte, mkUndirEdge_endpoints]
  have h1 := hrec e₁
  have h2 := hrec e₂
  rw [← h1, ← h2]
  congr 1
  · exact congrArg Prod.fst heq
  · exact congrArg Prod.snd heq

/-- Coordinate-split equivalence decomposing `Fin n × Fin n` into `UndirEdge n` (mapped via
`lowerTriPair σ`) and the complementary upper-triangular-and-diagonal pairs. -/
noncomputable def matrixSplitEquiv {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (Fin n × Fin n) ≃ UndirEdge n ⊕ { p : Fin n × Fin n // σ p.1 ≤ σ p.2 } := by
  classical
  refine
    { toFun := fun p =>
        if h : σ p.2 < σ p.1 then
          Sum.inl (mkUndirEdge p.1 p.2 (fun heq => ne_of_lt h (congrArg σ heq.symm)))
        else
          Sum.inr ⟨p, le_of_not_gt h⟩
      invFun := Sum.elim (lowerTriPair σ) Subtype.val
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    by_cases h : σ p.2 < σ p.1
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      have hne : p.1 ≠ p.2 := fun heq => ne_of_lt h (congrArg σ heq.symm)
      unfold lowerTriPair mkUndirEdge
      by_cases hlt : p.1 < p.2
      · have hng : ¬ σ p.1 < σ p.2 := not_lt.mpr (le_of_lt h)
        simp [hlt, hng]
      · simp [hlt, h]
    · simp [h]
  · intro s
    cases s with
    | inl e =>
        have hlt := lowerTriPair_lt σ e
        simp only [Sum.elim_inl, hlt, ↓reduceDIte]
        congr 1
        unfold lowerTriPair
        by_cases h : σ e.val.1 < σ e.val.2
        · simp only [h, ↓reduceIte]
          rw [mkUndirEdge_symm, mkUndirEdge_endpoints]
        · simp only [h, ↓reduceIte, mkUndirEdge_endpoints]
    | inr q =>
        have hng : ¬ σ q.1.2 < σ q.1.1 := not_lt.mpr q.2
        simp [hng]

/-- Exact pushforward identity: the `σ`-lower-triangular graph `graphOfMatrix σ A` of an i.i.d.
`Bernoulli(p)` matrix `A : Fin n × Fin n → Bool` has distribution `erProb n p`. -/
theorem bernoulliProb_graphOfMatrix {n : Nat} (σ : Equiv.Perm (Fin n)) (p : ℝ)
    (E : UGraph n → Prop) :
    bernoulliProb p (fun A : Fin n × Fin n → Bool => E (graphOfMatrix σ A)) = erProb n p E := by
  classical
  have hcomp : (fun A : Fin n × Fin n → Bool => E (graphOfMatrix σ A)) =
      (fun A : Fin n × Fin n → Bool =>
        E (fun e => A ((matrixSplitEquiv σ).symm (Sum.inl e)))) := by
    funext A
    congr 1
    funext e
    simp only [graphOfMatrix, matrixSplitEquiv, lowerTriPair, Equiv.coe_fn_symm_mk, Sum.elim_inl]
    split_ifs <;> rfl
  rw [hcomp]
  exact bernoulliProb_proj_left (matrixSplitEquiv σ) p E

/-! ## Section 2: Proper Liftings & Talagrand-Style Comparison Principle -/

/-- Canonical first-`ℓ` column subset `{0, ..., ℓ - 1} ⊆ Fin n`. -/
def stdCols (n ℓ : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.val < ℓ

/-- Membership in `stdCols n ℓ` equals `j.val < ℓ`. -/
@[simp] theorem mem_stdCols {n ℓ : Nat} (j : Fin n) : j ∈ stdCols n ℓ ↔ j.val < ℓ := by
  simp [stdCols]

/-- When `ℓ ≤ n`, `stdCols n ℓ` has exact cardinality `ℓ`. -/
theorem card_stdCols {n ℓ : Nat} (hℓn : ℓ ≤ n) : (stdCols n ℓ).card = ℓ := by
  have hbij : (stdCols n ℓ).card = (Finset.univ : Finset (Fin ℓ)).card := by
    refine Finset.card_bij (fun j hj => ⟨j.val, (mem_stdCols j).mp hj⟩) ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (fun x : Fin ℓ => x.val) h)
    · intro k _
      exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hℓn⟩, (mem_stdCols _).mpr k.isLt, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Any two subsets `A, B ⊆ Fin n` of equal cardinality are linked by a permutation
`π : Equiv.Perm (Fin n)` with `∀ j, π j ∈ B ↔ j ∈ A`. -/
theorem exists_perm_maps_finset {n : Nat} (A B : Finset (Fin n)) (hcard : A.card = B.card) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, π j ∈ B ↔ j ∈ A := by
  classical
  have hcard_in : Fintype.card { j : Fin n // j ∈ A } = Fintype.card { j : Fin n // j ∈ B } := by
    simp [Fintype.card_coe, hcard]
  have hcard_out : Fintype.card { j : Fin n // j ∉ A } = Fintype.card { j : Fin n // j ∉ B } := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin n => j ∈ A)
    have h2 := Fintype.card_subtype_compl (fun j : Fin n => j ∈ B)
    rw [Fintype.card_coe] at h1 h2
    omega
  let eIn : { j : Fin n // j ∈ A } ≃ { j : Fin n // j ∈ B } := Fintype.equivOfCardEq hcard_in
  let eOut : { j : Fin n // j ∉ A } ≃ { j : Fin n // j ∉ B } := Fintype.equivOfCardEq hcard_out
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨π, fun j => ?_⟩
  by_cases hj : j ∈ A
  · have hstep : π j = (eIn ⟨j, hj⟩).1 := by
      simp [π, hj]
    rw [hstep]
    exact ⟨fun _ => hj, fun _ => (eIn ⟨j, hj⟩).2⟩
  · have hstep : π j = (eOut ⟨j, hj⟩).1 := by
      simp [π, hj]
    rw [hstep]
    exact ⟨fun hB => False.elim ((eOut ⟨j, hj⟩).2 hB), fun hA => False.elim (hj hA)⟩

/-- Supremum of a real-valued function `f` over a nonempty finite set `I`, computed via
`Finset.max'`. -/
noncomputable def finSup {α : Type*} (I : Finset α) (hI : I.Nonempty) (f : α → ℝ) : ℝ :=
  (I.image f).max' (hI.image f)

/-- Every element `i ∈ I` satisfies `f i ≤ finSup I hI f`. -/
theorem le_finSup {α : Type*} (I : Finset α) (hI : I.Nonempty) (f : α → ℝ) {i : α}
    (hi : i ∈ I) : f i ≤ finSup I hI f :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem f hi)

/-- `finSup I hI f ≤ b` whenever every `i ∈ I` satisfies `f i ≤ b`. -/
theorem finSup_le {α : Type*} (I : Finset α) (hI : I.Nonempty) (f : α → ℝ) {b : ℝ}
    (hb : ∀ i ∈ I, f i ≤ b) : finSup I hI f ≤ b := by
  refine Finset.max'_le _ _ _ ?_
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
  exact hb i hi

/-- `finSup` is attained at some element `i ∈ I`. -/
theorem exists_eq_finSup {α : Type*} (I : Finset α) (hI : I.Nonempty) (f : α → ℝ) :
    ∃ i ∈ I, f i = finSup I hI f := by
  have hmem := Finset.max'_mem (I.image f) (hI.image f)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
  exact ⟨i, hi, heq⟩

/-- Pointwise congruence for `finSup`. -/
theorem finSup_congr {α : Type*} (I : Finset α) (hI : I.Nonempty) {f g : α → ℝ}
    (hfg : ∀ i ∈ I, f i = g i) : finSup I hI f = finSup I hI g := by
  apply le_antisymm
  · refine finSup_le I hI f fun i hi => ?_
    rw [hfg i hi]
    exact le_finSup I hI g hi
  · refine finSup_le I hI g fun i hi => ?_
    rw [← hfg i hi]
    exact le_finSup I hI f hi

/-- **BM '25 Claim 29 (Unified Form with 3-Way Empty/Nonempty Split):**
For any finite nonempty index set `I`, offsets `a : α → ℝ`, subsets `S : α → Finset (Fin n)`
with `S i = ∅ ∨ (S i).card = ℓ` (`ℓ ≤ n`), and any finite i.i.d. coordinate distribution
`(Ω, μ, val)`, replacing every nonempty `S i` by the fixed column set `stdCols n ℓ` cannot
increase the expected supremum. Handles all-empty, all-nonempty, and mixed regimes uniformly. -/
theorem bm25_claim29_single_row_comparison {α Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {n ℓ : Nat} (hℓn : ℓ ≤ n) {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (val : Ω → ℝ) (I : Finset α) (hI : I.Nonempty)
    (S : α → Finset (Fin n)) (a : α → ℝ)
    (hS : ∀ i ∈ I, S i = ∅ ∨ (S i).card = ℓ) :
    prodExpect μ (fun A : Fin n → Ω =>
      finSup I hI (fun i =>
        a i + ∑ j ∈ (if S i = ∅ then (∅ : Finset (Fin n)) else stdCols n ℓ), val (A j))) ≤
    prodExpect μ (fun A : Fin n → Ω =>
      finSup I hI (fun i => a i + ∑ j ∈ S i, val (A j))) := by
  classical
  let I₁ : Finset α := I.filter fun i => S i ≠ ∅
  by_cases hI₁ : I₁.Nonempty
  · obtain ⟨i₁, hi₁_mem, hi₁_max⟩ := Finset.exists_max_image I₁ a hI₁
    have hi₁I : i₁ ∈ I := (Finset.mem_filter.mp hi₁_mem).1
    have hi₁_ne : S i₁ ≠ ∅ := (Finset.mem_filter.mp hi₁_mem).2
    have hi₁_card : (S i₁).card = ℓ := (hS i₁ hi₁I).resolve_left hi₁_ne
    have hcard_eq : (stdCols n ℓ).card = (S i₁).card := by
      rw [card_stdCols hℓn, hi₁_card]
    obtain ⟨π, hπ⟩ := exists_perm_maps_finset (stdCols n ℓ) (S i₁) hcard_eq
    have hperm_eq :
        prodExpect μ (fun A : Fin n → Ω =>
          finSup I hI (fun i => a i + ∑ j ∈ S i, val (A j))) =
        prodExpect μ (fun A : Fin n → Ω =>
          finSup I hI (fun i => a i + ∑ j ∈ S i, val (A (π.symm j)))) :=
      (prodExpect_comp_equiv π μ (fun A => finSup I hI (fun i => a i + ∑ j ∈ S i, val (A j)))).symm
    rw [hperm_eq]
    refine prodExpect_mono hμ0 fun A => ?_
    refine finSup_le I hI _ fun i hi => ?_
    by_cases hSi : S i = ∅
    · simp only [hSi, ↓reduceIte, Finset.sum_empty, add_zero]
      have hle := le_finSup I hI (fun i' => a i' + ∑ j ∈ S i', val (A (π.symm j))) hi
      simpa [hSi] using hle
    · simp only [hSi, ↓reduceIte]
      have hi_I₁ : i ∈ I₁ := Finset.mem_filter.mpr ⟨hi, hSi⟩
      have ha_le : a i ≤ a i₁ := hi₁_max i hi_I₁
      have hsum_eq : ∑ j ∈ stdCols n ℓ, val (A j) = ∑ j ∈ S i₁, val (A (π.symm j)) := by
        refine Finset.sum_bij (fun j _ => π j) ?_ ?_ ?_ ?_
        · intro j hj; exact (hπ j).mpr hj
        · intro j₁ _ j₂ _ h; exact π.injective h
        · intro k hk
          refine ⟨π.symm k, (hπ (π.symm k)).mp (by simpa using hk), by simp⟩
        · intro j _; simp
      have hle := le_finSup I hI (fun i' => a i' + ∑ j ∈ S i', val (A (π.symm j))) hi₁I
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hI₁
    refine prodExpect_mono hμ0 fun A => ?_
    refine finSup_le I hI _ fun i hi => ?_
    have hSi : S i = ∅ := by
      by_contra hne
      have : i ∈ I₁ := Finset.mem_filter.mpr ⟨hi, hne⟩
      rw [hI₁] at this
      exact Finset.notMem_empty i this
    have hle := le_finSup I hI (fun i' => a i' + ∑ j ∈ S i', val (A j)) hi
    simpa [hSi] using hle

/-- Direct all-nonempty specialization of Claim 29 (eliminating any undefined `b₀` maximum). -/
theorem bm25_claim29_all_nonempty {α Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {n ℓ : Nat} (hℓn : ℓ ≤ n) {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (val : Ω → ℝ) (I : Finset α) (hI : I.Nonempty)
    (S : α → Finset (Fin n)) (a : α → ℝ)
    (hS : ∀ i ∈ I, (S i).card = ℓ) (hℓpos : 0 < ℓ) :
    prodExpect μ (fun A : Fin n → Ω =>
      finSup I hI a + ∑ j ∈ stdCols n ℓ, val (A j)) ≤
    prodExpect μ (fun A : Fin n → Ω =>
      finSup I hI (fun i => a i + ∑ j ∈ S i, val (A j))) := by
  have hS_disj : ∀ i ∈ I, S i = ∅ ∨ (S i).card = ℓ := fun i hi => Or.inr (hS i hi)
  have hmain := bm25_claim29_single_row_comparison hℓn hμ0 val I hI S a hS_disj
  refine le_trans ?_ hmain
  refine prodExpect_mono hμ0 fun A => ?_
  obtain ⟨i₀, hi₀, heq⟩ := exists_eq_finSup I hI a
  have hne : S i₀ ≠ ∅ := by
    intro hemp
    have hc := hS i₀ hi₀
    rw [hemp, Finset.card_empty] at hc
    omega
  have hle := le_finSup I hI
    (fun i => a i + ∑ j ∈ (if S i = ∅ then (∅ : Finset (Fin n)) else stdCols n ℓ), val (A j)) hi₀
  simp only [hne, ↓reduceIte] at hle
  linarith

/-- Explicit mixed-case specialization of Claim 29 matching the paper's `max(b₁ + ∑ Ã_j, b₀)`
form when both empty and nonempty sets are present. -/
theorem bm25_claim29_mixed {α Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {n ℓ : Nat} (hℓn : ℓ ≤ n) {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (val : Ω → ℝ) (I : Finset α) (hI : I.Nonempty)
    (S : α → Finset (Fin n)) (a : α → ℝ)
    (hS : ∀ i ∈ I, S i = ∅ ∨ (S i).card = ℓ)
    (hI₀ : (I.filter fun i => S i = ∅).Nonempty)
    (hI₁ : (I.filter fun i => S i ≠ ∅).Nonempty) :
    let b₀ := finSup (I.filter fun i => S i = ∅) hI₀ a
    let b₁ := finSup (I.filter fun i => S i ≠ ∅) hI₁ a
    prodExpect μ (fun A : Fin n → Ω => max (b₁ + ∑ j ∈ stdCols n ℓ, val (A j)) b₀) ≤
    prodExpect μ (fun A : Fin n → Ω =>
      finSup I hI (fun i => a i + ∑ j ∈ S i, val (A j))) := by
  intro b₀ b₁
  have hmain := bm25_claim29_single_row_comparison hℓn hμ0 val I hI S a hS
  refine le_trans ?_ hmain
  refine prodExpect_mono hμ0 fun A => ?_
  apply max_le
  · obtain ⟨i₁, hi₁, heq₁⟩ := exists_eq_finSup (I.filter fun i => S i ≠ ∅) hI₁ a
    have hmem := Finset.mem_filter.mp hi₁
    have hle := le_finSup I hI
      (fun i => a i + ∑ j ∈ (if S i = ∅ then (∅ : Finset (Fin n)) else stdCols n ℓ), val (A j))
      hmem.1
    simp only [hmem.2, ↓reduceIte] at hle
    linarith
  · obtain ⟨i₀, hi₀, heq₀⟩ := exists_eq_finSup (I.filter fun i => S i = ∅) hI₀ a
    have hmem := Finset.mem_filter.mp hi₀
    have hle := le_finSup I hI
      (fun i => a i + ∑ j ∈ (if S i = ∅ then (∅ : Finset (Fin n)) else stdCols n ℓ), val (A j))
      hmem.1
    simp only [hmem.2, ↓reduceIte, Finset.sum_empty, add_zero] at hle
    linarith

/-- Concrete rational strict-inequality witness for the all-nonempty Claim 29 regime (`n = 2`,
`ℓ = 1`, `I = {0, 1}`, `S 0 = {0}`, `S 1 = {1}`, `a 0 = 2`, `a 1 = 2`, `Bernoulli(1/2)`):
`E[max(2 + A₀, 2 + A₁)] = 11/4 > 5/2 = E[2 + A₀]` (and with `a 0 = 3, a 1 = 3`, `15/4 > 7/2`;
with `a = (2, 2)` and `val true = 2`, `13/4` vs `3` at `p = 1/2` / `val true = 1`, `p = 1/2`:
`E[max(2 + 2 A₀, 3 + A₁)] = 13/4 > 3`). -/
theorem bm25_claim29_all_nonempty_strict_witness :
    let val : Bool → ℝ := fun b => if b then 1 else 0
    let I : Finset (Fin 2) := Finset.univ
    let hI : I.Nonempty := ⟨0, Finset.mem_univ _⟩
    let S : Fin 2 → Finset (Fin 2) := fun i => {i}
    let a : Fin 2 → ℝ := fun _ => (2 : ℝ)
    prodExpect (bernLaw (1 / 2 : ℝ)) (fun A : Fin 2 → Bool =>
      finSup I hI a + ∑ j ∈ stdCols 2 1, val (A j)) = 5 / 2 ∧
    prodExpect (bernLaw (1 / 2 : ℝ)) (fun A : Fin 2 → Bool =>
      finSup I hI (fun i => a i + ∑ j ∈ S i, val (A j))) = 11 / 4 := by
  have h1 : ∀ A : Fin 2 → Bool,
      finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩ (fun _ => (2 : ℝ)) +
        ∑ j ∈ stdCols 2 1, (if A j then (1 : ℝ) else 0) =
      2 + (if A 0 then (1 : ℝ) else 0) := by
    intro A
    have hsup : finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩
        (fun _ => (2 : ℝ)) = 2 := by
      apply le_antisymm
      · exact finSup_le _ _ _ fun _ _ => le_rfl
      · exact le_finSup _ _ (fun _ => (2 : ℝ)) (Finset.mem_univ (0 : Fin 2))
    have hcols : stdCols 2 1 = {(0 : Fin 2)} := by decide
    rw [hsup, hcols, Finset.sum_singleton]
  have h2 : ∀ A : Fin 2 → Bool,
      finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩
        (fun i => (2 : ℝ) + ∑ j ∈ ({i} : Finset (Fin 2)), (if A j then (1 : ℝ) else 0)) =
      if A 0 || A 1 then (3 : ℝ) else 2 := by
    intro A
    let g : Fin 2 → ℝ := fun i =>
      (2 : ℝ) + ∑ j ∈ ({i} : Finset (Fin 2)), (if A j then (1 : ℝ) else 0)
    have hg : ∀ i : Fin 2, g i = (2 : ℝ) + (if A i then (1 : ℝ) else 0) := fun i => by
      dsimp [g]; rw [Finset.sum_singleton]
    show finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩ g = _
    cases hA0 : A 0 <;> cases hA1 : A 1
    · apply le_antisymm
      · exact finSup_le _ _ _ fun i _ => by rw [hg]; fin_cases i <;> simp [hA0, hA1]
      · have h := le_finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩ g
          (Finset.mem_univ (0 : Fin 2))
        rw [hg, hA0] at h; simpa using h
    · apply le_antisymm
      · exact finSup_le _ _ _ fun i _ => by rw [hg]; fin_cases i <;> simp [hA0, hA1] <;> norm_num
      · have h := le_finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩ g
          (Finset.mem_univ (1 : Fin 2))
        rw [hg, hA1] at h; norm_num at h; simpa using h
    · apply le_antisymm
      · exact finSup_le _ _ _ fun i _ => by rw [hg]; fin_cases i <;> simp [hA0, hA1] <;> norm_num
      · have h := le_finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩ g
          (Finset.mem_univ (0 : Fin 2))
        rw [hg, hA0] at h; norm_num at h; simpa using h
    · apply le_antisymm
      · exact finSup_le _ _ _ fun i _ => by rw [hg]; fin_cases i <;> simp [hA0, hA1] <;> norm_num
      · have h := le_finSup (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩ g
          (Finset.mem_univ (0 : Fin 2))
        rw [hg, hA0] at h; norm_num at h; simpa using h
  let pairEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  constructor
  · simp_rw [h1]
    unfold prodExpect prodWeight bernLaw
    rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
    norm_num [pairEquiv, Fin.prod_univ_two, Fintype.sum_bool]
  · simp_rw [h2]
    unfold prodExpect prodWeight bernLaw
    rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
    norm_num [pairEquiv, Fin.prod_univ_two, Fintype.sum_bool]

/-- **Proper Lifting (BM '25 Definition 26):**
A map `φ : Finset (Fin n) → Finset (Fin n × Fin n)` is a `(k, ℓ)`-proper lifting if for every
`k`-element subset `S ⊆ Fin n`, `φ S` has cardinality `k * ℓ` and contains exactly `ℓ` entries in
row `i` for every `i ∈ S`. -/
def IsProperLifting (n k ℓ : Nat) (φ : Finset (Fin n) → Finset (Fin n × Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card = k →
    (φ S).card = k * ℓ ∧ ∀ i ∈ S, ((φ S).filter fun p => p.1 = i).card = ℓ

/-- In a proper lifting `φ`, every row `i ∉ S` contains zero entries of `φ S`. -/
theorem properLifting_row_empty_of_not_mem {n k ℓ : Nat}
    {φ : Finset (Fin n) → Finset (Fin n × Fin n)} (hφ : IsProperLifting n k ℓ φ)
    {S : Finset (Fin n)} (hS : S.card = k) {i : Fin n} (hi : i ∉ S) :
    (φ S).filter (fun p => p.1 = i) = ∅ := by
  have hpart : (φ S).card = ∑ r : Fin n, ((φ S).filter fun p => p.1 = r).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := φ S) (t := (Finset.univ : Finset (Fin n)))
      (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    exact hfib
  have hsplit : ∑ r : Fin n, ((φ S).filter fun p => p.1 = r).card =
      (∑ r ∈ S, ((φ S).filter fun p => p.1 = r).card) +
      (∑ r ∈ Finset.univ \ S, ((φ S).filter fun p => p.1 = r).card) := by
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (Finset.univ \ S) = (Finset.univ : Finset (Fin n)) := by
      ext r; by_cases hr : r ∈ S <;> simp [hr]
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have hS_sum : ∑ r ∈ S, ((φ S).filter fun p => p.1 = r).card = k * ℓ := by
    rw [Finset.sum_congr rfl fun r hr => (hφ S hS).2 r hr, Finset.sum_const, smul_eq_mul, hS]
  have hout_zero : ∑ r ∈ Finset.univ \ S, ((φ S).filter fun p => p.1 = r).card = 0 := by
    have htot := (hφ S hS).1
    omega
  have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hi_card : ((φ S).filter fun p => p.1 = i).card = 0 :=
    (Finset.sum_eq_zero_iff.mp hout_zero) i hi_mem
  exact Finset.card_eq_zero.mp hi_card

/-- Canonical standard lifting `S ↦ S × [ℓ]`. -/
def stdLifting (n ℓ : Nat) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  S ×ˢ stdCols n ℓ

/-- `stdLifting n ℓ` is a `(k, ℓ)`-proper lifting whenever `ℓ ≤ n`. -/
theorem stdLifting_isProper {n k ℓ : Nat} (hℓn : ℓ ≤ n) :
    IsProperLifting n k ℓ (stdLifting n ℓ) := by
  intro S hS
  constructor
  · simp [stdLifting, Finset.card_product, hS, card_stdCols hℓn]
  · intro i hi
    have hfilt : (stdLifting n ℓ S).filter (fun p => p.1 = i) =
        (stdCols n ℓ).image (fun j => (i, j)) := by
      ext p
      simp only [stdLifting, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hp2⟩, rfl⟩; exact ⟨p.2, hp2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨hi, hj⟩, rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_stdCols hℓn]

/-- Hybrid lifting interpolating from `φ` at `t = 0` to `stdLifting n ℓ` at `t = n`:
agrees with `S × [ℓ]` on rows `< t` and with `φ S` on rows `≥ t`. -/
def hybridLifting (n ℓ : Nat) (φ : Finset (Fin n) → Finset (Fin n × Fin n)) (t : Nat)
    (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ((stdLifting n ℓ S).filter fun p => p.1.val < t) ∪ ((φ S).filter fun p => t ≤ p.1.val)

/-- At `t = 0`, `hybridLifting n ℓ φ 0 S = φ S`. -/
theorem hybridLifting_zero (n ℓ : Nat) (φ : Finset (Fin n) → Finset (Fin n × Fin n))
    (S : Finset (Fin n)) : hybridLifting n ℓ φ 0 S = φ S := by
  ext p; simp [hybridLifting]

/-- At `t = n`, `hybridLifting n ℓ φ n S = stdLifting n ℓ S`. -/
theorem hybridLifting_n (n ℓ : Nat) (φ : Finset (Fin n) → Finset (Fin n × Fin n))
    (S : Finset (Fin n)) : hybridLifting n ℓ φ n S = stdLifting n ℓ S := by
  ext p
  have hlt : p.1.val < n := p.1.isLt
  have hnge : ¬ n ≤ p.1.val := not_le.mpr hlt
  simp [hybridLifting, hlt, hnge]

/-- Row-`r` coordinate split equivalence `(Fin n × Fin n) ≃ { p // p.1 ≠ r } ⊕ Fin n`. -/
def rowSplitEquiv {n : Nat} (r : Fin n) :
    (Fin n × Fin n) ≃ { p : Fin n × Fin n // p.1 ≠ r } ⊕ Fin n where
  toFun p := if h : p.1 = r then Sum.inr p.2 else Sum.inl ⟨p, h⟩
  invFun s := Sum.elim Subtype.val (fun j => (r, j)) s
  left_inv p := by
    by_cases h : p.1 = r
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      exact Prod.ext h.symm rfl
    · simp [h]
  right_inv s := by
    cases s with
    | inl q => simp [q.2]
    | inr j => simp

/-- Column set of `H : Finset (Fin n × Fin n)` in row `r`. -/
def rowCols {n : Nat} (H : Finset (Fin n × Fin n)) (r : Fin n) : Finset (Fin n) :=
  (H.filter fun p => p.1 = r).image Prod.snd

/-- Cardinality of `rowCols H r` equals `(H.filter (·.1 = r)).card`. -/
theorem card_rowCols {n : Nat} (H : Finset (Fin n × Fin n)) (r : Fin n) :
    (rowCols H r).card = (H.filter fun p => p.1 = r).card := by
  unfold rowCols
  refine Finset.card_image_of_injOn ?_
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := (Finset.mem_filter.mp hp₁).2
  have h2 := (Finset.mem_filter.mp hp₂).2
  exact Prod.ext (h1.trans h2.symm) heq

/-- Single hybrid-step monotonicity: replacing row `t` of `hybridLifting n ℓ φ t` by `S × [ℓ]`
cannot increase the expected supremum. -/
private theorem hybridLifting_step_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {n k ℓ : Nat} (hℓn : ℓ ≤ n) {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (val : Ω → ℝ) (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty)
    (hunif : ∀ S ∈ ℱ, S.card = k)
    {φ : Finset (Fin n) → Finset (Fin n × Fin n)} (hφ : IsProperLifting n k ℓ φ)
    {t : Nat} (ht : t < n) :
    prodExpect μ (fun A : Fin n × Fin n → Ω =>
      finSup ℱ hℱ (fun S => ∑ p ∈ hybridLifting n ℓ φ (t + 1) S, val (A p))) ≤
    prodExpect μ (fun A : Fin n × Fin n → Ω =>
      finSup ℱ hℱ (fun S => ∑ p ∈ hybridLifting n ℓ φ t S, val (A p))) := by
  classical
  let r : Fin n := ⟨t, ht⟩
  rw [prodExpect_sum_equiv (rowSplitEquiv r) μ, prodExpect_sum_equiv (rowSplitEquiv r) μ]
  refine Finset.sum_le_sum fun A_rest _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hμ0 A_rest)
  let aPure : Finset (Fin n) → ℝ := fun S =>
    ∑ p ∈ (hybridLifting n ℓ φ t S).filter (fun p => p.1 ≠ r),
      if h : p.1 ≠ r then val (A_rest ⟨p, h⟩) else 0
  let R : Finset (Fin n) → Finset (Fin n) := fun S => rowCols (φ S) r
  have hR_card : ∀ S ∈ ℱ, R S = ∅ ∨ (R S).card = ℓ := by
    intro S hS
    by_cases hrS : r ∈ S
    · right
      dsimp [R]
      rw [card_rowCols, (hφ S (hunif S hS)).2 r hrS]
    · left
      dsimp [R, rowCols]
      rw [properLifting_row_empty_of_not_mem hφ (hunif S hS) hrS]
      simp
  have hoff_eq : ∀ S : Finset (Fin n),
      (hybridLifting n ℓ φ (t + 1) S).filter (fun p => p.1 ≠ r) =
      (hybridLifting n ℓ φ t S).filter (fun p => p.1 ≠ r) := by
    intro S
    ext p
    simp only [hybridLifting, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hne⟩
      · have hne' : p.1.val ≠ t := fun heq => hne (Fin.ext heq)
        exact ⟨Or.inl ⟨h1.1, by omega⟩, hne⟩
      · exact ⟨Or.inr ⟨h2.1, by omega⟩, hne⟩
    · rintro ⟨h1 | h2, hne⟩
      · exact ⟨Or.inl ⟨h1.1, by omega⟩, hne⟩
      · have hne' : p.1.val ≠ t := fun heq => hne (Fin.ext heq)
        exact ⟨Or.inr ⟨h2.1, by omega⟩, hne⟩
  have hrow_t : ∀ S : Finset (Fin n),
      (hybridLifting n ℓ φ t S).filter (fun p => p.1 = r) =
      (φ S).filter (fun p => p.1 = r) := by
    intro S
    ext p
    simp only [hybridLifting, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, heq⟩
      · exfalso; rw [heq] at h1; exact (lt_irrefl t) h1.2
      · exact ⟨h2.1, heq⟩
    · rintro ⟨hmem, heq⟩
      refine ⟨Or.inr ⟨hmem, ?_⟩, heq⟩
      rw [heq]
  have hrow_t1 : ∀ S : Finset (Fin n),
      (hybridLifting n ℓ φ (t + 1) S).filter (fun p => p.1 = r) =
      (stdLifting n ℓ S).filter (fun p => p.1 = r) := by
    intro S
    ext p
    simp only [hybridLifting, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, heq⟩
      · exact ⟨h1.1, heq⟩
      · exfalso; rw [heq] at h2; exact Nat.not_succ_le_self t h2.2
    · rintro ⟨hmem, heq⟩
      refine ⟨Or.inl ⟨hmem, ?_⟩, heq⟩
      rw [heq]; exact Nat.lt_succ_self t
  have hdecomp : ∀ (H : Finset (Fin n × Fin n)) (A_row : Fin n → Ω),
      ∑ p ∈ H, val (Sum.elim A_rest A_row (rowSplitEquiv r p)) =
      (∑ p ∈ H.filter (fun p => p.1 ≠ r), if h : p.1 ≠ r then val (A_rest ⟨p, h⟩) else 0) +
      (∑ j ∈ rowCols H r, val (A_row j)) := by
    intro H A_row
    rw [← Finset.sum_filter_add_sum_filter_not H (fun p => p.1 ≠ r)]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ r := (Finset.mem_filter.mp hp).2
      simp [rowSplitEquiv, hne]
    · have hnot : H.filter (fun p => ¬ p.1 ≠ r) = H.filter (fun p => p.1 = r) := by
        ext p; simp
      rw [hnot]
      unfold rowCols
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have heq : p.1 = r := (Finset.mem_filter.mp hp).2
        simp [rowSplitEquiv, heq]
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
  have hlhs_eq : ∀ A_row : Fin n → Ω,
      finSup ℱ hℱ (fun S => ∑ p ∈ hybridLifting n ℓ φ (t + 1) S,
        val (Sum.elim A_rest A_row (rowSplitEquiv r p))) =
      finSup ℱ hℱ (fun S => aPure S +
        ∑ j ∈ (if R S = ∅ then (∅ : Finset (Fin n)) else stdCols n ℓ), val (A_row j)) := by
    intro A_row
    refine finSup_congr ℱ hℱ fun S hS => ?_
    rw [hdecomp, hoff_eq S]
    dsimp [aPure]
    congr 1
    have hrc : rowCols (hybridLifting n ℓ φ (t + 1) S) r =
        if R S = ∅ then ∅ else stdCols n ℓ := by
      have h1 : rowCols (hybridLifting n ℓ φ (t + 1) S) r =
          rowCols (stdLifting n ℓ S) r := by
        unfold rowCols; rw [hrow_t1]
      rw [h1]
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        have hstd0 : stdCols n 0 = ∅ := by ext j; simp [stdCols]
        have hR0 : R S = ∅ := by
          rcases hR_card S hS with h | h
          · exact h
          · exact Finset.card_eq_zero.mp h
        simp [hR0, rowCols, stdLifting, hstd0]
      · by_cases hrS : r ∈ S
        · have hRne : R S ≠ ∅ := by
            intro hemp
            have hc : (R S).card = ℓ := by
              dsimp [R]; rw [card_rowCols, (hφ S (hunif S hS)).2 r hrS]
            rw [hemp, Finset.card_empty] at hc
            exact hℓ0 hc.symm
          simp only [hRne, ↓reduceIte]
          ext j
          simp only [rowCols, stdLifting, Finset.mem_image, Finset.mem_filter,
            Finset.mem_product]
          constructor
          · rintro ⟨p, ⟨⟨_, hp2⟩, _⟩, rfl⟩; exact hp2
          · intro hj; exact ⟨(r, j), ⟨⟨hrS, hj⟩, rfl⟩, rfl⟩
        · have hRe : R S = ∅ := by
            dsimp [R, rowCols]
            rw [properLifting_row_empty_of_not_mem hφ (hunif S hS) hrS]
            simp
          simp only [hRe, ↓reduceIte]
          ext j
          simp [rowCols, stdLifting, hrS]
    rw [hrc]
  have hrhs_eq : ∀ A_row : Fin n → Ω,
      finSup ℱ hℱ (fun S => ∑ p ∈ hybridLifting n ℓ φ t S,
        val (Sum.elim A_rest A_row (rowSplitEquiv r p))) =
      finSup ℱ hℱ (fun S => aPure S + ∑ j ∈ R S, val (A_row j)) := by
    intro A_row
    refine finSup_congr ℱ hℱ fun S _ => ?_
    rw [hdecomp]
    dsimp [aPure, R, rowCols]
    rw [hrow_t]
  simp_rw [hlhs_eq, hrhs_eq]
  exact bm25_claim29_single_row_comparison hℓn hμ0 val ℱ hℱ R aPure hR_card

/-- Coordinate-split equivalence decomposing `Fin n × Fin n` into the first `ℓ` columns
`Fin n × Fin ℓ` and the remaining columns `ℓ ≤ j`. -/
def firstColsEquiv {n ℓ : Nat} (hℓn : ℓ ≤ n) :
    (Fin n × Fin n) ≃ (Fin n × Fin ℓ) ⊕ { p : Fin n × Fin n // ℓ ≤ p.2.val } where
  toFun p :=
    if h : p.2.val < ℓ then Sum.inl (p.1, ⟨p.2.val, h⟩) else Sum.inr ⟨p, le_of_not_gt h⟩
  invFun s :=
    Sum.elim (fun q => (q.1, ⟨q.2.val, lt_of_lt_of_le q.2.isLt hℓn⟩)) Subtype.val s
  left_inv p := by
    by_cases h : p.2.val < ℓ
    · simp [h]
    · simp [h]
  right_inv s := by
    cases s with
    | inl q => simp [q.2.isLt]
    | inr p =>
        have hng : ¬ p.1.2.val < ℓ := not_lt.mpr p.2
        simp [hng]

/-- **BM '25 Lemma 27 (Proper-Lifting Stochastic Comparison Principle):**
For every nonempty `k`-uniform family `ℱ ⊆ 2^{[n]}`, every `(k, ℓ)`-proper lifting `φ` (`ℓ ≤ n`),
and every finite i.i.d. distribution `(Ω, μ, val)`, the expected supremum over the canonical
rectangle lifting `S × [ℓ]` is bounded above by the expected supremum over `φ(S)`. -/
theorem bm25_lemma27_proper_lifting_comparison {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {n k ℓ : Nat} (hℓn : ℓ ≤ n) {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (val : Ω → ℝ) (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty)
    (hunif : ∀ S ∈ ℱ, S.card = k)
    {φ : Finset (Fin n) → Finset (Fin n × Fin n)} (hφ : IsProperLifting n k ℓ φ) :
    prodExpect μ (fun A : Fin n × Fin ℓ → Ω =>
      finSup ℱ hℱ (fun S => ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin ℓ)), val (A p))) ≤
    prodExpect μ (fun A : Fin n × Fin n → Ω =>
      finSup ℱ hℱ (fun S => ∑ p ∈ φ S, val (A p))) := by
  have hchain : ∀ t : Nat, t ≤ n →
      prodExpect μ (fun A : Fin n × Fin n → Ω =>
        finSup ℱ hℱ (fun S => ∑ p ∈ hybridLifting n ℓ φ t S, val (A p))) ≤
      prodExpect μ (fun A : Fin n × Fin n → Ω =>
        finSup ℱ hℱ (fun S => ∑ p ∈ hybridLifting n ℓ φ 0 S, val (A p))) := by
    intro t ht
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
        exact le_trans
          (hybridLifting_step_le hℓn hμ0 val ℱ hℱ hunif hφ (Nat.lt_of_succ_le ht))
          (ih (Nat.le_of_succ_le ht))
  have hfull := hchain n le_rfl
  simp_rw [hybridLifting_n, hybridLifting_zero] at hfull
  have hproj :
      prodExpect μ (fun A : Fin n × Fin ℓ → Ω =>
        finSup ℱ hℱ (fun S => ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin ℓ)), val (A p))) =
      prodExpect μ (fun A : Fin n × Fin n → Ω =>
        finSup ℱ hℱ (fun S => ∑ p ∈ stdLifting n ℓ S, val (A p))) := by
    rw [← prodExpect_proj_left (firstColsEquiv hℓn) hμ1]
    congr 1
    funext A
    refine finSup_congr ℱ hℱ fun S _ => ?_
    refine Finset.sum_bij (fun p _ => (p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt hℓn⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
      exact Finset.mem_product.mpr ⟨hp1, (mem_stdCols _).mpr p.2.isLt⟩
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun x : Fin n × Fin n => x.2.val) heq
      exact Prod.ext h1 (Fin.ext h2)
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      refine ⟨(q.1, ⟨q.2.val, (mem_stdCols q.2).mp hq2⟩),
        Finset.mem_product.mpr ⟨hq1, Finset.mem_univ _⟩, by cases q; rfl⟩
    · intro p _; rfl
  rw [hproj]
  exact hfull

/-! ## Section 3: Robust Clique Sunflowers, `RCB ≤ RB` Reduction, and ALWZ Bridge -/

/-- Common intersection (core) `⋂_{S ∈ ℱ} S` of a family of subsets of a finite type `α`. -/
def familyCore {α : Type*} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) : Finset α :=
  Finset.univ.filter fun x => ∀ S ∈ ℱ, x ∈ S

/-- Membership characterization of `familyCore ℱ`. -/
@[simp] theorem mem_familyCore {α : Type*} [Fintype α] [DecidableEq α]
    (ℱ : Finset (Finset α)) (x : α) :
    x ∈ familyCore ℱ ↔ ∀ S ∈ ℱ, x ∈ S := by
  simp [familyCore]

/-- Every member of `ℱ` contains `familyCore ℱ`. -/
theorem familyCore_subset {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {S : Finset α} (hS : S ∈ ℱ) :
    familyCore ℱ ⊆ S :=
  fun _ hx => (mem_familyCore ℱ _).mp hx S hS

/-- Any set `T` contained in every member of `ℱ` is contained in `familyCore ℱ`. -/
theorem subset_familyCore {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {T : Finset α} (hT : ∀ S ∈ ℱ, T ⊆ S) :
    T ⊆ familyCore ℱ :=
  fun x hx => (mem_familyCore ℱ x).mpr fun S hS => hT S hS hx

/-- For any `ℓ`-uniform family `ℱ` of size at least `2`, `familyCore ℱ` is a strict subset of
every `S ∈ ℱ`. -/
theorem familyCore_ssubset_of_uniform {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {ℓ : Nat} (h2 : 2 ≤ ℱ.card) (hunif : ∀ S ∈ ℱ, S.card = ℓ)
    {S : Finset α} (hS : S ∈ ℱ) :
    familyCore ℱ ⊂ S := by
  have hsub : familyCore ℱ ⊆ S := familyCore_subset hS
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
  have hother : ∃ S' ∈ ℱ, S' ≠ S := by
    have hpos : 0 < (ℱ.erase S).card := by
      rw [Finset.card_erase_of_mem hS]; omega
    obtain ⟨S', hS'⟩ := Finset.card_pos.mp hpos
    exact ⟨S', Finset.mem_of_mem_erase hS', Finset.ne_of_mem_erase hS'⟩
  obtain ⟨S', hS'ℱ, hne⟩ := hother
  have hSS' : S ⊆ S' := by
    rw [← heq]; exact familyCore_subset hS'ℱ
  have hcard_eq : S.card = S'.card := (hunif S hS).trans (hunif S' hS'ℱ).symm
  exact hne (Finset.eq_of_subset_of_card_le hSS' (le_of_eq hcard_eq.symm)).symm

/-- **Core-Aware `(p, ε)`-Robust Sunflower (BM '25 Definition 7):**
A family `ℱ` is a `(p, ε)`-robust sunflower with core `C` if a `p`-random subset `W` satisfies
`∃ S ∈ ℱ, S ⊆ W ∪ C` with probability at least `1 - ε`. -/
noncomputable def IsRobustSunflowerWithCore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℱ : Finset (Finset ι)) (C : Finset ι) (p ε : ℝ) : Prop :=
  1 - ε ≤ bernoulliProb p (fun W : ι → Bool => ∃ S ∈ ℱ, S ⊆ boolSupp W ∪ C)

/-- Equivalence between `IsRobustSunflowerWithCore ℱ C p ε` and `IsRobustSunflower (ℱ.image (· \ C)) p ε`. -/
theorem isRobustSunflowerWithCore_iff_link {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℱ : Finset (Finset ι)) (C : Finset ι) (p ε : ℝ) :
    IsRobustSunflowerWithCore ℱ C p ε ↔ IsRobustSunflower (ℱ.image (· \ C)) p ε := by
  unfold IsRobustSunflowerWithCore IsRobustSunflower
  have heq : (fun W : ι → Bool => ∃ S ∈ ℱ, S ⊆ boolSupp W ∪ C) =
      (fun W : ι → Bool => ∃ S' ∈ ℱ.image (· \ C), S' ⊆ boolSupp W) := by
    funext W
    apply propext
    constructor
    · rintro ⟨S, hS, hsub⟩
      refine ⟨S \ C, Finset.mem_image_of_mem _ hS, ?_⟩
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxC⟩
      rcases Finset.mem_union.mp (hsub hxS) with hxW | hxC'
      · exact hxW
      · exact False.elim (hxC hxC')
    · rintro ⟨S', hS', hsub⟩
      rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
      refine ⟨S, hS, ?_⟩
      intro x hxS
      by_cases hxC : x ∈ C
      · exact Finset.mem_union_right _ hxC
      · exact Finset.mem_union_left _ (hsub (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩))
  rw [heq]

/-- Enlarging the core `C₁ ⊆ C₂` preserves `IsRobustSunflowerWithCore`. -/
theorem isRobustSunflowerWithCore_mono_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℱ : Finset (Finset ι)} {C₁ C₂ : Finset ι} (hsub : C₁ ⊆ C₂)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : IsRobustSunflowerWithCore ℱ C₁ p ε) :
    IsRobustSunflowerWithCore ℱ C₂ p ε := by
  refine le_trans h (bernoulliProb_mono hp0 hp1 fun W hW => ?_)
  rcases hW with ⟨S, hS, hSW⟩
  exact ⟨S, hS, Finset.Subset.trans hSW (Finset.union_subset_union_right hsub)⟩

/-- **Core-Aware `(p, ε)`-Robust Clique Sunflower (BM '25 Definition 6):**
A family `ℱ` of vertex subsets on `Fin n` is a `(p, ε)`-robust clique sunflower with core `C` if
`G ~ G(n, p)` satisfies `∃ S ∈ ℱ, K_S ⊆ G ∪ K_C` with probability at least `1 - ε`. -/
noncomputable def IsRobustCliqueSunflowerWithCore {n : Nat}
    (ℱ : Finset (Finset (Fin n))) (C : Finset (Fin n)) (p ε : ℝ) : Prop :=
  1 - ε ≤ erProb n p (fun G : UGraph n =>
    ∃ S ∈ ℱ, containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph C)))

/-- Complement form of `IsRobustCliqueSunflowerWithCore`: failure probability is at most `ε`. -/
theorem isRobustCliqueSunflowerWithCore_iff_complement {n : Nat}
    (ℱ : Finset (Finset (Fin n))) (C : Finset (Fin n)) (p ε : ℝ) :
    IsRobustCliqueSunflowerWithCore ℱ C p ε ↔
      erProb n p (fun G : UGraph n =>
        ∀ S ∈ ℱ, ¬ containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph C))) ≤ ε := by
  unfold IsRobustCliqueSunflowerWithCore erProb
  have heq : (fun G : UGraph n =>
      ∀ S ∈ ℱ, ¬ containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph C))) =
      (fun G : UGraph n =>
        ¬ ∃ S ∈ ℱ, containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph C))) := by
    funext G; simp
  rw [heq, bernoulliProb_not]
  constructor <;> intro h <;> linarith

/-- **BM '25 Lemma 28 (Every `(p^ℓ, ε/ℓ²)`-Robust Sunflower is a `(p, ε)`-Robust Clique Sunflower):**
Handles every core size `|C| ≤ ℓ` uniformly — including `k = ℓ - |C| = 0` (deterministic `0` error,
no division by zero) and empty/singleton cores `|C| ≤ 1`. -/
theorem bm25_lemma28_robust_sunflower_to_clique {n ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (𝒮 : Finset (Finset (Fin n))) (h𝒮 : 𝒮.Nonempty)
    (hunif : ∀ S ∈ 𝒮, S.card = ℓ) (C : Finset (Fin n)) (hC : ∀ S ∈ 𝒮, C ⊆ S)
    (hrob : IsRobustSunflowerWithCore 𝒮 C (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2)) :
    IsRobustCliqueSunflowerWithCore 𝒮 C p ε := by
  classical
  obtain ⟨S₀, hS₀⟩ := h𝒮
  have hC_le_ℓ : C.card ≤ ℓ := by
    calc C.card ≤ S₀.card := Finset.card_le_card (hC S₀ hS₀)
      _ = ℓ := hunif S₀ hS₀
  by_cases hk0 : C.card = ℓ
  · -- Guarded `k = 0` branch: `S₀ = C`, so `K_{S₀} ⊆ G ∪ K_C` holds deterministically.
    have hS₀C : S₀ = C := (Finset.eq_of_subset_of_card_le (hC S₀ hS₀)
      (by rw [hk0, hunif S₀ hS₀])).symm
    have hall : (fun G : UGraph n =>
        ∃ S ∈ 𝒮, containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph C))) = fun _ => True := by
      funext G
      refine propext ⟨fun _ => trivial, fun _ => ⟨S₀, hS₀, fun e he => ?_⟩⟩
      rw [hS₀C] at he
      simp [graphUnion, cliqueGraph, edgesToGraph, he]
    unfold IsRobustCliqueSunflowerWithCore erProb
    rw [hall, bernoulliProb_true]
    linarith
  · have hC_lt_ℓ : C.card < ℓ := lt_of_le_of_ne hC_le_ℓ hk0
    set k : Nat := ℓ - C.card
    have hk_pos : 1 ≤ k := by omega
    have hk_le_ℓ : k ≤ ℓ := Nat.sub_le ℓ C.card
    have hℓ_le_n : ℓ ≤ n := by
      calc ℓ = S₀.card := (hunif S₀ hS₀).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S₀
        _ = n := Fintype.card_fin n
    have hC_le_n : C.card ≤ n := le_trans hC_le_ℓ hℓ_le_n
    let 𝒮' : Finset (Finset (Fin n)) := 𝒮.image (· \ C)
    have h𝒮'_ne : 𝒮'.Nonempty := ⟨S₀ \ C, Finset.mem_image_of_mem _ hS₀⟩
    have h𝒮'_unif : ∀ S' ∈ 𝒮', S'.card = k := by
      intro S' hS'
      rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
      rw [Finset.card_sdiff_of_subset (hC S hS), hunif S hS]
    have hlink : IsRobustSunflower 𝒮' (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2) :=
      (isRobustSunflowerWithCore_iff_link 𝒮 C (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2)).mp hrob
    -- Relabeling permutation `σ` placing `C` on `{0, ..., C.card - 1}`.
    obtain ⟨σ, hσ⟩ := exists_perm_maps_finset C (stdCols n C.card) (card_stdCols hC_le_n).symm
    -- Proper lifting `φ(S') = S' × (C ∪ S')`.
    let φ : Finset (Fin n) → Finset (Fin n × Fin n) := fun S' =>
      if Disjoint C S' then S' ×ˢ (C ∪ S') else stdLifting n ℓ S'
    have hφ_prop : IsProperLifting n k ℓ φ := by
      intro S' hS'
      by_cases hdisj : Disjoint C S'
      · have hUcard : (C ∪ S').card = ℓ := by
          rw [Finset.card_union_of_disjoint hdisj, hS']; omega
        constructor
        · simp only [φ, hdisj, ↓reduceIte, Finset.card_product, hS', hUcard]
        · intro i hi
          have hfilt : (S' ×ˢ (C ∪ S')).filter (fun q => q.1 = i) =
              (C ∪ S').image (fun j => (i, j)) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨_, hq2⟩, rfl⟩; exact ⟨q.2, hq2, rfl⟩
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨hi, hj⟩, rfl⟩
          simp only [φ, hdisj, ↓reduceIte, hfilt,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hUcard]
      · simp only [φ, hdisj, ↓reduceIte]
        exact stdLifting_isProper hℓ_le_n S' hS'
    have hφ_on_𝒮' : ∀ S' ∈ 𝒮', φ S' = S' ×ˢ (C ∪ S') := by
      intro S' hS'
      rcases Finset.mem_image.mp hS' with ⟨S, _, rfl⟩
      have hdisj : Disjoint C (S \ C) := Finset.disjoint_sdiff
      simp only [φ, hdisj, ↓reduceIte]
    let val : Bool → ℝ := fun b => if b then 1 else 0
    -- Step 1: Lower bound expected supremum on `Fin n × Fin ℓ`.
    let X : (Fin n × Fin ℓ → Bool) → ℝ := fun A =>
      finSup 𝒮' h𝒮'_ne (fun S' => ∑ q ∈ S' ×ˢ (Finset.univ : Finset (Fin ℓ)), val (A q))
    have hX_lb : (ℓ : ℝ) * (k : ℝ) - ε ≤ prodExpect (bernLaw p) X := by
      have hhit_prob : 1 - ε / (ℓ : ℝ) ^ 2 ≤
          bernoulliProb p (fun A : Fin n × Fin ℓ → Bool =>
            ∃ S' ∈ 𝒮', S' ⊆ boolSupp (allTrueRow A)) := by
        have hpush := bernoulliProb_allTrue_rows (n := n) (ℓ := ℓ) p
          (fun W : Fin n → Bool => ∃ S' ∈ 𝒮', S' ⊆ boolSupp W)
        rw [hpush]
        exact hlink
      have hpt : ∀ A : Fin n × Fin ℓ → Bool,
          (if (∃ S' ∈ 𝒮', S' ⊆ boolSupp (allTrueRow A)) then ((ℓ : ℝ) * (k : ℝ)) else 0) ≤ X A := by
        intro A
        by_cases hhit : ∃ S' ∈ 𝒮', S' ⊆ boolSupp (allTrueRow A)
        · simp only [hhit, ↓reduceIte]
          rcases hhit with ⟨S', hS', hsub⟩
          have hsum_full : ∑ q ∈ S' ×ˢ (Finset.univ : Finset (Fin ℓ)), val (A q) =
              (ℓ : ℝ) * (k : ℝ) := by
            have hall1 : ∀ q ∈ S' ×ˢ (Finset.univ : Finset (Fin ℓ)), val (A q) = 1 := by
              intro q hq
              have hq1 : q.1 ∈ S' := (Finset.mem_product.mp hq).1
              have hrow : allTrueRow A q.1 = true := (mem_boolSupp _ _).mp (hsub hq1)
              have htrue : A q = true := (of_decide_eq_true hrow) q.2
              simp [val, htrue]
            rw [Finset.sum_congr rfl hall1, Finset.sum_const, Finset.card_product,
              h𝒮'_unif S' hS', Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; ring
          rw [← hsum_full]
          exact le_finSup 𝒮' h𝒮'_ne
            (fun S' => ∑ q ∈ S' ×ˢ (Finset.univ : Finset (Fin ℓ)), val (A q)) hS'
        · simp only [hhit, ↓reduceIte]
          have hS'₀_mem : S₀ \ C ∈ 𝒮' := Finset.mem_image_of_mem _ hS₀
          refine le_trans ?_ (le_finSup 𝒮' h𝒮'_ne
            (fun S' => ∑ q ∈ S' ×ˢ (Finset.univ : Finset (Fin ℓ)), val (A q)) hS'₀_mem)
          exact Finset.sum_nonneg fun q _ => by cases A q <;> simp [val]
      have hexp_ge : bernoulliProb p (fun A : Fin n × Fin ℓ → Bool =>
            ∃ S' ∈ 𝒮', S' ⊆ boolSupp (allTrueRow A)) * ((ℓ : ℝ) * (k : ℝ)) ≤
          prodExpect (bernLaw p) X := by
        have hstep := prodExpect_mono (bernLaw_nonneg hp0 hp1) hpt
        refine le_trans (le_of_eq ?_) hstep
        unfold bernoulliProb prodExpect
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases h : ∃ S' ∈ 𝒮', S' ⊆ boolSupp (allTrueRow A) <;> simp [h, prodWeight_bernLaw]
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
      have hfrac : (ε / (ℓ : ℝ) ^ 2) * ((ℓ : ℝ) * (k : ℝ)) ≤ ε := by
        have hke : (k : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hk_le_ℓ
        have hrew : (ε / (ℓ : ℝ) ^ 2) * ((ℓ : ℝ) * (k : ℝ)) = ε * ((k : ℝ) / (ℓ : ℝ)) := by
          field_simp [ne_of_gt hℓpos]
        rw [hrew]
        have hdiv_le : (k : ℝ) / (ℓ : ℝ) ≤ 1 := (div_le_one hℓpos).mpr hke
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hhit_prob (by positivity : 0 ≤ (ℓ : ℝ) * (k : ℝ))
      linarith
    -- Step 2: Apply Lemma 27 to transfer the lower bound to `φ`.
    let Y : (Fin n × Fin n → Bool) → ℝ := fun A =>
      finSup 𝒮' h𝒮'_ne (fun S' => ∑ q ∈ φ S', val (A q))
    have hY_lb : (ℓ : ℝ) * (k : ℝ) - ε ≤ prodExpect (bernLaw p) Y :=
      le_trans hX_lb (bm25_lemma27_proper_lifting_comparison hℓ_le_n
        (bernLaw_nonneg hp0 hp1) (sum_bernLaw p) val 𝒮' h𝒮'_ne h𝒮'_unif hφ_prop)
    -- Step 3: Upper bound `E[Y]` using the integrality gap `ℓ * k` vs `ℓ * k - 1`.
    let HitMat : (Fin n × Fin n → Bool) → Prop := fun A =>
      ∃ S' ∈ 𝒮', ∀ q ∈ φ S', A q = true
    have hY_ub : prodExpect (bernLaw p) Y ≤
        (ℓ : ℝ) * (k : ℝ) - (1 - bernoulliProb p HitMat) := by
      have hpt : ∀ A : Fin n × Fin n → Bool,
          Y A ≤ if HitMat A then (ℓ : ℝ) * (k : ℝ) else (ℓ : ℝ) * (k : ℝ) - 1 := by
        intro A
        by_cases hhit : HitMat A
        · simp only [hhit, ↓reduceIte]
          refine finSup_le 𝒮' h𝒮'_ne _ fun S' hS' => ?_
          have hcard : (φ S').card = k * ℓ := (hφ_prop S' (h𝒮'_unif S' hS')).1
          calc ∑ q ∈ φ S', val (A q) ≤ ∑ _q ∈ φ S', (1 : ℝ) :=
                Finset.sum_le_sum fun q _ => by cases A q <;> simp [val]
            _ = ((φ S').card : ℝ) := by simp
            _ = (ℓ : ℝ) * (k : ℝ) := by rw [hcard]; push_cast; ring
        · simp only [hhit, ↓reduceIte]
          refine finSup_le 𝒮' h𝒮'_ne _ fun S' hS' => ?_
          have hnotall : ¬ ∀ q ∈ φ S', A q = true := fun hall => hhit ⟨S', hS', hall⟩
          push Not at hnotall
          obtain ⟨q₀, hq₀, hq₀f⟩ := hnotall
          have hq₀_false : A q₀ = false := Bool.eq_false_iff.mpr hq₀f
          have hcard : (φ S').card = k * ℓ := (hφ_prop S' (h𝒮'_unif S' hS')).1
          have hsum_er : ∑ q ∈ φ S', val (A q) =
              val (A q₀) + ∑ q ∈ (φ S').erase q₀, val (A q) :=
            (Finset.add_sum_erase (φ S') (fun q => val (A q)) hq₀).symm
          rw [hsum_er, hq₀_false]
          have her_le : ∑ q ∈ (φ S').erase q₀, val (A q) ≤ (((φ S').erase q₀).card : ℝ) := by
            calc ∑ q ∈ (φ S').erase q₀, val (A q) ≤ ∑ _q ∈ (φ S').erase q₀, (1 : ℝ) :=
                  Finset.sum_le_sum fun q _ => by cases A q <;> simp [val]
              _ = (((φ S').erase q₀).card : ℝ) := by simp
          have hcard_er : ((φ S').erase q₀).card = k * ℓ - 1 := by
            rw [Finset.card_erase_of_mem hq₀, hcard]
          have hkl1 : 1 ≤ k * ℓ := Nat.mul_pos hk_pos hℓ
          have hcast_er : (((φ S').erase q₀).card : ℝ) = (ℓ : ℝ) * (k : ℝ) - 1 := by
            rw [hcard_er, Nat.cast_sub hkl1]
            push_cast; ring
          simp only [val, Bool.false_eq_true, ↓reduceIte, zero_add]
          linarith
      have hstep := prodExpect_mono (bernLaw_nonneg hp0 hp1) hpt
      refine le_trans hstep (le_of_eq ?_)
      have hsum_split :
          prodExpect (bernLaw p) (fun A => if HitMat A then (ℓ : ℝ) * (k : ℝ)
            else (ℓ : ℝ) * (k : ℝ) - 1) =
          bernoulliProb p HitMat * ((ℓ : ℝ) * (k : ℝ)) +
          bernoulliProb p (fun A => ¬ HitMat A) * ((ℓ : ℝ) * (k : ℝ) - 1) := by
        unfold prodExpect bernoulliProb
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases h : HitMat A <;> simp [h, prodWeight_bernLaw]
      rw [hsum_split, bernoulliProb_not]
      ring
    have hhit_ge : 1 - ε ≤ bernoulliProb p HitMat := by linarith
    -- Step 4: Every `HitMat A` realizes some clique `K_S ⊆ graphOfMatrix σ A ∪ K_C`.
    have himp : ∀ A : Fin n × Fin n → Bool, HitMat A →
        ∃ S ∈ 𝒮, containsEdges (cliqueEdges S) (graphUnion (graphOfMatrix σ A) (cliqueGraph C)) := by
      intro A ⟨S', hS', hall⟩
      rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
      refine ⟨S, hS, fun e he => ?_⟩
      rw [mem_cliqueEdges] at he
      by_cases hbothC : e.val.1 ∈ C ∧ e.val.2 ∈ C
      · simp [graphUnion, cliqueGraph, edgesToGraph, mem_cliqueEdges, hbothC]
      · have hCS : C ∪ (S \ C) = S := Finset.union_sdiff_of_subset (hC S hS)
        have hφ_eq : φ (S \ C) = (S \ C) ×ˢ S := by
          rw [hφ_on_𝒮' (S \ C) (Finset.mem_image_of_mem _ hS), hCS]
        have hlt_pair := lowerTriPair_lt σ e
        -- Show the `σ`-larger endpoint `p.1` cannot lie in `C`.
        have hp1_mem : (lowerTriPair σ e).1 ∈ S \ C := by
          have hp_inS : (lowerTriPair σ e).1 ∈ S ∧ (lowerTriPair σ e).2 ∈ S := by
            unfold lowerTriPair
            by_cases h : σ e.val.1 < σ e.val.2 <;> simp [h, he.1, he.2]
          refine Finset.mem_sdiff.mpr ⟨hp_inS.1, fun hp1C => hbothC ?_⟩
          have hp1_lt : (σ (lowerTriPair σ e).1).val < C.card :=
            (mem_stdCols _).mp ((hσ _).mpr hp1C)
          have hp2_lt : (σ (lowerTriPair σ e).2).val < C.card :=
            lt_trans hlt_pair hp1_lt
          have hp2C : (lowerTriPair σ e).2 ∈ C := (hσ _).mp ((mem_stdCols _).mpr hp2_lt)
          unfold lowerTriPair at hp1C hp2C
          by_cases h : σ e.val.1 < σ e.val.2
          · simp only [h, ↓reduceIte] at hp1C hp2C; exact ⟨hp2C, hp1C⟩
          · simp only [h, ↓reduceIte] at hp1C hp2C; exact ⟨hp1C, hp2C⟩
        have hp2_mem : (lowerTriPair σ e).2 ∈ S := by
          unfold lowerTriPair
          by_cases h : σ e.val.1 < σ e.val.2 <;> simp [h, he.1, he.2]
        have hpair_in : lowerTriPair σ e ∈ φ (S \ C) := by
          rw [hφ_eq]
          exact Finset.mem_product.mpr ⟨hp1_mem, hp2_mem⟩
        have hA_true : A (lowerTriPair σ e) = true := hall _ hpair_in
        have hg_true : graphOfMatrix σ A e = true := by
          unfold graphOfMatrix
          unfold lowerTriPair at hA_true
          by_cases h : σ e.val.1 < σ e.val.2 <;> simpa [h] using hA_true
        simp [graphUnion, hg_true]
    unfold IsRobustCliqueSunflowerWithCore
    rw [← bernoulliProb_graphOfMatrix σ p]
    exact le_trans hhit_ge (bernoulliProb_mono hp0 hp1 himp)

/-- Predicate asserting that every `ℓ`-uniform family of size at least `M` over any `Fin n`
contains a non-trivial (`≥ 2`-set) `(p, ε)`-robust sunflower. -/
def HasRobustSunflowerThreshold (ℓ : Nat) (p ε : ℝ) (M : Nat) : Prop :=
  ∀ (n : Nat) (F : Finset (Finset (Fin n))),
    (∀ S ∈ F, S.card = ℓ) → M ≤ F.card →
    ∃ 𝒮 ⊆ F, 2 ≤ 𝒮.card ∧ IsRobustSunflowerWithCore 𝒮 (familyCore 𝒮) p ε

/-- Predicate asserting that every `ℓ`-uniform family of size at least `M` over any `Fin n`
contains a non-trivial (`≥ 2`-set) `(p, ε)`-robust clique sunflower. -/
def HasRobustCliqueSunflowerThreshold (ℓ : Nat) (p ε : ℝ) (M : Nat) : Prop :=
  ∀ (n : Nat) (F : Finset (Finset (Fin n))),
    (∀ S ∈ F, S.card = ℓ) → M ≤ F.card →
    ∃ 𝒮 ⊆ F, 2 ≤ 𝒮.card ∧ IsRobustCliqueSunflowerWithCore 𝒮 (familyCore 𝒮) p ε

/-- **Extremal Robust Sunflower Number `RB(ℓ, p, ε)` (BM '25 Definition 8):**
Least `M : Nat` such that every `ℓ`-uniform set system of size `≥ M` contains a non-trivial
`(p, ε)`-robust sunflower. -/
noncomputable def RB (ℓ : Nat) (p ε : ℝ) : Nat :=
  sInf { M : Nat | HasRobustSunflowerThreshold ℓ p ε M }

/-- **Extremal Robust Clique-Sunflower Number `RCB(ℓ, p, ε)` (BM '25 Definition 8):**
Least `M : Nat` such that every `ℓ`-uniform set system of size `≥ M` contains a non-trivial
`(p, ε)`-robust clique sunflower. -/
noncomputable def RCB (ℓ : Nat) (p ε : ℝ) : Nat :=
  sInf { M : Nat | HasRobustCliqueSunflowerThreshold ℓ p ε M }

/-- Explicit ALWZ / Rao robust-sunflower threshold ceiling derived from `alwz_rao_spread_lemma`. -/
noncomputable def alwzRBThreshold (ℓ : Nat) (p ε : ℝ) : Nat :=
  Nat.floor ((262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p) ^ ℓ) + 1

/-- Every `ℓ`-uniform family of size at least `alwzRBThreshold ℓ p ε` contains a non-trivial
`(p, ε)`-robust sunflower (`1 ≤ ℓ`, `p, ε ∈ (0, 1]`). -/
theorem hasRobustSunflowerThreshold_alwz {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasRobustSunflowerThreshold ℓ p ε (alwzRBThreshold ℓ p ε) := by
  intro n F hunif hbig_nat
  let κ : ℝ := 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p
  have hlog_nn : 0 ≤ Real.log (((ℓ + 1 : Nat) : ℝ) / ε) := by
    apply Real.log_nonneg
    refine (one_le_div hε0).mpr ?_
    have h1 : (1 : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
    linarith
  have hκ_ge : (262144 : ℝ) ≤ κ := by
    dsimp [κ]
    have hnum : (262144 : ℝ) ≤ 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) := by nlinarith
    have hdiv : 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) ≤
        262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p :=
      (le_div_iff₀ hp0).mpr (by nlinarith)
    linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hbig : κ ^ ℓ < (F.card : ℝ) := by
    have hfl : κ ^ ℓ < (alwzRBThreshold ℓ p ε : ℝ) := by
      unfold alwzRBThreshold
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (κ ^ ℓ)
    exact lt_of_lt_of_le hfl (by exact_mod_cast hbig_nat)
  have hcard_le : ∀ S ∈ F, S.card ≤ ℓ := fun S hS => le_of_eq (hunif S hS)
  obtain ⟨T, hTlt, hTne, hFT_big, hFT_card, hFT_sp⟩ :=
    spread_reduction_core_width F κ ℓ hκ1 hcard_le hbig
  let 𝒮 := F.filter (T ⊆ ·)
  let F_T := 𝒮.image (· \ T)
  have h𝒮_sub : 𝒮 ⊆ F := Finset.filter_subset _ _
  have hFT_card_le : F_T.card ≤ 𝒮.card := Finset.card_image_le
  have h2_le_κpow : (2 : ℝ) ≤ κ ^ (ℓ - T.card) := by
    have hsub1 : 1 ≤ ℓ - T.card := by omega
    calc (2 : ℝ) ≤ κ := by linarith
      _ = κ ^ 1 := (pow_one κ).symm
      _ ≤ κ ^ (ℓ - T.card) := pow_le_pow_right₀ hκ1 hsub1
  have h𝒮_card2 : 2 ≤ 𝒮.card := by
    have hlt : (2 : ℝ) < (𝒮.card : ℝ) :=
      lt_of_le_of_lt h2_le_κpow (lt_of_lt_of_le hFT_big (by exact_mod_cast hFT_card_le))
    have hnat : 2 < 𝒮.card := by exact_mod_cast hlt
    omega
  have hFT_ne : F_T.Nonempty := hTne.image _
  have hspread_req : 262144 * (Real.log (((ℓ - T.card + 1 : Nat) : ℝ) / ε) + 1) ≤ p * κ := by
    have hlog_le : Real.log (((ℓ - T.card + 1 : Nat) : ℝ) / ε) ≤
        Real.log (((ℓ + 1 : Nat) : ℝ) / ε) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (le_of_lt hε0)
      exact_mod_cast (by omega : ℓ - T.card + 1 ≤ ℓ + 1)
    have hmul : p * κ = 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) := by
      dsimp [κ]; field_simp [ne_of_gt hp0]
    linarith
  have hrob_FT : IsRobustSunflower F_T p ε :=
    alwz_rao_spread_lemma F_T κ p ε (ℓ - T.card) hFT_ne hp0 hp1 hε0 hε1 hκ0 hFT_card hFT_sp
      hspread_req
  have hT_sub : ∀ S ∈ 𝒮, T ⊆ S := fun S hS => (Finset.mem_filter.mp hS).2
  have hrob_T : IsRobustSunflowerWithCore 𝒮 T p ε :=
    (isRobustSunflowerWithCore_iff_link 𝒮 T p ε).mpr hrob_FT
  have hrob_core : IsRobustSunflowerWithCore 𝒮 (familyCore 𝒮) p ε :=
    isRobustSunflowerWithCore_mono_core (subset_familyCore hT_sub) (le_of_lt hp0) hp1 hrob_T
  exact ⟨𝒮, h𝒮_sub, h𝒮_card2, hrob_core⟩

/-- **BM '25 Theorem 11 (ALWZ / Rao Robust Sunflower Upper Bound & Threshold Attainment):**
For all `1 ≤ ℓ` and `p, ε ∈ (0, 1]`, `RB ℓ p ε` achieves `HasRobustSunflowerThreshold`, satisfies
`2 ≤ RB ℓ p ε`, and obeys `RB ℓ p ε ≤ alwzRBThreshold ℓ p ε`. -/
theorem bm25_thm11_alwz_rb_upper_bound {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasRobustSunflowerThreshold ℓ p ε (RB ℓ p ε) ∧
    2 ≤ RB ℓ p ε ∧
    RB ℓ p ε ≤ alwzRBThreshold ℓ p ε := by
  have hne : { M : Nat | HasRobustSunflowerThreshold ℓ p ε M }.Nonempty :=
    ⟨alwzRBThreshold ℓ p ε, hasRobustSunflowerThreshold_alwz hℓ hp0 hp1 hε0 hε1⟩
  have hmem : HasRobustSunflowerThreshold ℓ p ε (RB ℓ p ε) := Nat.sInf_mem hne
  have hle : RB ℓ p ε ≤ alwzRBThreshold ℓ p ε :=
    Nat.sInf_le (hasRobustSunflowerThreshold_alwz hℓ hp0 hp1 hε0 hε1)
  have hge2 : 2 ≤ RB ℓ p ε := by
    by_contra hlt
    push Not at hlt
    have h1 : RB ℓ p ε ≤ 1 := by omega
    let F : Finset (Finset (Fin ℓ)) := {Finset.univ}
    have hunif : ∀ S ∈ F, S.card = ℓ := by
      intro S hS
      rw [Finset.mem_singleton.mp hS, Finset.card_univ, Fintype.card_fin]
    have hcard : RB ℓ p ε ≤ F.card := by simpa [F] using h1
    obtain ⟨𝒮, h𝒮F, h𝒮2, _⟩ := hmem ℓ F hunif hcard
    have hle1 : 𝒮.card ≤ 1 := le_trans (Finset.card_le_card h𝒮F) (by simp [F])
    omega
  exact ⟨hmem, hge2, hle⟩

/-- **BM '25 Theorem 12 (`RCB(ℓ, p, ε) ≤ RB(ℓ, p^ℓ, ε/ℓ²)`):**
For all `1 ≤ ℓ` and `p, ε ∈ (0, 1]`, `RCB ℓ p ε` achieves `HasRobustCliqueSunflowerThreshold`,
satisfies `2 ≤ RCB ℓ p ε`, and is bounded above by `RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2)`. -/
theorem bm25_thm12_rcb_le_rb {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasRobustCliqueSunflowerThreshold ℓ p ε (RCB ℓ p ε) ∧
    2 ≤ RCB ℓ p ε ∧
    RCB ℓ p ε ≤ RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2) := by
  have hpℓ0 : 0 < p ^ ℓ := pow_pos hp0 ℓ
  have hpℓ1 : p ^ ℓ ≤ 1 := pow_le_one₀ (le_of_lt hp0) hp1
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hεℓ0 : 0 < ε / (ℓ : ℝ) ^ 2 := div_pos hε0 (pow_pos hℓpos 2)
  have hεℓ1 : ε / (ℓ : ℝ) ^ 2 ≤ 1 := by
    refine (div_le_one (pow_pos hℓpos 2)).mpr ?_
    have h1ℓ : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    linarith
  have hRB := bm25_thm11_alwz_rb_upper_bound hℓ hpℓ0 hpℓ1 hεℓ0 hεℓ1
  have htransfer : HasRobustCliqueSunflowerThreshold ℓ p ε (RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2)) := by
    intro n F hunif hcard
    obtain ⟨𝒮, h𝒮F, h𝒮2, hrob⟩ := hRB.1 n F hunif hcard
    have h𝒮ne : 𝒮.Nonempty := Finset.card_pos.mp (by omega)
    have h𝒮unif : ∀ S ∈ 𝒮, S.card = ℓ := fun S hS => hunif S (h𝒮F hS)
    have hcore_sub : ∀ S ∈ 𝒮, familyCore 𝒮 ⊆ S := fun S hS => familyCore_subset hS
    exact ⟨𝒮, h𝒮F, h𝒮2, bm25_lemma28_robust_sunflower_to_clique hℓ (le_of_lt hp0) hp1
      (le_of_lt hε0) 𝒮 h𝒮ne h𝒮unif (familyCore 𝒮) hcore_sub hrob⟩
  have hne : { M : Nat | HasRobustCliqueSunflowerThreshold ℓ p ε M }.Nonempty :=
    ⟨RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2), htransfer⟩
  have hmem : HasRobustCliqueSunflowerThreshold ℓ p ε (RCB ℓ p ε) := Nat.sInf_mem hne
  have hle : RCB ℓ p ε ≤ RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2) := Nat.sInf_le htransfer
  have hge2 : 2 ≤ RCB ℓ p ε := by
    by_contra hlt
    push Not at hlt
    have h1 : RCB ℓ p ε ≤ 1 := by omega
    let F : Finset (Finset (Fin ℓ)) := {Finset.univ}
    have hunif : ∀ S ∈ F, S.card = ℓ := by
      intro S hS
      rw [Finset.mem_singleton.mp hS, Finset.card_univ, Fintype.card_fin]
    have hcard : RCB ℓ p ε ≤ F.card := by simpa [F] using h1
    obtain ⟨𝒮, h𝒮F, h𝒮2, _⟩ := hmem ℓ F hunif hcard
    have hle1 : 𝒮.card ≤ 1 := le_trans (Finset.card_le_card h𝒮F) (by simp [F])
    omega
  exact ⟨hmem, hge2, hle⟩

/-- Monotonicity of `RB ℓ p ε` in both `p` and `ε`: increasing `p` or `ε` cannot increase `RB`. -/
theorem rb_antimono {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p₁ p₂ ε₁ ε₂ : ℝ} (hp₁ : 0 < p₁) (hp12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1)
    (hε₁ : 0 < ε₁) (hε12 : ε₁ ≤ ε₂) (hε₂ : ε₂ ≤ 1) :
    RB ℓ p₂ ε₂ ≤ RB ℓ p₁ ε₁ := by
  have h1 := (bm25_thm11_alwz_rb_upper_bound hℓ hp₁ (le_trans hp12 hp₂) hε₁ (le_trans hε12 hε₂)).1
  refine Nat.sInf_le ?_
  intro n F hunif hcard
  obtain ⟨𝒮, h𝒮F, h𝒮2, hrob⟩ := h1 n F hunif hcard
  refine ⟨𝒮, h𝒮F, h𝒮2, ?_⟩
  have hinc : IsIncreasing (fun W : Fin n → Bool =>
      ∃ S ∈ 𝒮, S ⊆ boolSupp W ∪ familyCore 𝒮) := by
    intro W₁ W₂ hle ⟨S, hS, hsub⟩
    refine ⟨S, hS, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (hsub hx) with hxW | hxC
    · exact Finset.mem_union_left _ ((mem_boolSupp _ _).mpr (hle x ((mem_boolSupp _ _).mp hxW)))
    · exact Finset.mem_union_right _ hxC
  have hmono := bernoulliProb_mono_p (le_of_lt hp₁) hp12 hp₂ hinc
  unfold IsRobustSunflowerWithCore at hrob ⊢
  linarith

/-- Monotonicity of `RCB ℓ p ε` in both `p` and `ε`: increasing `p` or `ε` cannot increase `RCB`. -/
theorem rcb_antimono {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p₁ p₂ ε₁ ε₂ : ℝ} (hp₁ : 0 < p₁) (hp12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1)
    (hε₁ : 0 < ε₁) (hε12 : ε₁ ≤ ε₂) (hε₂ : ε₂ ≤ 1) :
    RCB ℓ p₂ ε₂ ≤ RCB ℓ p₁ ε₁ := by
  have h1 := (bm25_thm12_rcb_le_rb hℓ hp₁ (le_trans hp12 hp₂) hε₁ (le_trans hε12 hε₂)).1
  refine Nat.sInf_le ?_
  intro n F hunif hcard
  obtain ⟨𝒮, h𝒮F, h𝒮2, hrob⟩ := h1 n F hunif hcard
  refine ⟨𝒮, h𝒮F, h𝒮2, ?_⟩
  have hinc : IsIncreasing (fun G : UGraph n =>
      ∃ S ∈ 𝒮, containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph (familyCore 𝒮)))) := by
    intro G₁ G₂ hle ⟨S, hS, hcl⟩
    refine ⟨S, hS, fun e he => ?_⟩
    have h1e := hcl e he
    simp only [graphUnion, Bool.or_eq_true] at h1e ⊢
    rcases h1e with hG1 | hC
    · exact Or.inl (hle e hG1)
    · exact Or.inr hC
  have hmono := bernoulliProb_mono_p (le_of_lt hp₁) hp12 hp₂ hinc
  unfold IsRobustCliqueSunflowerWithCore erProb at hrob ⊢
  linarith

/-- **BM '25 Corollary 13 (Explicit Robust Clique-Sunflower Upper Bound):**
Combining Theorem 12 (`RCB ≤ RB`) with Theorem 11 (`alwz_rao_spread_lemma`) gives the explicit
bound `(RCB ℓ p ε : ℝ) ≤ (1048576 * (Real.log ((ℓ + 1) / ε) + 1) / p ^ ℓ) ^ ℓ` for every
`1 ≤ ℓ` and `p, ε ∈ (0, 1]`. -/
theorem bm25_cor13_rcb_upper_bound {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (RCB ℓ p ε : ℝ) ≤
      (1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ) ^ ℓ := by
  have hpℓ0 : 0 < p ^ ℓ := pow_pos hp0 ℓ
  have hpℓ1 : p ^ ℓ ≤ 1 := pow_le_one₀ (le_of_lt hp0) hp1
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hεℓ0 : 0 < ε / (ℓ : ℝ) ^ 2 := div_pos hε0 (pow_pos hℓpos 2)
  have hεℓ1 : ε / (ℓ : ℝ) ^ 2 ≤ 1 := by
    refine (div_le_one (pow_pos hℓpos 2)).mpr ?_
    have h1ℓ : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    linarith
  have h12 := (bm25_thm12_rcb_le_rb hℓ hp0 hp1 hε0 hε1).2.2
  have h11 := (bm25_thm11_alwz_rb_upper_bound hℓ hpℓ0 hpℓ1 hεℓ0 hεℓ1).2.2
  have hnat : RCB ℓ p ε ≤ alwzRBThreshold ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2) := le_trans h12 h11
  set A : ℝ := 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / (ε / (ℓ : ℝ) ^ 2)) + 1) / p ^ ℓ
  set B : ℝ := 1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ
  have hlog_nn : 0 ≤ Real.log (((ℓ + 1 : Nat) : ℝ) / ε) := by
    apply Real.log_nonneg
    refine (one_le_div hε0).mpr ?_
    have h1 : (1 : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
    linarith
  have hlog_cmp :
      Real.log (((ℓ + 1 : Nat) : ℝ) / (ε / (ℓ : ℝ) ^ 2)) ≤
      3 * Real.log (((ℓ + 1 : Nat) : ℝ) / ε) := by
    have harg_le : ((ℓ + 1 : Nat) : ℝ) / (ε / (ℓ : ℝ) ^ 2) ≤
        (((ℓ + 1 : Nat) : ℝ) / ε) ^ 3 := by
      have hℓ1 : (ℓ : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) := by exact_mod_cast Nat.le_succ ℓ
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      rw [div_div_eq_mul_div, div_pow, div_le_div_iff₀ hε0 (pow_pos hε0 3)]
      have hcube : ((ℓ + 1 : Nat) : ℝ) * (ℓ : ℝ) ^ 2 ≤ ((ℓ + 1 : Nat) : ℝ) ^ 3 := by
        have hℓsq : (ℓ : ℝ) ^ 2 ≤ ((ℓ + 1 : Nat) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hℓpos) hℓ1 2
        nlinarith [show (0 : ℝ) < ((ℓ + 1 : Nat) : ℝ) by positivity]
      have hmul_ε : ((ℓ + 1 : Nat) : ℝ) * (ℓ : ℝ) ^ 2 * ε ^ 3 ≤
          ((ℓ + 1 : Nat) : ℝ) ^ 3 * ε := by
        calc ((ℓ + 1 : Nat) : ℝ) * (ℓ : ℝ) ^ 2 * ε ^ 3
            = (((ℓ + 1 : Nat) : ℝ) * (ℓ : ℝ) ^ 2) * (ε ^ 2) * ε := by ring
          _ ≤ (((ℓ + 1 : Nat) : ℝ) ^ 3) * 1 * ε := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hε0)
              exact mul_le_mul hcube hε2 (by positivity) (by positivity)
          _ = ((ℓ + 1 : Nat) : ℝ) ^ 3 * ε := by ring
      exact hmul_ε
    have hlog := Real.log_le_log (by positivity) harg_le
    rwa [Real.log_pow] at hlog
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    have hlog_nn2 : 0 ≤ Real.log (((ℓ + 1 : Nat) : ℝ) / (ε / (ℓ : ℝ) ^ 2)) := by
      apply Real.log_nonneg
      refine (one_le_div hεℓ0).mpr ?_
      have h1 : (1 : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
      linarith
    positivity
  have hA1_le_B : A + 1 ≤ B := by
    dsimp [A, B]
    have h1_le : (1 : ℝ) ≤ 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ := by
      refine (le_div_iff₀ hpℓ0).mpr ?_
      nlinarith
    have hnum : 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / (ε / (ℓ : ℝ) ^ 2)) + 1) ≤
        786432 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) := by linarith
    have hdiv : 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / (ε / (ℓ : ℝ) ^ 2)) + 1) / p ^ ℓ ≤
        786432 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ :=
      div_le_div_of_nonneg_right hnum (le_of_lt hpℓ0)
    have hsum : 786432 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ +
        262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ =
        1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ := by ring
    linarith
  have hfl : (alwzRBThreshold ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2) : ℝ) ≤ A ^ ℓ + 1 := by
    unfold alwzRBThreshold
    rw [Nat.cast_add, Nat.cast_one]
    have hle : (Nat.floor (A ^ ℓ) : ℝ) ≤ A ^ ℓ := Nat.floor_le (pow_nonneg hA_nn ℓ)
    dsimp only [A] at hle ⊢
    linarith
  have hpow_step : A ^ ℓ + 1 ≤ (A + 1) ^ ℓ := by
    induction ℓ with
    | zero => omega
    | succ m _ =>
        have hAm : 0 ≤ A ^ m := pow_nonneg hA_nn m
        have hA1m : (1 : ℝ) ≤ (A + 1) ^ m := one_le_pow₀ (by linarith)
        have hpow_le : A ^ m ≤ (A + 1) ^ m := pow_le_pow_left₀ hA_nn (by linarith) m
        rw [pow_succ, pow_succ]
        nlinarith
  calc (RCB ℓ p ε : ℝ) ≤ (alwzRBThreshold ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2) : ℝ) := by
        exact_mod_cast hnat
    _ ≤ A ^ ℓ + 1 := hfl
    _ ≤ (A + 1) ^ ℓ := hpow_step
    _ ≤ B ^ ℓ := pow_le_pow_left₀ (by linarith) hA1_le_B ℓ

/-- **BM '25 Lemma 10 (Classical `k`-Sunflower Implies Robust Clique Sunflower):**
Every `ℓ`-uniform `k`-sunflower `𝒮` with common core `C` has pairwise edge-disjoint residual
clique edge sets `K_S \ K_C`, and hence is a `(p, Real.exp (-k * p ^ C(ℓ, 2)))`-robust clique
sunflower. -/
theorem bm25_lemma10_sunflower_robust_clique {n ℓ : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (𝒮 : Finset (Finset (Fin n))) (C : Finset (Fin n))
    (hunif : ∀ S ∈ 𝒮, S.card = ℓ) (hsun : IsSunflower 𝒮 C) :
    IsRobustCliqueSunflowerWithCore 𝒮 C p (Real.exp (-(𝒮.card : ℝ) * p ^ (ℓ.choose 2))) := by
  classical
  -- Residual edge sets `E_S := cliqueEdges S \ cliqueEdges C` are pairwise disjoint.
  have hdisj_edges : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ≠ S₂ →
      Disjoint (cliqueEdges S₁ \ cliqueEdges C) (cliqueEdges S₂ \ cliqueEdges C) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_sdiff.mp he₁ with ⟨heS₁, heC⟩
    rcases Finset.mem_sdiff.mp he₂ with ⟨heS₂, _⟩
    rw [mem_cliqueEdges] at heS₁ heS₂ heC
    have hinter : S₁ ∩ S₂ = C := hsun S₁ hS₁ S₂ hS₂ hne
    have h1 : e.val.1 ∈ C := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨heS₁.1, heS₂.1⟩
    have h2 : e.val.2 ∈ C := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨heS₁.2, heS₂.2⟩
    exact heC ⟨h1, h2⟩
  -- For any disjoint collection of edge sets `D : Finset (Finset (UndirEdge n))`, the avoid
  -- probability factors as `∏ E ∈ D, (1 - p ^ E.card)`.
  have hindep_prod : ∀ T : Finset (Finset (Fin n)), T ⊆ 𝒮 →
      erProb n p (fun G : UGraph n =>
        ∀ S ∈ T, ¬ containsEdges (cliqueEdges S \ cliqueEdges C) G) =
      ∏ S ∈ T, (1 - p ^ (cliqueEdges S \ cliqueEdges C).card) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [erProb, bernoulliProb_true]
    | insert S₀ T' hS₀T' ih =>
        have hS₀𝒮 : S₀ ∈ 𝒮 := hT (Finset.mem_insert_self _ _)
        have hT'𝒮 : T' ⊆ 𝒮 := fun S hS => hT (Finset.mem_insert_of_mem hS)
        let A : Finset (UndirEdge n) := cliqueEdges S₀ \ cliqueEdges C
        have hdisj_all : ∀ S ∈ T', Disjoint A (cliqueEdges S \ cliqueEdges C) := by
          intro S hS
          exact hdisj_edges S₀ hS₀𝒮 S (hT'𝒮 hS) (fun heq => hS₀T' (heq ▸ hS))
        let eSplit : UndirEdge n ≃ { e : UndirEdge n // e ∈ A } ⊕ { e : UndirEdge n // e ∉ A } :=
          (Equiv.sumCompl (· ∈ A)).symm
        unfold erProb
        rw [bernoulliProb_sum_equiv eSplit p]
        have hfact : ∀ x₁ : { e : UndirEdge n // e ∈ A } → Bool,
            bernoulliProb p (fun x₂ : { e : UndirEdge n // e ∉ A } → Bool =>
              ∀ S ∈ insert S₀ T',
                ¬ containsEdges (cliqueEdges S \ cliqueEdges C)
                  (fun e => Sum.elim x₁ x₂ (eSplit e))) =
            (if ¬ (∀ e : { e : UndirEdge n // e ∈ A }, x₁ e = true) then 1 else 0) *
            bernoulliProb p (fun x₂ : { e : UndirEdge n // e ∉ A } → Bool =>
              ∀ S ∈ T', ¬ containsEdges (cliqueEdges S \ cliqueEdges C)
                (fun e => Sum.elim (fun _ => false) x₂ (eSplit e))) := by
          intro x₁
          by_cases hall : ∀ e : { e : UndirEdge n // e ∈ A }, x₁ e = true
          · have hfalse : (fun x₂ : { e : UndirEdge n // e ∉ A } → Bool =>
                ∀ S ∈ insert S₀ T',
                  ¬ containsEdges (cliqueEdges S \ cliqueEdges C)
                    (fun e => Sum.elim x₁ x₂ (eSplit e))) = fun _ => False := by
              funext x₂
              refine propext ⟨fun h => ?_, False.elim⟩
              apply h S₀ (Finset.mem_insert_self _ _)
              intro e he
              have heA : e ∈ A := he
              have hesp : eSplit e = Sum.inl ⟨e, heA⟩ := by simp [eSplit, heA]
              dsimp only
              rw [hesp]
              exact hall ⟨e, heA⟩
            rw [hfalse, bernoulliProb_false]
            simp [hall]
          · simp only [hall, not_false_eq_true, ↓reduceIte, one_mul]
            congr 1; funext x₂; apply propext
            constructor
            · intro h S hS hcont
              apply h S (Finset.mem_insert_of_mem hS)
              intro e he
              have heA : e ∉ A := Finset.disjoint_right.mp (hdisj_all S hS) he
              have hesp : eSplit e = Sum.inr ⟨e, heA⟩ := by simp [eSplit, heA]
              have hc := hcont e he
              simpa [hesp] using hc
            · intro h S hS hcont
              rcases Finset.mem_insert.mp hS with rfl | hST'
              · apply hall
                intro ⟨e, he⟩
                have hesp : eSplit e = Sum.inl ⟨e, he⟩ := by simp [eSplit, he]
                have hc := hcont e he
                simpa [hesp] using hc
              · apply h S hST'
                intro e he
                have heA : e ∉ A := Finset.disjoint_right.mp (hdisj_all S hST') he
                have hesp : eSplit e = Sum.inr ⟨e, heA⟩ := by simp [eSplit, heA]
                have hc := hcont e he
                simpa [hesp] using hc
        simp_rw [hfact, ← mul_assoc, ← Finset.sum_mul]
        have hleft :
            ∑ x₁ : { e : UndirEdge n // e ∈ A } → Bool,
              bernoulliWeight p x₁ *
                (if ¬ (∀ e : { e : UndirEdge n // e ∈ A }, x₁ e = true) then (1 : ℝ) else 0) =
            1 - p ^ A.card := by
          have hprob : (∑ x₁ : { e : UndirEdge n // e ∈ A } → Bool,
              bernoulliWeight p x₁ *
                (if ¬ (∀ e : { e : UndirEdge n // e ∈ A }, x₁ e = true) then (1 : ℝ) else 0)) =
              bernoulliProb p (fun x₁ : { e : UndirEdge n // e ∈ A } → Bool =>
                ¬ (∀ e ∈ (Finset.univ : Finset { e : UndirEdge n // e ∈ A }), x₁ e = true)) := by
            unfold bernoulliProb
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            by_cases h : ∀ e : { e : UndirEdge n // e ∈ A }, x₁ e = true
            · simp [h]
            · simp [h]
          rw [hprob, bernoulliProb_not, bernoulliProb_contains, Finset.card_univ, Fintype.card_coe]
        have hright :
            bernoulliProb p (fun x₂ : { e : UndirEdge n // e ∉ A } → Bool =>
              ∀ S ∈ T', ¬ containsEdges (cliqueEdges S \ cliqueEdges C)
                (fun e => Sum.elim (fun _ => false) x₂ (eSplit e))) =
            erProb n p (fun G : UGraph n =>
              ∀ S ∈ T', ¬ containsEdges (cliqueEdges S \ cliqueEdges C) G) := by
          unfold erProb
          rw [bernoulliProb_sum_equiv eSplit p]
          have hconst : ∀ x₁ : { e : UndirEdge n // e ∈ A } → Bool,
              bernoulliProb p (fun x₂ : { e : UndirEdge n // e ∉ A } → Bool =>
                ∀ S ∈ T', ¬ containsEdges (cliqueEdges S \ cliqueEdges C)
                  (fun e => Sum.elim x₁ x₂ (eSplit e))) =
              bernoulliProb p (fun x₂ : { e : UndirEdge n // e ∉ A } → Bool =>
                ∀ S ∈ T', ¬ containsEdges (cliqueEdges S \ cliqueEdges C)
                  (fun e => Sum.elim (fun _ => false) x₂ (eSplit e))) := by
            intro x₁
            congr 1; funext x₂; apply propext
            constructor <;> intro h S hS hcont <;> apply h S hS <;> intro e he
            · have heA : e ∉ A := Finset.disjoint_right.mp (hdisj_all S hS) he
              have hesp : eSplit e = Sum.inr ⟨e, heA⟩ := by simp [eSplit, heA]
              simpa [hesp] using hcont e he
            · have heA : e ∉ A := Finset.disjoint_right.mp (hdisj_all S hS) he
              have hesp : eSplit e = Sum.inr ⟨e, heA⟩ := by simp [eSplit, heA]
              simpa [hesp] using hcont e he
          simp_rw [hconst, ← Finset.sum_mul, sum_bernoulliWeight, one_mul]
        rw [hleft, hright, ih hT'𝒮, Finset.prod_insert hS₀T']
  rw [isRobustCliqueSunflowerWithCore_iff_complement]
  have heq_avoid :
      (fun G : UGraph n =>
        ∀ S ∈ 𝒮, ¬ containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph C))) =
      (fun G : UGraph n => ∀ S ∈ 𝒮, ¬ containsEdges (cliqueEdges S \ cliqueEdges C) G) := by
    funext G; apply propext
    constructor <;> intro h S hS hcont <;> apply h S hS <;> intro e he
    · by_cases heC : e ∈ cliqueEdges C
      · simp [graphUnion, cliqueGraph, edgesToGraph, heC]
      · simp [graphUnion, hcont e (Finset.mem_sdiff.mpr ⟨he, heC⟩)]
    · rcases Finset.mem_sdiff.mp he with ⟨heS, heC⟩
      have h1 := hcont e heS
      simp [graphUnion, cliqueGraph, edgesToGraph, heC] at h1
      exact h1
  rw [heq_avoid, hindep_prod 𝒮 (Finset.Subset.refl _)]
  have hterm_le : ∀ S ∈ 𝒮, 1 - p ^ (cliqueEdges S \ cliqueEdges C).card ≤
      Real.exp (-(p ^ (ℓ.choose 2))) := by
    intro S hS
    have hcard_le : (cliqueEdges S \ cliqueEdges C).card ≤ ℓ.choose 2 := by
      calc (cliqueEdges S \ cliqueEdges C).card ≤ (cliqueEdges S).card :=
            Finset.card_le_card Finset.sdiff_subset
        _ = S.card.choose 2 := card_cliqueEdges S
        _ = ℓ.choose 2 := by rw [hunif S hS]
    have hpow_ge : p ^ (ℓ.choose 2) ≤ p ^ (cliqueEdges S \ cliqueEdges C).card :=
      pow_le_pow_of_le_one hp0 hp1 hcard_le
    have hexp := Real.add_one_le_exp (-(p ^ (ℓ.choose 2)))
    linarith
  calc ∏ S ∈ 𝒮, (1 - p ^ (cliqueEdges S \ cliqueEdges C).card)
      ≤ ∏ _S ∈ 𝒮, Real.exp (-(p ^ (ℓ.choose 2))) := by
        have hprod_le : ∀ T : Finset (Finset (Fin n)), T ⊆ 𝒮 →
            ∏ S ∈ T, (1 - p ^ (cliqueEdges S \ cliqueEdges C).card) ≤
            ∏ _S ∈ T, Real.exp (-(p ^ (ℓ.choose 2))) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert S₀ T' hS₀T' ih =>
              rw [Finset.prod_insert hS₀T', Finset.prod_insert hS₀T']
              have hS₀ : S₀ ∈ 𝒮 := hT (Finset.mem_insert_self _ _)
              have hT' : T' ⊆ 𝒮 := fun S hS => hT (Finset.mem_insert_of_mem hS)
              have hnn1 : 0 ≤ 1 - p ^ (cliqueEdges S₀ \ cliqueEdges C).card := by
                linarith [pow_le_one₀ hp0 hp1 (n := (cliqueEdges S₀ \ cliqueEdges C).card)]
              have hnn2 : 0 ≤ ∏ S ∈ T', (1 - p ^ (cliqueEdges S \ cliqueEdges C).card) :=
                Finset.prod_nonneg fun S _ => by
                  linarith [pow_le_one₀ hp0 hp1 (n := (cliqueEdges S \ cliqueEdges C).card)]
              exact mul_le_mul (hterm_le S₀ hS₀) (ih hT') hnn2 (le_of_lt (Real.exp_pos _))
        exact hprod_le 𝒮 (Finset.Subset.refl _)
    _ = (Real.exp (-(p ^ (ℓ.choose 2)))) ^ 𝒮.card := by simp
    _ = Real.exp (-(𝒮.card : ℝ) * p ^ (ℓ.choose 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

end PNP.BM25ProperLiftingComparisonCore
