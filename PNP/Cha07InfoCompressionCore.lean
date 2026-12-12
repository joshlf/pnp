/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CCK10AugmentedIndexInfoCostCore
import PNP.LRT22EntropyAndInfoTheoryCore
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Compression, Message Elimination, and `Σ-INDEX` (`Cha07`, Section 3 & App. A)

This module formalizes the discrete information-theoretic core of Amit Chakrabarti, *"Lower Bounds
for Multi-Player Pointer Jumping"*, *22nd Annual IEEE Conference on Computational Complexity
(CCC 2007)* (`https://doi.org/10.1109/CCC.2007.14`), full version ECCC Report TR07-014
(`https://eccc.weizmann.ac.il/report/2007/014/`), using purely finite discrete distributions
(`LRT22.FinDist`) with zero `MeasureTheory` dependencies:

1. **Expectation, Product Distributions, Conditional Mutual Information, and Pinsker (`Section 1`):**
   - Bridges `LRT22.FinDist` to `CCK10.l1Dist_sq_le_two_ln2_mul_kl2` (`Fact 7`, Pinsker's
     inequality in base-2 bits) and proves the bounded-function `L₁` expectation bound
     (`expect_sub_le_half_l1`), chain rules, and superadditivity of mutual information over
     independent coordinates (both unconditional and conditional).
2. **Message Elimination (`Lemma 8`, `Section 2`):**
   - Proves `cha07_lemma8_message_elim` and its unconditional corollary `cha07_lemma8_uncond`:
     if `A ⊥ B` and `f : α × β × γ → [0, 1]`, there exists `g : β → γ` achieving
     `E[f(A, B, g(B))] ≤ E[f(A, B, C)] + √((ln 2 / 2) · I(A : C | B))`.
3. **Finite Rejection-Sampling Compression (`Lemma 9` / `Theorem 18`, `Section 3`):**
   - Proves `cha07_theorem18_compression` and its weakened `3`-constant form
     `cha07_lemma9_compression_three` with all four rigor repairs (`[Cha07-E1]`):
     (i) upfront `I(A : B) = 0` independence guard, (ii) `D_KL(Π_a ‖ Π) = 0` boundary branch,
     (iii) `b₁` first-draw timeout fallback guaranteeing `|B₀| ≤ ⌊2^λ⌋ ≤ 2^λ`, and (iv) exact
     finite sorted-cutpoint threshold coupling, finite truncated geometric telescoping, and the
     sharper `‖Π_a - Π'_a‖₁ ≤ 2 δ_a` bound.
4. **One-Way `Σ-INDEX` Lower Bound (`Fact 14`, `Section 4`):**
   - Proves discrete Fano's inequality (`fano_ineq`), concave Jensen + algebraic reduction
     (`(|Σ| - 2)² ≥ 0`, `[Cha07-E4]`), and `cha07_fact14_sigma_index`.
-/

set_option autoImplicit false

namespace PNP.Cha07InfoCompressionCore

open scoped BigOperators
open Finset
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Finite Distributions, Mutual Information, Superadditivity, and Pinsker (`Fact 7`) -/

section DistAndInfo

/-- Expected value `E_μ[f] = ∑ ω, μ.prob ω * f ω` of a real function under `μ : FinDist Ω`. -/
noncomputable def expect {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.prob ω * f ω

/-- Expectation of a constant equals that constant. -/
theorem expect_const {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (c : ℝ) :
    expect μ (fun _ => c) = c := by unfold expect; rw [← Finset.sum_mul, μ.sum_one, one_mul]
/-- Linearity of `expect` under addition. -/
theorem expect_add {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f g : Ω → ℝ) :
    expect μ (fun ω => f ω + g ω) = expect μ f + expect μ g := by
  unfold expect; simp_rw [mul_add, Finset.sum_add_distrib]
/-- Scalar multiplication law for `expect`. -/
theorem expect_const_mul {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (c : ℝ) (f : Ω → ℝ) :
    expect μ (fun ω => c * f ω) = c * expect μ f := by
  unfold expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
/-- Monotonicity of `expect`. -/
theorem expect_mono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

/-- Pushforward expectation identity: `E_{μ.map X}[g] = E_μ[g ∘ X]`. -/
theorem expect_map {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : FinDist Ω) (X : Ω → α) (g : α → ℝ) : expect (μ.map X) g = expect μ (fun ω => g (X ω)) := by
  unfold expect FinDist.map; dsimp only; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hpt : ∀ a : α, (if X ω = a then μ.prob ω else 0) * g a =
      if a = X ω then μ.prob ω * g (X ω) else 0 := fun a => by
    by_cases ha : a = X ω <;> [(subst ha; simp); simp [ha, Ne.symm ha]]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Finite averaging principle: there exists an outcome `ω` with `f ω ≤ E_μ[f]`. -/
theorem exists_le_expect {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f : Ω → ℝ) :
    ∃ ω : Ω, f ω ≤ expect μ f := by
  by_contra h; push Not at h
  have hex : ∃ ω₀ : Ω, 0 < μ.prob ω₀ := by
    by_contra h0; push Not at h0
    linarith [μ.sum_one, Finset.sum_eq_zero fun ω (_ : ω ∈ Finset.univ) => le_antisymm (h0 ω) (μ.nonneg ω)]
  obtain ⟨ω₀, hω₀⟩ := hex
  have hlt : expect μ f < expect μ f := calc
    expect μ f = ∑ ω : Ω, μ.prob ω * expect μ f := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
    _ < ∑ ω : Ω, μ.prob ω * f ω := Finset.sum_lt_sum
        (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (h ω)) (μ.nonneg ω))
        ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (h ω₀) hω₀⟩
  exact lt_irrefl _ hlt

/-- Composition of pushforward distributions: `(μ.map f).map g = μ.map (g ∘ f)`. -/
theorem map_comp_dist {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : α → β) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext b; unfold FinDist.map; dsimp only [Function.comp_apply]
  have h1 : ∀ a : α, (if g a = b then ∑ ω : Ω, if f ω = a then μ.prob ω else 0 else 0) =
      ∑ ω : Ω, (if g a = b then if f ω = a then μ.prob ω else 0 else 0) := fun _ => by split_ifs <;> simp
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
  have h2 : ∀ a : α, (if g a = b then if f ω = a then μ.prob ω else 0 else 0) =
      if a = f ω then (if g (f ω) = b then μ.prob ω else 0) else 0 := fun a => by
    by_cases ha : a = f ω <;> [(subst ha; simp); simp [ha, Ne.symm ha]]
  simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Conditional marginal probability `((μ.condOn A a ha).map B).prob b = P_{A,B}(a,b) / P_A(a)`. -/
theorem map_condOn_snd_prob {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) (a : α)
    (ha : 0 < (μ.map A).prob a) (b : β) :
    ((μ.condOn A a ha).map B).prob b = (μ.map (fun ω => (A ω, B ω))).prob (a, b) / (μ.map A).prob a := by
  rw [FinDist.map_condOn_prob μ B A a ha b]; congr 1; unfold FinDist.map; dsimp only
  exact Finset.sum_congr rfl fun ω _ => by by_cases hA : A ω = a <;> by_cases hB : B ω = b <;> simp [hA, hB]

/-- Point-mass (Dirac) distribution at `a₀ : α`. -/
noncomputable def diracDist {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : FinDist α where
  prob a := if a = a₀ then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sum_one := by simp
/-- Independent product distribution `μ × ν` on `α × β`. -/
noncomputable def prodDist {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ν.sum_one, mul_one]; exact μ.sum_one
/-- First marginal of `prodDist μ ν` is `μ`. -/
theorem map_fst_prodDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : FinDist α) (ν : FinDist β) : (prodDist μ ν).map Prod.fst = μ := by
  ext a; unfold FinDist.map prodDist; dsimp only; rw [Fintype.sum_prod_type]
  have hpt : ∀ a' : α, (∑ b : β, if a' = a then μ.prob a' * ν.prob b else 0) =
      if a' = a then μ.prob a' else 0 := fun a' => by
    by_cases ha : a' = a <;> [(subst ha; simp [← Finset.mul_sum, ν.sum_one]); simp [ha]]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- Second marginal of `prodDist μ ν` is `ν`. -/
theorem map_snd_prodDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (ν : FinDist β) : (prodDist μ ν).map Prod.snd = ν := by
  ext b; unfold FinDist.map prodDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hpt : ∀ b' : β, (∑ a : α, if b' = b then μ.prob a * ν.prob b' else 0) =
      if b' = b then ν.prob b' else 0 := fun b' => by
    by_cases hb : b' = b <;> [(subst hb; simp [← Finset.sum_mul, μ.sum_one]); simp [hb]]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- Finite dependent product distribution `∏ i, μ i` on `∀ i : ι, α i`. -/
noncomputable def piDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinDist (α i)) : FinDist (∀ i, α i) where
  prob x := ∏ i : ι, (μ i).prob (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (μ i).nonneg (x i)
  sum_one := by
    rw [(Fintype.prod_sum (fun i (a : α i) => (μ i).prob a)).symm]
    exact Finset.prod_eq_one fun i _ => (μ i).sum_one

/-- Coordinate `i₀` marginal of `piDist μ` equals `μ i₀`. -/
theorem map_eval_piDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, FinDist (α i)) (i₀ : ι) :
    (piDist μ).map (fun x => x i₀) = μ i₀ := by
  ext a₀; unfold FinDist.map piDist; dsimp only
  let f : ∀ i : ι, α i → ℝ := fun i a =>
    if h : i = i₀ then (if h ▸ a = a₀ then (μ i).prob a else 0) else (μ i).prob a
  have hpt : ∀ x : ∀ i, α i, (if x i₀ = a₀ then ∏ i : ι, (μ i).prob (x i) else 0) =
      ∏ i : ι, f i (x i) := fun x => by
    by_cases hx : x i₀ = a₀
    · simp only [hx, ite_true]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]; split_ifs with h1 h2
      · rfl
      · subst h1; exact absurd hx h2
      · rfl
    · simp only [hx, ite_false]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by dsimp only [f]; simp [hx])).symm
  simp_rw [hpt]; rw [← Fintype.prod_sum f]
  have hfac : ∀ i : ι, (∑ a : α i, f i a) = if i = i₀ then (μ i₀).prob a₀ else 1 := fun i => by
    by_cases hi : i = i₀
    · subst hi; simp [f]
    · simp only [f, hi, ↓reduceDIte, ite_false]; exact (μ i).sum_one
  simp_rw [hfac]; simp

/-- Uniform distribution over the full nonempty finite type `α`. -/
noncomputable def unifDist (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] : FinDist α :=
  FinDist.uniform Finset.univ Finset.univ_nonempty
/-- Pointwise mass of `unifDist α`. -/
theorem unifDist_prob {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (a : α) :
    (unifDist α).prob a = (Fintype.card α : ℝ)⁻¹ := by simp [unifDist, FinDist.uniform]
/-- Independence predicate `X ⊥ Y` under `μ : FinDist Ω`. -/
def IsIndep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ a b, (μ.map (fun ω => (X ω, Y ω))).prob (a, b) = (μ.map X).prob a * (μ.map Y).prob b
/-- Base-2 Kullback-Leibler divergence `D_KL(P ‖ Q) = ∑ ω, P(ω) log₂(P(ω) / Q(ω))`. -/
noncomputable def klDiv2 {Ω : Type*} [Fintype Ω] (P Q : FinDist Ω) : ℝ :=
  ∑ ω : Ω, if P.prob ω ≤ 0 then 0 else P.prob ω * log2 (P.prob ω / Q.prob ω)
/-- `L₁` distance `‖P - Q‖₁ = ∑ ω, |P(ω) - Q(ω)|` between two `FinDist`s. -/
noncomputable def l1DistFin {Ω : Type*} [Fintype Ω] (P Q : FinDist Ω) : ℝ :=
  ∑ ω : Ω, |P.prob ω - Q.prob ω|
/-- Symmetry of `l1DistFin`. -/
theorem l1DistFin_symm {Ω : Type*} [Fintype Ω] (P Q : FinDist Ω) : l1DistFin P Q = l1DistFin Q P :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
/-- Triangle inequality for `l1DistFin`. -/
theorem l1DistFin_triangle {Ω : Type*} [Fintype Ω] (P Q R : FinDist Ω) :
    l1DistFin P R ≤ l1DistFin P Q + l1DistFin Q R := by
  unfold l1DistFin; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => abs_sub_le (P.prob ω) (Q.prob ω) (R.prob ω)

/-- `L₁` distance equals twice the total positive mass excess `∑ max (P ω - Q ω) 0`. -/
theorem l1DistFin_eq_two_sum_pos {Ω : Type*} [Fintype Ω] (P Q : FinDist Ω) :
    l1DistFin P Q = 2 * ∑ ω : Ω, max (P.prob ω - Q.prob ω) 0 := by
  have hpt : ∀ ω : Ω, |P.prob ω - Q.prob ω| =
      2 * max (P.prob ω - Q.prob ω) 0 - (P.prob ω - Q.prob ω) := fun ω => by
    by_cases h : 0 ≤ P.prob ω - Q.prob ω
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_neg (not_le.mp h), max_eq_right (not_le.mp h).le]; ring
  unfold l1DistFin
  rw [Finset.sum_congr rfl fun ω _ => hpt ω, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, P.sum_one, Q.sum_one]; ring

/-- Bounded-function expectation difference: for `f : Ω → [0, 1]`,
`|E_P[f] - E_Q[f]| ≤ (1 / 2) * ‖P - Q‖₁`. -/
theorem expect_sub_le_half_l1 {Ω : Type*} [Fintype Ω] (P Q : FinDist Ω) {f : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    |expect P f - expect Q f| ≤ (1 / 2) * l1DistFin P Q := by
  have hshift : expect P f - expect Q f = ∑ ω : Ω, (P.prob ω - Q.prob ω) * (f ω - 1 / 2) := by
    unfold expect; rw [← Finset.sum_sub_distrib]
    have h0 : (∑ ω : Ω, (P.prob ω - Q.prob ω) * (1 / 2)) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self, zero_mul]
    have hr : (∑ ω : Ω, (P.prob ω - Q.prob ω) * (f ω - 1 / 2)) =
        (∑ ω : Ω, (P.prob ω * f ω - Q.prob ω * f ω)) - ∑ ω : Ω, (P.prob ω - Q.prob ω) * (1 / 2) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hr, h0, sub_zero]
  rw [hshift]
  calc |∑ ω : Ω, (P.prob ω - Q.prob ω) * (f ω - 1 / 2)|
      ≤ ∑ ω : Ω, |P.prob ω - Q.prob ω| * |f ω - 1 / 2| := by
          have h := Finset.abs_sum_le_sum_abs (fun ω => (P.prob ω - Q.prob ω) * (f ω - 1 / 2)) Finset.univ
          exact le_trans h (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))
    _ ≤ ∑ ω : Ω, |P.prob ω - Q.prob ω| * (1 / 2) := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hf0 ω], by linarith [hf1 ω]⟩) (abs_nonneg _)
    _ = (1 / 2) * l1DistFin P Q := by rw [← Finset.sum_mul, mul_comm]; rfl

/-- Bridge `LRT22.FinDist` to `CCK10` / `IK10.ProbDist`. -/
def finDistToProbDist {Ω : Type} [Fintype Ω] (P : FinDist Ω) :
    PNP.IK10MomentMethodChernoffCore.ProbDist Ω := ⟨P.prob, P.nonneg, P.sum_one⟩

/-- **`Fact 7` (Pinsker's Inequality in Base-2 Bits, `Cha07` p. 7):**
Bridges directly to `CCK10AugmentedIndexInfoCostCore.l1Dist_sq_le_two_ln2_mul_kl2`:
`‖P - Q‖₁² ≤ (2 ln 2) · D_KL(P ‖ Q)`. -/
theorem cha07_fact7_pinsker {Ω : Type} [Fintype Ω] (P Q : FinDist Ω)
    (hsupp : ∀ ω, 0 < P.prob ω → 0 < Q.prob ω) :
    l1DistFin P Q ^ 2 ≤ (2 * Real.log 2) * klDiv2 P Q := by
  have hcck := PNP.CCK10AugmentedIndexInfoCostCore.l1Dist_sq_le_two_ln2_mul_kl2
    (finDistToProbDist P) (finDistToProbDist Q) hsupp
  have hl1 : PNP.CCK10AugmentedIndexInfoCostCore.l1Dist (finDistToProbDist P) (finDistToProbDist Q) =
      l1DistFin P Q := rfl
  have hkl : PNP.BassilySmithShuffleSeparationCore.realKL
      (finDistToProbDist P) (finDistToProbDist Q) / Real.log 2 = klDiv2 P Q := by
    unfold PNP.BassilySmithShuffleSeparationCore.realKL klDiv2 finDistToProbDist log2
    dsimp only; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (P.nonneg ω).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp only [hpos, not_le.mpr hpos, ↓reduceIte, mul_div_assoc]
  rwa [hl1, hkl] at hcck

/-- Zero KL divergence implies equality of finite distributions (`D_KL(P ‖ Q) = 0 → P = Q`). -/
theorem eq_of_klDiv2_eq_zero {Ω : Type} [Fintype Ω] (P Q : FinDist Ω)
    (hsupp : ∀ ω, 0 < P.prob ω → 0 < Q.prob ω) (hkl : klDiv2 P Q = 0) : P = Q := by
  have hpin := cha07_fact7_pinsker P Q hsupp; rw [hkl, mul_zero] at hpin
  have hl1_0 : l1DistFin P Q = 0 := by nlinarith [sq_nonneg (l1DistFin P Q)]
  ext ω
  have ht : |P.prob ω - Q.prob ω| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (P.prob x - Q.prob x))).mp
      hl1_0 ω (Finset.mem_univ ω)
  linarith [abs_eq_zero.mp ht]

/-- Conditional mutual information `I(X : Y | Z) = H(X | Z) - H(X | Y, Z)`. -/
noncomputable def condMutualInfo {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condEntropy μ X Z - condEntropy μ X (fun ω => (Y ω, Z ω))
/-- Conditional mutual information is nonnegative. -/
theorem condMutualInfo_nonneg {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : 0 ≤ condMutualInfo μ X Y Z :=
  sub_nonneg.mpr (condEntropy_pair_right_le μ X Y Z)
/-- Conditional mutual information equals the `Z`-weighted average of conditional mutual infos. -/
theorem condMutualInfo_eq_sum_condOn {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z = ∑ z : γ,
      if hz : 0 < (μ.map Z).prob z then (μ.map Z).prob z * mutualInfo (μ.condOn Z z hz) X Y else 0 := by
  unfold condMutualInfo mutualInfo
  have hswap : condEntropy μ X (fun ω => (Y ω, Z ω)) = condEntropy μ X (fun ω => (Z ω, Y ω)) :=
    condEntropy_comp_equiv_right μ X (fun ω => (Z ω, Y ω)) (Equiv.prodComm γ β)
  rw [hswap, condEntropy_eq_sum_condOn, condEntropy_pair_partition_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
/-- Symmetry of conditional mutual information: `I(X : Y | Z) = I(Y : X | Z)`. -/
theorem condMutualInfo_symm {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z = condMutualInfo μ Y X Z := by
  rw [condMutualInfo_eq_sum_condOn, condMutualInfo_eq_sum_condOn]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> [rw [mutualInfo_symm]; rfl]
/-- `I(X : Y) ≤ H(Y)`. -/
theorem mutualInfo_le_entropy_right {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y ≤ entropy μ Y := by
  rw [mutualInfo_symm]; unfold mutualInfo; linarith [condEntropy_nonneg μ Y X]
/-- `I(X : Y | Z) ≤ H(Y)`. -/
theorem condMutualInfo_le_entropy_mid {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z ≤ entropy μ Y := by
  rw [condMutualInfo_symm]; unfold condMutualInfo
  linarith [condEntropy_le_entropy μ Y Z, condEntropy_nonneg μ Y (fun ω => (X ω, Z ω))]
/-- Chain rule for mutual information: `I(X : (Y, Z)) = I(X : Z) + I(X : Y | Z)`. -/
theorem mutualInfo_pair_right_chain {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    mutualInfo μ X (fun ω => (Y ω, Z ω)) = mutualInfo μ X Z + condMutualInfo μ X Y Z := by
  unfold mutualInfo condMutualInfo; ring

/-- Mutual information equals `D_KL(P_{X,Y} ‖ P_X × P_Y)`. -/
theorem mutualInfo_eq_klDiv2_prod {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = klDiv2 (μ.map (fun ω => (X ω, Y ω))) (prodDist (μ.map X) (μ.map Y)) := by
  unfold mutualInfo; rw [condEntropy_eq_entropy_pair_sub]
  let P := (μ.map (fun ω => (X ω, Y ω))).prob
  let P₁ := (μ.map X).prob
  let P₂ := (μ.map Y).prob
  have hrew : klDiv2 (μ.map (fun ω => (X ω, Y ω))) (prodDist (μ.map X) (μ.map Y)) =
      (∑ p : α × β, -P p * log2 (P₁ p.1)) + (∑ p : α × β, -P p * log2 (P₂ p.2)) -
        entropy μ (fun ω => (X ω, Y ω)) := by
    unfold klDiv2 prodDist entropy entropyOf; dsimp only
    have hpt : ∀ p : α × β,
        (if P p ≤ 0 then 0 else P p * log2 (P p / (P₁ p.1 * P₂ p.2))) =
          (-P p * log2 (P₁ p.1)) + (-P p * log2 (P₂ p.2)) - negMulLog2 (P p) := fun p => by
      by_cases hp : 0 < P p
      · have h1 : 0 < P₁ p.1 := lt_of_lt_of_le hp (FinDist.map_pair_le_fst μ X Y p.1 p.2)
        have h2 : 0 < P₂ p.2 := lt_of_lt_of_le hp (FinDist.map_pair_le_snd μ X Y p.1 p.2)
        simp only [not_le.mpr hp, ite_false, log2_div (ne_of_gt hp) (ne_of_gt (mul_pos h1 h2)),
          log2_mul (ne_of_gt h1) (ne_of_gt h2)]
        unfold negMulLog2; simp only [not_le.mpr hp, ite_false]; ring
      · have hzp : P p = 0 := le_antisymm (not_lt.mp hp) ((μ.map _).nonneg p)
        simp only [hzp, le_refl, ↓reduceIte, neg_zero, zero_mul, add_zero, negMulLog2_zero, sub_zero]
    rw [Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum1 : (∑ p : α × β, -P p * log2 (P₁ p.1)) = entropy μ X := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only; rw [← Finset.sum_mul, Finset.sum_neg_distrib, FinDist.map_pair_fst μ X Y a]
    change -P₁ a * log2 (P₁ a) = negMulLog2 (P₁ a)
    by_cases ha : P₁ a ≤ 0
    · have ha0 : P₁ a = 0 := le_antisymm ha ((μ.map X).nonneg a); simp [ha0]
    · unfold negMulLog2; simp only [ha, ite_false]
  have hsum2 : (∑ p : α × β, -P p * log2 (P₂ p.2)) = entropy μ Y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only; rw [← Finset.sum_mul, Finset.sum_neg_distrib, FinDist.map_pair_snd μ X Y b]
    change -P₂ b * log2 (P₂ b) = negMulLog2 (P₂ b)
    by_cases hb : P₂ b ≤ 0
    · have hb0 : P₂ b = 0 := le_antisymm hb ((μ.map Y).nonneg b); simp [hb0]
    · unfold negMulLog2; simp only [hb, ite_false]
  rw [hrew, hsum1, hsum2]; ring

/-- Mutual information equals `E_A[D_KL(Π_A ‖ Π)]`. -/
theorem mutualInfo_eq_expect_klDiv2 {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) :
    mutualInfo μ A B = ∑ a : α,
      if ha : 0 < (μ.map A).prob a then
        (μ.map A).prob a * klDiv2 ((μ.condOn A a ha).map B) (μ.map B)
      else 0 := by
  rw [mutualInfo_eq_klDiv2_prod]; unfold klDiv2 prodDist; dsimp only; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : 0 < (μ.map A).prob a
  · simp only [ha, ↓reduceDIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_condOn_snd_prob μ A B a ha b]
    by_cases hp : (μ.map (fun ω => (A ω, B ω))).prob (a, b) ≤ 0
    · simp [le_antisymm hp ((μ.map _).nonneg (a, b))]
    · have hp_pos : 0 < (μ.map (fun ω => (A ω, B ω))).prob (a, b) := not_le.mp hp
      simp only [not_le.mpr hp_pos, not_le.mpr (div_pos hp_pos ha), ite_false,
        div_div, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
  · have ha0 : (μ.map A).prob a = 0 := le_antisymm (not_lt.mp ha) ((μ.map A).nonneg a)
    simp only [ha, ↓reduceDIte]
    exact Finset.sum_eq_zero fun b _ => by
      simp [le_antisymm (ha0 ▸ FinDist.map_pair_le_fst μ A B a b) ((μ.map _).nonneg (a, b))]

/-- Independent random variables have zero mutual information. -/
theorem mutualInfo_eq_zero_of_isIndep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (hind : IsIndep μ X Y) : mutualInfo μ X Y = 0 := by
  rw [mutualInfo_eq_klDiv2_prod]; unfold klDiv2 prodDist; dsimp only
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [hind p.1 p.2]; split_ifs with hp
  · rfl
  · rw [div_self (not_le.mp hp).ne', log2_one, mul_zero]

/-- Exact entropy additivity for a pair of independent random variables. -/
theorem entropy_pair_of_isIndep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (hind : IsIndep μ X Y) :
    entropy μ (fun ω => (X ω, Y ω)) = entropy μ X + entropy μ Y := by
  have h0 := mutualInfo_eq_zero_of_isIndep μ X Y hind
  unfold mutualInfo at h0; rw [condEntropy_eq_entropy_pair_sub] at h0; linarith

/-- Exact entropy additivity for `piDist`: `H(X₁, ..., X_m) = ∑ j, H(X_j)`. -/
theorem entropyOf_piDist {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ν : Fin m → FinDist α) :
    entropyOf (piDist ν) = ∑ j : Fin m, entropyOf (ν j) := by
  induction m with
  | zero =>
      have hle : entropyOf (piDist ν) ≤ log2 (Fintype.card (Fin 0 → α) : ℝ) := by
        simpa [entropy, FinDist.map_id] using entropy_le_log2_fintype_card (piDist ν) id
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, log2_one,
        Finset.univ_eq_empty, Finset.sum_empty] at hle ⊢
      exact le_antisymm hle (entropyOf_nonneg _)
  | succ k ih =>
      let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
        { toFun := fun f => (f 0, fun j => f j.succ), invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun _ => Prod.ext rfl (funext fun _ => rfl) }
      have hmap : (piDist ν).map e = prodDist (ν 0) (piDist (fun j => ν j.succ)) := by
        ext ⟨a, rest⟩; unfold FinDist.map prodDist piDist; dsimp only [e]
        rw [Finset.sum_eq_single (Fin.cons a rest)]
        · simp [Fin.prod_univ_succ]
        · intro y _ hne
          simp [show (y 0, fun j => y j.succ) ≠ (a, rest) from fun h => hne (e.injective h)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have htail : (piDist ν).map (fun x (j : Fin k) => x j.succ) = piDist (fun j => ν j.succ) := by
        change (piDist ν).map (Prod.snd ∘ e) = _; rw [← map_comp_dist, hmap, map_snd_prodDist]
      have hind : IsIndep (piDist ν) (fun x => x 0) (fun x (j : Fin k) => x j.succ) := fun a rest => by
        have hj : ((piDist ν).map e).prob (a, rest) =
            (ν 0).prob a * (piDist (fun j => ν j.succ)).prob rest := by rw [hmap]; rfl
        rw [map_eval_piDist ν 0, htail]; exact hj
      have hent : entropyOf (piDist ν) = entropy (piDist ν) e := by
        have h0 : entropy (piDist ν) id = entropyOf (piDist ν) := by unfold entropy; simp
        rw [← h0]; exact (entropy_comp_equiv (piDist ν) id e).symm
      rw [hent]; change entropy (piDist ν) (fun x => (x 0, fun j : Fin k => x j.succ)) = _
      rw [entropy_pair_of_isIndep _ _ _ hind]
      have h1 : entropy (piDist ν) (fun x => x 0) = entropyOf (ν 0) := by
        unfold entropy; rw [map_eval_piDist ν 0]
      have h2 : entropy (piDist ν) (fun x (j : Fin k) => x j.succ) =
          entropyOf (piDist (fun j : Fin k => ν j.succ)) := by unfold entropy; rw [htail]
      rw [h1, h2, ih (fun j => ν j.succ), Fin.sum_univ_succ]

/-- **Unconditional Superadditivity of Mutual Information:**
If `X : Ω → (Fin m → α)` has product marginal `piDist ν`, then `∑ j, I(X_j : M) ≤ I(X : M)`. -/
theorem sum_mutualInfo_le_of_pi_marginal {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {m : ℕ} (μ : FinDist Ω)
    (X : Ω → Fin m → α) (M : Ω → β) (ν : Fin m → FinDist α)
    (hpi : μ.map X = piDist ν) :
    ∑ j : Fin m, mutualInfo μ (fun ω => X ω j) M ≤ mutualInfo μ X M := by
  have hX : entropy μ X = ∑ j : Fin m, entropy μ (fun ω => X ω j) := by
    unfold entropy; rw [hpi, entropyOf_piDist]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm; change entropyOf (μ.map ((fun x : Fin m → α => x j) ∘ X)) = entropyOf (ν j)
    rw [← map_comp_dist, hpi, map_eval_piDist]
  have hcond := condEntropy_pi_le_sum m μ X M
  unfold mutualInfo; rw [Finset.sum_sub_distrib, ← hX]; linarith

/-- **Conditional Superadditivity of Mutual Information (`Cha07` Eq. (8)):**
If `X : Ω → (Fin m → α)` is independent of `Z` and has product marginal `piDist ν`, then
`∑ j, I(X_j : M | Z) ≤ I(X : M | Z)`. -/
theorem sum_condMutualInfo_le_of_indep_pi {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] {m : ℕ} (μ : FinDist Ω)
    (X : Ω → Fin m → α) (M : Ω → β) (Z : Ω → γ) (ν : Fin m → FinDist α)
    (hpi : μ.map X = piDist ν) (hind : IsIndep μ X Z) :
    ∑ j : Fin m, condMutualInfo μ (fun ω => X ω j) M Z ≤ condMutualInfo μ X M Z := by
  rw [condMutualInfo_eq_sum_condOn]; simp_rw [condMutualInfo_eq_sum_condOn]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_; split_ifs with hz
  · rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hz.le
    refine sum_mutualInfo_le_of_pi_marginal (μ.condOn Z z hz) X M ν ?_
    ext x; rw [FinDist.map_condOn_prob μ X Z z hz x, hind x z, mul_div_cancel_right₀ _ hz.ne', hpi]
  · simp

end DistAndInfo

/-! ## Section 2: Message Elimination (`Lemma 8`) -/

section Lemma8

/-- **`Cha07` `Lemma 8` (Message Elimination, p. 7):**
If `A ⊥ B` under `μ` and `f : α × β × γ → [0, 1]`, there exists `g : β → γ` such that
`E[f(A, B, g(B))] ≤ E[f(A, B, C)] + √((ln 2 / 2) · I(A : C | B))`. -/
theorem cha07_lemma8_message_elim {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty γ]
    (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (hind : IsIndep μ A B) (f : α × β × γ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∃ g : β → γ, expect μ (fun ω => f (A ω, B ω, g (B ω))) ≤
      expect μ (fun ω => f (A ω, B ω, C ω)) +
        Real.sqrt ((Real.log 2 / 2) * condMutualInfo μ A C B) := by
  let P0 : FinDist (α × β × γ) := μ.map (fun ω => (A ω, (B ω, C ω)))
  let P1 : FinDist (α × β × γ) := prodDist (μ.map A) (μ.map (fun ω => (B ω, C ω)))
  have hsupp : ∀ p : α × β × γ, 0 < P0.prob p → 0 < P1.prob p := fun p hp =>
    mul_pos (lt_of_lt_of_le hp (FinDist.map_pair_le_fst μ A (fun ω => (B ω, C ω)) p.1 p.2))
      (lt_of_lt_of_le hp (FinDist.map_pair_le_snd μ A (fun ω => (B ω, C ω)) p.1 p.2))
  have hkl : klDiv2 P0 P1 = condMutualInfo μ A C B := by
    have hmi := mutualInfo_eq_klDiv2_prod μ A (fun ω => (B ω, C ω))
    have hswap : mutualInfo μ A (fun ω => (B ω, C ω)) = mutualInfo μ A (fun ω => (C ω, B ω)) := by
      unfold mutualInfo
      exact congrArg (entropy μ A - ·)
        (condEntropy_comp_equiv_right μ A (fun ω => (B ω, C ω)) (Equiv.prodComm β γ)).symm
    linarith [mutualInfo_pair_right_chain μ A C B, mutualInfo_eq_zero_of_isIndep μ A B hind]
  have hpin := cha07_fact7_pinsker P0 P1 hsupp; rw [hkl] at hpin
  have hexp_diff := expect_sub_le_half_l1 P1 P0 hf0 hf1; rw [l1DistFin_symm] at hexp_diff
  have hsqrt : (1 / 2) * l1DistFin P0 P1 ≤ Real.sqrt ((Real.log 2 / 2) * condMutualInfo μ A C B) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hP0_eq : expect P0 f = expect μ (fun ω => f (A ω, B ω, C ω)) := expect_map μ _ f
  have hP1_le : expect P1 f ≤ expect μ (fun ω => f (A ω, B ω, C ω)) +
      Real.sqrt ((Real.log 2 / 2) * condMutualInfo μ A C B) := by linarith [(abs_le.mp hexp_diff).2]
  have hmin : ∀ b : β, ∃ c₀ : γ, ∀ c : γ,
      (∑ a : α, (μ.map A).prob a * f (a, b, c₀)) ≤ ∑ a : α, (μ.map A).prob a * f (a, b, c) := fun b =>
    let ⟨c₀, _, hc₀⟩ := Finset.exists_min_image Finset.univ
      (fun c => ∑ a : α, (μ.map A).prob a * f (a, b, c)) Finset.univ_nonempty
    ⟨c₀, fun c => hc₀ c (Finset.mem_univ c)⟩
  choose g hg using hmin; refine ⟨g, le_trans ?_ hP1_le⟩
  have hL : expect μ (fun ω => f (A ω, B ω, g (B ω))) =
      ∑ b : β, (μ.map B).prob b * ∑ a : α, (μ.map A).prob a * f (a, b, g b) := by
    rw [← expect_map μ (fun ω => (A ω, B ω)) (fun p => f (p.1, p.2, g p.2))]
    unfold expect; rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hind a b]; ring
  have hR : expect P1 f = ∑ b : β, ∑ c : γ, (μ.map (fun ω => (B ω, C ω))).prob (b, c) *
      ∑ a : α, (μ.map A).prob a * f (a, b, c) := by
    unfold expect P1 prodDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR]; refine Finset.sum_le_sum fun b _ => ?_
  calc (μ.map B).prob b * ∑ a : α, (μ.map A).prob a * f (a, b, g b)
      = ∑ c : γ, (μ.map (fun ω => (B ω, C ω))).prob (b, c) * ∑ a : α, (μ.map A).prob a * f (a, b, g b) := by
          rw [← Finset.sum_mul, FinDist.map_pair_fst μ B C b]
    _ ≤ ∑ c : γ, (μ.map (fun ω => (B ω, C ω))).prob (b, c) * ∑ a : α, (μ.map A).prob a * f (a, b, c) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hg b c) ((μ.map _).nonneg (b, c))

/-- Unconditional corollary of `Lemma 8` (`B = Unit`), avoiding any product-distribution
assumption on `A` and `C`, with the simplified `√I(A : C)` upper bound (`ln 2 / 2 < 1`). -/
theorem cha07_lemma8_uncond {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] [Nonempty γ]
    (μ : FinDist Ω) (A : Ω → α) (C : Ω → γ) (f : α × γ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∃ c₀ : γ, expect μ (fun ω => f (A ω, c₀)) ≤
      expect μ (fun ω => f (A ω, C ω)) + Real.sqrt (mutualInfo μ A C) := by
  have hind : IsIndep μ A (fun _ : Ω => ()) := fun a _ => by
    have h1 : (μ.map (fun _ : Ω => ())).prob () = 1 := by simpa using (μ.map (fun _ : Ω => ())).sum_one
    have h2 : (μ.map (fun ω => (A ω, ()))).prob (a, ()) = (μ.map A).prob a := by unfold FinDist.map; simp
    rw [h1, h2, mul_one]
  obtain ⟨g, hg⟩ := cha07_lemma8_message_elim μ A (fun _ => ()) C hind
    (fun p => f (p.1, p.2.2)) (fun p => hf0 (p.1, p.2.2)) (fun p => hf1 (p.1, p.2.2))
  refine ⟨g (), le_trans hg ?_⟩
  have hcm : condMutualInfo μ A C (fun _ => ()) = mutualInfo μ A C := by
    unfold condMutualInfo mutualInfo
    have h1 : condEntropy μ A (fun _ => ()) = entropy μ A := by
      rw [condEntropy_eq_entropy_pair_sub]
      have heu : entropy μ (fun _ : Ω => ()) = 0 :=
        le_antisymm (by simpa using entropy_le_log2_fintype_card μ (fun _ : Ω => ())) (entropy_nonneg _ _)
      have hep : entropy μ A = entropy μ (fun ω => (A ω, ())) :=
        entropy_comp_equiv μ (fun ω => (A ω, ())) (Equiv.prodPUnit α)
      linarith
    have h2 : condEntropy μ A C = condEntropy μ A (fun ω => (C ω, ())) :=
      condEntropy_comp_equiv_right μ A (fun ω => (C ω, ())) (Equiv.prodPUnit γ)
    rw [h1, ← h2]
  rw [hcm]
  linarith [Real.sqrt_le_sqrt (show (Real.log 2 / 2) * mutualInfo μ A C ≤ mutualInfo μ A C by
    nlinarith [log_two_lt_one, mutualInfo_nonneg μ A C])]

end Lemma8

/-! ## Section 3: Finite Rejection-Sampling Compression (`Lemma 9` / `Theorem 18`, `[Cha07-E1]`) -/

section Lemma9AndTheorem18

private theorem truncated_geom_expect (σ : ℝ) (hσ : σ ≠ 0) :
    ∀ M : ℕ, (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * (1 - σ) ^ k * σ) +
      ((M + 1 : ℕ) : ℝ) * (1 - σ) ^ M = (1 - (1 - σ) ^ (M + 1)) / σ
  | 0 => by simp [div_self hσ]
  | M + 1 => by
      rw [Finset.sum_range_succ, add_assoc]
      have hc : ((M + 1 : ℕ) : ℝ) * (1 - σ) ^ M * σ + ((M + 2 : ℕ) : ℝ) * (1 - σ) ^ (M + 1) =
          ((M + 1 : ℕ) : ℝ) * (1 - σ) ^ M + (1 - σ) ^ (M + 1) := by push_cast; ring
      rw [hc, ← add_assoc, truncated_geom_expect σ hσ M]; field_simp [hσ]; ring

private theorem truncated_geom_sum (σ : ℝ) :
    ∀ M : ℕ, (∑ k ∈ Finset.range M, (1 - σ) ^ k * σ) + (1 - σ) ^ M = 1
  | 0 => by simp
  | M + 1 => by
      rw [Finset.sum_range_succ, add_assoc]
      have hc : (1 - σ) ^ M * σ + (1 - σ) ^ (M + 1) = (1 - σ) ^ M := by ring
      rw [hc, truncated_geom_sum σ M]

private theorem sum_mul_log_le_log_sum {ι : Type*} [Fintype ι] (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hv : ∀ i, 0 < v i) :
    ∑ i, w i * Real.log (v i) ≤ Real.log (∑ i, w i * v i) := by
  set E : ℝ := ∑ i, w i * v i
  have hE_pos : 0 < E := by
    have hex : ∃ i₀, 0 < w i₀ := by
      by_contra h0; push Not at h0
      have hs : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hi₀ (hv i₀))
      (Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (hv i).le) (Finset.mem_univ i₀))
  have hstep : ∑ i, w i * (Real.log (v i) - Real.log E) ≤ 0 := calc
    ∑ i, w i * (Real.log (v i) - Real.log E) = ∑ i, w i * Real.log (v i / E) :=
      Finset.sum_congr rfl fun i _ => by rw [Real.log_div (hv i).ne' hE_pos.ne']
    _ ≤ ∑ i, w i * (v i / E - 1) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hv i) hE_pos)) (hw i)
    _ = (∑ i, w i * v i) / E - ∑ i, w i := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, Finset.sum_div]
    _ = 0 := by rw [div_self hE_pos.ne', hsum, sub_self]
  have hr : ∑ i, w i * (Real.log (v i) - Real.log E) = (∑ i, w i * Real.log (v i)) - Real.log E := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith

/-- Zero-`MeasureTheory` finite Markov + Jensen bound for the truncated geometric loop:
for `σ ∈ (0, 1]`, `λ > 0`, and `M = ⌊2^λ⌋`, `(1 - σ)^M ≤ (-log₂ σ) / λ`. -/
theorem pow_one_sub_floor_le_neg_log2_div {σ lam : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hlam : 0 < lam) :
    (1 - σ) ^ Nat.floor ((2 : ℝ) ^ lam) ≤ (-log2 σ) / lam := by
  set M : ℕ := Nat.floor ((2 : ℝ) ^ lam)
  have hM_gt : (2 : ℝ) ^ lam < (M : ℝ) + 1 := Nat.lt_floor_add_one ((2 : ℝ) ^ lam)
  have hlam_lt : lam < log2 ((M : ℝ) + 1) := by
    have hlog2_rpow : log2 ((2 : ℝ) ^ lam) = lam := by
      unfold log2; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact mul_div_cancel_right₀ lam log_two_ne_zero
    have hdiv := div_lt_div_of_pos_right
      (Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) lam) hM_gt) log_two_pos
    unfold log2 at hlog2_rpow ⊢; linarith
  have h1ms_nn : 0 ≤ 1 - σ := by linarith
  let w : Fin (M + 1) → ℝ := fun k => if k.val < M then (1 - σ) ^ k.val * σ else (1 - σ) ^ M
  let v : Fin (M + 1) → ℝ := fun k => (k.val : ℝ) + 1
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by dsimp only [w]; split_ifs <;> positivity
  have hv_pos : ∀ k, 0 < v k := fun k => by dsimp only [v]; positivity
  have hw_sum : ∑ k : Fin (M + 1), w k = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ k : Fin M, w k.castSucc = ∑ k ∈ Finset.range M, (1 - σ) ^ k * σ := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (1 - σ) ^ k * σ) M]
      exact Finset.sum_congr rfl fun k _ => by simp [w, k.isLt]
    rw [hinit]; simp only [w, Fin.val_last, lt_self_iff_false, ↓reduceIte]; exact truncated_geom_sum σ M
  have hExp_eq : ∑ k : Fin (M + 1), w k * v k = (1 - (1 - σ) ^ (M + 1)) / σ := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ k : Fin M, w k.castSucc * v k.castSucc =
        ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * (1 - σ) ^ k * σ := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℕ) : ℝ) * (1 - σ) ^ k * σ) M]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [w, v, Fin.val_castSucc, k.isLt, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    rw [hinit]; simp only [w, v, Fin.val_last, lt_self_iff_false, ↓reduceIte]
    rw [show (1 - σ) ^ M * ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) * (1 - σ) ^ M by push_cast; ring,
      truncated_geom_expect σ hσ0.ne' M]
  have hExp_pos : 0 < (1 - (1 - σ) ^ (M + 1)) / σ := div_pos (by
    rcases h1ms_nn.eq_or_lt with h0 | _
    · rw [← h0, zero_pow (Nat.succ_ne_zero M)]; norm_num
    · have hp : (1 - σ) ^ (M + 1) < 1 := pow_lt_one₀ h1ms_nn (by linarith) (Nat.succ_ne_zero M)
      linarith) hσ0
  have hExp_le : (1 - (1 - σ) ^ (M + 1)) / σ ≤ σ⁻¹ := by
    rw [div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right
      (show 1 - (1 - σ) ^ (M + 1) ≤ 1 by linarith [pow_nonneg h1ms_nn (M + 1)]) (inv_nonneg.mpr hσ0.le)
  have hmarkov : (1 - σ) ^ M * Real.log ((M : ℝ) + 1) ≤ ∑ k : Fin (M + 1), w k * Real.log (v k) := by
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin (M + 1))), 0 ≤ w k * Real.log (v k) := fun k _ =>
      mul_nonneg (hw_nn k) (Real.log_nonneg (by dsimp only [v]; linarith [Nat.cast_nonneg (α := ℝ) k.val]))
    simpa [w, v] using Finset.single_le_sum hnn (Finset.mem_univ (Fin.last M))
  have hlog_bound : (1 - σ) ^ M * Real.log ((M : ℝ) + 1) ≤ Real.log σ⁻¹ :=
    le_trans hmarkov (le_trans (sum_mul_log_le_log_sum w v hw_nn hw_sum hv_pos)
      (by rw [hExp_eq]; exact Real.log_le_log hExp_pos hExp_le))
  have hdiv2 : (1 - σ) ^ M * log2 ((M : ℝ) + 1) ≤ -log2 σ := by
    have h := div_le_div_of_nonneg_right hlog_bound log_two_pos.le; rw [mul_div_assoc] at h
    rwa [show Real.log σ⁻¹ / Real.log 2 = -log2 σ by unfold log2; rw [Real.log_inv, neg_div]] at h
  exact (le_div_iff₀ hlam).mpr (le_trans (mul_le_mul_of_nonneg_left hlam_lt.le (pow_nonneg h1ms_nn M)) hdiv2)

private theorem klDiv2_ge_threshold_tail {β : Type*} [Fintype β]
    (Pa P : FinDist β) (hsupp : ∀ b, 0 < Pa.prob b → 0 < P.prob b)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ b ∈ Finset.univ.filter (fun b : β => P.prob b < ρ * Pa.prob b), Pa.prob b) *
      (-log2 ρ - log2 (Real.exp 1)) ≤ klDiv2 Pa P := by
  let T : Finset β := Finset.univ.filter (fun b : β => P.prob b < ρ * Pa.prob b)
  let S : Finset β := Finset.univ.filter (fun b : β => ¬ P.prob b < ρ * Pa.prob b)
  have hsplit : klDiv2 Pa P =
      (∑ b ∈ S, if Pa.prob b ≤ 0 then 0 else Pa.prob b * log2 (Pa.prob b / P.prob b)) +
      (∑ b ∈ T, if Pa.prob b ≤ 0 then 0 else Pa.prob b * log2 (Pa.prob b / P.prob b)) := by
    unfold klDiv2; rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β => P.prob b < ρ * Pa.prob b) _).symm
  have hS : (∑ b ∈ S, Pa.prob b - ∑ b ∈ S, P.prob b) / Real.log 2 ≤
      ∑ b ∈ S, if Pa.prob b ≤ 0 then 0 else Pa.prob b * log2 (Pa.prob b / P.prob b) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]; refine Finset.sum_le_sum fun b _ => ?_
    by_cases hpa : Pa.prob b ≤ 0
    · have h0 : Pa.prob b = 0 := le_antisymm hpa (Pa.nonneg b)
      simp only [hpa, ↓reduceIte]; rw [h0, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.nonneg b)) log_two_pos.le
    · have hpa_pos : 0 < Pa.prob b := not_le.mp hpa
      have hp_pos : 0 < P.prob b := hsupp b hpa_pos
      have hmul : Pa.prob b * Real.log (P.prob b / Pa.prob b) ≤ P.prob b - Pa.prob b := calc
        Pa.prob b * Real.log (P.prob b / Pa.prob b) ≤ Pa.prob b * (P.prob b / Pa.prob b - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp_pos hpa_pos)) hpa_pos.le
        _ = P.prob b - Pa.prob b := by field_simp [hpa_pos.ne']
      rw [show Real.log (P.prob b / Pa.prob b) = -Real.log (Pa.prob b / P.prob b) by
        rw [← Real.log_inv (Pa.prob b / P.prob b), inv_div], mul_neg] at hmul
      simp only [hpa, ↓reduceIte]; unfold log2; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le
  have hT : (∑ b ∈ T, Pa.prob b) * (-log2 ρ) ≤
      ∑ b ∈ T, if Pa.prob b ≤ 0 then 0 else Pa.prob b * log2 (Pa.prob b / P.prob b) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun b hb => ?_
    have hlt : P.prob b < ρ * Pa.prob b := (Finset.mem_filter.mp hb).2
    have hpa_pos : 0 < Pa.prob b := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) (Pa.nonneg b), mul_zero] at hlt; linarith [P.nonneg b]
    have hp_pos : 0 < P.prob b := hsupp b hpa_pos
    simp only [not_le.mpr hpa_pos, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ hpa_pos.le
    have hrat : ρ⁻¹ ≤ Pa.prob b / P.prob b := by rw [inv_eq_one_div, div_le_div_iff₀ hρ hp_pos]; linarith
    simpa [log2_inv] using log2_le_log2 (inv_pos.mpr hρ) hrat
  have hS_sum : ∑ b ∈ S, Pa.prob b = 1 - ∑ b ∈ T, Pa.prob b := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β => P.prob b < ρ * Pa.prob b) Pa.prob
    rw [Pa.sum_one] at h; linarith
  have hPS_le : ∑ b ∈ S, P.prob b ≤ 1 := le_trans (Finset.sum_le_univ_sum_of_nonneg P.nonneg) P.sum_one.le
  have hS_lower : -(∑ b ∈ T, Pa.prob b) * log2 (Real.exp 1) ≤
      (∑ b ∈ S, Pa.prob b - ∑ b ∈ S, P.prob b) / Real.log 2 := by
    rw [hS_sum, show log2 (Real.exp 1) = (Real.log 2)⁻¹ by unfold log2; rw [Real.log_exp, one_div],
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr log_two_pos.le)
  rw [hsplit]; linarith

private theorem list_getD_diff_sum (ts : List ℝ) :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, (ts.getD (i + 1) 0 - ts.getD i 0)) =
      ts.getD m 0 - ts.getD 0 0
  | 0 => by simp
  | r + 1 => by rw [Finset.sum_range_succ, list_getD_diff_sum ts r]; ring

private theorem exists_finite_threshold_dist {γ : Type*} [Fintype γ]
    (q : γ → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    ∃ (K : ℕ) (U : FinDist (Fin K)) (acc : γ → Fin K → Bool),
      ∀ x : γ, (∑ i : Fin K, if acc x i = true then U.prob i else 0) = q x := by
  classical
  let T : Finset ℝ := insert (0 : ℝ) (insert (1 : ℝ) (Finset.univ.image q))
  let ts : List ℝ := T.sort (· ≤ ·)
  have hnd : ts.Nodup := T.sort_nodup (· ≤ ·)
  have hsorted : ts.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
  have hmem : ∀ r : ℝ, r ∈ ts ↔ r ∈ T := fun r => T.mem_sort (· ≤ ·)
  have hbounds : ∀ r ∈ ts, 0 ≤ r ∧ r ≤ 1 := fun r hr => by
    have hrT := (hmem r).mp hr
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hrT
    rcases hrT with rfl | rfl | ⟨x, rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨hq0 x, hq1 x⟩
  have hlen_ge : 2 ≤ ts.length := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T := fun r hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> [exact Finset.mem_insert_self _ _;
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)]
    simpa [ts, Finset.length_sort] using le_trans (by norm_num : 2 ≤ ({0, 1} : Finset ℝ).card)
      (Finset.card_le_card hsub)
  set K : ℕ := ts.length - 1
  have hget : ∀ i : ℕ, (hi : i < ts.length) → ts.getD i 0 = ts[i]'hi := fun i hi => by simp [List.getD, hi]
  have hmono : ∀ i j : ℕ, (hi : i < ts.length) → (hj : j < ts.length) → i ≤ j → ts[i] ≤ ts[j] :=
    fun i j hi hj hij => hij.eq_or_lt.elim (fun h => h ▸ le_rfl) (List.pairwise_iff_getElem.mp hsorted i j hi hj)
  have hstrict : ∀ i j : ℕ, (hi : i < ts.length) → (hj : j < ts.length) → i < j → ts[i] < ts[j] :=
    fun i j hi hj hlt => lt_of_le_of_ne (hmono i j hi hj hlt.le) fun heq => by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  have hfirst : ts.getD 0 0 = 0 := by
    obtain ⟨j, hj, h0eq⟩ := List.getElem_of_mem ((hmem 0).mpr (Finset.mem_insert_self _ _))
    rw [hget 0 (by omega)]
    linarith [hmono 0 j (by omega) hj (Nat.zero_le j), (hbounds (ts[0]'(by omega)) (List.getElem_mem _)).1]
  have hlast : ts.getD K 0 = 1 := by
    obtain ⟨j, hj, h1eq⟩ :=
      List.getElem_of_mem ((hmem 1).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    rw [hget K (by omega)]
    linarith [hmono j K hj (by omega) (by omega), (hbounds (ts[K]'(by omega)) (List.getElem_mem _)).2]
  let U : FinDist (Fin K) :=
    { prob := fun i => ts.getD (i.val + 1) 0 - ts.getD i.val 0
      nonneg := fun i => by
        rw [hget (i.val + 1) (by omega), hget i.val (by omega)]
        exact sub_nonneg.mpr (hmono i.val (i.val + 1) (by omega) (by omega) (Nat.le_succ _))
      sum_one := by
        rw [Fin.sum_univ_eq_sum_range (fun i => ts.getD (i + 1) 0 - ts.getD i 0) K,
          list_getD_diff_sum ts K, hlast, hfirst, sub_zero] }
  let acc : γ → Fin K → Bool := fun x i => decide (ts.getD (i.val + 1) 0 ≤ q x)
  refine ⟨K, U, acc, fun x => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((hmem (q x)).mpr
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ x)))))
  have hrew : (∑ i : Fin K, if acc x i = true then U.prob i else 0) =
      ∑ i ∈ Finset.range K, if i < j then ts.getD (i + 1) 0 - ts.getD i 0 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < j then ts.getD (i + 1) 0 - ts.getD i 0 else 0) K]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : acc x i = true ↔ i.val < j := by
      simp only [acc, decide_eq_true_eq, hget (i.val + 1) (by omega), ← hjeq]
      exact ⟨fun hle => by by_contra hge; linarith [hstrict j (i.val + 1) hj (by omega) (by omega)],
        fun hlt => hmono (i.val + 1) j (by omega) hj (by omega)⟩
    by_cases hij : i.val < j <;> [simp [hiff.mpr hij, hij, U];
      simp [show acc x i ≠ true from fun ht => hij (hiff.mp ht), hij]]
  rw [hrew, ← Finset.sum_subset (Finset.range_mono (by omega : j ≤ K))]
  · rw [show (∑ i ∈ Finset.range j, if i < j then ts.getD (i + 1) 0 - ts.getD i 0 else 0) =
        ∑ i ∈ Finset.range j, (ts.getD (i + 1) 0 - ts.getD i 0) from
      Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi],
      list_getD_diff_sum ts j, hget j hj, hjeq, hfirst, sub_zero]
  · intro i _ hni; simp only [Finset.mem_range] at hni; simp [hni]

private def findAccept {β ι : Type*} (acc : β → ι → Bool) :
    ∀ {m : ℕ}, (Fin m → β × ι) → Option β
  | 0, _ => none
  | _ + 1, s => if acc (s 0).1 (s 0).2 then some (s 0).1 else findAccept acc (fun t => s t.succ)

private theorem findAccept_mem {β ι : Type*} (acc : β → ι → Bool) :
    ∀ {m : ℕ} (s : Fin m → β × ι) {b : β}, findAccept acc s = some b → ∃ t : Fin m, (s t).1 = b
  | 0, _, _, h => by simp [findAccept] at h
  | _ + 1, s, b, h => by
      dsimp only [findAccept] at h; split_ifs at h
      · exact ⟨0, Option.some.inj h⟩
      · obtain ⟨t, ht⟩ := findAccept_mem acc (fun t => s t.succ) h; exact ⟨t.succ, ht⟩

private theorem findAccept_probs {β ι : Type*} [Fintype β] [Fintype ι] [DecidableEq β]
    (Step : FinDist (β × ι)) (acc : β → ι → Bool) :
    ∀ m : ℕ,
      let σ : ℝ := ∑ p : β × ι, if acc p.1 p.2 = true then Step.prob p else 0
      (∀ b : β,
        (∑ s : Fin m → β × ι,
          if findAccept acc s = some b then (piDist (fun _ : Fin m => Step)).prob s else 0) * σ =
          (1 - (1 - σ) ^ m) * (∑ u : ι, if acc b u = true then Step.prob (b, u) else 0)) ∧
      (∑ s : Fin m → β × ι,
        if findAccept acc s = none then (piDist (fun _ : Fin m => Step)).prob s else 0) =
        (1 - σ) ^ m
  | 0 => by simp [findAccept, piDist]
  | m + 1 => by
      dsimp only; set σ : ℝ := ∑ p : β × ι, if acc p.1 p.2 = true then Step.prob p else 0
      have ih := findAccept_probs Step acc m; dsimp only at ih
      let e : (Fin (m + 1) → β × ι) ≃ (β × ι) × (Fin m → β × ι) :=
        { toFun := fun s => (s 0, fun t => s t.succ), invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun s => funext fun t => Fin.cases rfl (fun _ => rfl) t
          right_inv := fun _ => Prod.ext rfl (funext fun _ => rfl) }
      have hpr : ∀ p : (β × ι) × (Fin m → β × ι),
          (piDist (fun _ : Fin (m + 1) => Step)).prob (e.symm p) =
            Step.prob p.1 * (piDist (fun _ : Fin m => Step)).prob p.2 := fun p => by
        unfold piDist; dsimp only [e]; rw [Fin.prod_univ_succ]; simp
      have h1ms : (∑ x : β × ι, if acc x.1 x.2 = false then Step.prob x else 0) = 1 - σ := by
        have hc : (∑ x : β × ι, if acc x.1 x.2 = false then Step.prob x else 0) + σ = 1 := by
          dsimp only [σ]; rw [← Finset.sum_add_distrib]
          have hpt : ∀ x : β × ι, (if acc x.1 x.2 = false then Step.prob x else 0) +
              (if acc x.1 x.2 = true then Step.prob x else 0) = Step.prob x :=
            fun x => by cases acc x.1 x.2 <;> simp
          simp_rw [hpt, Step.sum_one]
        linarith
      constructor
      · intro b; set accB : ℝ := ∑ u : ι, if acc b u = true then Step.prob (b, u) else 0
        have hstep : (∑ s : Fin (m + 1) → β × ι,
              if findAccept acc s = some b then (piDist (fun _ : Fin (m + 1) => Step)).prob s else 0) =
            accB + (1 - σ) * (∑ s' : Fin m → β × ι,
              if findAccept acc s' = some b then (piDist (fun _ : Fin m => Step)).prob s' else 0) := by
          rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]; simp_rw [hpr]
          have hinner : ∀ x : β × ι, (∑ s' : Fin m → β × ι, if findAccept acc (e.symm (x, s')) = some b
                then Step.prob x * (piDist (fun _ : Fin m => Step)).prob s' else 0) =
              (if acc x.1 x.2 = true ∧ x.1 = b then Step.prob x else 0) +
              (if acc x.1 x.2 = false then Step.prob x else 0) * (∑ s' : Fin m → β × ι,
                if findAccept acc s' = some b then (piDist (fun _ : Fin m => Step)).prob s' else 0) := fun x => by
            have hfa : ∀ s', findAccept acc (e.symm (x, s')) =
                if acc x.1 x.2 = true then some x.1 else findAccept acc s' := fun s' => by
              dsimp only [e, findAccept]; simp
            simp_rw [hfa]; cases acc x.1 x.2
            · simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
            · simp only [↓reduceIte, true_and, Bool.true_eq_false, zero_mul, add_zero]
              by_cases hxb : x.1 = b
              · subst hxb; simp [← Finset.mul_sum, (piDist (fun _ : Fin m => Step)).sum_one]
              · simp [hxb]
          simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, h1ms]; congr 1
          rw [Fintype.sum_prod_type]
          have haccb : ∀ x1 : β, (∑ u : ι, if acc x1 u = true ∧ x1 = b then Step.prob (x1, u) else 0) =
              if x1 = b then accB else 0 := fun x1 => by
            by_cases hx : x1 = b <;> [(subst hx; simp [accB]); simp [hx]]
          simp_rw [haccb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hstep, add_mul, mul_assoc, ih.1 b]; ring
      · rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]; simp_rw [hpr]
        have hinner : ∀ (x : β × ι) (s' : Fin m → β × ι),
            (if findAccept acc (e.symm (x, s')) = none
             then Step.prob x * (piDist (fun _ : Fin m => Step)).prob s' else 0) =
            (if acc x.1 x.2 = false then Step.prob x else 0) *
            (if findAccept acc s' = none then (piDist (fun _ : Fin m => Step)).prob s' else 0) := fun x s' => by
          rw [show findAccept acc (e.symm (x, s')) = if acc x.1 x.2 = true then some x.1 else findAccept acc s' by
            dsimp only [e, findAccept]; simp]
          cases acc x.1 x.2
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
          · simp
        simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, ih.2, h1ms, pow_succ']; rfl

/-- **`Cha07` `Lemma 9` / `Theorem 18` (Finite Rejection-Sampling Compression, `[Cha07-E1]`):**
For any `A : Ω → α`, `B : Ω → β`, bounded `f : α × β → [0, 1]`, and `λ > 0` with
`4 · I(A : B) ≤ λ`, there exist `B₀ : Finset β` and `g : α → β` with `∀ a, g a ∈ B₀`,
`B₀.card ≤ ⌊2^λ⌋`, and
`E_A[f(A, g(A))] ≤ E_{A,B}[f(A, B)] + (5/2) √(I(A : B) / λ) + (1 + log₂ e) / λ`. -/
theorem cha07_theorem18_compression {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) (f : α × β → ℝ)
    (hf0 : ∀ p, 0 ≤ f p) (hf1 : ∀ p, f p ≤ 1)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : 4 * mutualInfo μ A B ≤ lam) :
    ∃ (B₀ : Finset β) (g : α → β),
      (∀ a, g a ∈ B₀) ∧
      B₀.card ≤ Nat.floor ((2 : ℝ) ^ lam) ∧
      expect μ (fun ω => f (A ω, g (A ω))) ≤
        expect μ (fun ω => f (A ω, B ω)) +
          (5 / 2) * Real.sqrt (mutualInfo μ A B / lam) +
          (1 + log2 (Real.exp 1)) / lam := by
  classical
  set I : ℝ := mutualInfo μ A B
  have hI_nn : 0 ≤ I := mutualInfo_nonneg μ A B
  have hlog2e_pos : 0 < log2 (Real.exp 1) := by
    unfold log2; rw [Real.log_exp]; exact div_pos zero_lt_one log_two_pos
  set M : ℕ := Nat.floor ((2 : ℝ) ^ lam)
  have hM_pos : 1 ≤ M := Nat.floor_pos.mpr (Real.one_le_rpow (by norm_num) hlam_pos.le)
  -- Repair 1 (`[Cha07-E1]`): upfront `I(A : B) = 0` independence guard.
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · have hEq : μ.map (fun ω => (A ω, B ω)) = prodDist (μ.map A) (μ.map B) := eq_of_klDiv2_eq_zero _ _
      (fun p hp => mul_pos (lt_of_lt_of_le hp (FinDist.map_pair_le_fst μ A B p.1 p.2))
        (lt_of_lt_of_le hp (FinDist.map_pair_le_snd μ A B p.1 p.2)))
      (by rw [← mutualInfo_eq_klDiv2_prod]; exact hI0.symm)
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_min_image (Finset.univ : Finset β)
      (fun b => ∑ a : α, (μ.map A).prob a * f (a, b)) Finset.univ_nonempty
    refine ⟨{b₀}, fun _ => b₀, fun _ => Finset.mem_singleton_self b₀, by simpa using hM_pos, ?_⟩
    have hL : expect μ (fun ω => f (A ω, b₀)) = ∑ a : α, (μ.map A).prob a * f (a, b₀) :=
      (expect_map μ A (fun a => f (a, b₀))).symm
    have hR : expect μ (fun ω => f (A ω, B ω)) = ∑ b : β, (μ.map B).prob b * ∑ a : α, (μ.map A).prob a * f (a, b) := by
      rw [← expect_map μ (fun ω => (A ω, B ω)) f, hEq]; unfold expect prodDist; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hle : expect μ (fun ω => f (A ω, b₀)) ≤ expect μ (fun ω => f (A ω, B ω)) := by
      rw [hL, hR]; rw [show (∑ a : α, (μ.map A).prob a * f (a, b₀)) =
          ∑ b : β, (μ.map B).prob b * ∑ a : α, (μ.map A).prob a * f (a, b₀) by
        rw [← Finset.sum_mul, (μ.map B).sum_one, one_mul]]
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb₀ b (Finset.mem_univ b)) ((μ.map B).nonneg b)
    change expect μ _ ≤ expect μ _ + (5 / 2) * Real.sqrt (I / lam) + (1 + log2 (Real.exp 1)) / lam
    have hpen : 0 ≤ (5 / 2) * Real.sqrt (I / lam) + (1 + log2 (Real.exp 1)) / lam :=
      add_nonneg (by positivity) (div_nonneg (by linarith) hlam_pos.le)
    linarith
  -- Main case: `0 < I` and `4 * I ≤ lam`.
  let PB : FinDist β := μ.map B
  let Pa : α → FinDist β := fun a => if ha : 0 < (μ.map A).prob a then (μ.condOn A a ha).map B else PB
  have hsupp_a : ∀ a b, 0 < (Pa a).prob b → 0 < PB.prob b := fun a b hpb => by
    dsimp only [Pa] at hpb; split_ifs at hpb with ha
    · rw [map_condOn_snd_prob μ A B a ha b] at hpb
      exact lt_of_lt_of_le ((div_pos_iff_of_pos_right ha).mp hpb) (FinDist.map_pair_le_snd μ A B a b)
    · exact hpb
  let da : α → ℝ := fun a => klDiv2 (Pa a) PB
  have hda_nn : ∀ a, 0 ≤ da a := fun a =>
    kl_div_nonneg (Pa a).prob PB.prob (Pa a).nonneg (Pa a).sum_one PB.nonneg (hsupp_a a) PB.sum_one.le
  let ρ : α → ℝ := fun a => (2 : ℝ) ^ (-(Real.sqrt (lam / I) * da a + log2 (Real.exp 1)))
  have hρ_pos : ∀ a, 0 < ρ a := fun a => Real.rpow_pos_of_pos (by norm_num) _
  have hlog2_ρ : ∀ a, -log2 (ρ a) = Real.sqrt (lam / I) * da a + log2 (Real.exp 1) := fun a => by
    have hr := mul_div_cancel_right₀ (-(Real.sqrt (lam / I) * da a + log2 (Real.exp 1))) log_two_ne_zero
    have h1 : log2 (ρ a) = (-(Real.sqrt (lam / I) * da a + log2 (Real.exp 1))) * Real.log 2 / Real.log 2 := by
      dsimp only [ρ]; unfold log2; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [h1, hr]; ring
  have hρ_lt1 : ∀ a, ρ a < 1 := fun a => Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by linarith [mul_nonneg (Real.sqrt_nonneg (lam / I)) (hda_nn a)])
  let q : α × β → ℝ := fun ab => if PB.prob ab.2 = 0 then 0 else min (ρ ab.1 * (Pa ab.1).prob ab.2 / PB.prob ab.2) 1
  have hq0 : ∀ ab, 0 ≤ q ab := fun ab => by
    dsimp only [q]; split_ifs
    · exact le_rfl
    · exact le_min (div_nonneg (mul_nonneg (hρ_pos ab.1).le ((Pa ab.1).nonneg ab.2)) (PB.nonneg ab.2)) (by norm_num)
  have hq1 : ∀ ab, q ab ≤ 1 := fun ab => by dsimp only [q]; split_ifs <;> [norm_num; exact min_le_right _ _]
  have hPq : ∀ a b, PB.prob b * q (a, b) = min (ρ a * (Pa a).prob b) (PB.prob b) := fun a b => by
    dsimp only [q]; by_cases h0 : PB.prob b = 0
    · have hpa0 : (Pa a).prob b = 0 := by
        by_contra hne; linarith [hsupp_a a b (lt_of_le_of_ne ((Pa a).nonneg b) (Ne.symm hne))]
      simp [h0, hpa0]
    · simp only [h0, ↓reduceIte]
      rw [mul_min_of_nonneg _ _ (lt_of_le_of_ne (PB.nonneg b) (Ne.symm h0)).le, mul_div_cancel₀ _ h0, mul_one]
  obtain ⟨K, U, acc, hacc⟩ := exists_finite_threshold_dist q hq0 hq1
  let Step : FinDist (β × Fin K) := prodDist PB U
  let SeedDist : FinDist (Fin M → β × Fin K) := piDist (fun _ : Fin M => Step)
  -- Repair 3 (`[Cha07-E1]`): timeout fallback returns `(s 0).1` (`b₁`), keeping `|B₀| ≤ M ≤ 2^λ`.
  let sample : (Fin M → β × Fin K) → α → β := fun s a =>
    (findAccept (fun b u => acc (a, b) u) s).getD (s (⟨0, by omega⟩ : Fin M)).1
  have hper_a : ∀ a : α, l1DistFin (Pa a) (SeedDist.map (fun s => sample s a)) ≤
      2 * Real.sqrt (I / lam) + 2 * (Real.sqrt (lam / I) * da a + 1 + log2 (Real.exp 1)) / lam := by
    intro a
    let T_a : Finset β := Finset.univ.filter (fun b : β => PB.prob b < ρ a * (Pa a).prob b)
    let δ_a : ℝ := ∑ b ∈ T_a, (Pa a).prob b
    let σ_a : ℝ := ∑ b : β, min (ρ a * (Pa a).prob b) (PB.prob b)
    -- Repair 2 (`[Cha07-E1]`): `da a = 0` branch vs `da a > 0` branch.
    have hδ_bound : δ_a ≤ Real.sqrt (I / lam) := by
      rcases (hda_nn a).eq_or_lt with hda0 | hda_pos
      · have heq : Pa a = PB := eq_of_klDiv2_eq_zero (Pa a) PB (hsupp_a a) hda0.symm
        have hTe : T_a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb => by
          have hlt := (Finset.mem_filter.mp hb).2; rw [heq] at hlt; nlinarith [hρ_lt1 a, PB.nonneg b]
        simp only [δ_a, hTe, Finset.sum_empty]; exact Real.sqrt_nonneg _
      · have hkl_tail := klDiv2_ge_threshold_tail (Pa a) PB (hsupp_a a) (hρ_pos a)
        rw [show -log2 (ρ a) - log2 (Real.exp 1) = Real.sqrt (lam / I) * da a by linarith [hlog2_ρ a]] at hkl_tail
        have hle1 : δ_a ≤ da a / (Real.sqrt (lam / I) * da a) :=
          (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (div_pos hlam_pos hI_pos)) hda_pos)).mpr hkl_tail
        rw [mul_comm (Real.sqrt (lam / I)) (da a), div_mul_eq_div_div, div_self hda_pos.ne',
          one_div, ← Real.sqrt_inv, inv_div] at hle1
        exact hle1
    have hδ_half : δ_a ≤ 1 / 2 := le_trans hδ_bound <| le_trans
      (Real.sqrt_le_sqrt (show I / lam ≤ 1 / 4 from
        (div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)))
      (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hσ_le_ρ : σ_a ≤ ρ a := le_trans (Finset.sum_le_sum fun _ _ => min_le_left _ _)
      (by rw [← Finset.mul_sum, (Pa a).sum_one, mul_one])
    have hσ_ge : ρ a * (1 - δ_a) ≤ σ_a := by
      have hS : ∑ b ∈ Finset.univ.filter (fun b : β => ¬ PB.prob b < ρ a * (Pa a).prob b),
          (Pa a).prob b = 1 - δ_a := by
        have h := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun b : β => PB.prob b < ρ a * (Pa a).prob b) (Pa a).prob
        rw [(Pa a).sum_one] at h; linarith
      calc ρ a * (1 - δ_a) = ∑ b ∈ Finset.univ.filter (fun b : β => ¬ PB.prob b < ρ a * (Pa a).prob b),
              min (ρ a * (Pa a).prob b) (PB.prob b) := by
            rw [← hS, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b hb => (min_eq_left (not_lt.mp (Finset.mem_filter.mp hb).2)).symm
        _ ≤ σ_a := Finset.sum_le_univ_sum_of_nonneg fun b =>
              le_min (mul_nonneg (hρ_pos a).le ((Pa a).nonneg b)) (PB.nonneg b)
    have hσ_pos : 0 < σ_a := lt_of_lt_of_le (mul_pos (hρ_pos a) (by linarith)) hσ_ge
    let P_ideal : FinDist β :=
      { prob := fun b => min (ρ a * (Pa a).prob b) (PB.prob b) / σ_a
        nonneg := fun b => div_nonneg (le_min (mul_nonneg (hρ_pos a).le ((Pa a).nonneg b)) (PB.nonneg b)) hσ_pos.le
        sum_one := by rw [← Finset.sum_div]; exact div_self hσ_pos.ne' }
    -- Repair 4c (`[Cha07-E1]`): sharper `‖Pa - P_ideal‖₁ ≤ 2 δ_a`.
    have hl1_ideal : l1DistFin (Pa a) P_ideal ≤ 2 * δ_a := by
      rw [l1DistFin_eq_two_sum_pos]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β => PB.prob b < ρ a * (Pa a).prob b)]
      have hS0 : (∑ b ∈ Finset.univ.filter (fun b : β => ¬ PB.prob b < ρ a * (Pa a).prob b),
          max ((Pa a).prob b - P_ideal.prob b) 0) = 0 := Finset.sum_eq_zero fun b hb => by
        have hge : (Pa a).prob b ≤ P_ideal.prob b := by
          dsimp only [P_ideal]
          rw [min_eq_left (not_lt.mp (Finset.mem_filter.mp hb).2), le_div_iff₀ hσ_pos, mul_comm]
          exact mul_le_mul_of_nonneg_right hσ_le_ρ ((Pa a).nonneg b)
        exact max_eq_right (by linarith)
      rw [hS0, add_zero]
      exact Finset.sum_le_sum fun b _ => max_le (by linarith [P_ideal.nonneg b]) ((Pa a).nonneg b)
    have hacc_b : ∀ b : β, (∑ u : Fin K, if acc (a, b) u = true then Step.prob (b, u) else 0) =
        min (ρ a * (Pa a).prob b) (PB.prob b) := fun b => by
      dsimp only [Step, prodDist]
      have hr : (∑ u : Fin K, if acc (a, b) u = true then PB.prob b * U.prob u else 0) =
          PB.prob b * ∑ u : Fin K, if acc (a, b) u = true then U.prob u else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hr, hacc (a, b), hPq a b]
    have hσ_step : (∑ p : β × Fin K, if acc (a, p.1) p.2 = true then Step.prob p else 0) = σ_a := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun b _ => hacc_b b
    let P_trunc : FinDist β := SeedDist.map (fun s => sample s a)
    let r : β → ℝ := fun b => ∑ s : Fin M → β × Fin K,
      if findAccept (fun b' u => acc (a, b') u) s = none ∧ (s (⟨0, by omega⟩ : Fin M)).1 = b
      then SeedDist.prob s else 0
    have hr_nn : ∀ b, 0 ≤ r b := fun b =>
      Finset.sum_nonneg fun s _ => by split_ifs <;> [exact SeedDist.nonneg s; exact le_rfl]
    have hloop := findAccept_probs Step (fun b u => acc (a, b) u) M; dsimp only at hloop; rw [hσ_step] at hloop
    have hr_sum : ∑ b : β, r b = (1 - σ_a) ^ M := by
      dsimp only [r]; rw [Finset.sum_comm]
      have hin : ∀ s : Fin M → β × Fin K, (∑ b : β, if findAccept (fun b' u => acc (a, b') u) s = none ∧
          (s (⟨0, by omega⟩ : Fin M)).1 = b then SeedDist.prob s else 0) =
          if findAccept (fun b' u => acc (a, b') u) s = none then SeedDist.prob s else 0 :=
        fun s => by by_cases hn : findAccept (fun b' u => acc (a, b') u) s = none <;> simp [hn]
      simp_rw [hin]; exact hloop.2
    have hPtrunc_eq : ∀ b : β, P_trunc.prob b = (1 - (1 - σ_a) ^ M) * P_ideal.prob b + r b := fun b => by
      have hsp : P_trunc.prob b = (∑ s : Fin M → β × Fin K,
          if findAccept (fun b' u => acc (a, b') u) s = some b then SeedDist.prob s else 0) + r b := by
        dsimp only [P_trunc, FinDist.map, r, sample]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hopt : ∀ o : Option β, (if o.getD (s (⟨0, by omega⟩ : Fin M)).1 = b then SeedDist.prob s else 0) =
            (if o = some b then SeedDist.prob s else 0) +
            (if o = none ∧ (s (⟨0, by omega⟩ : Fin M)).1 = b then SeedDist.prob s else 0) :=
          fun o => by cases o with | none => simp | some c => by_cases hcb : c = b <;> simp [hcb]
        exact hopt _
      rw [hsp]; congr 1; have hm := hloop.1 b; rw [hacc_b b] at hm
      dsimp only [P_ideal]; rw [← mul_div_assoc]; exact (eq_div_iff hσ_pos.ne').mpr hm
    have hl1_trunc : l1DistFin P_ideal P_trunc ≤ 2 * (1 - σ_a) ^ M := by
      unfold l1DistFin
      calc ∑ b : β, |P_ideal.prob b - P_trunc.prob b|
          = ∑ b : β, |(1 - σ_a) ^ M * P_ideal.prob b - r b| :=
              Finset.sum_congr rfl fun b _ => by rw [hPtrunc_eq b]; congr 1; ring
        _ ≤ ∑ b : β, ((1 - σ_a) ^ M * P_ideal.prob b + r b) := Finset.sum_le_sum fun b _ => by
              have h1 : 0 ≤ (1 - σ_a) ^ M * P_ideal.prob b :=
                mul_nonneg (pow_nonneg (by linarith [hρ_lt1 a]) M) (P_ideal.nonneg b)
              exact abs_le.mpr ⟨by linarith [hr_nn b], by linarith [hr_nn b]⟩
        _ = 2 * (1 - σ_a) ^ M := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, P_ideal.sum_one, mul_one, hr_sum]; ring
    have hfail_le : (1 - σ_a) ^ M ≤ (Real.sqrt (lam / I) * da a + 1 + log2 (Real.exp 1)) / lam := by
      have h1 := pow_one_sub_floor_le_neg_log2_div hσ_pos (le_trans hσ_le_ρ (hρ_lt1 a).le) hlam_pos
      have hlog_le := log2_le_log2 (mul_pos (hρ_pos a) (by linarith)) hσ_ge
      rw [log2_mul (hρ_pos a).ne' (by linarith)] at hlog_le
      have hl := log2_le_log2 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1 - δ_a)
      have h12 : log2 (1 / 2 : ℝ) = -1 := by rw [one_div, log2_inv, log2_two]
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith [hlog2_ρ a]) hlam_pos.le)
    have h3 := mul_le_mul_of_nonneg_left hfail_le (by norm_num : (0 : ℝ) ≤ 2); rw [← mul_div_assoc] at h3
    linarith [l1DistFin_triangle (Pa a) P_ideal P_trunc]
  have hsum_da : ∑ a : α, (μ.map A).prob a * da a = I := by
    change ∑ a : α, (μ.map A).prob a * da a = mutualInfo μ A B; rw [mutualInfo_eq_expect_klDiv2]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : 0 < (μ.map A).prob a
    · simp [ha, da, Pa, PB]
    · simp [le_antisymm (not_lt.mp ha) ((μ.map A).nonneg a)]
  have hswap : expect SeedDist (fun s => expect μ (fun ω => f (A ω, sample s (A ω)))) =
      ∑ a : α, (μ.map A).prob a * expect (SeedDist.map (fun s => sample s a)) (fun b => f (a, b)) := by
    have hin : ∀ s, expect μ (fun ω => f (A ω, sample s (A ω))) =
        ∑ a : α, (μ.map A).prob a * f (a, sample s a) := fun s => (expect_map μ A (fun a => f (a, sample s a))).symm
    simp_rw [hin]; unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpull : ∑ x : Fin M → β × Fin K, SeedDist.prob x * ((μ.map A).prob a * f (a, sample x a)) =
        (μ.map A).prob a * expect SeedDist (fun s => f (a, sample s a)) := by
      unfold expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, ← expect_map SeedDist (fun s => sample s a) (fun b => f (a, b))]; unfold expect; rw [Finset.mul_sum]
  have horig : expect μ (fun ω => f (A ω, B ω)) = ∑ a : α, (μ.map A).prob a * expect (Pa a) (fun b => f (a, b)) := by
    rw [← expect_map μ (fun ω => (A ω, B ω)) f]; unfold expect; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : 0 < (μ.map A).prob a
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [Pa]; simp only [ha, ↓reduceDIte]
      rw [map_condOn_snd_prob μ A B a ha b, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
    · have ha0 : (μ.map A).prob a = 0 := le_antisymm (not_lt.mp ha) ((μ.map A).nonneg a)
      rw [ha0, zero_mul]
      exact Finset.sum_eq_zero fun b _ => by
        simp [le_antisymm (ha0 ▸ FinDist.map_pair_le_fst μ A B a b) ((μ.map _).nonneg (a, b))]
  have havg_bound : expect SeedDist (fun s => expect μ (fun ω => f (A ω, sample s (A ω)))) ≤
      expect μ (fun ω => f (A ω, B ω)) + (5 / 2) * Real.sqrt (I / lam) + (1 + log2 (Real.exp 1)) / lam := by
    rw [hswap, horig]
    have hstep1 : ∑ a : α, (μ.map A).prob a * expect (SeedDist.map (fun s => sample s a)) (fun b => f (a, b)) ≤
        (∑ a : α, (μ.map A).prob a * expect (Pa a) (fun b => f (a, b))) +
        (1 / 2) * ∑ a : α, (μ.map A).prob a * l1DistFin (Pa a) (SeedDist.map (fun s => sample s a)) := by
      have hr : (∑ a : α, (μ.map A).prob a * expect (Pa a) (fun b => f (a, b))) +
          (1 / 2) * ∑ a : α, (μ.map A).prob a * l1DistFin (Pa a) (SeedDist.map (fun s => sample s a)) =
          ∑ a : α, (μ.map A).prob a * (expect (Pa a) (fun b => f (a, b)) +
            (1 / 2) * l1DistFin (Pa a) (SeedDist.map (fun s => sample s a))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hr]; refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((μ.map A).nonneg a)
      have hd := expect_sub_le_half_l1 (SeedDist.map (fun s => sample s a)) (Pa a)
        (fun b => hf0 (a, b)) (fun b => hf1 (a, b))
      rw [l1DistFin_symm] at hd; linarith [(abs_le.mp hd).2]
    have h2sq : 2 * Real.sqrt (lam / I) / lam * I = 2 * Real.sqrt (I / lam) := by
      rw [Real.sqrt_div hlam_pos.le I, Real.sqrt_div hI_pos.le lam]
      field_simp [(Real.sqrt_pos.mpr hI_pos).ne', (Real.sqrt_pos.mpr hlam_pos).ne', hlam_pos.ne']
      nlinarith [Real.mul_self_sqrt hI_pos.le, Real.mul_self_sqrt hlam_pos.le]
    have hsum_l1 : ∑ a : α, (μ.map A).prob a * l1DistFin (Pa a) (SeedDist.map (fun s => sample s a)) ≤
        4 * Real.sqrt (I / lam) + 2 * (1 + log2 (Real.exp 1)) / lam := calc
      _ ≤ ∑ a : α, (μ.map A).prob a * (2 * Real.sqrt (I / lam) +
            2 * (Real.sqrt (lam / I) * da a + 1 + log2 (Real.exp 1)) / lam) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hper_a a) ((μ.map A).nonneg a)
      _ = 2 * Real.sqrt (I / lam) * (∑ a : α, (μ.map A).prob a) +
          (2 * Real.sqrt (lam / I) / lam) * (∑ a : α, (μ.map A).prob a * da a) +
          (2 * (1 + log2 (Real.exp 1)) / lam) * (∑ a : α, (μ.map A).prob a) := by
            simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 4 * Real.sqrt (I / lam) + 2 * (1 + log2 (Real.exp 1)) / lam := by rw [(μ.map A).sum_one, hsum_da, h2sq]; ring
    rw [mul_div_assoc] at hsum_l1; linarith [Real.sqrt_nonneg (I / lam)]
  obtain ⟨s₀, hs₀⟩ := exists_le_expect SeedDist (fun s => expect μ (fun ω => f (A ω, sample s (A ω))))
  let g : α → β := sample s₀; let B₀ : Finset β := Finset.univ.image g
  refine ⟨B₀, g, fun a => Finset.mem_image_of_mem g (Finset.mem_univ a), ?_, le_trans hs₀ havg_bound⟩
  have hsub : B₀ ⊆ Finset.univ.image (fun t : Fin M => (s₀ t).1) := fun b hb => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb; dsimp only [g, sample]
    cases hfd : findAccept (fun b' u => acc (a, b') u) s₀ with
    | some b' => obtain ⟨t, ht⟩ := findAccept_mem _ s₀ hfd; simp only [Option.getD_some, ← ht]
                 exact Finset.mem_image_of_mem (fun t : Fin M => (s₀ t).1) (Finset.mem_univ t)
    | none => exact Finset.mem_image_of_mem (fun t : Fin M => (s₀ t).1) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

/-- Weakened `3`-constant form of `Lemma 9` / `Theorem 18` used directly in `Lemma 11(3)`:
since `e < 4`, `1 + log₂ e < 3` and `5/2 ≤ 3`. -/
theorem cha07_lemma9_compression_three {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) (f : α × β → ℝ)
    (hf0 : ∀ p, 0 ≤ f p) (hf1 : ∀ p, f p ≤ 1)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : 4 * mutualInfo μ A B ≤ lam) :
    ∃ (B₀ : Finset β) (g : α → β),
      (∀ a, g a ∈ B₀) ∧
      B₀.card ≤ Nat.floor ((2 : ℝ) ^ lam) ∧
      expect μ (fun ω => f (A ω, g (A ω))) ≤
        expect μ (fun ω => f (A ω, B ω)) +
          3 * Real.sqrt (mutualInfo μ A B / lam) + 3 / lam := by
  obtain ⟨B₀, g, hg, hcard, hbound⟩ :=
    cha07_theorem18_compression μ A B f hf0 hf1 hlam_pos hlam
  refine ⟨B₀, g, hg, hcard, le_trans hbound ?_⟩
  have hlog2e_lt2 : log2 (Real.exp 1) < 2 := by
    have hlog := Real.log_lt_log (Real.exp_pos 1)
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_exp, h4] at hlog; unfold log2; rw [Real.log_exp]
    exact (div_lt_iff₀ log_two_pos).mpr (by linarith)
  linarith [Real.sqrt_nonneg (mutualInfo μ A B / lam),
    div_le_div_of_nonneg_right (show 1 + log2 (Real.exp 1) ≤ 3 by linarith) hlam_pos.le]

end Lemma9AndTheorem18

/-! ## Section 4: Fano's Inequality and One-Way `Σ-INDEX` Lower Bound (`Fact 14`, `[Cha07-E4]`) -/

section FanoAndSigmaIndex

/-- `H₂(p) ≥ 2p` for `0 ≤ p ≤ 1/2` (from concavity of `binEntropy` on `[0, 1]`). -/
theorem two_mul_le_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    2 * p ≤ binEntropy p := by
  have h1 := PNP.CCK10AugmentedIndexInfoCostCore.binEntropy_concaveOn.2
    (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 1) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (by linarith : 0 ≤ 1 - 2 * p) (by linarith : 0 ≤ 2 * p) (by ring)
  rw [show (1 - 2 * p) • (0 : ℝ) + (2 * p) • (1 / 2 : ℝ) = p by simp only [smul_eq_mul]; ring,
    smul_eq_mul, smul_eq_mul, binEntropy_zero, binEntropy_half] at h1; linarith

/-- Monotonicity of `binEntropy` on `[0, 1/2]` (via concavity and symmetry `H₂(1 - p) = H₂(p)`). -/
theorem binEntropy_mono_half {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEntropy x ≤ binEntropy y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases h1 : y = 1 / 2
  · subst h1; rw [binEntropy_half]; exact binEntropy_le_one hx0 (by linarith)
  have hden : 0 < 1 - 2 * x := by linarith [lt_of_le_of_ne hy h1]
  let t : ℝ := (y - x) / (1 - 2 * x)
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - t) * x + t * (1 - x) = y := by
    calc (1 - t) * x + t * (1 - x) = x + t * (1 - 2 * x) := by ring
      _ = x + (y - x) := by rw [div_mul_cancel₀ _ hden.ne']
      _ = y := by ring
  have h := PNP.CCK10AugmentedIndexInfoCostCore.binEntropy_concaveOn.2
    (⟨hx0, by linarith⟩ : x ∈ Set.Icc 0 1) (⟨by linarith, by linarith⟩ : 1 - x ∈ Set.Icc 0 1)
    (by linarith : 0 ≤ 1 - t) (div_nonneg (by linarith) hden.le : 0 ≤ t) (by ring)
  simp only [smul_eq_mul] at h; rw [hcomb, binEntropy_symm x] at h; linarith

/-- Algebraic inequality (`[Cha07-E4]`): for `|Alph| ≥ 2` and `ε ∈ [0, 1/2]`,
`H₂(ε) + ε log₂(|Alph| - 1) ≤ H₂(ε) log₂ |Alph|`. -/
theorem fano_rhs_le_binEntropy_mul_log2 {S : ℕ} (hS : 2 ≤ S) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    binEntropy ε + ε * log2 ((S - 1 : ℕ) : ℝ) ≤ binEntropy ε * log2 (S : ℝ) := by
  have hquad : 4 * ((S - 1 : ℕ) : ℝ) ≤ (S : ℝ) ^ 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; nlinarith [sq_nonneg ((S : ℝ) - 2)]
  have hlog : log2 ((S - 1 : ℕ) : ℝ) ≤ 2 * (log2 (S : ℝ) - 1) := by
    have hSm1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S - 1)
    have hle := log2_le_log2 (by positivity : (0 : ℝ) < 4 * ((S - 1 : ℕ) : ℝ)) hquad
    rw [log2_mul (by norm_num) hSm1_pos.ne', log2_pow,
      show log2 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log2_pow, log2_two]; norm_num] at hle
    push_cast at hle; linarith
  have hlog_ge1 : 1 ≤ log2 (S : ℝ) := by
    simpa [log2_two] using log2_le_log2 (by norm_num) (by exact_mod_cast hS : (2 : ℝ) ≤ S)
  nlinarith [two_mul_le_binEntropy hε0 hε1]

/-- Discrete Fano's Inequality: for any `X : Ω → Alph`, `Y : Ω → β`, and decoder `dec : β → Alph`
with error probability `e = Pr[dec Y ≠ X]` (`2 ≤ |Alph|`),
`H(X | Y) ≤ H₂(e) + e · log₂(|Alph| - 1)`. -/
theorem fano_ineq {Ω Alph β : Type*} [Fintype Ω] [Fintype Alph] [Fintype β]
    [DecidableEq Alph] [DecidableEq β] (hS : 2 ≤ Fintype.card Alph)
    (μ : FinDist Ω) (X : Ω → Alph) (Y : Ω → β) (dec : β → Alph) :
    let e := μ.probEvent (fun ω => dec (Y ω) ≠ X ω)
    condEntropy μ X Y ≤ binEntropy e + e * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) := by
  dsimp only
  let E : Ω → Bool := fun ω => decide (dec (Y ω) ≠ X ω)
  let e : ℝ := μ.probEvent (fun ω => dec (Y ω) ≠ X ω)
  have hE_true : (μ.map E).prob true = e := by
    dsimp only [FinDist.map, e, FinDist.probEvent, E]
    exact Finset.sum_congr rfl fun ω _ => by by_cases h : dec (Y ω) ≠ X ω <;> simp [h]
  have hE_false : (μ.map E).prob false = 1 - e := by
    have hs := (μ.map E).sum_one; rw [Fintype.sum_bool, hE_true] at hs; linarith
  have hH_E : entropy μ E = binEntropy e := by
    unfold entropy entropyOf binEntropy; rw [Fintype.sum_bool, hE_true, hE_false]
  have hdetE : condEntropy μ E (fun ω => (X ω, Y ω)) = 0 :=
    condEntropy_eq_zero_of_det μ (fun ω => (X ω, Y ω)) E ⟨fun p => decide (dec p.2 ≠ p.1), fun _ _ => rfl⟩
  have hpair_eq : entropy μ (fun ω => (E ω, (X ω, Y ω))) = entropy μ (fun ω => (X ω, Y ω)) := by
    rw [condEntropy_eq_entropy_pair_sub] at hdetE; linarith
  have hchain : condEntropy μ X Y = condEntropy μ E Y + condEntropy μ X (fun ω => (E ω, Y ω)) := by
    rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
    let e1 : Alph × Bool × β ≃ Bool × Alph × β :=
      { toFun := fun p => (p.2.1, (p.1, p.2.2)), invFun := fun q => (q.2.1, (q.1, q.2.2))
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hre1 : entropy μ (fun ω => (E ω, (X ω, Y ω))) = entropy μ (fun ω => (X ω, (E ω, Y ω))) :=
      entropy_comp_equiv μ (fun ω => (X ω, (E ω, Y ω))) e1
    linarith
  have hEY_le : condEntropy μ E Y ≤ binEntropy e := hH_E ▸ condEntropy_le_entropy μ E Y
  have hX_EY_le : condEntropy μ X (fun ω => (E ω, Y ω)) ≤ e * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) := by
    rw [condEntropy_pair_partition_eq, Fintype.sum_bool]
    have hfalse0 : (if hf : 0 < (μ.map E).prob false then
        (μ.map E).prob false * condEntropy (μ.condOn E false hf) X Y else 0) = 0 := by
      split_ifs with hf
      · rw [condEntropy_eq_zero_of_det _ Y X ⟨dec, fun ω hω => by
          by_cases hEf : E ω = false
          · simp only [E, decide_eq_false_iff_not, not_not] at hEf; exact hEf.symm
          · exfalso; simp [FinDist.condOn, hEf] at hω⟩, mul_zero]
      · rfl
    rw [hfalse0, add_zero]; split_ifs with ht
    · rw [hE_true]; refine mul_le_mul_of_nonneg_left ?_ (hE_true ▸ ht.le); rw [condEntropy_eq_sum_condOn]
      calc ∑ y : β, (if hy : 0 < ((μ.condOn E true ht).map Y).prob y then
              ((μ.condOn E true ht).map Y).prob y * entropy ((μ.condOn E true ht).condOn Y y hy) X else 0)
          ≤ ∑ y : β, ((μ.condOn E true ht).map Y).prob y * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun y _ => by
              split_ifs with hy
              · refine mul_le_mul_of_nonneg_left ?_ hy.le
                let S : Finset Alph := Finset.univ.erase (dec y)
                have hSc : S.card = Fintype.card Alph - 1 := by simp [S, Finset.card_erase_of_mem (Finset.mem_univ _)]
                rw [← hSc]; refine entropy_le_log2_card _ X S (Finset.card_pos.mp (by omega)) fun ω hω => ?_
                by_cases hYy : Y ω = y
                · by_cases hEt : E ω = true
                  · simp only [E, decide_eq_true_eq] at hEt; rw [hYy] at hEt
                    exact Finset.mem_erase.mpr ⟨Ne.symm hEt, Finset.mem_univ _⟩
                  · exfalso; simp [FinDist.condOn, hYy, hEt] at hω
                · exfalso; simp [FinDist.condOn, hYy] at hω
              · rw [le_antisymm (not_lt.mp hy) (((μ.condOn E true ht).map Y).nonneg y), zero_mul]
        _ = log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) := by
              rw [← Finset.sum_mul, ((μ.condOn E true ht).map Y).sum_one, one_mul]
    · simp [show e = 0 from hE_true ▸ le_antisymm (not_lt.mp ht) ((μ.map E).nonneg true)]
  linarith

/-- **`Cha07` `Fact 14` (`Σ-INDEX` Lower Bound, p. 12, `[Cha07-E4]`):**
Any deterministic one-way protocol for `Alph-INDEX` (`2 ≤ |Alph|`, `1 ≤ n`) where Alice sends a
message in `M` and Bob decodes `dec : Fin n → M → Alph` with uniform distributional error
`err ≤ ε ≤ 1/2` satisfies `(1 - H₂(ε)) · n · log₂ |Alph| ≤ log₂ |M|`. -/
theorem cha07_fact14_sigma_index {Alph M : Type*} [Fintype Alph] [DecidableEq Alph] [Nonempty Alph]
    [Fintype M] [DecidableEq M] [Nonempty M]
    {n : ℕ} (hn : 1 ≤ n) (hS : 2 ≤ Fintype.card Alph)
    (msg : (Fin n → Alph) → M) (dec : Fin n → M → Alph) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (herr : (∑ i : Fin n, (unifDist (Fin n → Alph)).probEvent
      (fun x => dec i (msg x) ≠ x i)) / (n : ℝ) ≤ ε) :
    (1 - binEntropy ε) * (n : ℝ) * log2 (Fintype.card Alph : ℝ) ≤ log2 (Fintype.card M : ℝ) := by
  let U : FinDist (Fin n → Alph) := unifDist (Fin n → Alph)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hU_ent : entropy U id = (n : ℝ) * log2 (Fintype.card Alph : ℝ) := by
    unfold U unifDist
    rw [entropy_id_uniform, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log2_pow]
  have hMI_le : mutualInfo U id msg ≤ log2 (Fintype.card M : ℝ) :=
    le_trans (mutualInfo_le_entropy_right U id msg) (entropy_le_log2_fintype_card U msg)
  let ei : Fin n → ℝ := fun i => U.probEvent (fun x => dec i (msg x) ≠ x i)
  have hcond_sum : condEntropy U id msg ≤
      ∑ i : Fin n, (binEntropy (ei i) + ei i * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ)) :=
    le_trans (condEntropy_pi_le_sum n U id msg)
      (Finset.sum_le_sum fun i _ => fano_ineq hS U (fun x => x i) msg (dec i))
  have hjensen : (∑ i : Fin n, (n : ℝ)⁻¹ * binEntropy (ei i)) ≤
      binEntropy (∑ i : Fin n, (n : ℝ)⁻¹ * ei i) := by
    simpa only [smul_eq_mul] using PNP.CCK10AugmentedIndexInfoCostCore.binEntropy_concaveOn.le_map_sum
      (fun _ _ => inv_nonneg.mpr hn_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun i _ => ⟨U.probEvent_nonneg _, U.probEvent_le_one _⟩)
  set ebar : ℝ := (∑ i : Fin n, ei i) / (n : ℝ)
  have hebar_eq : ∑ i : Fin n, (n : ℝ)⁻¹ * ei i = ebar := by
    dsimp only [ebar]; rw [← Finset.mul_sum, div_eq_inv_mul]
  have hebar0 : 0 ≤ ebar := div_nonneg (Finset.sum_nonneg fun i _ => U.probEvent_nonneg _) hn_pos.le
  have hsum_bin : ∑ i : Fin n, binEntropy (ei i) ≤ (n : ℝ) * binEntropy ebar := by
    rw [hebar_eq, ← Finset.mul_sum] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hsum_lin : ∑ i : Fin n, ei i * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) =
      (n : ℝ) * (ebar * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_mul]; dsimp only [ebar]; field_simp [hn_pos.ne']
  have hlogSm1_nn : 0 ≤ log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) :=
    log2_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card Alph - 1))
  have hmono_phi : binEntropy ebar + ebar * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) ≤
      binEntropy ε + ε * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ) := by
    linarith [binEntropy_mono_half hebar0 herr hε, mul_le_mul_of_nonneg_right herr hlogSm1_nn]
  have hcond_final : condEntropy U id msg ≤ (n : ℝ) * (binEntropy ε * log2 (Fintype.card Alph : ℝ)) := by
    rw [Finset.sum_add_distrib] at hcond_sum
    have h1 : condEntropy U id msg ≤
        (n : ℝ) * (binEntropy ebar + ebar * log2 ((Fintype.card Alph - 1 : ℕ) : ℝ)) := by
      rw [hsum_lin] at hcond_sum; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (le_trans hmono_phi (fano_rhs_le_binEntropy_mul_log2 hS (le_trans hebar0 herr) hε)) hn_pos.le)
  unfold mutualInfo at hMI_le; rw [hU_ent] at hMI_le; linarith

end FanoAndSigmaIndex

end PNP.Cha07InfoCompressionCore
