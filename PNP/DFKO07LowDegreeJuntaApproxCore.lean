/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DFKO07BoundedFourierTailCore

/-!
# Low-Degree Junta Approximation, Nisan–Szegedy Bound, & DFKO07 Small-Influence Tail Dichotomy

This module develops the core structural engine of Dinur, Friedgut, Kindler, and O'Donnell,
*On the Fourier tails of bounded functions over the discrete cube*, Israel J. Math.
160(1):389–412 (2007), `doi:10.1007/s11856-007-0068-9`.

## Contents

1. **Heavy coordinates and cardinality budget:**
   Defines `heavyCoords f τ = {i | τ ≤ coordInf i f}` and proves the unconditional degree-`k`
   cardinality bound `|heavyCoords p τ| ≤ ⌊k / τ⌋` whenever `HasDegreeLe k p` and `‖p‖₂² ≤ 1`.
2. **Exact degree-`k` Boolean junta theorem (Nisan–Szegedy 1994 / DFKO `ε = 0` case):**
   Proves Boolean-cube Schwartz–Zippel (`schwartz_zippel_cube`: every nonzero degree-`≤ d`
   polynomial is nonzero on at least a `2^{-d}` fraction of the cube), deduces
   `Inf_i(f) ≥ 2^{-(k - 1)}` for every relevant variable of a `{±1}`-valued degree-`≤ k` function,
   and concludes `|relevantCoords f| ≤ k · 2^{k - 1}` (`nisan_szegedy_relevant_vars_le`).
3. **Coordinate splitting, Fubini, block independence, and fiber hypercontractivity:**
   Builds the cube-splitting equivalence `splitEquiv` for any `e : Fin mA ⊕ Fin mB ≃ Fin n`,
   proves Fubini (`unifExpect_split`), character factorization (`chi_merge`), product independence
   for disjoint coordinate blocks (`prob_forall_of_coloring`), and fiber second-moment bounds for
   `L²` energy and coordinate influences.
4. **Degree-`k` small-influence large-deviation theorem:**
   Proves by induction on `k` (greedy `M`-block balancing for `k = 1`, and `(y, z₁, z₂)`
   bipartition decoupling for `k - 1 → k`) that every degree-`≤ k` polynomial `h` with
   `Var(h) = 1` and `∀ i, Inf_i(h) ≤ dfkoNormTheta (k - 1) T` satisfies
   `Pr[|h| ≥ T] ≥ dfkoNormBeta (k - 1) T`, with both parameters strictly positive and completely
   independent of the ambient dimension `n`.
5. **Bounded-function tail-vs.-junta dichotomy:**
   Combines the fiber decomposition on `J = heavyCoords (lowDeg k f) (dfkoJuntaTau k δ)` with
   the small-influence large-deviation bound and `expect_excessSq_lowDeg_le_fourierTail` to prove
   `dfko07_bounded_dichotomy`: for every `f : {0,1}^n → [-1, 1]`, `k ≥ 1`, and `δ > 0`, either
   `‖f^{≤k} - condExpect J f^{≤k}‖₂² < δ` or `W^{>k}[f] ≥ dfkoTailThreshold k δ > 0`, where
   `|J| ≤ dfkoJuntaSize k δ` is independent of `n`. For `k = 1`, this yields the explicit
   exponential tail bound `72^{-(⌈128 / δ⌉ + 2)}` and polynomial junta size `O(1 / δ⁴)`.
-/

set_option autoImplicit false

namespace PNP.DFKO07LowDegreeJuntaApproxCore

open Finset
open PNP.GKKRWHypercontractivityKKLCore
open PNP.DFKO07BoundedFourierTailCore

/-! ## Section 0: Probability convenience helpers -/

/-- Event probability equals `1` if the predicate holds everywhere. -/
theorem prob_eq_one_of_forall {n : ℕ} {P : (Fin n → Bool) → Prop} (h : ∀ x, P x) :
    prob P = 1 := by
  unfold prob
  have heq : (fun x : Fin n → Bool => @ite ℝ (P x) (Classical.decPred P x) 1 0) =
      fun _ => (1 : ℝ) := by
    funext x
    simp [h x]
  rw [heq, unifExpect_const]

/-- Event probability equals `0` if the predicate never holds. -/
theorem prob_eq_zero_of_forall_not {n : ℕ} {P : (Fin n → Bool) → Prop} (h : ∀ x, ¬ P x) :
    prob P = 0 := by
  unfold prob
  have heq : (fun x : Fin n → Bool => @ite ℝ (P x) (Classical.decPred P x) 1 0) =
      fun _ => (0 : ℝ) := by
    funext x
    simp [h x]
  rw [heq, unifExpect_const]

/-- Pointwise-equivalent predicates have equal probabilities. -/
theorem prob_congr {n : ℕ} {P Q : (Fin n → Bool) → Prop} (h : ∀ x, P x ↔ Q x) :
    prob P = prob Q := by
  unfold prob
  congr 1
  funext x
  by_cases hp : P x
  · simp [hp, (h x).mp hp]
  · simp [hp, (h x).not.mp hp]

/-- Rewrite `prob P` using any decidable instance on `P`. -/
theorem prob_eq_unifExpect_ite {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    prob P = unifExpect (fun x => if P x then (1 : ℝ) else 0) := by
  unfold prob
  congr 1
  funext x
  by_cases hx : P x <;> simp [hx]

/-- Scaling an event probability by a constant equals expectation of the scaled indicator. -/
theorem mul_prob_eq_unifExpect {n : ℕ} (c : ℝ) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    c * prob P = unifExpect (fun x => if P x then c else 0) := by
  rw [prob_eq_unifExpect_ite P, ← unifExpect_mul_const]
  congr 1
  funext x
  split_ifs <;> ring

/-! ## Section 1: Heavy coordinates and cardinality budget -/

/-- The set of coordinates whose influence on `f` is at least `τ`. -/
noncomputable def heavyCoords {n : ℕ} (f : (Fin n → Bool) → ℝ) (τ : ℝ) : Finset (Fin n) :=
  letI : DecidablePred (fun i : Fin n => τ ≤ coordInf i f) := Classical.decPred _
  Finset.univ.filter (fun i => τ ≤ coordInf i f)

/-- Membership criterion for `heavyCoords`. -/
theorem mem_heavyCoords {n : ℕ} (f : (Fin n → Bool) → ℝ) (τ : ℝ) (i : Fin n) :
    i ∈ heavyCoords f τ ↔ τ ≤ coordInf i f := by
  unfold heavyCoords
  simp

/-- Coordinates outside `heavyCoords f τ` have influence strictly below `τ`. -/
theorem coordInf_lt_of_not_mem_heavyCoords {n : ℕ} {f : (Fin n → Bool) → ℝ} {τ : ℝ} {i : Fin n}
    (hi : i ∉ heavyCoords f τ) : coordInf i f < τ :=
  lt_of_not_ge ((mem_heavyCoords f τ i).not.mp hi)

/-- Cardinality of `heavyCoords f τ` times `τ` is bounded by the total influence `I(f)`. -/
theorem card_heavyCoords_mul_le_totalInf {n : ℕ} (f : (Fin n → Bool) → ℝ) (τ : ℝ) :
    ((heavyCoords f τ).card : ℝ) * τ ≤ totalInf f := by
  unfold totalInf
  calc ((heavyCoords f τ).card : ℝ) * τ
      = ∑ _i ∈ heavyCoords f τ, τ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ heavyCoords f τ, coordInf i f :=
        Finset.sum_le_sum (fun i hi => (mem_heavyCoords f τ i).mp hi)
    _ ≤ ∑ i : Fin n, coordInf i f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => coordInf_nonneg i f)

/-- For any degree-`≤ k` polynomial `p`, `|heavyCoords p τ| ≤ k · ‖p‖₂² / τ`. -/
theorem card_heavyCoords_le_of_deg_le {n k : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : HasDegreeLe k p) {τ : ℝ} (hτ : 0 < τ) :
    ((heavyCoords p τ).card : ℝ) ≤ (k : ℝ) * l2NormSq p / τ := by
  rw [le_div_iff₀ hτ]
  exact (card_heavyCoords_mul_le_totalInf p τ).trans (totalInf_le_deg_mul_l2NormSq hp)

/-- Natural-number cardinality bound `|heavyCoords p τ| ≤ ⌊k / τ⌋` when `‖p‖₂² ≤ 1`. -/
theorem card_heavyCoords_le_nat {n k : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : HasDegreeLe k p) (hl2 : l2NormSq p ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    (heavyCoords p τ).card ≤ Nat.floor ((k : ℝ) / τ) := by
  refine Nat.le_floor ?_
  calc ((heavyCoords p τ).card : ℝ)
      ≤ (k : ℝ) * l2NormSq p / τ := card_heavyCoords_le_of_deg_le hp hτ
    _ ≤ (k : ℝ) * 1 / τ := by gcongr
    _ = (k : ℝ) / τ := by rw [mul_one]

/-! ## Section 2: Exact degree-`k` Boolean junta theorem (Nisan–Szegedy 1994) -/

/-- The set of coordinates with strictly positive influence on `f`. -/
noncomputable def relevantCoords {n : ℕ} (f : (Fin n → Bool) → ℝ) : Finset (Fin n) :=
  letI : DecidablePred (fun i : Fin n => 0 < coordInf i f) := Classical.decPred _
  Finset.univ.filter (fun i => 0 < coordInf i f)

/-- Membership criterion for `relevantCoords`. -/
theorem mem_relevantCoords {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    i ∈ relevantCoords f ↔ 0 < coordInf i f := by
  unfold relevantCoords
  simp

/-- Every function is an exact junta on its set of relevant (positive-influence) coordinates. -/
theorem isJunta_relevantCoords {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    IsJunta (relevantCoords f) f := by
  rw [isJunta_iff_fourierHat_supported]
  intro s hs
  push Not at hs
  obtain ⟨i, hsi, hi⟩ := hs
  have hzero : coordInf i f = 0 :=
    le_antisymm (not_lt.mp ((mem_relevantCoords f i).not.mp hi)) (coordInf_nonneg i f)
  rw [coordInf_eq_sum_fourierHat_sq] at hzero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => by
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _)).mp hzero s (Finset.mem_univ s)
  simp only [hsi, ↓reduceIte] at hterm
  exact sq_eq_zero_iff.mp hterm

/-- **Boolean-cube Schwartz–Zippel lemma:** every nonzero degree-`≤ d` polynomial `g` on
`{0,1}^n` is nonzero on at least a `2^{-d}` fraction of the cube. -/
theorem schwartz_zippel_cube :
    ∀ (d : ℕ) {n : ℕ} {g : (Fin n → Bool) → ℝ},
      HasDegreeLe d g → (∃ x, g x ≠ 0) →
      1 / (2 : ℝ) ^ d ≤ prob (fun x => g x ≠ 0) := by
  intro d
  induction d with
  | zero =>
    intro n g hg ⟨x₀, hx₀⟩
    have hconst : ∀ x, g x = fourierHat g (fun _ => false) := by
      intro x
      rw [fourier_inversion g x]
      have hterm : ∀ s : Fin n → Bool,
          fourierHat g s * chi s x =
            if s = (fun _ => false) then fourierHat g (fun _ => false) else 0 := by
        intro s
        split_ifs with hs
        · rw [hs, chi_zero_left, mul_one]
        · rw [hg s ((zero_lt_wt_iff s).mpr hs), zero_mul]
      simp_rw [hterm]
      simp
    have hall : ∀ x, g x ≠ 0 := by
      intro x
      rw [hconst x, ← hconst x₀]
      exact hx₀
    rw [prob_eq_one_of_forall hall]
    norm_num
  | succ d ih =>
    intro n g hg hne
    by_cases hlow : HasDegreeLe d g
    · have hpow : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ d)
      calc 1 / (2 : ℝ) ^ (d + 1)
          ≤ 1 / (2 : ℝ) ^ d := by gcongr
        _ ≤ prob (fun x => g x ≠ 0) := ih hlow hne
    · unfold HasDegreeLe at hlow
      push Not at hlow
      obtain ⟨s, hsgt, hshat⟩ := hlow
      have hwtpos : 0 < wt s := Nat.zero_lt_of_lt hsgt
      have hsne : s ≠ (fun _ => false) := (zero_lt_wt_iff s).mp hwtpos
      obtain ⟨i, hsi⟩ : ∃ i : Fin n, s i = true := by
        by_contra hall
        push Not at hall
        apply hsne
        funext j
        cases h : s j
        · rfl
        · exact False.elim (hall j h)
      set g₁ := coordDeriv i g
      have hg₁_deg : HasDegreeLe d g₁ := coordDeriv_hasDegreeLe hg i
      have hg₁_hat : fourierHat g₁ (Function.update s i false) ≠ 0 := by
        rw [fourierHat_coordDeriv]
        have hupd : Function.update (Function.update s i false) i true = s := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hsi]
          · simp [Function.update_of_ne hji]
        simp [hupd, hshat]
      have hg₁_ne : ∃ x, g₁ x ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : g₁ = fun _ => 0 := funext hall
        rw [hzero, fourierHat_const] at hg₁_hat
        simp at hg₁_hat
      have hih := ih hg₁_deg hg₁_ne
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x => Function.update x i (!x i)
          invFun := fun x => Function.update x i (!x i)
          left_inv := fun x => by
            funext j
            by_cases hji : j = i
            · subst hji; simp
            · simp [Function.update_of_ne hji]
          right_inv := fun x => by
            funext j
            by_cases hji : j = i
            · subst hji; simp
            · simp [Function.update_of_ne hji] }
      have himp : ∀ x, g₁ x ≠ 0 → g x ≠ 0 ∨ g (flip x) ≠ 0 := by
        intro x hx
        by_contra hboth
        push Not at hboth
        obtain ⟨h1, h2⟩ := hboth
        apply hx
        show (g (Function.update x i false) - g (Function.update x i true)) / 2 = 0
        cases hxi : x i
        · have hf : Function.update x i false = x := Function.update_eq_self_iff.mpr hxi.symm
          have ht : Function.update x i true = flip x := by simp [flip, hxi]
          rw [hf, ht, h1, h2]
          ring
        · have ht : Function.update x i true = x := Function.update_eq_self_iff.mpr hxi.symm
          have hf : Function.update x i false = flip x := by simp [flip, hxi]
          rw [hf, ht, h1, h2]
          ring
      have hbound : prob (fun x => g₁ x ≠ 0) ≤ 2 * prob (fun x => g x ≠ 0) := by
        calc prob (fun x => g₁ x ≠ 0)
            ≤ prob (fun x => g x ≠ 0 ∨ g (flip x) ≠ 0) := prob_mono himp
          _ ≤ prob (fun x => g x ≠ 0) + prob (fun x => g (flip x) ≠ 0) := prob_or_le _ _
          _ = prob (fun x => g x ≠ 0) + prob (fun x => g x ≠ 0) := by
              rw [prob_comp_equiv flip (fun x => g x ≠ 0)]
          _ = 2 * prob (fun x => g x ≠ 0) := by ring
      have hhalf : 1 / (2 : ℝ) ^ (d + 1) = (1 / (2 : ℝ) ^ d) / 2 := by
        rw [pow_succ]
        field_simp
      rw [hhalf]
      linarith

/-- For a `{±1}`-valued degree-`≤ k` function (`k ≥ 1`), every relevant variable has influence
at least `2^{-(k - 1)}`. -/
theorem boolean_deg_le_coordInf_ge {n k : ℕ} (hk : 1 ≤ k) {f : (Fin n → Bool) → ℝ}
    (hbool : ∀ x, f x = 1 ∨ f x = -1) (hf : HasDegreeLe k f) {i : Fin n}
    (hrel : 0 < coordInf i f) :
    1 / (2 : ℝ) ^ (k - 1) ≤ coordInf i f := by
  classical
  have hsq_eq : ∀ x, coordDeriv i f x ^ 2 = if coordDeriv i f x ≠ 0 then (1 : ℝ) else 0 := by
    intro x
    unfold coordDeriv
    rcases hbool (Function.update x i false) with h1 | h1 <;>
      rcases hbool (Function.update x i true) with h2 | h2 <;>
      norm_num [h1, h2]
  have hinf_eq : coordInf i f = prob (fun x => coordDeriv i f x ≠ 0) := by
    rw [prob_eq_unifExpect_ite (fun x => coordDeriv i f x ≠ 0)]
    unfold coordInf l2NormSq
    congr 1
    funext x
    exact hsq_eq x
  rw [hinf_eq]
  have hne : ∃ x, coordDeriv i f x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : coordInf i f = 0 := by
      rw [hinf_eq]
      exact prob_eq_zero_of_forall_not (fun x hx => hx (hall x))
    linarith
  have hk_eq : k - 1 + 1 = k := by omega
  have hdeg : HasDegreeLe (k - 1) (coordDeriv i f) :=
    coordDeriv_hasDegreeLe (hk_eq.symm ▸ hf) i
  exact schwartz_zippel_cube (k - 1) hdeg hne

/-- **Exact Degree-`k` Boolean Junta Theorem (Nisan–Szegedy 1994 / DFKO `ε = 0`):**
every `{±1}`-valued function of Fourier degree `≤ k` depends on at most `k · 2^{k - 1}`
variables. -/
theorem nisan_szegedy_relevant_vars_le {n k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hbool : ∀ x, f x = 1 ∨ f x = -1) (hf : HasDegreeLe k f) :
    (relevantCoords f).card ≤ k * 2 ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : relevantCoords f = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hpos := (mem_relevantCoords f i).mp hi
      have hzero : coordInf i f = 0 := by
        unfold coordInf l2NormSq
        rw [coordDeriv_eq_zero_of_deg_zero hf i]
        simp [unifExpect_const]
      linarith
    simp [hempty]
  · have hl2 : l2NormSq f = 1 := by
      unfold l2NormSq
      have h1 : (fun x => f x ^ 2) = fun _ => (1 : ℝ) := by
        funext x
        rcases hbool x with hx | hx <;> simp [hx]
      rw [h1, unifExpect_const]
    have hbud : totalInf f ≤ (k : ℝ) := by
      have h := totalInf_le_deg_mul_l2NormSq hf
      rw [hl2, mul_one] at h
      exact h
    have hlow : ((relevantCoords f).card : ℝ) * (1 / (2 : ℝ) ^ (k - 1)) ≤ totalInf f := by
      unfold totalInf
      calc ((relevantCoords f).card : ℝ) * (1 / (2 : ℝ) ^ (k - 1))
          = ∑ _i ∈ relevantCoords f, (1 / (2 : ℝ) ^ (k - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ relevantCoords f, coordInf i f :=
            Finset.sum_le_sum (fun i hi =>
              boolean_deg_le_coordInf_ge hk hbool hf ((mem_relevantCoords f i).mp hi))
        _ ≤ ∑ i : Fin n, coordInf i f :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => coordInf_nonneg i f)
    have hreal : ((relevantCoords f).card : ℝ) ≤ ((k * 2 ^ (k - 1) : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := two_pow_pos (k - 1)
      push_cast
      have hdiv_eq : ((relevantCoords f).card : ℝ) / (2 : ℝ) ^ (k - 1) =
          ((relevantCoords f).card : ℝ) * (1 / (2 : ℝ) ^ (k - 1)) := by ring
      have hcomb : ((relevantCoords f).card : ℝ) / (2 : ℝ) ^ (k - 1) ≤ (k : ℝ) := by
        rw [hdiv_eq]
        exact hlow.trans hbud
      exact (div_le_iff₀ hpos).mp hcomb
    exact_mod_cast hreal

/-! ## Section 3: Coordinate splitting, Fubini, block independence, & fiber moments -/

/-- Construct an explicit coordinate-splitting equivalence `Fin A.card ⊕ Fin Aᶜ.card ≃ Fin n`
for any subset `A : Finset (Fin n)`. -/
noncomputable def subsetSplitEquiv {n : ℕ} (A : Finset (Fin n)) :
    Fin A.card ⊕ Fin Aᶜ.card ≃ Fin n :=
  let eA : Fin A.card ≃ {i : Fin n // i ∈ A} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eB : Fin Aᶜ.card ≃ {i : Fin n // i ∉ A} :=
    (Fintype.equivFinOfCardEq (by
      have hc : Fintype.card {i : Fin n // i ∉ A} = Fintype.card {i : Fin n // i ∈ Aᶜ} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp))
      rw [hc, Fintype.card_coe])).symm
  (Equiv.sumCongr eA eB).trans (Equiv.sumCompl (· ∈ A))

/-- Left summands of `subsetSplitEquiv A` land inside `A`. -/
theorem subsetSplitEquiv_inl_mem {n : ℕ} (A : Finset (Fin n)) (a : Fin A.card) :
    subsetSplitEquiv A (Sum.inl a) ∈ A := by
  unfold subsetSplitEquiv
  exact ((Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm a).2

/-- Right summands of `subsetSplitEquiv A` land outside `A`. -/
theorem subsetSplitEquiv_inr_not_mem {n : ℕ} (A : Finset (Fin n)) (b : Fin Aᶜ.card) :
    subsetSplitEquiv A (Sum.inr b) ∉ A := by
  unfold subsetSplitEquiv
  let eB : {i : Fin n // i ∉ A} ≃ Fin Aᶜ.card := Fintype.equivFinOfCardEq (by
    have hc : Fintype.card {i : Fin n // i ∉ A} = Fintype.card {i : Fin n // i ∈ Aᶜ} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp))
    rw [hc, Fintype.card_coe])
  exact (eB.symm b).2

/-- Merge two Boolean vectors `y : Fin mA → Bool` and `z : Fin mB → Bool` along an equivalence
`e : Fin mA ⊕ Fin mB ≃ Fin n`. -/
def mergeVec {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (y : Fin mA → Bool) (z : Fin mB → Bool) : Fin n → Bool :=
  fun i => Sum.elim y z (e.symm i)

/-- The cube-splitting bijection `((Fin mA → Bool) × (Fin mB → Bool)) ≃ (Fin n → Bool)`. -/
def splitEquiv {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n) :
    ((Fin mA → Bool) × (Fin mB → Bool)) ≃ (Fin n → Bool) where
  toFun p := mergeVec e p.1 p.2
  invFun x := (fun a => x (e (Sum.inl a)), fun b => x (e (Sum.inr b)))
  left_inv p := by
    ext a
    · simp [mergeVec]
    · simp [mergeVec]
  right_inv x := by
    funext i
    simp only [mergeVec]
    cases h : e.symm i with
    | inl a =>
      have hi : e (Sum.inl a) = i := by simpa [h] using e.apply_symm_apply i
      simp [hi]
    | inr b =>
      have hi : e (Sum.inr b) = i := by simpa [h] using e.apply_symm_apply i
      simp [hi]

/-- Evaluating `mergeVec` on a left coordinate returns `y`. -/
@[simp] theorem mergeVec_inl {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (y : Fin mA → Bool) (z : Fin mB → Bool) (a : Fin mA) :
    mergeVec e y z (e (Sum.inl a)) = y a := by
  simp [mergeVec]

/-- Evaluating `mergeVec` on a right coordinate returns `z`. -/
@[simp] theorem mergeVec_inr {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (y : Fin mA → Bool) (z : Fin mB → Bool) (b : Fin mB) :
    mergeVec e y z (e (Sum.inr b)) = z b := by
  simp [mergeVec]

/-- Cardinality identity `mA + mB = n` for a coordinate split `e : Fin mA ⊕ Fin mB ≃ Fin n`. -/
theorem split_card_eq {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n) : mA + mB = n := by
  have h := Fintype.card_congr e
  simpa using h

/-- **Fubini's theorem on the Boolean cube:** uniform expectation factors over any split. -/
theorem unifExpect_split {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (F : (Fin n → Bool) → ℝ) :
    unifExpect F =
      unifExpect (fun y : Fin mA → Bool => unifExpect (fun z : Fin mB → Bool => F (mergeVec e y z))) := by
  unfold unifExpect
  rw [← Equiv.sum_comp (splitEquiv e) F, Fintype.sum_prod_type]
  simp only [splitEquiv, Equiv.coe_fn_mk]
  rw [← Finset.sum_div, div_div, ← pow_add, add_comm mB mA, split_card_eq e]

/-- Swapping the order of two nested uniform expectations. -/
theorem unifExpect_comm {mA mB : ℕ}
    (F : (Fin mA → Bool) → (Fin mB → Bool) → ℝ) :
    unifExpect (fun y => unifExpect (fun z => F y z)) =
      unifExpect (fun z => unifExpect (fun y => F y z)) := by
  unfold unifExpect
  simp_rw [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm ((2 : ℝ) ^ mB)]

/-- Walsh characters factor cleanly across `mergeVec`. -/
theorem chi_merge {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (sA y : Fin mA → Bool) (sB z : Fin mB → Bool) :
    chi (mergeVec e sA sB) (mergeVec e y z) = chi sA y * chi sB z := by
  unfold chi
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  simp [mergeVec]

/-- Hamming weight adds across `mergeVec`. -/
theorem wt_merge {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (sA : Fin mA → Bool) (sB : Fin mB → Bool) :
    wt (mergeVec e sA sB) = wt sA + wt sB := by
  unfold wt
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp [mergeVec]

/-- Updating a right coordinate in `mergeVec` commutes with `mergeVec`. -/
theorem update_mergeVec_inr {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (y : Fin mA → Bool) (z : Fin mB → Bool) (b : Fin mB) (v : Bool) :
    Function.update (mergeVec e y z) (e (Sum.inr b)) v =
      mergeVec e y (Function.update z b v) := by
  funext i
  by_cases hi : i = e (Sum.inr b)
  · subst hi; simp [mergeVec]
  · rw [Function.update_of_ne hi]
    simp only [mergeVec]
    cases h : e.symm i with
    | inl a => simp
    | inr b' =>
      have hne : b' ≠ b := by
        intro heq
        subst heq
        apply hi
        simpa [h] using (e.apply_symm_apply i).symm
      simp [Function.update_of_ne hne]

/-- Updating a left coordinate in `mergeVec` commutes with `mergeVec`. -/
theorem update_mergeVec_inl {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (y : Fin mA → Bool) (z : Fin mB → Bool) (a : Fin mA) (v : Bool) :
    Function.update (mergeVec e y z) (e (Sum.inl a)) v =
      mergeVec e (Function.update y a v) z := by
  funext i
  by_cases hi : i = e (Sum.inl a)
  · subst hi; simp [mergeVec]
  · rw [Function.update_of_ne hi]
    simp only [mergeVec]
    cases h : e.symm i with
    | inr b => simp
    | inl a' =>
      have hne : a' ≠ a := by
        intro heq
        subst heq
        apply hi
        simpa [h] using (e.apply_symm_apply i).symm
      simp [Function.update_of_ne hne]

/-- Exact Fourier coefficients of a fiber restriction `z ↦ h (mergeVec e y z)`. -/
theorem fourierHat_fiber {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (h : (Fin n → Bool) → ℝ) (y : Fin mA → Bool) (sB : Fin mB → Bool) :
    fourierHat (fun z => h (mergeVec e y z)) sB =
      ∑ sA : Fin mA → Bool, fourierHat h (mergeVec e sA sB) * chi sA y := by
  have hexp : (fun z : Fin mB → Bool => h (mergeVec e y z)) =
      fun z => ∑ tB : Fin mB → Bool,
        (∑ sA : Fin mA → Bool, fourierHat h (mergeVec e sA tB) * chi sA y) * chi tB z := by
    funext z
    rw [fourier_inversion h (mergeVec e y z), ← Equiv.sum_comp (splitEquiv e),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun tB _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun sA _ => ?_)
    simp only [splitEquiv, Equiv.coe_fn_mk, chi_merge]
    ring
  rw [hexp]
  exact fourierHat_sum_chi _ sB

/-- Exact Fourier coefficients of a left-fiber restriction `y ↦ h (mergeVec e y z)`. -/
theorem fourierHat_fiber_left {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (h : (Fin n → Bool) → ℝ) (z : Fin mB → Bool) (sA : Fin mA → Bool) :
    fourierHat (fun y => h (mergeVec e y z)) sA =
      ∑ sB : Fin mB → Bool, fourierHat h (mergeVec e sA sB) * chi sB z := by
  let eSwap : Fin mB ⊕ Fin mA ≃ Fin n := (Equiv.sumComm _ _).trans e
  have hswap : ∀ z' y', mergeVec e y' z' = mergeVec eSwap z' y' := by
    intro z' y'
    funext i
    simp only [mergeVec, eSwap, Equiv.symm_trans_apply]
    cases e.symm i <;> rfl
  have heq : (fun y => h (mergeVec e y z)) = fun y => h (mergeVec eSwap z y) :=
    funext (fun y => congrArg h (hswap z y))
  rw [heq, fourierHat_fiber eSwap h z sA]
  refine Finset.sum_congr rfl (fun sB _ => ?_)
  rw [hswap sB sA]

/-- Restricting coordinates preserves Fourier degree bounds. -/
theorem fiber_hasDegreeLe {n mA mB k : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    {h : (Fin n → Bool) → ℝ} (hh : HasDegreeLe k h) (y : Fin mA → Bool) :
    HasDegreeLe k (fun z => h (mergeVec e y z)) := by
  intro sB hsB
  rw [fourierHat_fiber]
  refine Finset.sum_eq_zero (fun sA _ => ?_)
  have hgt : k < wt (mergeVec e sA sB) := by
    rw [wt_merge]
    omega
  rw [hh _ hgt, zero_mul]

/-- Coordinate derivatives on a fiber match global coordinate derivatives. -/
theorem fiber_coordDeriv {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (h : (Fin n → Bool) → ℝ) (y : Fin mA → Bool) (b : Fin mB) (z : Fin mB → Bool) :
    coordDeriv b (fun z' => h (mergeVec e y z')) z =
      coordDeriv (e (Sum.inr b)) h (mergeVec e y z) := by
  unfold coordDeriv
  rw [update_mergeVec_inr, update_mergeVec_inr]

/-- Average squared `L²` norm of fibers equals global `L²` norm squared. -/
theorem unifExpect_fiber_l2NormSq {n mA mB : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (h : (Fin n → Bool) → ℝ) :
    unifExpect (fun y => l2NormSq (fun z => h (mergeVec e y z))) = l2NormSq h := by
  unfold l2NormSq
  exact (unifExpect_split e (fun x => h x ^ 2)).symm

/-- **Fiber `L²` second-moment bound via hypercontractivity:**
`𝔼_y[‖h_y‖₂⁴] ≤ 9^k ‖h‖₂⁴` for every degree-`≤ k` polynomial `h`. -/
theorem unifExpect_fiber_l2NormSq_sq_le {n mA mB k : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    {h : (Fin n → Bool) → ℝ} (hh : HasDegreeLe k h) :
    unifExpect (fun y => l2NormSq (fun z => h (mergeVec e y z)) ^ 2) ≤
      (9 : ℝ) ^ k * l2NormSq h ^ 2 := by
  calc unifExpect (fun y => l2NormSq (fun z => h (mergeVec e y z)) ^ 2)
      ≤ unifExpect (fun y => unifExpect (fun z => h (mergeVec e y z) ^ 4)) := by
        refine unifExpect_mono (fun y => ?_)
        have hcs := sq_unifExpect_le_unifExpect_sq (fun z => h (mergeVec e y z) ^ 2)
        have h4 : (fun z => (h (mergeVec e y z) ^ 2) ^ 2) = fun z => h (mergeVec e y z) ^ 4 := by
          funext z; ring
        rw [h4] at hcs
        exact hcs
    _ = unifExpect (fun x => h x ^ 4) := (unifExpect_split e (fun x => h x ^ 4)).symm
    _ ≤ (9 : ℝ) ^ k * l2NormSq h ^ 2 := hypercontractive_two_to_four hh

/-- **Fiber influence second-moment bound via hypercontractivity:**
`𝔼_y[Inf_b(h_y)²] ≤ 9^k Inf_{e(inr b)}(h)²` for every degree-`≤ (k + 1)` polynomial `h`. -/
theorem unifExpect_fiber_coordInf_sq_le {n mA mB k : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    {h : (Fin n → Bool) → ℝ} (hh : HasDegreeLe (k + 1) h) (b : Fin mB) :
    unifExpect (fun y => coordInf b (fun z => h (mergeVec e y z)) ^ 2) ≤
      (9 : ℝ) ^ k * coordInf (e (Sum.inr b)) h ^ 2 := by
  have heq : (fun y : Fin mA → Bool => coordInf b (fun z => h (mergeVec e y z)) ^ 2) =
      fun y => l2NormSq (fun z => coordDeriv (e (Sum.inr b)) h (mergeVec e y z)) ^ 2 := by
    funext y
    congr 1
    unfold coordInf l2NormSq
    congr 1
    funext z
    rw [fiber_coordDeriv]
  rw [heq]
  exact unifExpect_fiber_l2NormSq_sq_le e (coordDeriv_hasDegreeLe hh (e (Sum.inr b)))

/-- Two juntas on disjoint coordinate sets are statistically independent under uniform expectation. -/
theorem unifExpect_mul_of_disjoint_juntas {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {F G : (Fin n → Bool) → ℝ} (hF : IsJunta A F) (hG : IsJunta B G) :
    unifExpect (fun x => F x * G x) = unifExpect F * unifExpect G := by
  set e := subsetSplitEquiv A
  rw [unifExpect_split e (fun x => F x * G x), unifExpect_split e F, unifExpect_split e G]
  have hF_indep : ∀ y z, F (mergeVec e y z) = F (mergeVec e y (fun _ => false)) := by
    intro y z
    refine hF _ _ (fun i hi => ?_)
    cases h : e.symm i with
    | inl a => simp [mergeVec, h]
    | inr b =>
      exfalso
      have hi' : e (Sum.inr b) = i := by simpa [h] using e.apply_symm_apply i
      exact subsetSplitEquiv_inr_not_mem A b (hi'.symm ▸ hi)
  have hG_indep : ∀ y z, G (mergeVec e y z) = G (mergeVec e (fun _ => false) z) := by
    intro y z
    refine hG _ _ (fun i hi => ?_)
    have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
    cases h : e.symm i with
    | inr b => simp [mergeVec, h]
    | inl a =>
      exfalso
      have hi' : e (Sum.inl a) = i := by simpa [h] using e.apply_symm_apply i
      exact hnotA (hi'.symm ▸ subsetSplitEquiv_inl_mem A a)
  have hLHS : unifExpect (fun y => unifExpect (fun z => F (mergeVec e y z) * G (mergeVec e y z))) =
      unifExpect (fun y => F (mergeVec e y (fun _ => false))) *
        unifExpect (fun z => G (mergeVec e (fun _ => false) z)) := by
    have hinner : ∀ y, unifExpect (fun z => F (mergeVec e y z) * G (mergeVec e y z)) =
        F (mergeVec e y (fun _ => false)) *
          unifExpect (fun z => G (mergeVec e (fun _ => false) z)) := by
      intro y
      have hfun : (fun z => F (mergeVec e y z) * G (mergeVec e y z)) =
          fun z => F (mergeVec e y (fun _ => false)) * G (mergeVec e (fun _ => false) z) := by
        funext z
        rw [hF_indep y z, hG_indep y z]
      rw [hfun, unifExpect_mul_const]
    simp_rw [hinner]
    have hpull : unifExpect (fun y => F (mergeVec e y (fun _ => false)) *
        unifExpect (fun z => G (mergeVec e (fun _ => false) z))) =
        unifExpect (fun z => G (mergeVec e (fun _ => false) z)) *
          unifExpect (fun y => F (mergeVec e y (fun _ => false))) := by
      rw [← unifExpect_mul_const]
      congr 1
      funext y
      ring
    rw [hpull, mul_comm]
  have hF_eval : unifExpect (fun y => unifExpect (fun z => F (mergeVec e y z))) =
      unifExpect (fun y => F (mergeVec e y (fun _ => false))) := by
    congr 1
    funext y
    simp_rw [hF_indep y]
    exact unifExpect_const _
  have hG_eval : unifExpect (fun y => unifExpect (fun z => G (mergeVec e y z))) =
      unifExpect (fun z => G (mergeVec e (fun _ => false) z)) := by
    simp_rw [hG_indep]
    exact unifExpect_const _
  rw [hLHS, hF_eval, hG_eval]

/-- Product of expectations for any family of juntas supported on pairwise disjoint blocks of a
coordinate coloring `col : Fin n → Fin M`. -/
theorem unifExpect_prod_of_coloring {n M : ℕ} (col : Fin n → Fin M)
    (F : Fin M → (Fin n → Bool) → ℝ)
    (hF : ∀ r : Fin M, IsJunta (Finset.univ.filter (fun i => col i = r)) (F r)) :
    ∀ s : Finset (Fin M),
      unifExpect (fun x => ∏ r ∈ s, F r x) = ∏ r ∈ s, unifExpect (F r) := by
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [unifExpect_const]
  | @insert r s hr ih =>
    have hprod_eq : (fun x => ∏ r' ∈ insert r s, F r' x) =
        fun x => F r x * ∏ r' ∈ s, F r' x := by
      funext x
      rw [Finset.prod_insert hr]
    rw [hprod_eq, Finset.prod_insert hr]
    let A := Finset.univ.filter (fun i : Fin n => col i = r)
    let B := Finset.univ.filter (fun i : Fin n => col i ∈ s)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
      rw [hiA] at hiB
      exact hr hiB
    have hB_junta : IsJunta B (fun x => ∏ r' ∈ s, F r' x) := by
      intro x y hxy
      refine Finset.prod_congr rfl (fun r' hr' => ?_)
      refine hF r' x y (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hxy i (by simp [B, hi, hr'])
    rw [unifExpect_mul_of_disjoint_juntas hdisj (hF r) hB_junta, ih]

/-- Product probability for events depending on disjoint blocks of a coordinate coloring. -/
theorem prob_forall_of_coloring {n M : ℕ} (col : Fin n → Fin M)
    (E : Fin M → (Fin n → Bool) → Prop) [∀ r, DecidablePred (E r)]
    (hE : ∀ r : Fin M, IsJunta (Finset.univ.filter (fun i => col i = r))
      (fun x => if E r x then (1 : ℝ) else 0)) :
    prob (fun x => ∀ r : Fin M, E r x) = ∏ r : Fin M, prob (E r) := by
  have hL : prob (fun x => ∀ r : Fin M, E r x) =
      unifExpect (fun x => ∏ r : Fin M, (if E r x then (1 : ℝ) else 0)) := by
    rw [prob_eq_unifExpect_ite (fun x => ∀ r : Fin M, E r x)]
    congr 1
    funext x
    by_cases hall : ∀ r : Fin M, E r x
    · have hp : (∏ r : Fin M, if E r x then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one (fun r _ => by simp [hall r])
      rw [hp]
      simp [hall]
    · push Not at hall
      obtain ⟨r₀, hr₀⟩ := hall
      have hnot : ¬ ∀ r : Fin M, E r x := fun h => hr₀ (h r₀)
      have hp : (∏ r : Fin M, if E r x then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
      rw [hp]
      simp [hnot]
  rw [hL, unifExpect_prod_of_coloring col (fun r x => if E r x then (1 : ℝ) else 0) hE Finset.univ]
  exact Finset.prod_congr rfl (fun r _ => (prob_eq_unifExpect_ite (E r)).symm)

/-! ## Section 4: Base case `k = 1` (greedy balanced coloring & linear large deviation) -/

/-- **Greedy `M`-block balancing:** any nonnegative weights `w : Fin n → ℝ` bounded above by
`θ ≥ 0` can be partitioned into `M ≥ 1` blocks whose sums differ by at most `θ`. -/
theorem exists_balanced_coloring {n M : ℕ} (hM : 1 ≤ M) (w : Fin n → ℝ)
    (θ : ℝ) (hθ : 0 ≤ θ) (hw0 : ∀ i, 0 ≤ w i) (hwθ : ∀ i, w i ≤ θ) :
    ∃ col : Fin n → Fin M,
      ∀ r₁ r₂ : Fin M,
        (∑ i ∈ Finset.univ.filter (fun i => col i = r₁), w i) -
          (∑ i ∈ Finset.univ.filter (fun i => col i = r₂), w i) ≤ θ := by
  have hgen : ∀ s : Finset (Fin n),
      ∃ col : Fin n → Fin M,
        ∀ r₁ r₂ : Fin M,
          (∑ i ∈ s.filter (fun i => col i = r₁), w i) -
            (∑ i ∈ s.filter (fun i => col i = r₂), w i) ≤ θ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ⟨0, by omega⟩, fun r₁ r₂ => ?_⟩
      simp only [Finset.filter_empty, Finset.sum_empty, sub_self]
      exact hθ
    | @insert a s ha ih =>
      obtain ⟨col, hcol⟩ := ih
      let B : Fin M → ℝ := fun r => ∑ i ∈ s.filter (fun i => col i = r), w i
      have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨r₀, _, hr₀⟩ := Finset.exists_min_image Finset.univ B hne
      let col' : Fin n → Fin M := fun i => if i = a then r₀ else col i
      refine ⟨col', fun r₁ r₂ => ?_⟩
      have hsum : ∀ r : Fin M,
          ∑ i ∈ (insert a s).filter (fun i => col' i = r), w i =
            (if r = r₀ then w a else 0) + B r := by
        intro r
        rw [Finset.filter_insert]
        have hfilt : s.filter (fun i => col' i = r) = s.filter (fun i => col i = r) := by
          refine Finset.filter_congr (fun i hi => ?_)
          have hia : i ≠ a := fun heq => ha (heq ▸ hi)
          simp [col', hia]
        rw [hfilt]
        by_cases hr : r = r₀
        · subst hr
          have hnotmem : a ∉ s.filter (fun i => col i = r) := fun h => ha (Finset.mem_filter.mp h).1
          simp [col', Finset.sum_insert hnotmem, B]
        · have hne' : r₀ ≠ r := Ne.symm hr
          simp [col', hne', hr, B]
      rw [hsum r₁, hsum r₂]
      by_cases h1 : r₁ = r₀
      · subst h1
        have hmin : B r₁ ≤ B r₂ := hr₀ r₂ (Finset.mem_univ r₂)
        by_cases h2 : r₂ = r₁
        · subst h2
          simp only [↓reduceIte, sub_self]
          exact hθ
        · simp only [↓reduceIte, h2, zero_add]
          linarith [hwθ a, hmin]
      · by_cases h2 : r₂ = r₀
        · subst h2
          simp only [h1, ↓reduceIte, zero_add]
          linarith [hcol r₁ r₂, hw0 a]
        · simp only [h1, h2, ↓reduceIte, zero_add]
          exact hcol r₁ r₂
  exact hgen Finset.univ

/-- Number of blocks used in the degree-`1` small-influence large-deviation proof. -/
noncomputable def degOneBlocks (T : ℝ) : ℕ :=
  Nat.ceil (4 * T ^ 2) + 1

/-- `degOneBlocks T` is always at least `1`. -/
theorem one_le_degOneBlocks (T : ℝ) : 1 ≤ degOneBlocks T := by
  unfold degOneBlocks
  omega

/-- `4 T² ≤ degOneBlocks T` for every `T : ℝ`. -/
theorem four_sq_le_degOneBlocks (T : ℝ) : 4 * T ^ 2 ≤ (degOneBlocks T : ℝ) := by
  unfold degOneBlocks
  push_cast
  linarith [Nat.le_ceil (4 * T ^ 2)]

/-- Unit indicator vector `e_i : Fin n → Bool` with only coordinate `i` set to `true`. -/
def unitVec {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

/-- `unitVec` is injective. -/
theorem unitVec_injective {n : ℕ} : Function.Injective (unitVec (n := n)) := by
  intro i j hij
  have := congrFun hij i
  simp [unitVec] at this
  exact this

/-- The Hamming weight of `unitVec i` is `1`. -/
theorem wt_unitVec {n : ℕ} (i : Fin n) : wt (unitVec i) = 1 := by
  unfold wt unitVec
  simp

/-- The character `chi (unitVec i) x` equals `sgn (x i)`. -/
theorem chi_unitVec {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    chi (unitVec i) x = sgn (x i) := by
  unfold chi unitVec
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, sgn (decide (j = i) && x j) = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]
  simp [hrest]

/-- Any weight-`1` Boolean vector equals `unitVec i` for a unique `i : Fin n`. -/
theorem eq_unitVec_of_wt_one {n : ℕ} {s : Fin n → Bool} (hs : wt s = 1) :
    ∃ i : Fin n, s = unitVec i := by
  have hne : s ≠ (fun _ => false) := (zero_lt_wt_iff s).mp (by omega)
  obtain ⟨i, hsi⟩ : ∃ i : Fin n, s i = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    cases h : s j
    · rfl
    · exact False.elim (hall j h)
  refine ⟨i, ?_⟩
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, (if s j then 1 else 0) = 0 := by
    unfold wt at hs
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hs
    simp only [hsi, ↓reduceIte] at hs
    omega
  funext j
  by_cases hji : j = i
  · subst hji; simp [unitVec, hsi]
  · have hj0 := Finset.sum_eq_zero_iff.mp hsum_erase j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    cases hsj : s j
    · simp [unitVec, hji]
    · simp [hsj] at hj0

/-- Every mean-zero degree-`≤ 1` function is a pure linear combination of `sgn (x i)`. -/
theorem deg_one_mean_zero_eq_sum {n : ℕ} {h : (Fin n → Bool) → ℝ}
    (hdeg : HasDegreeLe 1 h) (hmean : unifExpect h = 0) (x : Fin n → Bool) :
    h x = ∑ i : Fin n, fourierHat h (unitVec i) * sgn (x i) := by
  rw [fourier_inversion h x]
  have hzero : fourierHat h (fun _ => false) = 0 := by rwa [fourierHat_zero]
  calc ∑ s : Fin n → Bool, fourierHat h s * chi s x
      = ∑ s ∈ Finset.univ.image (unitVec (n := n)), fourierHat h s * chi s x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun s _ hnot => ?_)
        rcases eq_or_lt_of_le (Nat.zero_le (wt s)) with h0 | hpos
        · have hs0 : s = (fun _ => false) := (wt_eq_zero_iff s).mp h0.symm
          rw [hs0, hzero, zero_mul]
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hpos) with hgt | h1
          · rw [hdeg s hgt, zero_mul]
          · exfalso
            obtain ⟨i, rfl⟩ := eq_unitVec_of_wt_one h1.symm
            exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    _ = ∑ i : Fin n, fourierHat h (unitVec i) * chi (unitVec i) x :=
        Finset.sum_image (fun i _ j _ hij => unitVec_injective hij)
    _ = ∑ i : Fin n, fourierHat h (unitVec i) * sgn (x i) := by
        simp_rw [chi_unitVec]

/-- Mean-zero degree-`≤ 1` functions are odd under bitwise negation. -/
theorem deg_one_mean_zero_not {n : ℕ} {h : (Fin n → Bool) → ℝ}
    (hdeg : HasDegreeLe 1 h) (hmean : unifExpect h = 0) (x : Fin n → Bool) :
    h (fun i => !x i) = - h x := by
  rw [deg_one_mean_zero_eq_sum hdeg hmean, deg_one_mean_zero_eq_sum hdeg hmean,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sgn_not]
  ring

/-- For a degree-`≤ 1` function, `Inf_i(h) = ĥ(e_i)²`. -/
theorem deg_one_coordInf_eq_sq {n : ℕ} {h : (Fin n → Bool) → ℝ}
    (hdeg : HasDegreeLe 1 h) (i : Fin n) :
    coordInf i h = fourierHat h (unitVec i) ^ 2 := by
  rw [coordInf_eq_sum_fourierHat_sq]
  have hsingle : ∀ s : Fin n → Bool,
      (if s i = true then fourierHat h s ^ 2 else 0) =
        if s = unitVec i then fourierHat h (unitVec i) ^ 2 else 0 := by
    intro s
    split_ifs with h1 h2 h3
    · rw [h2]
    · have hgt : 1 < wt s := by
        have hpos : 0 < wt s := (zero_lt_wt_iff s).mpr (fun h0 => by
          have := congrFun h0 i; simp [h1] at this)
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hpos) with hgt | heq1
        · exact hgt
        · exfalso
          obtain ⟨j, rfl⟩ := eq_unitVec_of_wt_one heq1.symm
          have hji : i = j := by simpa [unitVec] using h1
          exact h2 (by rw [hji])
      rw [hdeg s hgt, zero_pow (by norm_num)]
    · exfalso
      rw [h3] at h1
      simp [unitVec] at h1
    · rfl
  simp_rw [hsingle]
  simp

/-- For a mean-zero degree-`≤ 1` function, `∑_i Inf_i(h) = ‖h‖₂²`. -/
theorem deg_one_totalInf_eq_l2NormSq {n : ℕ} {h : (Fin n → Bool) → ℝ}
    (hdeg : HasDegreeLe 1 h) (hmean : unifExpect h = 0) :
    totalInf h = l2NormSq h := by
  rw [totalInf_eq_sum_wt, parseval]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rcases eq_or_lt_of_le (Nat.zero_le (wt s)) with h0 | hpos
  · have hs0 : s = (fun _ => false) := (wt_eq_zero_iff s).mp h0.symm
    rw [hs0, fourierHat_zero, hmean]
    simp
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hpos) with hgt | heq1
    · rw [hdeg s hgt]
      simp
    · rw [← heq1]
      simp

/-- **Base case (`k = 1`) small-influence large-deviation bound:**
if `h` is a mean-zero degree-`≤ 1` function with `‖h‖₂² = 1` and every coordinate has influence
at most `1 / (2 M)` where `M = degOneBlocks T`, then `Pr[|h| ≥ T] ≥ 72^{-M}`. -/
theorem deg_one_small_inf_tail {n : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ} (hT : 0 < T)
    (hdeg : HasDegreeLe 1 h) (hmean : unifExpect h = 0) (hl2 : l2NormSq h = 1)
    (hinf : ∀ i, coordInf i h ≤ 1 / (2 * (degOneBlocks T : ℝ))) :
    (1 / 72 : ℝ) ^ degOneBlocks T ≤ prob (fun x => T ≤ |h x|) := by
  classical
  set M := degOneBlocks T
  have hM1 : 1 ≤ M := one_le_degOneBlocks T
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set θ : ℝ := 1 / (2 * (M : ℝ))
  have hθ0 : 0 ≤ θ := by positivity
  obtain ⟨col, hcol⟩ := exists_balanced_coloring hM1 (fun i => coordInf i h) θ hθ0
    (fun i => coordInf_nonneg i h) hinf
  have htot : ∑ i : Fin n, coordInf i h = 1 := by
    change totalInf h = 1
    rw [deg_one_totalInf_eq_l2NormSq hdeg hmean, hl2]
  have hblock_lb : ∀ r : Fin M,
      1 / (2 * (M : ℝ)) ≤ ∑ i ∈ Finset.univ.filter (fun i => col i = r), coordInf i h := by
    intro r
    have hsum_part : ∑ r' : Fin M, ∑ i ∈ Finset.univ.filter (fun i => col i = r'), coordInf i h =
        ∑ i : Fin n, coordInf i h := by
      exact Finset.sum_fiberwise_of_maps_to (g := col) (fun _ _ => Finset.mem_univ _)
        (fun i => coordInf i h)
    have hle : (1 : ℝ) ≤ (M : ℝ) *
        ((∑ i ∈ Finset.univ.filter (fun i => col i = r), coordInf i h) + θ) := by
      calc (1 : ℝ) = ∑ i : Fin n, coordInf i h := htot.symm
        _ = ∑ r' : Fin M, ∑ i ∈ Finset.univ.filter (fun i => col i = r'), coordInf i h :=
            hsum_part.symm
        _ ≤ ∑ _r' : Fin M, ((∑ i ∈ Finset.univ.filter (fun i => col i = r), coordInf i h) + θ) :=
            Finset.sum_le_sum (fun r' _ => by linarith [hcol r' r])
        _ = (M : ℝ) * ((∑ i ∈ Finset.univ.filter (fun i => col i = r), coordInf i h) + θ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiv : 1 / (M : ℝ) ≤
        (∑ i ∈ Finset.univ.filter (fun i => col i = r), coordInf i h) + θ :=
      (div_le_iff₀ hMpos).mpr (by linarith)
    simp only [θ] at hdiv
    have hhalf : 1 / (M : ℝ) - 1 / (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by field_simp; ring
    linarith
  let hr : Fin M → (Fin n → Bool) → ℝ := fun r x =>
    ∑ i ∈ Finset.univ.filter (fun i => col i = r), fourierHat h (unitVec i) * sgn (x i)
  have hsum_hr : ∀ x, h x = ∑ r : Fin M, hr r x := by
    intro x
    rw [deg_one_mean_zero_eq_sum hdeg hmean x]
    exact (Finset.sum_fiberwise_of_maps_to (g := col) (fun _ _ => Finset.mem_univ _)
      (fun i => fourierHat h (unitVec i) * sgn (x i))).symm
  have hr_junta : ∀ r : Fin M, IsJunta (Finset.univ.filter (fun i => col i = r)) (hr r) := by
    intro r x y hxy
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hxy i hi]
  have hr_deg : ∀ r : Fin M, HasDegreeLe 1 (hr r) := by
    intro r
    have hlin : hr r = fun x => ∑ s : Fin n → Bool,
        (if ∃ i, col i = r ∧ s = unitVec i then fourierHat h s else 0) * chi s x := by
      funext x
      simp only [hr]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i => col i = r),
          fourierHat h (unitVec i) * sgn (x i)) =
          ∑ s ∈ (Finset.univ.filter (fun i => col i = r)).image (unitVec (n := n)),
            fourierHat h s * chi s x := by
        rw [Finset.sum_image (fun i _ j _ hij => unitVec_injective hij)]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [chi_unitVec]
      rw [h1]
      have h2 : ∑ s : Fin n → Bool,
          (if ∃ i, col i = r ∧ s = unitVec i then fourierHat h s else 0) * chi s x =
          ∑ s : Fin n → Bool,
            if ∃ i, col i = r ∧ s = unitVec i then fourierHat h s * chi s x else 0 :=
        Finset.sum_congr rfl (fun s _ => by split_ifs <;> ring)
      rw [h2, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    intro s hs
    rw [hlin, fourierHat_sum_chi]
    split_ifs with hex
    · exfalso
      obtain ⟨i, _, rfl⟩ := hex
      rw [wt_unitVec] at hs
      omega
    · rfl
  have hr_mean : ∀ r : Fin M, unifExpect (hr r) = 0 := by
    intro r
    simp only [hr]
    rw [unifExpect_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [unifExpect_mul_const]
    have hchi : unifExpect (fun x => sgn (x i)) = 0 := by
      have h1 : (fun x : Fin n → Bool => sgn (x i)) =
          fun x => chi (unitVec i) x * chi (fun _ => false) x := by
        funext x; rw [chi_unitVec, chi_zero_left, mul_one]
      rw [h1, unifExpect_chi_mul]
      have hne : unitVec i ≠ (fun _ => false) := by
        intro heq
        have := congrFun heq i
        simp [unitVec] at this
      simp [hne]
    rw [hchi, mul_zero]
  have hr_l2 : ∀ r : Fin M,
      l2NormSq (hr r) = ∑ i ∈ Finset.univ.filter (fun i => col i = r), coordInf i h := by
    intro r
    have hhat : ∀ i : Fin n,
        fourierHat (hr r) (unitVec i) = if col i = r then fourierHat h (unitVec i) else 0 := by
      intro i
      change unifExpect (fun x => hr r x * chi (unitVec i) x) = _
      simp only [hr]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [unifExpect_sum]
      have hterm : ∀ j : Fin n,
          unifExpect (fun x => fourierHat h (unitVec j) * (sgn (x j) * chi (unitVec i) x)) =
            if j = i then fourierHat h (unitVec j) else 0 := by
        intro j
        rw [unifExpect_mul_const]
        have heq : (fun x => sgn (x j) * chi (unitVec i) x) =
            fun x => chi (unitVec j) x * chi (unitVec i) x := by
          funext x; rw [chi_unitVec j x]
        rw [heq, unifExpect_chi_mul]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : unitVec j ≠ unitVec i := fun heq' => hji (unitVec_injective heq')
          simp [hji, hne]
      simp_rw [hterm]
      simp
    rw [← deg_one_totalInf_eq_l2NormSq (hr_deg r) (hr_mean r)]
    unfold totalInf
    simp_rw [deg_one_coordInf_eq_sq (hr_deg r), hhat]
    have hsq_ite : ∑ i : Fin n, (if col i = r then fourierHat h (unitVec i) else 0) ^ 2 =
        ∑ i : Fin n, if col i = r then coordInf i h else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [deg_one_coordInf_eq_sq hdeg i]
      split_ifs <;> simp
    rw [hsq_ite, ← Finset.sum_filter]
  set thresh : ℝ := 1 / (2 * Real.sqrt (M : ℝ))
  have hthresh_pos : 0 < thresh := by positivity
  have hr_prob : ∀ r : Fin M, (1 / 72 : ℝ) ≤ prob (fun x => thresh ≤ hr r x) := by
    intro r
    have hl2_lb : 1 / (2 * (M : ℝ)) ≤ l2NormSq (hr r) := by
      rw [hr_l2 r]
      exact hblock_lb r
    have hl2_pos : 0 < l2NormSq (hr r) := lt_of_lt_of_le (by positivity) hl2_lb
    have hpz := paley_zygmund_half (Z := fun x => hr r x ^ 2) hl2_pos
    have h4 : unifExpect (fun x => (hr r x ^ 2) ^ 2) ≤ 9 * l2NormSq (hr r) ^ 2 := by
      have h := hypercontractive_two_to_four (hr_deg r)
      have heq : (fun x => (hr r x ^ 2) ^ 2) = fun x => hr r x ^ 4 := by funext x; ring
      rw [heq]
      simpa using h
    have hprob_sq : (1 / 36 : ℝ) ≤ prob (fun x => l2NormSq (hr r) / 2 ≤ hr r x ^ 2) := by
      have h4pos : 0 < unifExpect (fun x => (hr r x ^ 2) ^ 2) := by
        have hcs := sq_unifExpect_le_unifExpect_sq (fun x => hr r x ^ 2)
        have hl2_sq_pos : 0 < (unifExpect (fun x => hr r x ^ 2)) ^ 2 := pow_pos hl2_pos 2
        linarith
      calc (1 / 36 : ℝ)
          = l2NormSq (hr r) ^ 2 / (4 * (9 * l2NormSq (hr r) ^ 2)) := by
            have hne : l2NormSq (hr r) ^ 2 ≠ 0 := ne_of_gt (pow_pos hl2_pos 2)
            field_simp
            ring
        _ ≤ l2NormSq (hr r) ^ 2 / (4 * unifExpect (fun x => (hr r x ^ 2) ^ 2)) := by gcongr
        _ ≤ prob (fun x => l2NormSq (hr r) / 2 ≤ hr r x ^ 2) := hpz
    have hprob_abs : (1 / 36 : ℝ) ≤ prob (fun x => thresh ≤ |hr r x|) := by
      refine hprob_sq.trans (prob_mono (fun x hx => ?_))
      have htsq : thresh ^ 2 ≤ hr r x ^ 2 := by
        have h1 : thresh ^ 2 = 1 / (4 * (M : ℝ)) := by
          simp only [thresh, div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hMpos)]
          ring
        have h2 : 1 / (4 * (M : ℝ)) = (1 / (2 * (M : ℝ))) / 2 := by ring
        rw [h1, h2]
        linarith
      have habs : thresh ^ 2 ≤ |hr r x| ^ 2 := by simpa [sq_abs] using htsq
      nlinarith [abs_nonneg (hr r x)]
    let negEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x i => !x i
        invFun := fun x i => !x i
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    have hsymm : prob (fun x => hr r x ≤ -thresh) = prob (fun x => thresh ≤ hr r x) := by
      rw [← prob_comp_equiv negEquiv (fun x => thresh ≤ hr r x)]
      refine prob_congr (fun x => ?_)
      simp only [negEquiv, Equiv.coe_fn_mk, deg_one_mean_zero_not (hr_deg r) (hr_mean r)]
      constructor <;> intro h <;> linarith
    have hsplit : prob (fun x => thresh ≤ |hr r x|) ≤
        prob (fun x => thresh ≤ hr r x) + prob (fun x => hr r x ≤ -thresh) := by
      calc prob (fun x => thresh ≤ |hr r x|)
          ≤ prob (fun x => thresh ≤ hr r x ∨ hr r x ≤ -thresh) :=
            prob_mono (fun x hx => by
              rcases le_or_gt 0 (hr r x) with h0 | h0
              · left; rwa [abs_of_nonneg h0] at hx
              · right; rw [abs_of_neg h0] at hx; linarith)
        _ ≤ prob (fun x => thresh ≤ hr r x) + prob (fun x => hr r x ≤ -thresh) := prob_or_le _ _
    rw [hsymm] at hsplit
    linarith
  have hind_junta : ∀ r : Fin M,
      IsJunta (Finset.univ.filter (fun i => col i = r))
        (fun x => if thresh ≤ hr r x then (1 : ℝ) else 0) := by
    intro r x y hxy
    dsimp only
    rw [hr_junta r x y hxy]
  have hprod_prob : (1 / 72 : ℝ) ^ M ≤ prob (fun x => ∀ r : Fin M, thresh ≤ hr r x) := by
    rw [prob_forall_of_coloring col (fun r x => thresh ≤ hr r x) hind_junta]
    calc (1 / 72 : ℝ) ^ M = ∏ _r : Fin M, (1 / 72 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ r : Fin M, prob (fun x => thresh ≤ hr r x) := by
          gcongr with r
          exact hr_prob r
  refine hprod_prob.trans (prob_mono (fun x hx => ?_))
  have hge : T ≤ h x := by
    rw [hsum_hr x]
    have hsum_ge : (M : ℝ) * thresh ≤ ∑ r : Fin M, hr r x := by
      calc (M : ℝ) * thresh = ∑ _r : Fin M, thresh := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ r : Fin M, hr r x := Finset.sum_le_sum (fun r _ => hx r)
    have hMthresh : T ≤ (M : ℝ) * thresh := by
      have hsq : (2 * T) ^ 2 ≤ (Real.sqrt (M : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hMpos)]
        linarith [four_sq_le_degOneBlocks T]
      have h2T : 2 * T ≤ Real.sqrt (M : ℝ) := by
        nlinarith [Real.sqrt_nonneg (M : ℝ)]
      have hrew : (M : ℝ) * thresh = Real.sqrt (M : ℝ) / 2 := by
        have hsqrt_pos : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
        have hmsq : (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
          (Real.mul_self_sqrt (le_of_lt hMpos)).symm
        calc (M : ℝ) * thresh = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
              (1 / (2 * Real.sqrt (M : ℝ))) := by rw [← hmsq]
          _ = Real.sqrt (M : ℝ) / 2 := by field_simp
      linarith
    linarith
  exact le_trans hge (le_abs_self _)

/-! ## Section 5: General degree `k ≥ 1` small-influence large-deviation theorem -/

/-- Recursive threshold and probability parameters `(θ, β)` for degree `d + 1` mean-zero normalized
polynomials (`‖h‖₂² = 1`) at tail threshold `T > 0`. -/
noncomputable def dfkoMeanZeroParams : ℕ → ℝ → ℝ × ℝ
  | 0, T => (1 / (2 * (degOneBlocks T : ℝ)), (1 / 72 : ℝ) ^ degOneBlocks T)
  | d + 1, T =>
    let p₁ := (1 / 72 : ℝ) ^ degOneBlocks (3 * T)
    let η₀ := min (1 / 2 : ℝ) (p₁ * T ^ 2 / 2)
    let T' := 2 * T / Real.sqrt (η₀ / 2)
    let prev := dfkoMeanZeroParams d (2 * T')
    let θ_prev := prev.1
    let β_prev := min (1 / (4 * (9 : ℝ) ^ (d + 1))) prev.2
    let ζ := ((η₀ / 2) * θ_prev) ^ 2
    let θ_cur := min ((1 / 2 : ℝ) * (1 / (2 * (degOneBlocks (3 * T) : ℝ))))
      (ζ / (128 * ((d + 2 : ℕ) : ℝ) * (9 : ℝ) ^ (2 * (d + 2) - 1)))
    let β_cur := min (p₁ / 2) (β_prev / (16 * (9 : ℝ) ^ (d + 2)))
    (θ_cur, β_cur)

/-- Small-influence threshold `θ` for arbitrary-mean degree-`(d + 1)` polynomials with `Var(h) = 1`. -/
noncomputable def dfkoNormTheta (d : ℕ) (T : ℝ) : ℝ :=
  (dfkoMeanZeroParams d (2 * T)).1

/-- Dimension-free lower tail probability `β` for arbitrary-mean degree-`(d + 1)` polynomials
with `Var(h) = 1`. -/
noncomputable def dfkoNormBeta (d : ℕ) (T : ℝ) : ℝ :=
  min (1 / (4 * (9 : ℝ) ^ (d + 1))) (dfkoMeanZeroParams d (2 * T)).2

/-- Both components of `dfkoMeanZeroParams d T` are strictly positive for every `T > 0`. -/
theorem dfkoMeanZeroParams_pos :
    ∀ (d : ℕ) {T : ℝ}, 0 < T →
      0 < (dfkoMeanZeroParams d T).1 ∧ 0 < (dfkoMeanZeroParams d T).2 := by
  intro d
  induction d with
  | zero =>
    intro T _
    simp only [dfkoMeanZeroParams]
    have hM : (0 : ℝ) < (degOneBlocks T : ℝ) := by
      have := one_le_degOneBlocks T
      exact_mod_cast (by omega : 0 < degOneBlocks T)
    constructor <;> positivity
  | succ d ih =>
    intro T hT
    set p₁ : ℝ := (1 / 72 : ℝ) ^ degOneBlocks (3 * T)
    set η₀ : ℝ := min (1 / 2 : ℝ) (p₁ * T ^ 2 / 2)
    set T' : ℝ := 2 * T / Real.sqrt (η₀ / 2)
    have hp₁ : 0 < p₁ := by positivity
    have hη₀ : 0 < η₀ := lt_min (by norm_num) (by positivity)
    have hT' : 0 < T' := by positivity
    obtain ⟨hθp, hβp⟩ := ih (by linarith : 0 < 2 * T')
    have hM3 : (0 : ℝ) < (degOneBlocks (3 * T) : ℝ) := by
      have := one_le_degOneBlocks (3 * T)
      exact_mod_cast (by omega : 0 < degOneBlocks (3 * T))
    change 0 < min ((1 / 2 : ℝ) * (1 / (2 * (degOneBlocks (3 * T) : ℝ))))
      (((η₀ / 2) * (dfkoMeanZeroParams d (2 * T')).1) ^ 2 /
        (128 * ((d + 2 : ℕ) : ℝ) * (9 : ℝ) ^ (2 * (d + 2) - 1))) ∧
      0 < min (p₁ / 2)
        (min (1 / (4 * (9 : ℝ) ^ (d + 1))) (dfkoMeanZeroParams d (2 * T')).2 /
          (16 * (9 : ℝ) ^ (d + 2)))
    constructor
    · exact lt_min (by positivity) (by positivity)
    · have hβmin : 0 < min (1 / (4 * (9 : ℝ) ^ (d + 1))) (dfkoMeanZeroParams d (2 * T')).2 :=
        lt_min (by positivity) hβp
      exact lt_min (by positivity) (by positivity)

/-- `dfkoNormTheta d T` is strictly positive for all `T > 0`. -/
theorem dfkoNormTheta_pos (d : ℕ) {T : ℝ} (hT : 0 < T) : 0 < dfkoNormTheta d T :=
  (dfkoMeanZeroParams_pos d (by linarith)).1

/-- `dfkoNormBeta d T` is strictly positive for all `T > 0`. -/
theorem dfkoNormBeta_pos (d : ℕ) {T : ℝ} (hT : 0 < T) : 0 < dfkoNormBeta d T :=
  lt_min (by positivity) (dfkoMeanZeroParams_pos d (by linarith)).2

/-- Existence of a coordinate bipartition `A ⊆ Fin n` capturing at least half of all
degree-`≥ 2` Fourier energy as cross-terms between `A` and `Aᶜ`. -/
theorem exists_good_bipartition {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    ∃ A : Finset (Fin n),
      (∑ s : Fin n → Bool, if 2 ≤ wt s then fourierHat h s ^ 2 else 0) / 2 ≤
        ∑ s : Fin n → Bool,
          if (∃ i, s i = true ∧ i ∈ A) ∧ (∃ j, s j = true ∧ j ∉ A) then
            fourierHat h s ^ 2
          else 0 := by
  classical
  let crossW : (Fin n → Bool) → ℝ := fun a =>
    ∑ s : Fin n → Bool,
      if (∃ i, s i = true ∧ a i = true) ∧ (∃ j, s j = true ∧ a j = false) then
        fourierHat h s ^ 2
      else 0
  have hexp : (∑ s : Fin n → Bool, if 2 ≤ wt s then fourierHat h s ^ 2 else 0) / 2 ≤
      unifExpect crossW := by
    unfold crossW
    rw [unifExpect_sum, Finset.sum_div]
    refine Finset.sum_le_sum (fun s _ => ?_)
    split_ifs with h2
    · rw [← mul_prob_eq_unifExpect]
      obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, s i₁ = true := by
        by_contra hall
        push Not at hall
        have h0 : wt s = 0 := (wt_eq_zero_iff s).mpr (funext (fun j => by
          cases h : s j; rfl; exact False.elim (hall j h)))
        omega
      obtain ⟨i₂, hi₂ne, hi₂⟩ : ∃ i₂ : Fin n, i₂ ≠ i₁ ∧ s i₂ = true := by
        by_contra hall
        push Not at hall
        have hle : wt s ≤ 1 := by
          unfold wt
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
          have hz : ∑ j ∈ Finset.univ.erase i₁, (if s j then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hne := (Finset.mem_erase.mp hj).1
            cases h : s j
            · simp
            · exact False.elim (hall j hne h)
          rw [hz]
          simp [hi₁]
        omega
      have hprob_half : (1 / 2 : ℝ) ≤
          prob (fun a : Fin n → Bool =>
            (∃ i, s i = true ∧ a i = true) ∧ (∃ j, s j = true ∧ a j = false)) := by
        have hsub : prob (fun a : Fin n → Bool => a i₁ ≠ a i₂) ≤
            prob (fun a : Fin n → Bool =>
              (∃ i, s i = true ∧ a i = true) ∧ (∃ j, s j = true ∧ a j = false)) := by
          refine prob_mono (fun a ha => ?_)
          cases ha1 : a i₁ <;> cases ha2 : a i₂
          · exfalso; exact ha (by rw [ha1, ha2])
          · exact ⟨⟨i₂, hi₂, ha2⟩, ⟨i₁, hi₁, ha1⟩⟩
          · exact ⟨⟨i₁, hi₁, ha1⟩, ⟨i₂, hi₂, ha2⟩⟩
          · exfalso; exact ha (by rw [ha1, ha2])
        let flip1 : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun a => Function.update a i₁ (!a i₁)
            invFun := fun a => Function.update a i₁ (!a i₁)
            left_inv := fun a => by
              funext j
              by_cases hji : j = i₁
              · subst hji; simp
              · simp [Function.update_of_ne hji]
            right_inv := fun a => by
              funext j
              by_cases hji : j = i₁
              · subst hji; simp
              · simp [Function.update_of_ne hji] }
        have hcomp : prob (fun a : Fin n → Bool => a i₁ = a i₂) =
            prob (fun a : Fin n → Bool => a i₁ ≠ a i₂) := by
          rw [← prob_comp_equiv flip1 (fun a : Fin n → Bool => a i₁ ≠ a i₂)]
          refine prob_congr (fun a => ?_)
          simp only [flip1, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hi₂ne]
          cases a i₁ <;> cases a i₂ <;> simp
        have hsum1 := prob_add_prob_not (fun a : Fin n → Bool => a i₁ ≠ a i₂)
        have hnot_eq : prob (fun a : Fin n → Bool => ¬ a i₁ ≠ a i₂) =
            prob (fun a : Fin n → Bool => a i₁ = a i₂) :=
          prob_congr (fun a => by simp)
        rw [hnot_eq, hcomp] at hsum1
        linarith
      have : fourierHat h s ^ 2 / 2 = fourierHat h s ^ 2 * (1 / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hprob_half (sq_nonneg _)
    · rw [zero_div]
      exact unifExpect_nonneg (fun a => by split_ifs; exact sq_nonneg _; exact le_refl _)
  have hexists : ∃ a : Fin n → Bool, unifExpect crossW ≤ crossW a := by
    by_contra hall
    push Not at hall
    have hlt : ∑ a : Fin n → Bool, crossW a < ∑ _a : Fin n → Bool, unifExpect crossW :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hall a)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube_real] at hlt
    unfold unifExpect at hlt
    have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
    field_simp at hlt
    linarith
  obtain ⟨a, ha⟩ := hexists
  refine ⟨Finset.univ.filter (fun i => a i = true), ?_⟩
  refine hexp.trans (ha.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hiff : ((∃ i, s i = true ∧ a i = true) ∧ (∃ j, s j = true ∧ a j = false)) ↔
      ((∃ i, s i = true ∧ i ∈ Finset.univ.filter (fun i => a i = true)) ∧
        (∃ j, s j = true ∧ j ∉ Finset.univ.filter (fun i => a i = true))) := by
    simp
  simp [hiff]

/-- Reindex a 3-block space `((Fin mA → Bool) × (Fin mB → Bool) × (Fin mB → Bool))` as a standard
Boolean cube `Fin (mA + (mB + mB)) → Bool`. -/
def tripleCubeEquiv (mA mB : ℕ) :
    ((Fin mA → Bool) × ((Fin mB → Bool) × (Fin mB → Bool))) ≃
      (Fin (mA + (mB + mB)) → Bool) :=
  (Equiv.prodCongr (Equiv.refl _) (splitEquiv finSumFinEquiv)).trans (splitEquiv finSumFinEquiv)

/-- Explicit action of `tripleCubeEquiv` in terms of `mergeVec`. -/
theorem tripleCubeEquiv_apply {mA mB : ℕ}
    (y : Fin mA → Bool) (z₁ z₂ : Fin mB → Bool) :
    tripleCubeEquiv mA mB (y, z₁, z₂) =
      mergeVec finSumFinEquiv y (mergeVec finSumFinEquiv z₁ z₂) :=
  rfl

/-- Walsh characters factor cleanly across `tripleCubeEquiv`. -/
theorem chi_tripleCubeEquiv {mA mB : ℕ}
    (sA y : Fin mA → Bool) (sB₁ sB₂ z₁ z₂ : Fin mB → Bool) :
    chi (tripleCubeEquiv mA mB (sA, sB₁, sB₂)) (tripleCubeEquiv mA mB (y, z₁, z₂)) =
      chi sA y * (chi sB₁ z₁ * chi sB₂ z₂) := by
  rw [tripleCubeEquiv_apply, tripleCubeEquiv_apply, chi_merge, chi_merge]

/-- Hamming weight adds across `tripleCubeEquiv`. -/
theorem wt_tripleCubeEquiv {mA mB : ℕ}
    (sA : Fin mA → Bool) (sB₁ sB₂ : Fin mB → Bool) :
    wt (tripleCubeEquiv mA mB (sA, sB₁, sB₂)) = wt sA + wt sB₁ + wt sB₂ := by
  rw [tripleCubeEquiv_apply, wt_merge, wt_merge]
  omega

/-- Lifting `h (mergeVec e y z₁)` to the 3-block cube preserves degree `≤ k`. -/
theorem lift_left_hasDegreeLe {n mA mB k : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    {h : (Fin n → Bool) → ℝ} (hh : HasDegreeLe k h) :
    HasDegreeLe k (fun w : Fin (mA + (mB + mB)) → Bool =>
      let p := (tripleCubeEquiv mA mB).symm w
      h (mergeVec e p.1 p.2.1)) := by
  let liftF : (Fin (mA + (mB + mB)) → Bool) → ℝ := fun w =>
    let p := (tripleCubeEquiv mA mB).symm w
    h (mergeVec e p.1 p.2.1)
  have hexp : liftF = fun w =>
      ∑ t : Fin (mA + (mB + mB)) → Bool,
        (if ((tripleCubeEquiv mA mB).symm t).2.2 = (fun _ => false) then
          fourierHat h (mergeVec e ((tripleCubeEquiv mA mB).symm t).1
            ((tripleCubeEquiv mA mB).symm t).2.1)
        else 0) * chi t w := by
    funext w
    set p := (tripleCubeEquiv mA mB).symm w with hp
    have hw : w = tripleCubeEquiv mA mB (p.1, p.2.1, p.2.2) :=
      (Equiv.apply_symm_apply _ w).symm
    calc liftF w
        = h (mergeVec e p.1 p.2.1) := rfl
      _ = ∑ s : Fin n → Bool, fourierHat h s * chi s (mergeVec e p.1 p.2.1) :=
          fourier_inversion h _
      _ = ∑ q12 : (Fin mA → Bool) × (Fin mB → Bool),
            fourierHat h (mergeVec e q12.1 q12.2) * (chi q12.1 p.1 * chi q12.2 p.2.1) := by
          rw [← Equiv.sum_comp (splitEquiv e)]
          refine Finset.sum_congr rfl (fun q12 _ => ?_)
          simp only [splitEquiv, Equiv.coe_fn_mk, chi_merge]
      _ = ∑ q : (Fin mA → Bool) × ((Fin mB → Bool) × (Fin mB → Bool)),
            (if q.2.2 = (fun _ => false) then fourierHat h (mergeVec e q.1 q.2.1) else 0) *
              chi (tripleCubeEquiv mA mB q) w := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun sA _ => ?_)
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun sB₁ _ => ?_)
          have hinner : ∀ sB₂ : Fin mB → Bool,
              (if sB₂ = (fun _ => false) then fourierHat h (mergeVec e sA sB₁) else 0) *
                chi (tripleCubeEquiv mA mB (sA, sB₁, sB₂)) w =
                if sB₂ = (fun _ => false) then
                  fourierHat h (mergeVec e sA sB₁) * (chi sA p.1 * chi sB₁ p.2.1)
                else 0 := by
            intro sB₂
            split_ifs with hs2
            · rw [hw, chi_tripleCubeEquiv, hs2, chi_zero_left, mul_one]
            · ring
          simp_rw [hinner]
          simp
      _ = ∑ t : Fin (mA + (mB + mB)) → Bool,
            (if ((tripleCubeEquiv mA mB).symm t).2.2 = (fun _ => false) then
              fourierHat h (mergeVec e ((tripleCubeEquiv mA mB).symm t).1
                ((tripleCubeEquiv mA mB).symm t).2.1)
            else 0) * chi t w := by
          rw [← Equiv.sum_comp (tripleCubeEquiv mA mB)]
          refine Finset.sum_congr rfl (fun q _ => by simp)
  intro t ht
  change fourierHat liftF t = 0
  rw [hexp, fourierHat_sum_chi]
  set pt := (tripleCubeEquiv mA mB).symm t
  have ht_eq : t = tripleCubeEquiv mA mB (pt.1, pt.2.1, pt.2.2) :=
    (Equiv.apply_symm_apply _ t).symm
  split_ifs with h2
  · apply hh
    have hwt : wt t = wt pt.1 + wt pt.2.1 + wt pt.2.2 := by
      rw [ht_eq, wt_tripleCubeEquiv]
    have hwt2 : wt pt.2.2 = 0 := (wt_eq_zero_iff _).mpr h2
    rw [wt_merge]
    omega
  · rfl

/-- Lifting `h (mergeVec e y z₂)` to the 3-block cube preserves degree `≤ k`. -/
theorem lift_right_hasDegreeLe {n mA mB k : ℕ} (e : Fin mA ⊕ Fin mB ≃ Fin n)
    {h : (Fin n → Bool) → ℝ} (hh : HasDegreeLe k h) :
    HasDegreeLe k (fun w : Fin (mA + (mB + mB)) → Bool =>
      let p := (tripleCubeEquiv mA mB).symm w
      h (mergeVec e p.1 p.2.2)) := by
  let swap : (Fin (mA + (mB + mB)) → Bool) ≃ (Fin (mA + (mB + mB)) → Bool) :=
    (tripleCubeEquiv mA mB).symm.trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (tripleCubeEquiv mA mB))
  have hswap_apply : ∀ w, swap w =
      tripleCubeEquiv mA mB (((tripleCubeEquiv mA mB).symm w).1,
        ((tripleCubeEquiv mA mB).symm w).2.2, ((tripleCubeEquiv mA mB).symm w).2.1) := by
    intro w
    rfl
  have hswap_chi : ∀ s w, chi s (swap w) = chi (swap s) w := by
    intro s w
    set ps := (tripleCubeEquiv mA mB).symm s
    set pw := (tripleCubeEquiv mA mB).symm w
    have hs : s = tripleCubeEquiv mA mB (ps.1, ps.2.1, ps.2.2) :=
      (Equiv.apply_symm_apply _ s).symm
    have hw : w = tripleCubeEquiv mA mB (pw.1, pw.2.1, pw.2.2) :=
      (Equiv.apply_symm_apply _ w).symm
    rw [hswap_apply w, hswap_apply s]
    conv_lhs => rw [hs]
    conv_rhs => rw [hw]
    rw [chi_tripleCubeEquiv, chi_tripleCubeEquiv]
    ring
  have hswap_wt : ∀ s, wt (swap s) = wt s := by
    intro s
    set ps := (tripleCubeEquiv mA mB).symm s
    have hs : s = tripleCubeEquiv mA mB (ps.1, ps.2.1, ps.2.2) :=
      (Equiv.apply_symm_apply _ s).symm
    have h1 : swap s = tripleCubeEquiv mA mB (ps.1, ps.2.2, ps.2.1) := rfl
    rw [h1]
    conv_rhs => rw [hs]
    rw [wt_tripleCubeEquiv, wt_tripleCubeEquiv]
    omega
  have hleft := lift_left_hasDegreeLe e hh
  intro t ht
  have heq : (fun w : Fin (mA + (mB + mB)) → Bool =>
      let p := (tripleCubeEquiv mA mB).symm w
      h (mergeVec e p.1 p.2.2)) =
      fun w =>
        let p := (tripleCubeEquiv mA mB).symm (swap w)
        h (mergeVec e p.1 p.2.1) := by
    funext w
    simp [swap]
  rw [heq]
  unfold fourierHat
  have hcomp := unifExpect_comp_equiv swap.symm
    (fun w => (let p := (tripleCubeEquiv mA mB).symm (swap w); h (mergeVec e p.1 p.2.1)) * chi t w)
  rw [← hcomp]
  have hswap_symm : swap.symm = swap := by
    ext w i
    simp [swap]
  have hsimp : (fun w => (let p := (tripleCubeEquiv mA mB).symm (swap (swap.symm w));
      h (mergeVec e p.1 p.2.1)) * chi t (swap.symm w)) =
      fun w => (let p := (tripleCubeEquiv mA mB).symm w; h (mergeVec e p.1 p.2.1)) *
        chi (swap t) w := by
    funext w
    rw [Equiv.apply_symm_apply, hswap_symm, hswap_chi]
  rw [hsimp]
  exact hleft (swap t) (by rw [hswap_wt]; exact ht)

/-- For any function `G` on the 3-block cube, `𝔼[G]` factors as `𝔼_{z₁} 𝔼_{z₂} 𝔼_y`. -/
theorem unifExpect_triple {mA mB : ℕ}
    (G : (Fin mA → Bool) → (Fin mB → Bool) → (Fin mB → Bool) → ℝ) :
    unifExpect (fun w : Fin (mA + (mB + mB)) → Bool =>
        let p := (tripleCubeEquiv mA mB).symm w
        G p.1 p.2.1 p.2.2) =
      unifExpect (fun z₁ => unifExpect (fun z₂ => unifExpect (fun y => G y z₁ z₂))) := by
  let e1 : Fin mA ⊕ Fin (mB + mB) ≃ Fin (mA + (mB + mB)) := finSumFinEquiv
  let e2 : Fin mB ⊕ Fin mB ≃ Fin (mB + mB) := finSumFinEquiv
  rw [unifExpect_split e1]
  have h1 : ∀ y : Fin mA → Bool,
      unifExpect (fun z : Fin (mB + mB) → Bool =>
        let p := (tripleCubeEquiv mA mB).symm (mergeVec e1 y z)
        G p.1 p.2.1 p.2.2) =
      unifExpect (fun z₁ => unifExpect (fun z₂ => G y z₁ z₂)) := by
    intro y
    rw [unifExpect_split e2]
    congr 1; funext z₁; congr 1; funext z₂
    have hinv : (tripleCubeEquiv mA mB).symm (mergeVec e1 y (mergeVec e2 z₁ z₂)) = (y, z₁, z₂) := by
      apply (tripleCubeEquiv mA mB).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hinv]
  simp_rw [h1]
  rw [unifExpect_comm]
  congr 1
  funext z₁
  exact unifExpect_comm _

/-- Decoupled difference polynomial `u z₁ z₂ y = h(y, z₁) - h(y, z₂)` has degree `≤ d + 1` in `y`
and its average variance over `(z₁, z₂)` equals twice the cross-cut Fourier energy `Wcross`. -/
theorem decoupled_deg_and_var_expect {n mA mB d : ℕ} (A : Finset (Fin n))
    (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (he_inl : ∀ a, e (Sum.inl a) ∈ A) (he_inr : ∀ b, e (Sum.inr b) ∉ A)
    {h : (Fin n → Bool) → ℝ} (hdeg : HasDegreeLe (d + 2) h) :
    let u : (Fin mB → Bool) → (Fin mB → Bool) → (Fin mA → Bool) → ℝ :=
      fun z₁ z₂ y => h (mergeVec e y z₁) - h (mergeVec e y z₂)
    (∀ z₁ z₂, HasDegreeLe (d + 1) (u z₁ z₂)) ∧
    unifExpect (fun z₁ => unifExpect (fun z₂ => variance (u z₁ z₂))) =
      2 * ∑ s : Fin n → Bool,
        if (∃ i, s i = true ∧ i ∈ A) ∧ (∃ j, s j = true ∧ j ∉ A) then
          fourierHat h s ^ 2
        else 0 := by
  classical
  let u : (Fin mB → Bool) → (Fin mB → Bool) → (Fin mA → Bool) → ℝ :=
    fun z₁ z₂ y => h (mergeVec e y z₁) - h (mergeVec e y z₂)
  have hu_hat : ∀ z₁ z₂ sA,
      fourierHat (u z₁ z₂) sA =
        ∑ sB : Fin mB → Bool, fourierHat h (mergeVec e sA sB) * (chi sB z₁ - chi sB z₂) := by
    intro z₁ z₂ sA
    change fourierHat (fun y => h (mergeVec e y z₁) - h (mergeVec e y z₂)) sA = _
    rw [fourierHat_sub, fourierHat_fiber_left, fourierHat_fiber_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun sB _ => by ring)
  have hu_deg : ∀ z₁ z₂, HasDegreeLe (d + 1) (u z₁ z₂) := by
    intro z₁ z₂ sA hsA
    rw [hu_hat]
    refine Finset.sum_eq_zero (fun sB _ => ?_)
    by_cases hsB0 : sB = (fun _ => false)
    · rw [hsB0, chi_zero_left, chi_zero_left]; ring
    · have hgt : d + 2 < wt (mergeVec e sA sB) := by
        rw [wt_merge]
        have := (zero_lt_wt_iff sB).mpr hsB0
        omega
      rw [hdeg _ hgt]; ring
  refine ⟨hu_deg, ?_⟩
  change unifExpect (fun z₁ => unifExpect (fun z₂ => variance (u z₁ z₂))) = _
  have hv_form : ∀ z₁ z₂, variance (u z₁ z₂) =
      ∑ sA : Fin mA → Bool, if 0 < wt sA then fourierHat (u z₁ z₂) sA ^ 2 else 0 :=
    fun z₁ z₂ => variance_eq_sum_pos_wt (u z₁ z₂)
  simp_rw [hv_form, unifExpect_sum]
  have hterm : ∀ sA : Fin mA → Bool,
      unifExpect (fun z₁ => unifExpect (fun z₂ =>
        if 0 < wt sA then fourierHat (u z₁ z₂) sA ^ 2 else 0)) =
      if 0 < wt sA then
        2 * ∑ sB : Fin mB → Bool,
          if 0 < wt sB then fourierHat h (mergeVec e sA sB) ^ 2 else 0
      else 0 := by
    intro sA
    split_ifs with hsA
    · simp_rw [hu_hat]
      let gA : (Fin mB → Bool) → ℝ := fun z =>
        ∑ sB : Fin mB → Bool, fourierHat h (mergeVec e sA sB) * chi sB z
      have hdiff : ∀ z₁ z₂,
          (∑ sB : Fin mB → Bool,
            fourierHat h (mergeVec e sA sB) * (chi sB z₁ - chi sB z₂)) ^ 2 =
          gA z₁ ^ 2 - 2 * (gA z₁ * gA z₂) + gA z₂ ^ 2 := by
        intro z₁ z₂
        have : ∑ sB, fourierHat h (mergeVec e sA sB) * (chi sB z₁ - chi sB z₂) =
            gA z₁ - gA z₂ := by
          simp only [gA, mul_sub, Finset.sum_sub_distrib]
        rw [this]; ring
      simp_rw [hdiff]
      have hinner : ∀ z₁, unifExpect (fun z₂ =>
          gA z₁ ^ 2 - 2 * (gA z₁ * gA z₂) + gA z₂ ^ 2) =
          gA z₁ ^ 2 - 2 * gA z₁ * unifExpect gA + l2NormSq gA := by
        intro z₁
        rw [unifExpect_add, unifExpect_sub, unifExpect_const]
        have hm : (fun z₂ => 2 * (gA z₁ * gA z₂)) = fun z₂ => (2 * gA z₁) * gA z₂ := by
          funext z₂; ring
        rw [hm, unifExpect_mul_const]
        rfl
      simp_rw [hinner]
      rw [unifExpect_add, unifExpect_sub, unifExpect_const]
      have hm : (fun z₁ => 2 * gA z₁ * unifExpect gA) =
          fun z₁ => (2 * unifExpect gA) * gA z₁ := by funext z₁; ring
      rw [hm, unifExpect_mul_const]
      have hvar : l2NormSq gA - 2 * unifExpect gA * unifExpect gA + l2NormSq gA =
          2 * variance gA := by
        rw [variance_eq_l2NormSq_sub_sq]; ring
      change l2NormSq gA - 2 * unifExpect gA * unifExpect gA + l2NormSq gA = _
      rw [hvar, variance_eq_sum_pos_wt]
      congr 1
      refine Finset.sum_congr rfl (fun sB _ => ?_)
      split_ifs
      · rw [fourierHat_sum_chi]
      · rfl
    · simp [unifExpect_const]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (splitEquiv e), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun sA _ => ?_)
  simp only [splitEquiv, Equiv.coe_fn_mk]
  have hiffA : ∀ sB, (∃ i, mergeVec e sA sB i = true ∧ i ∈ A) ↔ 0 < wt sA := by
    intro sB
    rw [zero_lt_wt_iff]
    constructor
    · rintro ⟨i, hi1, hi2⟩ h0
      cases hs : e.symm i with
      | inl a =>
        simp only [mergeVec, hs, Sum.elim_inl] at hi1
        have := congrFun h0 a; simp [hi1] at this
      | inr b =>
        have hi' : e (Sum.inr b) = i := by simpa [hs] using e.apply_symm_apply i
        exact he_inr b (hi'.symm ▸ hi2)
    · intro hne
      obtain ⟨a, ha⟩ : ∃ a, sA a = true := by
        by_contra hall; push Not at hall
        exact hne (funext (fun a => by cases h : sA a; rfl; exact False.elim (hall a h)))
      exact ⟨e (Sum.inl a), by simp [ha], he_inl a⟩
  have hiffB : ∀ sB, (∃ j, mergeVec e sA sB j = true ∧ j ∉ A) ↔ 0 < wt sB := by
    intro sB
    rw [zero_lt_wt_iff]
    constructor
    · rintro ⟨j, hj1, hj2⟩ h0
      cases hs : e.symm j with
      | inr b =>
        simp only [mergeVec, hs, Sum.elim_inr] at hj1
        have := congrFun h0 b; simp [hj1] at this
      | inl a =>
        have hj' : e (Sum.inl a) = j := by simpa [hs] using e.apply_symm_apply j
        exact hj2 (hj'.symm ▸ he_inl a)
    · intro hne
      obtain ⟨b, hb⟩ : ∃ b, sB b = true := by
        by_contra hall; push Not at hall
        exact hne (funext (fun b => by cases h : sB b; rfl; exact False.elim (hall b h)))
      exact ⟨e (Sum.inr b), by simp [hb], he_inr b⟩
  split_ifs with hsA
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun sB _ => ?_)
    simp [hiffA sB, hiffB sB, hsA]
  · symm
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun sB _ => ?_)
    simp [hiffA sB, hsA]

/-- 3-block hypercontractivity bounds `𝔼[V(z₁, z₂)²]` and `𝔼[Inf_a(u z₁ z₂)²]` for the decoupled
difference polynomial `u z₁ z₂ y = h(y, z₁) - h(y, z₂)`. -/
theorem decoupled_second_moments {n mA mB d : ℕ} (A : Finset (Fin n))
    (e : Fin mA ⊕ Fin mB ≃ Fin n)
    (he_inl : ∀ a, e (Sum.inl a) ∈ A) (he_inr : ∀ b, e (Sum.inr b) ∉ A)
    {h : (Fin n → Bool) → ℝ} (hdeg : HasDegreeLe (d + 2) h) :
    let u : (Fin mB → Bool) → (Fin mB → Bool) → (Fin mA → Bool) → ℝ :=
      fun z₁ z₂ y => h (mergeVec e y z₁) - h (mergeVec e y z₂)
    let Wcross : ℝ := ∑ s : Fin n → Bool,
      if (∃ i, s i = true ∧ i ∈ A) ∧ (∃ j, s j = true ∧ j ∉ A) then
        fourierHat h s ^ 2
      else 0
    (unifExpect (fun z₁ => unifExpect (fun z₂ => variance (u z₁ z₂) ^ 2)) ≤
      (9 : ℝ) ^ (d + 2) * (2 * Wcross) ^ 2) ∧
    (∀ a : Fin mA,
      unifExpect (fun z₁ => unifExpect (fun z₂ => coordInf a (u z₁ z₂) ^ 2)) ≤
        16 * (9 : ℝ) ^ (d + 1) * coordInf (e (Sum.inl a)) h ^ 2) := by
  classical
  let u : (Fin mB → Bool) → (Fin mB → Bool) → (Fin mA → Bool) → ℝ :=
    fun z₁ z₂ y => h (mergeVec e y z₁) - h (mergeVec e y z₂)
  set Wcross : ℝ := ∑ s : Fin n → Bool,
    if (∃ i, s i = true ∧ i ∈ A) ∧ (∃ j, s j = true ∧ j ∉ A) then
      fourierHat h s ^ 2
    else 0
  have hV_exp : unifExpect (fun z₁ => unifExpect (fun z₂ => variance (u z₁ z₂))) = 2 * Wcross :=
    (decoupled_deg_and_var_expect A e he_inl he_inr hdeg).2
  constructor
  · let U3 : (Fin (mA + (mB + mB)) → Bool) → ℝ := fun w =>
      let p := (tripleCubeEquiv mA mB).symm w
      u p.2.1 p.2.2 p.1 - unifExpect (u p.2.1 p.2.2)
    have hU3_deg : HasDegreeLe (d + 2) U3 := by
      have hsub1 : HasDegreeLe (d + 2) (fun w =>
          let p := (tripleCubeEquiv mA mB).symm w
          h (mergeVec e p.1 p.2.1) - h (mergeVec e p.1 p.2.2)) :=
        hasDegreeLe_sub (lift_left_hasDegreeLe e hdeg) (lift_right_hasDegreeLe e hdeg)
      let e1 : Fin mA ⊕ Fin (mB + mB) ≃ Fin (mA + (mB + mB)) := finSumFinEquiv
      let Jz : Finset (Fin (mA + (mB + mB))) :=
        Finset.univ.filter (fun i => ∃ b : Fin (mB + mB), i = e1 (Sum.inr b))
      have hce : (fun w : Fin (mA + (mB + mB)) → Bool =>
          let p := (tripleCubeEquiv mA mB).symm w
          unifExpect (u p.2.1 p.2.2)) =
          condExpect Jz (fun w =>
            let p := (tripleCubeEquiv mA mB).symm w
            h (mergeVec e p.1 p.2.1) - h (mergeVec e p.1 p.2.2)) := by
        funext w
        unfold condExpect
        rw [unifExpect_split e1]
        set pw := (tripleCubeEquiv mA mB).symm w
        have hw_eq : w = mergeVec e1 pw.1 (mergeVec finSumFinEquiv pw.2.1 pw.2.2) := by
          rw [← tripleCubeEquiv_apply]
          exact (Equiv.apply_symm_apply (tripleCubeEquiv mA mB) w).symm
        have hconst_z : ∀ y' : Fin mA → Bool, ∀ z' : Fin (mB + mB) → Bool,
            (fun i => if i ∈ Jz then w i else mergeVec e1 y' z' i) =
              tripleCubeEquiv mA mB (y', pw.2.1, pw.2.2) := by
          intro y' z'
          rw [tripleCubeEquiv_apply]
          funext i
          cases hs : finSumFinEquiv.symm i with
          | inl a =>
            have hnot : i ∉ Jz := by
              simp only [Jz, Finset.mem_filter, Finset.mem_univ, true_and]
              rintro ⟨b, hb⟩
              have := congrArg finSumFinEquiv.symm hb
              simp [e1, hs] at this
            simp [e1, hnot, mergeVec, hs]
          | inr b =>
            have hmem : i ∈ Jz := by
              simp only [Jz, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨b, (by simpa [e1, hs] using (finSumFinEquiv.apply_symm_apply i).symm)⟩
            have hwi : w i = mergeVec finSumFinEquiv pw.2.1 pw.2.2 b := by
              rw [hw_eq]; simp [e1, mergeVec, hs]
            simp [hmem, hwi, mergeVec, hs]
        have hsimp : ∀ y' : Fin mA → Bool,
            unifExpect (fun z' : Fin (mB + mB) → Bool =>
              let p := (tripleCubeEquiv mA mB).symm
                (fun i => if i ∈ Jz then w i else mergeVec e1 y' z' i)
              h (mergeVec e p.1 p.2.1) - h (mergeVec e p.1 p.2.2)) =
            u pw.2.1 pw.2.2 y' := by
          intro y'
          have hfun : ∀ z' : Fin (mB + mB) → Bool,
              (let p := (tripleCubeEquiv mA mB).symm
                (fun i => if i ∈ Jz then w i else mergeVec e1 y' z' i)
              h (mergeVec e p.1 p.2.1) - h (mergeVec e p.1 p.2.2)) = u pw.2.1 pw.2.2 y' := by
            intro z'
            rw [hconst_z y' z', Equiv.symm_apply_apply]
          simp_rw [hfun]
          exact unifExpect_const _
        simp_rw [hsimp]
      have hce_deg : HasDegreeLe (d + 2) (fun w : Fin (mA + (mB + mB)) → Bool =>
          let p := (tripleCubeEquiv mA mB).symm w
          unifExpect (u p.2.1 p.2.2)) := by
        rw [hce]
        exact condExpect_hasDegreeLe Jz hsub1
      exact hasDegreeLe_sub hsub1 hce_deg
    have hU3_l2 : l2NormSq U3 = 2 * Wcross := by
      unfold l2NormSq
      exact (unifExpect_triple (fun y z₁ z₂ => (u z₁ z₂ y - unifExpect (u z₁ z₂)) ^ 2)).trans hV_exp
    calc unifExpect (fun z₁ => unifExpect (fun z₂ => variance (u z₁ z₂) ^ 2))
        ≤ unifExpect (fun z₁ => unifExpect (fun z₂ =>
            unifExpect (fun y => (u z₁ z₂ y - unifExpect (u z₁ z₂)) ^ 4))) := by
          refine unifExpect_mono (fun z₁ => unifExpect_mono (fun z₂ => ?_))
          have hcs := sq_unifExpect_le_unifExpect_sq
            (fun y => (u z₁ z₂ y - unifExpect (u z₁ z₂)) ^ 2)
          have h4 : (fun y => ((u z₁ z₂ y - unifExpect (u z₁ z₂)) ^ 2) ^ 2) =
              fun y => (u z₁ z₂ y - unifExpect (u z₁ z₂)) ^ 4 := by funext y; ring
          rw [h4] at hcs
          exact hcs
      _ = unifExpect (fun w => U3 w ^ 4) :=
          (unifExpect_triple (fun y z₁ z₂ => (u z₁ z₂ y - unifExpect (u z₁ z₂)) ^ 4)).symm
      _ ≤ (9 : ℝ) ^ (d + 2) * l2NormSq U3 ^ 2 := hypercontractive_two_to_four hU3_deg
      _ = (9 : ℝ) ^ (d + 2) * (2 * Wcross) ^ 2 := by rw [hU3_l2]
  · intro a
    let D3 : (Fin (mA + (mB + mB)) → Bool) → ℝ := fun w =>
      let p := (tripleCubeEquiv mA mB).symm w
      coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.1) -
        coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.2)
    have hD3_deg : HasDegreeLe (d + 1) D3 :=
      hasDegreeLe_sub
        (lift_left_hasDegreeLe e (coordDeriv_hasDegreeLe hdeg (e (Sum.inl a))))
        (lift_right_hasDegreeLe e (coordDeriv_hasDegreeLe hdeg (e (Sum.inl a))))
    have hD3_l2 : l2NormSq D3 ≤ 4 * coordInf (e (Sum.inl a)) h := by
      unfold l2NormSq
      have hpt : ∀ w, D3 w ^ 2 ≤
          2 * (let p := (tripleCubeEquiv mA mB).symm w
               coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.1) ^ 2) +
          2 * (let p := (tripleCubeEquiv mA mB).symm w
               coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.2) ^ 2) := by
        intro w
        simp only [D3]
        nlinarith [sq_nonneg (coordDeriv (e (Sum.inl a)) h (mergeVec e
          ((tripleCubeEquiv mA mB).symm w).1 ((tripleCubeEquiv mA mB).symm w).2.1) +
          coordDeriv (e (Sum.inl a)) h (mergeVec e
          ((tripleCubeEquiv mA mB).symm w).1 ((tripleCubeEquiv mA mB).symm w).2.2))]
      have hL : unifExpect (fun w =>
          let p := (tripleCubeEquiv mA mB).symm w
          coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.1) ^ 2) =
          coordInf (e (Sum.inl a)) h := by
        rw [unifExpect_triple (fun y z₁ _ =>
          coordDeriv (e (Sum.inl a)) h (mergeVec e y z₁) ^ 2)]
        simp_rw [unifExpect_const]
        rw [unifExpect_comm]
        exact (unifExpect_split e (fun x => coordDeriv (e (Sum.inl a)) h x ^ 2)).symm
      have hR : unifExpect (fun w =>
          let p := (tripleCubeEquiv mA mB).symm w
          coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.2) ^ 2) =
          coordInf (e (Sum.inl a)) h := by
        rw [unifExpect_triple (fun y _ z₂ =>
          coordDeriv (e (Sum.inl a)) h (mergeVec e y z₂) ^ 2), unifExpect_const,
          unifExpect_comm]
        exact (unifExpect_split e (fun x => coordDeriv (e (Sum.inl a)) h x ^ 2)).symm
      calc unifExpect (fun w => D3 w ^ 2)
          ≤ unifExpect (fun w =>
              2 * (let p := (tripleCubeEquiv mA mB).symm w
                   coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.1) ^ 2) +
              2 * (let p := (tripleCubeEquiv mA mB).symm w
                   coordDeriv (e (Sum.inl a)) h (mergeVec e p.1 p.2.2) ^ 2)) :=
            unifExpect_mono hpt
        _ = 2 * coordInf (e (Sum.inl a)) h + 2 * coordInf (e (Sum.inl a)) h := by
            rw [unifExpect_add, unifExpect_mul_const, unifExpect_mul_const, hL, hR]
        _ = 4 * coordInf (e (Sum.inl a)) h := by ring
    have hderiv_u : ∀ z₁ z₂ y,
        coordDeriv a (u z₁ z₂) y =
          coordDeriv (e (Sum.inl a)) h (mergeVec e y z₁) -
            coordDeriv (e (Sum.inl a)) h (mergeVec e y z₂) := by
      intro z₁ z₂ y
      unfold coordDeriv u
      rw [update_mergeVec_inl, update_mergeVec_inl, update_mergeVec_inl, update_mergeVec_inl]
      ring
    calc unifExpect (fun z₁ => unifExpect (fun z₂ => coordInf a (u z₁ z₂) ^ 2))
        ≤ unifExpect (fun z₁ => unifExpect (fun z₂ =>
            unifExpect (fun y => coordDeriv a (u z₁ z₂) y ^ 4))) := by
          refine unifExpect_mono (fun z₁ => unifExpect_mono (fun z₂ => ?_))
          have hcs := sq_unifExpect_le_unifExpect_sq (fun y => coordDeriv a (u z₁ z₂) y ^ 2)
          have h4 : (fun y => (coordDeriv a (u z₁ z₂) y ^ 2) ^ 2) =
              fun y => coordDeriv a (u z₁ z₂) y ^ 4 := by funext y; ring
          rw [h4] at hcs
          exact hcs
      _ = unifExpect (fun w => D3 w ^ 4) := by
          have h := unifExpect_triple (fun y z₁ z₂ =>
            (coordDeriv (e (Sum.inl a)) h (mergeVec e y z₁) -
              coordDeriv (e (Sum.inl a)) h (mergeVec e y z₂)) ^ 4)
          simp_rw [hderiv_u]
          exact h.symm
      _ ≤ (9 : ℝ) ^ (d + 1) * l2NormSq D3 ^ 2 := hypercontractive_two_to_four hD3_deg
      _ ≤ (9 : ℝ) ^ (d + 1) * (4 * coordInf (e (Sum.inl a)) h) ^ 2 := by
          gcongr
          exact l2NormSq_nonneg D3
      _ = 16 * (9 : ℝ) ^ (d + 1) * coordInf (e (Sum.inl a)) h ^ 2 := by ring

/-- Helper 3: Subcase 2b of the inductive step (when `W^{\ge 2}[h] < η₀`, `h` is almost linear). -/
private theorem small_inf_ind_almost_linear {n d : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}
    (hT : 0 < T) (hmean : unifExpect h = 0) (hl2 : l2NormSq h = 1)
    (hinf : ∀ i, coordInf i h ≤ (dfkoMeanZeroParams (d + 1) T).1)
    (hsmall : fourierTail 1 h < min (1 / 2 : ℝ) ((1 / 72 : ℝ) ^ degOneBlocks (3 * T) * T ^ 2 / 2)) :
    (dfkoMeanZeroParams (d + 1) T).2 ≤ prob (fun x => T ≤ |h x|) := by
  set p₁ : ℝ := (1 / 72 : ℝ) ^ degOneBlocks (3 * T)
  set η₀ : ℝ := min (1 / 2 : ℝ) (p₁ * T ^ 2 / 2)
  refine (min_le_left _ _).trans ?_
  set h₁ := lowDeg 1 h
  have hh₁_deg : HasDegreeLe 1 h₁ := lowDeg_hasDegreeLe 1 h
  have hh₁_mean : unifExpect h₁ = 0 := by
    rw [← fourierHat_zero, fourierHat_lowDeg]
    have hwt0 : wt (fun _ : Fin n => false) = 0 := (wt_eq_zero_iff _).mpr rfl
    simp [hwt0, fourierHat_zero, hmean]
  have hh₁_l2_ge : (1 / 2 : ℝ) ≤ l2NormSq h₁ := by
    have hadd := l2NormSq_lowDeg_add_fourierTail 1 h
    rw [hl2] at hadd
    have hη_le : η₀ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hh₁_l2_pos : 0 < l2NormSq h₁ := lt_of_lt_of_le (by norm_num) hh₁_l2_ge
  set s₁ : ℝ := Real.sqrt (l2NormSq h₁)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hh₁_l2_pos
  have hs₁_sq : s₁ ^ 2 = l2NormSq h₁ := Real.sq_sqrt (le_of_lt hh₁_l2_pos)
  let h₁n : (Fin n → Bool) → ℝ := fun x => (1 / s₁) * h₁ x
  have hh₁n_deg : HasDegreeLe 1 h₁n := hasDegreeLe_mul_const _ hh₁_deg
  have hh₁n_mean : unifExpect h₁n = 0 := by
    rw [unifExpect_mul_const, hh₁_mean, mul_zero]
  have hh₁n_l2 : l2NormSq h₁n = 1 := by
    rw [l2NormSq_mul_const, div_pow, one_pow, hs₁_sq]
    field_simp
  have hh₁n_inf : ∀ i, coordInf i h₁n ≤ 1 / (2 * (degOneBlocks (3 * T) : ℝ)) := by
    intro i
    rw [coordInf_mul_const, div_pow, one_pow, hs₁_sq]
    have hi1 : coordInf i h₁ ≤ coordInf i h := coordInf_lowDeg_le i 1 h
    have hi2 : coordInf i h ≤ (1 / 2 : ℝ) * (1 / (2 * (degOneBlocks (3 * T) : ℝ))) :=
      (hinf i).trans (min_le_left _ _)
    have hdiv : 1 / l2NormSq h₁ ≤ 2 := by
      rw [div_le_iff₀ hh₁_l2_pos]
      linarith
    calc 1 / l2NormSq h₁ * coordInf i h₁
        ≤ 2 * coordInf i h₁ := mul_le_mul_of_nonneg_right hdiv (coordInf_nonneg i h₁)
      _ ≤ 2 * ((1 / 2 : ℝ) * (1 / (2 * (degOneBlocks (3 * T) : ℝ)))) := by linarith
      _ = 1 / (2 * (degOneBlocks (3 * T) : ℝ)) := by ring
  have hp1_bound := deg_one_small_inf_tail (by linarith : 0 < 3 * T) hh₁n_deg hh₁n_mean
    hh₁n_l2 hh₁n_inf
  have hh₁_tail : p₁ ≤ prob (fun x => 2 * T ≤ |h₁ x|) := by
    refine hp1_bound.trans (prob_mono (fun x hx => ?_))
    have habs : |h₁n x| = |h₁ x| / s₁ := by
      simp only [h₁n, abs_mul, abs_of_pos (by positivity : 0 < 1 / s₁)]
      ring
    rw [habs] at hx
    have h1 : 3 * T * s₁ ≤ |h₁ x| := (le_div_iff₀ hs₁_pos).mp hx
    have h2 : 2 * T ≤ 3 * T * s₁ := by
      have hsq : (2 * T) ^ 2 ≤ (3 * T * s₁) ^ 2 := by
        have hrew : (3 * T * s₁) ^ 2 = 9 * T ^ 2 * s₁ ^ 2 := by ring
        rw [hrew, hs₁_sq]
        nlinarith
      nlinarith
    linarith
  have hmarkov : prob (fun x => T ≤ |h x - h₁ x|) ≤ p₁ / 2 := by
    have hsq_prob : prob (fun x => T ≤ |h x - h₁ x|) ≤
        prob (fun x => T ^ 2 ≤ (h x - h₁ x) ^ 2) :=
      prob_mono (fun x hx => by
        have := pow_le_pow_left₀ (le_of_lt hT) hx 2
        simpa [sq_abs] using this)
    have hm := markov_nonneg (Z := fun x => (h x - h₁ x) ^ 2)
      (fun _ => sq_nonneg _) (pow_pos hT 2)
    have hl2_rem : unifExpect (fun x => (h x - h₁ x) ^ 2) = fourierTail 1 h :=
      l2DistSq_lowDeg_eq_fourierTail 1 h
    rw [hl2_rem] at hm
    have hη_le : η₀ ≤ p₁ * T ^ 2 / 2 := min_le_right _ _
    have hlt : fourierTail 1 h / T ^ 2 ≤ p₁ / 2 := by
      rw [div_le_iff₀ (pow_pos hT 2)]
      linarith
    exact hsq_prob.trans (hm.trans hlt)
  have htri : prob (fun x => 2 * T ≤ |h₁ x|) ≤
      prob (fun x => T ≤ |h x|) + prob (fun x => T ≤ |h x - h₁ x|) := by
    calc prob (fun x => 2 * T ≤ |h₁ x|)
        ≤ prob (fun x => T ≤ |h x| ∨ T ≤ |h x - h₁ x|) :=
          prob_mono (fun x hx => by
            by_contra hnot
            push Not at hnot
            have h1 : |h₁ x| ≤ |h x| + |h x - h₁ x| := by
              have hsub := abs_sub (h x) (h x - h₁ x)
              have hsimp : h x - (h x - h₁ x) = h₁ x := by ring
              rwa [hsimp] at hsub
            linarith)
      _ ≤ prob (fun x => T ≤ |h x|) + prob (fun x => T ≤ |h x - h₁ x|) := prob_or_le _ _
  linarith

/-- Helper 4: Subcase 1 of the inductive step (when `W^{\ge 2}[h] ≥ η₀`, decouple to degree `d + 1`). -/
private theorem small_inf_ind_decouple {n d : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}
    (hT : 0 < T) (hdeg : HasDegreeLe (d + 2) h) (hl2 : l2NormSq h = 1)
    (hinf : ∀ i, coordInf i h ≤ (dfkoMeanZeroParams (d + 1) T).1)
    (hlarge : min (1 / 2 : ℝ) ((1 / 72 : ℝ) ^ degOneBlocks (3 * T) * T ^ 2 / 2) ≤ fourierTail 1 h)
    (ih2 : ∀ {m : ℕ} {g : (Fin m → Bool) → ℝ} {T₁ : ℝ}, 0 < T₁ →
      HasDegreeLe (d + 1) g → variance g = 1 →
      (∀ i, coordInf i g ≤ dfkoNormTheta d T₁) →
      dfkoNormBeta d T₁ ≤ prob (fun x => T₁ ≤ |g x|)) :
    (dfkoMeanZeroParams (d + 1) T).2 ≤ prob (fun x => T ≤ |h x|) := by
  classical
  set p₁ : ℝ := (1 / 72 : ℝ) ^ degOneBlocks (3 * T)
  set η₀ : ℝ := min (1 / 2 : ℝ) (p₁ * T ^ 2 / 2)
  set T' : ℝ := 2 * T / Real.sqrt (η₀ / 2)
  set θ_prev : ℝ := dfkoNormTheta d T'
  set β_prev : ℝ := dfkoNormBeta d T'
  set ζ : ℝ := ((η₀ / 2) * θ_prev) ^ 2
  have hp₁_pos : 0 < p₁ := by positivity
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hT'_pos : 0 < T' := by positivity
  have hθp_pos : 0 < θ_prev := dfkoNormTheta_pos d hT'_pos
  have hβp_pos : 0 < β_prev := dfkoNormBeta_pos d hT'_pos
  have hζ_pos : 0 < ζ := by positivity
  refine (min_le_right _ _).trans ?_
  obtain ⟨A, hA⟩ := exists_good_bipartition h
  have hWge2_eq : (∑ s : Fin n → Bool, if 2 ≤ wt s then fourierHat h s ^ 2 else 0) =
      fourierTail 1 h := by
    unfold fourierTail
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have : (2 ≤ wt s) ↔ (1 < wt s) := by omega
    simp [this]
  let e := subsetSplitEquiv A
  let mA := A.card
  let mB := Aᶜ.card
  set Wcross : ℝ := ∑ s : Fin n → Bool,
    if (∃ i, s i = true ∧ i ∈ A) ∧ (∃ j, s j = true ∧ j ∉ A) then
      fourierHat h s ^ 2
    else 0
  have hWcross_ge : η₀ / 2 ≤ Wcross := by linarith [hA, hWge2_eq, hlarge]
  have hWcross_pos : 0 < Wcross := lt_of_lt_of_le (by positivity) hWcross_ge
  let u : (Fin mB → Bool) → (Fin mB → Bool) → (Fin mA → Bool) → ℝ :=
    fun z₁ z₂ y => h (mergeVec e y z₁) - h (mergeVec e y z₂)
  obtain ⟨hu_deg, hV_exp⟩ := decoupled_deg_and_var_expect A e
    (subsetSplitEquiv_inl_mem A) (subsetSplitEquiv_inr_not_mem A) hdeg
  obtain ⟨hV_sq_nested, ha_bound⟩ := decoupled_second_moments A e
    (subsetSplitEquiv_inl_mem A) (subsetSplitEquiv_inr_not_mem A) hdeg
  let e2 : Fin mB ⊕ Fin mB ≃ Fin (mB + mB) := finSumFinEquiv
  let Vpair : (Fin (mB + mB) → Bool) → ℝ := fun z =>
    let p := (splitEquiv e2).symm z
    variance (u p.1 p.2)
  have hVpair_exp : unifExpect Vpair = 2 * Wcross := by
    rw [unifExpect_split e2]
    have heq : (fun z₁ => unifExpect (fun z₂ => Vpair (mergeVec e2 z₁ z₂))) =
        fun z₁ => unifExpect (fun z₂ => variance (u z₁ z₂)) := by
      funext z₁; congr 1; funext z₂
      simp only [Vpair]
      have hinv : (splitEquiv e2).symm (mergeVec e2 z₁ z₂) = (z₁, z₂) :=
        Equiv.symm_apply_apply (splitEquiv e2) (z₁, z₂)
      rw [hinv]
    rw [heq, hV_exp]
  have hVpair_sq : unifExpect (fun z => Vpair z ^ 2) ≤ (9 : ℝ) ^ (d + 2) * (2 * Wcross) ^ 2 := by
    rw [unifExpect_split e2]
    have heq : (fun z₁ => unifExpect (fun z₂ => Vpair (mergeVec e2 z₁ z₂) ^ 2)) =
        fun z₁ => unifExpect (fun z₂ => variance (u z₁ z₂) ^ 2) := by
      funext z₁; congr 1; funext z₂
      simp only [Vpair]
      have hinv : (splitEquiv e2).symm (mergeVec e2 z₁ z₂) = (z₁, z₂) :=
        Equiv.symm_apply_apply (splitEquiv e2) (z₁, z₂)
      rw [hinv]
    rw [heq]
    exact hV_sq_nested
  have hprob_V : 1 / (4 * (9 : ℝ) ^ (d + 2)) ≤ prob (fun z => η₀ / 2 ≤ Vpair z) := by
    have hposE : 0 < unifExpect Vpair := by rw [hVpair_exp]; linarith
    have hpz := paley_zygmund_half hposE
    have hsq_pos : 0 < unifExpect (fun z => Vpair z ^ 2) := by
      have := sq_unifExpect_le_unifExpect_sq Vpair
      nlinarith
    have h1 : 1 / (4 * (9 : ℝ) ^ (d + 2)) ≤ prob (fun z => unifExpect Vpair / 2 ≤ Vpair z) := by
      calc 1 / (4 * (9 : ℝ) ^ (d + 2))
          = (2 * Wcross) ^ 2 / (4 * ((9 : ℝ) ^ (d + 2) * (2 * Wcross) ^ 2)) := by
            have hne : (2 * Wcross) ^ 2 ≠ 0 := ne_of_gt (pow_pos (by linarith) 2)
            field_simp
        _ ≤ (2 * Wcross) ^ 2 / (4 * unifExpect (fun z => Vpair z ^ 2)) := by gcongr
        _ = unifExpect Vpair ^ 2 / (4 * unifExpect (fun z => Vpair z ^ 2)) := by rw [hVpair_exp]
        _ ≤ prob (fun z => unifExpect Vpair / 2 ≤ Vpair z) := hpz
    refine h1.trans (prob_mono (fun z hz => ?_))
    rw [hVpair_exp] at hz
    linarith
  let Spair : (Fin (mB + mB) → Bool) → ℝ := fun z =>
    let p := (splitEquiv e2).symm z
    ∑ a : Fin mA, coordInf a (u p.1 p.2) ^ 2
  have hSpair_exp : unifExpect Spair ≤
      16 * (9 : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) * (dfkoMeanZeroParams (d + 1) T).1 := by
    have hswap : unifExpect Spair =
        ∑ a : Fin mA, unifExpect (fun z₁ => unifExpect (fun z₂ => coordInf a (u z₁ z₂) ^ 2)) := by
      rw [unifExpect_split e2]
      have heq : (fun z₁ => unifExpect (fun z₂ => Spair (mergeVec e2 z₁ z₂))) =
          fun z₁ => unifExpect (fun z₂ => ∑ a : Fin mA, coordInf a (u z₁ z₂) ^ 2) := by
        funext z₁; congr 1; funext z₂
        simp only [Spair]
        have hinv : (splitEquiv e2).symm (mergeVec e2 z₁ z₂) = (z₁, z₂) :=
          Equiv.symm_apply_apply (splitEquiv e2) (z₁, z₂)
        rw [hinv]
      rw [heq]
      simp_rw [unifExpect_sum]
    rw [hswap]
    calc ∑ a : Fin mA, unifExpect (fun z₁ => unifExpect (fun z₂ => coordInf a (u z₁ z₂) ^ 2))
        ≤ ∑ a : Fin mA, 16 * (9 : ℝ) ^ (d + 1) * coordInf (e (Sum.inl a)) h ^ 2 :=
          Finset.sum_le_sum (fun a _ => ha_bound a)
      _ = 16 * (9 : ℝ) ^ (d + 1) * ∑ a : Fin mA, coordInf (e (Sum.inl a)) h ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 16 * (9 : ℝ) ^ (d + 1) *
            ((dfkoMeanZeroParams (d + 1) T).1 * ∑ a : Fin mA, coordInf (e (Sum.inl a)) h) := by
          gcongr
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun a _ => ?_)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hinf (e (Sum.inl a))) (coordInf_nonneg _ _)
      _ ≤ 16 * (9 : ℝ) ^ (d + 1) * ((dfkoMeanZeroParams (d + 1) T).1 * totalInf h) := by
          gcongr
          · exact (dfkoMeanZeroParams_pos (d + 1) hT).1.le
          · unfold totalInf
            have hinj : Function.Injective (fun a : Fin mA => e (Sum.inl a)) :=
              e.injective.comp Sum.inl_injective
            rw [← Finset.sum_image (f := fun i => coordInf i h) (fun a _ b _ hab => hinj hab)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => coordInf_nonneg i h)
      _ ≤ 16 * (9 : ℝ) ^ (d + 1) * ((dfkoMeanZeroParams (d + 1) T).1 * ((d + 2 : ℕ) : ℝ)) := by
          gcongr
          · exact (dfkoMeanZeroParams_pos (d + 1) hT).1.le
          · have htot := totalInf_le_deg_mul_l2NormSq hdeg
            rw [hl2, mul_one] at htot
            exact htot
      _ = 16 * (9 : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) * (dfkoMeanZeroParams (d + 1) T).1 := by
          ring
  have hprob_S_bad : prob (fun z => ¬ Spair z ≤ ζ) ≤ 1 / (8 * (9 : ℝ) ^ (d + 2)) := by
    have hsub : prob (fun z => ¬ Spair z ≤ ζ) ≤ prob (fun z => ζ ≤ Spair z) :=
      prob_mono (fun z hz => le_of_lt (not_le.mp hz))
    have hm := markov_nonneg (Z := Spair) (fun z =>
      Finset.sum_nonneg (fun a _ => sq_nonneg _)) hζ_pos
    have hθ_le : (dfkoMeanZeroParams (d + 1) T).1 ≤
        ζ / (128 * ((d + 2 : ℕ) : ℝ) * (9 : ℝ) ^ (2 * (d + 2) - 1)) :=
      min_le_right _ _
    have hbound : unifExpect Spair / ζ ≤ 1 / (8 * (9 : ℝ) ^ (d + 2)) := by
      rw [div_le_iff₀ hζ_pos]
      have hpow : (9 : ℝ) ^ (2 * (d + 2) - 1) = (9 : ℝ) ^ (d + 1) * (9 : ℝ) ^ (d + 2) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (dfkoMeanZeroParams (d + 1) T).1 *
          (128 * ((d + 2 : ℕ) : ℝ) * (9 : ℝ) ^ (2 * (d + 2) - 1)) ≤ ζ :=
        (le_div_iff₀ (by positivity)).mp hθ_le
      rw [hpow] at h1
      have h2 : 16 * (9 : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) * (dfkoMeanZeroParams (d + 1) T).1 ≤
          ζ / (8 * (9 : ℝ) ^ (d + 2)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h3 : 1 / (8 * (9 : ℝ) ^ (d + 2)) * ζ = ζ / (8 * (9 : ℝ) ^ (d + 2)) := by ring
      linarith [hSpair_exp, h2, h3]
    exact hsub.trans (hm.trans hbound)
  have hprob_good : 1 / (8 * (9 : ℝ) ^ (d + 2)) ≤
      prob (fun z => η₀ / 2 ≤ Vpair z ∧ Spair z ≤ ζ) := by
    have hinter := prob_and_ge (fun z => η₀ / 2 ≤ Vpair z) (fun z => Spair z ≤ ζ)
    have hhalf : 1 / (4 * (9 : ℝ) ^ (d + 2)) - 1 / (8 * (9 : ℝ) ^ (d + 2)) =
        1 / (8 * (9 : ℝ) ^ (d + 2)) := by field_simp; ring
    linarith
  have hgood_fiber : ∀ z : Fin (mB + mB) → Bool,
      (η₀ / 2 ≤ Vpair z ∧ Spair z ≤ ζ) →
      β_prev ≤
        prob (fun y => 2 * T ≤ |u ((splitEquiv e2).symm z).1 ((splitEquiv e2).symm z).2 y|) := by
    intro z ⟨hVz, hSz⟩
    set z₁ := ((splitEquiv e2).symm z).1
    set z₂ := ((splitEquiv e2).symm z).2
    have hVz_pos : 0 < variance (u z₁ z₂) := lt_of_lt_of_le (by positivity) hVz
    set sv : ℝ := Real.sqrt (variance (u z₁ z₂))
    have hsv_pos : 0 < sv := Real.sqrt_pos.mpr hVz_pos
    have hsv_sq : sv ^ 2 = variance (u z₁ z₂) := Real.sq_sqrt (le_of_lt hVz_pos)
    let unorm : (Fin mA → Bool) → ℝ := fun y => (1 / sv) * u z₁ z₂ y
    have hun_deg : HasDegreeLe (d + 1) unorm := hasDegreeLe_mul_const _ (hu_deg z₁ z₂)
    have hun_var : variance unorm = 1 := by
      rw [variance_mul_const, div_pow, one_pow, hsv_sq]; field_simp
    have hun_inf : ∀ a, coordInf a unorm ≤ θ_prev := by
      intro a
      rw [coordInf_mul_const, div_pow, one_pow, hsv_sq]
      have ha_sq : coordInf a (u z₁ z₂) ^ 2 ≤ ζ :=
        (Finset.single_le_sum (f := fun a' => coordInf a' (u z₁ z₂) ^ 2)
          (fun a' _ => sq_nonneg _) (Finset.mem_univ a)).trans hSz
      have ha_le : coordInf a (u z₁ z₂) ≤ (η₀ / 2) * θ_prev := by
        have hnonneg : 0 ≤ (η₀ / 2) * θ_prev := by positivity
        have hζ_def : ζ = ((η₀ / 2) * θ_prev) ^ 2 := rfl
        nlinarith [coordInf_nonneg a (u z₁ z₂), hζ_def]
      rw [one_div_mul_eq_div, div_le_iff₀ hVz_pos]
      have := mul_le_mul_of_nonneg_right hVz (le_of_lt hθp_pos)
      linarith
    refine (ih2 hT'_pos hun_deg hun_var hun_inf).trans (prob_mono (fun y hy => ?_))
    have habs : |unorm y| = |u z₁ z₂ y| / sv := by
      simp only [unorm, abs_mul, abs_of_pos (by positivity : 0 < 1 / sv)]; ring
    rw [habs] at hy
    have h1 : T' * sv ≤ |u z₁ z₂ y| := (le_div_iff₀ hsv_pos).mp hy
    have hsqrt_le : Real.sqrt (η₀ / 2) ≤ sv := Real.sqrt_le_sqrt hVz
    have hT'eq : T' * Real.sqrt (η₀ / 2) = 2 * T := by
      simp only [T']
      have hne : Real.sqrt (η₀ / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hT'_pos)
    linarith
  have havg_lb : β_prev / (8 * (9 : ℝ) ^ (d + 2)) ≤
      unifExpect (fun z : Fin (mB + mB) → Bool =>
        prob (fun y => 2 * T ≤ |u ((splitEquiv e2).symm z).1 ((splitEquiv e2).symm z).2 y|)) := by
    calc β_prev / (8 * (9 : ℝ) ^ (d + 2))
        = β_prev * (1 / (8 * (9 : ℝ) ^ (d + 2))) := by ring
      _ ≤ β_prev * prob (fun z => η₀ / 2 ≤ Vpair z ∧ Spair z ≤ ζ) :=
          mul_le_mul_of_nonneg_left hprob_good (le_of_lt hβp_pos)
      _ = unifExpect (fun z => if η₀ / 2 ≤ Vpair z ∧ Spair z ≤ ζ then β_prev else 0) :=
          mul_prob_eq_unifExpect _ _
      _ ≤ unifExpect (fun z =>
            prob (fun y => 2 * T ≤ |u ((splitEquiv e2).symm z).1 ((splitEquiv e2).symm z).2 y|)) :=
          unifExpect_mono (fun z => by
            split_ifs with hz
            · exact hgood_fiber z hz
            · exact prob_nonneg _)
  have havg_ub : unifExpect (fun z : Fin (mB + mB) → Bool =>
        prob (fun y => 2 * T ≤ |u ((splitEquiv e2).symm z).1 ((splitEquiv e2).symm z).2 y|)) ≤
      2 * prob (fun x => T ≤ |h x|) := by
    have hle_z : ∀ z : Fin (mB + mB) → Bool,
        prob (fun y => 2 * T ≤ |u ((splitEquiv e2).symm z).1 ((splitEquiv e2).symm z).2 y|) ≤
          prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).1)|) +
          prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).2)|) := by
      intro z
      calc prob (fun y => 2 * T ≤ |u ((splitEquiv e2).symm z).1 ((splitEquiv e2).symm z).2 y|)
          ≤ prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).1)| ∨
              T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).2)|) :=
            prob_mono (fun y hy => by
              by_contra hnot
              push Not at hnot
              have htri := abs_sub (h (mergeVec e y ((splitEquiv e2).symm z).1))
                (h (mergeVec e y ((splitEquiv e2).symm z).2))
              linarith)
        _ ≤ prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).1)|) +
            prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).2)|) := prob_or_le _ _
    have hprob_split : unifExpect (fun z₁ => prob (fun y => T ≤ |h (mergeVec e y z₁)|)) =
        prob (fun x => T ≤ |h x|) := by
      simp_rw [prob_eq_unifExpect_ite]
      rw [unifExpect_comm]
      exact (unifExpect_split e (fun x => if T ≤ |h x| then (1 : ℝ) else 0)).symm
    have hL : unifExpect (fun z =>
        prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).1)|)) =
        prob (fun x => T ≤ |h x|) := by
      rw [unifExpect_split e2]
      have heq : (fun z₁ => unifExpect (fun z₂ =>
          prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm (mergeVec e2 z₁ z₂)).1)|))) =
          fun z₁ => prob (fun y => T ≤ |h (mergeVec e y z₁)|) := by
        funext z₁
        have hfun : ∀ z₂,
            prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm (mergeVec e2 z₁ z₂)).1)|) =
            prob (fun y => T ≤ |h (mergeVec e y z₁)|) := by
          intro z₂
          have hinv : (splitEquiv e2).symm (mergeVec e2 z₁ z₂) = (z₁, z₂) :=
            Equiv.symm_apply_apply (splitEquiv e2) (z₁, z₂)
          rw [hinv]
        simp_rw [hfun]
        exact unifExpect_const _
      rw [heq, hprob_split]
    have hR : unifExpect (fun z =>
        prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).2)|)) =
        prob (fun x => T ≤ |h x|) := by
      rw [unifExpect_split e2]
      have heq : (fun z₁ => unifExpect (fun z₂ =>
          prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm (mergeVec e2 z₁ z₂)).2)|))) =
          fun _ => unifExpect (fun z₂ => prob (fun y => T ≤ |h (mergeVec e y z₂)|)) := by
        funext z₁; congr 1; funext z₂
        have hinv : (splitEquiv e2).symm (mergeVec e2 z₁ z₂) = (z₁, z₂) :=
          Equiv.symm_apply_apply (splitEquiv e2) (z₁, z₂)
        rw [hinv]
      rw [heq, unifExpect_const, hprob_split]
    calc unifExpect (fun z =>
            prob (fun y => 2 * T ≤ |u ((splitEquiv e2).symm z).1 ((splitEquiv e2).symm z).2 y|))
        ≤ unifExpect (fun z =>
            prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).1)|) +
            prob (fun y => T ≤ |h (mergeVec e y ((splitEquiv e2).symm z).2)|)) :=
          unifExpect_mono hle_z
      _ = 2 * prob (fun x => T ≤ |h x|) := by
          rw [unifExpect_add, hL, hR]; ring
  have h16 : β_prev / (16 * (9 : ℝ) ^ (d + 2)) = (β_prev / (8 * (9 : ℝ) ^ (d + 2))) / 2 := by ring
  change β_prev / (16 * (9 : ℝ) ^ (d + 2)) ≤ prob (fun x => T ≤ |h x|)
  linarith

/-- **Core DFKO07 Small-Influence Large-Deviation Theorem (Mean-Zero & General-Mean):**
For every `d : ℕ` (degree `k = d + 1`), `T > 0`, and degree-`≤ (d + 1)` polynomial `h`:
1. If `𝔼[h] = 0`, `‖h‖₂² = 1`, and `∀ i, Inf_i(h) ≤ (dfkoMeanZeroParams d T).1`, then
   `Pr[|h| ≥ T] ≥ (dfkoMeanZeroParams d T).2`.
2. If `Var(h) = 1` (arbitrary mean) and `∀ i, Inf_i(h) ≤ dfkoNormTheta d T`, then
   `Pr[|h| ≥ T] ≥ dfkoNormBeta d T`. -/
theorem small_inf_deg_le_tail_lower_bound_pair :
    ∀ (d : ℕ),
      (∀ {n : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}, 0 < T →
        HasDegreeLe (d + 1) h → unifExpect h = 0 → l2NormSq h = 1 →
        (∀ i, coordInf i h ≤ (dfkoMeanZeroParams d T).1) →
        (dfkoMeanZeroParams d T).2 ≤ prob (fun x => T ≤ |h x|)) ∧
      (∀ {n : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}, 0 < T →
        HasDegreeLe (d + 1) h → variance h = 1 →
        (∀ i, coordInf i h ≤ dfkoNormTheta d T) →
        dfkoNormBeta d T ≤ prob (fun x => T ≤ |h x|)) := by
  have h1to2 : ∀ (d : ℕ),
      (∀ {n : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}, 0 < T →
        HasDegreeLe (d + 1) h → unifExpect h = 0 → l2NormSq h = 1 →
        (∀ i, coordInf i h ≤ (dfkoMeanZeroParams d T).1) →
        (dfkoMeanZeroParams d T).2 ≤ prob (fun x => T ≤ |h x|)) →
      (∀ {n : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}, 0 < T →
        HasDegreeLe (d + 1) h → variance h = 1 →
        (∀ i, coordInf i h ≤ dfkoNormTheta d T) →
        dfkoNormBeta d T ≤ prob (fun x => T ≤ |h x|)) := by
    intro d hpart1 n h T hT hdeg hvar hinf
    set c := unifExpect h
    let h₀ : (Fin n → Bool) → ℝ := fun x => h x - c
    have hh₀_deg : HasDegreeLe (d + 1) h₀ := hasDegreeLe_sub_const c hdeg
    have hh₀_mean : unifExpect h₀ = 0 := by
      simp only [h₀]
      rw [unifExpect_sub, unifExpect_const, sub_self]
    have hh₀_l2 : l2NormSq h₀ = 1 := hvar
    have hh₀_inf : ∀ i, coordInf i h₀ = coordInf i h := by
      intro i
      have heq : h₀ = fun x => h x + (-c) := by funext x; simp [h₀, sub_eq_add_neg]
      rw [heq, coordInf_add_const]
    by_cases hc : T ≤ |c|
    · unfold dfkoNormBeta
      refine (min_le_left _ _).trans ?_
      rcases le_or_gt 0 c with hc0 | hc0
      · rw [abs_of_nonneg hc0] at hc
        have hpos := pos_prob_lower_of_mean_zero_deg_le hh₀_deg hh₀_mean (by rw [hh₀_l2]; norm_num)
        refine hpos.trans (prob_mono (fun x hx => ?_))
        have : T < h x := by simp only [h₀] at hx; linarith
        exact le_trans (le_of_lt this) (le_abs_self _)
      · rw [abs_of_neg hc0] at hc
        have hneg := neg_prob_lower_of_mean_zero_deg_le hh₀_deg hh₀_mean (by rw [hh₀_l2]; norm_num)
        refine hneg.trans (prob_mono (fun x hx => ?_))
        have : h x < -T := by simp only [h₀] at hx; linarith
        have habs : -h x ≤ |h x| := neg_le_abs _
        linarith
    · push Not at hc
      unfold dfkoNormBeta
      refine (min_le_right _ _).trans ?_
      have hsub := hpart1 (by linarith : 0 < 2 * T) hh₀_deg hh₀_mean hh₀_l2
        (fun i => by rw [hh₀_inf]; exact hinf i)
      refine hsub.trans (prob_mono (fun x hx => ?_))
      have htri : |h₀ x| ≤ |h x| + |c| := abs_sub (h x) c
      linarith
  intro d
  induction d with
  | zero =>
    have h1 : ∀ {n : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}, 0 < T →
        HasDegreeLe 1 h → unifExpect h = 0 → l2NormSq h = 1 →
        (∀ i, coordInf i h ≤ (dfkoMeanZeroParams 0 T).1) →
        (dfkoMeanZeroParams 0 T).2 ≤ prob (fun x => T ≤ |h x|) :=
      fun hT hdeg hmean hl2 hinf => deg_one_small_inf_tail hT hdeg hmean hl2 hinf
    exact ⟨h1, h1to2 0 h1⟩
  | succ d ih =>
    have h1 : ∀ {n : ℕ} {h : (Fin n → Bool) → ℝ} {T : ℝ}, 0 < T →
        HasDegreeLe (d + 2) h → unifExpect h = 0 → l2NormSq h = 1 →
        (∀ i, coordInf i h ≤ (dfkoMeanZeroParams (d + 1) T).1) →
        (dfkoMeanZeroParams (d + 1) T).2 ≤ prob (fun x => T ≤ |h x|) := by
      intro n h T hT hdeg hmean hl2 hinf
      by_cases hsmall : fourierTail 1 h <
          min (1 / 2 : ℝ) ((1 / 72 : ℝ) ^ degOneBlocks (3 * T) * T ^ 2 / 2)
      · exact small_inf_ind_almost_linear hT hmean hl2 hinf hsmall
      · exact small_inf_ind_decouple hT hdeg hl2 hinf (not_lt.mp hsmall) ih.2
    exact ⟨h1, h1to2 (d + 1) h1⟩

/-- **Small-influence large-deviation theorem for arbitrary-mean degree-`≤ k` polynomials (`k ≥ 1`):**
if `Var(h) = 1` and `∀ i, Inf_i(h) ≤ dfkoNormTheta (k - 1) T`, then
`Pr[|h| ≥ T] ≥ dfkoNormBeta (k - 1) T`. -/
theorem small_inf_deg_le_tail_lower_bound {n k : ℕ} (hk : 1 ≤ k) {h : (Fin n → Bool) → ℝ}
    {T : ℝ} (hT : 0 < T) (hdeg : HasDegreeLe k h) (hvar : variance h = 1)
    (hinf : ∀ i, coordInf i h ≤ dfkoNormTheta (k - 1) T) :
    dfkoNormBeta (k - 1) T ≤ prob (fun x => T ≤ |h x|) := by
  have hk_eq : k - 1 + 1 = k := by omega
  exact (small_inf_deg_le_tail_lower_bound_pair (k - 1)).2 hT (hk_eq.symm ▸ hdeg) hvar hinf

/-! ## Section 6: Fiber decomposition & DFKO07 bounded-function tail-vs.-junta dichotomy -/

/-- Explicit influence threshold `τ(k, δ)` for selecting heavy junta coordinates. -/
noncomputable def dfkoJuntaTau (k : ℕ) (δ : ℝ) : ℝ :=
  let T_fib := 2 / Real.sqrt (δ / 2)
  let η_fib := ((δ / 2) * dfkoNormTheta (k - 1) T_fib) ^ 2
  η_fib / (8 * (k : ℝ) * (9 : ℝ) ^ (2 * k - 1))

/-- Explicit dimension-free junta-size bound `J(k, δ) = ⌊k / τ(k, δ)⌋`. -/
noncomputable def dfkoJuntaSize (k : ℕ) (δ : ℝ) : ℕ :=
  Nat.floor ((k : ℝ) / dfkoJuntaTau k δ)

/-- Explicit dimension-free degree-`> k` Fourier tail lower-bound threshold `ε₀(k, δ)`. -/
noncomputable def dfkoTailThreshold (k : ℕ) (δ : ℝ) : ℝ :=
  let T_fib := 2 / Real.sqrt (δ / 2)
  dfkoNormBeta (k - 1) T_fib / (8 * (9 : ℝ) ^ k)

/-- `dfkoJuntaTau k δ` is strictly positive whenever `1 ≤ k` and `0 < δ`. -/
theorem dfkoJuntaTau_pos {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    0 < dfkoJuntaTau k δ := by
  unfold dfkoJuntaTau
  have hT : 0 < 2 / Real.sqrt (δ / 2) := by positivity
  have hθ := dfkoNormTheta_pos (k - 1) hT
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  positivity

/-- `dfkoTailThreshold k δ` is strictly positive whenever `1 ≤ k` and `0 < δ`. -/
theorem dfkoTailThreshold_pos {k : ℕ} (_hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    0 < dfkoTailThreshold k δ := by
  unfold dfkoTailThreshold
  have hT : 0 < 2 / Real.sqrt (δ / 2) := by positivity
  have hβ := dfkoNormBeta_pos (k - 1) hT
  positivity

/-- Fiber variance and influence identities along `J` and `Jᶜ` for `q = p - condExpect J p`. -/
theorem fiber_junta_var_and_inf {n mJ mR : ℕ} (J : Finset (Fin n))
    (e : Fin mJ ⊕ Fin mR ≃ Fin n)
    (he_inl : ∀ a, e (Sum.inl a) ∈ J) (he_inr : ∀ b, e (Sum.inr b) ∉ J)
    (p : (Fin n → Bool) → ℝ) :
    let q : (Fin n → Bool) → ℝ := fun x => p x - condExpect J p x
    (∀ y : Fin mJ → Bool,
      variance (fun z : Fin mR → Bool => p (mergeVec e y z)) =
        l2NormSq (fun z : Fin mR → Bool => q (mergeVec e y z))) ∧
    (∀ y : Fin mJ → Bool, ∀ b : Fin mR,
      coordInf b (fun z : Fin mR → Bool => p (mergeVec e y z)) =
        coordInf b (fun z : Fin mR → Bool => q (mergeVec e y z))) := by
  let q : (Fin n → Bool) → ℝ := fun x => p x - condExpect J p x
  have hconst : ∀ y : Fin mJ → Bool, ∀ z : Fin mR → Bool,
      condExpect J p (mergeVec e y z) = condExpect J p (mergeVec e y (fun _ => false)) := by
    intro y z
    refine isJunta_condExpect J p _ _ (fun i hi => ?_)
    cases hs : e.symm i with
    | inl a => simp [mergeVec, hs]
    | inr b =>
      exfalso
      have hi' : e (Sum.inr b) = i := by simpa [hs] using e.apply_symm_apply i
      exact he_inr b (hi'.symm ▸ hi)
  have hsplit_p : ∀ y : Fin mJ → Bool,
      (fun z : Fin mR → Bool => p (mergeVec e y z)) =
        fun z => q (mergeVec e y z) + condExpect J p (mergeVec e y (fun _ => false)) := by
    intro y
    funext z
    simp only [q]
    rw [← hconst y z]
    ring
  have hmean_q : ∀ y : Fin mJ → Bool,
      unifExpect (fun z : Fin mR → Bool => q (mergeVec e y z)) = 0 := by
    intro y
    rw [← fourierHat_zero, fourierHat_fiber]
    refine Finset.sum_eq_zero (fun sJ _ => ?_)
    have hsub : ∀ i, mergeVec e sJ (fun _ => false) i = true → i ∈ J := by
      intro i hi
      cases hs : e.symm i with
      | inl a =>
        have hi' : e (Sum.inl a) = i := by simpa [hs] using e.apply_symm_apply i
        exact hi' ▸ he_inl a
      | inr b =>
        simp only [mergeVec, hs, Sum.elim_inr] at hi
        exact False.elim (Bool.false_ne_true hi)
    have hhat0 : fourierHat q (mergeVec e sJ (fun _ => false)) = 0 := by
      simp only [q]
      rw [fourierHat_sub, fourierHat_condExpect]
      split_ifs
      ring
    rw [hhat0, zero_mul]
  exact ⟨fun y => by rw [hsplit_p y, variance_add_const, variance_eq_l2NormSq_of_mean_zero (hmean_q y)],
    fun y b => by rw [hsplit_p y, coordInf_add_const]⟩

/-- Good-fiber measure lower bound for `q = p - condExpect J p` along an abstract split
`e : Fin mJ ⊕ Fin mR ≃ Fin n` of `J = heavyCoords p (dfkoJuntaTau k δ)`. -/
theorem fiber_good_measure_ge {n mJ mR k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {p : (Fin n → Bool) → ℝ} (hp_deg : HasDegreeLe k p) (hp_l2 : l2NormSq p ≤ 1)
    (e : Fin mJ ⊕ Fin mR ≃ Fin n)
    (he_inr : ∀ b, e (Sum.inr b) ∉ heavyCoords p (dfkoJuntaTau k δ))
    (hsmall : δ ≤ l2DistSq p (condExpect (heavyCoords p (dfkoJuntaTau k δ)) p)) :
    let J := heavyCoords p (dfkoJuntaTau k δ)
    let q : (Fin n → Bool) → ℝ := fun x => p x - condExpect J p x
    let T_fib := 2 / Real.sqrt (δ / 2)
    let η_fib := ((δ / 2) * dfkoNormTheta (k - 1) T_fib) ^ 2
    1 / (8 * (9 : ℝ) ^ k) ≤
      prob (fun y : Fin mJ → Bool =>
        δ / 2 ≤ l2NormSq (fun z : Fin mR → Bool => q (mergeVec e y z)) ∧
        (∑ b : Fin mR, coordInf b (fun z => q (mergeVec e y z)) ^ 2) ≤ η_fib) := by
  set τ := dfkoJuntaTau k δ
  set J := heavyCoords p τ
  let q : (Fin n → Bool) → ℝ := fun x => p x - condExpect J p x
  set T_fib : ℝ := 2 / Real.sqrt (δ / 2)
  set η_fib : ℝ := ((δ / 2) * dfkoNormTheta (k - 1) T_fib) ^ 2
  have hT_pos : 0 < T_fib := by positivity
  have hθ_pos : 0 < dfkoNormTheta (k - 1) T_fib := dfkoNormTheta_pos (k - 1) hT_pos
  have hη_pos : 0 < η_fib := by positivity
  have hq_deg : HasDegreeLe k q := hasDegreeLe_sub hp_deg (condExpect_hasDegreeLe J hp_deg)
  have hq_l2_eq : l2NormSq q = l2DistSq p (condExpect J p) := rfl
  have hq_l2_le : l2NormSq q ≤ 1 := by
    have h1 : l2NormSq q ≤ l2NormSq p := by
      rw [hq_l2_eq, l2DistSq_condExpect, parseval]
      refine Finset.sum_le_sum (fun s _ => ?_)
      split_ifs
      · exact sq_nonneg _
      · exact le_refl _
    exact h1.trans hp_l2
  have hq_l2_pos : 0 < l2NormSq q := lt_of_lt_of_le hδ hsmall
  let V : (Fin mJ → Bool) → ℝ := fun y => l2NormSq (fun z => q (mergeVec e y z))
  have hV_exp : unifExpect V = l2NormSq q := unifExpect_fiber_l2NormSq e q
  have hV_sq : unifExpect (fun y => V y ^ 2) ≤ (9 : ℝ) ^ k * l2NormSq q ^ 2 :=
    unifExpect_fiber_l2NormSq_sq_le e hq_deg
  have hprob_V : 1 / (4 * (9 : ℝ) ^ k) ≤ prob (fun y => δ / 2 ≤ V y) := by
    have hpz := paley_zygmund_half (Z := V) (by rw [hV_exp]; exact hq_l2_pos)
    have hsq_pos : 0 < unifExpect (fun y => V y ^ 2) := by
      have := sq_unifExpect_le_unifExpect_sq V
      rw [hV_exp] at this
      nlinarith
    have h1 : 1 / (4 * (9 : ℝ) ^ k) ≤ prob (fun y => unifExpect V / 2 ≤ V y) := by
      calc 1 / (4 * (9 : ℝ) ^ k)
          = l2NormSq q ^ 2 / (4 * ((9 : ℝ) ^ k * l2NormSq q ^ 2)) := by
            have hne : l2NormSq q ^ 2 ≠ 0 := ne_of_gt (pow_pos hq_l2_pos 2)
            field_simp
        _ ≤ l2NormSq q ^ 2 / (4 * unifExpect (fun y => V y ^ 2)) := by gcongr
        _ = unifExpect V ^ 2 / (4 * unifExpect (fun y => V y ^ 2)) := by rw [hV_exp]
        _ ≤ prob (fun y => unifExpect V / 2 ≤ V y) := hpz
    refine h1.trans (prob_mono (fun y hy => ?_))
    rw [hV_exp, hq_l2_eq] at hy
    linarith
  let S : (Fin mJ → Bool) → ℝ := fun y =>
    ∑ b : Fin mR, coordInf b (fun z => q (mergeVec e y z)) ^ 2
  have hS_exp : unifExpect S ≤ (9 : ℝ) ^ (k - 1) * τ * (k : ℝ) := by
    simp only [S]
    rw [unifExpect_sum]
    have hk_eq : k - 1 + 1 = k := by omega
    have hinf_q_le : ∀ b : Fin mR, coordInf (e (Sum.inr b)) q ≤ τ := by
      intro b
      have hnotJ : e (Sum.inr b) ∉ J := he_inr b
      have heq_inf : coordInf (e (Sum.inr b)) q = coordInf (e (Sum.inr b)) p := by
        rw [coordInf_eq_sum_fourierHat_sq, coordInf_eq_sum_fourierHat_sq]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        split_ifs with hs
        · simp only [q]
          have hnot_sub : ¬ (∀ i, s i = true → i ∈ J) := fun hall => hnotJ (hall _ hs)
          rw [fourierHat_sub, fourierHat_condExpect]
          split_ifs
          ring
        · rfl
      rw [heq_inf]
      exact le_of_lt (coordInf_lt_of_not_mem_heavyCoords hnotJ)
    calc ∑ b : Fin mR, unifExpect (fun y => coordInf b (fun z => q (mergeVec e y z)) ^ 2)
        ≤ ∑ b : Fin mR, (9 : ℝ) ^ (k - 1) * coordInf (e (Sum.inr b)) q ^ 2 :=
          Finset.sum_le_sum (fun b _ => unifExpect_fiber_coordInf_sq_le e (hk_eq.symm ▸ hq_deg) b)
      _ = (9 : ℝ) ^ (k - 1) * ∑ b : Fin mR, coordInf (e (Sum.inr b)) q ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (9 : ℝ) ^ (k - 1) * (τ * ∑ b : Fin mR, coordInf (e (Sum.inr b)) q) := by
          gcongr
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun b _ => ?_)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hinf_q_le b) (coordInf_nonneg _ _)
      _ ≤ (9 : ℝ) ^ (k - 1) * (τ * totalInf q) := by
          gcongr
          · exact (dfkoJuntaTau_pos hk hδ).le
          · unfold totalInf
            have hinj : Function.Injective (fun b : Fin mR => e (Sum.inr b)) :=
              e.injective.comp Sum.inr_injective
            rw [← Finset.sum_image (f := fun i => coordInf i q) (fun a _ b _ hab => hinj hab)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => coordInf_nonneg i q)
      _ ≤ (9 : ℝ) ^ (k - 1) * (τ * (k : ℝ)) := by
          gcongr
          · exact (dfkoJuntaTau_pos hk hδ).le
          · calc totalInf q ≤ (k : ℝ) * l2NormSq q := totalInf_le_deg_mul_l2NormSq hq_deg
              _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hq_l2_le (Nat.cast_nonneg k)
              _ = (k : ℝ) := mul_one _
      _ = (9 : ℝ) ^ (k - 1) * τ * (k : ℝ) := by ring
  have hprob_S_bad : prob (fun y => ¬ S y ≤ η_fib) ≤ 1 / (8 * (9 : ℝ) ^ k) := by
    have hsub : prob (fun y => ¬ S y ≤ η_fib) ≤ prob (fun y => η_fib ≤ S y) :=
      prob_mono (fun y hy => le_of_lt (not_le.mp hy))
    have hm := markov_nonneg (Z := S) (fun y =>
      Finset.sum_nonneg (fun b _ => sq_nonneg _)) hη_pos
    have hpow : (9 : ℝ) ^ (2 * k - 1) = (9 : ℝ) ^ (k - 1) * (9 : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hbound : unifExpect S / η_fib ≤ 1 / (8 * (9 : ℝ) ^ k) := by
      rw [div_le_iff₀ hη_pos]
      have hτ_eq : τ * (8 * (k : ℝ) * (9 : ℝ) ^ (2 * k - 1)) = η_fib := by
        have hdef : τ = η_fib / (8 * (k : ℝ) * (9 : ℝ) ^ (2 * k - 1)) := rfl
        rw [hdef]
        have hne : 8 * (k : ℝ) * (9 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
        field_simp
      rw [hpow] at hτ_eq
      have h1 : (9 : ℝ) ^ (k - 1) * τ * (k : ℝ) = η_fib / (8 * (9 : ℝ) ^ k) := by
        have hne : 8 * (9 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
        linarith
      have h2 : 1 / (8 * (9 : ℝ) ^ k) * η_fib = η_fib / (8 * (9 : ℝ) ^ k) := by ring
      linarith
    exact hsub.trans (hm.trans hbound)
  have hinter := prob_and_ge (fun y => δ / 2 ≤ V y) (fun y => S y ≤ η_fib)
  have hhalf : 1 / (4 * (9 : ℝ) ^ k) - 1 / (8 * (9 : ℝ) ^ k) = 1 / (8 * (9 : ℝ) ^ k) := by
    field_simp; ring
  linarith

/-- **DFKO07 Bounded-Function Tail-vs.-Junta Dichotomy:**
for every `f : {0,1}^n → [-1, 1]`, degree `k ≥ 1`, and `δ > 0`, letting
`J = heavyCoords (lowDeg k f) (dfkoJuntaTau k δ)`:
1. `|J| ≤ dfkoJuntaSize k δ` (independent of `n`), and
2. either `‖f^{≤k} - condExpect J f^{≤k}‖₂² < δ` or `W^{>k}[f] ≥ dfkoTailThreshold k δ`. -/
theorem dfko07_bounded_dichotomy {n k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    let p := lowDeg k f
    let J := heavyCoords p (dfkoJuntaTau k δ)
    J.card ≤ dfkoJuntaSize k δ ∧
      (l2DistSq p (condExpect J p) < δ ∨ dfkoTailThreshold k δ ≤ fourierTail k f) := by
  classical
  set p := lowDeg k f
  set τ := dfkoJuntaTau k δ
  set J := heavyCoords p τ
  have hτ_pos : 0 < τ := dfkoJuntaTau_pos hk hδ
  have hp_deg : HasDegreeLe k p := lowDeg_hasDegreeLe k f
  have hp_l2 : l2NormSq p ≤ 1 :=
    (l2NormSq_lowDeg_le k f).trans (l2NormSq_le_one_of_abs_le_one hf)
  refine ⟨card_heavyCoords_le_nat hp_deg hp_l2 hτ_pos, ?_⟩
  by_cases hsmall : l2DistSq p (condExpect J p) < δ
  · exact Or.inl hsmall
  · right
    push Not at hsmall
    let e := subsetSplitEquiv J
    let q : (Fin n → Bool) → ℝ := fun x => p x - condExpect J p x
    set T_fib : ℝ := 2 / Real.sqrt (δ / 2)
    set η_fib : ℝ := ((δ / 2) * dfkoNormTheta (k - 1) T_fib) ^ 2
    have hT_pos : 0 < T_fib := by positivity
    have hθ_pos : 0 < dfkoNormTheta (k - 1) T_fib := dfkoNormTheta_pos (k - 1) hT_pos
    have hβ_pos : 0 < dfkoNormBeta (k - 1) T_fib := dfkoNormBeta_pos (k - 1) hT_pos
    obtain ⟨hfiber_var, hfiber_inf⟩ := fiber_junta_var_and_inf J e
      (subsetSplitEquiv_inl_mem J) (subsetSplitEquiv_inr_not_mem J) p
    have hprob_good := fiber_good_measure_ge hk hδ hp_deg hp_l2 e
      (subsetSplitEquiv_inr_not_mem J) hsmall
    have hgood_excess : ∀ y : Fin J.card → Bool,
        (δ / 2 ≤ l2NormSq (fun z => q (mergeVec e y z)) ∧
          (∑ b : Fin Jᶜ.card, coordInf b (fun z => q (mergeVec e y z)) ^ 2) ≤ η_fib) →
        dfkoNormBeta (k - 1) T_fib ≤ unifExpect (fun z => excessSq (p (mergeVec e y z))) := by
      intro y ⟨hVy, hSy⟩
      let py : (Fin Jᶜ.card → Bool) → ℝ := fun z => p (mergeVec e y z)
      have hpy_deg : HasDegreeLe k py := fiber_hasDegreeLe e hp_deg y
      have hVy_pos : 0 < l2NormSq (fun z => q (mergeVec e y z)) :=
        lt_of_lt_of_le (by positivity) hVy
      set sv : ℝ := Real.sqrt (l2NormSq (fun z => q (mergeVec e y z)))
      have hsv_pos : 0 < sv := Real.sqrt_pos.mpr hVy_pos
      have hsv_sq : sv ^ 2 = l2NormSq (fun z => q (mergeVec e y z)) :=
        Real.sq_sqrt (le_of_lt hVy_pos)
      let pyn : (Fin Jᶜ.card → Bool) → ℝ := fun z => (1 / sv) * py z
      have hpyn_deg : HasDegreeLe k pyn := hasDegreeLe_mul_const _ hpy_deg
      have hpyn_var : variance pyn = 1 := by
        rw [variance_mul_const, hfiber_var y, div_pow, one_pow, hsv_sq]
        field_simp
        rfl
      have hpyn_inf : ∀ b, coordInf b pyn ≤ dfkoNormTheta (k - 1) T_fib := by
        intro b
        rw [coordInf_mul_const, hfiber_inf y b, div_pow, one_pow, hsv_sq]
        have hb_sq : coordInf b (fun z => q (mergeVec e y z)) ^ 2 ≤ η_fib :=
          (Finset.single_le_sum (f := fun b' => coordInf b' (fun z => q (mergeVec e y z)) ^ 2)
            (fun b' _ => sq_nonneg _) (Finset.mem_univ b)).trans hSy
        have hb_le : coordInf b (fun z => q (mergeVec e y z)) ≤
            (δ / 2) * dfkoNormTheta (k - 1) T_fib := by
          have hη_def : η_fib = ((δ / 2) * dfkoNormTheta (k - 1) T_fib) ^ 2 := rfl
          nlinarith [coordInf_nonneg b (fun z => q (mergeVec e y z)),
            mul_nonneg (by positivity : (0 : ℝ) ≤ δ / 2) (le_of_lt hθ_pos), hη_def]
        rw [one_div_mul_eq_div, div_le_iff₀ hVy_pos]
        have := mul_le_mul_of_nonneg_right hVy (le_of_lt hθ_pos)
        linarith
      have htail := small_inf_deg_le_tail_lower_bound hk hT_pos hpyn_deg hpyn_var hpyn_inf
      have hge2 : dfkoNormBeta (k - 1) T_fib ≤ prob (fun z => 2 ≤ |py z|) := by
        refine htail.trans (prob_mono (fun z hz => ?_))
        have habs : |pyn z| = |py z| / sv := by
          simp only [pyn, abs_mul, abs_of_pos (by positivity : 0 < 1 / sv)]; ring
        rw [habs] at hz
        have h1 : T_fib * sv ≤ |py z| := (le_div_iff₀ hsv_pos).mp hz
        have hsqrt_le : Real.sqrt (δ / 2) ≤ sv := Real.sqrt_le_sqrt hVy
        have hTeq : T_fib * Real.sqrt (δ / 2) = 2 := by
          simp only [T_fib]
          have hne : Real.sqrt (δ / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          field_simp
        have hmul := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hT_pos)
        linarith
      exact hge2.trans (prob_two_le_abs_le_unifExpect_excessSq py)
    have hexcess : dfkoTailThreshold k δ ≤ unifExpect (fun x => excessSq (p x)) := by
      rw [unifExpect_split e (fun x => excessSq (p x))]
      calc dfkoTailThreshold k δ
          = dfkoNormBeta (k - 1) T_fib * (1 / (8 * (9 : ℝ) ^ k)) := by
            unfold dfkoTailThreshold; ring
        _ ≤ dfkoNormBeta (k - 1) T_fib *
              prob (fun y => δ / 2 ≤ l2NormSq (fun z => q (mergeVec e y z)) ∧
                (∑ b : Fin Jᶜ.card, coordInf b (fun z => q (mergeVec e y z)) ^ 2) ≤ η_fib) :=
            mul_le_mul_of_nonneg_left hprob_good (le_of_lt hβ_pos)
        _ = unifExpect (fun y =>
              if δ / 2 ≤ l2NormSq (fun z => q (mergeVec e y z)) ∧
                (∑ b : Fin Jᶜ.card, coordInf b (fun z => q (mergeVec e y z)) ^ 2) ≤ η_fib
              then dfkoNormBeta (k - 1) T_fib else 0) :=
            mul_prob_eq_unifExpect _ _
        _ ≤ unifExpect (fun y => unifExpect (fun z => excessSq (p (mergeVec e y z)))) :=
            unifExpect_mono (fun y => by
              split_ifs with hy
              · exact hgood_excess y hy
              · exact unifExpect_nonneg (fun z => excessSq_nonneg _))
    exact hexcess.trans (expect_excessSq_lowDeg_le_fourierTail k hf)

/-- **Explicit Degree-`1` Exponential Tail Constant:** for `k = 1` and `0 < δ`,
`72^{-(⌈128 / δ⌉ + 2)} ≤ dfkoTailThreshold 1 δ`, matching clipped Gaussians up to the constant
in the exponent. -/
theorem dfkoTailThreshold_deg_one_ge {δ : ℝ} (hδ : 0 < δ) :
    (1 / 72 : ℝ) ^ (Nat.ceil (128 / δ) + 2) ≤ dfkoTailThreshold 1 δ := by
  simp only [dfkoTailThreshold, dfkoNormBeta, Nat.sub_self, dfkoMeanZeroParams, degOneBlocks]
  have hTsq : 4 * (2 * (2 / Real.sqrt (δ / 2))) ^ 2 = 128 / δ := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hTsq]
  have h1 : (1 / 72 : ℝ) ^ (Nat.ceil (128 / δ) + 1) ≤ 1 / (4 * (9 : ℝ) ^ 1) := by
    have hpow : (1 / 72 : ℝ) ^ (Nat.ceil (128 / δ) + 1) ≤ (1 / 72 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hpow]
  rw [min_eq_right h1]
  have hpow2 : (1 / 72 : ℝ) ^ (Nat.ceil (128 / δ) + 2) =
      (1 / 72 : ℝ) ^ (Nat.ceil (128 / δ) + 1) / (8 * (9 : ℝ) ^ 1) := by
    rw [pow_succ]
    ring
  exact le_of_eq hpow2

end PNP.DFKO07LowDegreeJuntaApproxCore
