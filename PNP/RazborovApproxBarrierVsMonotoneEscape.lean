/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovSymmetricAndArbitraryBarrier
import PNP.MonotoneKWAndRazborovBarrier
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field

/-!
# Razborov's Quadratic Covering Barrier and the Monotone Escape

This module completes the formalization of the limitation theorem of Alexander A. Razborov,
*On the method of approximations* (STOC 1989, pp. 167–176, `doi:10.1145/73007.73023`), by
deriving the **covering** form of the barrier from the distributional form proved in
`PNP.RazborovSymmetricAndArbitraryBarrier`, and contrasts it with the monotone setting in which
the method of approximations does give exponential lower bounds.

1. **Quadratic covering barrier (`razborov_1989_method_of_approx_quadratic_barrier`):** For
   **every** non-monotone approximation model `𝓜` and **every** Boolean function `f` on `n`
   variables, `f` is within `208 * (n + 1) ^ 2` legitimate error sets of some legitimate set
   (`IntCoverable 𝓜 f (208 * (n + 1) ^ 2)`). By the covering soundness theorem, the covering form
   of the method of approximations can therefore never certify more than `O(n ^ 2)` gates.

   The distributional bound `approxDist 𝓜 w f ≤ (16 * n + 8) * ε` quantifies over weights first
   and legitimate sets second, so it does not by itself produce a single legitimate set with a
   small cover. The proof bridges this gap in four steps:
   - **Minimax (`exists_mixed_strategy`):** Sion's minimax theorem (Mathlib's
     `Sion.exists_isSaddlePointOn`), applied to the bilinear payoff
     `∑_A q A * w(f ∆ A)` on the simplex of mixtures `q` of legitimate sets and the compact convex
     set of probability weights whose error sets all weigh at most `η = 1 / (64 * n + 32)`,
     produces one mixture `q` whose expected disagreement with `f` is at most `1 / 4` under
     every such weight.
   - **Greedy covering (`greedy_cover`, `greedy_cover_complete`):** On the set `B` of points
     where `q` errs with probability at least `1 / 3`, every uniform weight must violate the
     error budget, so some error set covers more than an `η` fraction of any nonempty
     `R ⊆ B`. Repeating `(64 * n + 32) * (n + 1)` times covers `B`, by `1 - η ≤ exp (-η)` and
     `2 < e`.
   - **Sampling (`exists_good_sample`):** Off `B`, a majority vote of `12 * (n + 1)` samples
     from `q` errs with probability at most `(8 / 9) ^ (6 * (n + 1)) < 2 ^ (-(n + 1))` (an exact
     exponential-moment computation over product weights); a union bound over the cube fixes one
     good sample.
   - **Approximate majority (`thrApprox`, `thr_symmDiff_subset`):** The threshold function
     "at least `t` of the first `i` samples" is computed by the recurrence
     `T(i + 1, t + 1) = T(i, t + 1) ∨ (T(i, t) ∧ s_i)`, whose approximate version stays
     legitimate and incurs two error sets per node.

2. **Exact models collapse (`exact_model_collapse`):** If every error set of a non-monotone
   model is empty, every Boolean function is legitimate.

3. **Monotone escape (`monotone_escape`):** In the monotone model of all upward-closed sets with
   exact operations `∩` and `∪`, every error set is empty, yet the negated literal `¬x_0` is at
   distance at least `1` from every legitimate set under the counting weight. Negated literals
   are exactly what the barrier needs: once they are legitimate, exactness forces completeness.

4. **Error blowup (`exists_heavy_error_set`):** For every non-monotone model, weight, and
   function, some single legitimate error set carries at least a `1 / (16 * n + 8)` fraction of
   the distributional distance.

5. **Bridge to monotone `CLIQUE` (`monotone_clique_superpoly_vs_nonmonotone_quadratic`):**
   Packages the superpolynomial monotone lower bound for `CLIQUE`
   (`PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_superpoly`) together with the
   quadratic covering ceiling for every non-monotone approximation model.
-/

open scoped symmDiff
open PNP.RazborovApproximationModelCore PNP.RazborovSymmetricAndArbitraryBarrier

namespace PNP.RazborovApproxBarrierVsMonotoneEscape

variable {n : ℕ}

/-! ## Linear-algebraic facts about weights -/

/-- Weights depend continuously on the weight function. -/
theorem continuous_wt (S : Finset (Point n)) : Continuous (fun w : Point n → ℝ => wt w S) :=
  continuous_finsetSum _ fun x _ => continuous_apply x

/-- Weights are linear in the weight function. -/
theorem wt_add_smul (a b : ℝ) (w w' : Point n → ℝ) (S : Finset (Point n)) :
    wt (a • w + b • w') S = a * wt w S + b * wt w' S := by
  unfold wt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-! ## The probability simplex -/

/-- The probability vectors on a finite type: nonnegative entries summing to `1`. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

/-- Point masses are probability vectors. -/
theorem single_mem_probSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ probSimplex ι := by
  refine ⟨fun j => ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- The probability simplex is convex. -/
theorem convex_probSimplex (ι : Type*) [Fintype ι] : Convex ℝ (probSimplex ι) := by
  intro q hq q' hq' a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hq.1 i)) (mul_nonneg hb (hq'.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hq.2, hq'.2]
    linarith

/-- The probability simplex is closed. -/
theorem isClosed_probSimplex (ι : Type*) [Fintype ι] : IsClosed (probSimplex ι) := by
  have : probSimplex ι = (⋂ i, {q : ι → ℝ | 0 ≤ q i}) ∩ {q | ∑ i, q i = 1} := by
    ext q
    simp [probSimplex, Set.mem_iInter]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- The probability simplex is compact. -/
theorem isCompact_probSimplex (ι : Type*) [Fintype ι] : IsCompact (probSimplex ι) := by
  refine (isCompact_univ_pi fun (_ : ι) => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_probSimplex ι) fun q hq => Set.mem_univ_pi.2 fun i => ⟨hq.1 i, ?_⟩
  calc q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
    _ = 1 := hq.2

/-! ## The minimax step -/

/-- The payoff of a mixture `q` of legitimate sets against a weight `w`: the expected weight of
the disagreement `f ∆ A` when `A` is drawn from `q`. -/
def payoff (𝓜 : ApproxModel n) (f : Finset (Point n)) (q : 𝓜.sets → ℝ) (w : Point n → ℝ) : ℝ :=
  ∑ A : 𝓜.sets, q A * wt w (f ∆ (A : Finset (Point n)))

/-- The probability under the mixture `q` that a drawn legitimate set disagrees with `f` at
`x`. -/
def errProfile (𝓜 : ApproxModel n) (f : Finset (Point n)) (q : 𝓜.sets → ℝ) (x : Point n) : ℝ :=
  ∑ A : 𝓜.sets, q A * (if x ∈ f ∆ (A : Finset (Point n)) then 1 else 0)

/-- The payoff is the `w`-average of the error profile. -/
theorem payoff_eq_sum_errProfile (𝓜 : ApproxModel n) (f : Finset (Point n)) (q : 𝓜.sets → ℝ)
    (w : Point n → ℝ) : payoff 𝓜 f q w = ∑ x, w x * errProfile 𝓜 f q x := by
  unfold payoff errProfile
  simp only [wt_eq_sum_ite, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> ring

/-- The error profile of a mixture is nonnegative. -/
theorem errProfile_nonneg (𝓜 : ApproxModel n) (f : Finset (Point n)) {q : 𝓜.sets → ℝ}
    (hq : q ∈ probSimplex 𝓜.sets) (x : Point n) : 0 ≤ errProfile 𝓜 f q x :=
  Finset.sum_nonneg fun A _ => mul_nonneg (hq.1 A) (by split_ifs <;> norm_num)

/-- The payoff is affine in the mixture. -/
theorem payoff_add_smul_left (𝓜 : ApproxModel n) (f : Finset (Point n)) (a b : ℝ)
    (q q' : 𝓜.sets → ℝ) (w : Point n → ℝ) :
    payoff 𝓜 f (a • q + b • q') w = a * payoff 𝓜 f q w + b * payoff 𝓜 f q' w := by
  unfold payoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The payoff is affine in the weight. -/
theorem payoff_add_smul_right (𝓜 : ApproxModel n) (f : Finset (Point n)) (q : 𝓜.sets → ℝ)
    (a b : ℝ) (w w' : Point n → ℝ) :
    payoff 𝓜 f q (a • w + b • w') = a * payoff 𝓜 f q w + b * payoff 𝓜 f q w' := by
  unfold payoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [wt_add_smul]
  ring

/-- The weights that are probability distributions and respect the error budget `η`. -/
def safeSet (𝓜 : ApproxModel n) (η : ℝ) : Set (Point n → ℝ) :=
  probSimplex (Point n) ∩ ⋂ p : 𝓜.sets × 𝓜.sets,
    ({w | wt w (meetErr 𝓜 p.1 p.2) ≤ η} ∩ {w | wt w (joinErr 𝓜 p.1 p.2) ≤ η})

/-- Membership in the safe set: a probability weight with error budget `η`. -/
theorem mem_safeSet {𝓜 : ApproxModel n} {η : ℝ} {w : Point n → ℝ} :
    w ∈ safeSet 𝓜 η ↔ w ∈ probSimplex (Point n) ∧ ErrBound 𝓜 w η := by
  simp only [safeSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall,
    Subtype.forall, ErrBound]

/-- The safe set is convex. -/
theorem convex_safeSet (𝓜 : ApproxModel n) (η : ℝ) : Convex ℝ (safeSet 𝓜 η) := by
  have hhalf : ∀ S : Finset (Point n), Convex ℝ {w : Point n → ℝ | wt w S ≤ η} := by
    intro S w hw w' hw' a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hw hw' ⊢
    rw [wt_add_smul]
    calc a * wt w S + b * wt w' S ≤ a * η + b * η := by
          gcongr
      _ = η := by rw [← add_mul, hab, one_mul]
  exact (convex_probSimplex (Point n)).inter
    (convex_iInter fun p => (hhalf _).inter (hhalf _))

/-- The safe set is closed. -/
theorem isClosed_safeSet (𝓜 : ApproxModel n) (η : ℝ) : IsClosed (safeSet 𝓜 η) :=
  (isClosed_probSimplex (Point n)).inter
    (isClosed_iInter fun _ => (isClosed_le (continuous_wt _) continuous_const).inter
      (isClosed_le (continuous_wt _) continuous_const))

/-- The safe set is compact. -/
theorem isCompact_safeSet (𝓜 : ApproxModel n) (η : ℝ) : IsCompact (safeSet 𝓜 η) :=
  (isCompact_probSimplex (Point n)).of_isClosed_subset (isClosed_safeSet 𝓜 η)
    Set.inter_subset_left

/-- `(16 * n + 8) * η = 1 / 4` for the budget `η = 1 / (64 * n + 32)`. -/
theorem budget_mul_eq : (16 * (n : ℝ) + 8) * (1 / (64 * n + 32)) = 1 / 4 := by
  have : (0 : ℝ) < 64 * n + 32 := by positivity
  field_simp
  ring

/-- **Minimax step.** If some probability weight respects the budget `η = 1 / (64 * n + 32)`,
then a single mixture `q` of legitimate sets has expected disagreement with `f` at most `1 / 4`
under every such weight. -/
theorem exists_mixed_strategy (𝓜 : ApproxModel n) (f : Finset (Point n))
    (hY : (safeSet 𝓜 (1 / (64 * n + 32))).Nonempty) :
    ∃ q ∈ probSimplex 𝓜.sets, ∀ w ∈ safeSet 𝓜 (1 / (64 * n + 32)), payoff 𝓜 f q w ≤ 1 / 4 := by
  set η : ℝ := 1 / (64 * n + 32)
  have hne : (probSimplex 𝓜.sets).Nonempty :=
    ⟨_, single_mem_probSimplex (⟨∅, 𝓜.empty_mem⟩ : 𝓜.sets)⟩
  have hcontL : ∀ w : Point n → ℝ, Continuous (fun q : 𝓜.sets → ℝ => payoff 𝓜 f q w) :=
    fun w => continuous_finsetSum _ fun A _ => (continuous_apply A).mul continuous_const
  have hcontR : ∀ q : 𝓜.sets → ℝ, Continuous (fun w : Point n → ℝ => payoff 𝓜 f q w) :=
    fun q => continuous_finsetSum _ fun A _ => continuous_const.mul (continuous_wt _)
  obtain ⟨a, ha, b, hb, hsaddle⟩ := Sion.exists_isSaddlePointOn
    (E := 𝓜.sets → ℝ) (F := Point n → ℝ) (X := probSimplex 𝓜.sets) (Y := safeSet 𝓜 η)
    (f := payoff 𝓜 f) (ne_X := hne) (cX := convex_probSimplex _)
    (kX := isCompact_probSimplex 𝓜.sets)
    (hfy := fun w _ => (hcontL w).lowerSemicontinuous.lowerSemicontinuousOn _)
    (hfy' := fun w _ => (ConvexOn.quasiconvexOn
      ⟨convex_probSimplex _, fun q _ q' _ s t _ _ _ =>
        le_of_eq (by simp only [payoff_add_smul_left, smul_eq_mul])⟩))
    (cY := convex_safeSet 𝓜 η) (ne_Y := hY) (kY := isCompact_safeSet 𝓜 η)
    (hfx := fun q _ => (hcontR q).upperSemicontinuous.upperSemicontinuousOn _)
    (hfx' := fun q _ => (ConcaveOn.quasiconcaveOn
      ⟨convex_safeSet 𝓜 η, fun w _ w' _ s t _ _ _ =>
        le_of_eq (by simp only [payoff_add_smul_right, smul_eq_mul])⟩))
  refine ⟨a, ha, fun w hw => ?_⟩
  obtain ⟨hbs, hbε⟩ := mem_safeSet.1 hb
  obtain ⟨A, hA, hAeq⟩ := exists_approxDist_eq 𝓜 b f
  have hsingle : payoff 𝓜 f (Pi.single (⟨A, hA⟩ : 𝓜.sets) 1) b = wt b (f ∆ A) := by
    unfold payoff
    rw [Finset.sum_eq_single (⟨A, hA⟩ : 𝓜.sets)]
    · simp
    · intro B _ hB
      simp [hB]
    · simp
  have hbar := razborov_1989_distributional_barrier 𝓜 hbs.1 hbε f
  calc payoff 𝓜 f a w ≤ payoff 𝓜 f (Pi.single (⟨A, hA⟩ : 𝓜.sets) 1) b :=
        hsaddle _ (single_mem_probSimplex _) w hw
    _ = approxDist 𝓜 b f := by rw [hsingle, hAeq]
    _ ≤ (16 * n + 8) * η := hbar
    _ = 1 / 4 := budget_mul_eq

/-! ## Uniform weights and the bad set -/

/-- The uniform probability weight on a finite set `R`. -/
noncomputable def unifOn (R : Finset (Point n)) : Point n → ℝ :=
  fun x => if x ∈ R then 1 / R.card else 0

/-- The weight of `S` under the uniform weight on `R` is `|S ∩ R| / |R|`. -/
theorem wt_unifOn (R S : Finset (Point n)) :
    wt (unifOn R) S = (S ∩ R).card / R.card := by
  unfold wt unifOn
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The uniform weight on a nonempty set is a probability weight. -/
theorem unifOn_mem_probSimplex {R : Finset (Point n)} (hR : R.Nonempty) :
    unifOn R ∈ probSimplex (Point n) := by
  refine ⟨fun x => by unfold unifOn; split_ifs <;> positivity, ?_⟩
  have h := wt_unifOn R Finset.univ
  unfold wt at h
  rw [h, Finset.univ_inter, div_self]
  exact_mod_cast hR.card_pos.ne'

/-- If no error set covers more than an `η` fraction of `R`, the uniform weight on `R` respects
the error budget `η`. -/
theorem unifOn_mem_safeSet (𝓜 : ApproxModel n) {η : ℝ} {R : Finset (Point n)}
    (hR : R.Nonempty)
    (hsmall : ∀ E, IsErrorSet 𝓜 E → ((E ∩ R).card : ℝ) ≤ η * R.card) :
    unifOn R ∈ safeSet 𝓜 η := by
  have hpos : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have key : ∀ E, IsErrorSet 𝓜 E → wt (unifOn R) E ≤ η := by
    intro E hE
    rw [wt_unifOn, div_le_iff₀ hpos]
    exact hsmall E hE
  refine mem_safeSet.2 ⟨unifOn_mem_probSimplex hR, fun A hA B hB => ⟨?_, ?_⟩⟩
  · exact key _ ⟨A, hA, B, hB, Or.inl rfl⟩
  · exact key _ ⟨A, hA, B, hB, Or.inr rfl⟩

/-- **Mixture and bad set.** There is a mixture `q` of legitimate sets and a set `B` of points
such that `q` errs with probability below `1 / 3` off `B`, while on every nonempty `R ⊆ B` some
legitimate error set covers more than a `1 / (64 * n + 32)` fraction of `R`. -/
theorem exists_mixture_and_bad_set (𝓜 : ApproxModel n) (f : Finset (Point n)) :
    ∃ q ∈ probSimplex 𝓜.sets, ∃ B : Finset (Point n),
      (∀ x, x ∉ B → errProfile 𝓜 f q x < 1 / 3) ∧
      ∀ R ⊆ B, R.Nonempty → ∃ E, IsErrorSet 𝓜 E ∧ 1 / (64 * n + 32) * (R.card : ℝ) < (E ∩ R).card := by
  set η : ℝ := 1 / (64 * n + 32)
  by_cases hY : (safeSet 𝓜 η).Nonempty
  · obtain ⟨q, hq, hpay⟩ := exists_mixed_strategy 𝓜 f hY
    refine ⟨q, hq, Finset.univ.filter (fun x => 1 / 3 ≤ errProfile 𝓜 f q x), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      exact hx
    · intro R hRB hR
      by_contra hcon
      push Not at hcon
      have hsafe := unifOn_mem_safeSet 𝓜 hR hcon
      have h1 := hpay _ hsafe
      rw [payoff_eq_sum_errProfile] at h1
      have hpos : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
      have h2 : ∑ x, unifOn R x * errProfile 𝓜 f q x = (∑ x ∈ R, errProfile 𝓜 f q x) / R.card := by
        unfold unifOn
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      have h3 : (R.card : ℝ) * (1 / 3) ≤ ∑ x ∈ R, errProfile 𝓜 f q x := by
        have := Finset.card_nsmul_le_sum R (errProfile 𝓜 f q) (1 / 3) (fun x hx => by
          have := hRB hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this)
        simpa [nsmul_eq_mul] using this
      rw [h2, div_le_iff₀ hpos] at h1
      linarith
  · refine ⟨Pi.single (⟨∅, 𝓜.empty_mem⟩ : 𝓜.sets) 1, single_mem_probSimplex _, Finset.univ,
      fun x hx => absurd (Finset.mem_univ x) hx, ?_⟩
    intro R _ hR
    by_contra hcon
    push Not at hcon
    exact hY ⟨_, unifOn_mem_safeSet 𝓜 hR hcon⟩

/-! ## Greedy covering -/

/-- **Greedy covering.** If on every nonempty `R ⊆ B` some admissible set covers more than an `η`
fraction of `R`, then for every `t` some `t` admissible sets leave at most `(1 - η) ^ t * |B|`
points of `B` uncovered. -/
theorem greedy_cover {P : Finset (Point n) → Prop} {B : Finset (Point n)} {η : ℝ}
    (hη1 : η ≤ 1)
    (h : ∀ R ⊆ B, R.Nonempty → ∃ E, P E ∧ η * (R.card : ℝ) < (E ∩ R).card) :
    ∀ t : ℕ, ∃ S : Finset (Finset (Point n)), S.card ≤ t ∧ (∀ E ∈ S, P E) ∧
      ((B \ S.sup id).card : ℝ) ≤ (1 - η) ^ t * B.card
  | 0 => ⟨∅, by simp, by simp, by simp⟩
  | t + 1 => by
    obtain ⟨S, hS, hP, hR⟩ := greedy_cover hη1 h t
    have h1η : 0 ≤ 1 - η := by linarith
    by_cases hne : (B \ S.sup id).Nonempty
    · obtain ⟨E, hE, hcov⟩ := h _ Finset.sdiff_subset hne
      refine ⟨insert E S, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS), ?_, ?_⟩
      · intro E' hE'
        rcases Finset.mem_insert.1 hE' with rfl | hE'
        · exact hE
        · exact hP E' hE'
      · have hset : B \ (insert E S).sup id = (B \ S.sup id) \ E := by
          ext x
          simp only [Finset.sup_insert, id, Finset.sup_eq_union, Finset.mem_sdiff, Finset.mem_union]
          tauto
        rw [hset]
        have hsplit := Finset.card_sdiff_add_card_inter (B \ S.sup id) E
        have hcomm : (B \ S.sup id) ∩ E = E ∩ (B \ S.sup id) := Finset.inter_comm _ _
        rw [hcomm] at hsplit
        have hsplit' : (((B \ S.sup id) \ E).card : ℝ) =
            ((B \ S.sup id).card : ℝ) - (E ∩ (B \ S.sup id)).card := by
          rw [← hsplit]
          push_cast
          ring
        rw [hsplit']
        have h3 : (1 - η) * ((B \ S.sup id).card : ℝ) ≤ (1 - η) * ((1 - η) ^ t * B.card) :=
          mul_le_mul_of_nonneg_left hR h1η
        have h4 : (1 - η) ^ (t + 1) * (B.card : ℝ) = (1 - η) * ((1 - η) ^ t * B.card) := by
          rw [pow_succ]; ring
        rw [h4]
        have h5 : ((B \ S.sup id).card : ℝ) - (E ∩ (B \ S.sup id)).card ≤
            (1 - η) * ((B \ S.sup id).card : ℝ) := by
          have h6 : (1 - η) * ((B \ S.sup id).card : ℝ) =
              ((B \ S.sup id).card : ℝ) - η * ((B \ S.sup id).card : ℝ) := by ring
          rw [h6]
          linarith
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨S, hS.trans (Nat.le_succ t), hP, ?_⟩
      rw [hne, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg h1η _) (Nat.cast_nonneg _)

/-- Greedy covering finishes once `(1 - η) ^ t * |B| < 1`. -/
theorem greedy_cover_complete {P : Finset (Point n) → Prop} {B : Finset (Point n)} {η : ℝ}
    (hη1 : η ≤ 1)
    (h : ∀ R ⊆ B, R.Nonempty → ∃ E, P E ∧ η * (R.card : ℝ) < (E ∩ R).card)
    {t : ℕ} (ht : (1 - η) ^ t * B.card < 1) :
    ∃ S : Finset (Finset (Point n)), S.card ≤ t ∧ (∀ E ∈ S, P E) ∧ B ⊆ S.sup id := by
  obtain ⟨S, hS, hP, hR⟩ := greedy_cover hη1 h t
  refine ⟨S, hS, hP, ?_⟩
  have hlt : ((B \ S.sup id).card : ℝ) < 1 := hR.trans_lt ht
  have h0 : (B \ S.sup id).card = 0 := by
    have : (B \ S.sup id).card < 1 := by exact_mod_cast hlt
    omega
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
  exact h0

/-- The cube has `2 ^ n` points. -/
theorem card_point : Fintype.card (Point n) = 2 ^ n := by
  simp

/-- `2 ^ n < exp (n + 1)`. -/
theorem two_pow_lt_exp : (2 : ℝ) ^ n < Real.exp (n + 1) := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  calc (2 : ℝ) ^ n < 2 ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)
    _ ≤ Real.exp 1 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h2.le _
    _ = Real.exp (n + 1) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf

/-- The greedy step count `(64 * n + 32) * (n + 1)` suffices for budget `1 / (64 * n + 32)`. -/
theorem greedy_count_suffices :
    (1 - 1 / (64 * (n : ℝ) + 32)) ^ ((64 * n + 32) * (n + 1)) * (2 : ℝ) ^ n < 1 := by
  set T : ℝ := 64 * (n : ℝ) + 32
  have hT : 0 < T := by positivity
  have hbase0 : 0 ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 := by
      rw [div_le_one hT]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  have hexp : (1 - 1 / T) ^ ((64 * n + 32) * (n + 1)) ≤ Real.exp (-(n + 1)) := by
    calc (1 - 1 / T) ^ ((64 * n + 32) * (n + 1))
        ≤ Real.exp (-(1 / T)) ^ ((64 * n + 32) * (n + 1)) :=
          pow_le_pow_left₀ hbase0 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (((64 * n + 32) * (n + 1) : ℕ) * (-(1 / T))) := by rw [Real.exp_nat_mul]
      _ = Real.exp (-(n + 1)) := by
          congr 1
          have hT0 : T ≠ 0 := hT.ne'
          calc (((64 * n + 32) * (n + 1) : ℕ) : ℝ) * (-(1 / T)) = -((T * (n + 1)) / T) := by
                simp only [T]; push_cast; ring
            _ = -(n + 1) := by rw [mul_div_cancel_left₀ _ hT0]
  have hpow : (0 : ℝ) ≤ 2 ^ n := by positivity
  calc (1 - 1 / T) ^ ((64 * n + 32) * (n + 1)) * (2 : ℝ) ^ n
      ≤ Real.exp (-(n + 1)) * 2 ^ n := mul_le_mul_of_nonneg_right hexp hpow
    _ < Real.exp (-(n + 1)) * Real.exp (n + 1) :=
        mul_lt_mul_of_pos_left two_pow_lt_exp (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

/-! ## Sampling a good majority -/

/-- The number of samples among `a` that disagree with `f` at `x`. -/
def errCount (f : Finset (Point n)) {m : ℕ} {ι : Finset (Finset (Point n))} (a : Fin m → ι)
    (x : Point n) : ℕ :=
  (Finset.univ.filter (fun j => x ∈ f ∆ ((a j : ι) : Finset (Point n)))).card

/-- Product weights of a probability vector sum to `1`. -/
theorem sum_prod_probSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℝ}
    (hq : q ∈ probSimplex ι) (m : ℕ) :
    ∑ a : Fin m → ι, ∏ j, q (a j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (A : ι) => q A)]
  simp [hq.2]

/-- **Exponential-moment bound.** If the mixture `q` errs at `x` with probability below `1 / 3`,
then `2 * k` independent samples contain at least `k` errors at `x` with probability at most
`(8 / 9) ^ k`. -/
theorem prob_many_errors_le (𝓜 : ApproxModel n) (f : Finset (Point n)) {q : 𝓜.sets → ℝ}
    (hq : q ∈ probSimplex 𝓜.sets) {x : Point n} (hx : errProfile 𝓜 f q x < 1 / 3) (k : ℕ) :
    ∑ a : Fin (2 * k) → 𝓜.sets, (∏ j, q (a j)) * (if k ≤ errCount f a x then (1 : ℝ) else 0) ≤
      (8 / 9) ^ k := by
  set c : 𝓜.sets → ℝ := fun A => if x ∈ f ∆ (A : Finset (Point n)) then 2 else 1
  have hprodc : ∀ a : Fin (2 * k) → 𝓜.sets, ∏ j, c (a j) = (2 : ℝ) ^ errCount f a x := by
    intro a
    simp only [c, errCount]
    rw [Finset.prod_ite]
    simp
  have hind : ∀ a : Fin (2 * k) → 𝓜.sets,
      (∏ j, q (a j)) * (if k ≤ errCount f a x then (1 : ℝ) else 0) ≤
        (∏ j, q (a j)) * (∏ j, c (a j)) / 2 ^ k := by
    intro a
    have hq0 : 0 ≤ ∏ j, q (a j) := Finset.prod_nonneg fun j _ => hq.1 _
    rw [hprodc, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hq0
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    · positivity
  have hsum : ∑ a : Fin (2 * k) → 𝓜.sets, (∏ j, q (a j)) * (∏ j, c (a j)) =
      (1 + errProfile 𝓜 f q x) ^ (2 * k) := by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * k)) (A : 𝓜.sets) => q A * c A)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcA : ∀ A : 𝓜.sets,
        q A * c A = q A + q A * (if x ∈ f ∆ (A : Finset (Point n)) then 1 else 0) := by
      intro A
      simp only [c]
      split_ifs <;> ring
    have hc : ∑ A : 𝓜.sets, q A * c A = 1 + errProfile 𝓜 f q x := by
      rw [Finset.sum_congr rfl (fun A _ => hcA A), Finset.sum_add_distrib, hq.2]
      rfl
    rw [hc]
  have hp0 := errProfile_nonneg 𝓜 f hq x
  calc ∑ a : Fin (2 * k) → 𝓜.sets, (∏ j, q (a j)) * (if k ≤ errCount f a x then (1 : ℝ) else 0)
      ≤ ∑ a : Fin (2 * k) → 𝓜.sets, (∏ j, q (a j)) * (∏ j, c (a j)) / 2 ^ k :=
        Finset.sum_le_sum fun a _ => hind a
    _ = (1 + errProfile 𝓜 f q x) ^ (2 * k) / 2 ^ k := by rw [← Finset.sum_div, hsum]
    _ ≤ (4 / 3) ^ (2 * k) / 2 ^ k := by
        gcongr
        linarith
    _ = (8 / 9) ^ k := by
        rw [pow_mul, ← div_pow]
        norm_num

/-- `(8 / 9) ^ (6 * (n + 1)) * 2 ^ n < 1`. -/
theorem sample_count_suffices : ((8 : ℝ) / 9) ^ (6 * (n + 1)) * 2 ^ n < 1 := by
  have h6 : ((8 : ℝ) / 9) ^ 6 < 1 / 2 := by norm_num
  have hlt : (((8 : ℝ) / 9) ^ 6) ^ (n + 1) < (1 / 2) ^ (n + 1) :=
    pow_lt_pow_left₀ h6 (by positivity) (Nat.succ_ne_zero n)
  rw [pow_mul]
  calc (((8 : ℝ) / 9) ^ 6) ^ (n + 1) * 2 ^ n < (1 / 2) ^ (n + 1) * 2 ^ n :=
        mul_lt_mul_of_pos_right hlt (by positivity)
    _ = 1 / 2 := by
        rw [pow_succ, div_pow, one_pow]
        field_simp
    _ < 1 := by norm_num

/-- **A good sample exists.** Some choice of `12 * (n + 1)` legitimate sets errs at fewer than
`6 * (n + 1)` of them at every point where the mixture errs with probability below `1 / 3`. -/
theorem exists_good_sample (𝓜 : ApproxModel n) (f : Finset (Point n)) {q : 𝓜.sets → ℝ}
    (hq : q ∈ probSimplex 𝓜.sets) (B : Finset (Point n))
    (hB : ∀ x, x ∉ B → errProfile 𝓜 f q x < 1 / 3) :
    ∃ a : Fin (2 * (6 * (n + 1))) → 𝓜.sets, ∀ x, x ∉ B → errCount f a x < 6 * (n + 1) := by
  set k := 6 * (n + 1)
  set bad : (Fin (2 * k) → 𝓜.sets) → ℝ := fun a =>
    ∑ x ∈ Finset.univ \ B, (if k ≤ errCount f a x then (1 : ℝ) else 0)
  have htotal : ∑ a : Fin (2 * k) → 𝓜.sets, (∏ j, q (a j)) * bad a < 1 := by
    simp only [bad, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ x ∈ Finset.univ \ B, ∑ a : Fin (2 * k) → 𝓜.sets,
          (∏ j, q (a j)) * (if k ≤ errCount f a x then (1 : ℝ) else 0)
        ≤ ∑ _x ∈ Finset.univ \ B, ((8 : ℝ) / 9) ^ k := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
          exact prob_many_errors_le 𝓜 f hq (hB x hxB) k
      _ = ((Finset.univ \ B).card : ℝ) * (8 / 9) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * (8 / 9) ^ k := by
          gcongr
          have : (Finset.univ \ B).card ≤ 2 ^ n := by
            calc (Finset.univ \ B).card ≤ (Finset.univ : Finset (Point n)).card :=
                  Finset.card_le_card Finset.sdiff_subset
              _ = 2 ^ n := by rw [Finset.card_univ, card_point]
          exact_mod_cast this
      _ < 1 := by rw [mul_comm]; exact sample_count_suffices
  by_contra hcon
  push Not at hcon
  have hge : ∀ a : Fin (2 * k) → 𝓜.sets, (∏ j, q (a j)) * 1 ≤ (∏ j, q (a j)) * bad a := by
    intro a
    obtain ⟨x, hxB, hxk⟩ := hcon a
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => hq.1 _)
    have hmem : x ∈ Finset.univ \ B := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩
    calc (1 : ℝ) = if k ≤ errCount f a x then (1 : ℝ) else 0 := by simp [hxk]
      _ ≤ bad a := Finset.single_le_sum (f := fun x => if k ≤ errCount f a x then (1 : ℝ) else 0)
          (fun y _ => by split_ifs <;> norm_num) hmem
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hge a
  simp only [mul_one] at this
  rw [sum_prod_probSimplex hq] at this
  linarith

/-! ## Approximate threshold circuits -/

/-- The approximate threshold recurrence: `thrApprox 𝓜 s i t` approximates "at least `t` of
`s 0, …, s (i - 1)`" using `T(i + 1, t + 1) = T(i, t + 1) ⊔ (T(i, t) ⊓ s i)`. -/
def thrApprox (𝓜 : ApproxModel n) (s : ℕ → Finset (Point n)) : ℕ → ℕ → Finset (Point n)
  | 0, 0 => Finset.univ
  | 0, _ + 1 => ∅
  | _ + 1, 0 => Finset.univ
  | i + 1, t + 1 => 𝓜.join (thrApprox 𝓜 s i (t + 1)) (𝓜.meet (thrApprox 𝓜 s i t) (s i))

/-- The exact threshold function: points lying in at least `t` of `s 0, …, s (i - 1)`. -/
def thrExact (s : ℕ → Finset (Point n)) (i t : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun x => t ≤ ((Finset.range i).filter (fun j => x ∈ s j)).card)

/-- The error set of the conjunction at node `(i + 1, t + 1)`. -/
def thrErr₁ (𝓜 : ApproxModel n) (s : ℕ → Finset (Point n)) (i t : ℕ) : Finset (Point n) :=
  meetErr 𝓜 (thrApprox 𝓜 s i t) (s i)

/-- The error set of the disjunction at node `(i + 1, t + 1)`. -/
def thrErr₂ (𝓜 : ApproxModel n) (s : ℕ → Finset (Point n)) (i t : ℕ) : Finset (Point n) :=
  joinErr 𝓜 (thrApprox 𝓜 s i (t + 1)) (𝓜.meet (thrApprox 𝓜 s i t) (s i))

/-- Approximate threshold values stay legitimate. -/
theorem thrApprox_mem (𝓜 : ApproxModel n) {s : ℕ → Finset (Point n)} (hs : ∀ j, s j ∈ 𝓜.sets) :
    ∀ i t, thrApprox 𝓜 s i t ∈ 𝓜.sets
  | 0, 0 => 𝓜.univ_mem
  | 0, _ + 1 => 𝓜.empty_mem
  | _ + 1, 0 => 𝓜.univ_mem
  | i + 1, t + 1 => 𝓜.join_mem _ (thrApprox_mem 𝓜 hs i (t + 1)) _
      (𝓜.meet_mem _ (thrApprox_mem 𝓜 hs i t) _ (hs i))

/-- Threshold `0` is always met. -/
theorem thrExact_zero (s : ℕ → Finset (Point n)) (i : ℕ) : thrExact s i 0 = Finset.univ := by
  ext x
  simp [thrExact]

/-- A positive threshold is never met by zero sets. -/
theorem thrExact_zero_succ (s : ℕ → Finset (Point n)) (t : ℕ) : thrExact s 0 (t + 1) = ∅ := by
  ext x
  simp [thrExact]

/-- The exact threshold recurrence. -/
theorem thrExact_succ_succ (s : ℕ → Finset (Point n)) (i t : ℕ) :
    thrExact s (i + 1) (t + 1) = thrExact s i (t + 1) ∪ (thrExact s i t ∩ s i) := by
  ext x
  simp only [thrExact, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_inter, Finset.range_add_one, Finset.filter_insert]
  have hnot : i ∉ (Finset.range i).filter (fun j => x ∈ s j) := by simp
  by_cases hx : x ∈ s i
  · simp only [hx, ↓reduceIte, Finset.card_insert_of_notMem hnot, and_true]
    omega
  · simp only [hx, ↓reduceIte, and_false, or_false]

/-- **Threshold error propagation.** Every point where the exact and approximate threshold
values differ lies in an error set at some earlier node. -/
theorem thr_symmDiff_subset (𝓜 : ApproxModel n) (s : ℕ → Finset (Point n)) :
    ∀ i t x, x ∈ thrExact s i t ∆ thrApprox 𝓜 s i t →
      ∃ i' < i, ∃ t' < t, x ∈ thrErr₁ 𝓜 s i' t' ∨ x ∈ thrErr₂ 𝓜 s i' t'
  | 0, 0, x, hx => by simp [thrExact_zero, thrApprox] at hx
  | 0, t + 1, x, hx => by simp [thrExact_zero_succ, thrApprox] at hx
  | i + 1, 0, x, hx => by simp [thrExact_zero, thrApprox] at hx
  | i + 1, t + 1, x, hx => by
    rw [thrExact_succ_succ] at hx
    simp only [thrApprox] at hx
    by_cases h1 : x ∈ thrExact s i (t + 1) ∆ thrApprox 𝓜 s i (t + 1)
    · obtain ⟨i', hi', t', ht', h⟩ := thr_symmDiff_subset 𝓜 s i (t + 1) x h1
      exact ⟨i', by omega, t', ht', h⟩
    by_cases h2 : x ∈ thrExact s i t ∆ thrApprox 𝓜 s i t
    · obtain ⟨i', hi', t', ht', h⟩ := thr_symmDiff_subset 𝓜 s i t x h2
      exact ⟨i', by omega, t', by omega, h⟩
    refine ⟨i, by omega, t, by omega, ?_⟩
    set E₁ := thrExact s i (t + 1)
    set E₂ := thrExact s i t
    set A₁ := thrApprox 𝓜 s i (t + 1)
    set A₂ := thrApprox 𝓜 s i t
    set M := 𝓜.meet A₂ (s i)
    rcases Finset.mem_union.1 (symmDiff_subset_union _ (A₁ ∪ M) _ hx) with h | h
    · rcases Finset.mem_union.1 (union_symmDiff_union_subset _ _ _ _ h) with h' | h'
      · exact absurd h' h1
      · rcases Finset.mem_union.1 (symmDiff_subset_union _ (A₂ ∩ s i) _ h') with h'' | h''
        · rcases Finset.mem_union.1 (inter_symmDiff_inter_subset _ _ _ _ h'') with h3 | h3
          · exact absurd h3 h2
          · simp at h3
        · exact Or.inl h''
    · exact Or.inr h

/-- The error sets of all nodes `(i' + 1, t' + 1)` with `i' < I` and `t' < T`. -/
def thrErrs (𝓜 : ApproxModel n) (s : ℕ → Finset (Point n)) (I T : ℕ) :
    Finset (Finset (Point n)) :=
  (Finset.range I ×ˢ Finset.range T).image (fun p => thrErr₁ 𝓜 s p.1 p.2) ∪
    (Finset.range I ×ˢ Finset.range T).image (fun p => thrErr₂ 𝓜 s p.1 p.2)

/-- The threshold circuit incurs at most two error sets per node. -/
theorem thrErrs_card_le (𝓜 : ApproxModel n) (s : ℕ → Finset (Point n)) (I T : ℕ) :
    (thrErrs 𝓜 s I T).card ≤ 2 * I * T := by
  unfold thrErrs
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (Finset.range I ×ˢ Finset.range T).card + (Finset.range I ×ˢ Finset.range T).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * I * T := by rw [Finset.card_product, Finset.card_range, Finset.card_range]; ring

/-- The threshold error sets are legitimate error sets. -/
theorem thrErrs_isErrorSet (𝓜 : ApproxModel n) {s : ℕ → Finset (Point n)}
    (hs : ∀ j, s j ∈ 𝓜.sets) (I T : ℕ) : ∀ E ∈ thrErrs 𝓜 s I T, IsErrorSet 𝓜 E := by
  intro E hE
  simp only [thrErrs, Finset.mem_union, Finset.mem_image] at hE
  rcases hE with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
  · exact ⟨_, thrApprox_mem 𝓜 hs p.1 p.2, _, hs p.1, Or.inl rfl⟩
  · exact ⟨_, thrApprox_mem 𝓜 hs p.1 (p.2 + 1), _,
      𝓜.meet_mem _ (thrApprox_mem 𝓜 hs p.1 p.2) _ (hs p.1), Or.inr rfl⟩

/-- The exact and approximate threshold values differ only inside the threshold error sets. -/
theorem thrExact_symmDiff_thrApprox_subset (𝓜 : ApproxModel n) (s : ℕ → Finset (Point n))
    (I T : ℕ) : thrExact s I T ∆ thrApprox 𝓜 s I T ⊆ (thrErrs 𝓜 s I T).sup id := by
  intro x hx
  obtain ⟨i', hi', t', ht', h⟩ := thr_symmDiff_subset 𝓜 s I T x hx
  rw [Finset.mem_sup]
  have hp : (i', t') ∈ Finset.range I ×ˢ Finset.range T := by simp [hi', ht']
  rcases h with h | h
  · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), h⟩
  · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), h⟩

/-! ## Majority of a good sample -/

/-- Read a sample of legitimate sets as a sequence, padded with `∅`. -/
def sampleSeq {m : ℕ} {ι : Finset (Finset (Point n))} (a : Fin m → ι) (j : ℕ) :
    Finset (Point n) :=
  if h : j < m then (a ⟨j, h⟩ : Finset (Point n)) else ∅

/-- Counting sample errors over `Fin m` or over `range m` agrees. -/
theorem errCount_eq_range (f : Finset (Point n)) {m : ℕ} {ι : Finset (Finset (Point n))}
    (a : Fin m → ι) (x : Point n) :
    errCount f a x = ((Finset.range m).filter (fun j => x ∈ f ∆ sampleSeq a j)).card := by
  unfold errCount
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if x ∈ f ∆ sampleSeq a j then 1 else 0) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sampleSeq, j.isLt]

/-- **Majority is correct off the bad set.** If fewer than `k` of `2 * k` samples err at `x`,
then the threshold "at least `k + 1` samples contain `x`" agrees with `f` at `x`. -/
theorem not_mem_symmDiff_thrExact (f : Finset (Point n)) {k : ℕ}
    {ι : Finset (Finset (Point n))} (a : Fin (2 * k) → ι) {x : Point n}
    (hx : errCount f a x < k) : x ∉ f ∆ thrExact (sampleSeq a) (2 * k) (k + 1) := by
  rw [errCount_eq_range] at hx
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 * k)) (fun j => x ∈ sampleSeq a j)
  rw [Finset.card_range] at hsplit
  simp only [Finset.mem_symmDiff, thrExact, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_and, not_le, not_not]
  by_cases hf : x ∈ f
  · have heq : (Finset.range (2 * k)).filter (fun j => x ∈ f ∆ sampleSeq a j) =
        (Finset.range (2 * k)).filter (fun j => x ∉ sampleSeq a j) := by
      refine Finset.filter_congr fun j _ => ?_
      simp [Finset.mem_symmDiff, hf]
    rw [heq] at hx
    refine ⟨fun _ => by omega, fun _ => hf⟩
  · have heq : (Finset.range (2 * k)).filter (fun j => x ∈ f ∆ sampleSeq a j) =
        (Finset.range (2 * k)).filter (fun j => x ∈ sampleSeq a j) := by
      refine Finset.filter_congr fun j _ => ?_
      simp [Finset.mem_symmDiff, hf]
    rw [heq] at hx
    refine ⟨fun h => absurd h hf, fun _ => by omega⟩

/-! ## The quadratic covering barrier -/

/-- The error-set count `(64 * n + 32) * (n + 1) + 2 * (12 * (n + 1)) * (6 * (n + 1) + 1)` is at
most `208 * (n + 1) ^ 2`. -/
theorem total_count_le :
    (64 * n + 32) * (n + 1) + 2 * (2 * (6 * (n + 1))) * (6 * (n + 1) + 1) ≤ 208 * (n + 1) ^ 2 := by
  nlinarith [Nat.zero_le n]

/-- **Assembly.** Given a family `S₁` of error sets covering the bad set `B` and a sample of
`2 * k` legitimate sets that errs at fewer than `k` of them at every point off `B`, the
approximate majority of the sample is within `|S₁| + 2 * (2 * k) * (k + 1)` error sets of `f`. -/
theorem intCoverable_of_good_sample (𝓜 : ApproxModel n) (f : Finset (Point n))
    {B : Finset (Point n)} {S₁ : Finset (Finset (Point n))} (hS₁E : ∀ E ∈ S₁, IsErrorSet 𝓜 E)
    (hBsub : B ⊆ S₁.sup id) {k : ℕ} (a : Fin (2 * k) → 𝓜.sets)
    (ha : ∀ x, x ∉ B → errCount f a x < k) :
    IntCoverable 𝓜 f (S₁.card + 2 * (2 * k) * (k + 1)) := by
  have hs : ∀ j, sampleSeq a j ∈ 𝓜.sets := by
    intro j
    unfold sampleSeq
    split_ifs
    · exact (a _).2
    · exact 𝓜.empty_mem
  refine ⟨thrApprox 𝓜 (sampleSeq a) (2 * k) (k + 1), thrApprox_mem 𝓜 hs _ _,
    S₁ ∪ thrErrs 𝓜 (sampleSeq a) (2 * k) (k + 1), ?_, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (thrErrs_card_le 𝓜 (sampleSeq a) _ _) _)
  · intro E hE
    rcases Finset.mem_union.1 hE with hE | hE
    · exact hS₁E E hE
    · exact thrErrs_isErrorSet 𝓜 hs _ _ E hE
  · intro x hx
    rw [Finset.sup_union]
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_left _ (hBsub hxB)
    · apply Finset.mem_union_right
      have hmaj := not_mem_symmDiff_thrExact f a (ha x hxB)
      apply thrExact_symmDiff_thrApprox_subset 𝓜 (sampleSeq a) (2 * k) (k + 1)
      rcases Finset.mem_union.1
          (symmDiff_subset_union f (thrExact (sampleSeq a) (2 * k) (k + 1)) _ hx) with h | h
      · exact absurd h hmaj
      · exact h

/-- **Razborov (1989), quadratic covering barrier.** For every non-monotone approximation model
`𝓜` (arbitrary `⊓` and `⊔`) and every Boolean function `f` on `n` variables, some legitimate set
disagrees with `f` only inside the union of at most `208 * (n + 1) ^ 2` legitimate error sets.
Hence `ρ(f, 𝓜) ≤ 208 * (n + 1) ^ 2`, and the covering form of the method of approximations can
never prove a circuit lower bound larger than `208 * (n + 1) ^ 2`. -/
theorem razborov_1989_method_of_approx_quadratic_barrier (𝓜 : ApproxModel n)
    (f : Finset (Point n)) : IntCoverable 𝓜 f (208 * (n + 1) ^ 2) := by
  obtain ⟨q, hq, B, hBgood, hBcov⟩ := exists_mixture_and_bad_set 𝓜 f
  -- Cover the bad set greedily.
  have hη1 : 1 / (64 * (n : ℝ) + 32) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hBcard : (1 - 1 / (64 * (n : ℝ) + 32)) ^ ((64 * n + 32) * (n + 1)) * B.card < 1 := by
    have hB : (B.card : ℝ) ≤ 2 ^ n := by
      have : B.card ≤ 2 ^ n := by
        calc B.card ≤ (Finset.univ : Finset (Point n)).card := Finset.card_le_univ B
          _ = 2 ^ n := by rw [Finset.card_univ, card_point]
      exact_mod_cast this
    have hbase : 0 ≤ (1 - 1 / (64 * (n : ℝ) + 32)) ^ ((64 * n + 32) * (n + 1)) :=
      pow_nonneg (by linarith) _
    calc _ ≤ (1 - 1 / (64 * (n : ℝ) + 32)) ^ ((64 * n + 32) * (n + 1)) * 2 ^ n :=
          mul_le_mul_of_nonneg_left hB hbase
      _ < 1 := greedy_count_suffices
  obtain ⟨S₁, hS₁, hS₁E, hBsub⟩ := greedy_cover_complete hη1 hBcov hBcard
  -- Sample a good majority off the bad set, then assemble.
  obtain ⟨a, ha⟩ := exists_good_sample 𝓜 f hq B hBgood
  refine (intCoverable_of_good_sample 𝓜 f hS₁E hBsub a ha).mono ?_
  calc S₁.card + 2 * (2 * (6 * (n + 1))) * (6 * (n + 1) + 1)
      ≤ (64 * n + 32) * (n + 1) + 2 * (2 * (6 * (n + 1))) * (6 * (n + 1) + 1) :=
        Nat.add_le_add_right hS₁ _
    _ ≤ 208 * (n + 1) ^ 2 := total_count_le

/-! ## Exactness, error blowup, and the monotone escape -/

/-- **Exact non-monotone models are complete.** If every legitimate error set is empty (the
approximate operations agree with `∩` and `∪` on legitimate sets), then every Boolean function
is legitimate. -/
theorem exact_model_collapse (𝓜 : ApproxModel n)
    (hexact : ∀ E, IsErrorSet 𝓜 E → E = ∅) (f : Finset (Point n)) : f ∈ 𝓜.sets := by
  obtain ⟨A, hA, S, _, hE, hcov⟩ := razborov_1989_method_of_approx_quadratic_barrier 𝓜 f
  have hS : S.sup id = ∅ := by
    rw [← Finset.subset_empty]
    exact Finset.sup_le fun E hES => (hexact E (hE E hES)).le
  rw [hS, Finset.subset_empty] at hcov
  have hfA : f = A := by
    rw [← symmDiff_eq_bot]
    exact hcov
  exact hfA ▸ hA

/-- **Error blowup.** For every non-monotone model, nonnegative weight, and function, some single
legitimate error set carries at least a `1 / (16 * n + 8)` fraction of the distributional
distance. -/
theorem exists_heavy_error_set (𝓜 : ApproxModel n) {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (f : Finset (Point n)) :
    ∃ E, IsErrorSet 𝓜 E ∧ approxDist 𝓜 w f ≤ (16 * n + 8) * wt w E := by
  set P := 𝓜.sets ×ˢ 𝓜.sets
  have hP : P.Nonempty := ⟨(∅, ∅), Finset.mem_product.2 ⟨𝓜.empty_mem, 𝓜.empty_mem⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image P
    (fun p => max (wt w (meetErr 𝓜 p.1 p.2)) (wt w (joinErr 𝓜 p.1 p.2))) hP
  rw [Finset.mem_product] at hp
  have hε : ErrBound 𝓜 w (max (wt w (meetErr 𝓜 p.1 p.2)) (wt w (joinErr 𝓜 p.1 p.2))) := by
    intro A hA B hB
    have := hmax (A, B) (Finset.mem_product.2 ⟨hA, hB⟩)
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  have hbar := razborov_1989_distributional_barrier 𝓜 hw hε f
  rcases le_total (wt w (meetErr 𝓜 p.1 p.2)) (wt w (joinErr 𝓜 p.1 p.2)) with h | h
  · refine ⟨_, ⟨p.1, hp.1, p.2, hp.2, Or.inr rfl⟩, ?_⟩
    rwa [max_eq_right h] at hbar
  · refine ⟨_, ⟨p.1, hp.1, p.2, hp.2, Or.inl rfl⟩, ?_⟩
    rwa [max_eq_left h] at hbar

/-- A monotone approximation model: as `ApproxModel`, but only the positive literals are
required to be legitimate. -/
structure MonoApproxModel (n : ℕ) where
  -- The finite family of legitimate sets.
  sets : Finset (Finset (Point n))
  -- The approximate conjunction.
  meet : Finset (Point n) → Finset (Point n) → Finset (Point n)
  -- The approximate disjunction.
  join : Finset (Point n) → Finset (Point n) → Finset (Point n)
  -- The empty set is legitimate.
  empty_mem : ∅ ∈ sets
  -- The full cube is legitimate.
  univ_mem : Finset.univ ∈ sets
  -- Every positive literal is legitimate.
  poslit_mem : ∀ i : Fin n, «lit» i true ∈ sets
  -- Legitimate sets are closed under the approximate conjunction.
  meet_mem : ∀ A ∈ sets, ∀ B ∈ sets, meet A B ∈ sets
  -- Legitimate sets are closed under the approximate disjunction.
  join_mem : ∀ A ∈ sets, ∀ B ∈ sets, join A B ∈ sets

/-- A set of points is upward closed in the coordinatewise order. -/
def IsUpSet (A : Finset (Point n)) : Prop := ∀ x ∈ A, ∀ y : Point n, x ≤ y → y ∈ A

open Classical in
/-- The exact monotone model: all upward-closed sets, with exact `∩` and `∪`. -/
noncomputable def upModel (n : ℕ) : MonoApproxModel n where
  sets := Finset.univ.filter IsUpSet
  meet := (· ∩ ·)
  join := (· ∪ ·)
  empty_mem := by simp [IsUpSet]
  univ_mem := by simp [IsUpSet]
  poslit_mem i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpSet, mem_lit]
    intro x hx y hxy
    have := hxy i
    rw [hx] at this
    exact top_le_iff.1 this
  meet_mem A hA B hB := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpSet] at hA hB ⊢
    intro x hx y hxy
    rw [Finset.mem_inter] at hx ⊢
    exact ⟨hA x hx.1 y hxy, hB x hx.2 y hxy⟩
  join_mem A hA B hB := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpSet] at hA hB ⊢
    intro x hx y hxy
    rw [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hA x hx y hxy)
    · exact Or.inr (hB x hx y hxy)

/-- Every legitimate set of the exact monotone model is upward closed. -/
theorem isUpSet_of_mem_upModel {A : Finset (Point n)} (hA : A ∈ (upModel n).sets) : IsUpSet A := by
  classical
  simpa [upModel] using hA

/-- **Monotone escape.** In the exact monotone model every error set is empty, yet for `n ≥ 1`
the negated literal `¬x_0` disagrees with every legitimate set on at least one point; under the
counting weight its distance from the model is at least `1` while every error budget is `0`. By
contrast, `exact_model_collapse` shows that a non-monotone model with empty error sets contains
every function. -/
theorem monotone_escape (hn : 0 < n) :
    (∀ A ∈ (upModel n).sets, ∀ B ∈ (upModel n).sets,
      (A ∩ B) ∆ (upModel n).meet A B = ∅ ∧ (A ∪ B) ∆ (upModel n).join A B = ∅) ∧
    ∀ A ∈ (upModel n).sets, 1 ≤ («lit» (⟨0, hn⟩ : Fin n) false ∆ A).card := by
  refine ⟨fun A _ B _ => ⟨by simp [upModel], by simp [upModel]⟩, fun A hA => ?_⟩
  have hup := isUpSet_of_mem_upModel hA
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  set i : Fin n := ⟨0, hn⟩
  set z₀ : Point n := fun _ => false
  set z₁ : Point n := Function.update z₀ i true
  have hz : z₀ ≤ z₁ := by
    intro j
    simp [z₀]
  by_cases h₀ : z₀ ∈ A
  · refine ⟨z₁, ?_⟩
    have h₁ : z₁ ∈ A := hup z₀ h₀ z₁ hz
    simp [Finset.mem_symmDiff, h₁, z₁, i]
  · refine ⟨z₀, ?_⟩
    simp [Finset.mem_symmDiff, h₀, z₀]

/-! ## Bridge to the monotone `CLIQUE` lower bound -/

/-- **Monotone superpolynomial versus non-monotone quadratic.** The Razborov–Alon–Boppana method
of approximations proves superpolynomial lower bounds for monotone circuits separating cliques
from colorings, while in the non-monotone setting every Boolean function on `n` variables is
within `208 * (n + 1) ^ 2` error sets of every approximation model. -/
theorem monotone_clique_superpoly_vs_nonmonotone_quadratic :
    (∀ A d : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ k : ℕ, k ≤ m ∧
      ∀ C : PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit (m * m),
        PNP.MonotoneKWAndRazborovBarrier.SeparatesCliqueColoring m k C → A * m ^ d < C.size) ∧
    (∀ (n : ℕ) (𝓜 : ApproxModel n) (f : Finset (Point n)),
      IntCoverable 𝓜 f (208 * (n + 1) ^ 2)) :=
  ⟨PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_superpoly,
    fun _ 𝓜 f => razborov_1989_method_of_approx_quadratic_barrier 𝓜 f⟩

end PNP.RazborovApproxBarrierVsMonotoneEscape
