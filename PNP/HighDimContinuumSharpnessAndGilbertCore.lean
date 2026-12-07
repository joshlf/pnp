/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Dimensional Continuum Sharpness (`DCRT '20`) & Asymptotics (`Penrose '96`)

This module formalizes three high-dimensional and sharp-phase-transition pillars of Poisson–Boolean
continuum percolation on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`):

1. **Deterministic & Randomized OSSS Inequality (`Section 1`):**
   - Formalizes non-redundant Boolean decision trees `DTree m` on `(Fin m → Bool)` under product
     Bernoulli weights `bernWeight p x`.
   - Proves exact resampling invariance `revealAt_expectation_cond` for the revealed/resampled
     coupling `(X, Y) ↦ revealAt T X Y` and the recursive hybrid error bound `osss_error_cond`.
   - Deduces both the deterministic OSSS inequality `osss_covariance_le`
     (`|Cov_p(f, g)| ≤ ∑ i, δ_i(T) * p_i (1 - p_i) * Inf_i(g)` and `osss_variance_le`) and its
     convex-combination randomized extension `osss_randomized_covariance_le`.

2. **`DCRT (2020)` Continuum Sharpness Throughout `0 < λ < λ_c` (`doi:10.5802/ahl.43`,
   `Section 2`):**
   - Proves the `5d - 3` moment-tail decay lemma `dcrt20_moment_tail_decay` and compatibility
     `5d - 3 ≥ 2d ≥ d` with Hall (`1985`) and Gouéré (`2008`) for `d ≥ 1`.
   - Formalizes the harmonic-average OSSS differential inequality analysis `harmAvg` via
     `dcrt20_log_sum_telescope` (`∑_{k=1}^n θ_k / S_k ≥ log S_{n+1}`), proving both subcritical
     exponential decay throughout `0 < λ < λ_c` (finite susceptibility `λ_T = λ_c`) and the
     supercritical mean-field linear bound `c_0 (1 - θ_1(λ)) (λ - λ_c) ≤ θ(λ)`
     (`dcrt20_sharpness_dichotomy`, `dcrt20_unbounded_moment_sharpness`).

3. **`Penrose (1996)` High-Dimensional Asymptotic `λ_c(d) v_d → 1` (`doi:10.1214/aoap/1034968142`,
   `Section 3`):**
   - Proves via the Euclidean parallelogram identity that `closedBall 0 1 ∩ closedBall x 1` is
     contained in `closedBall ((1/2) • x) (√(1 - ‖x‖^2 / 4))`, hence has volume at most
     `(√(1 - ‖x‖^2 / 4))^d * v_d` (`penrose96_ball_overlap_volume_le`).
   - Proves exponential vanishing of both short-step mass `(δ / 2)^d → 0` and ball-overlap fraction
     `(√(1 - δ^2 / 4))^d → 0`, yielding `λ_c(d) v_d → 1` (`penrose96_high_dim_lambda_c_vd_tendsto_one`).
   - Contrasts Penrose's `1 + o_d(1)` scaling against explicit constant slack bounds (`> 5428×` at
     `d = 2` and exponential `3 * (16 √d)^d → ∞` blowup of `3 (8(d + 1))^d v_d` as `d → ∞`,
     `penrose96_vs_formal_papers_slack_gap`).

## References

- R. O'Donnell, M. Saks, O. Schramm, and R. A. Servedio, *Every decision tree has an influential
  variable*, FOCS 2005 (`doi:10.1109/SFCS.2005.34`).
- H. Duminil-Copin, A. Raoufi, and V. Tassion, *Subcritical phase of `d`-dimensional
  Poisson-Boolean percolation and its vacant set*, Ann. Henri Lebesgue 3:677–700, 2020,
  `doi:10.5802/ahl.43`.
- M. D. Penrose, *Continuum percolation and Euclidean minimal spanning trees in high dimensions*,
  Ann. Appl. Probab. 6(2):528–544, 1996, `doi:10.1214/aoap/1034968142`.
-/

set_option autoImplicit false

namespace PNP.HighDimContinuumSharpnessAndGilbertCore

open scoped BigOperators ENNReal Classical
open MeasureTheory Metric Set Filter Real

/-! ## Section 1: Deterministic & Randomized OSSS Inequality on Product Bernoulli Cubes -/

noncomputable section

/-- Binary decision trees over `Fin m` coordinates: leaves terminate without querying, while
internal nodes branch on coordinate `coord : Fin m` into `lo` (`false`) and `hi` (`true`). -/
inductive DTree (m : ℕ) : Type
  | leaf : DTree m
  | node (coord : Fin m) (lo hi : DTree m) : DTree m
  deriving DecidableEq

/-- Non-redundancy invariant `NonRedundant S T`: every variable queried on any path of `T` lies
outside `S` and is never queried twice along the same root-to-leaf path. -/
inductive NonRedundant {m : ℕ} : Finset (Fin m) → DTree m → Prop
  | leaf (S : Finset (Fin m)) : NonRedundant S DTree.leaf
  | node {S : Finset (Fin m)} {i : Fin m} {lo hi : DTree m} (hiS : i ∉ S)
      (hlo : NonRedundant (insert i S) lo) (hhi : NonRedundant (insert i S) hi) :
      NonRedundant S (DTree.node i lo hi)

/-- Set of coordinates queried by decision tree `T` on input `x : Fin m → Bool`. -/
def revealSet {m : ℕ} : DTree m → (Fin m → Bool) → Finset (Fin m)
  | DTree.leaf, _ => ∅
  | DTree.node i lo hi, x => insert i (if x i then revealSet hi x else revealSet lo x)

/-- Coupled configuration agreeing with `x` on `revealSet T x` and with `y` elsewhere. -/
def revealAt {m : ℕ} (T : DTree m) (x y : Fin m → Bool) : Fin m → Bool :=
  fun j => if j ∈ revealSet T x then x j else y j

/-- Under `NonRedundant S T`, no variable in `S` ever enters `revealSet T x`. -/
theorem revealSet_disjoint {m : ℕ} {S : Finset (Fin m)} {T : DTree m}
    (hT : NonRedundant S T) (x : Fin m → Bool) :
    ∀ j ∈ S, j ∉ revealSet T x := by
  induction hT with
  | leaf _ => intro j _ hj; simp [revealSet] at hj
  | @node _ i _ _ hiS _ _ ihlo ihhi =>
    intro j hjS hjr
    simp only [revealSet, Finset.mem_insert] at hjr
    rcases hjr with rfl | hjr
    · exact hiS hjS
    · split at hjr
      · exact ihhi j (Finset.mem_insert_of_mem hjS) hjr
      · exact ihlo j (Finset.mem_insert_of_mem hjS) hjr

/-- A tree `T` determines `f : (Fin m → Bool) → ℝ` iff `f` depends only on revealed variables. -/
def TreeComputes {m : ℕ} (T : DTree m) (f : (Fin m → Bool) → ℝ) : Prop :=
  ∀ x y : Fin m → Bool, f (revealAt T x y) = f x

/-- Product Bernoulli probability weight `∏ i, if x i then p i else 1 - p i` on `Fin m → Bool`. -/
def bernWeight {m : ℕ} (p : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if x i then p i else 1 - p i

/-- Restricted product weight over `Finset.univ \ S` for conditioning on coordinates in `S`. -/
def bernWeightOff {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ Finset.univ \ S, if x i then p i else 1 - p i

/-- Conditional weighted sum over configurations matching `u` on `S`. -/
def condSum {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (u : Fin m → Bool)
    (F : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, if ∀ j ∈ S, x j = u j then bernWeightOff p S x * F x else 0

/-- Expectation on `(Fin m → Bool)` under product Bernoulli weights `p`. -/
def expVal {m : ℕ} (p : Fin m → ℝ) (F : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, bernWeight p x * F x

/-- Discrete coordinate influence `Inf_i(g) = ∑ z, bernWeight p z * |g(z[i:=true]) - g(z[i:=false])|`
measuring pivotality / L¹ jump of `g` across coordinate `i`. -/
def coordInf {m : ℕ} (p : Fin m → ℝ) (g : (Fin m → Bool) → ℝ) (i : Fin m) : ℝ :=
  ∑ z : Fin m → Bool, bernWeight p z *
    |g (Function.update z i true) - g (Function.update z i false)|

/-- Revealment probability `δ_i(T) = P_p(i ∈ revealSet T X)`. -/
def revealProb {m : ℕ} (p : Fin m → ℝ) (T : DTree m) (i : Fin m) : ℝ :=
  expVal p (fun x => if i ∈ revealSet T x then 1 else 0)

/-- Conditional revealment probability given agreement with `u` on `S`. -/
def revealProbCond {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (u : Fin m → Bool)
    (T : DTree m) (i : Fin m) : ℝ :=
  condSum p S u (fun x => if i ∈ revealSet T x then 1 else 0)

/-- `bernWeight` coincides with `bernWeightOff p ∅`. -/
theorem bernWeightOff_empty {m : ℕ} (p : Fin m → ℝ) (x : Fin m → Bool) :
    bernWeightOff p ∅ x = bernWeight p x := by
  simp [bernWeightOff, bernWeight]

/-- `condSum p ∅ u F` equals the unconditional expectation `expVal p F`. -/
theorem condSum_empty {m : ℕ} (p : Fin m → ℝ) (u : Fin m → Bool) (F : (Fin m → Bool) → ℝ) :
    condSum p ∅ u F = expVal p F := by
  simp [condSum, expVal, bernWeightOff_empty]

/-- Nonnegativity of `bernWeight` and `bernWeightOff` when `∀ i, 0 ≤ p i ∧ p i ≤ 1`. -/
theorem bernWeightOff_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (S : Finset (Fin m)) (x : Fin m → Bool) : 0 ≤ bernWeightOff p S x := by
  refine Finset.prod_nonneg fun i _ => ?_
  by_cases hxi : x i
  · simp [hxi]; exact (hp i).1
  · simp [hxi]; linarith [(hp i).2]

/-- Nonnegativity of `bernWeight` when `∀ i, 0 ≤ p i ∧ p i ≤ 1`. -/
theorem bernWeight_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (x : Fin m → Bool) : 0 ≤ bernWeight p x := by
  rw [← bernWeightOff_empty]
  exact bernWeightOff_nonneg hp ∅ x

/-- Single-coordinate conditioning split for `condSum` along `i ∉ S`. -/
theorem condSum_split {m : ℕ} (p : Fin m → ℝ) {S : Finset (Fin m)} {i : Fin m} (hiS : i ∉ S)
    (u : Fin m → Bool) (F : (Fin m → Bool) → ℝ) :
    condSum p S u F =
      (1 - p i) * condSum p (insert i S) (Function.update u i false) F +
      p i * condSum p (insert i S) (Function.update u i true) F := by
  have hsdiff : Finset.univ \ S = insert i (Finset.univ \ insert i S) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; exact iff_of_true hiS (Or.inl rfl)
    · constructor
      · intro hjS; exact Or.inr fun h => h.elim hji hjS
      · rintro (rfl | h)
        · exact absurd rfl hji
        · exact fun hjS => h (Or.inr hjS)
  have hnot : i ∉ Finset.univ \ insert i S := by simp
  have hprod : ∀ x : Fin m → Bool,
      bernWeightOff p S x = (if x i then p i else 1 - p i) * bernWeightOff p (insert i S) x := by
    intro x
    unfold bernWeightOff
    rw [hsdiff, Finset.prod_insert hnot]
  have hpt : ∀ x : Fin m → Bool,
      (if ∀ j ∈ S, x j = u j then bernWeightOff p S x * F x else 0) =
      (1 - p i) * (if ∀ j ∈ insert i S, x j = Function.update u i false j then
        bernWeightOff p (insert i S) x * F x else 0) +
      p i * (if ∀ j ∈ insert i S, x j = Function.update u i true j then
        bernWeightOff p (insert i S) x * F x else 0) := by
    intro x
    have hfalse : (∀ j ∈ insert i S, x j = Function.update u i false j) ↔
        (x i = false ∧ ∀ j ∈ S, x j = u j) := by
      simp only [Finset.mem_insert, forall_eq_or_imp, Function.update_self]
      refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
      have hji : j ≠ i := fun h => hiS (h ▸ hj)
      rw [Function.update_of_ne hji]
    have htrue : (∀ j ∈ insert i S, x j = Function.update u i true j) ↔
        (x i = true ∧ ∀ j ∈ S, x j = u j) := by
      simp only [Finset.mem_insert, forall_eq_or_imp, Function.update_self]
      refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
      have hji : j ≠ i := fun h => hiS (h ▸ hj)
      rw [Function.update_of_ne hji]
    rw [hprod x]
    by_cases hS : ∀ j ∈ S, x j = u j
    · by_cases hxi : x i
      · have hf : ¬ ∀ j ∈ insert i S, x j = Function.update u i false j := fun h =>
          Bool.false_ne_true ((hfalse.mp h).1.symm.trans hxi)
        have ht : ∀ j ∈ insert i S, x j = Function.update u i true j := htrue.mpr ⟨hxi, hS⟩
        split_ifs
        all_goals first | contradiction | ring
      · have hxi_f : x i = false := Bool.eq_false_iff.mpr hxi
        have hf : ∀ j ∈ insert i S, x j = Function.update u i false j := hfalse.mpr ⟨hxi_f, hS⟩
        have ht : ¬ ∀ j ∈ insert i S, x j = Function.update u i true j := fun h =>
          hxi (htrue.mp h).1
        split_ifs
        all_goals first | contradiction | ring
    · have hf : ¬ ∀ j ∈ insert i S, x j = Function.update u i false j := fun h => hS (hfalse.mp h).2
      have ht : ¬ ∀ j ∈ insert i S, x j = Function.update u i true j := fun h => hS (htrue.mp h).2
      split_ifs
      all_goals first | contradiction | ring
  unfold condSum
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For `condSum p S u (fun _ => c)`: integrating a constant over unrevealed coordinates
always equals `c`. -/
theorem condSum_const {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (u : Fin m → Bool) (c : ℝ) :
    condSum p S u (fun _ => c) = c := by
  have hcard : ∀ k : ℕ, ∀ (S : Finset (Fin m)), (Finset.univ \ S).card = k →
      ∀ u : Fin m → Bool, condSum p S u (fun _ => c) = c := by
    intro k
    induction k with
    | zero =>
      intro S hS u
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hS
      have hSuniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j => hS (Finset.mem_univ j)
      have heq : ∀ x : Fin m → Bool,
          (if ∀ j ∈ S, x j = u j then bernWeightOff p S x * c else 0) =
          if x = u then c else 0 := fun x => by
        have hxu : (∀ j ∈ S, x j = u j) ↔ x = u := by
          rw [hSuniv]
          exact ⟨fun h => funext fun j => h j (Finset.mem_univ j), fun h j _ => congrFun h j⟩
        have hbo : bernWeightOff p S x = 1 := by
          rw [bernWeightOff, hSuniv, Finset.sdiff_self, Finset.prod_empty]
        by_cases h : x = u
        · have hxS : ∀ j ∈ S, x j = u j := hxu.mpr h
          split_ifs
          rw [hbo, one_mul]
        · have hn : ¬ ∀ j ∈ S, x j = u j := fun hs => h (hxu.mp hs)
          split_ifs
          rfl
      unfold condSum
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    | succ k ih =>
      intro S hk u
      have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i, hi⟩
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hcard_ins : (Finset.univ \ insert i S).card = k := by
        have hsub : Finset.univ \ insert i S = (Finset.univ \ S).erase i := by
          ext j; simp [Finset.mem_sdiff, Finset.mem_erase]
        rw [hsub, Finset.card_erase_of_mem hi, hk]
        omega
      rw [condSum_split p hiS u (fun _ => c),
        ih (insert i S) hcard_ins (Function.update u i false),
        ih (insert i S) hcard_ins (Function.update u i true)]
      ring
  exact hcard (Finset.univ \ S).card S rfl u

/-- Normalization of product Bernoulli weights: `expVal p (fun _ => 1) = 1`. -/
theorem expVal_one {m : ℕ} (p : Fin m → ℝ) : expVal p (fun _ => 1) = 1 := by
  rw [← condSum_empty p (fun _ => false), condSum_const]

/-- Linearity and rescaled-function evaluation of `revealAt T x y` under `condSum`:
for any non-redundant tree `NonRedundant S T` and arbitrary `h : (Fin m → Bool) → ℝ`,
`condSum p S u (fun x => ∑ y, bernWeight p y * h (revealAt T x y)) = expVal p h`. -/
theorem revealAt_expectation_cond {m : ℕ} (p : Fin m → ℝ) :
    ∀ {S : Finset (Fin m)} {T : DTree m}, NonRedundant S T →
      ∀ (u : Fin m → Bool) (h : (Fin m → Bool) → ℝ),
        condSum p S u (fun x => ∑ y : Fin m → Bool, bernWeight p y * h (revealAt T x y)) =
          expVal p h := by
  intro S T hT
  induction hT with
  | leaf S =>
    intro u h
    have hconst : ∀ x : Fin m → Bool,
        (∑ y : Fin m → Bool, bernWeight p y * h (revealAt DTree.leaf x y)) = expVal p h := by
      intro x
      unfold expVal
      refine Finset.sum_congr rfl fun y _ => ?_
      have hrv : revealAt DTree.leaf x y = y := by
        ext j; simp [revealAt, revealSet]
      rw [hrv]
    simp_rw [hconst]
    exact condSum_const p S u (expVal p h)
  | @node S i lo hi hiS hlo hhi ihlo ihhi =>
    intro u h
    rw [condSum_split p hiS u]
    have hfalse :
        condSum p (insert i S) (Function.update u i false)
          (fun x => ∑ y : Fin m → Bool, bernWeight p y * h (revealAt (DTree.node i lo hi) x y)) =
        expVal p (fun z => h (Function.update z i false)) := by
      have heq_f : ∀ x : Fin m → Bool,
          (if ∀ j ∈ insert i S, x j = Function.update u i false j then
            bernWeightOff p (insert i S) x *
              ∑ y : Fin m → Bool, bernWeight p y * h (revealAt (DTree.node i lo hi) x y)
          else 0) =
          (if ∀ j ∈ insert i S, x j = Function.update u i false j then
            bernWeightOff p (insert i S) x *
              ∑ y : Fin m → Bool, bernWeight p y * h (Function.update (revealAt lo x y) i false)
          else 0) := by
        intro x
        by_cases hx : ∀ j ∈ insert i S, x j = Function.update u i false j
        · have hxi : x i = false := by
            have := hx i (Finset.mem_insert_self i S)
            simpa using this
          have hsum_eq :
              (∑ y : Fin m → Bool, bernWeight p y * h (revealAt (DTree.node i lo hi) x y)) =
                ∑ y : Fin m → Bool, bernWeight p y * h (Function.update (revealAt lo x y) i false) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 2
            ext j
            by_cases hji : j = i
            · subst hji; simp [revealAt, revealSet, hxi]
            · simp [revealAt, revealSet, hxi, hji]
          split_ifs; rw [hsum_eq]
        · split_ifs; rfl
      unfold condSum
      simp_rw [heq_f]
      exact ihlo (Function.update u i false) (fun z => h (Function.update z i false))
    have htrue :
        condSum p (insert i S) (Function.update u i true)
          (fun x => ∑ y : Fin m → Bool, bernWeight p y * h (revealAt (DTree.node i lo hi) x y)) =
        expVal p (fun z => h (Function.update z i true)) := by
      have heq_t : ∀ x : Fin m → Bool,
          (if ∀ j ∈ insert i S, x j = Function.update u i true j then
            bernWeightOff p (insert i S) x *
              ∑ y : Fin m → Bool, bernWeight p y * h (revealAt (DTree.node i lo hi) x y)
          else 0) =
          (if ∀ j ∈ insert i S, x j = Function.update u i true j then
            bernWeightOff p (insert i S) x *
              ∑ y : Fin m → Bool, bernWeight p y * h (Function.update (revealAt hi x y) i true)
          else 0) := by
        intro x
        by_cases hx : ∀ j ∈ insert i S, x j = Function.update u i true j
        · have hxi : x i = true := by
            have := hx i (Finset.mem_insert_self i S)
            simpa using this
          have hsum_eq :
              (∑ y : Fin m → Bool, bernWeight p y * h (revealAt (DTree.node i lo hi) x y)) =
                ∑ y : Fin m → Bool, bernWeight p y * h (Function.update (revealAt hi x y) i true) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 2
            ext j
            by_cases hji : j = i
            · subst hji; simp [revealAt, revealSet, hxi]
            · simp [revealAt, revealSet, hxi, hji]
          split_ifs; rw [hsum_eq]
        · split_ifs; rfl
      unfold condSum
      simp_rw [heq_t]
      exact ihhi (Function.update u i true) (fun z => h (Function.update z i true))
    rw [hfalse, htrue]
    have hsplit_root := condSum_split p (Finset.notMem_empty i) (fun _ => false) h
    rw [condSum_empty] at hsplit_root
    have hite_eq : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℝ},
        (P ↔ Q) → (P → a = b) → (if P then a else 0) = (if Q then b else 0) := by
      intro P Q _ _ a b hPQ hab
      by_cases hp : P
      · have hq : Q := hPQ.mp hp
        simp [hp, hq, hab hp]
      · have hq : ¬ Q := mt hPQ.mpr hp
        simp [hp, hq]
    have hsub_f : condSum p {i} (Function.update (fun _ => false) i false) h =
        expVal p (fun z => h (Function.update z i false)) := by
      have hsplit_ind := condSum_split p (Finset.notMem_empty i) (fun _ => false)
        (fun z => h (Function.update z i false))
      rw [condSum_empty] at hsplit_ind
      have hflip : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
          (fun z => h (Function.update z i false)) =
          condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
            (fun z => h (Function.update z i false)) := by
        let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
          ⟨fun z => Function.update z i (!z i), fun z => Function.update z i (!z i),
           fun z => by
             ext j
             by_cases hji : j = i
             · subst hji; simp
             · simp [hji],
           fun z => by
             ext j
             by_cases hji : j = i
             · subst hji; simp
             · simp [hji]⟩
        unfold condSum
        refine Fintype.sum_equiv e _ _ fun z => ?_
        dsimp only
        refine hite_eq ?_ (fun _ => ?_)
        · simp [e]
        · have hbo : bernWeightOff p (insert i (∅ : Finset (Fin m))) (e z) =
              bernWeightOff p (insert i (∅ : Finset (Fin m))) z := by
            unfold bernWeightOff
            refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (by simp [h])
            simp [e, Function.update_of_ne hji]
          have hhf : h (Function.update (e z) i false) = h (Function.update z i false) := by
            congr 1; ext j; by_cases hji : j = i
            · subst hji; simp
            · simp [e, hji]
          rw [hbo, hhf]
      have hsame : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
          (fun z => h (Function.update z i false)) =
          condSum p {i} (Function.update (fun _ => false) i false) h := by
        unfold condSum
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only
        refine hite_eq (by simp) fun hc => ?_
        have hzi : z i = false := by simpa using hc i (Finset.mem_insert_self i (∅ : Finset (Fin m)))
        have hz : Function.update z i false = z := by
          ext k; by_cases hki : k = i <;> simp [hki, hzi]
        have hsing : (insert i (∅ : Finset (Fin m))) = ({i} : Finset (Fin m)) := by ext j; simp
        rw [hz, hsing]
      rw [hflip] at hsplit_ind
      have hcomb : (1 - p i) * condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
          (fun z => h (Function.update z i false)) +
          p i * condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
            (fun z => h (Function.update z i false)) =
          condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
            (fun z => h (Function.update z i false)) := by ring
      rw [hcomb] at hsplit_ind
      rw [← hsame, ← hsplit_ind]
    have hsub_t : condSum p {i} (Function.update (fun _ => false) i true) h =
        expVal p (fun z => h (Function.update z i true)) := by
      have hsplit_ind := condSum_split p (Finset.notMem_empty i) (fun _ => false)
        (fun z => h (Function.update z i true))
      rw [condSum_empty] at hsplit_ind
      have hflip : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
          (fun z => h (Function.update z i true)) =
          condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
            (fun z => h (Function.update z i true)) := by
        let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
          ⟨fun z => Function.update z i (!z i), fun z => Function.update z i (!z i),
           fun z => by
             ext j; by_cases hji : j = i <;> simp [hji],
           fun z => by
             ext j; by_cases hji : j = i <;> simp [hji]⟩
        unfold condSum
        refine Fintype.sum_equiv e _ _ fun z => ?_
        dsimp only
        refine hite_eq ?_ (fun _ => ?_)
        · simp [e]
        · have hbo : bernWeightOff p (insert i (∅ : Finset (Fin m))) (e z) =
              bernWeightOff p (insert i (∅ : Finset (Fin m))) z := by
            unfold bernWeightOff
            refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (by simp [h])
            simp [e, Function.update_of_ne hji]
          have hht : h (Function.update (e z) i true) = h (Function.update z i true) := by
            congr 1; ext j; by_cases hji : j = i
            · subst hji; simp
            · simp [e, hji]
          rw [hbo, hht]
      have hsame : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
          (fun z => h (Function.update z i true)) =
          condSum p {i} (Function.update (fun _ => false) i true) h := by
        unfold condSum
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only
        refine hite_eq (by simp) fun hc => ?_
        have hzi : z i = true := by simpa using hc i (Finset.mem_insert_self i (∅ : Finset (Fin m)))
        have hz : Function.update z i true = z := by
          ext k; by_cases hki : k = i <;> simp [hki, hzi]
        have hsing : (insert i (∅ : Finset (Fin m))) = ({i} : Finset (Fin m)) := by ext j; simp
        rw [hz, hsing]
      rw [hflip] at hsplit_ind
      have hcomb : (1 - p i) * condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
          (fun z => h (Function.update z i true)) +
          p i * condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
            (fun z => h (Function.update z i true)) =
          condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
            (fun z => h (Function.update z i true)) := by ring
      rw [hcomb] at hsplit_ind
      rw [← hsame, ← hsplit_ind]
    change expVal p h = (1 - p i) * condSum p {i} (Function.update (fun _ => false) i false) h +
        p i * condSum p {i} (Function.update (fun _ => false) i true) h at hsplit_root
    rw [hsub_f, hsub_t] at hsplit_root
    exact hsplit_root.symm

/-- Recursive step error bound in the OSSS coupling:
`condSum p S u (fun x => ∑ y, bernWeight p y * |g (revealAt T x y) - g y|) ≤
  ∑ j : Fin m, revealProbCond p S u T j * (2 * p j * (1 - p j) * coordInf p g j)`. -/
theorem osss_error_cond {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (g : (Fin m → Bool) → ℝ) :
    ∀ {S : Finset (Fin m)} {T : DTree m}, NonRedundant S T →
      ∀ (u : Fin m → Bool),
        condSum p S u (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt T x y) - g y|) ≤
          ∑ j : Fin m, revealProbCond p S u T j * (2 * p j * (1 - p j) * coordInf p g j) := by
  intro S T hT
  induction hT with
  | leaf S =>
    intro u
    have h0 : ∀ x : Fin m → Bool,
        (∑ y : Fin m → Bool, bernWeight p y * |g (revealAt DTree.leaf x y) - g y|) = 0 := by
      intro x
      refine Finset.sum_eq_zero fun y _ => ?_
      have hrv : revealAt DTree.leaf x y = y := by ext j; simp [revealAt, revealSet]
      rw [hrv, sub_self, abs_zero, mul_zero]
    simp_rw [h0]
    have hlhs : condSum p S u (fun _ => (0 : ℝ)) = 0 := condSum_const p S u 0
    have hrhs : (∑ j : Fin m, revealProbCond p S u DTree.leaf j *
        (2 * p j * (1 - p j) * coordInf p g j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hr0 : revealProbCond p S u DTree.leaf j = 0 := by
        unfold revealProbCond
        have : ∀ x : Fin m → Bool, (if j ∈ revealSet DTree.leaf x then (1 : ℝ) else 0) = 0 := by
          intro x; simp [revealSet]
        simp_rw [this]
        exact condSum_const p S u 0
      rw [hr0, zero_mul]
    rw [hlhs, hrhs]
  | @node S i lo hi hiS hlo hhi ihlo ihhi =>
    intro u
    rw [condSum_split p hiS u]
    let d : (Fin m → Bool) → ℝ := fun z => |g (Function.update z i true) - g (Function.update z i false)|
    have hd_symm_f : ∀ z : Fin m → Bool,
        |g (Function.update z i false) - g z| = if z i then d z else 0 := fun z => by
      by_cases hzi : z i
      · have hzu : Function.update z i true = z := by
          ext k; by_cases hki : k = i <;> simp [hki, hzi]
        simp only [d, hzi, ite_true, hzu]
        exact abs_sub_comm _ _
      · have hzu : Function.update z i false = z := by
          ext k; by_cases hki : k = i <;> simp [hki, hzi]
        simp [hzi, hzu]
    have hd_symm_t : ∀ z : Fin m → Bool,
        |g (Function.update z i true) - g z| = if z i then 0 else d z := fun z => by
      by_cases hzi : z i
      · have hzu : Function.update z i true = z := by
          ext k; by_cases hki : k = i <;> simp [hki, hzi]
        simp [hzi, hzu]
      · have hzu : Function.update z i false = z := by
          ext k; by_cases hki : k = i <;> simp [hki, hzi]
        simp [d, hzi, hzu]
    have hstep_f :
        condSum p (insert i S) (Function.update u i false)
          (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y|) ≤
        expVal p (fun z => |g (Function.update z i false) - g z|) +
          condSum p (insert i S) (Function.update u i false)
            (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt lo x y) - g y|) := by
      have htri :
          condSum p (insert i S) (Function.update u i false)
            (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y|) ≤
          condSum p (insert i S) (Function.update u i false)
            (fun x => ∑ y : Fin m → Bool,
              bernWeight p y * |g (Function.update (revealAt lo x y) i false) - g (revealAt lo x y)|) +
          condSum p (insert i S) (Function.update u i false)
            (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt lo x y) - g y|) := by
        unfold condSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : ∀ j ∈ insert i S, x j = Function.update u i false j
        · have hxi : x i = false := by simpa using hx i (Finset.mem_insert_self i S)
          have htri_pt : ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y| ≤
              (∑ y : Fin m → Bool,
                bernWeight p y * |g (Function.update (revealAt lo x y) i false) - g (revealAt lo x y)|) +
              ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt lo x y) - g y| := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp y)
            have hrv : revealAt (DTree.node i lo hi) x y = Function.update (revealAt lo x y) i false := by
              ext k; by_cases hki : k = i <;> simp [hki, revealAt, revealSet, hxi]
            rw [hrv]
            exact abs_sub_le _ _ _
          split_ifs
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left htri_pt (bernWeightOff_nonneg hp (insert i S) x)
        · split_ifs; norm_num
      have hexp := revealAt_expectation_cond p hlo (Function.update u i false)
        (fun z => |g (Function.update z i false) - g z|)
      linarith
    have hstep_t :
        condSum p (insert i S) (Function.update u i true)
          (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y|) ≤
        expVal p (fun z => |g (Function.update z i true) - g z|) +
          condSum p (insert i S) (Function.update u i true)
            (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt hi x y) - g y|) := by
      have htri :
          condSum p (insert i S) (Function.update u i true)
            (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y|) ≤
          condSum p (insert i S) (Function.update u i true)
            (fun x => ∑ y : Fin m → Bool,
              bernWeight p y * |g (Function.update (revealAt hi x y) i true) - g (revealAt hi x y)|) +
          condSum p (insert i S) (Function.update u i true)
            (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt hi x y) - g y|) := by
        unfold condSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : ∀ j ∈ insert i S, x j = Function.update u i true j
        · have hxi : x i = true := by simpa using hx i (Finset.mem_insert_self i S)
          have htri_pt : ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y| ≤
              (∑ y : Fin m → Bool,
                bernWeight p y * |g (Function.update (revealAt hi x y) i true) - g (revealAt hi x y)|) +
              ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt hi x y) - g y| := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp y)
            have hrv : revealAt (DTree.node i lo hi) x y = Function.update (revealAt hi x y) i true := by
              ext k; by_cases hki : k = i <;> simp [hki, revealAt, revealSet, hxi]
            rw [hrv]
            exact abs_sub_le _ _ _
          split_ifs
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left htri_pt (bernWeightOff_nonneg hp (insert i S) x)
        · split_ifs; norm_num
      have hexp := revealAt_expectation_cond p hhi (Function.update u i true)
        (fun z => |g (Function.update z i true) - g z|)
      linarith
    have hjump_eq :
        (1 - p i) * expVal p (fun z => |g (Function.update z i false) - g z|) +
          p i * expVal p (fun z => |g (Function.update z i true) - g z|) =
        2 * p i * (1 - p i) * coordInf p g i := by
      have hite_eq : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℝ},
          (P ↔ Q) → (P → a = b) → (if P then a else 0) = (if Q then b else 0) := by
        intro P Q _ _ a b hPQ hab
        by_cases hp : P
        · have hq : Q := hPQ.mp hp
          simp [hp, hq, hab hp]
        · have hq : ¬ Q := mt hPQ.mpr hp
          simp [hp, hq]
      have hid_split : ∀ F : (Fin m → Bool) → ℝ,
          expVal p (fun z => if z i then F z else 0) =
            p i * expVal p (fun z => F (Function.update z i true)) ∧
          expVal p (fun z => if z i then 0 else F z) =
            (1 - p i) * expVal p (fun z => F (Function.update z i false)) := by
        intro F
        have hsp := condSum_split p (Finset.notMem_empty i) (fun _ => false) (fun z => if z i then F z else 0)
        rw [condSum_empty] at hsp
        constructor
        · have hf0 : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
              (fun z => if z i then F z else 0) = 0 := by
            unfold condSum
            refine Finset.sum_eq_zero fun z _ => ?_
            dsimp only
            split_ifs
            all_goals first | rfl | (have h := ‹∀ j ∈ _, _› i (Finset.mem_insert_self i (∅ : Finset (Fin m))); simp_all)
          rw [hf0, mul_zero, zero_add] at hsp
          rw [hsp]
          congr 1
          have hsp2 := condSum_split p (Finset.notMem_empty i) (fun _ => false)
            (fun z => F (Function.update z i true))
          rw [condSum_empty] at hsp2
          have hflip : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
              (fun z => F (Function.update z i true)) =
              condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
                (fun z => F (Function.update z i true)) := by
            let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
              ⟨fun z => Function.update z i (!z i), fun z => Function.update z i (!z i),
               fun z => by ext j; by_cases hji : j = i <;> simp [hji],
               fun z => by ext j; by_cases hji : j = i <;> simp [hji]⟩
            unfold condSum
            refine Fintype.sum_equiv e _ _ fun z => ?_
            dsimp only
            refine hite_eq ?_ (fun _ => ?_)
            · simp [e]
            · have hbo : bernWeightOff p (insert i (∅ : Finset (Fin m))) (e z) =
                  bernWeightOff p (insert i (∅ : Finset (Fin m))) z := by
                unfold bernWeightOff
                refine Finset.prod_congr rfl fun j hj => ?_
                have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (by simp [h])
                simp [e, Function.update_of_ne hji]
              have hF : F (Function.update (e z) i true) = F (Function.update z i true) := by
                congr 1; ext j; by_cases hji : j = i
                · subst hji; simp
                · simp [e, hji]
              rw [hbo, hF]
          rw [hflip] at hsp2
          have hsame : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
              (fun z => F (Function.update z i true)) =
              condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
                (fun z => if z i then F z else 0) := by
            unfold condSum
            refine Finset.sum_congr rfl fun z _ => ?_
            dsimp only
            refine hite_eq Iff.rfl fun hc => ?_
            have hzi : z i = true := by simpa using hc i (Finset.mem_insert_self i (∅ : Finset (Fin m)))
            have hzu : Function.update z i true = z := by
              ext k; by_cases hki : k = i <;> simp [hki, hzi]
            rw [hzu]; simp [hzi]
          rw [hsame] at hsp2
          linarith
        · have hsp0 := condSum_split p (Finset.notMem_empty i) (fun _ => false) (fun z => if z i then 0 else F z)
          rw [condSum_empty] at hsp0
          have ht0 : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
              (fun z => if z i then 0 else F z) = 0 := by
            unfold condSum
            refine Finset.sum_eq_zero fun z _ => ?_
            dsimp only
            split_ifs
            all_goals first | rfl | (have h := ‹∀ j ∈ _, _› i (Finset.mem_insert_self i (∅ : Finset (Fin m))); simp_all)
          rw [ht0, mul_zero, add_zero] at hsp0
          rw [hsp0]
          congr 1
          have hsp2 := condSum_split p (Finset.notMem_empty i) (fun _ => false)
            (fun z => F (Function.update z i false))
          rw [condSum_empty] at hsp2
          have hflip : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i true)
              (fun z => F (Function.update z i false)) =
              condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
                (fun z => F (Function.update z i false)) := by
            let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
              ⟨fun z => Function.update z i (!z i), fun z => Function.update z i (!z i),
               fun z => by ext j; by_cases hji : j = i <;> simp [hji],
               fun z => by ext j; by_cases hji : j = i <;> simp [hji]⟩
            unfold condSum
            refine Fintype.sum_equiv e _ _ fun z => ?_
            dsimp only
            refine hite_eq ?_ (fun _ => ?_)
            · simp [e]
            · have hbo : bernWeightOff p (insert i (∅ : Finset (Fin m))) (e z) =
                  bernWeightOff p (insert i (∅ : Finset (Fin m))) z := by
                unfold bernWeightOff
                refine Finset.prod_congr rfl fun j hj => ?_
                have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (by simp [h])
                simp [e, Function.update_of_ne hji]
              have hF : F (Function.update (e z) i false) = F (Function.update z i false) := by
                congr 1; ext j; by_cases hji : j = i
                · subst hji; simp
                · simp [e, hji]
              rw [hbo, hF]
          rw [hflip] at hsp2
          have hsame : condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
              (fun z => F (Function.update z i false)) =
              condSum p (insert i (∅ : Finset (Fin m))) (Function.update (fun _ => false) i false)
                (fun z => if z i then 0 else F z) := by
            unfold condSum
            refine Finset.sum_congr rfl fun z _ => ?_
            dsimp only
            refine hite_eq Iff.rfl fun hc => ?_
            have hzi : z i = false := by simpa using hc i (Finset.mem_insert_self i (∅ : Finset (Fin m)))
            have hzu : Function.update z i false = z := by
              ext k; by_cases hki : k = i <;> simp [hki, hzi]
            rw [hzu]; simp [hzi]
          rw [hsame] at hsp2
          linarith
      have h1 : expVal p (fun z => |g (Function.update z i false) - g z|) =
          p i * coordInf p g i := by
        simp_rw [hd_symm_f]
        rw [(hid_split d).1]
        congr 1
        unfold coordInf expVal
        refine Finset.sum_congr rfl fun z _ => ?_
        have hd_upd : d (Function.update z i true) = d z := by
          have h1 : Function.update (Function.update z i true) i true = Function.update z i true := by
            ext k; by_cases hki : k = i <;> simp [hki]
          have h2 : Function.update (Function.update z i true) i false = Function.update z i false := by
            ext k; by_cases hki : k = i <;> simp [hki]
          dsimp [d]; rw [h1, h2]
        dsimp only; rw [hd_upd]
      have h2 : expVal p (fun z => |g (Function.update z i true) - g z|) =
          (1 - p i) * coordInf p g i := by
        simp_rw [hd_symm_t]
        rw [(hid_split d).2]
        congr 1
        unfold coordInf expVal
        refine Finset.sum_congr rfl fun z _ => ?_
        have hd_upd : d (Function.update z i false) = d z := by
          have h1 : Function.update (Function.update z i false) i true = Function.update z i true := by
            ext k; by_cases hki : k = i <;> simp [hki]
          have h2 : Function.update (Function.update z i false) i false = Function.update z i false := by
            ext k; by_cases hki : k = i <;> simp [hki]
          dsimp [d]; rw [h1, h2]
        dsimp only; rw [hd_upd]
      rw [h1, h2]; ring
    have hrev_node_i : revealProbCond p S u (DTree.node i lo hi) i = 1 := by
      unfold revealProbCond
      have h1 : ∀ x : Fin m → Bool, (if i ∈ revealSet (DTree.node i lo hi) x then (1 : ℝ) else 0) = 1 := by
        intro x; simp [revealSet]
      simp_rw [h1]
      exact condSum_const p S u 1
    have hrev_split : ∀ j : Fin m, j ≠ i →
        revealProbCond p S u (DTree.node i lo hi) j =
          (1 - p i) * revealProbCond p (insert i S) (Function.update u i false) lo j +
          p i * revealProbCond p (insert i S) (Function.update u i true) hi j := by
      intro j hji
      unfold revealProbCond
      rw [condSum_split p hiS u]
      have hl_eq :
          condSum p (insert i S) (Function.update u i false)
            (fun x => if j ∈ revealSet (DTree.node i lo hi) x then 1 else 0) =
          condSum p (insert i S) (Function.update u i false)
            (fun x => if j ∈ revealSet lo x then 1 else 0) := by
        unfold condSum
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        by_cases hx : ∀ k ∈ insert i S, x k = Function.update u i false k
        · have hxi : x i = false := by simpa using hx i (Finset.mem_insert_self i S)
          have hmem : (j ∈ revealSet (DTree.node i lo hi) x) ↔ (j ∈ revealSet lo x) := by
            simp [revealSet, hxi, hji]
          split_ifs <;> first | contradiction | rfl | exact absurd (hmem.mp ‹_›) ‹_› | exact absurd (hmem.mpr ‹_›) ‹_›
        · split_ifs; rfl
      have hr_eq :
          condSum p (insert i S) (Function.update u i true)
            (fun x => if j ∈ revealSet (DTree.node i lo hi) x then 1 else 0) =
          condSum p (insert i S) (Function.update u i true)
            (fun x => if j ∈ revealSet hi x then 1 else 0) := by
        unfold condSum
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        by_cases hx : ∀ k ∈ insert i S, x k = Function.update u i true k
        · have hxi : x i = true := by simpa using hx i (Finset.mem_insert_self i S)
          have hmem : (j ∈ revealSet (DTree.node i lo hi) x) ↔ (j ∈ revealSet hi x) := by
            simp [revealSet, hxi, hji]
          split_ifs <;> first | contradiction | rfl | exact absurd (hmem.mp ‹_›) ‹_› | exact absurd (hmem.mpr ‹_›) ‹_›
        · split_ifs; rfl
      rw [hl_eq, hr_eq]
    have hrev_lo_i : revealProbCond p (insert i S) (Function.update u i false) lo i = 0 := by
      unfold revealProbCond
      have h0 : ∀ x : Fin m → Bool, (if i ∈ revealSet lo x then (1 : ℝ) else 0) = 0 := fun x => by
        have hnot := revealSet_disjoint hlo x i (Finset.mem_insert_self i S)
        simp [hnot]
      simp_rw [h0]
      exact condSum_const p (insert i S) (Function.update u i false) 0
    have hrev_hi_i : revealProbCond p (insert i S) (Function.update u i true) hi i = 0 := by
      unfold revealProbCond
      have h0 : ∀ x : Fin m → Bool, (if i ∈ revealSet hi x then (1 : ℝ) else 0) = 0 := fun x => by
        have hnot := revealSet_disjoint hhi x i (Finset.mem_insert_self i S)
        simp [hnot]
      simp_rw [h0]
      exact condSum_const p (insert i S) (Function.update u i true) 0
    have h1mpi : 0 ≤ 1 - p i := by linarith [(hp i).2]
    have hcomb1 := mul_le_mul_of_nonneg_left hstep_f h1mpi
    have hcomb2 := mul_le_mul_of_nonneg_left hstep_t (hp i).1
    have hih1 := mul_le_mul_of_nonneg_left (ihlo (Function.update u i false)) h1mpi
    have hih2 := mul_le_mul_of_nonneg_left (ihhi (Function.update u i true)) (hp i).1
    calc (1 - p i) * condSum p (insert i S) (Function.update u i false)
          (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y|) +
          p i * condSum p (insert i S) (Function.update u i true)
            (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt (DTree.node i lo hi) x y) - g y|)
        ≤ ((1 - p i) * expVal p (fun z => |g (Function.update z i false) - g z|) +
            p i * expVal p (fun z => |g (Function.update z i true) - g z|)) +
            ((1 - p i) * condSum p (insert i S) (Function.update u i false)
              (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt lo x y) - g y|) +
            p i * condSum p (insert i S) (Function.update u i true)
              (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt hi x y) - g y|)) := by
            linarith
      _ ≤ 2 * p i * (1 - p i) * coordInf p g i +
            ((1 - p i) * ∑ j : Fin m, revealProbCond p (insert i S) (Function.update u i false) lo j *
              (2 * p j * (1 - p j) * coordInf p g j) +
            p i * ∑ j : Fin m, revealProbCond p (insert i S) (Function.update u i true) hi j *
              (2 * p j * (1 - p j) * coordInf p g j)) := by
            rw [hjump_eq]; linarith
      _ = ∑ j : Fin m, revealProbCond p S u (DTree.node i lo hi) j *
            (2 * p j * (1 - p j) * coordInf p g j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          have hterm : ∀ j : Fin m,
              (if j = i then 2 * p i * (1 - p i) * coordInf p g i else 0) +
                ((1 - p i) * (revealProbCond p (insert i S) (Function.update u i false) lo j *
                  (2 * p j * (1 - p j) * coordInf p g j)) +
                p i * (revealProbCond p (insert i S) (Function.update u i true) hi j *
                  (2 * p j * (1 - p j) * coordInf p g j))) =
              revealProbCond p S u (DTree.node i lo hi) j *
                (2 * p j * (1 - p j) * coordInf p g j) := by
            intro j
            by_cases hji : j = i
            · subst hji; simp only [ite_true, hrev_node_i, hrev_lo_i, hrev_hi_i]; ring
            · simp only [hji, ite_false, hrev_split j hji]; ring
          have hsum_delta : 2 * p i * (1 - p i) * coordInf p g i =
              ∑ j : Fin m, if j = i then 2 * p i * (1 - p i) * coordInf p g i else 0 := by
            simp
          rw [hsum_delta, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => hterm j

/-- Covariance of two functions `f, g` on `(Fin m → Bool)` under product Bernoulli weights `p`. -/
def bernCov {m : ℕ} (p : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) : ℝ :=
  expVal p (fun x => f x * g x) - expVal p f * expVal p g

/-- Variance of `f` on `(Fin m → Bool)` under product Bernoulli weights `p`. -/
def bernVar {m : ℕ} (p : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  bernCov p f f

/-- **OSSS Inequality (`O'Donnell–Saks–Schramm–Servedio 2005`, `osss_covariance_le`):**
For any product Bernoulli weights `p : Fin m → [0, 1]`, any non-redundant decision tree `T`
computing `f : (Fin m → Bool) → [0, 1]`, and any real-valued function `g : (Fin m → Bool) → ℝ`:
`|Cov_p(f, g)| ≤ ∑ i : Fin m, δ_i(T) * p_i * (1 - p_i) * Inf_i(g)`. -/
theorem osss_covariance_le {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {T : DTree m} (hT : NonRedundant ∅ T) {f g : (Fin m → Bool) → ℝ}
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_comp : TreeComputes T f) :
    |bernCov p f g| ≤ ∑ i : Fin m, revealProb p T i * p i * (1 - p i) * coordInf p g i := by
  let f0 : (Fin m → Bool) → ℝ := fun x => f x - 1 / 2
  have hf0_bnd : ∀ x, |f0 x| ≤ 1 / 2 := fun x => by
    dsimp [f0]
    exact abs_le.mpr ⟨by linarith [(hf_range x).1], by linarith [(hf_range x).2]⟩
  have hcov_shift : bernCov p f g = bernCov p f0 g := by
    unfold bernCov expVal f0
    have h1 : (∑ x : Fin m → Bool, bernWeight p x * ((f x - 1 / 2) * g x)) =
        (∑ x : Fin m → Bool, bernWeight p x * (f x * g x)) -
          (1 / 2) * ∑ x : Fin m → Bool, bernWeight p x * g x := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : (∑ x : Fin m → Bool, bernWeight p x * (f x - 1 / 2)) =
        (∑ x : Fin m → Bool, bernWeight p x * f x) - 1 / 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        show (∑ x : Fin m → Bool, bernWeight p x) = 1 from by
          simpa [expVal] using expVal_one p]
      ring
    rw [h1, h2]; ring
  have hfg_eq : expVal p (fun x => f0 x * g x) =
      ∑ x : Fin m → Bool, bernWeight p x *
        ∑ y : Fin m → Bool, bernWeight p y * (f0 x * g (revealAt T x y)) := by
    have hrev := revealAt_expectation_cond p hT (fun _ => false) (fun z => f0 z * g z)
    rw [condSum_empty] at hrev
    rw [← hrev]
    unfold expVal
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have hf0_eq : f0 (revealAt T x y) = f0 x := by
      dsimp [f0]; rw [hf_comp x y]
    rw [hf0_eq]
  have hprod_eq : expVal p f0 * expVal p g =
      ∑ x : Fin m → Bool, bernWeight p x *
        ∑ y : Fin m → Bool, bernWeight p y * (f0 x * g y) := by
    unfold expVal
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hdiff_eq : bernCov p f0 g =
      ∑ x : Fin m → Bool, bernWeight p x *
        ∑ y : Fin m → Bool, bernWeight p y * (f0 x * (g (revealAt T x y) - g y)) := by
    unfold bernCov
    rw [hfg_eq, hprod_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  have herr := osss_error_cond hp g hT (fun _ => false)
  rw [condSum_empty] at herr
  have hrev_eq : ∀ i, revealProbCond p ∅ (fun _ => false) T i = revealProb p T i := fun i => by
    unfold revealProbCond revealProb; rw [condSum_empty]
  simp_rw [hrev_eq] at herr
  have habs_le : |bernCov p f0 g| ≤
      (1 / 2 : ℝ) * expVal p (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt T x y) - g y|) := by
    rw [hdiff_eq]
    calc |∑ x : Fin m → Bool, bernWeight p x *
            ∑ y : Fin m → Bool, bernWeight p y * (f0 x * (g (revealAt T x y) - g y))|
        ≤ ∑ x : Fin m → Bool, |bernWeight p x *
            ∑ y : Fin m → Bool, bernWeight p y * (f0 x * (g (revealAt T x y) - g y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin m → Bool, (1 / 2 : ℝ) * (bernWeight p x *
            ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt T x y) - g y|) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hp x)]
          have hxy : |∑ y : Fin m → Bool, bernWeight p y * (f0 x * (g (revealAt T x y) - g y))| ≤
              (1 / 2 : ℝ) * ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt T x y) - g y| := by
            calc |∑ y : Fin m → Bool, bernWeight p y * (f0 x * (g (revealAt T x y) - g y))|
                ≤ ∑ y : Fin m → Bool, |bernWeight p y * (f0 x * (g (revealAt T x y) - g y))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ y : Fin m → Bool, (1 / 2 : ℝ) * (bernWeight p y * |g (revealAt T x y) - g y|) := by
                  refine Finset.sum_le_sum fun y _ => ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg (bernWeight_nonneg hp y)]
                  have hbm := mul_le_mul_of_nonneg_right (hf0_bnd x) (abs_nonneg (g (revealAt T x y) - g y))
                  have hbm2 := mul_le_mul_of_nonneg_left hbm (bernWeight_nonneg hp y)
                  linarith
              _ = (1 / 2 : ℝ) * ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt T x y) - g y| := by
                  rw [← Finset.mul_sum]
          have hmul := mul_le_mul_of_nonneg_left hxy (bernWeight_nonneg hp x)
          linarith
      _ = (1 / 2 : ℝ) * expVal p (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt T x y) - g y|) := by
          unfold expVal; rw [← Finset.mul_sum]
  rw [hcov_shift]
  calc |bernCov p f0 g|
      ≤ (1 / 2 : ℝ) * expVal p (fun x => ∑ y : Fin m → Bool, bernWeight p y * |g (revealAt T x y) - g y|) :=
        habs_le
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin m, revealProb p T i * (2 * p i * (1 - p i) * coordInf p g i) := by
        unfold expVal at herr ⊢
        exact mul_le_mul_of_nonneg_left herr (by norm_num)
    _ = ∑ i : Fin m, revealProb p T i * p i * (1 - p i) * coordInf p g i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- OSSS variance specialization (`g = f`):
`Var_p(f) ≤ ∑ i, δ_i(T) * p_i * (1 - p_i) * Inf_i(f)`. -/
theorem osss_variance_le {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {T : DTree m} (hT : NonRedundant ∅ T) {f : (Fin m → Bool) → ℝ}
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_comp : TreeComputes T f) :
    bernVar p f ≤ ∑ i : Fin m, revealProb p T i * p i * (1 - p i) * coordInf p f i :=
  (le_abs_self (bernCov p f f)).trans (osss_covariance_le hp hT hf_range hf_comp)

/-- **Randomized OSSS Inequality (`osss_randomized_covariance_le`):**
For any finite mixture of non-redundant decision trees `(T_k)` with weights `w_k ≥ 0`, `∑ w_k = 1`,
each computing `f`, averaging revealment `δ_i^{rand} := ∑_k w_k δ_i(T_k)` yields
`|Cov_p(f, g)| ≤ ∑ i, δ_i^{rand} * p_i * (1 - p_i) * Inf_i(g)`. -/
theorem osss_randomized_covariance_le {m K : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (w : Fin K → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : Fin K, w k = 1)
    (T : Fin K → DTree m) (hT : ∀ k, NonRedundant ∅ (T k))
    {f g : (Fin m → Bool) → ℝ} (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_comp : ∀ k, TreeComputes (T k) f) :
    |bernCov p f g| ≤
      ∑ i : Fin m, (∑ k : Fin K, w k * revealProb p (T k) i) * p i * (1 - p i) * coordInf p g i := by
  have hweighted : ∀ k : Fin K,
      w k * |bernCov p f g| ≤
        w k * ∑ i : Fin m, revealProb p (T k) i * p i * (1 - p i) * coordInf p g i := fun k =>
    mul_le_mul_of_nonneg_left (osss_covariance_le hp (hT k) hf_range (hf_comp k)) (hw_nn k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hweighted k
  rw [← Finset.sum_mul, hw_sum, one_mul] at hsum
  calc |bernCov p f g|
      ≤ ∑ k : Fin K, w k * ∑ i : Fin m, revealProb p (T k) i * p i * (1 - p i) * coordInf p g i :=
        hsum
    _ = ∑ k : Fin K, ∑ i : Fin m, w k * (revealProb p (T k) i * p i * (1 - p i) * coordInf p g i) := by
        refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    _ = ∑ i : Fin m, ∑ k : Fin K, w k * (revealProb p (T k) i * p i * (1 - p i) * coordInf p g i) :=
        Finset.sum_comm
    _ = ∑ i : Fin m, (∑ k : Fin K, w k * revealProb p (T k) i) * p i * (1 - p i) * coordInf p g i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

/-! ## Section 2: `DCRT (2020)` Continuum Sharpness Throughout `0 < λ < λ_c` -/

/-- Moment-exponent hierarchy between DCRT (`2020`, `5d - 3`), Hall (`1985`, `2d`), and Gouéré
(`2008`, `d`): for every dimension `d ≥ 1`, `d ≤ 2 * d ≤ 5 * d - 3`. -/
theorem dcrt20_exponent_dominates_hall_gouere {d : ℕ} (hd : 1 ≤ d) :
    d ≤ 2 * d ∧ 2 * d ≤ 5 * d - 3 := by
  omega

/-- **DCRT (`2020`, `doi:10.5802/ahl.43`) Tail-Decay Bound Under `𝔼[R^p] < ∞`:**
For any nonnegatively supported radius probability measure `μ` with finite `p`-th moment
(`p = 5d - 3` in DCRT '20), `ENNReal.ofReal (r ^ p) * μ (Ici r) ≤ ∫⁻ x in Ici r, ENNReal.ofReal (x^p) ∂μ`,
and `Tendsto (fun n : ℕ => (n : ℝ)^p * (μ (Ici n)).toReal) atTop (nhds 0)`. -/
theorem dcrt20_moment_tail_decay {μ : Measure ℝ} [IsProbabilityMeasure μ] (p : ℕ)
    (hmp : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ p) ∂μ < ⊤) :
    (∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (r ^ p) * μ (Ici r) ≤ ∫⁻ x in Ici r, ENNReal.ofReal (x ^ p) ∂μ) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * (μ (Ici n)).toReal) atTop (nhds 0) := by
  constructor
  · intro r hr
    rw [← setLIntegral_const (Ici r) (ENNReal.ofReal (r ^ p))]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ici fun x hx => ?_)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr hx p)
  · have hm : ∀ n : ℕ, MeasurableSet (Ici (n : ℝ)) := fun _ => measurableSet_Ici
    have hconv : Tendsto (fun n : ℕ =>
        ∫⁻ x, (Ici (n : ℝ)).indicator (fun y => ENNReal.ofReal (y ^ p)) x ∂μ)
        atTop (nhds (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence
        (fun x => ENNReal.ofReal (x ^ p)) ?_ ?_ hmp.ne ?_
      · intro n
        exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)).indicator (hm n)
      · intro n; exact Filter.Eventually.of_forall fun x => Set.indicator_le_self _ _ x
      · refine Filter.Eventually.of_forall fun x => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt x
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hnot : x ∉ Ici (n : ℝ) := by
          simp only [mem_Ici, not_le]
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        simp [Set.indicator_of_notMem hnot]
    simp only [lintegral_zero] at hconv
    have htail_real : Tendsto (fun n : ℕ =>
        (∫⁻ x in Ici (n : ℝ), ENNReal.ofReal (x ^ p) ∂μ).toReal) atTop (nhds 0) := by
      have heq : (fun n : ℕ => ∫⁻ x in Ici (n : ℝ), ENNReal.ofReal (x ^ p) ∂μ) =
          fun n : ℕ => ∫⁻ x, (Ici (n : ℝ)).indicator (fun y => ENNReal.ofReal (y ^ p)) x ∂μ := by
        ext n; simp [lintegral_indicator (hm n)]
      rw [← heq] at hconv
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv
    have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ p * (μ (Ici n)).toReal := fun n =>
      mul_nonneg (pow_nonneg (Nat.cast_nonneg n) p) ENNReal.toReal_nonneg
    have hle : ∀ n : ℕ, (n : ℝ) ^ p * (μ (Ici n)).toReal ≤
        (∫⁻ x in Ici (n : ℝ), ENNReal.ofReal (x ^ p) ∂μ).toReal := fun n => by
      have hfin : ∫⁻ x in Ici (n : ℝ), ENNReal.ofReal (x ^ p) ∂μ < ⊤ :=
        lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hmp
      have h1 : ENNReal.ofReal ((n : ℝ) ^ p) * μ (Ici n) ≤
          ∫⁻ x in Ici (n : ℝ), ENNReal.ofReal (x ^ p) ∂μ := by
        rw [← setLIntegral_const (Ici (n : ℝ)) (ENNReal.ofReal ((n : ℝ) ^ p))]
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ici fun x hx => ?_)
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg n) hx p)
      have htoR := ENNReal.toReal_mono hfin.ne h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (Nat.cast_nonneg n) p)] at htoR
      exact htoR
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_real hnn hle

/-- Harmonic weighted average `harmAvg f n = (1 / log n) ∑_{k=1}^n f(k) / k` used in the DCRT
differential inequality integration (`T_n(λ)`). -/
def harmAvg (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, f k / (k : ℝ)

/-- Harmonic sum envelope: `Real.log (n + 1) ≤ ∑_{k=1}^n (1 / k) ≤ 1 + Real.log n` for all `n ≥ 1`. -/
theorem harmonic_sum_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ∧
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      constructor
      · rw [one_add_one_eq_two]
        linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
      · simp [Real.log_one]
    · have hm : 1 ≤ m + 1 := by omega
      rcases ih hm with ⟨ihl, ihr⟩
      have hsplit : ∑ k ∈ Finset.Icc 1 (m + 2), (1 : ℝ) / k =
          (∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / k) + 1 / (m + 2 : ℝ) := by
        rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) from by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        push_cast; ring
      have hstep_lb : Real.log ((m + 2 : ℝ) + 1) - Real.log ((m + 1 : ℝ) + 1) ≤ 1 / (m + 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (x := ((m + 2 : ℝ) + 1) / ((m + 1 : ℝ) + 1)) (by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h
        have hdiv : ((m + 2 : ℝ) + 1) / ((m + 1 : ℝ) + 1) - 1 = 1 / (m + 2 : ℝ) := by
          field_simp; ring
        linarith
      have hstep_ub : 1 / (m + 2 : ℝ) ≤ Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (x := (m + 1 : ℝ) / (m + 2 : ℝ)) (by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h
        have hdiv : 1 - (m + 1 : ℝ) / (m + 2 : ℝ) = 1 / (m + 2 : ℝ) := by field_simp; ring
        linarith
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      constructor
      · rw [hsplit]
        rw [hcast1] at ihl
        rw [hcast2]
        linarith
      · rw [hsplit]
        rw [hcast1] at ihr
        rw [hcast2]
        linarith

/-- Whenever `f k → θ` as `k → ∞`, the harmonic average `harmAvg f n` converges to `θ`. -/
theorem harmAvg_tendsto_of_tendsto {f : ℕ → ℝ} {θ : ℝ} (hlim : Tendsto f atTop (nhds θ)) :
    Tendsto (harmAvg f) atTop (nhds θ) := by
  -- Use `harmAvg (f - θ) → 0` and `(1 / log n) ∑_{k=1}^n (1/k) → 1`
  have h1_bounds : ∀ n : ℕ, 3 ≤ n →
      1 ≤ (1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ∧
      (1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + 1 / Real.log n := by
    intro n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hb := harmonic_sum_log_bounds n (by omega)
    constructor
    · have hl : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [one_div_mul_eq_div, le_div_iff₀ hlog_pos, one_mul]
      exact hl.trans hb.1
    · rw [one_div_mul_eq_div, div_le_iff₀ hlog_pos]
      have : (1 + 1 / Real.log n) * Real.log n = Real.log n + 1 := by
        field_simp [hlog_pos.ne']
      linarith [hb.2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  rcases (Metric.tendsto_atTop.mp hlim) (ε / 4) hε4 with ⟨K₀, hK₀⟩
  let K : ℕ := max K₀ 3
  have hK_ge : K₀ ≤ K := le_max_left _ _
  have hK3 : 3 ≤ K := le_max_right _ _
  let M : ℝ := ∑ k ∈ Finset.Icc 1 K, |f k - θ| / (k : ℝ)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ => by positivity
  -- Pick N large enough that `(1 + |θ|) / log N < ε / 4` and `M / log N < ε / 4`
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rcases Filter.eventually_atTop.mp
      (hlog_atTop.eventually_ge_atTop ((4 * (M + |θ| + 1)) / ε + 4)) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ (K + 1), fun n hn => ?_⟩
  have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_K : K + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := by omega
  have hlog_big : (4 * (M + |θ| + 1)) / ε + 4 ≤ Real.log n := hN₀ n hn_N0
  have hlog_pos : 0 < Real.log n := by linarith [show (0 : ℝ) < (4 * (M + |θ| + 1)) / ε + 4 by positivity]
  have hS1 := h1_bounds n hn3
  have hdecomp : harmAvg f n - θ =
      (1 / Real.log n) * (∑ k ∈ Finset.Icc 1 n, (f k - θ) / (k : ℝ)) +
      (((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) - 1) * θ := by
    unfold harmAvg
    have hsum : ∑ k ∈ Finset.Icc 1 n, (f k - θ) / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 n, f k / (k : ℝ)) - θ * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
      simp_rw [sub_div, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; ring
  have hsplit_sum : ∑ k ∈ Finset.Icc 1 n, (f k - θ) / (k : ℝ) =
      (∑ k ∈ Finset.Icc 1 K, (f k - θ) / (k : ℝ)) +
      (∑ k ∈ Finset.Icc (K + 1) n, (f k - θ) / (k : ℝ)) := by
    have hunion : Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Icc (K + 1) n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj]
  have htail_abs : |∑ k ∈ Finset.Icc (K + 1) n, (f k - θ) / (k : ℝ)| ≤
      (ε / 4) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
    calc |∑ k ∈ Finset.Icc (K + 1) n, (f k - θ) / (k : ℝ)|
        ≤ ∑ k ∈ Finset.Icc (K + 1) n, |(f k - θ) / (k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc (K + 1) n, (ε / 4) * ((1 : ℝ) / k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : K₀ ≤ k := by simp only [Finset.mem_Icc] at hk; omega
          have hdist := hK₀ k hkK
          rw [Real.dist_eq] at hdist
          have hk_ge : K + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          rw [abs_div, abs_of_pos hkpos, div_eq_mul_inv, one_div]
          exact mul_le_mul_of_nonneg_right hdist.le (inv_nonneg.mpr hkpos.le)
      _ = (ε / 4) * ∑ k ∈ Finset.Icc (K + 1) n, (1 : ℝ) / k := by rw [← Finset.mul_sum]
      _ ≤ (ε / 4) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
          refine mul_le_mul_of_nonneg_left ?_ hε4.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hhead_abs : |∑ k ∈ Finset.Icc 1 K, (f k - θ) / (k : ℝ)| ≤ M := by
    calc |∑ k ∈ Finset.Icc 1 K, (f k - θ) / (k : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 K, |(f k - θ) / (k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = M := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          rw [abs_div, abs_of_pos hkpos]
  have hlog_inv_M : (1 / Real.log n) * M < ε / 4 := by
    have hlt : M < (ε / 4) * Real.log n := by
      have : (4 * (M + |θ| + 1)) / ε ≤ Real.log n := by linarith
      have hmul := mul_le_mul_of_nonneg_left this hε4.le
      have hrew : (ε / 4) * ((4 * (M + |θ| + 1)) / ε) = M + |θ| + 1 := by
        field_simp [hε.ne']
      linarith [abs_nonneg θ]
    rw [one_div_mul_eq_div, div_lt_iff₀ hlog_pos]
    linarith
  have hlog_inv_theta : (1 / Real.log n) * |θ| < ε / 4 := by
    have hlt : |θ| < (ε / 4) * Real.log n := by
      have : (4 * (M + |θ| + 1)) / ε ≤ Real.log n := by linarith
      have hmul := mul_le_mul_of_nonneg_left this hε4.le
      have hrew : (ε / 4) * ((4 * (M + |θ| + 1)) / ε) = M + |θ| + 1 := by
        field_simp [hε.ne']
      linarith [hM_nn]
    rw [one_div_mul_eq_div, div_lt_iff₀ hlog_pos]
    linarith
  have hlog_inv_eps : (1 / Real.log n) * ((ε / 4) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) < ε / 2 := by
    have h1 : (1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + 1 / Real.log n := hS1.2
    have h2 : 1 / Real.log n < 1 / 4 := by
      rw [one_div, one_div, inv_lt_inv₀ hlog_pos (by norm_num)]
      have hpos_q : (0 : ℝ) < (4 * (M + |θ| + 1)) / ε := by positivity
      linarith
    calc (1 / Real.log n) * ((ε / 4) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k)
        = (ε / 4) * ((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) := by ring
      _ ≤ (ε / 4) * (1 + 1 / Real.log n) := mul_le_mul_of_nonneg_left h1 hε4.le
      _ < (ε / 4) * (1 + 1 / 4) := mul_lt_mul_of_pos_left (by linarith) hε4
      _ < ε / 2 := by linarith
  have hharm_tail_abs : |((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - 1) * θ| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg (by linarith [hS1.1])]
    calc ((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - 1) * |θ|
        ≤ (1 / Real.log n) * |θ| := mul_le_mul_of_nonneg_right (by linarith [hS1.2]) (abs_nonneg θ)
      _ < ε / 4 := hlog_inv_theta
  rw [Real.dist_eq, hdecomp]
  calc |(1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (f k - θ) / (k : ℝ) +
          ((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - 1) * θ|
      ≤ |(1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (f k - θ) / (k : ℝ)| +
          |((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - 1) * θ| := abs_add_le _ _
    _ = (1 / Real.log n) * |∑ k ∈ Finset.Icc 1 n, (f k - θ) / (k : ℝ)| +
          |((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - 1) * θ| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hlog_pos)]
    _ ≤ (1 / Real.log n) * (M + (ε / 4) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) +
          |((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - 1) * θ| := by
        have habs : |∑ k ∈ Finset.Icc 1 n, (f k - θ) / (k : ℝ)| ≤
            M + (ε / 4) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
          rw [hsplit_sum]
          exact (abs_add_le _ _).trans (add_le_add hhead_abs htail_abs)
        linarith [mul_le_mul_of_nonneg_left habs (one_div_pos.mpr hlog_pos).le]
    _ = (1 / Real.log n) * M + (1 / Real.log n) * ((ε / 4) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) +
          |((1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - 1) * θ| := by ring
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-- **DCRT Logarithm-Telescope Lemma (`dcrt20_log_sum_telescope`):**
For `f : ℕ → ℝ` nonnegative with `f 0 = 1` and partial sums `S k := ∑ j ∈ range k, f j`,
`Real.log (S (n + 1)) ≤ ∑ k ∈ Icc 1 n, f k / S k` for all `n ≥ 1`. -/
theorem dcrt20_log_sum_telescope (f : ℕ → ℝ) (hf0 : f 0 = 1) (hf_nn : ∀ k, 0 ≤ f k)
    (n : ℕ) :
    let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, f j
    Real.log (S (n + 1)) ≤ ∑ k ∈ Finset.Icc 1 n, f k / S k := by
  dsimp only
  induction n with
  | zero =>
    simp [hf0]
  | succ m ih =>
    let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, f j
    have hS_pos : ∀ k : ℕ, 1 ≤ k → 1 ≤ S k := fun k hk => by
      dsimp [S]
      have hsub : ({0} : Finset ℕ) ⊆ Finset.range k :=
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))
      calc (1 : ℝ) = ∑ j ∈ ({0} : Finset ℕ), f j := by simp [hf0]
        _ ≤ ∑ j ∈ Finset.range k, f j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nn _
    have hS_succ : S (m + 2) = S (m + 1) + f (m + 1) := Finset.sum_range_succ f (m + 1)
    have hS1 : 0 < S (m + 1) := by linarith [hS_pos (m + 1) (by omega)]
    have hS2 : 0 < S (m + 2) := by linarith [hS_pos (m + 2) (by omega)]
    have hlog_step : Real.log (S (m + 2)) - Real.log (S (m + 1)) ≤ f (m + 1) / S (m + 1) := by
      have h := Real.log_le_sub_one_of_pos (x := S (m + 2) / S (m + 1)) (div_pos hS2 hS1)
      rw [Real.log_div hS2.ne' hS1.ne'] at h
      have hdiv : S (m + 2) / S (m + 1) - 1 = f (m + 1) / S (m + 1) := by
        rw [hS_succ]; field_simp [hS1.ne']; ring
      linarith
    have hsum_step : ∑ k ∈ Finset.Icc 1 (m + 1), f k / S k =
        (∑ k ∈ Finset.Icc 1 m, f k / S k) + f (m + 1) / S (m + 1) := by
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    rw [hsum_step]
    linarith

/-- Harmonic weighted average `harmAvgFrom K f n = (1 / log n) ∑_{k=K}^n f(k) / k` starting at
cutoff index `K`, preserving convergence to `lim_k f(k)` while isolating `θ_K ≤ 1 / 2`. -/
def harmAvgFrom (K : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.log n) * ∑ k ∈ Finset.Icc K n, f k / (k : ℝ)

/-- Comparison between `harmAvgFrom K f n` and `harmAvg f n` for bounded nonnegative `f` (`f ≤ 1`). -/
theorem harmAvgFrom_bounds (K : ℕ) (_hK : 1 ≤ K) {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf1 : ∀ k, f k ≤ 1) (n : ℕ) (hn : 3 ≤ n) :
    harmAvg f n - (K : ℝ) / Real.log n ≤ harmAvgFrom K f n ∧
      harmAvgFrom K f n ≤ harmAvg f n := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold harmAvgFrom harmAvg
  rcases le_or_gt n K with hle | hgt
  · have hsum_diff : ∑ k ∈ Finset.Icc 1 n, f k / (k : ℝ) ≤ (K : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 n, f k / (k : ℝ)
          ≤ ∑ _ ∈ Finset.Icc 1 n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : (1 : ℝ) ≤ k := by
              have := (Finset.mem_Icc.mp hk).1; exact_mod_cast this
            exact div_le_one_of_le₀ ((hf1 k).trans hk1) (by positivity)
        _ = (n : ℝ) := by simp
        _ ≤ (K : ℝ) := by exact_mod_cast hle
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc K n, f k / (k : ℝ) :=
      Finset.sum_nonneg fun k _ => div_nonneg (hf0 k) (Nat.cast_nonneg k)
    have hsub : Finset.Icc K n ⊆ Finset.Icc 1 n := fun k hk => by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    constructor
    · rw [← sub_nonneg]
      have h0 : 0 ≤ (1 / Real.log n) * ∑ k ∈ Finset.Icc K n, f k / (k : ℝ) :=
        mul_nonneg (one_div_pos.mpr hlog_pos).le hnn
      have h1 : (1 / Real.log n) * ∑ k ∈ Finset.Icc 1 n, f k / (k : ℝ) - (K : ℝ) / Real.log n ≤ 0 := by
        rw [one_div_mul_eq_div, ← sub_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog_pos.le
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hlog_pos).le
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        div_nonneg (hf0 k) (Nat.cast_nonneg k)
  · have hsplit : Finset.Icc 1 n = Finset.Icc 1 (K - 1) ∪ Finset.Icc K n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K n) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum_eq := Finset.sum_union hdisj (f := fun k : ℕ => f k / (k : ℝ))
    rw [← hsplit] at hsum_eq
    have hhead_le : ∑ k ∈ Finset.Icc 1 (K - 1), f k / (k : ℝ) ≤ (K : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 (K - 1), f k / (k : ℝ)
          ≤ ∑ _ ∈ Finset.Icc 1 (K - 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : (1 : ℝ) ≤ k := by
              have := (Finset.mem_Icc.mp hk).1; exact_mod_cast this
            exact div_le_one_of_le₀ ((hf1 k).trans hk1) (by positivity)
        _ = ((K - 1 : ℕ) : ℝ) := by simp
        _ ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have hhead_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (K - 1), f k / (k : ℝ) :=
      Finset.sum_nonneg fun k _ => div_nonneg (hf0 k) (Nat.cast_nonneg k)
    constructor
    · rw [hsum_eq, mul_add, one_div_mul_eq_div]
      have hle' := div_le_div_of_nonneg_right hhead_le hlog_pos.le
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hlog_pos).le
      rw [hsum_eq]; linarith

/-- **DCRT (`2020`, `doi:10.5802/ahl.43`) Differential-Inequality Sharpness Dichotomy:**
Given a decreasing-in-radius, increasing-in-intensity connection family `θ : ℕ → ℝ → ℝ`
(`0 ≤ θ n λ ≤ 1`, `θ 0 λ = 1`) satisfying the OSSS differential inequality
`θ' n λ ≥ c₀ * (n / S n λ) * θ n λ * (1 - θ n λ)` (`c₀ > 0`, `S n λ = ∑_{j < n} θ j λ`)
on `[0, Λ]` with asymptotic survival `θ_∞ λ := inf_{n ≥ 1} θ n λ`:
1. **Subcritical Exponential Decay:** for any `0 ≤ λ < λ₁ < λ₂ < λ₃ ≤ Λ` with `θ_∞ λ₃ = 0`,
   `θ n λ` decays **exponentially** in `n` (`∃ C c > 0, ∀ n, θ n λ ≤ C exp (-c n)`), and
   `∑' n, (n : ℝ) * θ n λ < ∞` (`λ_T = λ_c`).
2. **Supercritical Mean-Field Lower Bound:** for any `0 ≤ λ_c < λ ≤ Λ` such that `θ_∞ t > 0`
   on `(λ_c, λ]`, `c₀ * (1 - θ 1 λ) * (λ - λ_c) ≤ θ_∞ λ`. -/
private theorem dcrt20_S_pos (θ : ℕ → ℝ → ℝ) (h0 : ∀ t, θ 0 t = 1)
    (hbounds : ∀ n t, 0 ≤ θ n t ∧ θ n t ≤ 1) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    1 ≤ ∑ j ∈ Finset.range n, θ j t := by
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range n :=
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))
  calc (1 : ℝ) = ∑ j ∈ ({0} : Finset ℕ), θ j t := by simp [h0 t]
    _ ≤ ∑ j ∈ Finset.range n, θ j t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hbounds j t).1

private theorem dcrt20_T_deriv_int {Λ c₀ : ℝ} (hc₀ : 0 < c₀) (θ θ' : ℕ → ℝ → ℝ)
    (h0 : ∀ t, θ 0 t = 1) (hbounds : ∀ n t, 0 ≤ θ n t ∧ θ n t ≤ 1)
    (hmono_n : ∀ {m n} t, m ≤ n → θ n t ≤ θ m t)
    (hmono_t : ∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → θ n s ≤ θ n t)
    (hderiv : ∀ n t, t ∈ Icc 0 Λ → HasDerivAt (θ n) (θ' n t) t)
    (hdiff_ineq : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 Λ,
      c₀ * ((n : ℝ) / ∑ j ∈ Finset.range n, θ j t) * θ n t * (1 - θ n t) ≤ θ' n t) :
    ∀ (K : ℕ) (a b : ℝ) (n : ℕ), 1 ≤ K → 0 ≤ a → a ≤ b → b ≤ Λ → 3 ≤ n →
      c₀ * (1 - θ K b) * (b - a) *
          ((Real.log (∑ j ∈ Finset.range (n + 1), θ j a) - (K : ℝ)) / Real.log n) ≤
        harmAvgFrom K (fun k => θ k b) n - harmAvgFrom K (fun k => θ k a) n := by
  let S : ℕ → ℝ → ℝ := fun n t => ∑ j ∈ Finset.range n, θ j t
  have hS_pos : ∀ n : ℕ, 1 ≤ n → ∀ t, 1 ≤ S n t := dcrt20_S_pos θ h0 hbounds
  have hS_mono_t : ∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → S n s ≤ S n t := fun n s t hs hst ht =>
    Finset.sum_le_sum fun j _ => hmono_t j hs hst ht
  intro K a b n hK ha hab hb hn3
  let Tn : ℝ → ℝ := fun t => harmAvgFrom K (fun k => θ k t) n
  let Tn' : ℝ → ℝ := fun t => (1 / Real.log n) * ∑ k ∈ Finset.Icc K n, θ' k t / (k : ℝ)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hHasDeriv : ∀ t ∈ Icc a b, HasDerivAt Tn (Tn' t) t := fun t ht => by
    have htΛ : t ∈ Icc 0 Λ := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.Icc K n, θ k x / (k : ℝ))
        (∑ k ∈ Finset.Icc K n, θ' k t / (k : ℝ)) t := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hderiv k t htΛ).div_const (k : ℝ)
    exact hsum.const_mul (1 / Real.log n)
  have hslope : ∀ t ∈ Icc a b,
      c₀ * (1 - θ K b) * ((Real.log (S (n + 1) a) - (K : ℝ)) / Real.log n) ≤ Tn' t := by
    intro t ht
    have htΛ : t ∈ Icc 0 Λ := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hsum_ge : c₀ * (1 - θ K b) * ∑ k ∈ Finset.Icc K n, θ k t / S k t ≤
        ∑ k ∈ Finset.Icc K n, θ' k t / (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkK : K ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : 1 ≤ k := hK.trans hkK
      have hdi := hdiff_ineq k hk1 t htΛ
      have h1_le : 1 - θ K b ≤ 1 - θ k t := by
        have hktK : θ k t ≤ θ K t := hmono_n t hkK
        have hKtb : θ K t ≤ θ K b := hmono_t K htΛ.1 ht.2 hb
        linarith
      have hk_pos : (0 : ℝ) < k := by positivity
      have hS_pos_k : 0 < S k t := by linarith [hS_pos k hk1 t]
      have hdiv : c₀ * (1 - θ K b) * (θ k t / S k t) ≤
          c₀ * ((k : ℝ) / S k t) * θ k t * (1 - θ k t) / (k : ℝ) := by
        have hmul : c₀ * (θ k t / S k t) * (1 - θ K b) ≤
            c₀ * (θ k t / S k t) * (1 - θ k t) :=
          mul_le_mul_of_nonneg_left h1_le
            (mul_nonneg hc₀.le (div_nonneg (hbounds k t).1 hS_pos_k.le))
        have heq1 : c₀ * ((k : ℝ) / S k t) * θ k t * (1 - θ k t) / (k : ℝ) =
            c₀ * (θ k t / S k t) * (1 - θ k t) := by
          field_simp [hk_pos.ne', hS_pos_k.ne']
        rw [heq1]
        linarith [show c₀ * (1 - θ K b) * (θ k t / S k t) = c₀ * (θ k t / S k t) * (1 - θ K b) by
          ring]
      have hdi_div := div_le_div_of_nonneg_right hdi hk_pos.le
      exact hdiv.trans hdi_div
    have htele : Real.log (S (n + 1) t) ≤ ∑ k ∈ Finset.Icc 1 n, θ k t / S k t :=
      dcrt20_log_sum_telescope (fun j => θ j t) (h0 t) (fun j => (hbounds j t).1) n
    have hhead_le : ∑ k ∈ Finset.Icc 1 (K - 1), θ k t / S k t ≤ (K : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 (K - 1), θ k t / S k t
          ≤ ∑ _ ∈ Finset.Icc 1 (K - 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hSk : 1 ≤ S k t := hS_pos k hk1 t
            exact div_le_one_of_le₀ ((hbounds k t).2.trans hSk) (by linarith)
        _ = ((K - 1 : ℕ) : ℝ) := by simp
        _ ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have htail_ge : Real.log (S (n + 1) t) - (K : ℝ) ≤ ∑ k ∈ Finset.Icc K n, θ k t / S k t := by
      rcases le_or_gt K n with _hKn | _hnK
      · have hsplit : Finset.Icc 1 n = Finset.Icc 1 (K - 1) ∪ Finset.Icc K n := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K n) :=
          Finset.disjoint_left.mpr fun k h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
        have hsum_eq := Finset.sum_union hdisj (f := fun k : ℕ => θ k t / S k t)
        rw [← hsplit] at hsum_eq
        linarith
      · have hsub_Icc : Finset.Icc 1 n ⊆ Finset.Icc 1 (K - 1) := fun k hk => by
          simp only [Finset.mem_Icc] at hk ⊢; omega
        have h1n_le_K : ∑ k ∈ Finset.Icc 1 n, θ k t / S k t ≤ (K : ℝ) := by
          calc ∑ k ∈ Finset.Icc 1 n, θ k t / S k t
              ≤ ∑ k ∈ Finset.Icc 1 (K - 1), θ k t / S k t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun k hk _ => by
                  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                  exact div_nonneg (hbounds k t).1 (by linarith [hS_pos k hk1 t])
            _ ≤ (K : ℝ) := hhead_le
        have hnn : 0 ≤ ∑ k ∈ Finset.Icc K n, θ k t / S k t :=
          Finset.sum_nonneg fun k hk => by
            have hk1 : 1 ≤ k := hK.trans (Finset.mem_Icc.mp hk).1
            exact div_nonneg (hbounds k t).1 (by linarith [hS_pos k hk1 t])
        linarith
    have hlogS : Real.log (S (n + 1) a) ≤ Real.log (S (n + 1) t) := by
      have hSa_pos : 0 < S (n + 1) a := by linarith [hS_pos (n + 1) (by omega) a]
      exact Real.log_le_log hSa_pos (hS_mono_t (n + 1) ha ht.1 htΛ.2)
    have hc1_nn : 0 ≤ c₀ * (1 - θ K b) := mul_nonneg hc₀.le (by linarith [(hbounds K b).2])
    have hcomb : c₀ * (1 - θ K b) * (Real.log (S (n + 1) a) - (K : ℝ)) ≤
        ∑ k ∈ Finset.Icc K n, θ' k t / (k : ℝ) :=
      calc c₀ * (1 - θ K b) * (Real.log (S (n + 1) a) - (K : ℝ))
          ≤ c₀ * (1 - θ K b) * (Real.log (S (n + 1) t) - (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc1_nn
        _ ≤ c₀ * (1 - θ K b) * ∑ k ∈ Finset.Icc K n, θ k t / S k t :=
            mul_le_mul_of_nonneg_left htail_ge hc1_nn
        _ ≤ ∑ k ∈ Finset.Icc K n, θ' k t / (k : ℝ) := hsum_ge
    have hdiv_log := mul_le_mul_of_nonneg_left hcomb (one_div_pos.mpr hlog_pos).le
    dsimp [Tn']
    linarith [show (1 / Real.log n) * (c₀ * (1 - θ K b) * (Real.log (S (n + 1) a) - (K : ℝ))) =
      c₀ * (1 - θ K b) * ((Real.log (S (n + 1) a) - (K : ℝ)) / Real.log n) by ring]
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
    (fun t ht => (hHasDeriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hHasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hHasDeriv t (interior_subset ht)).deriv]
      exact hslope t (interior_subset ht))
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  have hrew : c₀ * (1 - θ K b) * (b - a) * ((Real.log (S (n + 1) a) - (K : ℝ)) / Real.log n) =
      c₀ * (1 - θ K b) * ((Real.log (S (n + 1) a) - (K : ℝ)) / Real.log n) * (b - a) := by
    ring
  rw [hrew]
  exact hmvt

private theorem dcrt20_exp_from_S {Λ c₀ : ℝ} (hc₀ : 0 < c₀) (θ θ' : ℕ → ℝ → ℝ)
    (h0 : ∀ t, θ 0 t = 1) (hbounds : ∀ n t, 0 ≤ θ n t ∧ θ n t ≤ 1)
    (hmono_t : ∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → θ n s ≤ θ n t)
    (hderiv : ∀ n t, t ∈ Icc 0 Λ → HasDerivAt (θ n) (θ' n t) t)
    (hdiff_ineq : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 Λ,
      c₀ * ((n : ℝ) / ∑ j ∈ Finset.range n, θ j t) * θ n t * (1 - θ n t) ≤ θ' n t) :
    ∀ {a b : ℝ} {n : ℕ}, 0 ≤ a → a < b → b ≤ Λ → 1 ≤ n → θ n b ≤ 1 / 2 →
      θ n a ≤ (1 / 2 : ℝ) *
        Real.exp (- (c₀ / 2) * (b - a) * ((n : ℝ) / ∑ j ∈ Finset.range n, θ j b)) := by
  let S : ℕ → ℝ → ℝ := fun n t => ∑ j ∈ Finset.range n, θ j t
  have hS_pos : ∀ n : ℕ, 1 ≤ n → ∀ t, 1 ≤ S n t := dcrt20_S_pos θ h0 hbounds
  have hS_mono_t : ∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → S n s ≤ S n t := fun n s t hs hst ht =>
    Finset.sum_le_sum fun j _ => hmono_t j hs hst ht
  intro a b n ha hab hb hn1 hhalf
  rcases eq_or_lt_of_le (hbounds n a).1 with hza | hpa
  · rw [← hza]; positivity
  · have hθ_pos_on : ∀ t ∈ Icc a b, 0 < θ n t := fun t ht =>
      lt_of_lt_of_le hpa (hmono_t n ha ht.1 (ht.2.trans hb))
    have hθ_half_on : ∀ t ∈ Icc a b, θ n t ≤ 1 / 2 := fun t ht =>
      (hmono_t n (ha.trans ht.1) ht.2 hb).trans hhalf
    let Ln : ℝ → ℝ := fun t => Real.log (θ n t)
    let Ln' : ℝ → ℝ := fun t => θ' n t / θ n t
    have hHasDeriv : ∀ t ∈ Icc a b, HasDerivAt Ln (Ln' t) t := fun t ht =>
      (hderiv n t ⟨ha.trans ht.1, ht.2.trans hb⟩).log (hθ_pos_on t ht).ne'
    have hslope : ∀ t ∈ Icc a b, (c₀ / 2) * ((n : ℝ) / S n b) ≤ Ln' t := fun t ht => by
      have htΛ : t ∈ Icc 0 Λ := ⟨ha.trans ht.1, ht.2.trans hb⟩
      have hdi := hdiff_ineq n hn1 t htΛ
      have hpt := hθ_pos_on t ht
      have h1m : 1 / 2 ≤ 1 - θ n t := by linarith [hθ_half_on t ht]
      have hSt_pos : 0 < S n t := by linarith [hS_pos n hn1 t]
      have hSt_le : S n t ≤ S n b := hS_mono_t n htΛ.1 ht.2 hb
      have hfrac : (n : ℝ) / S n b ≤ (n : ℝ) / S n t :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) hSt_pos hSt_le
      have hdiv : c₀ * ((n : ℝ) / S n t) * (1 - θ n t) ≤ θ' n t / θ n t := by
        rw [le_div_iff₀ hpt]
        linarith
      have h1 : (c₀ / 2) * ((n : ℝ) / S n b) ≤ c₀ * ((n : ℝ) / S n t) * (1 - θ n t) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) / S n t := div_nonneg (Nat.cast_nonneg n) hSt_pos.le
        calc (c₀ / 2) * ((n : ℝ) / S n b) ≤ (c₀ / 2) * ((n : ℝ) / S n t) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = c₀ * ((n : ℝ) / S n t) * (1 / 2) := by ring
          _ ≤ c₀ * ((n : ℝ) / S n t) * (1 - θ n t) :=
              mul_le_mul_of_nonneg_left h1m (mul_nonneg hc₀.le hn_nn)
      exact h1.trans hdiv
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
      (fun t ht => (hHasDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hHasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hHasDeriv t (interior_subset ht)).deriv]
        exact hslope t (interior_subset ht))
      a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) hab.le
    dsimp [Ln] at hmvt
    have hlog_le : Real.log (θ n a) ≤
        Real.log (1 / 2 : ℝ) - (c₀ / 2) * ((n : ℝ) / S n b) * (b - a) := by
      have hlb : Real.log (θ n b) ≤ Real.log (1 / 2 : ℝ) :=
        Real.log_le_log (hθ_pos_on b (right_mem_Icc.mpr hab.le)) hhalf
      linarith
    have hlog_rew : Real.log (1 / 2 : ℝ) - (c₀ / 2) * ((n : ℝ) / S n b) * (b - a) =
        Real.log ((1 / 2 : ℝ) * Real.exp (- (c₀ / 2) * (b - a) * ((n : ℝ) / S n b))) := by
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      ring
    rw [hlog_rew] at hlog_le
    exact (Real.log_le_log_iff hpa (by positivity)).mp hlog_le

private theorem dcrt20_exp_sqrt_summable (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n)
    {α : ℝ} (hα_pos : 0 < α) {N₂ : ℕ} (_hN₂ : 1 ≤ N₂)
    (hdecay : ∀ n : ℕ, N₂ ≤ n → f n ≤ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt n)) :
    Summable f := by
  let C_tail : ℝ := 12 / α ^ 4
  have hnat2 : Summable (fun n : ℕ => C_tail * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C_tail
  have hcomp : ∀ n : ℕ, N₂ ≤ n → f n ≤ C_tail * (1 / (n : ℝ) ^ 2) := fun n hn => by
    have h1 := hdecay n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le _hN₂ hn)
    have hfac := Real.pow_div_factorial_le_exp (x := α * Real.sqrt n) (by positivity) 4
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    have h4 : (α * Real.sqrt n) ^ 4 / (Nat.factorial 4 : ℝ) = α ^ 4 * (n : ℝ) ^ 2 / 24 := by
      have hsq : (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 := by
        calc (Real.sqrt n) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      rw [mul_pow, hsq, hf4]
    rw [h4] at hfac
    have hexp_inv : Real.exp (-α * Real.sqrt n) ≤ 24 / (α ^ 4 * (n : ℝ) ^ 2) := by
      rw [show -α * Real.sqrt n = -(α * Real.sqrt n) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hden : 0 < α ^ 4 * (n : ℝ) ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_right hfac (inv_nonneg.mpr hden.le)
      have hcancel : (α ^ 4 * (n : ℝ) ^ 2 / 24) * (α ^ 4 * (n : ℝ) ^ 2)⁻¹ = 1 / 24 := by
        field_simp [hden.ne']
      have hmul24 : (24 : ℝ) * (1 / 24) ≤ (24 : ℝ) * (Real.exp (α * Real.sqrt n) *
          (α ^ 4 * (n : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (hcancel ▸ hm) (by norm_num)
      linarith [show (24 : ℝ) * (Real.exp (α * Real.sqrt n) * (α ^ 4 * (n : ℝ) ^ 2)⁻¹) =
        Real.exp (α * Real.sqrt n) * (24 / (α ^ 4 * (n : ℝ) ^ 2)) by ring]
    calc f n ≤ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt n) := h1
      _ ≤ (1 / 2 : ℝ) * (24 / (α ^ 4 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
      _ = C_tail * (1 / (n : ℝ) ^ 2) := by dsimp [C_tail]; ring
  have hsumm_shift : Summable (fun k : ℕ => f (k + N₂)) :=
    Summable.of_nonneg_of_le (fun k => hf_nn _)
      (fun k => hcomp (k + N₂) (Nat.le_add_left N₂ k))
      ((summable_nat_add_iff N₂).mpr hnat2)
  exact (summable_nat_add_iff N₂).mp hsumm_shift

private theorem dcrt20_subcritical_exp_decay {Λ c₀ : ℝ} (hc₀ : 0 < c₀)
    (θ θ' : ℕ → ℝ → ℝ)
    (h0 : ∀ t, θ 0 t = 1)
    (hbounds : ∀ n t, 0 ≤ θ n t ∧ θ n t ≤ 1)
    (hmono_n : ∀ {m n} t, m ≤ n → θ n t ≤ θ m t)
    (hmono_t : ∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → θ n s ≤ θ n t)
    (hderiv : ∀ n t, t ∈ Icc 0 Λ → HasDerivAt (θ n) (θ' n t) t)
    (hdiff_ineq : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 Λ,
      c₀ * ((n : ℝ) / ∑ j ∈ Finset.range n, θ j t) * θ n t * (1 - θ n t) ≤ θ' n t)
    (θ_inf : ℝ → ℝ)
    (hinf_lim : ∀ t ∈ Icc 0 Λ, Tendsto (fun n : ℕ => θ n t) atTop (nhds (θ_inf t))) :
    ∀ lam lam₁ lam₂ lam₃ : ℝ,
      0 ≤ lam → lam < lam₁ → lam₁ < lam₂ → lam₂ < lam₃ → lam₃ ≤ Λ →
      θ_inf lam₃ = 0 →
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, θ n lam ≤ C * Real.exp (-c * n)) := by
  let S : ℕ → ℝ → ℝ := fun n t => ∑ j ∈ Finset.range n, θ j t
  have hS_pos : ∀ n : ℕ, 1 ≤ n → ∀ t, 1 ≤ S n t := dcrt20_S_pos θ h0 hbounds
  have hS_mono_n : ∀ {m n : ℕ} (t : ℝ), m ≤ n → S m t ≤ S n t := fun {m n} t hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun j _ _ => (hbounds j t).1
  have hT_deriv_int := dcrt20_T_deriv_int hc₀ θ θ' h0 hbounds hmono_n hmono_t hderiv hdiff_ineq
  have hexp_from_S := @dcrt20_exp_from_S Λ c₀ hc₀ θ θ' h0 hbounds hmono_t hderiv hdiff_ineq
  intro lam lam₁ lam₂ lam₃ hlam h01 h12 h23 h3Λ hθ3
  have hlam3_cc : lam₃ ∈ Icc 0 Λ := ⟨by linarith, h3Λ⟩
  have hlim3 := hinf_lim lam₃ hlam3_cc
  rw [hθ3] at hlim3
  rcases (Metric.tendsto_atTop.mp hlim3) (1 / 2) (by norm_num) with ⟨K₀, hK₀⟩
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hθK_half : θ K lam₃ ≤ 1 / 2 := by
    have h := hK₀ K (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbounds K lam₃).1] at h
    exact h.le
  have hθn_half_2 : ∀ n : ℕ, K ≤ n → θ n lam₂ ≤ 1 / 2 := fun n hn =>
    calc θ n lam₂ ≤ θ K lam₂ := hmono_n lam₂ hn
      _ ≤ θ K lam₃ := hmono_t K (by linarith) h23.le h3Λ
      _ ≤ 1 / 2 := hθK_half
  have hθn_half_1 : ∀ n : ℕ, K ≤ n → θ n lam₁ ≤ 1 / 2 := fun n hn =>
    calc θ n lam₁ ≤ θ n lam₂ := hmono_t n (by linarith) h12.le (by linarith)
      _ ≤ 1 / 2 := hθn_half_2 n hn
  have hT3_lim : Tendsto (fun n : ℕ => harmAvg (fun k => θ k lam₃) n) atTop (nhds 0) :=
    harmAvg_tendsto_of_tendsto hlim3
  have hS2_bound_ev : ∀ᶠ n : ℕ in atTop, S (n + 1) lam₂ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    let δ : ℝ := (c₀ / 2) * (lam₃ - lam₂)
    have hδ_pos : 0 < δ := by positivity
    have hT_sub : ∀ n : ℕ, 3 ≤ n →
        δ * ((Real.log (S (n + 1) lam₂) - (K : ℝ)) / Real.log n) ≤
          harmAvg (fun k => θ k lam₃) n := by
      intro n hn3
      have hstep := hT_deriv_int K lam₂ lam₃ n hK1 (by linarith) h23.le h3Λ hn3
      have hc1 : 1 / 2 ≤ 1 - θ K lam₃ := by linarith
      have hb := harmAvgFrom_bounds K hK1 (fun k => (hbounds k lam₃).1)
        (fun k => (hbounds k lam₃).2) n hn3
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have ha_nn : 0 ≤ harmAvgFrom K (fun k => θ k lam₂) n := by
        unfold harmAvgFrom
        exact mul_nonneg (one_div_pos.mpr hlog_pos).le
          (Finset.sum_nonneg fun k _ => div_nonneg (hbounds k lam₂).1 (Nat.cast_nonneg k))
      by_cases hnum : 0 ≤ Real.log (S (n + 1) lam₂) - (K : ℝ)
      · have hmul1 : δ * ((Real.log (S (n + 1) lam₂) - (K : ℝ)) / Real.log n) ≤
            c₀ * (1 - θ K lam₃) * (lam₃ - lam₂) *
              ((Real.log (S (n + 1) lam₂) - (K : ℝ)) / Real.log n) := by
          have hdiv_nn : 0 ≤ (Real.log (S (n + 1) lam₂) - (K : ℝ)) / Real.log n :=
            div_nonneg hnum hlog_pos.le
          have hcoef : δ ≤ c₀ * (1 - θ K lam₃) * (lam₃ - lam₂) := by
            dsimp [δ]
            have h1 := mul_le_mul_of_nonneg_left hc1 hc₀.le
            have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ lam₃ - lam₂)
            linarith
          exact mul_le_mul_of_nonneg_right hcoef hdiv_nn
        linarith [hb.2]
      · rw [not_le] at hnum
        have hdiv_neg : (Real.log (S (n + 1) lam₂) - (K : ℝ)) / Real.log n ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum.le hlog_pos.le
        have hlhs_le : δ * ((Real.log (S (n + 1) lam₂) - (K : ℝ)) / Real.log n) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hδ_pos.le hdiv_neg
        have hrhs_nn : 0 ≤ harmAvg (fun k => θ k lam₃) n := by
          unfold harmAvg
          exact mul_nonneg (one_div_pos.mpr hlog_pos).le
            (Finset.sum_nonneg fun k _ => div_nonneg (hbounds k lam₃).1 (Nat.cast_nonneg k))
        exact hlhs_le.trans hrhs_nn
    have hK_lim : Tendsto (fun n : ℕ => (K : ℝ) / Real.log n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsmall : ∀ᶠ n : ℕ in atTop,
        harmAvg (fun k => θ k lam₃) n < δ / 4 ∧ (K : ℝ) / Real.log n < 1 / 4 :=
      (hT3_lim.eventually (gt_mem_nhds (by positivity))).and
        (hK_lim.eventually (gt_mem_nhds (by norm_num)))
    filter_upwards [Filter.eventually_ge_atTop 3, hsmall] with n hn3 ⟨hTlt, hKlt⟩
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hstep := hT_sub n hn3
    have hquot : (Real.log (S (n + 1) lam₂) - (K : ℝ)) / Real.log n < 1 / 4 := by
      by_contra hge
      rw [not_lt] at hge
      have hm := mul_le_mul_of_nonneg_left hge hδ_pos.le
      linarith
    have hlog_le : Real.log (S (n + 1) lam₂) ≤ (1 / 2 : ℝ) * Real.log n := by
      have : Real.log (S (n + 1) lam₂) / Real.log n - (K : ℝ) / Real.log n < 1 / 4 := by
        rw [← sub_div]; exact hquot
      have hle12 : Real.log (S (n + 1) lam₂) / Real.log n ≤ 1 / 2 := by linarith
      exact (div_le_iff₀ hlog_pos).mp hle12
    have hSa_pos : 0 < S (n + 1) lam₂ := by linarith [hS_pos (n + 1) (by omega) lam₂]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hrew : (1 / 2 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [Real.log_rpow hn_pos]
    rw [hrew] at hlog_le
    exact (Real.log_le_log_iff hSa_pos (Real.rpow_pos_of_pos hn_pos _)).mp hlog_le
  rcases Filter.eventually_atTop.mp hS2_bound_ev with ⟨N₁, hN₁⟩
  let N₂ : ℕ := max (max N₁ K) 3
  let α : ℝ := (c₀ / 2) * (lam₂ - lam₁)
  have hα_pos : 0 < α := by positivity
  have hθ1_decay : ∀ n : ℕ, N₂ ≤ n → θ n lam₁ ≤ (1 / 2 : ℝ) * Real.exp (-α * Real.sqrt n) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hnK : K ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hSn_le : S n lam₂ ≤ Real.sqrt n := by
      have hS1 := hN₁ n hnN1
      have hSn_n1 : S n lam₂ ≤ S (n + 1) lam₂ := hS_mono_n lam₂ (Nat.le_succ n)
      rw [← Real.sqrt_eq_rpow] at hS1
      exact hSn_n1.trans hS1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hfrac : Real.sqrt n ≤ (n : ℝ) / S n lam₂ := by
      have hS_pos_n : 0 < S n lam₂ := by linarith [hS_pos n hn1 lam₂]
      rw [le_div_iff₀ hS_pos_n]
      calc Real.sqrt n * S n lam₂ ≤ Real.sqrt n * Real.sqrt n :=
            mul_le_mul_of_nonneg_left hSn_le hsqrt_pos.le
        _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hexp := hexp_from_S (a := lam₁) (b := lam₂) (by linarith) h12 (by linarith) hn1
      (hθn_half_2 n hnK)
    have hpow_le : - (c₀ / 2) * (lam₂ - lam₁) * ((n : ℝ) / S n lam₂) ≤ -α * Real.sqrt n := by
      rw [show -(c₀ / 2) * (lam₂ - lam₁) * ((n : ℝ) / S n lam₂) = -α * ((n : ℝ) / S n lam₂) by
        dsimp [α]; ring]
      exact mul_le_mul_of_nonpos_left hfrac (by linarith)
    exact hexp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow_le) (by norm_num))
  have hsum1 : Summable (fun n : ℕ => θ n lam₁) :=
    dcrt20_exp_sqrt_summable (fun n => θ n lam₁) (fun n => (hbounds n lam₁).1)
      hα_pos (by omega) hθ1_decay
  obtain ⟨M, hM_pos, hS1_le⟩ : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, S n lam₁ ≤ M := by
    refine ⟨(∑' n : ℕ, θ n lam₁) + 1, ?_, fun n => ?_⟩
    · have hts : 0 ≤ ∑' n : ℕ, θ n lam₁ := tsum_nonneg fun n => (hbounds n lam₁).1
      linarith
    · have hpart := hsum1.sum_le_tsum (Finset.range n) fun j _ => (hbounds j lam₁).1
      exact hpart.trans (le_add_of_nonneg_right zero_le_one)
  let c : ℝ := (c₀ / 2) * (lam₁ - lam) / M
  have hc_pos : 0 < c := by positivity
  let C : ℝ := max (1 / 2 : ℝ) (Real.exp (c * K))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, c, hC_pos, hc_pos, fun n => ?_⟩
  by_cases hnK : K ≤ n
  · have hn1 : 1 ≤ n := hK1.trans hnK
    have hexp := hexp_from_S (a := lam) (b := lam₁) hlam h01 (by linarith) hn1 (hθn_half_1 n hnK)
    have hS_pos_n : 0 < S n lam₁ := by linarith [hS_pos n hn1 lam₁]
    have hfrac : (n : ℝ) / M ≤ (n : ℝ) / S n lam₁ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hS_pos_n (hS1_le n)
    have hpow : -(c₀ / 2) * (lam₁ - lam) * ((n : ℝ) / S n lam₁) ≤ -c * n := by
      have h1 : c * n ≤ (c₀ / 2) * (lam₁ - lam) * ((n : ℝ) / S n lam₁) := by
        calc c * (n : ℝ)
            = ((c₀ / 2) * (lam₁ - lam)) * ((n : ℝ) / M) := by dsimp [c]; ring
          _ ≤ ((c₀ / 2) * (lam₁ - lam)) * ((n : ℝ) / S n lam₁) :=
              mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by positivity) (by linarith))
      linarith
    calc θ n lam ≤ (1 / 2 : ℝ) * Real.exp (-(c₀ / 2) * (lam₁ - lam) * ((n : ℝ) / S n lam₁)) := hexp
      _ ≤ (1 / 2 : ℝ) * Real.exp (-c * n) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (by norm_num)
      _ ≤ C * Real.exp (-c * n) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · rw [not_le] at hnK
    have hle_exp : 1 ≤ Real.exp (c * K) * Real.exp (-c * n) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hcn : (n : ℝ) ≤ K := by exact_mod_cast hnK.le
      nlinarith [hc_pos]
    calc θ n lam ≤ 1 := (hbounds n lam).2
      _ ≤ Real.exp (c * K) * Real.exp (-c * n) := hle_exp
      _ ≤ C * Real.exp (-c * n) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem dcrt20_supercritical_linear_lb {Λ c₀ : ℝ} (hc₀ : 0 < c₀)
    (θ θ' : ℕ → ℝ → ℝ)
    (h0 : ∀ t, θ 0 t = 1)
    (hbounds : ∀ n t, 0 ≤ θ n t ∧ θ n t ≤ 1)
    (hmono_n : ∀ {m n} t, m ≤ n → θ n t ≤ θ m t)
    (hmono_t : ∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → θ n s ≤ θ n t)
    (hderiv : ∀ n t, t ∈ Icc 0 Λ → HasDerivAt (θ n) (θ' n t) t)
    (hdiff_ineq : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 Λ,
      c₀ * ((n : ℝ) / ∑ j ∈ Finset.range n, θ j t) * θ n t * (1 - θ n t) ≤ θ' n t)
    (θ_inf : ℝ → ℝ)
    (hinf_lim : ∀ t ∈ Icc 0 Λ, Tendsto (fun n : ℕ => θ n t) atTop (nhds (θ_inf t)))
    (hinf_le : ∀ n t, t ∈ Icc 0 Λ → θ_inf t ≤ θ n t) :
    ∀ lam_c lam : ℝ, 0 ≤ lam_c → lam_c < lam → lam ≤ Λ →
      (∀ t, lam_c < t → t ≤ lam → 0 < θ_inf t) →
      c₀ * (1 - θ 1 lam) * (lam - lam_c) ≤ θ_inf lam := by
  let S : ℕ → ℝ → ℝ := fun n t => ∑ j ∈ Finset.range n, θ j t
  have hT_deriv_int := dcrt20_T_deriv_int hc₀ θ θ' h0 hbounds hmono_n hmono_t hderiv hdiff_ineq
  intro lam_c lam hlc hlt hlamΛ hpos_inf
  by_cases h1 : θ 1 lam = 1
  · rw [h1, sub_self, mul_zero, zero_mul]
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hinf_lim lam ⟨by linarith, hlamΛ⟩)
      fun n => (hbounds n lam).1
  · have heps : ∀ k : ℕ, 1 / ((k : ℝ) + 1) < lam - lam_c →
        c₀ * (1 - θ 1 lam) * (lam - (lam_c + 1 / ((k : ℝ) + 1))) ≤ θ_inf lam := by
      intro k hk_lt
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      let a : ℝ := lam_c + ε
      have hε : 0 < ε := by positivity
      have ha0 : 0 ≤ a := by linarith
      have hab : a ≤ lam := by linarith
      have hlim_T : Tendsto (fun n : ℕ => harmAvgFrom 1 (fun j => θ j lam) n) atTop
          (nhds (θ_inf lam)) := by
        have heq : harmAvgFrom 1 (fun j => θ j lam) = harmAvg (fun j => θ j lam) := rfl
        rw [heq]
        exact harmAvg_tendsto_of_tendsto (hinf_lim lam ⟨by linarith, hlamΛ⟩)
      have hlim_Ta : Tendsto (fun n : ℕ => harmAvgFrom 1 (fun j => θ j a) n) atTop
          (nhds (θ_inf a)) := by
        have heq : harmAvgFrom 1 (fun j => θ j a) = harmAvg (fun j => θ j a) := rfl
        rw [heq]
        exact harmAvg_tendsto_of_tendsto (hinf_lim a ⟨ha0, hab.trans hlamΛ⟩)
      have hSa_lb : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * θ_inf a ≤ S (n + 1) a := fun n _ => by
        have hsub : Finset.range n ⊆ Finset.range (n + 1) := Finset.range_mono (Nat.le_succ n)
        calc (n : ℝ) * θ_inf a = ∑ _ ∈ Finset.range n, θ_inf a := by simp
          _ ≤ ∑ j ∈ Finset.range n, θ j a :=
            Finset.sum_le_sum fun j _ => hinf_le j a ⟨ha0, hab.trans hlamΛ⟩
          _ ≤ ∑ j ∈ Finset.range (n + 1), θ j a :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hbounds j a).1
      have hθa_pos : 0 < θ_inf a := hpos_inf a (by linarith) hab
      have hlog_ratio : Tendsto (fun n : ℕ =>
          (Real.log (S (n + 1) a) - 1) / Real.log n) atTop (nhds 1) := by
        have h1_ev : ∀ᶠ n : ℕ in atTop,
            (Real.log n + Real.log (θ_inf a) - 1) / Real.log n ≤
              (Real.log (S (n + 1) a) - 1) / Real.log n ∧
            (Real.log (S (n + 1) a) - 1) / Real.log n ≤
              (Real.log ((n : ℝ) + 1) - 1) / Real.log n := by
          filter_upwards [Filter.eventually_ge_atTop 3] with n hn
          have hn_pos : (0 : ℝ) < n := by positivity
          have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hSa_pos : 0 < (n : ℝ) * θ_inf a := mul_pos hn_pos hθa_pos
          have hSa_le_n1 : S (n + 1) a ≤ (n : ℝ) + 1 := by
            calc S (n + 1) a ≤ ∑ _ ∈ Finset.range (n + 1), (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ => (hbounds j a).2
              _ = (n : ℝ) + 1 := by simp
          constructor
          · have hl : Real.log ((n : ℝ) * θ_inf a) ≤ Real.log (S (n + 1) a) :=
              Real.log_le_log hSa_pos (hSa_lb n (by omega))
            rw [Real.log_mul hn_pos.ne' hθa_pos.ne'] at hl
            exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
          · have hl : Real.log (S (n + 1) a) ≤ Real.log ((n : ℝ) + 1) :=
              Real.log_le_log (lt_of_lt_of_le hSa_pos (hSa_lb n (by omega))) hSa_le_n1
            exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
        have hlim_lo : Tendsto (fun n : ℕ =>
            (Real.log n + Real.log (θ_inf a) - 1) / Real.log n) atTop (nhds 1) := by
          have hdiv0 : Tendsto (fun n : ℕ => (Real.log (θ_inf a) - 1) / Real.log n)
              atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
          have h1p0 : Tendsto (fun n : ℕ => (1 : ℝ) + (Real.log (θ_inf a) - 1) / Real.log n)
              atTop (nhds 1) := by
            simpa using tendsto_const_nhds.add hdiv0
          refine h1p0.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 3] with n hn
          have hl : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
          field_simp [hl]; ring
        have hlim_hi : Tendsto (fun n : ℕ =>
            (Real.log ((n : ℝ) + 1) - 1) / Real.log n) atTop (nhds 1) := by
          have htop0 : Tendsto (fun n : ℕ => 1 + (1 / (n : ℝ) - 1) / Real.log n)
              atTop (nhds 1) := by
            have h1t : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) - 1) atTop (nhds (0 - 1)) :=
              (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
            have h2t : Tendsto (fun n : ℕ => (1 / (n : ℝ) - 1) / Real.log n) atTop (nhds 0) :=
              h1t.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
            simpa using tendsto_const_nhds.add h2t
          have hsub : Tendsto (fun n : ℕ => 1 - 1 / Real.log n) atTop (nhds 1) := by
            have hd := tendsto_const_nhds.div_atTop
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (a := (1 : ℝ))
            simpa using tendsto_const_nhds.sub hd
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub htop0 ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
            have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have h1 := Real.log_le_log (by positivity) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
            have hrew : 1 - 1 / Real.log n = (Real.log n - 1) / Real.log n := by
              field_simp [hlog_pos.ne']
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
          · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
            have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hstep := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / (n : ℝ)) (by positivity)
            rw [Real.log_div (by positivity) (by positivity)] at hstep
            have hdiv : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
            have heq : (1 + (1 / (n : ℝ) - 1) / Real.log n) * Real.log n =
                Real.log n + 1 / (n : ℝ) - 1 := by
              field_simp [hlog_pos.ne']
              ring
            rw [div_le_iff₀ hlog_pos]
            linarith
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
          (h1_ev.mono fun _ h => h.1) (h1_ev.mono fun _ h => h.2)
      have hLHS_lim : Tendsto (fun n : ℕ =>
          c₀ * (1 - θ 1 lam) * (lam - a) * ((Real.log (S (n + 1) a) - 1) / Real.log n))
          atTop (nhds (c₀ * (1 - θ 1 lam) * (lam - a) * 1)) :=
        hlog_ratio.const_mul _
      have hRHS_lim : Tendsto (fun n : ℕ =>
          harmAvgFrom 1 (fun j => θ j lam) n - harmAvgFrom 1 (fun j => θ j a) n)
          atTop (nhds (θ_inf lam - θ_inf a)) := hlim_T.sub hlim_Ta
      have hdiff_lim : c₀ * (1 - θ 1 lam) * (lam - a) * 1 ≤ θ_inf lam - θ_inf a := by
        refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim ?_
        filter_upwards [Filter.eventually_ge_atTop 3] with n hn
        simpa using hT_deriv_int 1 a lam n le_rfl ha0 hab hlamΛ hn
      linarith
    have hseq_lim : Tendsto (fun k : ℕ =>
        c₀ * (1 - θ 1 lam) * (lam - (lam_c + 1 / ((k : ℝ) + 1))))
        atTop (nhds (c₀ * (1 - θ 1 lam) * (lam - lam_c))) := by
      have h1k : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub : Tendsto (fun k : ℕ => lam - (lam_c + 1 / ((k : ℝ) + 1)))
          atTop (nhds (lam - lam_c)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.add h1k)
      exact hsub.const_mul _
    refine le_of_tendsto hseq_lim ?_
    have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < lam - lam_c := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with k hk
    exact heps k hk

/-- Duminil-Copin–Raoufi–Tassion (2020) (`doi:10.5802/ahl.43`) sharpness dichotomy
for any differentiable monotonic family `θ n : [0, Λ] → [0, 1]` satisfying the
continuum-OSSS differential inequality `(n / ∑_{j<n} θ_j(λ)) θ_n(λ) (1 - θ_n(λ)) ≤ θ'_n(λ)`:
exponential decay `θ_n(λ) ≤ C exp(-c n)` throughout the subcritical phase `λ < λ_c`,
and linear lower bound `θ_∞(λ) ≥ c₀ (1 - θ_1(λ_c)) (λ - λ_c)` above `λ_c`. -/
theorem dcrt20_sharpness_dichotomy {Λ c₀ : ℝ} (hc₀ : 0 < c₀)
    (θ θ' : ℕ → ℝ → ℝ)
    (h0 : ∀ t, θ 0 t = 1)
    (hbounds : ∀ n t, 0 ≤ θ n t ∧ θ n t ≤ 1)
    (hmono_n : ∀ {m n} t, m ≤ n → θ n t ≤ θ m t)
    (hmono_t : ∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → θ n s ≤ θ n t)
    (hderiv : ∀ n t, t ∈ Icc 0 Λ → HasDerivAt (θ n) (θ' n t) t)
    (hdiff_ineq : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 Λ,
      c₀ * ((n : ℝ) / ∑ j ∈ Finset.range n, θ j t) * θ n t * (1 - θ n t) ≤ θ' n t)
    (θ_inf : ℝ → ℝ)
    (hinf_lim : ∀ t ∈ Icc 0 Λ, Tendsto (fun n : ℕ => θ n t) atTop (nhds (θ_inf t)))
    (hinf_le : ∀ n t, t ∈ Icc 0 Λ → θ_inf t ≤ θ n t) :
    (∀ lam lam₁ lam₂ lam₃ : ℝ,
      0 ≤ lam → lam < lam₁ → lam₁ < lam₂ → lam₂ < lam₃ → lam₃ ≤ Λ →
      θ_inf lam₃ = 0 →
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, θ n lam ≤ C * Real.exp (-c * n))) ∧
    (∀ lam_c lam : ℝ, 0 ≤ lam_c → lam_c < lam → lam ≤ Λ →
      (∀ t, lam_c < t → t ≤ lam → 0 < θ_inf t) →
      c₀ * (1 - θ 1 lam) * (lam - lam_c) ≤ θ_inf lam) :=
  ⟨dcrt20_subcritical_exp_decay hc₀ θ θ' h0 hbounds hmono_n hmono_t hderiv hdiff_ineq θ_inf hinf_lim,
   dcrt20_supercritical_linear_lb hc₀ θ θ' h0 hbounds hmono_n hmono_t hderiv hdiff_ineq θ_inf
     hinf_lim hinf_le⟩

/-- **DCRT (`2020`, `doi:10.5802/ahl.43`) Unbounded-Moment Sharpness Bridge:**
Combines `dcrt20_exponent_dominates_hall_gouere`, `dcrt20_moment_tail_decay`, and
`dcrt20_sharpness_dichotomy`: for `d ≥ 1` and `𝔼[R^{5d-3}] < ∞`, the moment exponent
`5d - 3` covers Hall (`2d`) and Gouéré (`d`), its tail `r^{5d-3} P(R ≥ r) → 0`, and
every subcritical crossing sequence satisfying the DCRT differential inequality has finite
polynomial susceptibility `∑' n, (n : ℝ) ^ (d - 1) * θ n lam < ∞` throughout `0 < λ < λ_c`
(`λ_T = λ_c`). -/
theorem dcrt20_unbounded_moment_sharpness {d : ℕ} (hd : 1 ≤ d) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hm53 : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (5 * d - 3)) ∂μ < ⊤) :
    (d ≤ 2 * d ∧ 2 * d ≤ 5 * d - 3) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (5 * d - 3) * (μ (Ici n)).toReal) atTop (nhds 0) ∧
    (∀ {Λ c₀ : ℝ}, 0 < c₀ → ∀ (θ θ' : ℕ → ℝ → ℝ) (θ_inf : ℝ → ℝ),
      (∀ t, θ 0 t = 1) →
      (∀ n t, 0 ≤ θ n t ∧ θ n t ≤ 1) →
      (∀ {m n} t, m ≤ n → θ n t ≤ θ m t) →
      (∀ n {s t}, 0 ≤ s → s ≤ t → t ≤ Λ → θ n s ≤ θ n t) →
      (∀ n t, t ∈ Icc 0 Λ → HasDerivAt (θ n) (θ' n t) t) →
      (∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 Λ,
        c₀ * ((n : ℝ) / ∑ j ∈ Finset.range n, θ j t) * θ n t * (1 - θ n t) ≤ θ' n t) →
      (∀ t ∈ Icc 0 Λ, Tendsto (fun n : ℕ => θ n t) atTop (nhds (θ_inf t))) →
      (∀ n t, t ∈ Icc 0 Λ → θ_inf t ≤ θ n t) →
      ∀ lam lam₁ lam₂ lam₃ : ℝ,
        0 ≤ lam → lam < lam₁ → lam₁ < lam₂ → lam₂ < lam₃ → lam₃ ≤ Λ → θ_inf lam₃ = 0 →
        Summable (fun n : ℕ => (n : ℝ) ^ (d - 1) * θ n lam)) := by
  refine ⟨dcrt20_exponent_dominates_hall_gouere hd, (dcrt20_moment_tail_decay (5 * d - 3) hm53).2,
    fun hc₀ θ θ' θ_inf h0 hbounds hmono_n hmono_t hderiv hdiff hinf_lim hinf_le
      lam lam₁ lam₂ lam₃ hlam h01 h12 h23 h3Λ hθ3 => ?_⟩
  rcases (dcrt20_sharpness_dichotomy hc₀ θ θ' h0 hbounds hmono_n hmono_t hderiv hdiff θ_inf
      hinf_lim hinf_le).1 lam lam₁ lam₂ lam₃ hlam h01 h12 h23 h3Λ hθ3 with
    ⟨C, c, hC_pos, hc_pos, hdecay⟩
  have hpoly : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (d - 1) * (C * Real.exp (-c * n)) ≤
        C * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1) * (1 / (n : ℝ) ^ 2) := fun n hn => by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hfac := Real.pow_div_factorial_le_exp (x := c * n) (by positivity) (d + 1)
    have hexp_inv : Real.exp (-c * n) ≤ (Nat.factorial (d + 1) : ℝ) / (c * n) ^ (d + 1) := by
      rw [show -c * n = -(c * n) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hden : 0 < (c * n) ^ (d + 1) := by positivity
      have hfac_inv := mul_le_mul_of_nonneg_right hfac (inv_nonneg.mpr hden.le)
      have hcancel : (c * n) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) * ((c * n) ^ (d + 1))⁻¹ =
          1 / (Nat.factorial (d + 1) : ℝ) := by
        field_simp [hden.ne']
      have hmul := mul_le_mul_of_nonneg_left (hcancel ▸ hfac_inv)
        (Nat.cast_nonneg (Nat.factorial (d + 1)))
      have hfpos : (0 : ℝ) < (Nat.factorial (d + 1) : ℝ) := by positivity
      linarith [show (Nat.factorial (d + 1) : ℝ) * (1 / (Nat.factorial (d + 1) : ℝ)) = 1 by
          field_simp [hfpos.ne'],
        show (Nat.factorial (d + 1) : ℝ) * (Real.exp (c * n) * ((c * n) ^ (d + 1))⁻¹) =
          Real.exp (c * n) * ((Nat.factorial (d + 1) : ℝ) / (c * n) ^ (d + 1)) by ring]
    have hpow_sub : (n : ℝ) ^ (d - 1) / (n : ℝ) ^ (d + 1) = 1 / (n : ℝ) ^ 2 := by
      have hadd : d + 1 = (d - 1) + 2 := by omega
      rw [hadd, pow_add]
      field_simp [hn_pos.ne']
    calc (n : ℝ) ^ (d - 1) * (C * Real.exp (-c * n))
        ≤ (n : ℝ) ^ (d - 1) * (C * ((Nat.factorial (d + 1) : ℝ) / (c * n) ^ (d + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_inv hC_pos.le) (by positivity)
      _ = C * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1) * ((n : ℝ) ^ (d - 1) / (n : ℝ) ^ (d + 1)) := by
          rw [mul_pow]; ring
      _ = C * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1) * (1 / (n : ℝ) ^ 2) := by rw [hpow_sub]
  have hnat2 : Summable (fun n : ℕ =>
      C * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  have hshift : Summable (fun k : ℕ => (k + 1 : ℝ) ^ (d - 1) * θ (k + 1) lam) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hbounds _ _).1)
      (fun k => ?_) ((summable_nat_add_iff 1).mpr hnat2)
    have h1 := mul_le_mul_of_nonneg_left (hdecay (k + 1))
      (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (d - 1))
    push_cast at h1 ⊢
    exact h1.trans (by simpa using hpoly (k + 1) (by omega))
  exact (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hshift)

/-! ## Section 3: `Penrose (1996)` High-Dimensional Asymptotic `λ_c(d) v_d → 1` -/

/-- Unit ball volume `v_d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitBallVolENN (d : ℕ) : ℝ≥0∞ :=
  volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Real-valued unit ball volume `v_d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitBallVolReal (d : ℕ) : ℝ :=
  (unitBallVolENN d).toReal

/-- `phaseTransitionSupercriticalIntensity d := 3 * (8 * (d + 1))^d` from coarse cubic
grid percolation (`formal-papers` `BooleanPercolation/PhaseTransition.lean`). -/
def phaseTransitionSupercriticalIntensity (d : ℕ) : ℝ :=
  3 * (8 * ((d : ℝ) + 1)) ^ d

/-- **Parallelogram Ball-Overlap Inclusion (`penrose96_ball_overlap_subset`):**
In `EuclideanSpace ℝ (Fin d)`, any `y ∈ closedBall 0 1 ∩ closedBall x 1` satisfies
`‖y - (1/2) • x‖ ≤ √(1 - ‖x‖^2 / 4)`. -/
theorem penrose96_ball_overlap_subset {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ closedBall x 1 ⊆
      closedBall ((1 / 2 : ℝ) • x) (Real.sqrt (1 - ‖x‖ ^ 2 / 4)) := by
  intro y ⟨hy0, hyx⟩
  rw [mem_closedBall, dist_eq_norm] at hyx ⊢
  rw [mem_closedBall, dist_zero_right] at hy0
  have hpara : 2 * ‖y - (1 / 2 : ℝ) • x‖ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 =
      ‖y‖ ^ 2 + ‖y - x‖ ^ 2 := by
    have hinner : ‖y - (1 / 2 : ℝ) • x‖ ^ 2 =
        ‖y‖ ^ 2 - inner ℝ y x + (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    have hinner2 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y x + ‖x‖ ^ 2 :=
      norm_sub_sq_real y x
    linarith
  have hsq : ‖y - (1 / 2 : ℝ) • x‖ ^ 2 ≤ 1 - ‖x‖ ^ 2 / 4 := by
    have hy0sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hyxsq : ‖y - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - x)]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Penrose (`1996`, `doi:10.1214/aoap/1034968142`) Ball-Overlap Volume Bound:**
For `d ≥ 1` and any `x : EuclideanSpace ℝ (Fin d)`,
`volume (closedBall 0 1 ∩ closedBall x 1) ≤ (√(1 - ‖x‖^2 / 4))^d * v_d`. -/
theorem penrose96_ball_overlap_volume_le {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ closedBall x 1) ≤
      ENNReal.ofReal (Real.sqrt (1 - ‖x‖ ^ 2 / 4)) ^ d * unitBallVolENN d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hm : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ closedBall x 1) ≤
      volume (closedBall ((1 / 2 : ℝ) • x) (Real.sqrt (1 - ‖x‖ ^ 2 / 4))) :=
    measure_mono (penrose96_ball_overlap_subset x)
  have hvol : volume (closedBall ((1 / 2 : ℝ) • x) (Real.sqrt (1 - ‖x‖ ^ 2 / 4))) =
      ENNReal.ofReal (Real.sqrt (1 - ‖x‖ ^ 2 / 4)) ^ d * unitBallVolENN d := by
    have h1 : unitBallVolENN d =
        ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
      unfold unitBallVolENN
      rw [InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin]
      simp
    rw [InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin, ← h1]
  exact hm.trans_eq hvol

/-- Exponential vanishing as `d → ∞` of both the small-ball cut `(δ / 2)^d` and the
parallelogram ball-overlap fraction `(√(1 - δ^2 / 4))^d` for any `0 < δ < 2`. -/
theorem penrose96_overlap_decay_tendsto_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    Tendsto (fun d : ℕ => (δ / 2) ^ d) atTop (nhds 0) ∧
    Tendsto (fun d : ℕ => (Real.sqrt (1 - δ ^ 2 / 4)) ^ d) atTop (nhds 0) := by
  have hr1 : 0 ≤ δ / 2 := by positivity
  have hr1_lt : δ / 2 < 1 := by linarith
  have hr2 : 0 ≤ Real.sqrt (1 - δ ^ 2 / 4) := Real.sqrt_nonneg _
  have hr2_lt : Real.sqrt (1 - δ ^ 2 / 4) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith
  exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hr1 hr1_lt,
    tendsto_pow_atTop_nhds_zero_of_lt_one hr2 hr2_lt⟩

/-- Subcube lower bound on `v_d` for `d ≥ 1`: inscribing `[-1/√d, 1/√d]^d ⊆ closedBall 0 1`
gives `(2 / Real.sqrt d) ^ d ≤ unitBallVolReal d`. -/
theorem penrose96_unitBallVol_subcube_lb {d : ℕ} (hd : 1 ≤ d) :
    (2 / Real.sqrt d) ^ d ≤ unitBallVolReal d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  let a : ℝ := 1 / Real.sqrt d
  have hd_pos : (0 : ℝ) < d := by positivity
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Icc (-a) a}
  have hQ_sub : Q ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin d, a ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hxi := hx i
            rw [Real.norm_eq_abs]
            have habs : |x i| ≤ a := abs_le.mpr ⟨hxi.1, hxi.2⟩
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (d : ℝ) * (1 / Real.sqrt d) ^ 2 := by simp [a]
        _ = 1 := by
            rw [one_div, inv_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hd_pos.ne']
    nlinarith [norm_nonneg x]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hQ_meas : MeasurableSet Q := by
    rw [show Q = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Icc (-a) a from by
      ext x; simp [Q]]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i).measurable
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' Q =
      Set.univ.pi (fun _ : Fin d => Icc (-a) a) := by
    ext f
    change (∀ i : Fin d, f i ∈ Icc (-a) a) ↔ f ∈ Set.univ.pi (fun _ : Fin d => Icc (-a) a)
    exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  have hvolQ : volume Q = ENNReal.ofReal ((2 / Real.sqrt d) ^ d) := by
    rw [← hmp.measure_preimage hQ_meas.nullMeasurableSet, hpre, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2a : a - -a = 2 / Real.sqrt d := by dsimp [a]; ring
    rw [h2a, ENNReal.ofReal_pow (by positivity)]
  have hvol_ball_lt : unitBallVolENN d < ⊤ := by
    unfold unitBallVolENN
    rw [InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hmono : volume Q ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measure_mono hQ_sub
  rw [hvolQ] at hmono
  have htoR := ENNReal.toReal_mono hvol_ball_lt.ne hmono
  rw [ENNReal.toReal_ofReal (by positivity)] at htoR
  exact htoR

/-- **Penrose (`1996`, `doi:10.1214/aoap/1034968142`) High-Dimensional Asymptotic `λ_c(d) v_d → 1`:**
For any critical-density sequence `λ_c : ℕ → ℝ` bounded below by the subcritical branching threshold
`1 ≤ λ_c(d) * v_d` and bounded above by the Penrose finite-horizon `k`-step avoiding branching
envelope `λ_c(d) * v_d ≤ 1 / (1 - C * ((δ/2)^d + (√(1 - δ^2/4))^d))` (eventually for `0 < δ < 2`),
we obtain **`Tendsto (fun d : ℕ => λ_c d * unitBallVolReal d) atTop (nhds 1)`**. -/
theorem penrose96_high_dim_lambda_c_vd_tendsto_one (lam_c : ℕ → ℝ) (C δ : ℝ)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hlb : ∀ᶠ d : ℕ in atTop, 1 ≤ lam_c d * unitBallVolReal d)
    (hub : ∀ᶠ d : ℕ in atTop,
      C * ((δ / 2) ^ d + (Real.sqrt (1 - δ ^ 2 / 4)) ^ d) < 1 ∧
      lam_c d * unitBallVolReal d ≤
        (1 - C * ((δ / 2) ^ d + (Real.sqrt (1 - δ ^ 2 / 4)) ^ d))⁻¹) :
    Tendsto (fun d : ℕ => lam_c d * unitBallVolReal d) atTop (nhds 1) := by
  have hdec := penrose96_overlap_decay_tendsto_zero hδ0 hδ2
  have herr_lim : Tendsto (fun d : ℕ =>
      C * ((δ / 2) ^ d + (Real.sqrt (1 - δ ^ 2 / 4)) ^ d)) atTop (nhds 0) := by
    have hsum := hdec.1.add hdec.2
    simpa using hsum.const_mul C
  have htop_lim : Tendsto (fun d : ℕ =>
      (1 - C * ((δ / 2) ^ d + (Real.sqrt (1 - δ ^ 2 / 4)) ^ d))⁻¹) atTop (nhds 1) := by
    have hsub : Tendsto (fun d : ℕ =>
        1 - C * ((δ / 2) ^ d + (Real.sqrt (1 - δ ^ 2 / 4)) ^ d)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub herr_lim
    simpa using hsub.inv₀ one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim hlb
    (hub.mono fun _ h => h.2)

/-- **Explicit Separation Against Coarse Cubic Bounds (`penrose96_vs_formal_papers_slack_gap`):**
1. **Planar constant slack (`d = 2`):** the `formal-papers` planar upper bound `1728` exceeds the
   lower bound `1 / π` by `1728 * π > 5428` (`> 5428×`).
2. **High-dimensional divergence:** `phaseTransitionSupercriticalIntensity d * v_d` grows at least
   as `3 * (16 * √d) ^ d`, diverging to `+∞` as `d → ∞` while Penrose (`1996`) sharpens
   `λ_c(d) v_d → 1`. -/
theorem penrose96_vs_formal_papers_slack_gap :
    (5428 : ℝ) < (1728 : ℝ) / (1 / Real.pi) ∧
    (∀ d : ℕ, 2 ≤ d →
      3 * (16 * Real.sqrt d) ^ d ≤
        phaseTransitionSupercriticalIntensity d * unitBallVolReal d) ∧
    Tendsto (fun d : ℕ => phaseTransitionSupercriticalIntensity d * unitBallVolReal d)
      atTop atTop := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h5428 : (5428 : ℝ) < (1728 : ℝ) / (1 / Real.pi) := by
    rw [div_div_eq_mul_div, div_one]
    linarith
  have hlb : ∀ d : ℕ, 2 ≤ d →
      3 * (16 * Real.sqrt d) ^ d ≤ phaseTransitionSupercriticalIntensity d * unitBallVolReal d := by
    intro d hd
    have hd1 : 1 ≤ d := by omega
    have hv := penrose96_unitBallVol_subcube_lb hd1
    have hd_pos : (0 : ℝ) < d := by positivity
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hratio : Real.sqrt d ≤ ((d : ℝ) + 1) / Real.sqrt d := by
      rw [le_div_iff₀ hsqrt_pos, Real.mul_self_sqrt hd_pos.le]
      linarith
    have hbase : 16 * Real.sqrt d ≤ 8 * ((d : ℝ) + 1) * (2 / Real.sqrt d) := by
      have heq : 8 * ((d : ℝ) + 1) * (2 / Real.sqrt d) = 16 * (((d : ℝ) + 1) / Real.sqrt d) := by
        ring
      rw [heq]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase d
    unfold phaseTransitionSupercriticalIntensity
    have hmul := mul_le_mul_of_nonneg_left hv
      (show (0 : ℝ) ≤ 3 * (8 * ((d : ℝ) + 1)) ^ d by positivity)
    have hrhs : 3 * (8 * ((d : ℝ) + 1)) ^ d * (2 / Real.sqrt d) ^ d =
        3 * (8 * ((d : ℝ) + 1) * (2 / Real.sqrt d)) ^ d := by
      rw [mul_assoc, ← mul_pow]
    calc 3 * (16 * Real.sqrt d) ^ d
        ≤ 3 * (8 * ((d : ℝ) + 1) * (2 / Real.sqrt d)) ^ d :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 3 * (8 * ((d : ℝ) + 1)) ^ d * (2 / Real.sqrt d) ^ d := hrhs.symm
      _ ≤ 3 * (8 * ((d : ℝ) + 1)) ^ d * unitBallVolReal d := hmul
  refine ⟨h5428, hlb, ?_⟩
  have hlin_top : Tendsto (fun d : ℕ => 3 * ((16 : ℝ) ^ d)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16)).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlin_top
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    exact Real.one_le_sqrt.mpr this
  have h16_le : (16 : ℝ) ^ d ≤ (16 * Real.sqrt d) ^ d :=
    pow_le_pow_left₀ (by norm_num) (by linarith) d
  calc 3 * (16 : ℝ) ^ d ≤ 3 * (16 * Real.sqrt d) ^ d := by linarith
    _ ≤ phaseTransitionSupercriticalIntensity d * unitBallVolReal d := hlb d hd

end

end PNP.HighDimContinuumSharpnessAndGilbertCore
