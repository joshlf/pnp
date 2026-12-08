/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FGHSBicubic2DKKTHardnessCore

/-!
# Projected Gradient Descent, `ContinuousLocalOpt`, `ContractionMap`, and `PPAD ∩ PLS` Containment

This module formalizes the continuous local-search and optimization core of
Fearnley, Goldberg, Hollender, and Savani (*J. ACM* **70**(1):7:1–7:74, 2023,
`doi:10.1145/3568163`; prelim. *STOC* '21, `doi:10.1145/3406325.3451052`) and
Daskalakis and Papadimitriou (*SODA* '11, `doi:10.1137/1.9781611973082.62`):

1. **Box & Polytope Projections (`projBox`, `IsProjMap`, `GDLocalSearchInstance`):**
   - Constructive coordinatewise box projection `projBox` on axis-aligned boxes `∏ [lo i, hi i]`
     and `[0, 1]^d`, proving feasibility, the variational characterization, and non-expansiveness.
   - Abstract `IsProjMap D Π` on bounded polytopes `PolytopeDomain m n` and the projected gradient
     descent step `GDStep η gradF Π x := Π (x - η * gradF x)`.
2. **FGHS Section 5 Equivalence (`2D-KKT` ↔ `GD-LocalSearch` on `[0, 1]²`):**
   - Proves the `L`-smoothness descent lemma `f x - f x' ≥ (1 / (2 * η)) * sqNorm (x - x')`
     for `0 < η ≤ 1 / L`.
   - Constructs explicit complementary-slackness KKT multipliers (`pgd_fixedPoint_to_epsKKT`)
     converting any near-fixed point of PGD into an `ε`-KKT point of `box2DDomain`.
   - Composes with `PNP.FGHSBicubic2DKKTHardnessCore.fghs_either_solution_to_2d_kkt_promise` to
     reduce `EitherSolution eol iter` to promise-valid `GD-LocalSearch` (`fghsGDInstance`).
3. **Daskalakis–Papadimitriou (`SODA '11`) `ContinuousLocalOpt`, `ContractionMap`, & `SymmLCP`:**
   - Formalizes `ContinuousLocalOptInstance d`, reduces `GDLocalSearchInstance` to
     `ContinuousLocalOptInstance`, reduces `ContractionMapInstance` (`‖T x - T y‖ ≤ (1 - δ) ‖x - y‖`)
     via `Φ(x) = ‖T x - x‖`, and reduces symmetric `SymmLCPInstance` via quadratic energy.
4. **Query/Discrete Upper Bounds (`ContinuousLocalOpt ∈ PLS` and `ContinuousLocalOpt ∈ PPAD`):**
   - **In `PLS` (`continuousLocalOpt_to_iter`):** Quantizes `[0, 1]^d` onto a Lipschitz-matched
     grid with integer potential buckets to produce a `PreprocIterInstance`.
   - **In `PPAD` (`continuousLocalOpt_to_eol`):** Builds the `d`-dimensional Kuhn simplex Sperner
     triangulation on `[0, 6*R]^d` with a continuous linear boundary collar around `[0, 1]^d`
     having a unique `{0, ..., d-1}` boundary door, reducing to `PreprocEoLInstance`.

**Deduplication and Attribution Note:** General polyhedral projection over arbitrary polytopes
(`PolyhedralKKT.lean`) and regret/permanent bounds (`OnlineMirrorDescent.lean`, `Bregman.lean`)
belong to `https://github.com/cslib-community/cslib-frontier`. All continuous PGD reductions,
`ContinuousLocalOpt`, `ContractionMap`, `SymmLCP`, and `d`-dimensional Kuhn-Sperner `PPAD`
upper bounds here are self-contained.
-/

namespace PNP.ProjectedGDAndContinuousLocalOptCore

open PNP.FGHSBicubic2DKKTHardnessCore

/-! ## Section 1: Box Projections, Polytope Variational Projections, and `GD-LocalSearch` -/

/-- Axis-aligned box membership predicate `∀ i, lo i ≤ x i ∧ x i ≤ hi i` on `ℝ^n`. -/
def BoxMem {n : Nat} (lo hi x : Vec n) : Prop :=
  ∀ i : Fin n, lo i ≤ x i ∧ x i ≤ hi i

/-- Standard unit hypercube `[0, 1]^d` membership predicate `∀ i, 0 ≤ x i ∧ x i ≤ 1`. -/
def UnitBoxMem {d : Nat} (x : Vec d) : Prop :=
  ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1

/-- Unit hypercube `[0, 1]^2` membership matches `box2DDomain 1 zero_le_one`. -/
theorem unitBoxMem_two_iff_box2DDomain {x : Vec 2} :
    UnitBoxMem x ↔ (box2DDomain 1 zero_le_one).mem x := by
  rw [box2DDomain_mem_iff]
  constructor
  · intro h; exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
  · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> exact ⟨‹_›, ‹_›⟩

/-- Constructive coordinatewise Euclidean projection onto the box `∏ [lo i, hi i]`. -/
noncomputable def projBox {n : Nat} (lo hi x : Vec n) : Vec n :=
  fun i => Max.max (lo i) (Min.min (hi i) (x i))

/-- Constructive Euclidean projection onto the unit hypercube `[0, 1]^d`. -/
noncomputable def projUnitBox {d : Nat} (x : Vec d) : Vec d :=
  projBox (fun _ => 0) (fun _ => 1) x

/-- `projBox lo hi x` always lies inside the box whenever `∀ i, lo i ≤ hi i`. -/
theorem projBox_mem {n : Nat} {lo hi : Vec n} (hle : ∀ i, lo i ≤ hi i) (x : Vec n) :
    BoxMem lo hi (projBox lo hi x) := by
  intro i
  dsimp only [projBox]
  exact ⟨le_max_left _ _, max_le (hle i) (min_le_left _ _)⟩

/-- `projUnitBox x` always lies inside `[0, 1]^d`. -/
theorem projUnitBox_mem {d : Nat} (x : Vec d) : UnitBoxMem (projUnitBox x) :=
  projBox_mem (fun _ => zero_le_one) x

/-- Coordinatewise variational characterization of `projBox`:
for every `y` in the box, `(x i - p i) * (y i - p i) ≤ 0`. -/
theorem projBox_coord_variational {n : Nat} {lo hi : Vec n} (hle : ∀ i, lo i ≤ hi i)
    {x y : Vec n} (hy : BoxMem lo hi y) (i : Fin n) :
    (x i - projBox lo hi x i) * (y i - projBox lo hi x i) ≤ 0 := by
  obtain ⟨hylo, hyhi⟩ := hy i
  dsimp only [projBox]
  by_cases hhi : hi i ≤ x i
  · rw [min_eq_left hhi, max_eq_right (hle i)]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi) (sub_nonpos.mpr hyhi)
  · have hxhi : x i ≤ hi i := le_of_not_ge hhi
    rw [min_eq_right hxhi]
    by_cases hlo : x i ≤ lo i
    · rw [max_eq_left hlo]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) (sub_nonneg.mpr hylo)
    · have hlox : lo i ≤ x i := le_of_not_ge hlo
      rw [max_eq_right hlox, sub_self, zero_mul]

/-- Global variational inequality for `projBox`: `⟨x - Π x, y - Π x⟩ ≤ 0` for all `y ∈ box`. -/
theorem projBox_variational {n : Nat} {lo hi : Vec n} (hle : ∀ i, lo i ≤ hi i)
    (x : Vec n) {y : Vec n} (hy : BoxMem lo hi y) :
    dot (fun i => x i - projBox lo hi x i) (fun i => y i - projBox lo hi x i) ≤ 0 :=
  Finset.sum_nonpos fun i _ => projBox_coord_variational hle hy i

/-- General variational projection predicate `IsProjMap D P` on a bounded `PolytopeDomain m n`. -/
def IsProjMap {m n : Nat} (D : PolytopeDomain m n) (P : Vec n → Vec n) : Prop :=
  (∀ x : Vec n, D.mem (P x)) ∧
  ∀ x y : Vec n, D.mem y → dot (fun i => x i - P x i) (fun i => y i - P x i) ≤ 0

/-- `projBox` on `[0, N]^2` (`0 ≤ N`) satisfies `IsProjMap (box2DDomain N hN)`. -/
theorem projBox2D_isProjMap {N : ℝ} (hN : 0 ≤ N) :
    IsProjMap (box2DDomain N hN) (projBox (fun _ => 0) (fun _ => N)) := by
  constructor
  · intro x
    have hm := projBox_mem (fun _ : Fin 2 => hN) x
    exact box2DDomain_mem_iff.mpr ⟨(hm 0).1, (hm 0).2, (hm 1).1, (hm 1).2⟩
  · intro x y hy
    rw [box2DDomain_mem_iff] at hy
    refine projBox_variational (fun _ : Fin 2 => hN) x (fun i => ?_)
    fin_cases i
    · exact ⟨hy.1, hy.2.1⟩
    · exact ⟨hy.2.2.1, hy.2.2.2⟩

/-- Non-expansiveness of any variational projection `P`: `l2Dist (P x) (P y) ≤ l2Dist x y`. -/
theorem isProjMap_nonexpansive {m n : Nat} {D : PolytopeDomain m n} {P : Vec n → Vec n}
    (hP : IsProjMap D P) (x y : Vec n) :
    l2Dist (P x) (P y) ≤ l2Dist x y := by
  have hx := hP.2 x (P y) (hP.1 y)
  have hy := hP.2 y (P x) (hP.1 x)
  have hsum : dot (fun i => (x i - P x i) - (y i - P y i)) (fun i => P y i - P x i) ≤ 0 := by
    have heq : dot (fun i => (x i - P x i) - (y i - P y i)) (fun i => P y i - P x i) =
        dot (fun i => x i - P x i) (fun i => P y i - P x i) +
        dot (fun i => y i - P y i) (fun i => P x i - P y i) := by
      simp only [dot, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hdot_le : sqNorm (fun i => P x i - P y i) ≤
      dot (fun i => P x i - P y i) (fun i => x i - y i) := by
    have heq : dot (fun i => (x i - P x i) - (y i - P y i)) (fun i => P y i - P x i) =
        sqNorm (fun i => P x i - P y i) - dot (fun i => P x i - P y i) (fun i => x i - y i) := by
      simp only [dot, sqNorm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hcs := dot_le_l2Norm_mul (fun i => P x i - P y i) (fun i => x i - y i)
  have hsq : (l2Dist (P x) (P y)) ^ 2 ≤ l2Dist (P x) (P y) * l2Dist x y := by
    rw [l2Dist, l2Norm_sq]; exact le_trans hdot_le hcs
  by_cases hz : l2Dist (P x) (P y) = 0
  · rw [hz]; exact l2Dist_nonneg x y
  · have hpos : 0 < l2Dist (P x) (P y) := lt_of_le_of_ne (l2Dist_nonneg _ _) (Ne.symm hz)
    nlinarith

/-- Non-expansiveness of `projBox`: `l2Dist (projBox lo hi x) (projBox lo hi y) ≤ l2Dist x y`. -/
theorem projBox_nonexpansive {n : Nat} {lo hi : Vec n} (hle : ∀ i, lo i ≤ hi i) (x y : Vec n) :
    l2Dist (projBox lo hi x) (projBox lo hi y) ≤ l2Dist x y := by
  have hsum : sqNorm (fun i => projBox lo hi x i - projBox lo hi y i) ≤
      dot (fun i => projBox lo hi x i - projBox lo hi y i) (fun i => x i - y i) := by
    have hx := projBox_variational hle x (projBox_mem hle y)
    have hy := projBox_variational hle y (projBox_mem hle x)
    have heq : dot (fun i => x i - projBox lo hi x i) (fun i => projBox lo hi y i - projBox lo hi x i) +
        dot (fun i => y i - projBox lo hi y i) (fun i => projBox lo hi x i - projBox lo hi y i) =
        sqNorm (fun i => projBox lo hi x i - projBox lo hi y i) -
        dot (fun i => projBox lo hi x i - projBox lo hi y i) (fun i => x i - y i) := by
      simp only [dot, sqNorm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hcs := dot_le_l2Norm_mul (fun i => projBox lo hi x i - projBox lo hi y i) (fun i => x i - y i)
  have hsq : (l2Dist (projBox lo hi x) (projBox lo hi y)) ^ 2 ≤
      l2Dist (projBox lo hi x) (projBox lo hi y) * l2Dist x y := by
    rw [l2Dist, l2Norm_sq]; exact le_trans hsum hcs
  by_cases hz : l2Dist (projBox lo hi x) (projBox lo hi y) = 0
  · rw [hz]; exact l2Dist_nonneg x y
  · have hpos : 0 < l2Dist (projBox lo hi x) (projBox lo hi y) :=
      lt_of_le_of_ne (l2Dist_nonneg _ _) (Ne.symm hz)
    nlinarith

/-- One step of projected gradient descent `P (x - η * gradF x)`. -/
def GDStep {n : Nat} (η : ℝ) (gradF : Vec n → Vec n) (P : Vec n → Vec n) (x : Vec n) : Vec n :=
  P (fun i => x i - η * gradF x i)

/-- **Projected Gradient Descent Descent Lemma (`gd_descent_lemma`):**
If `f` satisfies the `L`-smoothness Taylor upper bound at `(x, x')` where `x' = GDStep η gradF P x`,
`P` is a variational projection on `D` containing `x`, and `0 < η ≤ 1 / L`, then
`f x - f x' ≥ (1 / (2 * η)) * sqNorm (x - x')`. -/
theorem gd_descent_lemma {m n : Nat} {D : PolytopeDomain m n} {P : Vec n → Vec n}
    (hP : IsProjMap D P) {f : Vec n → ℝ} {gradF : Vec n → Vec n} {L η : ℝ}
    (hL : 0 < L) (hη0 : 0 < η) (hηL : η ≤ 1 / L) {x : Vec n} (hx : D.mem x)
    (htaylor : f (GDStep η gradF P x) - f x -
      dot (gradF x) (fun i => GDStep η gradF P x i - x i) ≤
      (L / 2) * sqNorm (fun i => GDStep η gradF P x i - x i)) :
    (1 / (2 * η)) * sqNorm (fun i => x i - GDStep η gradF P x i) ≤
      f x - f (GDStep η gradF P x) := by
  let x' := GDStep η gradF P x
  have hvar : dot (fun i => (x i - η * gradF x i) - x' i) (fun i => x i - x' i) ≤ 0 :=
    hP.2 (fun i => x i - η * gradF x i) x hx
  have hdot : sqNorm (fun i => x i - x' i) ≤
      η * (-dot (gradF x) (fun i => x' i - x i)) := by
    have heq : dot (fun i => (x i - η * gradF x i) - x' i) (fun i => x i - x' i) =
        sqNorm (fun i => x i - x' i) - η * (-dot (gradF x) (fun i => x' i - x i)) := by
      simp only [dot, sqNorm]
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hgrad_le : dot (gradF x) (fun i => x' i - x i) ≤
      -(1 / η) * sqNorm (fun i => x i - x' i) := by
    have hmul := mul_le_mul_of_nonneg_left hdot (one_div_nonneg.mpr (le_of_lt hη0))
    rw [show (1 / η) * (η * (-dot (gradF x) (fun i => x' i - x i))) =
        -dot (gradF x) (fun i => x' i - x i) by field_simp [ne_of_gt hη0]] at hmul
    linarith
  have hsq_eq : sqNorm (fun i => x' i - x i) = sqNorm (fun i => x i - x' i) := by
    simp only [sqNorm]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsq_eq] at htaylor
  have hL_le : L ≤ 1 / η := by
    have h1 := mul_le_mul_of_nonneg_left hηL (le_of_lt hL)
    rw [mul_one_div, div_self (ne_of_gt hL)] at h1
    exact (le_div_iff₀ hη0).mpr (by linarith)
  have hcoeff : L / 2 ≤ 1 / (2 * η) := by
    rw [show (1 : ℝ) / (2 * η) = (1 / η) / 2 by ring]
    linarith
  have hsq_nn := sqNorm_nonneg (fun i => x i - x' i)
  have hmul_sq : (L / 2) * sqNorm (fun i => x i - x' i) ≤
      (1 / (2 * η)) * sqNorm (fun i => x i - x' i) :=
    mul_le_mul_of_nonneg_right hcoeff hsq_nn
  have hsub : 1 / η - 1 / (2 * η) = 1 / (2 * η) := by
    field_simp [ne_of_gt hη0]; ring
  change (1 / (2 * η)) * sqNorm (fun i => x i - x' i) ≤ f x - f x'
  linarith [show f x' - f x ≤ (1 / (2 * η) - 1 / η) * sqNorm (fun i => x i - x' i) by linarith,
    show (1 / (2 * η) - 1 / η) * sqNorm (fun i => x i - x' i) =
      -(1 / (2 * η)) * sqNorm (fun i => x i - x' i) by rw [← hsub]; ring]

/-- Syntactic `GD-LocalSearch` search problem instance (FGHS Definition 7): find `x ∈ D` with
`f(GDStep x) ≥ f(x) - eps`, or a Taylor/Lipschitz promise violation `(x, y) ∈ D²`. -/
structure GDLocalSearchInstance (m n : Nat) where
  eps : ℝ -- Objective-progress tolerance `ε > 0`.
  eps_pos : 0 < eps -- Proof that `0 < eps`.
  stepSize : ℝ -- Gradient-descent step size `η > 0`.
  stepSize_pos : 0 < stepSize -- Proof that `0 < stepSize`.
  lip : ℝ -- Purported smoothness/Lipschitz constant `L > 0`.
  lip_pos : 0 < lip -- Proof that `0 < lip`.
  domain : PolytopeDomain m n -- Bounded convex polytope domain `D`.
  proj : Vec n → Vec n -- Euclidean projection map onto `D`.
  proj_spec : IsProjMap domain proj -- Variational projection certificate for `proj`.
  f : Vec n → ℝ -- Objective function `f`.
  gradF : Vec n → Vec n -- Purported gradient `∇f`.

/-- Total solution predicate for `GDLocalSearchInstance` (FGHS Definition 7). -/
def GDLocalSearchInstance.IsSolution {m n : Nat} (I : GDLocalSearchInstance m n)
    (w : Vec n ⊕ (Vec n × Vec n)) : Prop :=
  match w with
  | Sum.inl x =>
      I.domain.mem x ∧ I.f (GDStep I.stepSize I.gradF I.proj x) ≥ I.f x - I.eps
  | Sum.inr ⟨x, y⟩ =>
      IsKKTViolation I.domain I.f I.gradF I.lip x y

/-- Promise predicate for `GDLocalSearchInstance`: `f` and `gradF` satisfy global `L`-Lipschitz
and `(L / 2)`-Taylor bounds on `I.domain`. -/
def GDLocalSearchInstance.SatisfiesPromise {m n : Nat} (I : GDLocalSearchInstance m n) : Prop :=
  ∀ x y : Vec n, I.domain.mem x → I.domain.mem y →
    |I.f x - I.f y| ≤ I.lip * l2Dist x y ∧
    l2Dist (I.gradF x) (I.gradF y) ≤ I.lip * l2Dist x y ∧
    I.f y - I.f x - dot (I.gradF x) (fun i => y i - x i) ≤
      (I.lip / 2) * sqNorm (fun i => y i - x i)

/-- Under `SatisfiesPromise`, no pair `(x, y)` is a violation of `GDLocalSearchInstance`. -/
theorem GDLocalSearchInstance.promise_no_violation {m n : Nat} {I : GDLocalSearchInstance m n}
    (hp : I.SatisfiesPromise) {x y : Vec n} :
    ¬ IsKKTViolation I.domain I.f I.gradF I.lip x y := by
  rintro ⟨hx, hy, h | h | h⟩
  · exact absurd h (not_lt.mpr (hp x y hx hy).1)
  · exact absurd h (not_lt.mpr (hp x y hx hy).2.1)
  · exact absurd h (not_lt.mpr (hp x y hx hy).2.2)

/-! ## Section 2: FGHS Section 5 Bidirectional Reduction (`2D-KKT` ↔ `GD-LocalSearch`) -/

private theorem pgd_box_coord_kkt_residual {lo hi x_j g_j g'_j η L d_norm : ℝ}
    (hle : lo ≤ hi) (hxlo : lo ≤ x_j) (hxhi : x_j ≤ hi) (hη : 0 < η) (hL : 0 ≤ L)
    (hd : |x_j - Max.max lo (Min.min hi (x_j - η * g_j))| ≤ d_norm)
    (hgdiff : |g'_j - g_j| ≤ L * d_norm) :
    let x'_j := Max.max lo (Min.min hi (x_j - η * g_j))
    let μ_lo := if x'_j = lo then Max.max g'_j 0 else 0
    let μ_hi := if x'_j = hi then Max.max (-g'_j) 0 else 0
    0 ≤ μ_lo ∧ 0 ≤ μ_hi ∧
    μ_lo * (-x'_j - -lo) = 0 ∧ μ_hi * (x'_j - hi) = 0 ∧
    |g'_j - μ_lo + μ_hi| ≤ (L + 1 / η) * d_norm := by
  intro x'_j μ_lo μ_hi
  have hd_nn : 0 ≤ d_norm := le_trans (abs_nonneg _) hd
  have h1 : 0 ≤ μ_lo := by dsimp [μ_lo]; split_ifs <;> simp
  have h2 : 0 ≤ μ_hi := by dsimp [μ_hi]; split_ifs <;> simp
  have hs1 : μ_lo * (-x'_j - -lo) = 0 := by
    dsimp [μ_lo]; split_ifs with h <;> [simp [h]; simp]
  have hs2 : μ_hi * (x'_j - hi) = 0 := by
    dsimp [μ_hi]; split_ifs with h <;> [simp [h]; simp]
  refine ⟨h1, h2, hs1, hs2, ?_⟩
  have hdiff_abs := abs_le.mp hgdiff
  by_cases hlo_hi : lo = hi
  · have hx'_eq_hi : x'_j = hi := by
      dsimp [x'_j]; rw [hlo_hi]
      rcases le_total hi (x_j - η * g_j) with hge | hle'
      · rw [min_eq_left hge, max_self]
      · rw [min_eq_right hle', max_eq_left hle']
    have hx'_eq_lo : x'_j = lo := hx'_eq_hi.trans hlo_hi.symm
    have hmlo : μ_lo = Max.max g'_j 0 := by
      dsimp [μ_lo]; exact ite_eq_left_iff.mpr fun h => absurd hx'_eq_lo h
    have hmhi : μ_hi = Max.max (-g'_j) 0 := by
      dsimp [μ_hi]; exact ite_eq_left_iff.mpr fun h => absurd hx'_eq_hi h
    rw [hmlo, hmhi]
    by_cases hg'_nn : 0 ≤ g'_j
    · rw [max_eq_left hg'_nn, max_eq_right (by linarith : -g'_j ≤ 0), sub_self, add_zero,
        abs_zero]
      positivity
    · rw [max_eq_right (le_of_not_ge hg'_nn), max_eq_left (by linarith : 0 ≤ -g'_j), sub_zero,
        add_neg_cancel, abs_zero]
      positivity
  · have hlt_lh : lo < hi := lt_of_le_of_ne hle hlo_hi
    by_cases hhi : hi ≤ x_j - η * g_j
    · have hx'_eq : x'_j = hi := by dsimp [x'_j]; rw [min_eq_left hhi, max_eq_right hle]
      have hg_le : g_j ≤ 0 := by nlinarith
      have hg'_le : g'_j ≤ L * d_norm := by linarith
      have hx'_ne_lo : x'_j ≠ lo := by rw [hx'_eq]; exact ne_of_gt hlt_lh
      have hmlo : μ_lo = 0 := by
        dsimp [μ_lo]; exact ite_eq_right_iff.mpr fun h => absurd h hx'_ne_lo
      have hmhi : μ_hi = Max.max (-g'_j) 0 := by
        dsimp [μ_hi]; exact ite_eq_left_iff.mpr fun h => absurd hx'_eq h
      rw [hmlo, hmhi, sub_zero]
      by_cases hg'_nn : 0 ≤ g'_j
      · rw [max_eq_right (by linarith : -g'_j ≤ 0), add_zero, abs_of_nonneg hg'_nn]
        exact le_trans hg'_le (by nlinarith [one_div_nonneg.mpr (le_of_lt hη)])
      · rw [max_eq_left (by linarith : 0 ≤ -g'_j), add_neg_cancel, abs_zero]
        positivity
    · have hz_lt : x_j - η * g_j < hi := lt_of_not_ge hhi
      have hmin_eq : Min.min hi (x_j - η * g_j) = x_j - η * g_j := min_eq_right (le_of_lt hz_lt)
      by_cases hlo : x_j - η * g_j ≤ lo
      · have hx'_eq : x'_j = lo := by dsimp [x'_j]; rw [hmin_eq, max_eq_left hlo]
        have hx'_ne_hi : x'_j ≠ hi := by rw [hx'_eq]; exact ne_of_lt hlt_lh
        have hg_nn : 0 ≤ g_j := by nlinarith
        have hg'_ge : -(L * d_norm) ≤ g'_j := by linarith
        have hmlo : μ_lo = Max.max g'_j 0 := by
          dsimp [μ_lo]; exact ite_eq_left_iff.mpr fun h => absurd hx'_eq h
        have hmhi : μ_hi = 0 := by
          dsimp [μ_hi]; exact ite_eq_right_iff.mpr fun h => absurd h hx'_ne_hi
        rw [hmlo, hmhi, add_zero]
        by_cases hg'_nn : 0 ≤ g'_j
        · rw [max_eq_left hg'_nn, sub_self, abs_zero]; positivity
        · have h_eta_d : 0 ≤ (1 / η) * d_norm := mul_nonneg (one_div_nonneg.mpr (le_of_lt hη)) hd_nn
          rw [max_eq_right (le_of_not_ge hg'_nn), sub_zero, abs_le]
          exact ⟨by linarith [show (L + 1 / η) * d_norm = L * d_norm + (1 / η) * d_norm by ring],
                 by linarith [mul_nonneg hL hd_nn]⟩
      · have hlz : lo < x_j - η * g_j := lt_of_not_ge hlo
        have hx'_eq : x'_j = x_j - η * g_j := by
          dsimp [x'_j]; rw [hmin_eq, max_eq_right (le_of_lt hlz)]
        have hx'_ne_lo : x'_j ≠ lo := by rw [hx'_eq]; exact ne_of_gt hlz
        have hx'_ne_hi : x'_j ≠ hi := by rw [hx'_eq]; exact ne_of_lt hz_lt
        have hmlo : μ_lo = 0 := by
          dsimp [μ_lo]; exact ite_eq_right_iff.mpr fun h => absurd h hx'_ne_lo
        have hmhi : μ_hi = 0 := by
          dsimp [μ_hi]; exact ite_eq_right_iff.mpr fun h => absurd h hx'_ne_hi
        rw [hmlo, hmhi, sub_zero, add_zero]
        have hg_eq : g_j = (x_j - x'_j) / η := by rw [hx'_eq]; field_simp [ne_of_gt hη]; ring
        have hg_abs : |g_j| ≤ (1 / η) * d_norm := by
          rw [hg_eq, abs_div, abs_of_pos hη, div_eq_mul_one_div, mul_comm]
          exact mul_le_mul_of_nonneg_left hd (one_div_nonneg.mpr (le_of_lt hη))
        have htri : |g'_j| ≤ |g'_j - g_j| + |g_j| := by
          simpa [sub_add_cancel] using abs_add_le (g'_j - g_j) g_j
        linarith [show (L + 1 / η) * d_norm = L * d_norm + (1 / η) * d_norm by ring]

/-- **PGD Fixed-Point to `ε`-KKT (`pgd_fixedPoint_to_epsKKT`):**
On `[0, N]²` (`0 ≤ N`), if `x ∈ [0, N]²`, `gradF` is `L`-Lipschitz between `x` and
`x' = GDStep η gradF (projBox 0 N) x`, and `l2Dist x x' ≤ δ`, then `x'` is a
`(2 * (L + 1 / η) * δ)`-KKT point wrt `ℓ₂`. -/
theorem pgd_fixedPoint_to_epsKKT {N : ℝ} (hN : 0 ≤ N) {gradF : Vec 2 → Vec 2}
    {η L δ : ℝ} (hη : 0 < η) (hL : 0 ≤ L) {x : Vec 2}
    (hx : (box2DDomain N hN).mem x)
    (hgrad : l2Dist (gradF (GDStep η gradF (projBox (fun _ => 0) (fun _ => N)) x)) (gradF x) ≤
      L * l2Dist x (GDStep η gradF (projBox (fun _ => 0) (fun _ => N)) x))
    (hstep : l2Dist x (GDStep η gradF (projBox (fun _ => 0) (fun _ => N)) x) ≤ δ) :
    IsEpsKKTL2 (box2DDomain N hN) gradF (2 * (L + 1 / η) * δ)
      (GDStep η gradF (projBox (fun _ => 0) (fun _ => N)) x) := by
  let P := projBox (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => N)
  let x' := GDStep η gradF P x
  suffices hmain : IsEpsKKTL2 (box2DDomain N hN) gradF (2 * (L + 1 / η) * δ) x' from hmain
  have hxmem := box2DDomain_mem_iff.mp hx
  have hx'mem : (box2DDomain N hN).mem x' := (projBox2D_isProjMap hN).1 _
  have hd_nn : 0 ≤ δ := le_trans (l2Dist_nonneg x x') hstep
  have hdx : ∀ j : Fin 2, |x j - x' j| ≤ δ := fun j =>
    le_trans (abs_coord_le_l2Norm (fun i => x i - x' i) j) hstep
  have hdg : ∀ j : Fin 2, |gradF x' j - gradF x j| ≤ L * δ := fun j => by
    have h1 : |gradF x' j - gradF x j| ≤ l2Dist (gradF x') (gradF x) :=
      abs_coord_le_l2Norm (fun i => gradF x' i - gradF x i) j
    exact le_trans h1 (le_trans hgrad (mul_le_mul_of_nonneg_left hstep hL))
  have hc0 := pgd_box_coord_kkt_residual hN hxmem.1 hxmem.2.1 hη hL (hdx 0) (hdg 0)
  have hc1 := pgd_box_coord_kkt_residual hN hxmem.2.2.1 hxmem.2.2.2 hη hL (hdx 1) (hdg 1)
  let μ : Vec 4 := fun i => match i with
    | 0 => if x' 0 = 0 then Max.max (gradF x' 0) 0 else 0
    | 1 => if x' 1 = 0 then Max.max (gradF x' 1) 0 else 0
    | 2 => if x' 0 = N then Max.max (-gradF x' 0) 0 else 0
    | 3 => if x' 1 = N then Max.max (-gradF x' 1) 0 else 0
  have hx0 : x' 0 = Max.max 0 (Min.min N (x 0 - η * gradF x 0)) := rfl
  have hx1 : x' 1 = Max.max 0 (Min.min N (x 1 - η * gradF x 1)) := rfl
  refine ⟨hx'mem, μ, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hc0.1
    · exact hc1.1
    · exact hc0.2.1
    · exact hc1.2.1
  · intro i; fin_cases i
    · have hs := hc0.2.2.1; simp only [neg_zero, sub_zero] at hs
      dsimp only [μ, box2DDomain, dot]; rw [Fin.sum_univ_two, hx0]
      simpa only [neg_mul, one_mul, zero_mul, add_zero, sub_zero, zero_sub, neg_zero] using hs
    · have hs := hc1.2.2.1; simp only [neg_zero, sub_zero] at hs
      dsimp only [μ, box2DDomain, dot]; rw [Fin.sum_univ_two, hx1]
      simpa only [neg_mul, one_mul, zero_mul, zero_add, sub_zero, zero_sub, neg_zero] using hs
    · dsimp only [μ, box2DDomain, dot]; rw [Fin.sum_univ_two, hx0]
      simpa only [one_mul, zero_mul, add_zero] using hc0.2.2.2.1
    · dsimp only [μ, box2DDomain, dot]; rw [Fin.sum_univ_two, hx1]
      simpa only [one_mul, zero_mul, zero_add] using hc1.2.2.2.1
  · let B := (L + 1 / η) * δ
    have hB0 : 0 ≤ B := mul_nonneg (add_nonneg hL (one_div_nonneg.mpr (le_of_lt hη))) hd_nn
    have hr0 : |gradF x' 0 + transposeMul (box2DDomain N hN).A μ 0| ≤ B := by
      have heq : gradF x' 0 + transposeMul (box2DDomain N hN).A μ 0 =
          gradF x' 0 - μ 0 + μ 2 := by
        simp only [transposeMul, box2DDomain, Fin.sum_univ_four]; ring
      rw [heq]; dsimp only [μ]; rw [hx0]; exact hc0.2.2.2.2
    have hr1 : |gradF x' 1 + transposeMul (box2DDomain N hN).A μ 1| ≤ B := by
      have heq : gradF x' 1 + transposeMul (box2DDomain N hN).A μ 1 =
          gradF x' 1 - μ 1 + μ 3 := by
        simp only [transposeMul, box2DDomain, Fin.sum_univ_four]; ring
      rw [heq]; dsimp only [μ]; rw [hx1]; exact hc1.2.2.2.2
    have hsq0 : (gradF x' 0 + transposeMul (box2DDomain N hN).A μ 0) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr0 2
    have hsq1 : (gradF x' 1 + transposeMul (box2DDomain N hN).A μ 1) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr1 2
    rw [l2Norm, Real.sqrt_le_left (by linarith [hB0])]
    simp only [sqNorm, Fin.sum_univ_two]
    nlinarith [sq_nonneg B, show (2 * B) ^ 2 = 4 * B ^ 2 by ring]

/-- Monotonicity of `IsEpsKKTL2` in the tolerance `ε`. -/
theorem isEpsKKTL2_mono {m n : Nat} {D : PolytopeDomain m n} {gradF : Vec n → Vec n}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x : Vec n} (hx : IsEpsKKTL2 D gradF ε₁ x) :
    IsEpsKKTL2 D gradF ε₂ x := by
  rcases hx with ⟨hm, μ, hμ0, hslack, hnorm⟩
  exact ⟨hm, μ, hμ0, hslack, le_trans hnorm hε⟩

/-- **FGHS Section 5 `GD-LocalSearch → 2D-KKT` Reduction (`gdLocalSearch_2d_to_kkt`):**
Any solution of a promise-valid `GDLocalSearchInstance` on `[0, N]²` (`0 ≤ N`) with step size
`0 < η ≤ 1 / L` and tolerance `δ = ε_KKT ^ 2 / (16 * L)` (or `η = 1 / (2 * L)`, `δ = ε_KKT ^ 2 / (36 * L)`)
yields an explicit `ε_KKT`-KKT solution of the underlying `KKTInstance 4 2`. -/
theorem gdLocalSearch_2d_to_kkt {N : ℝ} (hN : 0 ≤ N) (K : KKTInstance 4 2)
    (hdom : K.domain = box2DDomain N hN)
    (G : GDLocalSearchInstance 4 2)
    (hGdom : G.domain = box2DDomain N hN)
    (hGproj : G.proj = projBox (fun _ => 0) (fun _ => N))
    (hGf : G.f = K.f) (hGg : G.gradF = K.gradF) (hGL : G.lip = K.lip)
    (hη : G.stepSize = 1 / (2 * K.lip))
    (heps : G.eps ≤ K.eps ^ 2 / (36 * K.lip))
    (hprom : K.SatisfiesPromise)
    {w : Vec 2 ⊕ (Vec 2 × Vec 2)} (hw : G.IsSolution w) :
    ∃ u : Vec 2 ⊕ (Vec 2 × Vec 2), K.IsSolution u := by
  rcases w with x | ⟨x, y⟩
  · rcases hw with ⟨hxD, hval⟩
    rw [hGdom] at hxD
    let P := projBox (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => N)
    let x' := GDStep G.stepSize K.gradF P x
    have hx'D : (box2DDomain N hN).mem x' := (projBox2D_isProjMap hN).1 _
    have hxK : K.domain.mem x := hdom.symm ▸ hxD
    have hx'K : K.domain.mem x' := hdom.symm ▸ hx'D
    have hprom_xx' := hprom x x' hxK hx'K
    have hprom_x'x := hprom x' x hx'K hxK
    have hη_le : G.stepSize ≤ 1 / K.lip := by
      rw [hη]
      have h1 : 0 < K.lip := K.lip_pos
      exact one_div_le_one_div_of_le h1 (by linarith)
    have hdesc := gd_descent_lemma (projBox2D_isProjMap hN) K.lip_pos G.stepSize_pos hη_le hxD
      hprom_xx'.2.2
    have hcoeff : 1 / (2 * G.stepSize) = K.lip := by
      rw [hη]; field_simp [ne_of_gt K.lip_pos]
    have hx'_eq : GDStep G.stepSize G.gradF G.proj x = x' := by rw [hGproj, hGg]
    rw [hGf, hx'_eq] at hval
    have hsq_le : K.lip * sqNorm (fun i => x i - x' i) ≤ G.eps := by
      rw [← hcoeff]; linarith
    have hdist_sq : K.lip * (l2Dist x x') ^ 2 ≤ G.eps := by
      rwa [l2Dist, l2Norm_sq]
    have hgrad_x'x : l2Dist (K.gradF x') (K.gradF x) ≤ K.lip * l2Dist x x' := by
      simpa only [l2Dist_symm x' x] using hprom_x'x.2.1
    have hkkt0 := pgd_fixedPoint_to_epsKKT hN G.stepSize_pos (le_of_lt K.lip_pos) hxD
      hgrad_x'x (le_refl (l2Dist x x'))
    have heps_bound : 2 * (K.lip + 1 / G.stepSize) * l2Dist x x' ≤ K.eps := by
      have hsumL : K.lip + 1 / G.stepSize = 3 * K.lip := by
        rw [hη]; field_simp [ne_of_gt K.lip_pos]; ring
      rw [hsumL]
      have hsq_b : (2 * (3 * K.lip) * l2Dist x x') ^ 2 ≤ K.eps ^ 2 := by
        calc
          (2 * (3 * K.lip) * l2Dist x x') ^ 2
              = 36 * K.lip * (K.lip * (l2Dist x x') ^ 2) := by ring
          _ ≤ 36 * K.lip * G.eps := by
              exact mul_le_mul_of_nonneg_left hdist_sq (by linarith [K.lip_pos])
          _ ≤ 36 * K.lip * (K.eps ^ 2 / (36 * K.lip)) :=
              mul_le_mul_of_nonneg_left heps (by linarith [K.lip_pos])
          _ = K.eps ^ 2 := by field_simp [ne_of_gt K.lip_pos]
      by_contra hlt
      push Not at hlt
      nlinarith [K.eps_pos, K.lip_pos, l2Dist_nonneg x x']
    refine ⟨Sum.inl x', ?_⟩
    dsimp only [KKTInstance.IsSolution]
    rw [hdom]
    exact isEpsKKTL2_mono heps_bound hkkt0
  · exfalso
    dsimp only [GDLocalSearchInstance.IsSolution] at hw
    rw [hGdom, hGf, hGg, hGL, ← hdom] at hw
    exact K.promise_no_violation hprom hw

/-- Constructive `[0, 1]²` `GD-LocalSearch` instance embedding `(eol, iter)` via FGHS §4–§5. -/
noncomputable def fghsGDInstance {eolN iterN : Nat} (heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (iter : PreprocIterInstance iterN) :
    GDLocalSearchInstance 4 2 :=
  let K := fghsKKTInstance heol eol iter
  { eps := K.eps ^ 2 / (36 * K.lip)
    eps_pos := by have := K.eps_pos; have := K.lip_pos; positivity
    stepSize := 1 / (2 * K.lip)
    stepSize_pos := by have := K.lip_pos; positivity
    lip := K.lip
    lip_pos := K.lip_pos
    domain := box2DDomain 1 zero_le_one
    proj := projBox (fun _ => 0) (fun _ => 1)
    proj_spec := projBox2D_isProjMap zero_le_one
    f := K.f
    gradF := K.gradF }

/-- `fghsGDInstance` satisfies `SatisfiesPromise` (`0` Lipschitz or Taylor violations). -/
theorem fghsGDInstance_promise {eolN iterN : Nat} (heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (iter : PreprocIterInstance iterN) :
    (fghsGDInstance heol eol iter).SatisfiesPromise :=
  fghsKKTInstance_promise heol eol iter

/-- **FGHS Theorem 5.1 (`fghs_either_solution_to_gd_local_search`):**
Any solution to the promise-valid `[0, 1]²` `GD-LocalSearch` instance `fghsGDInstance heol eol iter`
maps directly to an explicit solution of `EitherSolution eol iter`. -/
theorem fghs_either_solution_to_gd_local_search {eolN iterN : Nat} (heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (iter : PreprocIterInstance iterN)
    {w : Vec 2 ⊕ (Vec 2 × Vec 2)} (hw : (fghsGDInstance heol eol iter).IsSolution w) :
    ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s := by
  obtain ⟨u, hu⟩ := gdLocalSearch_2d_to_kkt zero_le_one (fghsKKTInstance heol eol iter) rfl
    (fghsGDInstance heol eol iter) rfl rfl rfl rfl rfl rfl (le_refl _)
    (fghsKKTInstance_promise heol eol iter) hw
  exact fghs_either_solution_to_2d_kkt_promise heol eol iter hu

/-! ## Section 3: Daskalakis–Papadimitriou (`SODA '11`) `ContinuousLocalOpt`, `ContractionMap`, & `SymmLCP` -/

/-- Daskalakis–Papadimitriou (`SODA '11`) `ContinuousLocalOpt` search instance on `[0, 1]^d`:
given purported `L`-Lipschitz objective `f : Vec d → ℝ` and step map `g : Vec d → Vec d`,
find either `x ∈ [0, 1]^d` with `g x ∉ [0, 1]^d` or `f (g x) ≥ f x - eps`, or a Lipschitz
violation `(x, y) ∈ ([0, 1]^d)²`. -/
structure ContinuousLocalOptInstance (d : Nat) where
  eps : ℝ -- Progress threshold `ε > 0`.
  eps_pos : 0 < eps -- Proof that `0 < eps`.
  lip : ℝ -- Purported Lipschitz constant `L > 0`.
  lip_pos : 0 < lip -- Proof that `0 < lip`.
  f : Vec d → ℝ -- Continuous potential function `f`.
  g : Vec d → Vec d -- Continuous update map `g`.

/-- Total solution predicate for `ContinuousLocalOptInstance d`. -/
def ContinuousLocalOptInstance.IsSolution {d : Nat} (I : ContinuousLocalOptInstance d)
    (w : Vec d ⊕ (Vec d × Vec d)) : Prop :=
  match w with
  | Sum.inl x =>
      UnitBoxMem x ∧ (¬ UnitBoxMem (I.g x) ∨ I.f (I.g x) ≥ I.f x - I.eps)
  | Sum.inr ⟨x, y⟩ =>
      UnitBoxMem x ∧ UnitBoxMem y ∧
        (|I.f x - I.f y| > I.lip * l2Dist x y ∨
         l2Dist (I.g x) (I.g y) > I.lip * l2Dist x y)

/-- Promise predicate for `ContinuousLocalOptInstance d`: `g` preserves `[0, 1]^d` and both
`f` and `g` are globally `L`-Lipschitz on `[0, 1]^d`. -/
def ContinuousLocalOptInstance.SatisfiesPromise {d : Nat} (I : ContinuousLocalOptInstance d) : Prop :=
  (∀ x : Vec d, UnitBoxMem x → UnitBoxMem (I.g x)) ∧
  ∀ x y : Vec d, UnitBoxMem x → UnitBoxMem y →
    |I.f x - I.f y| ≤ I.lip * l2Dist x y ∧ l2Dist (I.g x) (I.g y) ≤ I.lip * l2Dist x y

/-- Under `SatisfiesPromise`, no pair `(x, y)` is a violation of `ContinuousLocalOptInstance`. -/
theorem ContinuousLocalOptInstance.promise_no_violation {d : Nat}
    {I : ContinuousLocalOptInstance d} (hp : I.SatisfiesPromise) {x y : Vec d} :
    ¬ (UnitBoxMem x ∧ UnitBoxMem y ∧
        (|I.f x - I.f y| > I.lip * l2Dist x y ∨
         l2Dist (I.g x) (I.g y) > I.lip * l2Dist x y)) := by
  rintro ⟨hx, hy, h | h⟩
  · exact absurd h (not_lt.mpr (hp.2 x y hx hy).1)
  · exact absurd h (not_lt.mpr (hp.2 x y hx hy).2)

/-- Helper: `GDStep` with `L`-Lipschitz gradient and `projUnitBox` is `(1 + η * L)`-Lipschitz. -/
theorem gdStep_unitBox_lipschitz {d : Nat} {gradF : Vec d → Vec d} {η L : ℝ}
    (hη : 0 ≤ η) (x y : Vec d)
    (hg : l2Dist (gradF x) (gradF y) ≤ L * l2Dist x y) :
    l2Dist (GDStep η gradF projUnitBox x) (GDStep η gradF projUnitBox y) ≤
      (1 + η * L) * l2Dist x y := by
  dsimp only [GDStep, projUnitBox]
  have hproj := projBox_nonexpansive (fun _ : Fin d => zero_le_one)
    (fun i => x i - η * gradF x i) (fun i => y i - η * gradF y i)
  have htri : l2Dist (fun i => x i - η * gradF x i) (fun i => y i - η * gradF y i) ≤
      l2Dist x y + η * l2Dist (gradF x) (gradF y) := by
    have hsplit : (fun i => (x i - η * gradF x i) - (y i - η * gradF y i)) =
        (fun i => (x i - y i) + (-η * (gradF x i - gradF y i))) := by
      funext i; ring
    have hnorm := l2Norm_add_le (fun i => x i - y i) (fun i => -η * (gradF x i - gradF y i))
    have hscale : l2Norm (fun i => -η * (gradF x i - gradF y i)) = η * l2Dist (gradF x) (gradF y) := by
      simp only [l2Dist, l2Norm, sqNorm]
      have hsq : ∑ i : Fin d, (-η * (gradF x i - gradF y i)) ^ 2 =
          η ^ 2 * ∑ i : Fin d, (gradF x i - gradF y i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
    change l2Norm (fun i => (x i - η * gradF x i) - (y i - η * gradF y i)) ≤ _
    rw [← hsplit, hscale] at hnorm
    exact hnorm
  have hmul : η * l2Dist (gradF x) (gradF y) ≤ (η * L) * l2Dist x y := by
    calc
      η * l2Dist (gradF x) (gradF y) ≤ η * (L * l2Dist x y) := mul_le_mul_of_nonneg_left hg hη
      _ = (η * L) * l2Dist x y := by ring
  exact le_trans hproj (by linarith [show (1 + η * L) * l2Dist x y = l2Dist x y + (η * L) * l2Dist x y by ring])

/-- Package any `GDLocalSearchInstance` on `[0, 1]^d` (`proj = projUnitBox`, `domain.mem ↔ UnitBoxMem`)
as a `ContinuousLocalOptInstance d`. -/
noncomputable def gdLocalSearchToContinuousLocalOpt {m d : Nat}
    (G : GDLocalSearchInstance m d) : ContinuousLocalOptInstance d where
  eps := G.eps
  eps_pos := G.eps_pos
  lip := G.lip + (1 + G.stepSize * G.lip)
  lip_pos := by have := G.lip_pos; have := G.stepSize_pos; positivity
  f := G.f
  g := GDStep G.stepSize G.gradF projUnitBox

/-- **Reduction `GD-LocalSearch ≤ ContinuousLocalOpt` (`gdLocalSearch_unitBox_to_continuousLocalOpt`):**
Whenever `G.domain.mem ↔ UnitBoxMem` and `G.proj = projUnitBox`, every solution (including any
Lipschitz violation!) of `gdLocalSearchToContinuousLocalOpt G` yields an explicit solution of `G`,
and `G.SatisfiesPromise` implies `SatisfiesPromise` of the reduced instance. -/
theorem gdLocalSearch_unitBox_to_continuousLocalOpt {m d : Nat} (G : GDLocalSearchInstance m d)
    (hdom : ∀ x : Vec d, G.domain.mem x ↔ UnitBoxMem x)
    (hproj : G.proj = projUnitBox) :
    (G.SatisfiesPromise → (gdLocalSearchToContinuousLocalOpt G).SatisfiesPromise) ∧
    (∀ w : Vec d ⊕ (Vec d × Vec d),
      (gdLocalSearchToContinuousLocalOpt G).IsSolution w →
      ∃ u : Vec d ⊕ (Vec d × Vec d), G.IsSolution u) := by
  constructor
  · intro hp
    refine ⟨fun x _ => projUnitBox_mem _, fun x y hx hy => ?_⟩
    have hpxy := hp x y ((hdom x).mpr hx) ((hdom y).mpr hy)
    have hL0 : 0 ≤ G.lip := le_of_lt G.lip_pos
    have hη0 : 0 ≤ G.stepSize := le_of_lt G.stepSize_pos
    have hstep := gdStep_unitBox_lipschitz hη0 x y hpxy.2.1
    have hd_nn := l2Dist_nonneg x y
    refine ⟨le_trans hpxy.1 ?_, le_trans hstep ?_⟩
    · have : 0 ≤ (1 + G.stepSize * G.lip) * l2Dist x y := by positivity
      dsimp [gdLocalSearchToContinuousLocalOpt]; linarith
    · have : 0 ≤ G.lip * l2Dist x y := mul_nonneg hL0 hd_nn
      dsimp [gdLocalSearchToContinuousLocalOpt]; linarith
  · rintro (x | ⟨x, y⟩) hw
    · rcases hw with ⟨hx, hnot | hval⟩
      · exact False.elim (hnot (projUnitBox_mem _))
      · refine ⟨Sum.inl x, (hdom x).mpr hx, ?_⟩
        simpa [gdLocalSearchToContinuousLocalOpt, hproj] using hval
    · rcases hw with ⟨hx, hy, hf | hg⟩
      · refine ⟨Sum.inr ⟨x, y⟩, (hdom x).mpr hx, (hdom y).mpr hy, Or.inl ?_⟩
        dsimp [gdLocalSearchToContinuousLocalOpt] at hf
        have : 0 ≤ (1 + G.stepSize * G.lip) * l2Dist x y := by
          have := G.stepSize_pos; have := G.lip_pos; have := l2Dist_nonneg x y; positivity
        linarith
      · refine ⟨Sum.inr ⟨x, y⟩, (hdom x).mpr hx, (hdom y).mpr hy, Or.inr (Or.inl ?_)⟩
        by_contra hle
        push Not at hle
        have hstep := gdStep_unitBox_lipschitz (le_of_lt G.stepSize_pos) x y hle
        have hL0 : 0 ≤ G.lip := le_of_lt G.lip_pos
        have hd_nn := l2Dist_nonneg x y
        dsimp [gdLocalSearchToContinuousLocalOpt] at hg
        linarith [mul_nonneg hL0 hd_nn]

/-- **FGHS `EitherSolution → ContinuousLocalOpt` (`fghs_either_solution_to_continuous_local_opt`):**
Every solution of the promise-valid 2D `ContinuousLocalOptInstance` constructed from `(eol, iter)`
yields an explicit solution of `EitherSolution eol iter`. -/
theorem fghs_either_solution_to_continuous_local_opt {eolN iterN : Nat} (heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (iter : PreprocIterInstance iterN) :
    (gdLocalSearchToContinuousLocalOpt (fghsGDInstance heol eol iter)).SatisfiesPromise ∧
    (∀ {w : Vec 2 ⊕ (Vec 2 × Vec 2)},
      (gdLocalSearchToContinuousLocalOpt (fghsGDInstance heol eol iter)).IsSolution w →
      ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s) := by
  have hred := gdLocalSearch_unitBox_to_continuousLocalOpt (fghsGDInstance heol eol iter)
    (fun x => unitBoxMem_two_iff_box2DDomain.symm) rfl
  refine ⟨hred.1 (fghsGDInstance_promise heol eol iter), fun {w} hw => ?_⟩
  obtain ⟨u, hu⟩ := hred.2 w hw
  exact fghs_either_solution_to_gd_local_search heol eol iter hu

/-- Daskalakis–Papadimitriou (`SODA '11`) `ContractionMap` search instance on `[0, 1]^d`:
given `T : Vec d → Vec d` purportedly `(1 - δ)`-contractive (`0 < δ < 1`), find `x ∈ [0, 1]^d`
with `T x ∉ [0, 1]^d` or `l2Dist (T x) x ≤ ε`, or a contraction violation `(x, y)`. -/
structure ContractionMapInstance (d : Nat) where
  eps : ℝ -- Fixed-point precision `ε > 0`.
  eps_pos : 0 < eps -- Proof that `0 < eps`.
  delta : ℝ -- Contraction slack `0 < δ < 1`.
  delta_pos : 0 < delta -- Proof that `0 < delta`.
  delta_lt_one : delta < 1 -- Proof that `delta < 1`.
  T : Vec d → Vec d -- Contraction map `T : [0, 1]^d → [0, 1]^d`.

/-- Total solution predicate for `ContractionMapInstance d`. -/
def ContractionMapInstance.IsSolution {d : Nat} (I : ContractionMapInstance d)
    (w : Vec d ⊕ (Vec d × Vec d)) : Prop :=
  match w with
  | Sum.inl x => UnitBoxMem x ∧ (¬ UnitBoxMem (I.T x) ∨ l2Dist (I.T x) x ≤ I.eps)
  | Sum.inr ⟨x, y⟩ =>
      UnitBoxMem x ∧ UnitBoxMem y ∧ l2Dist (I.T x) (I.T y) > (1 - I.delta) * l2Dist x y

/-- Reduce `ContractionMapInstance d` to `ContinuousLocalOptInstance d` via `Φ(x) = l2Dist (T x) x`
and `g(x) = T(x)` (`DP '11` §3). -/
noncomputable def contractionMapToContinuousLocalOpt {d : Nat} (I : ContractionMapInstance d) :
    ContinuousLocalOptInstance d where
  eps := I.delta * I.eps
  eps_pos := mul_pos I.delta_pos I.eps_pos
  lip := 2 - I.delta
  lip_pos := by linarith [I.delta_lt_one]
  f := fun x => l2Dist (I.T x) x
  g := I.T

/-- **DP '11 Reduction (`contractionMap_to_continuousLocalOpt`):**
Every solution (including Lipschitz violations) of `contractionMapToContinuousLocalOpt I` yields
an explicit solution of `ContractionMapInstance I`. -/
theorem contractionMap_to_continuousLocalOpt {d : Nat} (I : ContractionMapInstance d)
    {w : Vec d ⊕ (Vec d × Vec d)}
    (hw : (contractionMapToContinuousLocalOpt I).IsSolution w) :
    ∃ u : Vec d ⊕ (Vec d × Vec d), I.IsSolution u := by
  rcases w with x | ⟨x, y⟩
  · rcases hw with ⟨hx, hnot | hval⟩
    · exact ⟨Sum.inl x, hx, Or.inl hnot⟩
    · by_cases hTx : UnitBoxMem (I.T x)
      · by_cases hcon : l2Dist (I.T (I.T x)) (I.T x) > (1 - I.delta) * l2Dist (I.T x) x
        · exact ⟨Sum.inr ⟨I.T x, x⟩, hTx, hx, hcon⟩
        · have hle : l2Dist (I.T (I.T x)) (I.T x) ≤ (1 - I.delta) * l2Dist (I.T x) x :=
            le_of_not_gt hcon
          dsimp [contractionMapToContinuousLocalOpt] at hval
          have hdel : I.delta * l2Dist (I.T x) x ≤ I.delta * I.eps := by linarith
          have hfin : l2Dist (I.T x) x ≤ I.eps := le_of_mul_le_mul_left hdel I.delta_pos
          exact ⟨Sum.inl x, hx, Or.inr hfin⟩
      · exact ⟨Sum.inl x, hx, Or.inl hTx⟩
  · rcases hw with ⟨hx, hy, hf | hg⟩
    · by_contra hno
      have hcon : l2Dist (I.T x) (I.T y) ≤ (1 - I.delta) * l2Dist x y := by
        by_contra hgt
        exact hno ⟨Sum.inr ⟨x, y⟩, hx, hy, lt_of_not_ge hgt⟩
      have htri1 : l2Dist (I.T x) x ≤ l2Dist (I.T x) (I.T y) + l2Dist (I.T y) y + l2Dist y x := by
        calc
          l2Dist (I.T x) x ≤ l2Dist (I.T x) (I.T y) + l2Dist (I.T y) x :=
            l2Dist_triangle (I.T x) (I.T y) x
          _ ≤ l2Dist (I.T x) (I.T y) + (l2Dist (I.T y) y + l2Dist y x) :=
            add_le_add le_rfl (l2Dist_triangle (I.T y) y x)
          _ = l2Dist (I.T x) (I.T y) + l2Dist (I.T y) y + l2Dist y x := by ring
      have htri2 : l2Dist (I.T y) y ≤ l2Dist (I.T y) (I.T x) + l2Dist (I.T x) x + l2Dist x y := by
        calc
          l2Dist (I.T y) y ≤ l2Dist (I.T y) (I.T x) + l2Dist (I.T x) y :=
            l2Dist_triangle (I.T y) (I.T x) y
          _ ≤ l2Dist (I.T y) (I.T x) + (l2Dist (I.T x) x + l2Dist x y) :=
            add_le_add le_rfl (l2Dist_triangle (I.T x) x y)
          _ = l2Dist (I.T y) (I.T x) + l2Dist (I.T x) x + l2Dist x y := by ring
      rw [l2Dist_symm y x] at htri1
      rw [l2Dist_symm (I.T y) (I.T x)] at htri2
      have habs : |l2Dist (I.T x) x - l2Dist (I.T y) y| ≤ l2Dist (I.T x) (I.T y) + l2Dist x y :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp [contractionMapToContinuousLocalOpt] at hf
      linarith [show (2 - I.delta) * l2Dist x y = (1 - I.delta) * l2Dist x y + l2Dist x y by ring]
    · have h1 : (1 - I.delta) * l2Dist x y ≤ (2 - I.delta) * l2Dist x y := by
        nlinarith [l2Dist_nonneg x y]
      dsimp [contractionMapToContinuousLocalOpt] at hg
      exact ⟨Sum.inr ⟨x, y⟩, hx, hy, lt_of_le_of_lt h1 hg⟩

private theorem abs_dot_le_l2Norm_mul {n : Nat} (a b : Vec n) :
    |dot a b| ≤ l2Norm a * l2Norm b := by
  have hneg : dot (fun i => -a i) b = -dot a b := by
    simp only [dot, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnorm_neg : l2Norm (fun i => -a i) = l2Norm a := by
    simp only [l2Norm, sqNorm]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  have h1 := dot_le_l2Norm_mul a b
  have h2 := dot_le_l2Norm_mul (fun i => -a i) b
  rw [hneg, hnorm_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem unitBoxMem_l2Norm_le {d : Nat} {x : Vec d} (hx : UnitBoxMem x) :
    l2Norm x ≤ (d : ℝ) := by
  rw [l2Norm, Real.sqrt_le_left (Nat.cast_nonneg d)]
  have hsum : sqNorm x ≤ (d : ℝ) := by
    calc
      sqNorm x = ∑ i : Fin d, (x i) ^ 2 := rfl
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          obtain ⟨h0, h1⟩ := hx i; nlinarith
      _ = (d : ℝ) := by simp
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases d with _ | d'
    · norm_num
    · have h1 : (1 : ℝ) ≤ ((d' + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos d'
      nlinarith
  exact le_trans hsum hd_sq

private def unitBoxA (d : Nat) (i : Fin (d + d)) : Vec d := fun j =>
  if i.val < d then (if j.val = i.val then -1 else 0)
  else (if j.val = i.val - d then 1 else 0)

private theorem unitBoxA_dot_lo {d : Nat} (k : Fin d) (x : Vec d) :
    dot (unitBoxA d (Fin.castAdd d k)) x = -x k := by
  simp only [unitBoxA, dot, Fin.val_castAdd, k.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne; have hne' : j.val ≠ k.val := fun h => hne (Fin.ext h); simp [hne']
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem unitBoxA_dot_hi {d : Nat} (k : Fin d) (x : Vec d) :
    dot (unitBoxA d (Fin.natAdd d k)) x = x k := by
  simp only [unitBoxA, dot, Fin.val_natAdd, Nat.not_lt_of_ge (Nat.le_add_right d k.val),
    ↓reduceIte, Nat.add_sub_cancel_left]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne; have hne' : j.val ≠ k.val := fun h => hne (Fin.ext h); simp [hne']
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Explicit polytope domain `[0, 1]^d` represented with `d + d` box constraints. -/
noncomputable def unitBoxDomain (d : Nat) : PolytopeDomain (d + d) d where
  A := unitBoxA d
  b i := if i.val < d then 0 else 1
  witness _ := 0
  witness_mem i := by
    simp only [unitBoxA, dot]
    split_ifs <;> simp
  radius := d
  radius_nonneg := Nat.cast_nonneg d
  bounded x hx := by
    refine unitBoxMem_l2Norm_le fun k => ?_
    have hlo := hx (Fin.castAdd d k)
    have hhi := hx (Fin.natAdd d k)
    rw [unitBoxA_dot_lo] at hlo
    rw [unitBoxA_dot_hi] at hhi
    simp only [Fin.val_castAdd, k.isLt, ↓reduceIte] at hlo
    have hnot : ¬ ((Fin.natAdd d k).val < d) := by simp
    simp only [hnot, ↓reduceIte] at hhi
    exact ⟨by linarith, hhi⟩

/-- Membership in `unitBoxDomain d` is equivalent to `UnitBoxMem`. -/
theorem unitBoxDomain_mem_iff {d : Nat} {x : Vec d} :
    (unitBoxDomain d).mem x ↔ UnitBoxMem x := by
  constructor
  · intro hx k
    have hlo := hx (Fin.castAdd d k)
    have hhi := hx (Fin.natAdd d k)
    change dot (unitBoxA d (Fin.castAdd d k)) x ≤ (unitBoxDomain d).b (Fin.castAdd d k) at hlo
    change dot (unitBoxA d (Fin.natAdd d k)) x ≤ (unitBoxDomain d).b (Fin.natAdd d k) at hhi
    rw [unitBoxA_dot_lo] at hlo
    rw [unitBoxA_dot_hi] at hhi
    have hb0 : (unitBoxDomain d).b (Fin.castAdd d k) = 0 := by simp [unitBoxDomain]
    have hb1 : (unitBoxDomain d).b (Fin.natAdd d k) = 1 := by simp [unitBoxDomain]
    rw [hb0] at hlo
    rw [hb1] at hhi
    exact ⟨by linarith, hhi⟩
  · intro hx i
    by_cases hi : i.val < d
    · let k : Fin d := ⟨i.val, hi⟩
      have hi_eq : i = Fin.castAdd d k := Fin.ext rfl
      rw [hi_eq]
      change dot (unitBoxA d (Fin.castAdd d k)) x ≤ (unitBoxDomain d).b (Fin.castAdd d k)
      rw [unitBoxA_dot_lo]
      have hb0 : (unitBoxDomain d).b (Fin.castAdd d k) = 0 := by simp [unitBoxDomain]
      rw [hb0]; linarith [(hx k).1]
    · let k : Fin d := ⟨i.val - d, by omega⟩
      have hi_eq : i = Fin.natAdd d k := Fin.ext (by dsimp [k]; omega)
      rw [hi_eq]
      change dot (unitBoxA d (Fin.natAdd d k)) x ≤ (unitBoxDomain d).b (Fin.natAdd d k)
      rw [unitBoxA_dot_hi]
      have hb1 : (unitBoxDomain d).b (Fin.natAdd d k) = 1 := by simp [unitBoxDomain]
      rw [hb1]; exact (hx k).2

/-- `projUnitBox` satisfies `IsProjMap (unitBoxDomain d)` on `[0, 1]^d`. -/
theorem projUnitBox_isProjMap (d : Nat) : IsProjMap (unitBoxDomain d) projUnitBox :=
  ⟨fun x => unitBoxDomain_mem_iff.mpr (projUnitBox_mem x),
   fun x _ hy => projBox_variational (fun _ => zero_le_one) x (unitBoxDomain_mem_iff.mp hy)⟩

/-- Matrix-vector product `(M * v)_i = ∑ j, M i j * v j` on `ℝ^d`. -/
def matVec {d : Nat} (M : Fin d → Vec d) (v : Vec d) : Vec d :=
  fun i => dot (M i) v

private theorem matVec_sub {d : Nat} (M : Fin d → Vec d) (a b : Vec d) :
    matVec M (fun i => a i - b i) = fun j => matVec M a j - matVec M b j := by
  funext j
  simp only [matVec, dot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem symm_dot_matVec {d : Nat} (M : Fin d → Vec d)
    (hsymm : ∀ i j : Fin d, M i j = M j i) (a b : Vec d) :
    dot a (matVec M b) = dot b (matVec M a) := by
  simp only [dot, matVec]
  calc
    ∑ i : Fin d, a i * ∑ j : Fin d, M i j * b j
        = ∑ i : Fin d, ∑ j : Fin d, a i * (M i j * b j) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin d, ∑ i : Fin d, b j * (M j i * a i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [hsymm i j]; ring
    _ = ∑ j : Fin d, b j * ∑ i : Fin d, M j i * a i :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Symmetric bilinear identity for `SymmLCP` quadratic energy `f(x) = (1/2) ⟨x, M x⟩ + ⟨q, x⟩`. -/
theorem symm_quad_taylor_identity {d : Nat} (M : Fin d → Vec d)
    (hsymm : ∀ i j : Fin d, M i j = M j i) (q x y : Vec d) :
    ((1 / 2 : ℝ) * dot y (matVec M y) + dot q y) -
      ((1 / 2 : ℝ) * dot x (matVec M x) + dot q x) -
      dot (fun i => matVec M x i + q i) (fun i => y i - x i) =
    (1 / 2 : ℝ) * dot (fun i => y i - x i) (matVec M (fun i => y i - x i)) := by
  have hbilin : dot (fun i => y i - x i) (matVec M (fun i => y i - x i)) =
      dot y (matVec M y) - dot x (matVec M y) - dot y (matVec M x) + dot x (matVec M x) := by
    simp only [dot, matVec]
    have hterm : ∀ i : Fin d,
        (y i - x i) * ∑ j : Fin d, M i j * (y j - x j) =
          (y i * ∑ j : Fin d, M i j * y j - y i * ∑ j : Fin d, M i j * x j) -
          (x i * ∑ j : Fin d, M i j * y j - x i * ∑ j : Fin d, M i j * x j) := fun i => by
      have hrow : ∑ j : Fin d, M i j * (y j - x j) =
          (∑ j : Fin d, M i j * y j) - (∑ j : Fin d, M i j * x j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrow]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]; ring
  have hdot_lin : dot (fun i => matVec M x i + q i) (fun i => y i - x i) =
      dot y (matVec M x) - dot x (matVec M x) + dot q y - dot q x := by
    simp only [dot, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hxy := symm_dot_matVec M hsymm x y
  rw [hbilin, hdot_lin, hxy]
  ring

/-- Box-constrained symmetric Linear Complementarity (`SymmLCP`) instance on `[0, 1]^d`. -/
structure SymmLCPInstance (d : Nat) where
  M : Fin d → Vec d -- Symmetric matrix `M ∈ ℝ^{d × d}`.
  symm : ∀ i j : Fin d, M i j = M j i -- Symmetry certificate `Mᵀ = M`.
  q : Vec d -- Affine offset vector `q ∈ ℝ^d`.
  lip : ℝ -- Operator-norm bound `‖M‖ ≤ L` (`L > 0`).
  lip_pos : 0 < lip -- Proof that `0 < lip`.
  op_bound : ∀ v : Vec d, l2Norm (matVec M v) ≤ lip * l2Norm v -- Operator norm certificate.
  eps : ℝ -- Complementarity tolerance `ε > 0`.
  eps_pos : 0 < eps -- Proof that `0 < eps`.

/-- An `ε`-box-LCP solution `x ∈ [0, 1]^d` satisfies `0 ≤ x i ≤ 1`,
`x i ≠ 0 → (M x + q) i ≤ ε`, and `x i ≠ 1 → -(M x + q) i ≤ ε`. -/
def SymmLCPInstance.IsSolution {d : Nat} (I : SymmLCPInstance d) (x : Vec d) : Prop :=
  UnitBoxMem x ∧
    ∀ i : Fin d,
      (x i ≠ 0 → matVec I.M x i + I.q i ≤ I.eps) ∧
      (x i ≠ 1 → -(matVec I.M x i + I.q i) ≤ I.eps)

/-- Quadratic energy `GD-LocalSearch` reduction for `SymmLCPInstance d` on `[0, 1]^d`. -/
noncomputable def symmLCPToGDLocalSearch {d : Nat} (I : SymmLCPInstance d) :
    GDLocalSearchInstance (d + d) d where
  eps := I.eps ^ 2 / (36 * (I.lip * (d + 1) + l2Norm I.q))
  eps_pos := by have := I.eps_pos; have := I.lip_pos; have := l2Norm_nonneg I.q; positivity
  stepSize := 1 / (2 * (I.lip * (d + 1) + l2Norm I.q))
  stepSize_pos := by have := I.lip_pos; have := l2Norm_nonneg I.q; positivity
  lip := I.lip * (d + 1) + l2Norm I.q
  lip_pos := by have := I.lip_pos; have := l2Norm_nonneg I.q; positivity
  domain := unitBoxDomain d
  proj := projUnitBox
  proj_spec := projUnitBox_isProjMap d
  f := fun x => (1 / 2 : ℝ) * dot x (matVec I.M x) + dot I.q x
  gradF := fun x i => matVec I.M x i + I.q i

/-- `symmLCPToGDLocalSearch I` satisfies `SatisfiesPromise` unconditionally. -/
theorem symmLCPToGDLocalSearch_promise {d : Nat} (I : SymmLCPInstance d) :
    (symmLCPToGDLocalSearch I).SatisfiesPromise := by
  intro x y hx hy
  change (unitBoxDomain d).mem x at hx
  change (unitBoxDomain d).mem y at hy
  rw [unitBoxDomain_mem_iff] at hx hy
  have hnx : l2Norm x ≤ (d : ℝ) := unitBoxMem_l2Norm_le hx
  have hny : l2Norm y ≤ (d : ℝ) := unitBoxMem_l2Norm_le hy
  let G := symmLCPToGDLocalSearch I
  have hL_ge : I.lip ≤ G.lip := by
    dsimp [G, symmLCPToGDLocalSearch]
    have := l2Norm_nonneg I.q
    nlinarith [I.lip_pos, Nat.cast_nonneg (α := ℝ) d]
  have hgrad_diff : l2Dist (G.gradF x) (G.gradF y) ≤ I.lip * l2Dist x y := by
    have heq : (fun i => G.gradF x i - G.gradF y i) = matVec I.M (fun i => x i - y i) := by
      funext i; simp [G, symmLCPToGDLocalSearch, matVec, dot, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    change l2Norm (fun i => G.gradF x i - G.gradF y i) ≤ _
    rw [heq]
    exact I.op_bound (fun i => x i - y i)
  have htay : G.f y - G.f x - dot (G.gradF x) (fun i => y i - x i) ≤
      (G.lip / 2) * sqNorm (fun i => y i - x i) := by
    dsimp only [G, symmLCPToGDLocalSearch]
    rw [symm_quad_taylor_identity I.M I.symm I.q x y]
    have hdot := abs_dot_le_l2Norm_mul (fun i => y i - x i) (matVec I.M (fun i => y i - x i))
    have hdot_le : dot (fun i => y i - x i) (matVec I.M (fun i => y i - x i)) ≤
        l2Norm (fun i => y i - x i) * (I.lip * l2Norm (fun i => y i - x i)) :=
      le_trans (le_trans (le_abs_self _) hdot)
        (mul_le_mul_of_nonneg_left (I.op_bound _) (l2Norm_nonneg _))
    have hsq_eq : l2Norm (fun i => y i - x i) * (I.lip * l2Norm (fun i => y i - x i)) =
        I.lip * sqNorm (fun i => y i - x i) := by
      rw [show l2Norm (fun i => y i - x i) * (I.lip * l2Norm (fun i => y i - x i)) =
        I.lip * (l2Norm (fun i => y i - x i)) ^ 2 by ring, l2Norm_sq]
    have hsq_nn := sqNorm_nonneg (fun i => y i - x i)
    have hdiv : I.lip / 2 ≤ (I.lip * ((d : ℝ) + 1) + l2Norm I.q) / 2 := by
      have h0 : (0 : ℝ) ≤ I.lip * (d : ℝ) + l2Norm I.q := by
        have := I.lip_pos; have := l2Norm_nonneg I.q; positivity
      linarith
    nlinarith
  have hval : |G.f x - G.f y| ≤ G.lip * l2Dist x y := by
    dsimp only [G, symmLCPToGDLocalSearch]
    have hdiff_eq : ((1 / 2 : ℝ) * dot y (matVec I.M y) + dot I.q y) -
        ((1 / 2 : ℝ) * dot x (matVec I.M x) + dot I.q x) =
        (1 / 2 : ℝ) * dot (fun i => y i + x i) (matVec I.M (fun i => y i - x i)) +
          dot I.q (fun i => y i - x i) := by
      have hxy := symm_dot_matVec I.M I.symm x y
      have h1 : dot (fun i => y i + x i) (matVec I.M (fun i => y i - x i)) =
          dot y (matVec I.M y) - dot y (matVec I.M x) + dot x (matVec I.M y) - dot x (matVec I.M x) := by
        simp only [dot, matVec]
        have hterm : ∀ i : Fin d,
            (y i + x i) * ∑ j : Fin d, I.M i j * (y j - x j) =
              (y i * ∑ j : Fin d, I.M i j * y j - y i * ∑ j : Fin d, I.M i j * x j) +
              (x i * ∑ j : Fin d, I.M i j * y j - x i * ∑ j : Fin d, I.M i j * x j) := fun i => by
          have hrow : ∑ j : Fin d, I.M i j * (y j - x j) =
              (∑ j : Fin d, I.M i j * y j) - (∑ j : Fin d, I.M i j * x j) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrow]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      have h2 : dot I.q (fun i => y i - x i) = dot I.q y - dot I.q x := by
        simp only [dot, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2, hxy]; ring
    rw [abs_sub_comm, hdiff_eq]
    have hadd_norm : l2Norm (fun i => y i + x i) ≤ 2 * (d : ℝ) := by
      have htr := l2Norm_add_le y x
      have htr' : l2Norm (fun i => y i + x i) ≤ l2Norm y + l2Norm x := htr
      linarith
    have hdist_sym : l2Norm (fun i => y i - x i) = l2Dist x y := (l2Dist_symm x y).symm
    have hb1 := abs_dot_le_l2Norm_mul (fun i => y i + x i) (matVec I.M (fun i => y i - x i))
    have hb2 := abs_dot_le_l2Norm_mul I.q (fun i => y i - x i)
    have hop : l2Norm (matVec I.M (fun i => y i - x i)) ≤ I.lip * l2Dist x y := by
      rw [← hdist_sym]; exact I.op_bound _
    have hmul1 : (1 / 2 : ℝ) * (l2Norm (fun i => y i + x i) * l2Norm (matVec I.M (fun i => y i - x i))) ≤
        (I.lip * (d : ℝ)) * l2Dist x y := by
      have hnn1 : 0 ≤ l2Norm (matVec I.M (fun i => y i - x i)) := l2Norm_nonneg _
      have hnn2 : 0 ≤ 2 * (d : ℝ) := by positivity
      calc
        (1 / 2 : ℝ) * (l2Norm (fun i => y i + x i) * l2Norm (matVec I.M (fun i => y i - x i)))
            ≤ (1 / 2 : ℝ) * ((2 * (d : ℝ)) * (I.lip * l2Dist x y)) := by
              gcongr
        _ = (I.lip * (d : ℝ)) * l2Dist x y := by ring
    have hmul2 : l2Norm I.q * l2Norm (fun i => y i - x i) = l2Norm I.q * l2Dist x y := by
      rw [hdist_sym]
    have htri := abs_add_le ((1 / 2 : ℝ) * dot (fun i => y i + x i) (matVec I.M (fun i => y i - x i)))
      (dot I.q (fun i => y i - x i))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    have hd_nn := l2Dist_nonneg x y
    have h12 : (I.lip * (d : ℝ) + l2Norm I.q) * l2Dist x y ≤
        (I.lip * ((d : ℝ) + 1) + l2Norm I.q) * l2Dist x y := by
      nlinarith [I.lip_pos]
    linarith
  exact ⟨hval, le_trans hgrad_diff (mul_le_mul_of_nonneg_right hL_ge (l2Dist_nonneg x y)), htay⟩

/-- **Reduction `SymmLCP ≤ GD-LocalSearch` (`symmLCP_to_gdLocalSearch`):**
Every solution of `symmLCPToGDLocalSearch I` yields an explicit `ε`-box-LCP solution of
`SymmLCPInstance I`. -/
theorem symmLCP_to_gdLocalSearch {d : Nat} (I : SymmLCPInstance d)
    {w : Vec d ⊕ (Vec d × Vec d)} (hw : (symmLCPToGDLocalSearch I).IsSolution w) :
    ∃ x : Vec d, I.IsSolution x := by
  let G := symmLCPToGDLocalSearch I
  have hprom := symmLCPToGDLocalSearch_promise I
  rcases w with x | ⟨x, y⟩
  · rcases hw with ⟨hxD, hval⟩
    let x' := GDStep G.stepSize G.gradF G.proj x
    have hxmem : UnitBoxMem x := unitBoxDomain_mem_iff.mp hxD
    have hx'D : G.domain.mem x' := (projUnitBox_isProjMap d).1 _
    have hx'mem : UnitBoxMem x' := projUnitBox_mem _
    have hprom_xx' := hprom x x' hxD hx'D
    have hprom_x'x := hprom x' x hx'D hxD
    have hη_le : G.stepSize ≤ 1 / G.lip := by
      dsimp only [G, symmLCPToGDLocalSearch]
      have hLp_nn : (0 : ℝ) ≤ I.lip * ((d : ℝ) + 1) + l2Norm I.q := by
        have := I.lip_pos; have := l2Norm_nonneg I.q; positivity
      exact one_div_le_one_div_of_le (by have := I.lip_pos; have := l2Norm_nonneg I.q; positivity)
        (by linarith)
    have hdesc := gd_descent_lemma (projUnitBox_isProjMap d) G.lip_pos G.stepSize_pos hη_le hxD
      hprom_xx'.2.2
    have hcoeff : 1 / (2 * G.stepSize) = G.lip := by
      dsimp only [G, symmLCPToGDLocalSearch]
      have hLp : 0 < I.lip * ((d : ℝ) + 1) + l2Norm I.q := by
        have := I.lip_pos; have := l2Norm_nonneg I.q; positivity
      field_simp [ne_of_gt hLp]
    have hdist_sq : G.lip * (l2Dist x x') ^ 2 ≤ G.eps := by
      rw [l2Dist, l2Norm_sq]
      rw [← hcoeff]
      exact le_trans hdesc (by change G.f x - G.f x' ≤ G.eps; linarith)
    have hsumL : G.lip + 1 / G.stepSize = 3 * G.lip := by
      dsimp only [G, symmLCPToGDLocalSearch]
      have hLp : 0 < I.lip * ((d : ℝ) + 1) + l2Norm I.q := by
        have := I.lip_pos; have := l2Norm_nonneg I.q; positivity
      field_simp [ne_of_gt hLp]; ring
    have heps_bound : (G.lip + 1 / G.stepSize) * l2Dist x x' ≤ I.eps := by
      rw [hsumL]
      have hsq_b : (3 * G.lip * l2Dist x x') ^ 2 ≤ I.eps ^ 2 := by
        calc
          (3 * G.lip * l2Dist x x') ^ 2
              = 9 * G.lip * (G.lip * (l2Dist x x') ^ 2) := by ring
          _ ≤ 9 * G.lip * G.eps :=
              mul_le_mul_of_nonneg_left hdist_sq (by linarith [G.lip_pos])
          _ = 9 * G.lip * (I.eps ^ 2 / (36 * G.lip)) := rfl
          _ = I.eps ^ 2 / 4 := by
              have hLp := G.lip_pos; field_simp [ne_of_gt hLp]; ring
          _ ≤ I.eps ^ 2 := by nlinarith [sq_nonneg I.eps]
      by_contra hlt
      push Not at hlt
      nlinarith [I.eps_pos, G.lip_pos, l2Dist_nonneg x x']
    refine ⟨x', hx'mem, fun i => ?_⟩
    have hdx : |x i - x' i| ≤ l2Dist x x' := abs_coord_le_l2Norm (fun j => x j - x' j) i
    have hdg : |G.gradF x' i - G.gradF x i| ≤ G.lip * l2Dist x x' := by
      have h1 : |G.gradF x' i - G.gradF x i| ≤ l2Dist (G.gradF x') (G.gradF x) :=
        abs_coord_le_l2Norm (fun j => G.gradF x' j - G.gradF x j) i
      have h2 : l2Dist (G.gradF x') (G.gradF x) ≤ G.lip * l2Dist x x' := by
        simpa only [l2Dist_symm x' x] using hprom_x'x.2.1
      exact le_trans h1 h2
    have hx'i : x' i = Max.max 0 (Min.min 1 (x i - G.stepSize * G.gradF x i)) := rfl
    have hc := pgd_box_coord_kkt_residual zero_le_one (hxmem i).1 (hxmem i).2
      G.stepSize_pos (le_of_lt G.lip_pos) (by simpa only [hx'i] using hdx) hdg
    rw [← hx'i] at hc
    rcases hc with ⟨hμlo, hμhi, hsl_lo, hsl_hi, hres⟩
    have hres_eps : |G.gradF x' i - (if x' i = 0 then Max.max (G.gradF x' i) 0 else 0) +
        (if x' i = 1 then Max.max (-G.gradF x' i) 0 else 0)| ≤ I.eps :=
      le_trans hres heps_bound
    have hres_bounds := abs_le.mp hres_eps
    constructor
    · intro hne0
      have hmlo : (if x' i = 0 then Max.max (G.gradF x' i) 0 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => absurd h hne0
      rw [hmlo, sub_zero] at hres_bounds
      have hmhi_nn : 0 ≤ if x' i = 1 then Max.max (-G.gradF x' i) 0 else 0 := hμhi
      change matVec I.M x' i + I.q i ≤ I.eps
      have hg_def : G.gradF x' i = matVec I.M x' i + I.q i := rfl
      linarith
    · intro hne1
      have hmhi : (if x' i = 1 then Max.max (-G.gradF x' i) 0 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => absurd h hne1
      rw [hmhi, add_zero] at hres_bounds
      have hmlo_nn : 0 ≤ if x' i = 0 then Max.max (G.gradF x' i) 0 else 0 := hμlo
      change -(matVec I.M x' i + I.q i) ≤ I.eps
      have hg_def : G.gradF x' i = matVec I.M x' i + I.q i := rfl
      linarith
  · exact False.elim (G.promise_no_violation hprom hw)

/-! ## Section 4: Query/Discrete Upper Bounds (`ContinuousLocalOpt ∈ PLS` and `ContinuousLocalOpt ∈ PPAD`) -/

/-- Injectively encode `f : Fin d → Fin K` (`0 < K`) as a single index in `Fin (K ^ d)`. -/
def vecFinEncode : {d : Nat} → (K : Nat) → 0 < K → (Fin d → Fin K) → Fin (K ^ d)
  | 0, _, _, _ => ⟨0, by simp⟩
  | d + 1, K, hK, f =>
      let tail := vecFinEncode K hK (fun i => f i.succ)
      ⟨(f 0).val + K * tail.val, by
        have h0 : (f 0).val < K := (f 0).isLt
        have ht : tail.val < K ^ d := tail.isLt
        have h1 : (f 0).val + K * tail.val < K * (tail.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : K * (tail.val + 1) ≤ K * K ^ d := Nat.mul_le_mul_left K ht
        have h3 : K ^ (d + 1) = K * K ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        omega⟩

/-- Decode an index in `Fin (K ^ d)` (`0 < K`) back to `Fin d → Fin K`. -/
def vecFinDecode : {d : Nat} → (K : Nat) → 0 < K → Fin (K ^ d) → (Fin d → Fin K)
  | 0, _, _, _ => Fin.elim0
  | d + 1, K, hK, idx =>
      let head : Fin K := ⟨idx.val % K, Nat.mod_lt _ hK⟩
      let tail := vecFinDecode K hK ⟨idx.val / K, by
        have hlt : idx.val < K * K ^ d := by
          simpa only [Nat.pow_succ, Nat.mul_comm] using idx.isLt
        exact Nat.div_lt_of_lt_mul hlt⟩
      Fin.cons head tail

/-- Decoding cancels `vecFinEncode` identically for all `d` and `0 < K`. -/
theorem vecFinDecode_encode :
    ∀ {d : Nat} (K : Nat) (hK : 0 < K) (f : Fin d → Fin K),
      vecFinDecode K hK (vecFinEncode K hK f) = f
  | 0, _, _, f => funext fun i => Fin.elim0 i
  | d + 1, K, hK, f => by
      let tail := vecFinEncode K hK (fun i => f i.succ)
      have h0 : ((f 0).val + K * tail.val) % K = (f 0).val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      have hdiv : ((f 0).val + K * tail.val) / K = tail.val := by
        rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      funext i
      cases i using Fin.cases with
      | zero =>
          simp only [vecFinEncode, vecFinDecode, Fin.cons_zero]
          exact Fin.ext h0
      | succ j =>
          have ih := vecFinDecode_encode K hK (fun k => f k.succ)
          simp only [vecFinEncode, vecFinDecode, Fin.cons_succ]
          have heq : (⟨((f 0).val + K * tail.val) / K, by
              have hlt : (f 0).val + K * tail.val < K * K ^ d := by
                have hlt1 := (vecFinEncode K hK f).isLt
                simpa only [vecFinEncode, Nat.pow_succ, Nat.mul_comm] using hlt1
              exact Nat.div_lt_of_lt_mul hlt⟩ : Fin (K ^ d)) = tail := Fin.ext hdiv
          rw [heq, ih]

/-- Grid step denominator `N ≥ 1` matching Lipschitz discretization error `≤ ε / 2` on `[0, 1]^d`. -/
noncomputable def iterGridDenom {d : Nat} (I : ContinuousLocalOptInstance d) : Nat :=
  Nat.ceil (2 * I.lip * (d : ℝ) / I.eps) + 1

private theorem iterGridDenom_pos {d : Nat} (I : ContinuousLocalOptInstance d) :
    0 < iterGridDenom I :=
  Nat.succ_pos _

/-- Potential bucket cap `B ≥ 2` for `ContinuousLocalOpt → Iter`. -/
noncomputable def iterBucketCap {d : Nat} (I : ContinuousLocalOptInstance d) : Nat :=
  Nat.ceil (4 * I.lip * (d : ℝ) / I.eps) + 2

/-- Grid point in `[0, 1]^d` indexed by `p : Fin d → Fin (N + 1)` at resolution `N`. -/
noncomputable def iterGridPt {d : Nat} (N : Nat) (p : Fin d → Fin (N + 1)) : Vec d :=
  fun j => ((p j).val : ℝ) / (N : ℝ)

private theorem iterGridPt_mem {d N : Nat} (hN : 0 < N) (p : Fin d → Fin (N + 1)) :
    UnitBoxMem (iterGridPt N p) := fun j => by
  dsimp only [iterGridPt]
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hle : ((p j).val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (p j).isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN0), (div_le_one hN0).mpr hle⟩

/-- Snap `y ∈ ℝ^d` to grid coordinates `Fin d → Fin (N + 1)`. -/
noncomputable def iterSnap {d : Nat} (N : Nat) (y : Vec d) : Fin d → Fin (N + 1) :=
  fun j => ⟨min N (Nat.floor (Max.max 0 (y j) * (N : ℝ))),
    Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem iterSnap_dist {d N : Nat} (hN : 0 < N) {y : Vec d} (hy : UnitBoxMem y) :
    l2Dist (iterGridPt N (iterSnap N y)) y ≤ (d : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord : ∀ j : Fin d, |iterGridPt N (iterSnap N y) j - y j| ≤ 1 / (N : ℝ) := by
    intro j
    obtain ⟨hy0, hy1⟩ := hy j
    have hmax : Max.max 0 (y j) = y j := max_eq_right hy0
    let k := Nat.floor (y j * (N : ℝ))
    have hk_le : k ≤ N := by
      by_contra hlt
      have hsucc : N + 1 ≤ k := Nat.lt_of_not_ge hlt
      have hk_real : ((N + 1 : Nat) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsucc
      have hfl := Nat.floor_le (mul_nonneg hy0 (le_of_lt hNpos))
      have hyn : y j * (N : ℝ) ≤ (N : ℝ) := by nlinarith
      have hcast : ((N + 1 : Nat) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      linarith
    have hfl_le : (k : ℝ) ≤ y j * (N : ℝ) := Nat.floor_le (mul_nonneg hy0 (le_of_lt hNpos))
    have hfl_lt : y j * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv_le : (k : ℝ) / (N : ℝ) ≤ y j := (div_le_iff₀ hNpos).mpr hfl_le
    have hdiv_lt : y j < ((k : ℝ) + 1) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr hfl_lt
    have heq_grid : iterGridPt N (iterSnap N y) j = (k : ℝ) / (N : ℝ) := by
      dsimp only [iterGridPt, iterSnap]
      rw [hmax]
      change ((min N k : Nat) : ℝ) / (N : ℝ) = (k : ℝ) / (N : ℝ)
      rw [min_eq_right hk_le]
    rw [heq_grid, abs_le]
    have h1 : ((k : ℝ) + 1) / (N : ℝ) = (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
    exact ⟨by linarith, by linarith⟩
  rw [l2Dist, l2Norm, Real.sqrt_le_left (div_nonneg (Nat.cast_nonneg d) (le_of_lt hNpos))]
  have hsum : sqNorm (fun j => iterGridPt N (iterSnap N y) j - y j) ≤
      (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by
    calc
      sqNorm (fun j => iterGridPt N (iterSnap N y) j - y j)
          ≤ ∑ _j : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ => by
            have habs := abs_le.mp (hcoord j)
            nlinarith
      _ = (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases d with _ | d'
    · norm_num
    · have h1 : (1 : ℝ) ≤ ((d' + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos d'
      nlinarith
  have hsq_div : (d : ℝ) * (1 / (N : ℝ)) ^ 2 ≤ ((d : ℝ) / (N : ℝ)) ^ 2 := by
    rw [show ((d : ℝ) / (N : ℝ)) ^ 2 = (d : ℝ) ^ 2 * (1 / (N : ℝ)) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)
  exact le_trans hsum hsq_div

private theorem iterGridDenom_lip_bound {d : Nat} (I : ContinuousLocalOptInstance d) :
    I.lip * ((d : ℝ) / (iterGridDenom I : ℝ)) ≤ I.eps / 2 := by
  have hNpos : (0 : ℝ) < (iterGridDenom I : ℝ) := Nat.cast_pos.mpr (iterGridDenom_pos I)
  have hceil := Nat.le_ceil (2 * I.lip * (d : ℝ) / I.eps)
  have hleN : 2 * I.lip * (d : ℝ) / I.eps ≤ (iterGridDenom I : ℝ) := by
    dsimp only [iterGridDenom]; push_cast; linarith
  have hmul := (div_le_iff₀ I.eps_pos).mp hleN
  rw [show I.lip * ((d : ℝ) / (iterGridDenom I : ℝ)) =
      (2 * I.lip * (d : ℝ)) / (2 * (iterGridDenom I : ℝ)) by ring]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- Integer potential bucket `0 ≤ bucket ≤ iterBucketCap I` at `x : Vec d`. -/
noncomputable def iterBucket {d : Nat} (I : ContinuousLocalOptInstance d) (x : Vec d) : Nat :=
  min (iterBucketCap I) (Nat.floor ((I.f 0 + I.lip * (d : ℝ) - I.f x) / (I.eps / 2)))

private def iterHalts {d : Nat} (I : ContinuousLocalOptInstance d) (x : Vec d) : Prop :=
  let N := iterGridDenom I
  let y := I.g x
  let x' := iterGridPt N (iterSnap N y)
  ¬ UnitBoxMem y ∨ I.f y ≥ I.f x - I.eps ∨ |I.f x - I.f 0| > I.lip * (d : ℝ) ∨
    |I.f x' - I.f y| > I.lip * l2Dist x' y ∨ |I.f x' - I.f 0| > I.lip * (d : ℝ)

private theorem iterHalts_to_sol {d : Nat} (I : ContinuousLocalOptInstance d) {x : Vec d}
    (hx : UnitBoxMem x) (hh : iterHalts I x) :
    ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w := by
  dsimp only [iterHalts] at hh
  have hz : UnitBoxMem (fun _ : Fin d => (0 : ℝ)) := fun _ => ⟨le_rfl, zero_le_one⟩
  have hdx0 : l2Dist x (fun _ => 0) ≤ (d : ℝ) := by
    have heq : l2Dist x (fun _ => 0) = l2Norm x := by
      simp only [l2Dist, sub_zero]
    rw [heq]; exact unitBoxMem_l2Norm_le hx
  rcases hh with hnot | hval | hbandx | hsnap | hbandx'
  · exact ⟨Sum.inl x, hx, Or.inl hnot⟩
  · exact ⟨Sum.inl x, hx, Or.inr hval⟩
  · have hlt : |I.f x - I.f 0| > I.lip * l2Dist x (fun _ => 0) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdx0 (le_of_lt I.lip_pos)) hbandx
    exact ⟨Sum.inr ⟨x, fun _ => 0⟩, hx, hz, Or.inl hlt⟩
  · by_cases hy : UnitBoxMem (I.g x)
    · exact ⟨Sum.inr ⟨iterGridPt (iterGridDenom I) (iterSnap (iterGridDenom I) (I.g x)), I.g x⟩,
        iterGridPt_mem (iterGridDenom_pos I) _, hy, Or.inl hsnap⟩
    · exact ⟨Sum.inl x, hx, Or.inl hy⟩
  · let x' := iterGridPt (iterGridDenom I) (iterSnap (iterGridDenom I) (I.g x))
    have hx' : UnitBoxMem x' := iterGridPt_mem (iterGridDenom_pos I) _
    have hdx'0 : l2Dist x' (fun _ => 0) ≤ (d : ℝ) := by
      have heq : l2Dist x' (fun _ => 0) = l2Norm x' := by simp only [l2Dist, sub_zero]
      rw [heq]; exact unitBoxMem_l2Norm_le hx'
    have hlt : |I.f x' - I.f 0| > I.lip * l2Dist x' (fun _ => 0) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdx'0 (le_of_lt I.lip_pos)) hbandx'
    exact ⟨Sum.inr ⟨x', fun _ => 0⟩, hx', hz, Or.inl hlt⟩

private theorem iter_bucket_lt {d : Nat} (I : ContinuousLocalOptInstance d) {x : Vec d}
    (hno : ¬ iterHalts I x) :
    let x' := iterGridPt (iterGridDenom I) (iterSnap (iterGridDenom I) (I.g x))
    iterBucket I x < iterBucket I x' ∧ iterBucket I x' ≤ iterBucketCap I := by
  dsimp only [iterHalts] at hno
  push Not at hno
  rcases hno with ⟨hy, hval, hbandx, hsnap, hbandx'⟩
  let N := iterGridDenom I
  let y := I.g x
  let x' := iterGridPt N (iterSnap N y)
  have hdist : l2Dist x' y ≤ (d : ℝ) / (N : ℝ) := iterSnap_dist (iterGridDenom_pos I) hy
  have hlip_eps : I.lip * l2Dist x' y ≤ I.eps / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hdist (le_of_lt I.lip_pos)) (iterGridDenom_lip_bound I)
  have hdiff_snap : |I.f x' - I.f y| ≤ I.eps / 2 := le_trans hsnap hlip_eps
  have hfx'_lt : I.f x' < I.f x - I.eps / 2 := by
    have := (abs_le.mp hdiff_snap).2; linarith
  have heps2 : 0 < I.eps / 2 := by linarith [I.eps_pos]
  let t := (I.f 0 + I.lip * (d : ℝ) - I.f x) / (I.eps / 2)
  let t' := (I.f 0 + I.lip * (d : ℝ) - I.f x') / (I.eps / 2)
  have ht_nn : 0 ≤ t := by
    have := (abs_le.mp hbandx).2
    exact div_nonneg (by linarith) (le_of_lt heps2)
  have ht'_step : t + 1 < t' := by
    dsimp only [t, t']
    have hnum : I.f 0 + I.lip * (d : ℝ) - I.f x + I.eps / 2 < I.f 0 + I.lip * (d : ℝ) - I.f x' := by
      linarith
    have hlt := (div_lt_div_iff_of_pos_right heps2).mpr hnum
    rwa [add_div, div_self (ne_of_gt heps2)] at hlt
  have ht'_cap : t' < (iterBucketCap I : ℝ) := by
    have hx'lo := (abs_le.mp hbandx').1
    have hnum : I.f 0 + I.lip * (d : ℝ) - I.f x' ≤ 2 * I.lip * (d : ℝ) := by linarith
    have hdiv : t' ≤ 4 * I.lip * (d : ℝ) / I.eps := by
      dsimp only [t']
      calc
        (I.f 0 + I.lip * (d : ℝ) - I.f x') / (I.eps / 2)
            ≤ (2 * I.lip * (d : ℝ)) / (I.eps / 2) := (div_le_div_iff_of_pos_right heps2).mpr hnum
        _ = 4 * I.lip * (d : ℝ) / I.eps := by ring
    have hceil := Nat.le_ceil (4 * I.lip * (d : ℝ) / I.eps)
    dsimp only [iterBucketCap]
    push_cast
    linarith
  have hfl_lt : Nat.floor t < Nat.floor t' := by
    by_contra hge
    have hle : Nat.floor t' ≤ Nat.floor t := Nat.le_of_not_lt hge
    have h1 : t' < (Nat.floor t' : ℝ) + 1 := Nat.lt_floor_add_one t'
    have h2 : (Nat.floor t' : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hle
    have h3 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_nn
    linarith
  have hfl_cap : Nat.floor t' < iterBucketCap I := by
    by_contra hge
    have hle : iterBucketCap I ≤ Nat.floor t' := Nat.le_of_not_lt hge
    have h1 : (iterBucketCap I : ℝ) ≤ (Nat.floor t' : ℝ) := by exact_mod_cast hle
    have ht'_nn : 0 ≤ t' := by linarith
    have h2 : (Nat.floor t' : ℝ) ≤ t' := Nat.floor_le ht'_nn
    linarith
  have hmin_eq : iterBucket I x' = Nat.floor t' := min_eq_right (Nat.le_of_lt hfl_cap)
  have hx_le : iterBucket I x ≤ Nat.floor t := min_le_right _ _
  have hres : iterBucket I x < iterBucket I x' := by omega
  exact ⟨hres, min_le_left _ _⟩

section
open Classical

private theorem ite_eq_l {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_eq_r {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => absurd hp h

/-- **Constructive `ContinuousLocalOpt ≤ Iter` (`continuousLocalOptToIter`):**
Packs `(bucket, gridPoint)` into a `PreprocIterInstance` on `1 + (B + 1) * (N + 1) ^ d` vertices. -/
noncomputable def continuousLocalOptToIter {d : Nat} (I : ContinuousLocalOptInstance d) :
    PreprocIterInstance (1 + (iterBucketCap I + 1) * (iterGridDenom I + 1) ^ d) where
  pos := by omega
  step u :=
    let N := iterGridDenom I
    let B := iterBucketCap I
    let G := (N + 1) ^ d
    have hG : 0 < G := Nat.pow_pos (Nat.succ_pos N)
    let mkTarget : Vec d → Fin (1 + (B + 1) * G) := fun x =>
      let p' := iterSnap N (I.g x)
      let x' := iterGridPt N p'
      let b' := iterBucket I x'
      let enc := vecFinEncode (N + 1) (Nat.succ_pos N) p'
      ⟨1 + b' * G + enc.val, by
        have hb' : b' ≤ B := min_le_left _ _
        have hm1 : b' * G + enc.val < (b' + 1) * G := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left enc.isLt _
        have hm2 : (b' + 1) * G ≤ (B + 1) * G := Nat.mul_le_mul_right G (Nat.succ_le_succ hb')
        omega⟩
    if u.val = 0 then
      if iterHalts I (fun _ => 0) then u else mkTarget (fun _ => 0)
    else
      let k := u.val - 1
      let pIdx : Fin G := ⟨k % G, Nat.mod_lt _ hG⟩
      let x := iterGridPt N (vecFinDecode (N + 1) (Nat.succ_pos N) pIdx)
      if k / G ≠ iterBucket I x ∨ iterHalts I x then u
      else
        let target := mkTarget x
        if u.val < target.val then target else u
  mono u := by
    dsimp only
    by_cases hu0 : u.val = 0
    · rw [ite_eq_l hu0, hu0]; exact Nat.zero_le _
    · rw [ite_eq_r hu0]
      by_cases hc : (u.val - 1) / (iterGridDenom I + 1) ^ d ≠
          iterBucket I (iterGridPt (iterGridDenom I) (vecFinDecode (iterGridDenom I + 1)
            (Nat.succ_pos (iterGridDenom I))
            ⟨(u.val - 1) % (iterGridDenom I + 1) ^ d,
              Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _))⟩)) ∨
          iterHalts I (iterGridPt (iterGridDenom I) (vecFinDecode (iterGridDenom I + 1)
            (Nat.succ_pos (iterGridDenom I))
            ⟨(u.val - 1) % (iterGridDenom I + 1) ^ d,
              Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _))⟩))
      · rw [ite_eq_l hc]
      · rw [ite_eq_r hc]
        split_ifs with hlt
        · exact Nat.le_of_lt hlt
        · exact le_rfl

/-- **DP '11 Theorem (`continuousLocalOpt_to_iter`, `ContinuousLocalOpt ∈ PLS`):**
Every solution of `continuousLocalOptToIter I` yields an explicit solution of
`ContinuousLocalOptInstance I`. -/
theorem continuousLocalOpt_to_iter {d : Nat} (I : ContinuousLocalOptInstance d)
    {u : Fin (1 + (iterBucketCap I + 1) * (iterGridDenom I + 1) ^ d)}
    (hu : (continuousLocalOptToIter I).IsSolution u) :
    ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w := by
  let N := iterGridDenom I
  let B := iterBucketCap I
  let G := (N + 1) ^ d
  have hG : 0 < G := Nat.pow_pos (Nat.succ_pos N)
  let mkTarget : Vec d → Fin (1 + (B + 1) * G) := fun x =>
    let p' := iterSnap N (I.g x)
    let x' := iterGridPt N p'
    let b' := iterBucket I x'
    let enc := vecFinEncode (N + 1) (Nat.succ_pos N) p'
    ⟨1 + b' * G + enc.val, by
      have hb' : b' ≤ B := min_le_left _ _
      have hm1 : b' * G + enc.val < (b' + 1) * G := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left enc.isLt _
      have hm2 : (b' + 1) * G ≤ (B + 1) * G := Nat.mul_le_mul_right G (Nat.succ_le_succ hb')
      omega⟩
  rcases hu with ⟨hu0, hfix⟩ | ⟨hlt, hfix⟩
  · have hhalt : iterHalts I (fun _ => 0) := by
      by_contra hno
      have hstep : (continuousLocalOptToIter I).step u = mkTarget (fun _ => 0) := by
        dsimp only [continuousLocalOptToIter]
        rw [ite_eq_l hu0, ite_eq_r hno]
      have hval := congrArg Fin.val (hstep.symm.trans hfix)
      have h1 : 1 ≤ (mkTarget (fun _ => 0)).val := by dsimp [mkTarget]; omega
      omega
    exact iterHalts_to_sol I (fun _ => ⟨le_rfl, zero_le_one⟩) hhalt
  · let v := (continuousLocalOptToIter I).step u
    have hv_ne : v ≠ u := fun h => by have := congrArg Fin.val h; omega
    have hv_eq_target : ∃ x_u : Vec d, ¬ iterHalts I x_u ∧ v = mkTarget x_u := by
      by_cases hu0 : u.val = 0
      · by_cases hh : iterHalts I (fun _ => 0)
        · exfalso; apply hv_ne
          dsimp only [v, continuousLocalOptToIter]; rw [ite_eq_l hu0, ite_eq_l hh]
        · refine ⟨fun _ => 0, hh, ?_⟩
          dsimp only [v, continuousLocalOptToIter]; rw [ite_eq_l hu0, ite_eq_r hh]
      · let k := u.val - 1
        let pIdx : Fin G := ⟨k % G, Nat.mod_lt _ hG⟩
        let x := iterGridPt N (vecFinDecode (N + 1) (Nat.succ_pos N) pIdx)
        by_cases hcond : k / G ≠ iterBucket I x ∨ iterHalts I x
        · exfalso; apply hv_ne
          dsimp only [v, continuousLocalOptToIter]; rw [ite_eq_r hu0, ite_eq_l hcond]
        · have hcond' : ¬ (k / G ≠ iterBucket I x ∨ iterHalts I x) := hcond
          push Not at hcond
          refine ⟨x, hcond.2, ?_⟩
          dsimp only [v, continuousLocalOptToIter]; rw [ite_eq_r hu0, ite_eq_r hcond']
          by_cases hlt_t : u.val < (mkTarget x).val
          · rw [ite_eq_l hlt_t]
          · exfalso; apply hv_ne
            dsimp only [v, continuousLocalOptToIter]; rw [ite_eq_r hu0, ite_eq_r hcond', ite_eq_r hlt_t]
    obtain ⟨x_u, _, hv_eq⟩ := hv_eq_target
    let p' := iterSnap N (I.g x_u)
    let x' := iterGridPt N p'
    let b' := iterBucket I x'
    let enc := vecFinEncode (N + 1) (Nat.succ_pos N) p'
    have hv_pos : v.val ≠ 0 := by
      have : v.val = 1 + b' * G + enc.val := congrArg Fin.val hv_eq
      omega
    have hk_eq : v.val - 1 = enc.val + G * b' := by
      have : v.val = 1 + b' * G + enc.val := congrArg Fin.val hv_eq
      rw [Nat.mul_comm G b']; omega
    have hdiv : (v.val - 1) / G = b' := by
      rw [hk_eq, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt enc.isLt, Nat.zero_add]
    have hmod : (v.val - 1) % G = enc.val := by
      rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt enc.isLt]
    have hp_dec : vecFinDecode (N + 1) (Nat.succ_pos N) ⟨(v.val - 1) % G, Nat.mod_lt _ hG⟩ = p' := by
      have henc : (⟨(v.val - 1) % G, Nat.mod_lt _ hG⟩ : Fin G) = enc := Fin.ext hmod
      rw [henc]
      exact vecFinDecode_encode (N + 1) (Nat.succ_pos N) p'
    have hhalt_v : iterHalts I x' := by
      by_contra hno
      have hblt := (iter_bucket_lt I hno).1
      have hlt_tv : v.val < (mkTarget x').val := by
        have hvval : v.val = 1 + b' * G + enc.val := congrArg Fin.val hv_eq
        have htv : (mkTarget x').val =
            1 + iterBucket I (iterGridPt N (iterSnap N (I.g x'))) * G +
              (vecFinEncode (N + 1) (Nat.succ_pos N) (iterSnap N (I.g x'))).val := rfl
        have h1 : b' * G + enc.val < (b' + 1) * G := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left enc.isLt _
        have h2 : (b' + 1) * G ≤ iterBucket I (iterGridPt N (iterSnap N (I.g x'))) * G :=
          Nat.mul_le_mul_right G hblt
        omega
      have hstep_v : (continuousLocalOptToIter I).step v = mkTarget x' := by
        dsimp only [continuousLocalOptToIter]
        rw [ite_eq_r hv_pos]
        have hx_v : iterGridPt N (vecFinDecode (N + 1) (Nat.succ_pos N)
            ⟨(v.val - 1) % G, Nat.mod_lt _ hG⟩) = x' := by
          rw [hp_dec]
        have hcond_v : ¬ ((v.val - 1) / G ≠ iterBucket I (iterGridPt N (vecFinDecode (N + 1) (Nat.succ_pos N)
            ⟨(v.val - 1) % G, Nat.mod_lt _ hG⟩)) ∨
            iterHalts I (iterGridPt N (vecFinDecode (N + 1) (Nat.succ_pos N)
            ⟨(v.val - 1) % G, Nat.mod_lt _ hG⟩))) := by
          rw [hx_v, hdiv]; exact fun h => h.elim (fun hne => hne rfl) hno
        rw [ite_eq_r hcond_v]
        change (if v.val < (mkTarget (iterGridPt N (vecFinDecode (N + 1) (Nat.succ_pos N)
          ⟨(v.val - 1) % G, Nat.mod_lt _ hG⟩))).val then _ else v) = mkTarget x'
        rw [hx_v]
        exact ite_eq_l hlt_tv
      have hv_lt_fix : v.val < ((continuousLocalOptToIter I).step v).val := by
        rw [hstep_v]; exact hlt_tv
      have hfix_val := congrArg Fin.val hfix
      change ((continuousLocalOptToIter I).step v).val = v.val at hfix_val
      omega
    exact iterHalts_to_sol I (iterGridPt_mem (iterGridDenom_pos I) p') hhalt_v

end

/-- Inversion count of a sequence `f : Fin m → Nat`. -/
def invCount {m : Nat} (f : Fin m → Nat) : Nat :=
  ∑ i : Fin m, ∑ j : Fin m, if i.val < j.val ∧ f j < f i then 1 else 0

/-- Parity (`true` iff odd) of the inversion count of `f : Fin m → Nat`. -/
def invParity {m : Nat} (f : Fin m → Nat) : Bool :=
  decide (invCount f % 2 = 1)

/-- Swap positions `k` and `k + 1` in `f : Fin m → Nat`. -/
def swapAdjFn {m : Nat} (f : Fin m → Nat) (k : Nat) (hk : k + 1 < m) (i : Fin m) : Nat :=
  if i.val = k then f ⟨k + 1, hk⟩
  else if i.val = k + 1 then f ⟨k, Nat.lt_of_succ_lt hk⟩
  else f i

/-- Swapping two distinct adjacent elements flips `invParity`. -/
theorem invParity_swapAdj {m : Nat} (f : Fin m → Nat) (k : Nat) (hk : k + 1 < m)
    (hne : f ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ f ⟨k + 1, hk⟩) :
    invParity (swapAdjFn f k hk) = ! invParity f := by
  let τ : Fin m → Fin m := fun i =>
    if i.val = k then ⟨k + 1, hk⟩
    else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩
    else i
  have hτ_invol : Function.Involutive τ := fun i => by
    apply Fin.ext
    dsimp only [τ]
    by_cases h1 : i.val = k
    · rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn]
      have hk1 : ¬ (⟨k + 1, hk⟩ : Fin m).val = k := by dsimp; omega
      have hk2 : (⟨k + 1, hk⟩ : Fin m).val = k + 1 := rfl
      rw [ite_eq_right_iff.mpr fun hp => absurd hp hk1,
          ite_eq_left_iff.mpr fun hn => absurd hk2 hn]
      exact h1.symm
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp h1]
      by_cases h2 : i.val = k + 1
      · rw [ite_eq_left_iff.mpr fun hn => absurd h2 hn]
        have hk3 : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m).val = k := rfl
        rw [ite_eq_left_iff.mpr fun hn => absurd hk3 hn]
        exact h2.symm
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp h2,
            ite_eq_right_iff.mpr fun hp => absurd hp h1,
            ite_eq_right_iff.mpr fun hp => absurd hp h2]
  have hτ_bij : Function.Bijective τ := hτ_invol.bijective
  have hfn_eq : swapAdjFn f k hk = fun i => f (τ i) := by
    funext i
    dsimp only [swapAdjFn, τ]
    split_ifs <;> rfl
  let term : (Fin m → Nat) → Fin m → Fin m → Nat := fun g i j =>
    if i.val < j.val ∧ g j < g i then 1 else 0
  let termT : Fin m → Fin m → Nat := fun i j =>
    if (τ i).val < (τ j).val ∧ f j < f i then 1 else 0
  have hreidx1 : invCount (swapAdjFn f k hk) = ∑ i : Fin m, ∑ j : Fin m, termT i j := by
    dsimp only [invCount]
    rw [hfn_eq]
    have step1 : (∑ i : Fin m, ∑ j : Fin m,
        if i.val < j.val ∧ f (τ j) < f (τ i) then 1 else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if (τ i).val < j.val ∧ f (τ j) < f (τ (τ i)) then 1 else 0 :=
      (Fintype.sum_bijective τ hτ_bij
        (fun i => ∑ j : Fin m, if (τ i).val < j.val ∧ f (τ j) < f (τ (τ i)) then 1 else 0)
        (fun i => ∑ j : Fin m, if i.val < j.val ∧ f (τ j) < f (τ i) then 1 else 0)
        (fun _ => rfl)).symm
    have step2 : (∑ i : Fin m, ∑ j : Fin m,
        if (τ i).val < j.val ∧ f (τ j) < f (τ (τ i)) then 1 else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if (τ i).val < (τ j).val ∧ f (τ (τ j)) < f (τ (τ i)) then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Fintype.sum_bijective τ hτ_bij
        (fun j => if (τ i).val < (τ j).val ∧ f (τ (τ j)) < f (τ (τ i)) then 1 else 0)
        (fun j => if (τ i).val < j.val ∧ f (τ j) < f (τ (τ i)) then 1 else 0)
        (fun _ => rfl)).symm
    rw [step1, step2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hτ_invol i, hτ_invol j]
  let e1 : Nat := if f ⟨k + 1, hk⟩ < f ⟨k, Nat.lt_of_succ_lt hk⟩ then 1 else 0
  let e2 : Nat := if f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ then 1 else 0
  have hpoint : ∀ i j : Fin m,
      termT i j + (if i.val = k ∧ j.val = k + 1 then e1 else 0) =
      term f i j + (if i.val = k + 1 ∧ j.val = k then e2 else 0) := by
    intro i j
    dsimp only [termT, term, τ, e1, e2]
    by_cases h1 : i.val = k ∧ j.val = k + 1
    · have hi_eq : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) = i := Fin.ext h1.1.symm
      have hj_eq : (⟨k + 1, hk⟩ : Fin m) = j := Fin.ext h1.2.symm
      rw [← hi_eq, ← hj_eq]
      have ha : ¬ k + 1 < k := by omega
      have hb : k < k + 1 := by omega
      simp [ha, hb]
    · by_cases h2 : i.val = k + 1 ∧ j.val = k
      · have hi_eq : (⟨k + 1, hk⟩ : Fin m) = i := Fin.ext h2.1.symm
        have hj_eq : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) = j := Fin.ext h2.2.symm
        rw [← hi_eq, ← hj_eq]
        have ha : ¬ k + 1 < k := by omega
        have hb : k < k + 1 := by omega
        simp [ha, hb]
      · have hzero1 : (if i.val = k ∧ j.val = k + 1 then
            (if f ⟨k + 1, hk⟩ < f ⟨k, Nat.lt_of_succ_lt hk⟩ then 1 else 0) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h h1
        have hzero2 : (if i.val = k + 1 ∧ j.val = k then
            (if f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ then 1 else 0) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h h2
        rw [hzero1, hzero2, add_zero, add_zero]
        have hτval : ∀ x : Fin m,
            (if x.val = k then (⟨k + 1, hk⟩ : Fin m)
              else if x.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else x).val =
            if x.val = k then k + 1 else if x.val = k + 1 then k else x.val := fun x => by
          split_ifs <;> rfl
        have hlt_iff :
            ((if i.val = k then (⟨k + 1, hk⟩ : Fin m)
              else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else i).val <
             (if j.val = k then (⟨k + 1, hk⟩ : Fin m)
              else if j.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩ else j).val) ↔
            i.val < j.val := by
          rw [hτval i, hτval j]
          split_ifs <;> omega
        simp only [hlt_iff]
  have hsum_eq : (∑ i : Fin m, ∑ j : Fin m,
      (termT i j + (if i.val = k ∧ j.val = k + 1 then e1 else 0))) =
      ∑ i : Fin m, ∑ j : Fin m,
      (term f i j + (if i.val = k + 1 ∧ j.val = k then e2 else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpoint i j
  have hsum_single : ∀ (a b : Fin m) (e : Nat),
      (∑ i : Fin m, ∑ j : Fin m, if i.val = a.val ∧ j.val = b.val then e else 0) = e := by
    intro a b e
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.2) hjb
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      rw [Finset.sum_eq_zero]
      intro j _
      exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.1) hia
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [Finset.sum_add_distrib] at hsum_eq
  have hsum_t : (∑ i : Fin m, ∑ j : Fin m, termT i j) = invCount (swapAdjFn f k hk) :=
    hreidx1.symm
  have he1_sum := hsum_single ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ e1
  have he2_sum := hsum_single ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ e2
  dsimp only at he1_sum he2_sum
  rw [hsum_t, he1_sum, he2_sum] at hsum_eq
  have hinv_f : (∑ i : Fin m, ∑ j : Fin m, term f i j) = invCount f := rfl
  rw [hinv_f] at hsum_eq
  have he_sum : e1 + e2 = 1 := by
    dsimp only [e1, e2]
    rcases Nat.lt_trichotomy (f ⟨k, Nat.lt_of_succ_lt hk⟩) (f ⟨k + 1, hk⟩) with hlt | heq | hgt
    · have : ¬ f ⟨k + 1, hk⟩ < f ⟨k, Nat.lt_of_succ_lt hk⟩ := by omega
      simp [hlt, this]
    · exact absurd heq hne
    · have : ¬ f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ := by omega
      simp [hgt, this]
  have hparity : (invCount (swapAdjFn f k hk) + invCount f) % 2 = 1 := by omega
  dsimp only [invParity]
  cases h1 : decide (invCount f % 2 = 1) <;> cases h2 : decide (invCount (swapAdjFn f k hk) % 2 = 1)
  · exfalso
    have m1 : invCount f % 2 ≠ 1 := by simpa using h1
    have m2 : invCount (swapAdjFn f k hk) % 2 ≠ 1 := by simpa using h2
    omega
  · rfl
  · rfl
  · exfalso
    have m1 : invCount f % 2 = 1 := by simpa using h1
    have m2 : invCount (swapAdjFn f k hk) % 2 = 1 := by simpa using h2
    omega

/-- Repeatedly move the element at position `a` rightward `n` adjacent steps (`a + n < m`). -/
def moveRightN {m : Nat} (f : Fin m → Nat) (a : Nat) : (n : Nat) → a + n < m → (Fin m → Nat)
  | 0, _ => f
  | n + 1, han => swapAdjFn (moveRightN f a n (by omega)) (a + n) han

/-- Coordinate specification of `moveRightN f a n han`. -/
theorem moveRightN_apply {m : Nat} (f : Fin m → Nat) (a : Nat) :
    ∀ (n : Nat) (han : a + n < m) (i : Fin m),
      moveRightN f a n han i =
        if i.val < a then f i
        else if i.val < a + n then f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        else if i.val = a + n then f ⟨a, by omega⟩
        else f i
  | 0, han, i => by
      dsimp only [moveRightN]
      split_ifs with h1 h2 h3
      · rfl
      · omega
      · exact congrArg f (Fin.ext (by dsimp; omega))
      · rfl
  | n + 1, han, i => by
      dsimp only [moveRightN, swapAdjFn]
      have ih := moveRightN_apply f a n (by omega)
      by_cases h1 : i.val = a + n
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ih ⟨a + n + 1, han⟩]
        rw [ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
            ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
            ite_eq_right_iff.mpr (fun h => by dsimp at h; omega)]
        rw [ite_eq_right_iff.mpr (fun h => by omega),
            ite_eq_left_iff.mpr (fun h => by omega)]
        have hmod : ((i.val + 1) % m) = a + n + 1 := by
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        exact congrArg f (Fin.ext hmod.symm)
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)]
        by_cases h2 : i.val = a + n + 1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn), ih ⟨a + n, by omega⟩]
          rw [ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
              ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
              ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
          have h2' : i.val = a + (n + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_left_iff.mpr (fun hn => absurd h2' hn)]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2), ih i]
          by_cases ha : i.val < a
          · rw [ite_eq_left_iff.mpr (fun hn => absurd ha hn),
                ite_eq_left_iff.mpr (fun hn => absurd ha hn)]
          · by_cases hb : i.val < a + n
            · rw [ite_eq_right_iff.mpr (fun hp => absurd hp ha),
                  ite_eq_left_iff.mpr (fun hn => absurd hb hn),
                  ite_eq_right_iff.mpr (fun hp => absurd hp ha),
                  ite_eq_left_iff.mpr (fun hn => by omega)]
            · have h2' : ¬ i.val = a + (n + 1) := by omega
              have hn_rhs : ¬ i.val < a + (n + 1) := by omega
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp ha),
                  ite_eq_right_iff.mpr (fun hp => absurd hp hb),
                  ite_eq_right_iff.mpr (fun hp : i.val = a + n => absurd hp h1),
                  ite_eq_right_iff.mpr (fun hp => absurd hp ha),
                  ite_eq_right_iff.mpr (fun hp => absurd hp hn_rhs),
                  ite_eq_right_iff.mpr (fun hp => absurd hp h2')]

/-- Moving an element distinct from all elements to its right flips `invParity` by `n % 2`. -/
theorem invParity_moveRightN {m : Nat} (f : Fin m → Nat) (a : Nat) :
    ∀ (n : Nat) (han : a + n < m),
      (∀ j : Fin m, a < j.val → j.val ≤ a + n → f ⟨a, by omega⟩ ≠ f j) →
      invParity (moveRightN f a n han) = (invParity f ^^ decide (n % 2 = 1))
  | 0, han, _ => by simp [moveRightN]
  | n + 1, han, hdist => by
      dsimp only [moveRightN]
      have hdist' : ∀ j : Fin m, a < j.val → j.val ≤ a + n → f ⟨a, by omega⟩ ≠ f j :=
        fun j hj1 hj2 => hdist j hj1 (by omega)
      have ih := invParity_moveRightN f a n (by omega) hdist'
      have hne : moveRightN f a n (by omega) ⟨a + n, by omega⟩ ≠
          moveRightN f a n (by omega) ⟨a + n + 1, han⟩ := by
        rw [moveRightN_apply f a n (by omega) ⟨a + n, by omega⟩,
            moveRightN_apply f a n (by omega) ⟨a + n + 1, han⟩]
        rw [ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
            ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
            ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        rw [ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
            ite_eq_right_iff.mpr (fun h => by dsimp at h; omega),
            ite_eq_right_iff.mpr (fun h => by dsimp at h; omega)]
        exact hdist ⟨a + n + 1, han⟩ (by dsimp; omega) (by dsimp; omega)
      rw [invParity_swapAdj _ (a + n) han hne, ih]
      cases invParity f <;> rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;>
        simp [hm, Nat.add_mod]

/-- Integer scale factor `R ≥ 2` for the `d`-dimensional Kuhn-Sperner collar triangulation. -/
noncomputable def spernerR {d : Nat} (I : ContinuousLocalOptInstance d) : Nat :=
  Nat.ceil (I.lip * (I.lip + 2) * (d : ℝ) ^ 2 * ((d : ℝ) + 2) / I.eps) + 2

private theorem spernerR_ge_two {d : Nat} (I : ContinuousLocalOptInstance d) :
    2 ≤ spernerR I := by
  dsimp only [spernerR]; omega

/-- Continuous cube coordinate `z(v)_j = (v_j - 2 * R) / (2 * R)` on `[0, 6 * R]^d`. -/
noncomputable def spernerZ {d : Nat} (R : Nat) (v : Fin d → Fin (6 * R + 1)) : Vec d :=
  fun j => (((v j).val : ℝ) - 2 * (R : ℝ)) / (2 * (R : ℝ))

/-- Scalar distance `dist(t, [0, 1]) = max(0, max(-t, t - 1))`. -/
noncomputable def dist01 (t : ℝ) : ℝ :=
  Max.max 0 (Max.max (-t) (t - 1))

private theorem dist01_nonneg (t : ℝ) : 0 ≤ dist01 t :=
  le_max_left _ _

private theorem dist01_lip (a b : ℝ) : |dist01 a - dist01 b| ≤ |a - b| := by
  dsimp only [dist01]
  have hm : ∀ u v x y : ℝ, |Max.max u v - Max.max x y| ≤ Max.max |u - x| |v - y| := fun u v x y => by
    rw [abs_le]
    have hu : |u - x| ≤ Max.max |u - x| |v - y| := le_max_left _ _
    have hv : |v - y| ≤ Max.max |u - x| |v - y| := le_max_right _ _
    have hau := abs_le.mp hu
    have hav := abs_le.mp hv
    constructor
    · have : Max.max u v ≥ Max.max x y - Max.max |u - x| |v - y| := by
        have hmx : Max.max x y ≤ Max.max u v + Max.max |u - x| |v - y| :=
          max_le (by linarith [le_max_left u v, hau.1]) (by linarith [le_max_right u v, hav.1])
        linarith
      linarith
    · have : Max.max u v ≤ Max.max x y + Max.max |u - x| |v - y| :=
        max_le (by linarith [le_max_left x y, hau.2]) (by linarith [le_max_right x y, hav.2])
      linarith
  have hm1 := hm 0 (Max.max (-a) (a - 1)) 0 (Max.max (-b) (b - 1))
  have hm2 := hm (-a) (a - 1) (-b) (b - 1)
  rw [sub_self, abs_zero] at hm1
  have hab1 : |-a - -b| = |a - b| := by rw [show -a - -b = -(a - b) by ring, abs_neg]
  have hab2 : |a - 1 - (b - 1)| = |a - b| := by rw [show a - 1 - (b - 1) = a - b by ring]
  rw [hab1, hab2, max_self] at hm2
  have hmax : Max.max (0 : ℝ) |Max.max (-a) (a - 1) - Max.max (-b) (b - 1)| =
      |Max.max (-a) (a - 1) - Max.max (-b) (b - 1)| :=
    max_eq_right (abs_nonneg _)
  rw [hmax] at hm1
  exact le_trans hm1 hm2

private theorem dist01_eq_abs_sub_clamp (t : ℝ) :
    |t - Max.max 0 (Min.min 1 t)| = dist01 t := by
  dsimp only [dist01]
  by_cases ht0 : t ≤ 0
  · rw [min_eq_right (by linarith : t ≤ 1), max_eq_left ht0, sub_zero, abs_of_nonpos ht0]
    rw [max_eq_left (by linarith : t - 1 ≤ -t), max_eq_right (by linarith : 0 ≤ -t)]
  · have h0t : 0 < t := lt_of_not_ge ht0
    by_cases ht1 : 1 ≤ t
    · rw [min_eq_left ht1, max_eq_right zero_le_one, abs_of_nonneg (by linarith)]
      rw [max_eq_right (by linarith : -t ≤ t - 1), max_eq_right (by linarith : 0 ≤ t - 1)]
    · have ht1' : t < 1 := lt_of_not_ge ht1
      rw [min_eq_right (le_of_lt ht1'), max_eq_right (le_of_lt h0t), sub_self, abs_zero]
      exact (max_eq_left (max_le (by linarith) (by linarith))).symm

/-- `ℓ₁` box distance `∑ j, dist(z j, [0, 1])`. -/
noncomputable def collarDist {d : Nat} (z : Vec d) : ℝ :=
  ∑ j : Fin d, dist01 (z j)

/-- Collar blending weight `λ(z) = max(0, 1 - collarDist z)` (`1` on `[0, 1]^d`, `0` on outer ∂). -/
noncomputable def collarLam {d : Nat} (z : Vec d) : ℝ :=
  Max.max 0 (1 - collarDist z)

private theorem collarLam_bounds {d : Nat} (z : Vec d) : 0 ≤ collarLam z ∧ collarLam z ≤ 1 := by
  have hdist : 0 ≤ collarDist z := Finset.sum_nonneg fun j _ => dist01_nonneg _
  exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

private theorem one_sub_collarLam_le {d : Nat} (z : Vec d) :
    1 - collarLam z ≤ collarDist z := by
  have h := le_max_right (0 : ℝ) (1 - collarDist z)
  change 1 - collarDist z ≤ collarLam z at h
  linarith

/-- Collar blending weight `λ` is `1`-Lipschitz wrt the `ℓ₁` norm on `ℝ^d`. -/
theorem collarLam_lip {d : Nat} (z₁ z₂ : Vec d) :
    |collarLam z₁ - collarLam z₂| ≤ ∑ j : Fin d, |z₁ j - z₂ j| := by
  have hdiff : |collarDist z₁ - collarDist z₂| ≤ ∑ j : Fin d, |z₁ j - z₂ j| := by
    calc
      |∑ j : Fin d, dist01 (z₁ j) - ∑ j : Fin d, dist01 (z₂ j)|
          = |∑ j : Fin d, (dist01 (z₁ j) - dist01 (z₂ j))| := by
            rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin d, |dist01 (z₁ j) - dist01 (z₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, |z₁ j - z₂ j| := Finset.sum_le_sum fun j _ => dist01_lip _ _
  dsimp only [collarLam]
  have hmax : |Max.max (0 : ℝ) (1 - collarDist z₁) - Max.max (0 : ℝ) (1 - collarDist z₂)| ≤
      |collarDist z₁ - collarDist z₂| := by
    by_cases h1 : 0 ≤ 1 - collarDist z₁ <;> by_cases h2 : 0 ≤ 1 - collarDist z₂
    · rw [max_eq_right h1, max_eq_right h2, show 1 - collarDist z₁ - (1 - collarDist z₂) =
        -(collarDist z₁ - collarDist z₂) by ring, abs_neg]
    · rw [max_eq_right h1, max_eq_left (le_of_not_ge h2), sub_zero, abs_of_nonneg h1]
      have hab : collarDist z₂ - collarDist z₁ ≤ |collarDist z₁ - collarDist z₂| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · rw [max_eq_left (le_of_not_ge h1), max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
      have hab : collarDist z₁ - collarDist z₂ ≤ |collarDist z₁ - collarDist z₂| := le_abs_self _
      linarith
    · rw [max_eq_left (le_of_not_ge h1), max_eq_left (le_of_not_ge h2), sub_self, abs_zero]
      exact abs_nonneg _
  exact le_trans hmax hdiff

private theorem collarLam_boundary {d R : Nat} (hR : 0 < R) (v : Fin d → Fin (6 * R + 1))
    {j₀ : Fin d} (hb : (v j₀).val = 0 ∨ (v j₀).val = 6 * R) :
    collarLam (spernerZ R v) = 0 := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd0 : dist01 (spernerZ R v j₀) = 1 := by
    dsimp only [spernerZ, dist01]
    rcases hb with h0 | h6
    · rw [h0, Nat.cast_zero, zero_sub, show -(2 * (R : ℝ)) / (2 * (R : ℝ)) = -1 by
        field_simp [ne_of_gt hR0]]
      norm_num
    · rw [h6, show ((6 * R : Nat) : ℝ) = 6 * (R : ℝ) by push_cast; ring,
        show (6 * (R : ℝ) - 2 * (R : ℝ)) / (2 * (R : ℝ)) = 2 by field_simp [ne_of_gt hR0]; ring]
      norm_num
  have hle : (1 : ℝ) ≤ collarDist (spernerZ R v) := by
    calc
      (1 : ℝ) = dist01 (spernerZ R v j₀) := hd0.symm
      _ ≤ ∑ j : Fin d, dist01 (spernerZ R v j) :=
          Finset.single_le_sum (fun j _ => dist01_nonneg (spernerZ R v j)) (Finset.mem_univ j₀)
  exact max_eq_left (by linarith)

section
open Classical

/-- Extended map `g̃` blending `I.g (projUnitBox z)` inside `[0, 1]^d` with `1 / 2` on ∂. -/
noncomputable def spernerGTilde {d : Nat} (I : ContinuousLocalOptInstance d) (R : Nat)
    (v : Fin d → Fin (6 * R + 1)) : Vec d :=
  fun j =>
    let z := spernerZ R v
    let x := projUnitBox z
    let lam := collarLam z
    if UnitBoxMem (I.g x) then lam * I.g x j + (1 - lam) * (1 / 2 : ℝ) else 1 / 2

/-- Displacement vector `δ(v) = g̃(v) - z(v)` used for Sperner coloring. -/
noncomputable def spernerDisp {d : Nat} (I : ContinuousLocalOptInstance d) (R : Nat)
    (v : Fin d → Fin (6 * R + 1)) : Vec d :=
  fun j => spernerGTilde I R v j - spernerZ R v j

private noncomputable def spernerColorAux {d : Nat} (δ : Vec d) : (k : Nat) → k ≤ d → Nat
  | 0, _ => d
  | k + 1, hk =>
      let prev := spernerColorAux δ k (Nat.le_of_lt hk)
      if prev < d then prev
      else if δ ⟨k, hk⟩ < 0 then k
      else d

private theorem spernerColorAux_spec {d : Nat} (δ : Vec d) :
    ∀ (k : Nat) (hk : k ≤ d),
      let c := spernerColorAux δ k hk
      (c ≤ d) ∧
      (c < d → ∃ hlt : c < d, δ ⟨c, hlt⟩ < 0 ∧ ∀ j : Fin d, j.val < c → 0 ≤ δ j) ∧
      (c = d → ∀ j : Fin d, j.val < k → 0 ≤ δ j)
  | 0, _ => ⟨le_rfl, fun h => False.elim (Nat.lt_irrefl d h), fun _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, hk => by
      have ih := spernerColorAux_spec δ k (Nat.le_of_lt hk)
      dsimp only [spernerColorAux]
      split_ifs with hprev hneg
      · refine ⟨Nat.le_of_lt hprev, fun _ => ih.2.1 hprev, fun heq => False.elim (by omega)⟩
      · have hpk : spernerColorAux δ k (Nat.le_of_lt hk) = d := by omega
        refine ⟨Nat.le_of_lt hk, fun _ => ⟨hk, hneg, fun j hj => ih.2.2 hpk j hj⟩,
          fun heq => False.elim (by omega)⟩
      · have hpk : spernerColorAux δ k (Nat.le_of_lt hk) = d := by omega
        refine ⟨le_rfl, fun h => False.elim (Nat.lt_irrefl d h), fun _ j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact ih.2.2 hpk j hlt
        · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
          rw [hj_eq]; exact le_of_not_gt hneg

/-- Canonical Sperner coloring: least `j < d` with `δ j < 0`, or `d` if `∀ j, 0 ≤ δ j`. -/
noncomputable def spernerColor {d : Nat} (δ : Vec d) : Fin (d + 1) :=
  ⟨spernerColorAux δ d le_rfl, Nat.lt_succ_of_le (spernerColorAux_spec δ d le_rfl).1⟩

private theorem spernerColor_lt_spec {d : Nat} {δ : Vec d} (h : (spernerColor δ).val < d) :
    ∃ hlt : (spernerColor δ).val < d,
      δ ⟨(spernerColor δ).val, hlt⟩ < 0 ∧ ∀ j : Fin d, j.val < (spernerColor δ).val → 0 ≤ δ j :=
  (spernerColorAux_spec δ d le_rfl).2.1 h

private theorem spernerColor_eq_spec {d : Nat} {δ : Vec d} (h : (spernerColor δ).val = d) :
    ∀ j : Fin d, 0 ≤ δ j := fun j =>
  (spernerColorAux_spec δ d le_rfl).2.2 h j j.isLt

private theorem spernerDisp_boundary {d R : Nat} (hR : 0 < R) (I : ContinuousLocalOptInstance d)
    (v : Fin d → Fin (6 * R + 1)) {j₀ : Fin d} (hb : (v j₀).val = 0 ∨ (v j₀).val = 6 * R)
    (j : Fin d) :
    spernerDisp I R v j = (3 * (R : ℝ) - ((v j).val : ℝ)) / (2 * (R : ℝ)) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hlam := collarLam_boundary hR v hb
  have hgt : spernerGTilde I R v j = 1 / 2 := by
    dsimp only [spernerGTilde]
    rw [hlam]
    split_ifs <;> ring
  dsimp only [spernerDisp, spernerZ]
  rw [hgt]
  field_simp [ne_of_gt hR0]
  ring

private theorem spernerColor_boundary_lt_iff {d R : Nat} (hR : 0 < R)
    (I : ContinuousLocalOptInstance d) (v : Fin d → Fin (6 * R + 1))
    {j₀ : Fin d} (hb : (v j₀).val = 0 ∨ (v j₀).val = 6 * R) (j : Fin d) :
    spernerDisp I R v j < 0 ↔ 3 * R < (v j).val := by
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [spernerDisp_boundary hR I v hb j]
  constructor
  · intro hneg
    have hnum : 3 * (R : ℝ) - ((v j).val : ℝ) < 0 := by
      by_contra hge
      have hge' : 0 ≤ (3 * (R : ℝ) - ((v j).val : ℝ)) / (2 * (R : ℝ)) :=
        div_nonneg (le_of_not_gt hge) (by linarith)
      linarith
    have hcast : (3 * (R : ℝ)) < ((v j).val : ℝ) := by linarith
    exact_mod_cast hcast
  · intro hgt
    have hcast : (3 * (R : ℝ)) < ((v j).val : ℝ) := by exact_mod_cast hgt
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Core fixed-point soundness lemma: any panchromatic cube-simplex yields a `ContinuousLocalOpt`
solution (either boundary exit, Lipschitz violation, or `ε`-approximate fixed point). -/
theorem sperner_panchromatic_to_sol {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (vs : Fin (d + 1) → (Fin d → Fin (6 * spernerR I + 1)))
    (hstep : ∀ i k : Fin (d + 1), ∀ j : Fin d,
      |(((vs i j).val : ℝ) - ((vs k j).val : ℝ))| ≤ 1)
    (hpan : ∀ c : Fin (d + 1), ∃ i : Fin (d + 1),
      spernerColor (spernerDisp I (spernerR I) (vs i)) = c) :
    ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w := by
  let R := spernerR I
  have hR : 0 < R := Nat.lt_of_lt_of_le (by omega : 0 < 2) (spernerR_ge_two I)
  have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd0 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let v₀ := vs ⟨0, Nat.succ_pos d⟩
  let x₀ := projUnitBox (spernerZ R v₀)
  by_cases hmem : ∃ i : Fin (d + 1), ¬ UnitBoxMem (I.g (projUnitBox (spernerZ R (vs i))))
  · obtain ⟨i, hi⟩ := hmem
    exact ⟨Sum.inl (projUnitBox (spernerZ R (vs i))), projUnitBox_mem _, Or.inl hi⟩
  · push Not at hmem
    by_cases hglip : ∃ i : Fin (d + 1),
        l2Dist (I.g (projUnitBox (spernerZ R (vs i)))) (I.g x₀) >
          I.lip * l2Dist (projUnitBox (spernerZ R (vs i))) x₀
    · obtain ⟨i, hi⟩ := hglip
      exact ⟨Sum.inr ⟨projUnitBox (spernerZ R (vs i)), x₀⟩,
        projUnitBox_mem _, projUnitBox_mem _, Or.inr hi⟩
    · push Not at hglip
      let η : ℝ := (I.lip + 2) * (d : ℝ) / (2 * (R : ℝ))
      have hη_nn : 0 ≤ η := by
        dsimp only [η]; have := I.lip_pos; positivity
      have hdisp_diff : ∀ i : Fin (d + 1), ∀ j : Fin d,
          |spernerDisp I R (vs i) j - spernerDisp I R v₀ j| ≤ η := by
        intro i j
        have hz_coord : ∀ k : Fin d, |spernerZ R (vs i) k - spernerZ R v₀ k| ≤ 1 / (2 * (R : ℝ)) := by
          intro k
          dsimp only [spernerZ]
          rw [show (((vs i k).val : ℝ) - 2 * (R : ℝ)) / (2 * (R : ℝ)) -
              (((v₀ k).val : ℝ) - 2 * (R : ℝ)) / (2 * (R : ℝ)) =
              (((vs i k).val : ℝ) - ((v₀ k).val : ℝ)) / (2 * (R : ℝ)) by ring,
            abs_div, abs_of_pos (by linarith : 0 < 2 * (R : ℝ))]
          exact (div_le_div_iff_of_pos_right (by linarith)).mpr (hstep i ⟨0, Nat.succ_pos d⟩ k)
        have hz_l2 : l2Dist (spernerZ R (vs i)) (spernerZ R v₀) ≤ (d : ℝ) / (2 * (R : ℝ)) := by
          rw [l2Dist, l2Norm, Real.sqrt_le_left (div_nonneg (Nat.cast_nonneg d) (by linarith))]
          have hsum : sqNorm (fun k => spernerZ R (vs i) k - spernerZ R v₀ k) ≤
              (d : ℝ) * (1 / (2 * (R : ℝ))) ^ 2 := by
            calc
              sqNorm (fun k => spernerZ R (vs i) k - spernerZ R v₀ k)
                  ≤ ∑ _k : Fin d, (1 / (2 * (R : ℝ))) ^ 2 := Finset.sum_le_sum fun k _ => by
                    have := abs_le.mp (hz_coord k); nlinarith
              _ = (d : ℝ) * (1 / (2 * (R : ℝ))) ^ 2 := by simp
          have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
          have hmul : (d : ℝ) * (1 / (2 * (R : ℝ))) ^ 2 ≤ ((d : ℝ) / (2 * (R : ℝ))) ^ 2 := by
            rw [show ((d : ℝ) / (2 * (R : ℝ))) ^ 2 = (d : ℝ) ^ 2 * (1 / (2 * (R : ℝ))) ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)
          exact le_trans hsum hmul
        have hx_l2 : l2Dist (projUnitBox (spernerZ R (vs i))) x₀ ≤ (d : ℝ) / (2 * (R : ℝ)) :=
          le_trans (projBox_nonexpansive (fun _ => zero_le_one) _ _) hz_l2
        have hg_coord : |I.g (projUnitBox (spernerZ R (vs i))) j - I.g x₀ j| ≤
            I.lip * (d : ℝ) / (2 * (R : ℝ)) := by
          have h1 : |I.g (projUnitBox (spernerZ R (vs i))) j - I.g x₀ j| ≤
              l2Dist (I.g (projUnitBox (spernerZ R (vs i)))) (I.g x₀) :=
            abs_coord_le_l2Norm (fun k => I.g (projUnitBox (spernerZ R (vs i))) k - I.g x₀ k) j
          have h2 : I.lip * l2Dist (projUnitBox (spernerZ R (vs i))) x₀ ≤
              I.lip * ((d : ℝ) / (2 * (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hx_l2 (le_of_lt I.lip_pos)
          rw [← mul_div_assoc] at h2
          linarith [hglip i]
        have hlam_diff : |collarLam (spernerZ R (vs i)) - collarLam (spernerZ R v₀)| ≤
            (d : ℝ) / (2 * (R : ℝ)) := by
          have h1 := collarLam_lip (spernerZ R (vs i)) (spernerZ R v₀)
          have h2 : ∑ k : Fin d, |spernerZ R (vs i) k - spernerZ R v₀ k| ≤
              (d : ℝ) * (1 / (2 * (R : ℝ))) := by
            calc
              ∑ k : Fin d, |spernerZ R (vs i) k - spernerZ R v₀ k|
                  ≤ ∑ _k : Fin d, (1 / (2 * (R : ℝ))) := Finset.sum_le_sum fun k _ => hz_coord k
              _ = (d : ℝ) * (1 / (2 * (R : ℝ))) := by simp
          linarith [show (d : ℝ) * (1 / (2 * (R : ℝ))) = (d : ℝ) / (2 * (R : ℝ)) by ring]
        have hgt_i : spernerGTilde I R (vs i) j =
            collarLam (spernerZ R (vs i)) * I.g (projUnitBox (spernerZ R (vs i))) j +
              (1 - collarLam (spernerZ R (vs i))) * (1 / 2 : ℝ) := by
          dsimp only [spernerGTilde]; exact ite_eq_left_iff.mpr fun hn => absurd (hmem i) hn
        have hgt_0 : spernerGTilde I R v₀ j =
            collarLam (spernerZ R v₀) * I.g x₀ j + (1 - collarLam (spernerZ R v₀)) * (1 / 2 : ℝ) := by
          dsimp only [spernerGTilde, x₀]
          exact ite_eq_left_iff.mpr fun hn => absurd (hmem ⟨0, Nat.succ_pos d⟩) hn
        have hg0_b : |I.g x₀ j - (1 / 2 : ℝ)| ≤ 1 / 2 := by
          obtain ⟨h0, h1⟩ := hmem ⟨0, Nat.succ_pos d⟩ j
          rw [abs_le]; constructor <;> linarith
        have hsplit_gt : spernerGTilde I R (vs i) j - spernerGTilde I R v₀ j =
            collarLam (spernerZ R (vs i)) * (I.g (projUnitBox (spernerZ R (vs i))) j - I.g x₀ j) +
            (collarLam (spernerZ R (vs i)) - collarLam (spernerZ R v₀)) * (I.g x₀ j - 1 / 2) := by
          rw [hgt_i, hgt_0]; ring
        have hgt_abs : |spernerGTilde I R (vs i) j - spernerGTilde I R v₀ j| ≤
            I.lip * (d : ℝ) / (2 * (R : ℝ)) + (1 / 2) * ((d : ℝ) / (2 * (R : ℝ))) := by
          rw [hsplit_gt]
          have htri := abs_add_le
            (collarLam (spernerZ R (vs i)) * (I.g (projUnitBox (spernerZ R (vs i))) j - I.g x₀ j))
            ((collarLam (spernerZ R (vs i)) - collarLam (spernerZ R v₀)) * (I.g x₀ j - 1 / 2))
          rw [abs_mul, abs_mul] at htri
          have hlam_b := collarLam_bounds (spernerZ R (vs i))
          have hlam_abs : |collarLam (spernerZ R (vs i))| ≤ 1 := by
            rw [abs_of_nonneg hlam_b.1]; exact hlam_b.2
          have hm1 : |collarLam (spernerZ R (vs i))| *
              |I.g (projUnitBox (spernerZ R (vs i))) j - I.g x₀ j| ≤
              1 * (I.lip * (d : ℝ) / (2 * (R : ℝ))) :=
            mul_le_mul hlam_abs hg_coord (abs_nonneg _) zero_le_one
          have hm2 : |collarLam (spernerZ R (vs i)) - collarLam (spernerZ R v₀)| *
              |I.g x₀ j - 1 / 2| ≤ ((d : ℝ) / (2 * (R : ℝ))) * (1 / 2) :=
            mul_le_mul hlam_diff hg0_b (abs_nonneg _) (div_nonneg (Nat.cast_nonneg d) (by linarith))
          linarith
        have hdisp_eq : spernerDisp I R (vs i) j - spernerDisp I R v₀ j =
            (spernerGTilde I R (vs i) j - spernerGTilde I R v₀ j) -
            (spernerZ R (vs i) j - spernerZ R v₀ j) := by
          dsimp only [spernerDisp]; ring
        have htri_d := abs_sub (spernerGTilde I R (vs i) j - spernerGTilde I R v₀ j)
          (spernerZ R (vs i) j - spernerZ R v₀ j)
        have h1_le_d : 1 / (2 * (R : ℝ)) ≤ (d : ℝ) / (2 * (R : ℝ)) :=
          (div_le_div_iff_of_pos_right (by linarith)).mpr hd0
        have heq_eta : I.lip * (d : ℝ) / (2 * (R : ℝ)) + (1 / 2) * ((d : ℝ) / (2 * (R : ℝ))) +
            (d : ℝ) / (2 * (R : ℝ)) ≤ η := by
          dsimp only [η]
          have hd_nn : 0 ≤ (d : ℝ) / (2 * (R : ℝ)) := div_nonneg (Nat.cast_nonneg d) (by linarith)
          linarith [show (I.lip + 2) * (d : ℝ) / (2 * (R : ℝ)) =
            I.lip * (d : ℝ) / (2 * (R : ℝ)) + 2 * ((d : ℝ) / (2 * (R : ℝ))) by ring]
        rw [hdisp_eq]
        exact le_trans htri_d
          (le_trans (add_le_add hgt_abs (le_trans (hz_coord j) h1_le_d)) heq_eta)
      have hdisp0 : ∀ j : Fin d, |spernerDisp I R v₀ j| ≤ η := by
        intro j
        obtain ⟨i_neg, hi_neg⟩ := hpan j.castSucc
        obtain ⟨i_pos, hi_pos⟩ := hpan ⟨d, Nat.lt_succ_self d⟩
        have hneg_val : spernerDisp I R (vs i_neg) j < 0 := by
          have hc : (spernerColor (spernerDisp I R (vs i_neg))).val = j.val :=
            congrArg Fin.val hi_neg
          obtain ⟨hlt, hneg, _⟩ := spernerColor_lt_spec (by rw [hc]; exact j.isLt)
          have hjeq : (⟨(spernerColor (spernerDisp I R (vs i_neg))).val, hlt⟩ : Fin d) = j :=
            Fin.ext hc
          rwa [hjeq] at hneg
        have hpos_val : 0 ≤ spernerDisp I R (vs i_pos) j :=
          spernerColor_eq_spec (congrArg Fin.val hi_pos) j
        have hd_n := abs_le.mp (hdisp_diff i_neg j)
        have hd_p := abs_le.mp (hdisp_diff i_pos j)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hgt0_b : ∀ j : Fin d, 0 ≤ spernerGTilde I R v₀ j ∧ spernerGTilde I R v₀ j ≤ 1 := by
        intro j
        have hlam := collarLam_bounds (spernerZ R v₀)
        obtain ⟨hg0, hg1⟩ := hmem ⟨0, Nat.succ_pos d⟩ j
        have hgt_eq : spernerGTilde I R v₀ j =
            collarLam (spernerZ R v₀) * I.g x₀ j + (1 - collarLam (spernerZ R v₀)) * (1 / 2 : ℝ) := by
          dsimp only [spernerGTilde, x₀]
          exact ite_eq_left_iff.mpr fun hn => absurd (hmem ⟨0, Nat.succ_pos d⟩) hn
        rw [hgt_eq]
        exact ⟨by nlinarith, by nlinarith⟩
      have hdist_box : ∀ j : Fin d, dist01 (spernerZ R v₀ j) ≤ η := by
        intro j
        have hgt_j := hgt0_b j
        have hd_j := abs_le.mp (hdisp0 j)
        have hzp : spernerZ R v₀ j = spernerGTilde I R v₀ j - spernerDisp I R v₀ j := by
          dsimp only [spernerDisp]; ring
        dsimp only [dist01]
        exact max_le hη_nn (max_le (by linarith) (by linarith))
      have h1_lam : 1 - collarLam (spernerZ R v₀) ≤ (d : ℝ) * η := by
        calc
          1 - collarLam (spernerZ R v₀) ≤ collarDist (spernerZ R v₀) := one_sub_collarLam_le _
          _ = ∑ j : Fin d, dist01 (spernerZ R v₀ j) := rfl
          _ ≤ ∑ _j : Fin d, η := Finset.sum_le_sum fun j _ => hdist_box j
          _ = (d : ℝ) * η := by simp
      have hgx_coord : ∀ j : Fin d, |I.g x₀ j - x₀ j| ≤ ((d : ℝ) + 2) * η := by
        intro j
        have hgt_eq : spernerGTilde I R v₀ j =
            collarLam (spernerZ R v₀) * I.g x₀ j + (1 - collarLam (spernerZ R v₀)) * (1 / 2 : ℝ) := by
          dsimp only [spernerGTilde, x₀]
          exact ite_eq_left_iff.mpr fun hn => absurd (hmem ⟨0, Nat.succ_pos d⟩) hn
        have h1 : |I.g x₀ j - spernerGTilde I R v₀ j| ≤ (d : ℝ) * η := by
          rw [hgt_eq, show I.g x₀ j - (collarLam (spernerZ R v₀) * I.g x₀ j +
              (1 - collarLam (spernerZ R v₀)) * (1 / 2 : ℝ)) =
              (1 - collarLam (spernerZ R v₀)) * (I.g x₀ j - 1 / 2) by ring, abs_mul]
          have hlam_b := collarLam_bounds (spernerZ R v₀)
          have h1l_nn : 0 ≤ 1 - collarLam (spernerZ R v₀) := by linarith
          obtain ⟨hg0, hg1⟩ := hmem ⟨0, Nat.succ_pos d⟩ j
          have hhalf : |I.g x₀ j - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          rw [abs_of_nonneg h1l_nn]
          have hmul_le := mul_le_mul_of_nonneg_left hhalf h1l_nn
          rw [mul_one] at hmul_le
          exact le_trans hmul_le h1_lam
        have h2 : |spernerZ R v₀ j - x₀ j| ≤ η := by
          dsimp only [x₀, projUnitBox, projBox]
          rw [dist01_eq_abs_sub_clamp]; exact hdist_box j
        have h3 : |spernerGTilde I R v₀ j - spernerZ R v₀ j| ≤ η := hdisp0 j
        have hsplit : I.g x₀ j - x₀ j =
            (I.g x₀ j - spernerGTilde I R v₀ j) +
            (spernerGTilde I R v₀ j - spernerZ R v₀ j) +
            (spernerZ R v₀ j - x₀ j) := by ring
        rw [hsplit]
        have ha1 := abs_le.mp h1
        have ha2 := abs_le.mp h2
        have ha3 := abs_le.mp h3
        rw [abs_le]
        exact ⟨by linarith [show ((d : ℝ) + 2) * η = (d : ℝ) * η + η + η by ring],
               by linarith [show ((d : ℝ) + 2) * η = (d : ℝ) * η + η + η by ring]⟩
      have hgx_l2 : l2Dist (I.g x₀) x₀ ≤ (d : ℝ) * ((d : ℝ) + 2) * η := by
        rw [l2Dist, l2Norm, Real.sqrt_le_left (by positivity)]
        have hsum : sqNorm (fun j => I.g x₀ j - x₀ j) ≤ (d : ℝ) * (((d : ℝ) + 2) * η) ^ 2 := by
          calc
            sqNorm (fun j => I.g x₀ j - x₀ j)
                ≤ ∑ _j : Fin d, (((d : ℝ) + 2) * η) ^ 2 := Finset.sum_le_sum fun j _ => by
                  have := abs_le.mp (hgx_coord j); nlinarith
            _ = (d : ℝ) * (((d : ℝ) + 2) * η) ^ 2 := by simp
        have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        have hmul : (d : ℝ) * (((d : ℝ) + 2) * η) ^ 2 ≤ ((d : ℝ) * ((d : ℝ) + 2) * η) ^ 2 := by
          rw [show ((d : ℝ) * ((d : ℝ) + 2) * η) ^ 2 = (d : ℝ) ^ 2 * (((d : ℝ) + 2) * η) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)
        exact le_trans hsum hmul
      by_cases hflip : |I.f (I.g x₀) - I.f x₀| > I.lip * l2Dist (I.g x₀) x₀
      · exact ⟨Sum.inr ⟨I.g x₀, x₀⟩, hmem ⟨0, Nat.succ_pos d⟩, projUnitBox_mem _, Or.inl hflip⟩
      · have hfle : |I.f (I.g x₀) - I.f x₀| ≤ I.lip * l2Dist (I.g x₀) x₀ := le_of_not_gt hflip
        have hceil := Nat.le_ceil (I.lip * (I.lip + 2) * (d : ℝ) ^ 2 * ((d : ℝ) + 2) / I.eps)
        have hR_ge : I.lip * (I.lip + 2) * (d : ℝ) ^ 2 * ((d : ℝ) + 2) / I.eps ≤ (R : ℝ) := by
          dsimp only [R, spernerR]; push_cast; linarith
        have hprod_le : I.lip * ((d : ℝ) * ((d : ℝ) + 2) * η) ≤ I.eps / 2 := by
          have h1 : I.lip * (I.lip + 2) * (d : ℝ) ^ 2 * ((d : ℝ) + 2) ≤ (R : ℝ) * I.eps :=
            (div_le_iff₀ I.eps_pos).mp hR_ge
          have heq : I.lip * ((d : ℝ) * ((d : ℝ) + 2) * η) =
              (I.lip * (I.lip + 2) * (d : ℝ) ^ 2 * ((d : ℝ) + 2)) / (2 * (R : ℝ)) := by
            dsimp only [η]; ring
          rw [heq]
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)
        have hlip_le : I.lip * l2Dist (I.g x₀) x₀ ≤ I.lip * ((d : ℝ) * ((d : ℝ) + 2) * η) :=
          mul_le_mul_of_nonneg_left hgx_l2 (le_of_lt I.lip_pos)
        have hfeps : |I.f (I.g x₀) - I.f x₀| ≤ I.eps := by
          linarith [I.eps_pos]
        exact ⟨Sum.inl x₀, projUnitBox_mem _, Or.inr (by linarith [(abs_le.mp hfeps).1])⟩

end

/-- Trivial `1`-vertex `PreprocEoLInstance` used for the `0`-dimensional base case. -/
def trivialEoLInstance : PreprocEoLInstance 1 where
  pos := zero_lt_one
  succ _ := 0
  pred _ := 0
  mutual_succ v hv := False.elim (hv (Fin.ext (by omega)))
  mutual_pred v hv := False.elim (hv (Fin.ext (by omega)))

/-- Decidable check that `p : Fin d → Fin d` is a permutation (injective). -/
def isPermFunBool {d : Nat} (p : Fin d → Fin d) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j => decide (p i = p j → i = j)

/-- `isPermFunBool p = true` iff `p` is injective on `Fin d`. -/
theorem isPermFunBool_iff {d : Nat} (p : Fin d → Fin d) :
    isPermFunBool p = true ↔ Function.Injective p := by
  simp only [isPermFunBool, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq]
  exact ⟨fun h _ _ hij => h _ _ hij, fun h _ _ hij => h hij⟩

/-- Explicit inverse of a finite permutation `p : Fin d → Fin d` (`0 < d`). -/
def invPerm {d : Nat} (hd : 0 < d) (p : Fin d → Fin d) (j : Fin d) : Fin d :=
  ((List.finRange d).find? fun i => decide (p i = j)).getD ⟨0, hd⟩

private theorem invPerm_right_inv {d : Nat} (hd : 0 < d) {p : Fin d → Fin d}
    (hp : Function.Injective p) (j : Fin d) : p (invPerm hd p j) = j := by
  have hsurj : Function.Surjective p := ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp, rfl⟩).2
  obtain ⟨i₀, hi₀⟩ := hsurj j
  dsimp only [invPerm]
  cases hf : (List.finRange d).find? fun i => decide (p i = j) with
  | none =>
      have hnone := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
      simp [hi₀] at hnone
  | some x =>
      have hsome := List.find?_some hf
      rw [decide_eq_true_eq] at hsome
      exact hsome

private theorem invPerm_left_inv {d : Nat} (hd : 0 < d) {p : Fin d → Fin d}
    (hp : Function.Injective p) (i : Fin d) : invPerm hd p (p i) = i :=
  hp (invPerm_right_inv hd hp (p i))

/-- A Kuhn simplex `(b, p)` inside the grid `[0, S]^d` (`b ∈ Fin S^d`, `p` permutation of `Fin d`). -/
@[ext]
structure KuhnSimplex (d S : Nat) where
  b : Fin d → Fin S -- Base corner coordinates of the enclosing unit cube.
  p : Fin d → Fin d -- Permutation ordering the unit coordinate steps.
  inj : Function.Injective p -- Certificate that `p` is a bijection on `Fin d`.

/-- Vertex `k ∈ {0, ..., d}` of a Kuhn simplex `σ = (b, p)` in `[0, S]^d`. -/
def simplexVertex {d S : Nat} (hd : 0 < d) (σ : KuhnSimplex d S) (k : Fin (d + 1)) :
    Fin d → Fin (S + 1) :=
  fun j => ⟨(σ.b j).val + if (invPerm hd σ.p j).val < k.val then 1 else 0, by
    have := (σ.b j).isLt; split_ifs <;> omega⟩

private theorem simplexVertex_step {d S : Nat} (hd : 0 < d) (σ : KuhnSimplex d S)
    (i k : Fin (d + 1)) (j : Fin d) :
    |((simplexVertex hd σ i j).val : ℝ) - ((simplexVertex hd σ k j).val : ℝ)| ≤ 1 := by
  dsimp only [simplexVertex]
  split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, add_zero] <;>
    rw [abs_le] <;> constructor <;> linarith

private theorem mod_left_right (d t : Nat) (hd : 0 < d) (ht : t < d) :
    ((t + d - 1) % d + 1) % d = t := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    have h2 : d - 1 + 1 = d := by omega
    rw [h2, Nat.mod_self]
  · have h1 : t + d - 1 = (t - 1) + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t - 1 < d)]
    have h2 : t - 1 + 1 = t := by omega
    rw [h2, Nat.mod_eq_of_lt ht]

private theorem mod_right_left (d t : Nat) (hd : 0 < d) (ht : t < d) :
    ((t + 1) % d + d - 1) % d = t := by
  by_cases hlt : t + 1 < d
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : t + 1 + d - 1 = t + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have heq : t + 1 = d := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    omega

/-- Cyclic left shift of a permutation `p : Fin d → Fin d`. -/
def permShiftLeft {d : Nat} (hd : 0 < d) (p : Fin d → Fin d) (t : Fin d) : Fin d :=
  p ⟨(t.val + 1) % d, Nat.mod_lt _ hd⟩

/-- Cyclic right shift of a permutation `p : Fin d → Fin d`. -/
def permShiftRight {d : Nat} (hd : 0 < d) (p : Fin d → Fin d) (t : Fin d) : Fin d :=
  p ⟨(t.val + d - 1) % d, Nat.mod_lt _ hd⟩

/-- Adjacent transposition of positions `k` and `k + 1` in `p : Fin d → Fin d`. -/
def permSwapAdj {d : Nat} (p : Fin d → Fin d) (k : Nat) (hk : k + 1 < d) (t : Fin d) : Fin d :=
  if t.val = k then p ⟨k + 1, hk⟩
  else if t.val = k + 1 then p ⟨k, Nat.lt_of_succ_lt hk⟩
  else p t

private theorem permShiftLeft_right {d : Nat} (hd : 0 < d) (p : Fin d → Fin d) :
    permShiftLeft hd (permShiftRight hd p) = p := by
  funext t
  dsimp only [permShiftLeft, permShiftRight]
  exact congrArg p (Fin.ext (mod_right_left d t.val hd t.isLt))

private theorem permShiftRight_left {d : Nat} (hd : 0 < d) (p : Fin d → Fin d) :
    permShiftRight hd (permShiftLeft hd p) = p := by
  funext t
  dsimp only [permShiftLeft, permShiftRight]
  exact congrArg p (Fin.ext (mod_left_right d t.val hd t.isLt))

private theorem permShiftLeft_inj {d : Nat} (hd : 0 < d) {p : Fin d → Fin d}
    (hp : Function.Injective p) : Function.Injective (permShiftLeft hd p) := by
  intro a b hab
  have heq := hp hab
  have hval := congrArg Fin.val heq
  dsimp only at hval
  apply Fin.ext
  have ha := mod_right_left d a.val hd a.isLt
  have hb := mod_right_left d b.val hd b.isLt
  rw [hval] at ha
  exact ha.symm.trans hb

private theorem permShiftRight_inj {d : Nat} (hd : 0 < d) {p : Fin d → Fin d}
    (hp : Function.Injective p) : Function.Injective (permShiftRight hd p) := by
  intro a b hab
  have heq := hp hab
  have hval := congrArg Fin.val heq
  dsimp only at hval
  apply Fin.ext
  have ha := mod_left_right d a.val hd a.isLt
  have hb := mod_left_right d b.val hd b.isLt
  rw [hval] at ha
  exact ha.symm.trans hb

private theorem permSwapAdj_invol {d : Nat} (p : Fin d → Fin d) (k : Nat) (hk : k + 1 < d) :
    permSwapAdj (permSwapAdj p k hk) k hk = p := by
  funext t
  dsimp only [permSwapAdj]
  by_cases h1 : t.val = k
  · have hne : ¬ (⟨k + 1, hk⟩ : Fin d).val = k := by dsimp; omega
    have heq : (⟨k + 1, hk⟩ : Fin d).val = k + 1 := rfl
    rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
        ite_eq_right_iff.mpr (fun hp => absurd hp hne),
        ite_eq_left_iff.mpr (fun hn => absurd heq hn)]
    exact congrArg p (Fin.ext h1.symm)
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)]
    by_cases h2 : t.val = k + 1
    · have heq : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d).val = k := rfl
      rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
          ite_eq_left_iff.mpr (fun hn => absurd heq hn)]
      exact congrArg p (Fin.ext h2.symm)
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2),
          ite_eq_right_iff.mpr (fun hp => absurd hp h1),
          ite_eq_right_iff.mpr (fun hp => absurd hp h2)]

private theorem permSwapAdj_inj {d : Nat} {p : Fin d → Fin d} (hp : Function.Injective p)
    (k : Nat) (hk : k + 1 < d) : Function.Injective (permSwapAdj p k hk) := by
  intro a b hab
  dsimp only [permSwapAdj] at hab
  split_ifs at hab <;> have hpi := congrArg Fin.val (hp hab) <;> apply Fin.ext <;>
    first | omega | (dsimp only at hpi; omega)

private theorem invPerm_permShiftLeft {d : Nat} (hd : 0 < d) {p : Fin d → Fin d}
    (hp : Function.Injective p) (j : Fin d) :
    invPerm hd (permShiftLeft hd p) j =
      ⟨((invPerm hd p j).val + d - 1) % d, Nat.mod_lt _ hd⟩ := by
  apply permShiftLeft_inj hd hp
  rw [invPerm_right_inv hd (permShiftLeft_inj hd hp)]
  dsimp only [permShiftLeft]
  have hmod : (⟨(((invPerm hd p j).val + d - 1) % d + 1) % d, Nat.mod_lt _ hd⟩ : Fin d) =
      invPerm hd p j :=
    Fin.ext (mod_left_right d (invPerm hd p j).val hd (invPerm hd p j).isLt)
  rw [hmod, invPerm_right_inv hd hp]

private theorem invPerm_permSwapAdj {d : Nat} (hd : 0 < d) {p : Fin d → Fin d}
    (hp : Function.Injective p) (k : Nat) (hk : k + 1 < d) (j : Fin d) :
    invPerm hd (permSwapAdj p k hk) j =
      if (invPerm hd p j).val = k then ⟨k + 1, hk⟩
      else if (invPerm hd p j).val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩
      else invPerm hd p j := by
  have hinj := permSwapAdj_inj hp k hk
  apply hinj
  rw [invPerm_right_inv hd hinj]
  dsimp only [permSwapAdj]
  by_cases h1 : (invPerm hd p j).val = k
  · rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn]
    have hne : ¬ (⟨k + 1, hk⟩ : Fin d).val = k := by dsimp; omega
    have heq : (⟨k + 1, hk⟩ : Fin d).val = k + 1 := rfl
    rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hne,
        ite_eq_left_iff.mpr fun hn => absurd heq hn]
    have hinv : invPerm hd p j = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
    rw [← hinv, invPerm_right_inv hd hp]
  · rw [ite_eq_right_iff.mpr fun hp' => absurd hp' h1]
    by_cases h2 : (invPerm hd p j).val = k + 1
    · rw [ite_eq_left_iff.mpr fun hn => absurd h2 hn]
      have heq : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d).val = k := rfl
      rw [ite_eq_left_iff.mpr fun hn => absurd heq hn]
      have hinv : invPerm hd p j = ⟨k + 1, hk⟩ := Fin.ext h2
      rw [← hinv, invPerm_right_inv hd hp]
    · rw [ite_eq_right_iff.mpr fun hp' => absurd hp' h2,
          ite_eq_right_iff.mpr fun hp' => absurd hp' h1,
          ite_eq_right_iff.mpr fun hp' => absurd hp' h2,
          invPerm_right_inv hd hp]

private theorem permShiftLeft_invParity {d : Nat} (hd : 0 < d) {p : Fin d → Fin d}
    (hp : Function.Injective p) :
    invParity (fun t => (permShiftLeft hd p t).val) =
      (invParity (fun t => (p t).val) ^^ decide ((d - 1) % 2 = 1)) := by
  have heq : (fun t : Fin d => (permShiftLeft hd p t).val) =
      moveRightN (fun t => (p t).val) 0 (d - 1) (by omega) := by
    funext t; rw [moveRightN_apply]; dsimp only [permShiftLeft]
    by_cases hlt : t.val < d - 1
    · have h1 : ¬ t.val < 0 := by omega
      have h2 : t.val < 0 + (d - 1) := by omega
      rw [ite_eq_right_iff.mpr fun hp' => absurd hp' h1, ite_eq_left_iff.mpr fun hn => absurd h2 hn]
    · have ht_eq : t.val = d - 1 := by omega
      have h1 : ¬ t.val < 0 := by omega
      have h2 : ¬ t.val < 0 + (d - 1) := by omega
      have h3 : t.val = 0 + (d - 1) := by omega
      rw [ite_eq_right_iff.mpr fun hp' => absurd hp' h1, ite_eq_right_iff.mpr fun hp' => absurd hp' h2,
        ite_eq_left_iff.mpr fun hn => absurd h3 hn]
      have hmod : (t.val + 1) % d = 0 := by rw [ht_eq, show d - 1 + 1 = d by omega, Nat.mod_self]
      exact congrArg (fun x => (p x).val) (Fin.ext hmod)
  rw [heq]; refine invParity_moveRightN (fun t => (p t).val) 0 (d - 1) (by omega) fun j _ _ heqv => ?_
  have hval := congrArg Fin.val (hp (Fin.ext heqv)); dsimp only at hval; omega

private theorem permSwapAdj_invParity {d : Nat} {p : Fin d → Fin d} (hp : Function.Injective p)
    (k : Nat) (hk : k + 1 < d) :
    invParity (fun t => (permSwapAdj p k hk t).val) = ! invParity (fun t => (p t).val) := by
  have heq : (fun t : Fin d => (permSwapAdj p k hk t).val) = swapAdjFn (fun t => (p t).val) k hk := by
    funext t; dsimp only [permSwapAdj, swapAdjFn]; split_ifs <;> rfl
  rw [heq]; refine invParity_swapAdj (fun t => (p t).val) k hk fun h => ?_
  have hval := congrArg Fin.val (hp (Fin.ext h)); dsimp only at hval; omega

/-- Single Kuhn-triangulation pivot across facet `k` of `σ` (`none` iff `k` lies on ∂`[0, S]^d`). -/
def kuhnPivot {d S : Nat} (hd : 0 < d) (σ : KuhnSimplex d S) (k : Fin (d + 1)) :
    Option (KuhnSimplex d S × Fin (d + 1)) :=
  if hk0 : k.val = 0 then
    if hbound : (σ.b (σ.p ⟨0, hd⟩)).val + 1 = S then none
    else
      have hlt : (σ.b (σ.p ⟨0, hd⟩)).val + 1 < S := by have := (σ.b (σ.p ⟨0, hd⟩)).isLt; omega
      some ({ b := fun j => if j = σ.p ⟨0, hd⟩ then ⟨(σ.b (σ.p ⟨0, hd⟩)).val + 1, hlt⟩ else σ.b j,
              p := permShiftLeft hd σ.p, inj := permShiftLeft_inj hd σ.inj }, ⟨d, Nat.lt_succ_self d⟩)
  else if hkd : k.val = d then
    if (σ.b (σ.p ⟨d - 1, by omega⟩)).val = 0 then none
    else
      some ({ b := fun j => if j = σ.p ⟨d - 1, by omega⟩ then
                ⟨(σ.b (σ.p ⟨d - 1, by omega⟩)).val - 1, by have := (σ.b (σ.p ⟨d - 1, by omega⟩)).isLt; omega⟩
              else σ.b j,
              p := permShiftRight hd σ.p, inj := permShiftRight_inj hd σ.inj }, ⟨0, Nat.succ_pos d⟩)
  else
    have hk_bound : k.val - 1 + 1 < d := by have := k.isLt; omega
    some ({ b := σ.b, p := permSwapAdj σ.p (k.val - 1) hk_bound, inj := permSwapAdj_inj σ.inj _ hk_bound }, k)

private theorem kuhnPivot_zero_eq {d S : Nat} (hd : 0 < d) (σ : KuhnSimplex d S)
    {k : Fin (d + 1)} (hk0 : k.val = 0) :
    kuhnPivot hd σ k =
      if hbound : (σ.b (σ.p ⟨0, hd⟩)).val + 1 = S then none
      else some ({ b := fun j => if j = σ.p ⟨0, hd⟩ then
                      ⟨(σ.b (σ.p ⟨0, hd⟩)).val + 1, by have := (σ.b (σ.p ⟨0, hd⟩)).isLt; omega⟩
                    else σ.b j,
                    p := permShiftLeft hd σ.p, inj := permShiftLeft_inj hd σ.inj },
                  ⟨d, Nat.lt_succ_self d⟩) := by
  dsimp only [kuhnPivot]; rw [dite_eq_left_of_eq_true (eq_true hk0)]

private theorem kuhnPivot_last_eq {d S : Nat} (hd : 0 < d) (σ : KuhnSimplex d S)
    {k : Fin (d + 1)} (hkd : k.val = d) :
    kuhnPivot hd σ k =
      if (σ.b (σ.p ⟨d - 1, by omega⟩)).val = 0 then none
      else some ({ b := fun j => if j = σ.p ⟨d - 1, by omega⟩ then
                      ⟨(σ.b (σ.p ⟨d - 1, by omega⟩)).val - 1, by
                        have := (σ.b (σ.p ⟨d - 1, by omega⟩)).isLt; omega⟩
                    else σ.b j,
                    p := permShiftRight hd σ.p, inj := permShiftRight_inj hd σ.inj },
                  ⟨0, Nat.succ_pos d⟩) := by
  dsimp only [kuhnPivot]; have hne0 : k.val ≠ 0 := by omega
  rw [dite_eq_right_of_eq_false (eq_false hne0), dite_eq_left_of_eq_true (eq_true hkd)]

private theorem kuhnPivot_mid_eq {d S : Nat} (hd : 0 < d) (σ : KuhnSimplex d S)
    {k : Fin (d + 1)} (hk0 : k.val ≠ 0) (hkd : k.val ≠ d) :
    kuhnPivot hd σ k =
      some ({ b := σ.b, p := permSwapAdj σ.p (k.val - 1) (by have := k.isLt; omega),
              inj := permSwapAdj_inj σ.inj (k.val - 1) (by have := k.isLt; omega) }, k) := by
  dsimp only [kuhnPivot]; rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hkd)]

private theorem kuhnPivot_ne {d S : Nat} (hd : 0 < d) {σ σ' : KuhnSimplex d S}
    {k k' : Fin (d + 1)} (hpiv : kuhnPivot hd σ k = some (σ', k')) : σ' ≠ σ := by
  intro heq; subst heq
  by_cases hk0 : k.val = 0
  · rw [kuhnPivot_zero_eq hd σ' hk0] at hpiv; split_ifs at hpiv
    have hb_eq := congrFun (congrArg KuhnSimplex.b (Option.some.inj hpiv |> congrArg Prod.fst)) (σ'.p ⟨0, hd⟩)
    dsimp only at hb_eq; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn] at hb_eq
    have := congrArg Fin.val hb_eq; dsimp only at this; omega
  · by_cases hkd : k.val = d
    · rw [kuhnPivot_last_eq hd σ' hkd] at hpiv; split_ifs at hpiv
      have hb_eq := congrFun (congrArg KuhnSimplex.b (Option.some.inj hpiv |> congrArg Prod.fst))
        (σ'.p ⟨d - 1, by omega⟩)
      dsimp only at hb_eq; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn] at hb_eq
      have := congrArg Fin.val hb_eq; dsimp only at this; omega
    · rw [kuhnPivot_mid_eq hd σ' hk0 hkd] at hpiv
      have hp_eq := congrFun (congrArg KuhnSimplex.p (Option.some.inj hpiv |> congrArg Prod.fst))
        ⟨k.val - 1, by have := k.isLt; omega⟩
      dsimp only [permSwapAdj] at hp_eq
      have heq_idx : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin d).val = k.val - 1 := rfl
      rw [ite_eq_left_iff.mpr fun hn => absurd heq_idx hn] at hp_eq
      have hinj := congrArg Fin.val (σ'.inj hp_eq); dsimp only at hinj; omega

private theorem kuhnPivot_invol {d S : Nat} (hd : 0 < d) {σ σ' : KuhnSimplex d S}
    {k k' : Fin (d + 1)} (hpiv : kuhnPivot hd σ k = some (σ', k')) : kuhnPivot hd σ' k' = some (σ, k) := by
  by_cases hk0 : k.val = 0
  · rw [kuhnPivot_zero_eq hd σ hk0] at hpiv; split_ifs at hpiv
    have hpair := Option.some.inj hpiv
    have hσ' : σ' = _ := (congrArg Prod.fst hpair).symm
    have hk' : k' = ⟨d, Nat.lt_succ_self d⟩ := (congrArg Prod.snd hpair).symm
    rw [hk', kuhnPivot_last_eq hd σ' rfl]
    have hj_eq : σ'.p ⟨d - 1, by omega⟩ = σ.p ⟨0, hd⟩ := by
      rw [hσ']; dsimp only [permShiftLeft]
      exact congrArg σ.p (Fin.ext (by dsimp; rw [show d - 1 + 1 = d by omega, Nat.mod_self]))
    have hbnz : ¬ (σ'.b (σ'.p ⟨d - 1, by omega⟩)).val = 0 := by
      rw [hj_eq, hσ']; dsimp only; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]; dsimp; omega
    rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hbnz]
    refine congrArg some (Prod.ext (KuhnSimplex.ext ?_ ?_) (Fin.ext hk0.symm))
    · funext j; apply Fin.ext; dsimp only
      by_cases hj : j = σ'.p ⟨d - 1, by omega⟩
      · rw [ite_eq_left_iff.mpr fun hn => absurd hj hn]; dsimp only
        rw [hj, hj_eq, hσ']; dsimp only; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]; dsimp
      · rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hj]
        have hj' : j ≠ σ.p ⟨0, hd⟩ := fun h => hj (h.trans hj_eq.symm)
        rw [hσ']; dsimp only; rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hj']
    · rw [hσ']; exact permShiftRight_left hd σ.p
  · by_cases hkd : k.val = d
    · rw [kuhnPivot_last_eq hd σ hkd] at hpiv; split_ifs at hpiv
      have hpair := Option.some.inj hpiv
      have hσ' : σ' = _ := (congrArg Prod.fst hpair).symm
      have hk' : k' = ⟨0, Nat.succ_pos d⟩ := (congrArg Prod.snd hpair).symm
      rw [hk', kuhnPivot_zero_eq hd σ' rfl]
      have hj_eq : σ'.p ⟨0, hd⟩ = σ.p ⟨d - 1, by omega⟩ := by
        rw [hσ']; dsimp only [permShiftRight]
        exact congrArg σ.p (Fin.ext (by dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]))
      have hb_lt : ¬ (σ'.b (σ'.p ⟨0, hd⟩)).val + 1 = S := by
        rw [hj_eq, hσ']; dsimp only; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]; dsimp; omega
      rw [dite_eq_right_of_eq_false (eq_false hb_lt)]
      refine congrArg some (Prod.ext (KuhnSimplex.ext ?_ ?_) (Fin.ext hkd.symm))
      · funext j; apply Fin.ext; dsimp only
        by_cases hj : j = σ'.p ⟨0, hd⟩
        · rw [ite_eq_left_iff.mpr fun hn => absurd hj hn]; dsimp only
          rw [hj, hj_eq, hσ']; dsimp only; rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]; dsimp; omega
        · rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hj]
          have hj' : j ≠ σ.p ⟨d - 1, by omega⟩ := fun h => hj (h.trans hj_eq.symm)
          rw [hσ']; dsimp only; rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hj']
      · dsimp only; rw [hσ']; exact permShiftLeft_right hd σ.p
    · rw [kuhnPivot_mid_eq hd σ hk0 hkd] at hpiv
      have hpair := Option.some.inj hpiv
      have hσ' : σ' = _ := (congrArg Prod.fst hpair).symm
      have hk' : k' = k := (congrArg Prod.snd hpair).symm
      rw [hk', kuhnPivot_mid_eq hd σ' hk0 hkd]
      refine congrArg some (Prod.ext (KuhnSimplex.ext (by rw [hσ']) ?_) rfl)
      rw [hσ']; exact permSwapAdj_invol σ.p (k.val - 1) (by have := k.isLt; omega)

private theorem kuhnPivot_facet_vertices_zero {d S : Nat} (hd : 0 < d) {σ σ' : KuhnSimplex d S}
    {k' : Fin (d + 1)} (hpiv : kuhnPivot hd σ ⟨0, Nat.succ_pos d⟩ = some (σ', k')) (i : Fin d) :
    simplexVertex hd σ ((0 : Fin (d + 1)).succAbove i) = simplexVertex hd σ' (k'.succAbove i) := by
  rw [kuhnPivot_zero_eq hd σ rfl] at hpiv; split_ifs at hpiv
  have hpair := Option.some.inj hpiv
  have hσ' : σ' = _ := (congrArg Prod.fst hpair).symm
  have hk' : k' = ⟨d, Nat.lt_succ_self d⟩ := (congrArg Prod.snd hpair).symm; subst hk'
  have hL : ((0 : Fin (d + 1)).succAbove i) = i.succ := rfl
  have hR : ((⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).succAbove i) = i.castSucc := by
    apply Fin.ext; dsimp [Fin.succAbove]
    rw [ite_eq_left_iff.mpr fun hn => absurd (show i.castSucc < ⟨d, _⟩ from i.isLt) hn]; rfl
  rw [hL, hR]; funext j; apply Fin.ext; dsimp only [simplexVertex]; rw [hσ']; dsimp only
  rw [invPerm_permShiftLeft hd σ.inj j]
  by_cases hj : j = σ.p ⟨0, hd⟩
  · subst hj; have hinv0 : invPerm hd σ.p (σ.p ⟨0, hd⟩) = ⟨0, hd⟩ := invPerm_left_inv hd σ.inj _
    have hcL : (invPerm hd σ.p (σ.p ⟨0, hd⟩)).val < i.succ.val := by rw [hinv0]; exact Nat.succ_pos _
    have hinv_d : ((invPerm hd σ.p (σ.p ⟨0, hd⟩)).val + d - 1) % d = d - 1 := by
      rw [hinv0]; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    have hcR : ¬ ((invPerm hd σ.p (σ.p ⟨0, hd⟩)).val + d - 1) % d < i.castSucc.val := by rw [hinv_d]; dsimp; omega
    simp only [↓reduceIte]
    rw [ite_eq_left_iff.mpr fun hn => absurd hcL hn, ite_eq_right_iff.mpr fun hp => absurd hp hcR]
  · have hne0 : (invPerm hd σ.p j).val ≠ 0 := fun hz => hj (by
      rw [← invPerm_right_inv hd σ.inj j]; exact congrArg σ.p (Fin.ext hz))
    have hinv_sub : ((invPerm hd σ.p j).val + d - 1) % d = (invPerm hd σ.p j).val - 1 := by
      have h1 : (invPerm hd σ.p j).val + d - 1 = ((invPerm hd σ.p j).val - 1) + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hinv_fin : (⟨((invPerm hd σ.p j).val + d - 1) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨(invPerm hd σ.p j).val - 1, by omega⟩ := Fin.ext hinv_sub
    rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hj, hinv_fin]
    have hiff : (invPerm hd σ.p j).val - 1 < i.castSucc.val ↔ (invPerm hd σ.p j).val < i.succ.val := by dsimp; omega
    simp only [hiff]

private theorem kuhnPivot_facet_vertices {d S : Nat} (hd : 0 < d) {σ σ' : KuhnSimplex d S}
    {k k' : Fin (d + 1)} (hpiv : kuhnPivot hd σ k = some (σ', k')) (i : Fin d) :
    simplexVertex hd σ (k.succAbove i) = simplexVertex hd σ' (k'.succAbove i) := by
  by_cases hk0 : k.val = 0
  · have hk_eq : k = ⟨0, Nat.succ_pos d⟩ := Fin.ext hk0; subst hk_eq; exact kuhnPivot_facet_vertices_zero hd hpiv i
  · by_cases hkd : k.val = d
    · have hinv := kuhnPivot_invol hd hpiv
      have hk'_eq : k' = ⟨0, Nat.succ_pos d⟩ := by
        rw [kuhnPivot_last_eq hd σ hkd] at hpiv; split_ifs at hpiv
        exact (Option.some.inj hpiv |> congrArg Prod.snd).symm
      subst hk'_eq; exact (kuhnPivot_facet_vertices_zero hd hinv i).symm
    · rw [kuhnPivot_mid_eq hd σ hk0 hkd] at hpiv; have hpair := Option.some.inj hpiv
      have hσ' : σ' = _ := (congrArg Prod.fst hpair).symm
      have hk' : k' = k := (congrArg Prod.snd hpair).symm; rw [hk']
      funext j; apply Fin.ext; dsimp only [simplexVertex]; rw [hσ']; dsimp only
      rw [invPerm_permSwapAdj hd σ.inj (k.val - 1) (by have := k.isLt; omega) j]
      have h_ne_k : (k.succAbove i).val ≠ k.val := fun heq => Fin.succAbove_ne k i (Fin.ext heq)
      split_ifs <;> first | rfl | (dsimp only at *; omega)

/-- Canonical orientation parity of facet `k` of Kuhn simplex `σ`. -/
def simplexFaceOrient {d S : Nat} (σ : KuhnSimplex d S) (k : Fin (d + 1)) : Bool :=
  invParity (fun t => (σ.p t).val) ^^ decide (k.val % 2 = 1)

private theorem kuhnPivot_faceOrient_zero {d S : Nat} (hd : 0 < d) {σ σ' : KuhnSimplex d S}
    {k' : Fin (d + 1)} (hpiv : kuhnPivot hd σ ⟨0, Nat.succ_pos d⟩ = some (σ', k')) :
    simplexFaceOrient σ' k' = ! simplexFaceOrient σ ⟨0, Nat.succ_pos d⟩ := by
  rw [kuhnPivot_zero_eq hd σ rfl] at hpiv; split_ifs at hpiv; have hpair := Option.some.inj hpiv
  have hσ' : σ' = _ := (congrArg Prod.fst hpair).symm
  have hk' : k' = ⟨d, Nat.lt_succ_self d⟩ := (congrArg Prod.snd hpair).symm; subst hk'
  dsimp only [simplexFaceOrient]; rw [hσ']; dsimp only; rw [permShiftLeft_invParity hd σ.inj]
  simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.xor_false]
  rcases Nat.mod_two_eq_zero_or_one d with hm | hm
  · have hm1 : (d - 1) % 2 = 1 := by omega
    cases invParity (fun t => (σ.p t).val) <;> simp [hm, hm1]
  · have hm1 : (d - 1) % 2 = 0 := by omega
    cases invParity (fun t => (σ.p t).val) <;> simp [hm, hm1]

private theorem kuhnPivot_faceOrient {d S : Nat} (hd : 0 < d) {σ σ' : KuhnSimplex d S}
    {k k' : Fin (d + 1)} (hpiv : kuhnPivot hd σ k = some (σ', k')) :
    simplexFaceOrient σ' k' = ! simplexFaceOrient σ k := by
  by_cases hk0 : k.val = 0
  · have hk_eq : k = ⟨0, Nat.succ_pos d⟩ := Fin.ext hk0; subst hk_eq; exact kuhnPivot_faceOrient_zero hd hpiv
  · by_cases hkd : k.val = d
    · have hinv := kuhnPivot_invol hd hpiv
      have hk'_eq : k' = ⟨0, Nat.succ_pos d⟩ := by
        rw [kuhnPivot_last_eq hd σ hkd] at hpiv; split_ifs at hpiv
        exact (Option.some.inj hpiv |> congrArg Prod.snd).symm
      subst hk'_eq; have hflip := kuhnPivot_faceOrient_zero hd hinv
      cases h1 : simplexFaceOrient σ k <;> cases h2 : simplexFaceOrient σ' ⟨0, Nat.succ_pos d⟩ <;> simp_all
    · rw [kuhnPivot_mid_eq hd σ hk0 hkd] at hpiv; have hpair := Option.some.inj hpiv
      have hσ' : σ' = _ := (congrArg Prod.fst hpair).symm
      have hk' : k' = k := (congrArg Prod.snd hpair).symm
      rw [hk']; dsimp only [simplexFaceOrient]; rw [hσ']; dsimp only
      rw [permSwapAdj_invParity σ.inj (k.val - 1) (by have := k.isLt; omega)]
      cases invParity (fun t => (σ.p t).val) <;> cases decide (k.val % 2 = 1) <;> rfl

/-- Color sequence `(color v_0, ..., color v_d)` across the `d + 1` vertices of `σ`. -/
noncomputable def simplexColors {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (σ : KuhnSimplex d (6 * spernerR I)) (k : Fin (d + 1)) : Fin (d + 1) :=
  spernerColor (spernerDisp I (spernerR I) (simplexVertex hd σ k))

/-- Boolean check that facet `k` of `f : Fin (d + 1) → Fin (d + 1)` contains all `{0, ..., d - 1}`. -/
def isFacetDoor {d : Nat} (f : Fin (d + 1) → Fin (d + 1)) (k : Fin (d + 1)) : Bool :=
  (List.finRange d).all fun c => (List.finRange d).any fun i => decide (f (k.succAbove i) = c.castSucc)

/-- Specification of `isFacetDoor f k = true`: every color `c < d` appears on facet `k`. -/
theorem isFacetDoor_iff {d : Nat} (f : Fin (d + 1) → Fin (d + 1)) (k : Fin (d + 1)) :
    isFacetDoor f k = true ↔ ∀ c : Fin d, ∃ i : Fin d, f (k.succAbove i) = c.castSucc := by
  simp only [isFacetDoor, List.all_eq_true, List.any_eq_true, List.mem_finRange, true_imp_iff, true_and,
    decide_eq_true_eq]

/-- Color sequence (as `Nat`) along facet `k` in increasing vertex order. -/
def facetColorSeq {d : Nat} (f : Fin (d + 1) → Fin (d + 1)) (k : Fin (d + 1)) (i : Fin d) : Nat :=
  (f (k.succAbove i)).val

/-- Base cube of the unique boundary door simplex (`x_{d-1} = 6*R - 1`, `x_j = 3*R` for `j < d - 1`). -/
def startCube {d : Nat} (_hd : 0 < d) (R : Nat) (hR : 1 ≤ R) : Fin d → Fin (6 * R) :=
  fun j => if j.val + 1 = d then ⟨6 * R - 1, by omega⟩ else ⟨3 * R, by omega⟩

/-- Descending coordinate permutation `t ↦ d - 1 - t` on `Fin d`. -/
def descPerm (d : Nat) (t : Fin d) : Fin d := ⟨d - 1 - t.val, by omega⟩

private theorem descPerm_inj (d : Nat) : Function.Injective (descPerm d) := by
  intro a b hab; have hval := congrArg Fin.val hab; dsimp only [descPerm] at hval; exact Fin.ext (by omega)

/-- Distinguished boundary-door starting Kuhn simplex `startSimplex`. -/
def startSimplex {d : Nat} (hd : 0 < d) (R : Nat) (hR : 1 ≤ R) : KuhnSimplex d (6 * R) where
  b := startCube hd R hR
  p := descPerm d
  inj := descPerm_inj d

private theorem strictDesc_eq_rev {d : Nat} (c : Fin d → Fin d)
    (hdec : ∀ i j : Fin d, i < j → c j < c i) (i : Fin d) : (c i).val = d - 1 - i.val := by
  have hub : ∀ k (hk : k < d), (c ⟨k, hk⟩).val ≤ d - 1 - k := fun k => by
    induction k with
    | zero => intro hk; have := (c ⟨0, hk⟩).isLt; omega
    | succ k ih =>
        intro hk; have hlt := hdec ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
        have h1 := ih (by omega); omega
  have hlb : ∀ r (hr : r < d), r ≤ (c ⟨d - 1 - r, by omega⟩).val := fun r => by
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
        intro hr; have hlt := hdec ⟨d - 1 - (r + 1), by omega⟩ ⟨d - 1 - r, by omega⟩ (by simp [Fin.lt_def]; omega)
        have h1 := ih (by omega); omega
  have hup := hub i.val i.isLt; have hdn := hlb (d - 1 - i.val) (by omega)
  have heq_idx : (⟨d - 1 - (d - 1 - i.val), by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
  rw [Fin.eta] at hup; rw [heq_idx] at hdn; omega

private theorem isFacetDoor_inj {d : Nat} (hd : 0 < d) {f : Fin (d + 1) → Fin (d + 1)}
    {t : Fin (d + 1)} (ht : isFacetDoor f t = true) :
    (∀ i : Fin d, (f (t.succAbove i)).val < d) ∧
    (∀ i j : Fin d, f (t.succAbove i) = f (t.succAbove j) → i = j) := by
  rw [isFacetDoor_iff] at ht
  have hlt : ∀ i : Fin d, (f (t.succAbove i)).val < d := by
    by_contra hnot; push Not at hnot; obtain ⟨i0, hi0⟩ := hnot
    let q : Fin d → Fin d := fun i =>
      if i = i0 then ⟨0, hd⟩ else if h : (f (t.succAbove i)).val < d then ⟨(f (t.succAbove i)).val, h⟩ else ⟨0, hd⟩
    have himg : ∀ c : Fin d, ∃ i : Fin d, i ≠ i0 ∧ q i = c := by
      intro c; obtain ⟨i, hi⟩ := ht c
      have hne : i ≠ i0 := fun heq => by have hcv := congrArg Fin.val hi; rw [heq] at hcv; dsimp at hcv; omega
      refine ⟨i, hne, Fin.ext ?_⟩; dsimp only [q]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hne]
      have hlt_c : (f (t.succAbove i)).val < d := by rw [hi]; exact c.isLt
      split_ifs; dsimp only; rw [hi]; rfl
    have hsurj : Function.Surjective q := fun c => let ⟨i, _, hi⟩ := himg c; ⟨i, hi⟩
    have hinj := ((Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, rfl⟩).1
    obtain ⟨i1, hne1, hq1⟩ := himg ⟨0, hd⟩
    have hq0 : q i0 = ⟨0, hd⟩ := by dsimp only [q]; exact ite_eq_left_iff.mpr fun hn => absurd rfl hn
    exact hne1 (hinj (hq1.trans hq0.symm))
  refine ⟨hlt, ?_⟩
  let g : Fin d → Fin d := fun i => ⟨(f (t.succAbove i)).val, hlt i⟩
  have hsurj : Function.Surjective g := fun c => let ⟨i, hi⟩ := ht c; ⟨i, Fin.ext (by dsimp [g]; rw [hi]; rfl)⟩
  have hinj := ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, rfl⟩).1
  intro i j hij; exact hinj (Fin.ext (congrArg (fun x : Fin (d + 1) => x.val) hij))

private theorem simplexColors_eq_castSucc {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (σ : KuhnSimplex d (6 * spernerR I)) (v : Fin (d + 1)) (c : Fin d)
    (hc : simplexColors hd I σ v = c.castSucc) :
    spernerDisp I (spernerR I) (simplexVertex hd σ v) c < 0 ∧
    ∀ j : Fin d, j.val < c.val → 0 ≤ spernerDisp I (spernerR I) (simplexVertex hd σ v) j := by
  dsimp only [simplexColors] at hc
  have hlt : (spernerColor (spernerDisp I (spernerR I) (simplexVertex hd σ v))).val < d := by rw [hc]; exact c.isLt
  obtain ⟨hlt', hneg, hnn⟩ := spernerColor_lt_spec hlt
  have h1 : (⟨(spernerColor (spernerDisp I (spernerR I) (simplexVertex hd σ v))).val, hlt'⟩ : Fin d) = c :=
    Fin.ext (by dsimp only; exact congrArg Fin.val hc)
  refine ⟨by rwa [h1] at hneg, fun j hj => hnn j ?_⟩
  have hvc := congrArg Fin.val hc; rw [Fin.val_castSucc] at hvc; omega

/-- Unique boundary `{0, ..., d - 1}`-door theorem (`sperner_boundary_door_unique`):
1. `(startSimplex, 0)` lies on `∂` and is a `{0, ..., d - 1}`-door;
2. No other `(σ, k)` on `∂` (`kuhnPivot = none`) can be a `{0, ..., d - 1}`-door. -/
theorem sperner_boundary_door_unique {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d) :
    let R := spernerR I
    let hR : 1 ≤ R := Nat.le_trans (by omega : 1 ≤ 2) (spernerR_ge_two I)
    (kuhnPivot hd (startSimplex hd R hR) ⟨0, Nat.succ_pos d⟩ = none ∧
      isFacetDoor (simplexColors hd I (startSimplex hd R hR)) ⟨0, Nat.succ_pos d⟩ = true) ∧
    (∀ (σ : KuhnSimplex d (6 * R)) (k : Fin (d + 1)),
      kuhnPivot hd σ k = none →
      isFacetDoor (simplexColors hd I σ) k = true →
      σ = startSimplex hd R hR ∧ k = ⟨0, Nat.succ_pos d⟩) := by
  let R := spernerR I; have hR2 : 2 ≤ R := spernerR_ge_two I
  have hR : 1 ≤ R := Nat.le_trans (by omega : 1 ≤ 2) hR2; have hR0 : 0 < R := by omega
  dsimp only; refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [kuhnPivot_zero_eq hd (startSimplex hd R hR) rfl]; dsimp only [startSimplex, startCube, descPerm]
    have hd1 : (d - 1 - 0) + 1 = d := by omega
    simp only [hd1, ↓reduceIte]
    rw [dite_eq_left_iff.mpr fun hn => absurd (by omega : 6 * R - 1 + 1 = 6 * R) hn]
  · rw [isFacetDoor_iff]; intro c; let i : Fin d := ⟨d - 1 - c.val, by omega⟩; refine ⟨i, ?_⟩
    let v := simplexVertex hd (startSimplex hd R hR) ((0 : Fin (d + 1)).succAbove i)
    have hinv_spec : ∀ j : Fin d, invPerm hd (descPerm d) j = ⟨d - 1 - j.val, by omega⟩ := fun j => by
      apply descPerm_inj d; rw [invPerm_right_inv hd (descPerm_inj d)]; exact Fin.ext (by dsimp [descPerm]; omega)
    have hb_side : (v ⟨d - 1, by omega⟩).val = 6 * R := by
      dsimp only [v, simplexVertex, startSimplex, startCube]
      have hsucc : ((0 : Fin (d + 1)).succAbove i).val = i.val + 1 := rfl
      rw [hsucc, hinv_spec ⟨d - 1, by omega⟩]
      have heq1 : (d - 1) + 1 = d := by omega
      have hlt0 : d - 1 - (d - 1) < i.val + 1 := by omega
      simp only [heq1, ↓reduceIte, hlt0]; omega
    have hv_gt : ∀ j : Fin d, 3 * R < (v j).val ↔ c.val ≤ j.val := by
      intro j; dsimp only [v, simplexVertex, startSimplex, startCube]
      have hsucc : ((0 : Fin (d + 1)).succAbove i).val = i.val + 1 := rfl
      rw [hsucc, hinv_spec j]
      by_cases hjd : j.val + 1 = d <;> by_cases hlt1 : d - 1 - j.val < i.val + 1 <;>
        simp only [hjd, hlt1, ↓reduceIte] <;> constructor <;> intro _ <;> dsimp [i] at hlt1 ⊢ <;> omega
    have hc_disp_neg : spernerDisp I R v c < 0 :=
      (spernerColor_boundary_lt_iff hR0 I v (Or.inr hb_side) c).mpr ((hv_gt c).mpr le_rfl)
    have hc_prev_nn : ∀ j : Fin d, j.val < c.val → 0 ≤ spernerDisp I R v j := fun j hj => by
      by_contra hlt
      exact absurd ((hv_gt j).mp ((spernerColor_boundary_lt_iff hR0 I v
        (Or.inr hb_side) j).mp (lt_of_not_ge hlt))) (by omega)
    dsimp only [simplexColors]; change spernerColor (spernerDisp I R v) = c.castSucc; apply Fin.ext
    by_cases hlt_d : (spernerColor (spernerDisp I R v)).val < d
    · obtain ⟨hlt', hneg, hnn⟩ := spernerColor_lt_spec hlt_d; by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · linarith [hc_prev_nn ⟨(spernerColor (spernerDisp I R v)).val, hlt'⟩ h1]
      · linarith [hnn c h2]
    · have heqd : (spernerColor (spernerDisp I R v)).val = d := by
        have := (spernerColor (spernerDisp I R v)).isLt; omega
      linarith [spernerColor_eq_spec heqd c]
  · intro σ k hpiv hdoor_raw
    have ⟨hc_spec, hfk_inj⟩ := isFacetDoor_inj hd hdoor_raw
    have hdoor := (isFacetDoor_iff _ _).mp hdoor_raw
    have hk_bound : (k.val = 0 ∧ (σ.b (σ.p ⟨0, hd⟩)).val + 1 = 6 * R) ∨
        (k.val = d ∧ (σ.b (σ.p ⟨d - 1, by omega⟩)).val = 0) := by
      by_cases hk0 : k.val = 0
      · rw [kuhnPivot_zero_eq hd σ hk0] at hpiv; split_ifs at hpiv with hb; exact Or.inl ⟨hk0, hb⟩
      · by_cases hkd : k.val = d
        · rw [kuhnPivot_last_eq hd σ hkd] at hpiv; split_ifs at hpiv with hb; exact Or.inr ⟨hkd, hb⟩
        · rw [kuhnPivot_mid_eq hd σ hk0 hkd] at hpiv; cases hpiv
    rcases hk_bound with ⟨hk0, hbp0⟩ | ⟨hkd, hbp_last⟩
    · have hk_eq : k = (0 : Fin (d + 1)) := Fin.ext hk0; subst hk_eq
      let j0 := σ.p ⟨0, hd⟩
      have hv_top : ∀ i : Fin d, (simplexVertex hd σ ((0 : Fin (d + 1)).succAbove i) j0).val = 6 * R := by
        intro i; dsimp only [simplexVertex]
        have hinv0 : invPerm hd σ.p j0 = ⟨0, hd⟩ := invPerm_left_inv hd σ.inj _
        have hsucc : ((0 : Fin (d + 1)).succAbove i).val = i.val + 1 := rfl
        rw [hinv0, hsucc, ite_eq_left_iff.mpr fun hn => absurd (Nat.succ_pos i.val) hn]; exact hbp0
      have hj0_eq : j0 = ⟨d - 1, by omega⟩ := by
        obtain ⟨i_last, hi_last⟩ := hdoor ⟨d - 1, by omega⟩
        have ⟨_, hnn⟩ := simplexColors_eq_castSucc hd I σ _ ⟨d - 1, by omega⟩ hi_last
        have hj0_neg := (spernerColor_boundary_lt_iff hR0 I _ (Or.inr (hv_top i_last)) j0).mpr
          (by rw [hv_top i_last]; omega)
        by_contra hne
        have hj0_lt : j0.val < (⟨d - 1, by omega⟩ : Fin d).val := by
          have := j0.isLt; dsimp; exact Nat.lt_of_le_of_ne (by omega) fun h => hne (Fin.ext h)
        linarith [hnn j0 hj0_lt]
      have hbp_top : (σ.b ⟨d - 1, by omega⟩).val = 6 * R - 1 := by
        change (σ.b j0).val + 1 = 6 * R at hbp0; rw [← hj0_eq]; omega
      have hb_mid : ∀ j : Fin d, j.val + 1 < d → (σ.b j).val = 3 * R := fun j hjd => by
        by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨i_j, hi_j⟩ := hdoor j
          have hneg := (simplexColors_eq_castSucc hd I σ _ j hi_j).1
          have h3R := (spernerColor_boundary_lt_iff hR0 I _ (Or.inr (hv_top i_j)) j).mp hneg
          dsimp only [simplexVertex] at h3R; split_ifs at h3R <;> omega
        · obtain ⟨i_last, hi_last⟩ := hdoor ⟨d - 1, by omega⟩
          have hnn := (simplexColors_eq_castSucc hd I σ _ ⟨d - 1, by omega⟩ hi_last).2
          have hj_neg := (spernerColor_boundary_lt_iff hR0 I _ (Or.inr (hv_top i_last)) j).mpr
            (by dsimp only [simplexVertex]; split_ifs <;> omega)
          linarith [hnn j (by dsimp; omega)]
      have hb_eq : σ.b = startCube hd R hR := by
        funext j; apply Fin.ext; dsimp only [startCube]; have := j.isLt
        by_cases hjd : j.val + 1 = d
        · simp only [hjd, ↓reduceIte]; rw [show j = ⟨d - 1, by omega⟩ from Fin.ext (by dsimp; omega), hbp_top]
        · simp only [hjd, ↓reduceIte]; exact hb_mid j (by omega)
      let cFun : Fin d → Fin d := fun i => ⟨(simplexColors hd I σ ((0 : Fin (d + 1)).succAbove i)).val, hc_spec i⟩
      have hc_inj : Function.Injective cFun := fun i j hij =>
        hfk_inj i j (Fin.ext (congrArg (fun x : Fin d => x.val) hij))
      have hcoord_gt : ∀ (i r : Fin d),
          3 * R < (simplexVertex hd σ ((0 : Fin (d + 1)).succAbove i) r).val ↔ (invPerm hd σ.p r).val ≤ i.val := by
        intro i r; dsimp only [simplexVertex]
        have hsucc : ((0 : Fin (d + 1)).succAbove i).val = i.val + 1 := rfl
        rw [hsucc, hb_eq]; dsimp only [startCube]; have := r.isLt
        by_cases hrd : r.val + 1 = d
        · have hr_p : r = σ.p ⟨0, hd⟩ := (Fin.ext (by dsimp; omega) : r = ⟨d - 1, by omega⟩).trans hj0_eq.symm
          have hinv0 : invPerm hd σ.p r = ⟨0, hd⟩ := by rw [hr_p]; exact invPerm_left_inv hd σ.inj _
          simp only [hrd, ↓reduceIte, hinv0, ite_eq_left_iff.mpr fun hn => absurd (Nat.succ_pos i.val) hn]
          constructor <;> intro _ <;> omega
        · simp only [hrd, ↓reduceIte]; split_ifs <;> constructor <;> intro _ <;> omega
      have hc_min : ∀ (i r : Fin d),
          (invPerm hd σ.p (cFun i)).val ≤ i.val ∧ ((invPerm hd σ.p r).val ≤ i.val → (cFun i).val ≤ r.val) := by
        intro i r; obtain ⟨hlt', hneg, hnn⟩ := spernerColor_lt_spec (hc_spec i)
        have hci_fin : cFun i = ⟨(simplexColors hd I σ ((0 : Fin (d + 1)).succAbove i)).val, hlt'⟩ := rfl
        refine ⟨?_, ?_⟩
        · rw [hci_fin]; exact (hcoord_gt i _).mp ((spernerColor_boundary_lt_iff hR0 I _ (Or.inr (hv_top i)) _).mp hneg)
        · intro hle; by_contra hr_lt
          have h0_le := hnn r (Nat.lt_of_not_le hr_lt)
          linarith [(spernerColor_boundary_lt_iff hR0 I _ (Or.inr (hv_top i)) r).mpr ((hcoord_gt i r).mpr hle)]
      have hdec : ∀ i j : Fin d, i < j → cFun j < cFun i := fun i j hij => by
        have hle := (hc_min j (cFun i)).2 (le_trans (hc_min i i).1 (Nat.le_of_lt hij))
        have hne : cFun j ≠ cFun i := fun h => absurd (hc_inj h) (ne_of_gt hij)
        exact Fin.lt_def.mpr (Nat.lt_of_le_of_ne hle (Fin.val_injective.ne hne))
      have hc_rev : ∀ t : Fin d, (cFun t).val = d - 1 - t.val := strictDesc_eq_rev cFun hdec
      have hp_eq : σ.p = descPerm d := by
        funext t; have hinv_t : (invPerm hd σ.p (cFun t)).val ≤ t.val := (hc_min t t).1
        have hinv_eq : invPerm hd σ.p (cFun t) = t := by
          rcases Nat.eq_zero_or_pos t.val with hz | _
          · exact Fin.ext (by omega)
          · by_contra hne
            have hlt_t : (invPerm hd σ.p (cFun t)).val ≤ t.val - 1 := by
              have : (invPerm hd σ.p (cFun t)).val ≠ t.val := fun h => hne (Fin.ext h); omega
            have hprev_le := (hc_min ⟨t.val - 1, by omega⟩ (cFun t)).2 hlt_t
            have hprev_eq := hc_rev ⟨t.val - 1, by omega⟩; have hcur_eq := hc_rev t
            dsimp only at hprev_eq hcur_eq; omega
        calc σ.p t = σ.p (invPerm hd σ.p (cFun t)) := congrArg σ.p hinv_eq.symm
          _ = cFun t := invPerm_right_inv hd σ.inj _
          _ = descPerm d t := Fin.ext (hc_rev t)
      exact ⟨KuhnSimplex.ext hb_eq hp_eq, rfl⟩
    · exfalso; let jLast := σ.p ⟨d - 1, by omega⟩; obtain ⟨i_j, hi_j⟩ := hdoor jLast
      have hneg := (simplexColors_eq_castSucc hd I σ _ jLast hi_j).1
      have hv_bot : (simplexVertex hd σ (k.succAbove i_j) jLast).val = 0 := by
        dsimp only [simplexVertex]
        have hinv_last : invPerm hd σ.p jLast = ⟨d - 1, by omega⟩ := invPerm_left_inv hd σ.inj _
        have hsucc_lt : (k.succAbove i_j).val < d := by
          dsimp only [Fin.succAbove]; have hlt_k : i_j.castSucc < k := by rw [Fin.lt_def, hkd]; exact i_j.isLt
          rw [ite_eq_left_iff.mpr fun hn => absurd hlt_k hn]; exact i_j.isLt
        have hnot : ¬ (⟨d - 1, by omega⟩ : Fin d).val < (k.succAbove i_j).val := by dsimp; omega
        rw [hinv_last, ite_eq_right_iff.mpr fun hp => absurd hp hnot]; exact hbp_last
      have h3R := (spernerColor_boundary_lt_iff hR0 I _ (Or.inl hv_bot) jLast).mp hneg; omega

/-- A coloring `f : Fin (d + 1) → Fin (d + 1)` is panchromatic iff every color in `Fin (d + 1)`
appears at some vertex. -/
def IsPanchromaticColoring {d : Nat} (f : Fin (d + 1) → Fin (d + 1)) : Prop :=
  ∀ c : Fin (d + 1), ∃ k : Fin (d + 1), f k = c

private theorem facetColorSeq_swap_pair {d : Nat} (f : Fin (d + 1) → Fin (d + 1))
    {k1 k2 : Fin (d + 1)} (hlt : k1 < k2) (heq : f k1 = f k2) (i : Fin d) :
    facetColorSeq f k1 i =
      moveRightN (facetColorSeq f k2) k1.val (k2.val - k1.val - 1) (by omega) i := by
  rw [moveRightN_apply]; dsimp only [facetColorSeq]
  by_cases hi1 : i.val < k1.val
  · rw [ite_eq_left_iff.mpr fun hn => absurd hi1 hn]
    have hs1 : k1.succAbove i = i.castSucc := by
      dsimp only [Fin.succAbove]; exact ite_eq_left_iff.mpr fun hn => absurd (show i.castSucc < k1 from hi1) hn
    have hs2 : k2.succAbove i = i.castSucc := by
      dsimp only [Fin.succAbove]
      exact ite_eq_left_iff.mpr fun hn => absurd (show i.castSucc < k2 from lt_trans hi1 hlt) hn
    rw [hs1, hs2]
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hi1]
    have hs1 : k1.succAbove i = i.succ := by
      dsimp only [Fin.succAbove]; exact ite_eq_right_iff.mpr fun hp => absurd (show i.val < k1.val from hp) hi1
    rw [hs1]
    by_cases hi2 : i.val < k1.val + (k2.val - k1.val - 1)
    · rw [ite_eq_left_iff.mpr fun hn => absurd hi2 hn]
      have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hs2 : k2.succAbove ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ = i.succ := by
        apply Fin.ext; dsimp only [Fin.succAbove]
        have hlt2 : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d).castSucc < k2 := by
          simp only [Fin.lt_def, Fin.val_castSucc]; rw [hmod]; omega
        rw [ite_eq_left_iff.mpr fun hn => absurd hlt2 hn]; dsimp; exact hmod
      rw [hs2]
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp hi2]
      by_cases hi3 : i.val = k1.val + (k2.val - k1.val - 1)
      · rw [ite_eq_left_iff.mpr fun hn => absurd hi3 hn]
        have h_i_k2 : i.succ = k2 := Fin.ext (by dsimp; omega)
        have hs2 : k2.succAbove ⟨k1.val, by omega⟩ = k1 := by
          apply Fin.ext; dsimp only [Fin.succAbove]
          have hlt2 : (⟨k1.val, by omega⟩ : Fin d).castSucc < k2 := by
            simp only [Fin.lt_def, Fin.val_castSucc]; exact hlt
          rw [ite_eq_left_iff.mpr fun hn => absurd hlt2 hn]; rfl
        rw [h_i_k2, hs2, heq]
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hi3]
        have hs2 : k2.succAbove i = i.succ := by
          dsimp only [Fin.succAbove]
          have hnot2 : ¬ i.castSucc < k2 := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
          exact ite_eq_right_iff.mpr fun hp => absurd hp hnot2
        rw [hs2]

/-- Sperner door dichotomy on a single `(d + 1)`-vertex simplex:
if facet `k` is a `{0, ..., d - 1}`-door, then either `f` is panchromatic and `k` is the UNIQUE
door of `f`, or `f` has EXACTLY two doors `k₁ < k₂` whose facet color parities differ by
`(k₂ - k₁ - 1) % 2`. -/
theorem sperner_doors_dichotomy {d : Nat} (f : Fin (d + 1) → Fin (d + 1)) {k : Fin (d + 1)}
    (hk : isFacetDoor f k = true) :
    (IsPanchromaticColoring f ∧ ∀ t : Fin (d + 1), isFacetDoor f t = true → t = k) ∨
    (∃ k1 k2 : Fin (d + 1), k1 < k2 ∧ f k1 = f k2 ∧
      (∀ t : Fin (d + 1), isFacetDoor f t = true ↔ t = k1 ∨ t = k2) ∧
      invParity (facetColorSeq f k1) =
        (invParity (facetColorSeq f k2) ^^ decide ((k2.val - k1.val - 1) % 2 = 1))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · left; exact ⟨fun c => ⟨0, Fin.ext (by omega)⟩, fun t _ => Fin.ext (by omega)⟩
  · have hk_iff := (isFacetDoor_iff f k).mp hk
    by_cases hfk_top : (f k).val = d
    · left; refine ⟨fun c => ?_, fun t ht => ?_⟩
      · by_cases hcd : c.val < d
        · obtain ⟨i, hi⟩ := hk_iff ⟨c.val, hcd⟩; exact ⟨k.succAbove i, hi.trans (Fin.ext rfl)⟩
        · exact ⟨k, Fin.ext (by have := c.isLt; omega)⟩
      · by_contra hne; obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
        have hlt := (isFacetDoor_inj hd ht).1 j; rw [hj, hfk_top] at hlt; exact Nat.lt_irrefl d hlt
    · right; have hfk_lt : (f k).val < d := by have := (f k).isLt; omega
      obtain ⟨i0, hi0⟩ := hk_iff ⟨(f k).val, hfk_lt⟩; let k' := k.succAbove i0
      have hk_ne : k ≠ k' := (Fin.succAbove_ne k i0).symm
      have heq_kk' : f k = f k' := Fin.ext (by rw [hi0]; rfl)
      have hk'_door : isFacetDoor f k' = true := by
        rw [isFacetDoor_iff]; intro c; obtain ⟨i, hi⟩ := hk_iff c
        by_cases hii : i = i0
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk_ne
          refine ⟨j, ?_⟩; rw [hj, heq_kk']; change f (k.succAbove i0) = c.castSucc; rwa [← hii]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun h => hii (Fin.succAbove_right_injective h))
          exact ⟨j, by rw [hj, hi]⟩
      let k1 : Fin (d + 1) := if k < k' then k else k'
      let k2 : Fin (d + 1) := if k < k' then k' else k
      have hk1_lt_k2 : k1 < k2 := by
        dsimp only [k1, k2]; rcases lt_or_gt_of_ne hk_ne with h | h
        · rw [ite_eq_left_iff.mpr fun hn => absurd h hn, ite_eq_left_iff.mpr fun hn => absurd h hn]; exact h
        · rw [ite_eq_right_iff.mpr fun hp => absurd hp (not_lt.mpr (le_of_lt h)),
              ite_eq_right_iff.mpr fun hp => absurd hp (not_lt.mpr (le_of_lt h))]; exact h
      have hk1_door : isFacetDoor f k1 = true := by dsimp only [k1]; split_ifs <;> assumption
      have hk2_door : isFacetDoor f k2 = true := by dsimp only [k2]; split_ifs <;> assumption
      have heq_12 : f k1 = f k2 := by dsimp only [k1, k2]; split_ifs; exact heq_kk'; exact heq_kk'.symm
      refine ⟨k1, k2, hk1_lt_k2, heq_12, fun t => ⟨fun ht => ?_, ?_⟩, ?_⟩
      · by_contra hnot; push Not at hnot
        obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq (Ne.symm hnot.1)
        obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq (Ne.symm hnot.2)
        have hj_eq := (isFacetDoor_inj hd ht).2 j1 j2 (by rw [hj1, hj2, heq_12])
        exact (ne_of_lt hk1_lt_k2) (hj1.symm.trans (hj_eq ▸ hj2))
      · rintro (rfl | rfl) <;> assumption
      · have hseq : facetColorSeq f k1 = moveRightN (facetColorSeq f k2) k1.val (k2.val - k1.val - 1) (by omega) :=
          funext (facetColorSeq_swap_pair f hk1_lt_k2 heq_12)
        rw [hseq]; refine invParity_moveRightN (facetColorSeq f k2) k1.val (k2.val - k1.val - 1) (by omega) ?_
        intro j hj1 _ heq_c; dsimp only [facetColorSeq] at heq_c
        have hij := (isFacetDoor_inj hd hk2_door).2 ⟨k1.val, by omega⟩ j (Fin.ext heq_c)
        have hval := congrArg Fin.val hij; have := k2.isLt; dsimp only at hval; omega

/-- Encoding cancels `vecFinDecode` identically for all `d` and `0 < K`. -/
theorem vecFinEncode_decode :
    ∀ {d : Nat} (K : Nat) (hK : 0 < K) (idx : Fin (K ^ d)),
      vecFinEncode K hK (vecFinDecode K hK idx) = idx
  | 0, K, hK, idx => Fin.ext (by
      have h1 := idx.isLt; have h2 := (vecFinEncode K hK (vecFinDecode K hK idx)).isLt
      simp only [Nat.pow_zero] at h1 h2; omega)
  | d + 1, K, hK, idx => by
      have hlt : idx.val < K * K ^ d := by simpa only [Nat.pow_succ, Nat.mul_comm] using idx.isLt
      let q : Fin (K ^ d) := ⟨idx.val / K, Nat.div_lt_of_lt_mul hlt⟩
      have ihv := congrArg Fin.val (vecFinEncode_decode K hK q)
      have h0 : (vecFinDecode K hK idx 0).val = idx.val % K := rfl
      have htail : (fun i : Fin d => vecFinDecode K hK idx i.succ) = vecFinDecode K hK q := by
        funext i; simp only [vecFinDecode, Fin.cons_succ]; rfl
      apply Fin.ext; dsimp only [vecFinEncode]; rw [h0, htail, ihv]
      exact Nat.mod_add_div idx.val K

/-- Raw orientation of facet `k` of `σ`: face orientation XOR facet-color inversion parity. -/
noncomputable def spernerRawDoorDir {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (σ : KuhnSimplex d (6 * spernerR I)) (k : Fin (d + 1)) : Bool :=
  simplexFaceOrient σ k ^^ invParity (facetColorSeq (simplexColors hd I σ) k)

/-- Normalized facet-door direction (`true` = outgoing `succ`, `false` = incoming `pred`),
calibrated so `(startSimplex, 0)` is incoming (`false`). -/
noncomputable def spernerDoorDir {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (σ : KuhnSimplex d (6 * spernerR I)) (k : Fin (d + 1)) : Bool :=
  let R := spernerR I
  let hR : 1 ≤ R := Nat.le_trans (by omega : 1 ≤ 2) (spernerR_ge_two I)
  xor (spernerRawDoorDir hd I σ k)
    (spernerRawDoorDir hd I (startSimplex hd R hR) ⟨0, Nat.succ_pos d⟩)

private theorem spernerDoorDir_start {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d) :
    let R := spernerR I
    let hR : 1 ≤ R := Nat.le_trans (by omega : 1 ≤ 2) (spernerR_ge_two I)
    spernerDoorDir hd I (startSimplex hd R hR) ⟨0, Nat.succ_pos d⟩ = false := by
  dsimp only [spernerDoorDir]; exact Bool.xor_self _

private theorem xor_flip_pair :
    ∀ a b c : Bool, xor ((!a) ^^ b) c = ! xor (a ^^ b) c := by decide

private theorem xor_three_opp :
    ∀ a b c d1 d2 d3 : Bool, d1 = !(d2 ^^ d3) →
      xor ((a ^^ d1) ^^ (b ^^ d3)) c = ! xor ((a ^^ d2) ^^ b) c := by decide

private theorem kuhnPivot_doorDir {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    {σ σ' : KuhnSimplex d (6 * spernerR I)} {k k' : Fin (d + 1)}
    (hpiv : kuhnPivot hd σ k = some (σ', k')) :
    spernerDoorDir hd I σ' k' = ! spernerDoorDir hd I σ k := by
  have hseq : facetColorSeq (simplexColors hd I σ') k' = facetColorSeq (simplexColors hd I σ) k := by
    funext i; dsimp only [facetColorSeq, simplexColors]; rw [kuhnPivot_facet_vertices hd hpiv i]
  have hori := kuhnPivot_faceOrient hd hpiv
  dsimp only [spernerDoorDir, spernerRawDoorDir]; rw [hori, hseq]; exact xor_flip_pair _ _ _

private theorem kuhnPivot_isFacetDoor {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    {σ σ' : KuhnSimplex d (6 * spernerR I)} {k k' : Fin (d + 1)}
    (hpiv : kuhnPivot hd σ k = some (σ', k')) :
    isFacetDoor (simplexColors hd I σ') k' = isFacetDoor (simplexColors hd I σ) k := by
  rw [Bool.eq_iff_iff, isFacetDoor_iff, isFacetDoor_iff]
  constructor <;> intro h c <;> obtain ⟨i, hi⟩ := h c <;> refine ⟨i, ?_⟩ <;> dsimp only [simplexColors] at hi ⊢
  · rwa [kuhnPivot_facet_vertices hd hpiv i]
  · rwa [← kuhnPivot_facet_vertices hd hpiv i]

private theorem sperner_two_doors_opp {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (σ : KuhnSimplex d (6 * spernerR I)) {k1 k2 : Fin (d + 1)} (hlt : k1 < k2)
    (hpar : invParity (facetColorSeq (simplexColors hd I σ) k1) =
      (invParity (facetColorSeq (simplexColors hd I σ) k2) ^^
        decide ((k2.val - k1.val - 1) % 2 = 1))) :
    spernerDoorDir hd I σ k1 = ! spernerDoorDir hd I σ k2 := by
  dsimp only [spernerDoorDir, spernerRawDoorDir, simplexFaceOrient]; rw [hpar]
  refine xor_three_opp _ _ _ _ _ _ ?_
  rcases Nat.mod_two_eq_zero_or_one k1.val with hm1 | hm1 <;>
    rcases Nat.mod_two_eq_zero_or_one k2.val with hm2 | hm2
  · have hdiff : (k2.val - k1.val - 1) % 2 = 1 := by omega
    simp [hm1, hm2, hdiff]
  · have hdiff : (k2.val - k1.val - 1) % 2 = 0 := by omega
    simp [hm1, hm2, hdiff]
  · have hdiff : (k2.val - k1.val - 1) % 2 = 0 := by omega
    simp [hm1, hm2, hdiff]
  · have hdiff : (k2.val - k1.val - 1) % 2 = 1 := by omega
    simp [hm1, hm2, hdiff]

/-- Encode a Kuhn simplex `σ : KuhnSimplex d (6 * R)` into `Fin ((6 * R)^d * d^d)`. -/
def spernerEncode {d R : Nat} (hd : 0 < d) (hR : 0 < R) (σ : KuhnSimplex d (6 * R)) :
    Fin ((6 * R) ^ d * d ^ d) :=
  let qb := vecFinEncode (6 * R) (by omega) σ.b; let qp := vecFinEncode d hd σ.p
  ⟨qb.val * d ^ d + qp.val, by have := qb.isLt; have := qp.isLt; have := Nat.pow_pos hd (n := d); nlinarith⟩

/-- Decode an index in `Fin ((6 * R)^d * d^d)` to `some σ` iff its permutation is valid. -/
def spernerDecodeOpt {d R : Nat} (hd : 0 < d) (hR : 0 < R)
    (idx : Fin ((6 * R) ^ d * d ^ d)) : Option (KuhnSimplex d (6 * R)) :=
  let P := d ^ d; have hP : 0 < P := Nat.pow_pos hd (n := d)
  let qb : Fin ((6 * R) ^ d) :=
    ⟨idx.val / P, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
  let qp : Fin P := ⟨idx.val % P, Nat.mod_lt _ hP⟩
  let pRaw := vecFinDecode d hd qp
  if hp : isPermFunBool pRaw = true then
    some { b := vecFinDecode (6 * R) (by omega) qb, p := pRaw, inj := (isPermFunBool_iff pRaw).mp hp }
  else none

private theorem spernerDecodeOpt_encode {d R : Nat} (hd : 0 < d) (hR : 0 < R)
    (σ : KuhnSimplex d (6 * R)) : spernerDecodeOpt hd hR (spernerEncode hd hR σ) = some σ := by
  dsimp only [spernerDecodeOpt, spernerEncode]
  let P := d ^ d; have hP : 0 < P := Nat.pow_pos hd (n := d)
  let qb := vecFinEncode (6 * R) (by omega) σ.b; let qp := vecFinEncode d hd σ.p
  have hlt : qb.val * P + qp.val < P * (6 * R) ^ d :=
    Nat.lt_of_lt_of_eq (spernerEncode hd hR σ).isLt (Nat.mul_comm _ _)
  have hq : (qb.val * P + qp.val) / P = qb.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt qp.isLt, Nat.add_zero]
  have hr : (qb.val * P + qp.val) % P = qp.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt qp.isLt]
  have hqb : (⟨(qb.val * P + qp.val) / P, Nat.div_lt_of_lt_mul hlt⟩ : Fin ((6 * R) ^ d)) = qb := Fin.ext hq
  have hqp : (⟨(qb.val * P + qp.val) % P, Nat.mod_lt _ hP⟩ : Fin P) = qp := Fin.ext hr
  have hp_eq : vecFinDecode d hd ⟨(qb.val * P + qp.val) % P, Nat.mod_lt _ hP⟩ = σ.p := by
    rw [hqp]; exact vecFinDecode_encode d hd σ.p
  have hb_eq : vecFinDecode (6 * R) (by omega)
      ⟨(qb.val * P + qp.val) / P, Nat.div_lt_of_lt_mul hlt⟩ = σ.b := by
    rw [hqb]; exact vecFinDecode_encode (6 * R) (by omega) σ.b
  split_ifs with hp
  · exact congrArg some (KuhnSimplex.ext hb_eq hp_eq)
  · exact absurd ((isPermFunBool_iff σ.p).mpr σ.inj) (by rwa [hp_eq] at hp)

private theorem spernerEncode_of_decodeOpt {d R : Nat} (hd : 0 < d) (hR : 0 < R)
    {idx : Fin ((6 * R) ^ d * d ^ d)} {σ : KuhnSimplex d (6 * R)}
    (h : spernerDecodeOpt hd hR idx = some σ) : spernerEncode hd hR σ = idx := by
  dsimp only [spernerDecodeOpt] at h; split_ifs at h
  have hσ : σ = _ := (Option.some.inj h).symm
  dsimp only [spernerEncode]; rw [hσ]; apply Fin.ext; dsimp only
  rw [vecFinEncode_decode, vecFinEncode_decode, Nat.mul_comm]
  exact Nat.div_add_mod idx.val (d ^ d)

private def vertOfSimplex {d R : Nat} (hd : 0 < d) (hR : 0 < R) (σ : KuhnSimplex d (6 * R)) :
    Fin (1 + (6 * R) ^ d * d ^ d) := ⟨1 + (spernerEncode hd hR σ).val, by omega⟩

private def simplexOfVert {d R : Nat} (hd : 0 < d) (hR : 0 < R)
    (v : Fin (1 + (6 * R) ^ d * d ^ d)) : Option (KuhnSimplex d (6 * R)) :=
  if hv : v.val = 0 then none else spernerDecodeOpt hd hR ⟨v.val - 1, by omega⟩

private theorem simplexOfVert_vertOfSimplex {d R : Nat} (hd : 0 < d) (hR : 0 < R)
    (σ : KuhnSimplex d (6 * R)) : simplexOfVert hd hR (vertOfSimplex hd hR σ) = some σ := by
  dsimp only [simplexOfVert, vertOfSimplex]
  have hnz : ¬ 1 + (spernerEncode hd hR σ).val = 0 := by omega
  rw [dite_eq_right_of_eq_false (eq_false hnz)]
  have hidx : (⟨1 + (spernerEncode hd hR σ).val - 1, by omega⟩ :
      Fin ((6 * R) ^ d * d ^ d)) = spernerEncode hd hR σ := Fin.ext (by dsimp; omega)
  rw [hidx]; exact spernerDecodeOpt_encode hd hR σ

private theorem vertOfSimplex_of_simplexOfVert {d R : Nat} (hd : 0 < d) (hR : 0 < R)
    {v : Fin (1 + (6 * R) ^ d * d ^ d)} {σ : KuhnSimplex d (6 * R)}
    (h : simplexOfVert hd hR v = some σ) : vertOfSimplex hd hR σ = v := by
  dsimp only [simplexOfVert] at h
  by_cases hv : v.val = 0
  · rw [dite_eq_left_of_eq_true (eq_true hv)] at h; cases h
  · rw [dite_eq_right_of_eq_false (eq_false hv)] at h
    apply Fin.ext; dsimp only [vertOfSimplex]; rw [spernerEncode_of_decodeOpt hd hR h]; dsimp; omega

/-- Find a `{0, ..., d - 1}`-door of `σ` with normalized direction `dir`. -/
noncomputable def spernerFindDoor {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (σ : KuhnSimplex d (6 * spernerR I)) (dir : Bool) : Option (Fin (d + 1)) :=
  (List.finRange (d + 1)).find? fun k =>
    isFacetDoor (simplexColors hd I σ) k && (spernerDoorDir hd I σ k == dir)

private theorem spernerFindDoor_eq_some_iff {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (σ : KuhnSimplex d (6 * spernerR I)) (dir : Bool) (k : Fin (d + 1)) :
    spernerFindDoor hd I σ dir = some k ↔
      isFacetDoor (simplexColors hd I σ) k = true ∧ spernerDoorDir hd I σ k = dir := by
  constructor
  · intro h; have hs := List.find?_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs
  · rintro ⟨hk_door, hk_dir⟩
    cases hf : spernerFindDoor hd I σ dir with
    | none => have hn := List.find?_eq_none.mp hf k (List.mem_finRange k); simp [hk_door, hk_dir] at hn
    | some k' =>
        have hs := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hs
        rcases sperner_doors_dichotomy (simplexColors hd I σ) hk_door with ⟨_, huniq⟩ |
          ⟨k1, k2, hlt, _, hdoors, hpar⟩
        · rw [huniq k' hs.1]
        · have hne_opp : spernerDoorDir hd I σ k1 ≠ spernerDoorDir hd I σ k2 := by
            rw [sperner_two_doors_opp hd I σ hlt hpar]; cases spernerDoorDir hd I σ k2 <;> decide
          rcases (hdoors k').mp hs.1 with rfl | rfl <;> rcases (hdoors k).mp hk_door with rfl | rfl
          · rfl
          · exact False.elim (hne_opp (hs.2.trans hk_dir.symm))
          · exact False.elim (hne_opp (hk_dir.trans hs.2.symm))
          · rfl

/-- Successor circuit of the Kuhn-Sperner `EndOfLine` instance (`spernerEoL`). -/
noncomputable def spernerSucc {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (v : Fin (1 + (6 * spernerR I) ^ d * d ^ d)) : Fin (1 + (6 * spernerR I) ^ d * d ^ d) :=
  let R := spernerR I; let hR0 : 0 < R := Nat.lt_of_lt_of_le (by omega : 0 < 2) (spernerR_ge_two I)
  if v.val = 0 then vertOfSimplex hd hR0 (startSimplex hd R (by omega))
  else match simplexOfVert hd hR0 v with
    | none => v
    | some σ => match spernerFindDoor hd I σ true with
        | none => v
        | some k => match kuhnPivot hd σ k with | none => v | some (σ', _) => vertOfSimplex hd hR0 σ'

/-- Predecessor circuit of the Kuhn-Sperner `EndOfLine` instance (`spernerEoL`). -/
noncomputable def spernerPred {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    (v : Fin (1 + (6 * spernerR I) ^ d * d ^ d)) : Fin (1 + (6 * spernerR I) ^ d * d ^ d) :=
  let R := spernerR I; let hR0 : 0 < R := Nat.lt_of_lt_of_le (by omega : 0 < 2) (spernerR_ge_two I)
  if v.val = 0 then v
  else match simplexOfVert hd hR0 v with
    | none => v
    | some σ => match spernerFindDoor hd I σ false with
        | none => v
        | some k => match kuhnPivot hd σ k with | none => ⟨0, by omega⟩ | some (σ', _) => vertOfSimplex hd hR0 σ'

private theorem kuhnPivot_door_match {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d)
    {σ σ' : KuhnSimplex d (6 * spernerR I)} {k k' : Fin (d + 1)} {dir : Bool}
    (hf : spernerFindDoor hd I σ dir = some k) (hpiv : kuhnPivot hd σ k = some (σ', k')) :
    spernerFindDoor hd I σ' (!dir) = some k' := by
  have hk := (spernerFindDoor_eq_some_iff hd I σ dir k).mp hf
  refine (spernerFindDoor_eq_some_iff hd I σ' (!dir) k').mpr ⟨?_, ?_⟩
  · rw [kuhnPivot_isFacetDoor hd I hpiv]; exact hk.1
  · rw [kuhnPivot_doorDir hd I hpiv, hk.2]

/-- Preprocessed Kuhn-Sperner `EndOfLine` instance for `ContinuousLocalOpt` (`0 < d`). -/
noncomputable def spernerEoL {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d) :
    PreprocEoLInstance (1 + (6 * spernerR I) ^ d * d ^ d) where
  pos := by omega
  succ := spernerSucc hd I
  pred := spernerPred hd I
  mutual_succ v hv := by
    let R := spernerR I; have hR0 : 0 < R := Nat.lt_of_lt_of_le (by omega : 0 < 2) (spernerR_ge_two I)
    have hR : 1 ≤ R := Nat.le_trans (by omega : 1 ≤ 2) (spernerR_ge_two I)
    have hstart := sperner_boundary_door_unique hd I
    by_cases hv0 : v.val = 0
    · have hsv : spernerSucc hd I v = vertOfSimplex hd hR0 (startSimplex hd R hR) := by
        dsimp only [spernerSucc]; exact ite_eq_left_iff.mpr fun hn => absurd hv0 hn
      have hsv_nz : (vertOfSimplex hd hR0 (startSimplex hd R hR)).val ≠ 0 := by dsimp [vertOfSimplex]; omega
      have hfd := (spernerFindDoor_eq_some_iff hd I (startSimplex hd R hR) false ⟨0, Nat.succ_pos d⟩).mpr
        ⟨hstart.1.2, spernerDoorDir_start hd I⟩
      dsimp only [spernerPred]; rw [hsv, ite_eq_right_iff.mpr fun hp => absurd hp hsv_nz,
        simplexOfVert_vertOfSimplex]; dsimp only
      rw [hfd]; dsimp only; rw [hstart.1.1]; exact Fin.ext hv0.symm
    · dsimp only [spernerSucc] at hv ⊢; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0] at hv ⊢
      cases hs : simplexOfVert hd hR0 v with
      | none => rw [hs] at hv; exact False.elim (hv rfl)
      | some σ =>
          rw [hs] at hv; dsimp only at hv ⊢
          cases hf : spernerFindDoor hd I σ true with
          | none => rw [hf] at hv; exact False.elim (hv rfl)
          | some k =>
              rw [hf] at hv; dsimp only at hv ⊢
              cases hpiv : kuhnPivot hd σ k with
              | none => rw [hpiv] at hv; exact False.elim (hv rfl)
              | some pair =>
                  rcases pair with ⟨σ', k'⟩; dsimp only at ⊢
                  have hfd' : spernerFindDoor hd I σ' false = some k' := kuhnPivot_door_match hd I hf hpiv
                  have hnz : (vertOfSimplex hd hR0 σ').val ≠ 0 := by dsimp [vertOfSimplex]; omega
                  dsimp only [spernerPred]
                  rw [ite_eq_right_iff.mpr fun hp => absurd hp hnz, simplexOfVert_vertOfSimplex]; dsimp only
                  rw [hfd']; dsimp only; rw [kuhnPivot_invol hd hpiv]; dsimp only
                  exact vertOfSimplex_of_simplexOfVert hd hR0 hs
  mutual_pred v hv := by
    let R := spernerR I; have hR0 : 0 < R := Nat.lt_of_lt_of_le (by omega : 0 < 2) (spernerR_ge_two I)
    have hR : 1 ≤ R := Nat.le_trans (by omega : 1 ≤ 2) (spernerR_ge_two I)
    by_cases hv0 : v.val = 0
    · dsimp only [spernerPred] at hv; rw [ite_eq_left_iff.mpr fun hn => absurd hv0 hn] at hv
      exact False.elim (hv rfl)
    · dsimp only [spernerPred] at hv ⊢; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0] at hv ⊢
      cases hs : simplexOfVert hd hR0 v with
      | none => rw [hs] at hv; exact False.elim (hv rfl)
      | some σ =>
          rw [hs] at hv; dsimp only at hv ⊢
          cases hf : spernerFindDoor hd I σ false with
          | none => rw [hf] at hv; exact False.elim (hv rfl)
          | some k =>
              rw [hf] at hv; dsimp only at hv ⊢
              have hk_spec := (spernerFindDoor_eq_some_iff hd I σ false k).mp hf
              cases hpiv : kuhnPivot hd σ k with
              | none =>
                  obtain ⟨rfl, _⟩ := (sperner_boundary_door_unique hd I).2 σ k hpiv hk_spec.1
                  dsimp only [spernerSucc]
                  rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]
                  exact vertOfSimplex_of_simplexOfVert hd hR0 hs
              | some pair =>
                  rcases pair with ⟨σ', k'⟩; dsimp only at ⊢
                  have hfd' : spernerFindDoor hd I σ' true = some k' := kuhnPivot_door_match hd I hf hpiv
                  have hnz : (vertOfSimplex hd hR0 σ').val ≠ 0 := by dsimp [vertOfSimplex]; omega
                  dsimp only [spernerSucc]
                  rw [ite_eq_right_iff.mpr fun hp => absurd hp hnz, simplexOfVert_vertOfSimplex]; dsimp only
                  rw [hfd']; dsimp only; rw [kuhnPivot_invol hd hpiv]; dsimp only
                  exact vertOfSimplex_of_simplexOfVert hd hR0 hs

/-- Soundness of `spernerEoL`: every solution vertex yields a `ContinuousLocalOpt` solution. -/
theorem spernerEoL_to_sol {d : Nat} (hd : 0 < d) (I : ContinuousLocalOptInstance d) :
    ∀ v : Fin (1 + (6 * spernerR I) ^ d * d ^ d),
      (spernerEoL hd I).IsSolution v → ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w := by
  intro v hv; let R := spernerR I
  have hR0 : 0 < R := Nat.lt_of_lt_of_le (by omega : 0 < 2) (spernerR_ge_two I)
  have hR : 1 ≤ R := Nat.le_trans (by omega : 1 ≤ 2) (spernerR_ge_two I)
  dsimp only [PreprocEoLInstance.IsSolution, spernerEoL] at hv
  by_cases hv0 : v.val = 0
  · rw [ite_eq_left_iff.mpr fun hn => absurd hv0 hn] at hv
    have hs_ne : spernerSucc hd I v ≠ v := by
      dsimp only [spernerSucc]; rw [ite_eq_left_iff.mpr fun hn => absurd hv0 hn]
      intro h; have h1 := congrArg Fin.val h; dsimp [vertOfSimplex] at h1; omega
    have hp_eq : spernerPred hd I v = v := by
      dsimp only [spernerPred]; exact ite_eq_left_iff.mpr fun hn => absurd hv0 hn
    exact False.elim (hv ⟨hs_ne, hp_eq⟩)
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0] at hv
    have hsucc_cases : ∃ σ, simplexOfVert hd hR0 v = some σ := by
      cases hs : simplexOfVert hd hR0 v with
      | none =>
          have h1 : spernerSucc hd I v = v := by
            dsimp only [spernerSucc]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0, hs]
          have h2 : spernerPred hd I v = v := by
            dsimp only [spernerPred]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0, hs]
          rcases hv with ⟨h, _⟩ | ⟨h, _⟩ <;> exact False.elim (h (by assumption))
      | some σ => exact ⟨σ, rfl⟩
    obtain ⟨σ, hs⟩ := hsucc_cases; have hv_eq := vertOfSimplex_of_simplexOfVert hd hR0 hs
    have hpiv_ne : ∀ {σ' : KuhnSimplex d (6 * R)} {k0 k' : Fin (d + 1)},
        kuhnPivot hd σ k0 = some (σ', k') → vertOfSimplex hd hR0 σ' ≠ v := fun hpiv heq => by
      have h1 := congrArg (simplexOfVert hd hR0) (heq.trans hv_eq.symm)
      rw [simplexOfVert_vertOfSimplex, simplexOfVert_vertOfSimplex] at h1
      exact kuhnPivot_ne hd hpiv (Option.some.inj h1)
    have hboth : ∀ (kOut kIn : Fin (d + 1)),
        spernerFindDoor hd I σ true = some kOut → spernerFindDoor hd I σ false = some kIn → False := by
      intro kOut kIn hOut hIn
      have hOut_s := (spernerFindDoor_eq_some_iff hd I σ true kOut).mp hOut
      have hs_ne : spernerSucc hd I v ≠ v := by
        dsimp only [spernerSucc]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0, hs]; dsimp only
        rw [hOut]; dsimp only
        cases hpiv : kuhnPivot hd σ kOut with
        | none =>
            have h0 := (sperner_boundary_door_unique hd I).2 σ kOut hpiv hOut_s.1
            have hst := spernerDoorDir_start hd I; rw [h0.1, h0.2] at hOut_s; rw [hst] at hOut_s; cases hOut_s.2
        | some pair => rcases pair with ⟨σ', k'⟩; exact hpiv_ne hpiv
      have hp_ne : spernerPred hd I v ≠ v := by
        dsimp only [spernerPred]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0, hs]; dsimp only
        rw [hIn]; dsimp only
        cases hpiv : kuhnPivot hd σ kIn with
        | none => intro heq; have h1 := congrArg Fin.val heq; dsimp at h1; exact hv0 h1.symm
        | some pair => rcases pair with ⟨σ', k'⟩; exact hpiv_ne hpiv
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hp_ne h; exact hs_ne h]
    have hex_door : ∃ k : Fin (d + 1), isFacetDoor (simplexColors hd I σ) k = true := by
      rcases hv with ⟨hne, _⟩ | ⟨hne, _⟩
      · cases hf : spernerFindDoor hd I σ true with
        | none =>
            have : spernerSucc hd I v = v := by
              dsimp only [spernerSucc]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0, hs]; dsimp only
              rw [hf]
            exact False.elim (hne this)
        | some k => exact ⟨k, ((spernerFindDoor_eq_some_iff hd I σ true k).mp hf).1⟩
      · cases hf : spernerFindDoor hd I σ false with
        | none =>
            have : spernerPred hd I v = v := by
              dsimp only [spernerPred]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv0, hs]; dsimp only
              rw [hf]
            exact False.elim (hne this)
        | some k => exact ⟨k, ((spernerFindDoor_eq_some_iff hd I σ false k).mp hf).1⟩
    obtain ⟨k, hk_door⟩ := hex_door
    have hpan : IsPanchromaticColoring (simplexColors hd I σ) := by
      rcases sperner_doors_dichotomy (simplexColors hd I σ) hk_door with ⟨hp, _⟩ |
        ⟨k1, k2, hlt, _, hdoors, hpar⟩
      · exact hp
      · exfalso; have h1_door := (hdoors k1).mpr (Or.inl rfl); have h2_door := (hdoors k2).mpr (Or.inr rfl)
        have hopp := sperner_two_doors_opp hd I σ hlt hpar
        cases hd2 : spernerDoorDir hd I σ k2 with
        | true =>
            have hd1 : spernerDoorDir hd I σ k1 = false := by rw [hopp, hd2]; rfl
            exact hboth k2 k1 ((spernerFindDoor_eq_some_iff hd I σ true k2).mpr ⟨h2_door, hd2⟩)
              ((spernerFindDoor_eq_some_iff hd I σ false k1).mpr ⟨h1_door, hd1⟩)
        | false =>
            have hd1 : spernerDoorDir hd I σ k1 = true := by rw [hopp, hd2]; rfl
            exact hboth k1 k2 ((spernerFindDoor_eq_some_iff hd I σ true k1).mpr ⟨h1_door, hd1⟩)
              ((spernerFindDoor_eq_some_iff hd I σ false k2).mpr ⟨h2_door, hd2⟩)
    exact sperner_panchromatic_to_sol hd I (simplexVertex hd σ) (simplexVertex_step hd σ) hpan

/-- Instance size of the `PreprocEoLInstance` reducing from `ContinuousLocalOptInstance d`. -/
noncomputable def continuousLocalOptToEoLSize {d : Nat} (I : ContinuousLocalOptInstance d) : Nat :=
  match d with | 0 => 1 | d' + 1 => 1 + (6 * spernerR I) ^ (d' + 1) * (d' + 1) ^ (d' + 1)

/-- Reduction `ContinuousLocalOpt ≤ EndOfLine` placing `ContinuousLocalOpt` in `PPAD`. -/
noncomputable def continuousLocalOptToEoL {d : Nat} (I : ContinuousLocalOptInstance d) :
    PreprocEoLInstance (continuousLocalOptToEoLSize I) :=
  match d, I with | 0, _ => trivialEoLInstance | d' + 1, I' => spernerEoL (Nat.succ_pos d') I'

/-- Soundness of `ContinuousLocalOpt ≤ EndOfLine`: every solution of `continuousLocalOptToEoL I`
recovers a solution of `I` (`ContinuousLocalOpt ∈ PPAD`). -/
theorem continuousLocalOpt_to_eol {d : Nat} (I : ContinuousLocalOptInstance d) :
    ∀ v : Fin (continuousLocalOptToEoLSize I),
      (continuousLocalOptToEoL I).IsSolution v →
        ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w := by
  cases d with
  | zero =>
      intro _ _
      exact ⟨Sum.inl (fun _ => 0), fun x => Fin.elim0 x, Or.inr (by
        have heq : I.g (fun _ => 0) = (fun _ => 0) := funext fun x => Fin.elim0 x
        rw [heq]; linarith [I.eps_pos])⟩
  | succ d' => exact spernerEoL_to_sol (Nat.succ_pos d') I

end PNP.ProjectedGDAndContinuousLocalOptCore

