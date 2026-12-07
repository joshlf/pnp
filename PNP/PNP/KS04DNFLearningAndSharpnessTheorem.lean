/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS04DNFPtFDegreeNOneThirdCore
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Distribution-Free PAC Learning of PTFs and DNFs, and Minsky–Papert Sharpness

This module completes the formalization of Adam R. Klivans and Rocco A. Servedio,
*"Learning DNF in time `2^{Õ(n^{1/3})}`"*, *Journal of Computer and System Sciences*
**68**(2):303–318, 2004 (`doi:10.1016/j.jcss.2003.07.007`), by turning the structural
`O(n^{1/3} log s)` PTF-degree theorem into a learning theorem and by proving that the degree
bound is tight up to logarithmic factors.

## Main Theorem 1: PAC learning of degree-`d` PTFs (Sections 1–4)

* **Feature space.** `features n d` is the set of monomial indices `S ⊆ [n]` with `|S| ≤ d`;
  its size is `N_d = ∑_{j ≤ d} C(n, j) ≤ (n + 1)^d` (`numFeatures_eq`, `numFeatures_le`). A
  degree-`d` PTF is a halfspace `w · Φ_d(x) > 0` over the monomial feature map
  `Φ_d(x) = (∏_{i ∈ S} x_i)_S`.
* **VC dimension.** `ptfFamily_vcDim_le`: the family of positive sets of degree-`d` PTFs has VC
  dimension at most `N_d` (any `N_d + 1` feature vectors are linearly dependent). Mathlib's
  Sauer–Shelah lemma then bounds the number of degree-`d` PTFs on the cube by
  `∑_{k ≤ N_d} C(2^n, k) ≤ (2^n + 1)^{N_d}` (`card_ptfClass_le`).
* **Linear programming.** `lp_feasible_of_ptf`: if the target is a degree-`d` PTF, the linear
  feasibility system `sgn(y_j) · w · Φ_d(x_j) ≥ 1` in the `N_d` unknowns `w` is feasible on every
  labelled sample; `lpHyp_isPTF`: the hypothesis read off from any `w` is itself a degree-`d` PTF,
  and it is consistent with the sample whenever `w` is feasible.
* **PAC bound.** `ptf_pac_occam` and `ptf_pac_sample_complexity`: for every distribution `D` on
  the cube, if `m ≥ (N_d (n + 1) + ln(1/δ)) / ε` then with probability at least `1 - δ` over `m`
  independent samples, every degree-`d` PTF consistent with the sample has error at most `ε`.
  `lp_learner_pac` applies this to the LP learner.

*Modelling note.* Probabilities are finite sums over the cube `{0,1}^n` and over sample tuples
`Fin m → {0,1}^n` weighted by the product distribution; the LP is modelled as a feasibility
condition (any feasible point may be returned), not as a concrete solver with a running-time
bound. The sample bound is the finite-class (Occam) bound for the class of degree-`d` PTFs on
the cube, whose logarithmic size `N_d (n + 1)` comes from the VC-dimension bound via
Sauer–Shelah; it is polynomial in `N_d`, `1/ε`, and `log(1/δ)`.

## Main Theorem 2: Learning DNF (Section 5)

`ks04_dnf_pac_learning`: instantiating Theorem 1 with `d = 8a(⌊log₂ s⌋ + 1)` (`n ≤ a³`), the LP
learner PAC-learns `s`-term DNFs from `m ≥ (N_d (n + 1) + ln(1/δ))/ε` samples, where
`N_d ≤ (n + 1)^d = 2^{O(n^{1/3} log s log n)}` (`ks04_dnf_feature_dimension_le`).

## Main Theorem 3: Minsky–Papert sharpness (Section 6)

`mpDNF m` is the `m`-term DNF `OR_m ∘ AND_{4m²}` on `N = 4m³` variables. Through the published
Minsky–Papert lower bound `minskyPapert_thresholdDeg_lb` it needs PTF degree at least
`m = (N/4)^{1/3}` (`mp_dnf_ptf_degree_lb`), while the Klivans–Servedio theorem gives degree at
most `16 m (⌊log₂ m⌋ + 1)` (`mp_dnf_ptf_degree_ub`): the `O(n^{1/3} log s)` bound is tight up
to the logarithmic factor (`ks04_sharpness`).
-/

set_option autoImplicit false

namespace PNP.KS04DNFLearningAndSharpnessTheorem

open scoped BigOperators
open PNP.SherstovApproxDegreeDualCore
open PNP.KS04ChebyshevAndDecisionListPTFCore
open PNP.KS04DNFPtFDegreeNOneThirdCore

/-! ## Section 1: The Monomial Feature Space -/

/-- Monomial indices of degree at most `d`: the sets `S ⊆ Fin n` with `|S| ≤ d`. -/
def features (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => S.card ≤ d

/-- The feature dimension `N_d = |features n d|`. -/
def numFeatures (n d : ℕ) : ℕ := (features n d).card

/-- `N_d = ∑_{j ≤ d} C(n, j)`. -/
theorem numFeatures_eq (n d : ℕ) : numFeatures n d = ∑ j ∈ Finset.range (d + 1), n.choose j := by
  have h : features n d =
      (Finset.range (d + 1)).biUnion fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext S
    simp [features, Finset.mem_powersetCard]
  rw [numFeatures, h, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    exact Finset.disjoint_left.2 fun S hi hj =>
      hij ((Finset.mem_powersetCard.1 hi).2.symm.trans (Finset.mem_powersetCard.1 hj).2)

/-- `N_d ≤ (n + 1)^d`. -/
theorem numFeatures_le (n d : ℕ) : numFeatures n d ≤ (n + 1) ^ d := by
  rw [numFeatures_eq, add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h1 : 1 ≤ d.choose j := Nat.choose_pos hjd
  calc n.choose j ≤ n ^ j := Nat.choose_le_pow n j
    _ = n ^ j * 1 ^ (d - j) * 1 := by simp
    _ ≤ n ^ j * 1 ^ (d - j) * d.choose j := Nat.mul_le_mul_left _ h1

/-- The linear form `w · Φ_d(x) = ∑_{S ∈ features n d} w_S ∏_{i ∈ S} x_i`. Only the `N_d` values
of `w` on `features n d` matter. -/
def linForm (n d : ℕ) (w : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ features n d, w S * mlMonomial S x

/-- Every linear form over the degree-`d` features has degree `d`. -/
theorem linForm_mem (n d : ℕ) (w : Finset (Fin n) → ℝ) :
    (fun x => linForm n d w x) ∈ polySubmodule n d := by
  rw [mem_polySubmodule_iff_mlSum]
  exact ⟨w, fun x => rfl⟩

/-- Every degree-`d` function is a linear form over the degree-`d` features. -/
theorem exists_linForm_of_mem {n d : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d) :
    ∃ w : Finset (Fin n) → ℝ, ∀ x, p x = linForm n d w x := by
  obtain ⟨c, hc⟩ := (mem_polySubmodule_iff_mlSum p).1 hp
  exact ⟨c, hc⟩

/-! ## Section 2: VC Dimension and Sauer–Shelah -/

open Classical in
/-- The class of Boolean functions on the cube that have a degree-`d` PTF. -/
noncomputable def ptfClass (n d : ℕ) : Finset ((Fin n → Bool) → Bool) :=
  Finset.univ.filter fun g => IsPTF g d

open Classical in
/-- The positive set of a Boolean function. -/
noncomputable def posSet {n : ℕ} (g : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => g x = true

open Classical in
/-- The set family of positive sets of degree-`d` PTFs. -/
noncomputable def ptfFamily (n d : ℕ) : Finset (Finset (Fin n → Bool)) :=
  (ptfClass n d).image posSet

/-- A Boolean function is determined by its positive set. -/
theorem posSet_injective {n : ℕ} : Function.Injective (posSet (n := n)) := by
  intro g h hgh
  funext x
  have := congrArg (fun A => x ∈ A) hgh
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
  cases hg : g x <;> cases hh : h x <;> simp_all

/-- **Linear dependence of many feature vectors.** If `X` has more than `N_d` points, some
nonzero weighting `g` of `X` annihilates every degree-`d` function: `∑_{x ∈ X} g_x p(x) = 0`. -/
theorem exists_annihilator {n d : ℕ} (X : Finset (Fin n → Bool)) (hX : numFeatures n d < X.card) :
    ∃ g : X → ℝ, (∃ x, g x ≠ 0) ∧
      ∀ p ∈ polySubmodule n d, ∑ x : X, g x * p x = 0 := by
  let v : X → (features n d → ℝ) := fun x S => mlMonomial S.1 x.1
  have hnot : ¬ LinearIndependent ℝ v := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h1
    exact absurd h1 (not_le.2 hX)
  obtain ⟨g, hg, hne⟩ := Fintype.not_linearIndependent_iff.1 hnot
  refine ⟨g, hne, fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := exists_linForm_of_mem hp
  have hcoord : ∀ S : features n d, ∑ x : X, g x * mlMonomial S.1 x.1 = 0 := by
    intro S
    have := congrFun hg S
    simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  calc ∑ x : X, g x * p x = ∑ x : X, g x * ∑ S ∈ features n d, w S * mlMonomial S x.1 := by
        simp only [hw, linForm]
    _ = ∑ S ∈ features n d, w S * ∑ x : X, g x * mlMonomial S x.1 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ S : features n d, w S.1 * ∑ x : X, g x * mlMonomial S.1 x.1 :=
        (Finset.sum_coe_sort (features n d) _).symm
    _ = 0 := Finset.sum_eq_zero fun S _ => by rw [hcoord S, mul_zero]

/-- **VC bound.** Every set shattered by degree-`d` PTFs has at most `N_d` points. -/
theorem ptfFamily_shatters_card_le {n d : ℕ} {X : Finset (Fin n → Bool)}
    (hX : (ptfFamily n d).Shatters X) : X.card ≤ numFeatures n d := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨g, ⟨x₀, hx₀⟩, hann⟩ := exists_annihilator X hlt
  let Y : Finset (Fin n → Bool) := X.filter fun x => ∃ h : x ∈ X, 0 < g ⟨x, h⟩
  obtain ⟨u, hu, hXu⟩ := hX (Finset.filter_subset _ X : Y ⊆ X)
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨p, hp, hs⟩ := (Finset.mem_filter.1 hh).2
  have hmemY : ∀ y, y ∈ X ∩ posSet h ↔ (y ∈ X ∧ ∃ hy : y ∈ X, 0 < g ⟨y, hy⟩) :=
    fun y => by rw [hXu, Finset.mem_filter]
  have hiff : ∀ x : X, h x.1 = true ↔ 0 < g x := by
    intro x
    have hx := hmemY x.1
    simp only [Finset.mem_inter, posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    constructor
    · intro hhx
      obtain ⟨_, _, hg⟩ := hx.1 ⟨x.2, hhx⟩
      exact hg
    · intro hg
      exact (hx.2 ⟨x.2, x.2, hg⟩).2
  have hprod : ∀ x : X, g x ≠ 0 → 0 < g x * p x.1 := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hf : h x.1 = false := by
        cases hh : h x.1
        · rfl
        · exact absurd ((hiff x).1 hh) (not_lt.2 hneg.le)
      exact mul_pos_of_neg_of_neg hneg ((hs x.1).2 hf)
    · exact mul_pos hpos ((hs x.1).1 ((hiff x).2 hpos))
  have hterm : ∀ x : X, 0 ≤ g x * p x.1 := by
    intro x
    by_cases hx : g x = 0
    · rw [hx, zero_mul]
    · exact (hprod x hx).le
  have hstrict : 0 < g x₀ * p x₀.1 := hprod x₀ hx₀
  have hsum : 0 < ∑ x : X, g x * p x.1 :=
    Finset.sum_pos' (fun x _ => hterm x) ⟨x₀, Finset.mem_univ _, hstrict⟩
  rw [hann p hp] at hsum
  exact lt_irrefl 0 hsum

/-- **`VC(PTF_d) ≤ N_d` (`ptfFamily_vcDim_le`).** -/
theorem ptfFamily_vcDim_le (n d : ℕ) : (ptfFamily n d).vcDim ≤ numFeatures n d :=
  Finset.sup_le fun _ hs => ptfFamily_shatters_card_le (Finset.mem_shatterer.1 hs)

/-- The VC dimension of the degree-`d` PTF family, packaged as a definition. -/
noncomputable def ptfVCDim (n d : ℕ) : ℕ := (ptfFamily n d).vcDim

/-- `ptfVCDim n d ≤ N_d`. -/
theorem ptfVCDim_le (n d : ℕ) : ptfVCDim n d ≤ numFeatures n d := ptfFamily_vcDim_le n d

/-- `∑_{k ≤ N} C(M, k) ≤ (M + 1)^N`. -/
theorem sum_choose_le_pow (M N : ℕ) : ∑ k ∈ Finset.Iic N, M.choose k ≤ (M + 1) ^ N := by
  have hI : Finset.Iic N = Finset.range (N + 1) := by
    ext k; simp
  rw [hI, add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjd : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  calc M.choose j ≤ M ^ j := Nat.choose_le_pow M j
    _ = M ^ j * 1 ^ (N - j) * 1 := by simp
    _ ≤ M ^ j * 1 ^ (N - j) * N.choose j := Nat.mul_le_mul_left _ (Nat.choose_pos hjd)

/-- **Counting PTFs via Sauer–Shelah (`card_ptfClass_le`).** There are at most
`(2^n + 1)^{N_d}` degree-`d` PTFs on the `n`-cube. -/
theorem card_ptfClass_le (n d : ℕ) : (ptfClass n d).card ≤ (2 ^ n + 1) ^ numFeatures n d := by
  classical
  have h1 : (ptfClass n d).card = (ptfFamily n d).card := by
    rw [ptfFamily, Finset.card_image_of_injective _ posSet_injective]
  have h2 := Finset.card_le_card_shatterer (ptfFamily n d)
  have h3 := Finset.card_shatterer_le_sum_vcDim (𝒜 := ptfFamily n d)
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [hcard] at h3
  have h4 : ∑ k ∈ Finset.Iic (ptfFamily n d).vcDim, (2 ^ n).choose k ≤
      ∑ k ∈ Finset.Iic (numFeatures n d), (2 ^ n).choose k :=
    Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 (ptfFamily_vcDim_le n d))
  rw [h1]
  exact h2.trans (h3.trans (h4.trans (sum_choose_le_pow _ _)))

/-! ## Section 3: Distributions, Samples, and the Occam Bound -/

/-- A probability distribution on the cube `{0,1}^n`. -/
structure CubeDist (n : ℕ) where
  -- Probability mass function.
  P : (Fin n → Bool) → ℝ
  -- Masses are nonnegative.
  nonneg : ∀ x, 0 ≤ P x
  -- Masses sum to one.
  sum_one : ∑ x, P x = 1

/-- The error `Pr_{x ∼ D}[h(x) ≠ c(x)]` of hypothesis `h` against target `c`. -/
def err {n : ℕ} (D : CubeDist n) (h c : (Fin n → Bool) → Bool) : ℝ :=
  ∑ x, if h x = c x then 0 else D.P x

/-- The probability of an event over `m` independent samples from `D`:
`∑_S (∏_j D(S_j)) [E(S)]`. -/
noncomputable def sampleProb {n : ℕ} (D : CubeDist n) (m : ℕ)
    (E : (Fin m → Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ∑ S : Fin m → Fin n → Bool, (∏ j, D.P (S j)) * if E S then 1 else 0

/-- `h` agrees with `c` on every sample point. -/
def Consistent {n m : ℕ} (h c : (Fin n → Bool) → Bool) (S : Fin m → Fin n → Bool) : Prop :=
  ∀ j, h (S j) = c (S j)

/-- Errors lie in `[0, 1]`. -/
theorem err_nonneg {n : ℕ} (D : CubeDist n) (h c : (Fin n → Bool) → Bool) : 0 ≤ err D h c :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> [exact le_rfl; exact D.nonneg x]

/-- The agreement probability is `1 - err`. -/
theorem sum_agree_eq {n : ℕ} (D : CubeDist n) (h c : (Fin n → Bool) → Bool) :
    ∑ x, (if h x = c x then D.P x else 0) = 1 - err D h c := by
  rw [← D.sum_one, err, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- Errors are at most `1`. -/
theorem err_le_one {n : ℕ} (D : CubeDist n) (h c : (Fin n → Bool) → Bool) : err D h c ≤ 1 := by
  have := sum_agree_eq D h c
  have h0 : 0 ≤ ∑ x, (if h x = c x then D.P x else 0) :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact D.nonneg x; exact le_rfl]
  linarith

/-- Sample probabilities are nonnegative. -/
theorem sampleProb_nonneg {n : ℕ} (D : CubeDist n) (m : ℕ) (E : (Fin m → Fin n → Bool) → Prop) :
    0 ≤ sampleProb D m E := by
  classical
  unfold sampleProb
  refine Finset.sum_nonneg fun S _ => mul_nonneg (Finset.prod_nonneg fun j _ => D.nonneg _) ?_
  split_ifs <;> norm_num

/-- Sample probability is monotone in the event. -/
theorem sampleProb_mono {n : ℕ} (D : CubeDist n) (m : ℕ) {E F : (Fin m → Fin n → Bool) → Prop}
    (hEF : ∀ S, E S → F S) : sampleProb D m E ≤ sampleProb D m F := by
  classical
  unfold sampleProb
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun j _ => D.nonneg _)
  by_cases hE : E S
  · simp [hE, hEF S hE]
  · simp only [hE, ↓reduceIte]; split_ifs <;> norm_num

/-- **Consistency probability.** A fixed hypothesis is consistent with `m` independent samples
with probability exactly `(1 - err)^m`. -/
theorem sampleProb_consistent {n m : ℕ} (D : CubeDist n) (h c : (Fin n → Bool) → Bool) :
    sampleProb D m (Consistent h c) = (1 - err D h c) ^ m := by
  classical
  unfold sampleProb Consistent
  rw [← sum_agree_eq, ← Finset.card_fin m, ← Finset.prod_const, Finset.card_fin]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hall : ∀ j : Fin m, h (S j) = c (S j)
  · simp only [hall, implies_true, ↓reduceIte, mul_one]
  · simp only [hall, ↓reduceIte, mul_zero]
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm

/-- **Occam bound for degree-`d` PTFs (`ptf_pac_occam`).** If `|PTF_d| · e^{-εm} ≤ δ`, then with
probability at least `1 - δ` over `m` samples from any `D`, no degree-`d` PTF with error greater
than `ε` is consistent with the sample. -/
theorem ptf_pac_occam {n d m : ℕ} (D : CubeDist n) (c : (Fin n → Bool) → Bool) {ε δ : ℝ}
    (hm : ((ptfClass n d).card : ℝ) * Real.exp (-(ε * m)) ≤ δ) :
    sampleProb D m (fun S => ∃ h ∈ ptfClass n d, Consistent h c S ∧ ε < err D h c) ≤ δ := by
  classical
  set B := (ptfClass n d).filter fun h => ε < err D h c with hB
  have hind : ∀ S : Fin m → Fin n → Bool,
      (if (∃ h ∈ ptfClass n d, Consistent h c S ∧ ε < err D h c) then (1 : ℝ) else 0) ≤
        ∑ h ∈ B, if Consistent h c S then 1 else 0 := by
    intro S
    split_ifs with hE
    · obtain ⟨h, hh, hcons, herr⟩ := hE
      have hmem : h ∈ B := Finset.mem_filter.2 ⟨hh, herr⟩
      calc (1 : ℝ) = if Consistent h c S then 1 else 0 := by simp [hcons]
        _ ≤ ∑ h ∈ B, if Consistent h c S then 1 else 0 :=
          Finset.single_le_sum (f := fun h => if Consistent h c S then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hmem
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hstep : sampleProb D m (fun S => ∃ h ∈ ptfClass n d, Consistent h c S ∧ ε < err D h c) ≤
      ∑ h ∈ B, sampleProb D m (Consistent h c) := by
    unfold sampleProb
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => D.nonneg _)
    convert hind S
  have hterm : ∀ h ∈ B, sampleProb D m (Consistent h c) ≤ Real.exp (-(ε * m)) := by
    intro h hh
    have herr : ε < err D h c := (Finset.mem_filter.1 hh).2
    rw [sampleProb_consistent]
    have h1 : 0 ≤ 1 - err D h c := by linarith [err_le_one D h c]
    have h2 : 1 - err D h c ≤ Real.exp (-ε) := by
      have := Real.add_one_le_exp (-err D h c)
      have := Real.exp_le_exp.2 (show -err D h c ≤ -ε by linarith)
      linarith
    calc (1 - err D h c) ^ m ≤ Real.exp (-ε) ^ m := pow_le_pow_left₀ h1 h2 m
      _ = Real.exp (-(ε * m)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hBcard : (B.card : ℝ) ≤ (ptfClass n d).card := by
    exact_mod_cast Finset.card_filter_le _ _
  calc _ ≤ ∑ h ∈ B, sampleProb D m (Consistent h c) := hstep
    _ ≤ ∑ _h ∈ B, Real.exp (-(ε * m)) := Finset.sum_le_sum hterm
    _ = B.card * Real.exp (-(ε * m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ptfClass n d).card * Real.exp (-(ε * m)) :=
        mul_le_mul_of_nonneg_right hBcard (Real.exp_pos _).le
    _ ≤ δ := hm

/-- `(2^n + 1)^N ≤ e^{N (n + 1)}`. -/
theorem two_pow_add_one_pow_le_exp (n N : ℕ) :
    ((2 ^ n + 1) ^ N : ℕ) ≤ Real.exp (N * (n + 1)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h1 : ((2 ^ n + 1 : ℕ) : ℝ) ≤ Real.exp (n + 1) := by
    have hle : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    calc ((2 ^ n + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (2 : ℝ) ^ (n + 1) := by push_cast; ring
      _ ≤ Real.exp 1 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp (n + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc (((2 ^ n + 1) ^ N : ℕ) : ℝ) = ((2 ^ n + 1 : ℕ) : ℝ) ^ N := by push_cast; ring
    _ ≤ Real.exp (n + 1) ^ N := pow_le_pow_left₀ (by positivity) h1 N
    _ = Real.exp (N * (n + 1)) := by rw [← Real.exp_nat_mul]

/-- **PAC sample complexity for degree-`d` PTFs (`ptf_pac_sample_complexity`).** If
`m ≥ (N_d (n + 1) + ln(1/δ)) / ε`, then for every distribution `D`, with probability at least
`1 - δ` every degree-`d` PTF consistent with `m` samples has error at most `ε`. -/
theorem ptf_pac_sample_complexity {n d m : ℕ} (D : CubeDist n) (c : (Fin n → Bool) → Bool)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : ((numFeatures n d : ℝ) * (n + 1) + Real.log (1 / δ)) / ε ≤ m) :
    sampleProb D m (fun S => ∃ h ∈ ptfClass n d, Consistent h c S ∧ ε < err D h c) ≤ δ := by
  refine ptf_pac_occam D c ?_
  have hm' : (numFeatures n d : ℝ) * (n + 1) + Real.log (1 / δ) ≤ ε * m := by
    have := (div_le_iff₀ hε).1 hm
    linarith
  have hcard : ((ptfClass n d).card : ℝ) ≤ Real.exp (numFeatures n d * (n + 1)) := by
    have h1 : ((ptfClass n d).card : ℝ) ≤ (((2 ^ n + 1) ^ numFeatures n d : ℕ) : ℝ) := by
      exact_mod_cast card_ptfClass_le n d
    exact h1.trans (two_pow_add_one_pow_le_exp n _)
  calc ((ptfClass n d).card : ℝ) * Real.exp (-(ε * m))
      ≤ Real.exp (numFeatures n d * (n + 1)) * Real.exp (-(ε * m)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (numFeatures n d * (n + 1) - ε * m) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.log δ) := by
        apply Real.exp_le_exp.2
        rw [one_div, Real.log_inv] at hm'
        linarith
    _ = δ := Real.exp_log hδ

/-! ## Section 4: The Linear-Programming Learner -/

/-- The LP feasibility system for a labelled sample: `sgn(y_j) · (w · Φ_d(x_j)) ≥ 1` for every
`j`, a system of `m` linear inequalities in the `N_d` unknowns `(w_S)_{S ∈ features n d}`. -/
def LPFeasible {n m : ℕ} (d : ℕ) (S : Fin m → Fin n → Bool) (y : Fin m → Bool)
    (w : Finset (Fin n) → ℝ) : Prop :=
  ∀ j, 1 ≤ sgnR (y j) * linForm n d w (S j)

/-- **LP feasibility under realizability (`lp_feasible_of_ptf`).** If the target `c` has a
degree-`d` PTF, then for every sample the LP system with labels `c(S_j)` is feasible. -/
theorem lp_feasible_of_ptf {n m d : ℕ} {c : (Fin n → Bool) → Bool} (hc : IsPTF c d)
    (S : Fin m → Fin n → Bool) : ∃ w, LPFeasible d S (fun j => c (S j)) w := by
  obtain ⟨p, hp, hs⟩ := hc
  obtain ⟨w, hw⟩ := exists_linForm_of_mem hp
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n → Bool))
    (fun x => |p x|) Finset.univ_nonempty
  have hμ : 0 < |p x₀| := abs_pos.2 (hs.ne_zero x₀)
  refine ⟨fun T => w T / |p x₀|, fun j => ?_⟩
  have hlin : linForm n d (fun T => w T / |p x₀|) (S j) = p (S j) / |p x₀| := by
    rw [hw (S j), linForm, linForm, Finset.sum_div]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [hlin]
  have hmin := hx₀ (S j) (Finset.mem_univ _)
  cases hcj : c (S j)
  · have hneg := (hs (S j)).2 hcj
    rw [abs_of_neg hneg] at hmin
    simp only [sgnR, hcj, Bool.false_eq_true, ↓reduceIte]
    rw [neg_one_mul, ← neg_div, le_div_iff₀ hμ]
    linarith
  · have hpos := (hs (S j)).1 hcj
    rw [abs_of_pos hpos] at hmin
    simp only [sgnR, hcj, ↓reduceIte, one_mul]
    rw [le_div_iff₀ hμ]
    linarith

/-- The hypothesis read off from LP weights: `x ↦ [w · Φ_d(x) > 0]`. -/
noncomputable def lpHyp (n d : ℕ) (w : Finset (Fin n) → ℝ) (x : Fin n → Bool) : Bool :=
  decide (0 < linForm n d w x)

/-- **LP hypotheses are degree-`d` PTFs (`lpHyp_isPTF`).** Shifting `w · Φ_d` down by half of
its least positive value makes it sign-represent `lpHyp`. -/
theorem lpHyp_isPTF (n d : ℕ) (w : Finset (Fin n) → ℝ) : IsPTF (lpHyp n d w) d := by
  classical
  set L := fun x => linForm n d w x with hL
  set Pos := (Finset.univ : Finset (Fin n → Bool)).filter fun x => 0 < L x with hPos
  have hLmem : L ∈ polySubmodule n d := linForm_mem n d w
  by_cases hne : Pos.Nonempty
  · obtain ⟨x₀, hx₀P, hx₀⟩ := Finset.exists_min_image Pos L hne
    have hx₀pos : 0 < L x₀ := (Finset.mem_filter.1 hx₀P).2
    refine ⟨fun x => L x - L x₀ / 2, sub_mem' hLmem (const_mem n d _), fun x => ⟨fun hx => ?_,
      fun hx => ?_⟩⟩
    · have hLx : 0 < L x := by simpa [lpHyp] using hx
      have := hx₀ x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLx⟩)
      show 0 < L x - L x₀ / 2
      linarith
    · have hLx : L x ≤ 0 := by simpa [lpHyp] using hx
      show L x - L x₀ / 2 < 0
      linarith
  · refine ⟨fun x => L x - 1, sub_mem' hLmem (const_mem n d _), fun x => ⟨fun hx => ?_,
      fun hx => ?_⟩⟩
    · have hLx : 0 < L x := by simpa [lpHyp] using hx
      exact absurd ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hLx⟩⟩ hne
    · have hLx : L x ≤ 0 := by simpa [lpHyp] using hx
      show L x - 1 < 0
      linarith

/-- LP hypotheses belong to the class `ptfClass n d`. -/
theorem lpHyp_mem_ptfClass (n d : ℕ) (w : Finset (Fin n) → ℝ) : lpHyp n d w ∈ ptfClass n d := by
  classical
  simp only [ptfClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact lpHyp_isPTF n d w

/-- A feasible LP solution yields a hypothesis consistent with the sample. -/
theorem lpHyp_consistent {n m d : ℕ} {S : Fin m → Fin n → Bool} {c : (Fin n → Bool) → Bool}
    {w : Finset (Fin n) → ℝ} (hw : LPFeasible d S (fun j => c (S j)) w) :
    Consistent (lpHyp n d w) c S := by
  intro j
  have h := hw j
  cases hcj : c (S j)
  · simp only [hcj, sgnR, Bool.false_eq_true, ↓reduceIte] at h
    simp only [lpHyp, decide_eq_false_iff_not, not_lt]
    linarith
  · simp only [hcj, sgnR, ↓reduceIte, one_mul] at h
    simp only [lpHyp, decide_eq_true_eq]
    linarith

/-- **Main Theorem 1: distribution-free PAC learning of degree-`d` PTFs by LP
(`lp_learner_pac`).** Let the target `c` have a degree-`d` PTF. Then the LP is feasible on every
sample, and for any rule `A` returning a feasible solution, any distribution `D`, and any
`m ≥ (N_d (n + 1) + ln(1/δ))/ε`, the hypothesis `lpHyp (A S)` has error at most `ε` with
probability at least `1 - δ` over the sample `S`. -/
theorem lp_learner_pac {n d m : ℕ} {c : (Fin n → Bool) → Bool} (hc : IsPTF c d)
    (D : CubeDist n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : ((numFeatures n d : ℝ) * (n + 1) + Real.log (1 / δ)) / ε ≤ m) :
    (∃ A : (Fin m → Fin n → Bool) → Finset (Fin n) → ℝ,
        ∀ S, LPFeasible d S (fun j => c (S j)) (A S)) ∧
      ∀ A : (Fin m → Fin n → Bool) → Finset (Fin n) → ℝ,
        (∀ S, LPFeasible d S (fun j => c (S j)) (A S)) →
          sampleProb D m (fun S => ε < err D (lpHyp n d (A S)) c) ≤ δ := by
  refine ⟨⟨fun S => Classical.choose (lp_feasible_of_ptf hc S),
    fun S => Classical.choose_spec (lp_feasible_of_ptf hc S)⟩, fun A hA => ?_⟩
  refine (sampleProb_mono D m fun S hS => ?_).trans (ptf_pac_sample_complexity D c hε hδ hm)
  exact ⟨lpHyp n d (A S), lpHyp_mem_ptfClass n d _, lpHyp_consistent (hA S), hS⟩

/-! ## Section 5: Main Theorem 2 — Learning DNF in Time `2^{Õ(n^{1/3})}` -/

/-- **Feature dimension for DNF learning (`ks04_dnf_feature_dimension_le`).** With
`d = 8a(⌊log₂ s⌋ + 1)`, `N_d ≤ (n + 1)^d = 2^{O(n^{1/3} log s log n)}`. -/
theorem ks04_dnf_feature_dimension_le (n s a : ℕ) :
    numFeatures n (8 * a * (Nat.log 2 s + 1)) ≤ (n + 1) ^ (8 * a * (Nat.log 2 s + 1)) :=
  numFeatures_le n _

/-- **Main Theorem 2: Klivans–Servedio DNF learning (`ks04_dnf_pac_learning`).** Let `f` be a
DNF over `n ≤ a³` variables (`a ≥ 1`) with at most `s` terms and `d = 8a(⌊log₂ s⌋ + 1)`. For
every distribution `D` and `m ≥ (N_d (n + 1) + ln(1/δ))/ε`, the LP learner over the `N_d`
degree-`d` monomial features is feasible on every sample and returns a hypothesis of error at
most `ε` with probability at least `1 - δ`. -/
theorem ks04_dnf_pac_learning {n s a m : ℕ} (ha : 1 ≤ a) (hna : n ≤ a ^ 3) (f : DNF n)
    (hs : f.length ≤ s) (D : CubeDist n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : ((numFeatures n (8 * a * (Nat.log 2 s + 1)) : ℝ) * (n + 1) + Real.log (1 / δ)) / ε ≤
      m) :
    (∃ A : (Fin m → Fin n → Bool) → Finset (Fin n) → ℝ,
        ∀ S, LPFeasible (8 * a * (Nat.log 2 s + 1)) S (fun j => f.eval (S j)) (A S)) ∧
      ∀ A : (Fin m → Fin n → Bool) → Finset (Fin n) → ℝ,
        (∀ S, LPFeasible (8 * a * (Nat.log 2 s + 1)) S (fun j => f.eval (S j)) (A S)) →
          sampleProb D m
            (fun S => ε < err D (lpHyp n (8 * a * (Nat.log 2 s + 1)) (A S)) f.eval) ≤ δ :=
  lp_learner_pac (ks04_dnf_ptf_degree_cube_root ha hna f hs) D hε hδ hm

/-- **Explicit sample size for DNF learning (`ks04_dnf_pac_explicit`).** The same conclusion
holds whenever `m ≥ ((n + 1)^{d + 1} + ln(1/δ))/ε` with `d = 8a(⌊log₂ s⌋ + 1)`, a bound of the
form `2^{O(n^{1/3} log s log n)} · poly(1/ε, log(1/δ))`. -/
theorem ks04_dnf_pac_explicit {n s a m : ℕ} (ha : 1 ≤ a) (hna : n ≤ a ^ 3) (f : DNF n)
    (hs : f.length ≤ s) (D : CubeDist n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : (((n + 1) ^ (8 * a * (Nat.log 2 s + 1) + 1) : ℝ) + Real.log (1 / δ)) / ε ≤ m)
    (A : (Fin m → Fin n → Bool) → Finset (Fin n) → ℝ)
    (hA : ∀ S, LPFeasible (8 * a * (Nat.log 2 s + 1)) S (fun j => f.eval (S j)) (A S)) :
    sampleProb D m
      (fun S => ε < err D (lpHyp n (8 * a * (Nat.log 2 s + 1)) (A S)) f.eval) ≤ δ := by
  refine (ks04_dnf_pac_learning ha hna f hs D hε hδ (le_trans ?_ hm)).2 A hA
  refine div_le_div_of_nonneg_right ?_ hε.le
  have h1 : (numFeatures n (8 * a * (Nat.log 2 s + 1)) : ℝ) ≤
      ((n + 1) ^ (8 * a * (Nat.log 2 s + 1)) : ℕ) := by
    exact_mod_cast numFeatures_le n _
  have h2 : (numFeatures n (8 * a * (Nat.log 2 s + 1)) : ℝ) * (n + 1) ≤
      ((n + 1) ^ (8 * a * (Nat.log 2 s + 1) + 1) : ℝ) := by
    rw [pow_succ]
    push_cast at h1 ⊢
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

/-! ## Section 6: Main Theorem 3 — Minsky–Papert Sharpness -/

/-- Term `i` of the Minsky–Papert DNF: every variable of block `i` (indices `p` with
`p / 4m² = i`) must be true. -/
def mpTerm (m : ℕ) (i : Fin m) : Term (m * (4 * m ^ 2)) :=
  fun p => if p.val / (4 * m ^ 2) = i.val then some true else none

/-- The Minsky–Papert DNF `OR_m ∘ AND_{4m²}` on `4m³` variables, as an `m`-term DNF. -/
def mpDNF (m : ℕ) : DNF (m * (4 * m ^ 2)) :=
  (List.finRange m).map (mpTerm m)

/-- The Minsky–Papert DNF has exactly `m` terms. -/
theorem mpDNF_length (m : ℕ) : (mpDNF m).length = m := by simp [mpDNF]

/-- Term `i` is satisfied iff block `i` is all-true in the published block layout. -/
theorem mpTerm_eval (m : ℕ) (i : Fin m) (z : Fin (m * (4 * m ^ 2)) → Bool) :
    (mpTerm m i).eval z = true ↔ ∀ j : Fin (4 * m ^ 2), blockUnflatten z i j = true := by
  unfold Term.eval mpTerm
  rw [decide_eq_true_iff]
  constructor
  · intro h j
    have hk : 0 < 4 * m ^ 2 := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hdiv : (i.val * (4 * m ^ 2) + j.val) / (4 * m ^ 2) = i.val := by
      rw [Nat.mul_comm i.val, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    apply h _ true
    simp [hdiv]
  · intro h p b hb
    split_ifs at hb with hp
    · cases hb
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hk : 0 < 4 * m ^ 2 := by positivity
      have := h ⟨p.val % (4 * m ^ 2), Nat.mod_lt _ hk⟩
      unfold blockUnflatten at this
      convert this using 2
      apply Fin.ext
      simp only
      have hdm := Nat.div_add_mod p.val (4 * m ^ 2)
      rw [hp] at hdm
      linarith [Nat.mul_comm i.val (4 * m ^ 2)]

/-- **The Minsky–Papert DNF computes the published `minskyPapertBool`.** -/
theorem mpDNF_eval (m : ℕ) : (mpDNF m).eval = minskyPapertBool m := by
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [DNF.eval_eq_true_iff]
  simp only [minskyPapertBool, decide_eq_true_eq, mpDNF, List.mem_map, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨T, ⟨i, rfl⟩, hT⟩
    exact ⟨i, (mpTerm_eval m i z).1 hT⟩
  · rintro ⟨i, hi⟩
    exact ⟨mpTerm m i, ⟨i, rfl⟩, (mpTerm_eval m i z).2 hi⟩

/-- **Minsky–Papert lower bound (`mp_dnf_ptf_degree_lb`).** For `m ≥ 1`, every PTF for the
`m`-term DNF `OR_m ∘ AND_{4m²}` on `N = 4m³` variables has degree at least `m = (N/4)^{1/3}`. -/
theorem mp_dnf_ptf_degree_lb {m d : ℕ} (hm : 1 ≤ m) (h : IsPTF (mpDNF m).eval d) : m ≤ d := by
  by_contra hlt
  push Not at hlt
  rw [mpDNF_eval, isPTF_iff_hasThresholdDegLe] at h
  exact minskyPapert_thresholdDeg_lb hm hlt h

/-- **Klivans–Servedio upper bound on the Minsky–Papert DNF (`mp_dnf_ptf_degree_ub`).** The
`m`-term DNF on `4m³ ≤ (2m)³` variables has a PTF of degree at most `16 m (⌊log₂ m⌋ + 1)`. -/
theorem mp_dnf_ptf_degree_ub {m : ℕ} (hm : 1 ≤ m) :
    IsPTF (mpDNF m).eval (16 * m * (Nat.log 2 m + 1)) := by
  have h := ks04_dnf_ptf_degree_cube_root (a := 2 * m) (s := m) (by omega)
    (by ring_nf; nlinarith [Nat.zero_le (m ^ 3)]) (mpDNF m) (by rw [mpDNF_length])
  have : 8 * (2 * m) * (Nat.log 2 m + 1) = 16 * m * (Nat.log 2 m + 1) := by ring
  rwa [this] at h

/-- **Main Theorem 3: sharpness (`ks04_sharpness`).** For every `m ≥ 1`, the least PTF degree of
the `m`-term Minsky–Papert DNF on `N = 4m³` variables lies between `m` and
`16 m (⌊log₂ m⌋ + 1)`: the Klivans–Servedio `O(n^{1/3} log s)` bound cannot be improved beyond
the logarithmic factor. -/
theorem ks04_sharpness {m : ℕ} (hm : 1 ≤ m) :
    (∀ d, IsPTF (mpDNF m).eval d → m ≤ d) ∧ IsPTF (mpDNF m).eval (16 * m * (Nat.log 2 m + 1)) ∧
      m * (4 * m ^ 2) = 4 * m ^ 3 ∧ (mpDNF m).length = m :=
  ⟨fun _ h => mp_dnf_ptf_degree_lb hm h, mp_dnf_ptf_degree_ub hm, by ring, mpDNF_length m⟩

end PNP.KS04DNFLearningAndSharpnessTheorem
