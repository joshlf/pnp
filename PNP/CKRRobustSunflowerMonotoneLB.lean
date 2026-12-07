/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RobustSunflowerEncodingLemma
import PNP.RossmanAverageCaseKCliqueMonotoneLB
import PNP.JerrumSnirMonotoneSeparations
import PNP.GrigorievLinearNSAndPCLowerBound
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust-Sunflower Monotone Circuit & Arithmetic Lower Bounds (CKR '22 / Harnik–Raz '00)

This module formalizes the Cavalar–Kumar–Rossman (2022) and Harnik–Raz (2000) robust-sunflower
approximation framework on top of `PNP.RobustSunflowerEncodingLemma` (`alwz_robust_sunflower_bound`,
`alwz_improved_sunflower_lemma`) and `PNP.ALWZSpreadDistributionCore`
(`spread_reduction_core_width`, `IsRobustSunflower`):

1. **Concrete `(1/2, 1/4)`-Robust Sunflower `decide` Witness Below Classical Thresholds:**
   Constructs `twoTrianglesFamily` (`6` pairs on `Fin 6`) and proves exhaustively via `decide` that
   it contains **zero** classical `3`-sunflowers (`twoTrianglesFamily_no_three_sunflower`) yet
   satisfies `IsRobustSunflower twoTrianglesFamily (1 / 2) (1 / 4)` with exact probability
   `48 / 64 = 3 / 4` (`twoTrianglesFamily_robust_sunflower`).

2. **Robust-Sunflower Plucking Error & Layer-Wise Spread-Free `AND` Cancellation:**
   Proves `robust_pluck_error_le` (`Pr_{Bern(p)}[T ⊆ W ∧ ¬ ∃ S ∈ F, S ⊆ W] ≤ p^|T| * ε` when
   `F_T` is a `(p, ε)`-robust sunflower), builds the layer-wise spread-free plucking procedure
   `ckr_layerwise_spread_free_pluck` eliminating the quadratic `M^2` union blowup at `AND` gates
   (`ckr_and_discard_error_le`: error at most `(ℓ + 1)^3 * (2κ / q₀)^{ℓ + 1}`), and proves the
   explicit `exp(Ω(n^{1/2} / log n))` (`exp(n^{1/2 - o(1)})`) monotone Boolean circuit lower
   bound (`ckr_hr_reed_solomon_exp_sqrt_lb`) on explicit Reed–Solomon codeword containment over
   `ZMod q` (`q` prime), along with non-vacuous parameter existence (`ckr_hr_exists_prime_params`).

3. **Explicit `exp(Ω(n))` Monotone Arithmetic Circuit Lower Bound (`MonotoneAlgCirc`):**
   Defines the explicit degree-`(m + 1)` multilinear quadratic family `expanderQuadFamily m` in
   `N = 2 * (m + 1)` variables over `explicitMGTGraph m`, extracts an `Ω(m)` induced matching across
   every balanced edge partition via `explicitMGTGraph_vertexExpander` and
   `explicitMGTGraph_deg_le_22`, bounds every balanced product rectangle by `2^{m + 1 - r}`, and
   applies `MonotoneAlgebraicCore.monotone_size_lower_bound_of_rect_cap` to obtain
   `expanderQuadFamily_exp_monotone_lb` (`2^{Ω(N)}`) and `expanderQuadFamily_not_inMVP`.

4. **`CLIQUE_{k,n}` Lower Bounds Beyond Razborov–Alon–Boppana (`k ≤ n^{1/3 - o(1)}`):**
   Replaces Erdős–Rado's `ℓ! * p^ℓ` threshold with `alwz_improved_sunflower_lemma` to eliminate
   `ℓ!`, lifting `CLIQUE_{k,n}` lower bounds against `(k - 1)`-colorings to `n^{Ω(√k)}` across the
   entire `k ≤ n^{1/3 - o(1)}` regime (`ckr_alwz_clique_one_third_lb`), and contrasts with both
   `MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound` (`k ≤ n^{1/4}`) and
   `RossmanAverageCaseKCliqueMonotoneLB.rossman_monotone_kclique_size_lb` (`> n^{k/4}` for
   constant `k ≥ 4` on `G(n, n^{-2/(k-1)})`).

## Attribution
- Credits neighbor open-source formalizations `https://github.com/cslib-community/cslib-frontier`
  (`MonotoneReal.lean`) and `https://github.com/google-deepmind/formal-papers`
  (`RobustSunflower.lean`).
- Cavalar–Kumar–Rossman (*LATIN* '20 / *Algorithmica* '22, `doi:10.1007/s00453-022-01000-3`),
  Harnik–Raz (*STOC* '00, `doi:10.1145/335305.335349`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CKRRobustSunflowerMonotoneLB

open scoped BigOperators
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.RossmanThresholdGraphPatternCore
open PNP.ALWZSpreadDistributionCore
open PNP.RobustSunflowerEncodingLemma
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RossmanAverageCaseKCliqueMonotoneLB
open PNP.MonotoneAlgebraicCore
open PNP.GraphOrderingPrincipleCore
open PNP.GrigorievLinearNSAndPCLowerBound

/-! ## Section 1: Concrete `(1/2, 1/4)`-Robust Sunflower `decide` Witness -/

/-- Six-edge disjoint-triangles family on `Fin 6`: `{{0,1}, {1,2}, {0,2}, {3,4}, {4,5}, {3,5}}`. -/
def twoTrianglesFamily : Finset (Finset (Fin 6)) :=
  { {0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5} }

/-- Every set in `twoTrianglesFamily` has cardinality `2`. -/
theorem twoTrianglesFamily_card_eq_two :
    ∀ S ∈ twoTrianglesFamily, S.card = 2 := by
  decide

/-- Exhaustive `decide` verification that `twoTrianglesFamily` contains **no** `3`-sunflower
for any subset `S ⊆ twoTrianglesFamily` of size `3` and any `core : Finset (Fin 6)`. -/
theorem twoTrianglesFamily_no_three_sunflower_unbounded :
    ¬ ∃ S ∈ twoTrianglesFamily.powersetCard 3, ∃ core : Finset (Fin 6), IsSunflower S core := by
  have hdec :
      ¬ ∃ A ∈ twoTrianglesFamily, ∃ B ∈ twoTrianglesFamily, ∃ C ∈ twoTrianglesFamily,
          A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C := by
    decide
  rintro ⟨S, hS, core, hsun⟩
  obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hScard
  have hAT : A ∈ twoTrianglesFamily := hSsub (by simp)
  have hBT : B ∈ twoTrianglesFamily := hSsub (by simp)
  have hCT : C ∈ twoTrianglesFamily := hSsub (by simp)
  exact hdec ⟨A, hAT, B, hBT, C, hCT, hAB, hAC, hBC,
    (hsun A (by simp) B (by simp) hAB).trans (hsun A (by simp) C (by simp) hAC).symm,
    (hsun A (by simp) B (by simp) hAB).trans (hsun B (by simp) C (by simp) hBC).symm⟩

/-- Exhaustive verification that `twoTrianglesFamily` contains **no** `3`-sunflower
for any subset `S ⊆ twoTrianglesFamily` of size `3` and any candidate `core : Finset (Fin 6)`. -/
theorem twoTrianglesFamily_no_three_sunflower :
    ¬ ∃ S ∈ twoTrianglesFamily.powersetCard 3,
        ∃ core ∈ (Finset.univ : Finset (Fin 6)).powerset, IsSunflower S core := by
  rintro ⟨S, hS, core, _, hsun⟩
  exact twoTrianglesFamily_no_three_sunflower_unbounded ⟨S, hS, core, hsun⟩

/-- Exhaustive `decide` count of subsets `W : Fin 6 → Bool` containing at least one edge of
`twoTrianglesFamily`: `48` out of `64` (`48 / 64 = 3 / 4`). -/
theorem twoTrianglesFamily_good_assignments_card :
    (Finset.univ.filter (fun W : Fin 6 → Bool =>
      ∃ S ∈ twoTrianglesFamily, S ⊆ boolSupp W)).card = 48 := by
  decide

private theorem bernoulliWeight_half {ι : Type*} [Fintype ι] (x : ι → Bool) :
    bernoulliWeight (1 / 2 : ℝ) x = (1 / 2 : ℝ) ^ Fintype.card ι := by
  unfold bernoulliWeight
  have hterm : ∀ i : ι, (if x i = true then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) = 1 / 2 := by
    intro i
    cases x i <;> norm_num
  simp_rw [hterm, Finset.prod_const, Finset.card_univ]

/-- `twoTrianglesFamily` is a `(1/2, 1/4)`-robust sunflower despite having zero classical
`3`-sunflowers (`twoTrianglesFamily_no_three_sunflower`). -/
theorem twoTrianglesFamily_robust_sunflower :
    IsRobustSunflower twoTrianglesFamily (1 / 2) (1 / 4) := by
  unfold IsRobustSunflower bernoulliProb
  have hsum :
      (∑ x : Fin 6 → Bool, if ∃ S ∈ twoTrianglesFamily, S ⊆ boolSupp x then
        bernoulliWeight (1 / 2 : ℝ) x else 0) = 48 / 64 := by
    rw [← Finset.sum_filter,
      Finset.sum_congr rfl (fun x _ => by rw [bernoulliWeight_half x, Fintype.card_fin]),
      Finset.sum_const, twoTrianglesFamily_good_assignments_card, nsmul_eq_mul]
    norm_num
  refine le_trans (by norm_num : (1 - 1 / 4 : ℝ) ≤ 48 / 64) ?_
  rw [← hsum]
  refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : ∃ S ∈ twoTrianglesFamily, S ⊆ boolSupp x <;> simp [hx]

/-! ## Section 2: Robust-Sunflower Plucking Error & Layer-Wise Spread-Free Approximation -/

private def splitBernoulliFn {ι : Type*} [DecidableEq ι] (T : Finset ι) :
    ((T → Bool) × ({i : ι // i ∉ T} → Bool)) → (ι → Bool) :=
  fun xy i => if h : i ∈ T then xy.1 ⟨i, h⟩ else xy.2 ⟨i, h⟩

private def iotaEquivSplit {ι : Type*} [DecidableEq ι] (T : Finset ι) :
    ι ≃ (T ⊕ {i : ι // i ∉ T}) where
  toFun i := if h : i ∈ T then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, h⟩
  invFun s := match s with | .inl x => x.1 | .inr y => y.1
  left_inv i := by by_cases h : i ∈ T <;> simp [h]
  right_inv s := by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]

private theorem bernoulliWeight_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (T : Finset ι) (x : T → Bool) (y : {i : ι // i ∉ T} → Bool) :
    bernoulliWeight p (splitBernoulliFn T (x, y)) =
      bernoulliWeight p x * bernoulliWeight p y := by
  classical
  unfold bernoulliWeight
  let e := iotaEquivSplit T
  let f : (T ⊕ {i : ι // i ∉ T}) → ℝ :=
    fun s => match s with
    | .inl a => if x a then p else 1 - p
    | .inr b => if y b then p else 1 - p
  have hprod : (∏ i : ι, if splitBernoulliFn T (x, y) i then p else 1 - p) = ∏ s, f s := by
    refine Fintype.prod_equiv e _ f fun i => ?_
    by_cases h : i ∈ T <;> simp [e, f, iotaEquivSplit, splitBernoulliFn, h]
  rw [hprod, Fintype.prod_sum_type]

private theorem bernoulliProb_split_and {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (T : Finset ι) (A : (T → Bool) → Prop)
    (B : ({i : ι // i ∉ T} → Bool) → Prop) :
    bernoulliProb p (fun W : ι → Bool =>
      A (fun t => W t.1) ∧ B (fun u => W u.1)) =
    bernoulliProb p A * bernoulliProb p B := by
  classical
  let e : ((T → Bool) × ({i : ι // i ∉ T} → Bool)) ≃ (ι → Bool) :=
    { toFun := splitBernoulliFn T
      invFun := fun W => (fun t => W t.1, fun u => W u.1)
      left_inv := fun ⟨x, y⟩ => by
        ext
        · rename_i t; simp [splitBernoulliFn, t.2]
        · rename_i u; simp [splitBernoulliFn, u.2]
      right_inv := fun W => by
        ext i
        by_cases h : i ∈ T <;> simp [splitBernoulliFn, h] }
  unfold bernoulliProb
  rw [← Equiv.sum_comp e]
  trans ∑ xy : (T → Bool) × ({i : ι // i ∉ T} → Bool),
      (if A xy.1 then bernoulliWeight p xy.1 else 0) *
        (if B xy.2 then bernoulliWeight p xy.2 else 0)
  · refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    have hx : (fun t : T => e (x, y) t.1) = x := by ext t; simp [e, splitBernoulliFn, t.2]
    have hy : (fun u : {i : ι // i ∉ T} => e (x, y) u.1) = y := by ext u; simp [e, splitBernoulliFn, u.2]
    have hP : (A (fun t => e (x, y) t.1) ∧ B (fun u => e (x, y) u.1)) ↔ (A x ∧ B y) := by rw [hx, hy]
    dsimp only
    trans if A x ∧ B y then bernoulliWeight p x * bernoulliWeight p y else 0
    · exact ite_congr (propext hP) (fun _ => bernoulliWeight_split p T x y) (fun _ => rfl)
    · by_cases hA : A x <;> by_cases hB : B y <;> simp [hA, hB]
  · rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]

private theorem bernoulliProb_allTrue_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (T : Finset ι) :
    bernoulliProb p (fun x : T → Bool => ∀ t : T, x t = true) = p ^ T.card := by
  classical
  let ones : T → Bool := fun _ => true
  unfold bernoulliProb
  rw [Finset.sum_eq_single ones]
  · have htrue : ∀ t : T, ones t = true := fun _ => rfl
    split_ifs with h
    · unfold bernoulliWeight
      simp [ones, Fintype.card_coe]
    · exact absurd htrue h
  · intro x _ hxne
    have hnot : ¬ ∀ t : T, x t = true := fun hall => hxne (funext fun t => hall t)
    split_ifs with h
    · exact absurd h hnot
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ ones))

/-- **Robust-Sunflower Plucking Error Bound:** If the link family
`F_T = (F.filter (T ⊆ ·)).image (· \ T)` is a `(p, ε)`-robust sunflower, then replacing the
subfamily containing `T` by `{T}` incurs false-positive error at most `p ^ T.card * ε` under
`Bern(p)`. -/
theorem robust_pluck_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (T : Finset ι) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hrob : IsRobustSunflower ((F.filter (T ⊆ ·)).image (· \ T)) p ε) :
    bernoulliProb p (fun W : ι → Bool => T ⊆ boolSupp W ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) ≤
      p ^ T.card * ε := by
  classical
  let FT := (F.filter (T ⊆ ·)).image (· \ T)
  let A : (T → Bool) → Prop := fun x => ∀ t : T, x t = true
  let B : ({i : ι // i ∉ T} → Bool) → Prop := fun y =>
    ¬ ∃ S' ∈ FT, ∀ i ∈ S', ∃ hnot : i ∉ T, y ⟨i, hnot⟩ = true
  have hsub : ∀ W : ι → Bool,
      (T ⊆ boolSupp W ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) →
      (A (fun t => W t.1) ∧ B (fun u => W u.1)) := by
    rintro W ⟨hTW, hnotF⟩
    refine ⟨fun t => (mem_boolSupp W t.1).mp (hTW t.2), ?_⟩
    rintro ⟨S', hS', hS'y⟩
    obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp hS'
    apply hnotF
    refine ⟨S, (Finset.mem_filter.mp hSF).1, fun i hiS => ?_⟩
    by_cases hiT : i ∈ T
    · exact hTW hiT
    · obtain ⟨_, hy⟩ := hS'y i (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩)
      exact (mem_boolSupp W i).mpr hy
  have hle1 : bernoulliProb p (fun W : ι → Bool =>
      T ⊆ boolSupp W ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) ≤
      bernoulliProb p (fun W : ι → Bool => A (fun t => W t.1) ∧ B (fun u => W u.1)) :=
    bernoulliProb_mono hp0 hp1 hsub
  rw [bernoulliProb_split_and, bernoulliProb_allTrue_eq_pow] at hle1
  have hB_le : bernoulliProb p B ≤ ε := by
    have hnot_eq : (fun W : ι → Bool => ¬ ∃ S' ∈ FT, S' ⊆ boolSupp W) =
        (fun W : ι → Bool => B (fun u => W u.1)) := by
      funext W
      dsimp only [B]
      apply propext
      rw [not_iff_not]
      constructor
      · rintro ⟨S', hS', hS'W⟩
        refine ⟨S', hS', fun i hi => ?_⟩
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hS'
        have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
        exact ⟨hiT, (mem_boolSupp W i).mp (hS'W hi)⟩
      · rintro ⟨S', hS', hS'y⟩
        refine ⟨S', hS', fun i hi => ?_⟩
        obtain ⟨_, hy⟩ := hS'y i hi
        exact (mem_boolSupp W i).mpr hy
    have htrue_B : bernoulliProb p (fun _ : T → Bool => True) * bernoulliProb p B =
        bernoulliProb p B := by
      rw [bernoulliProb_true, one_mul]
    rw [← htrue_B, ← bernoulliProb_split_and p T (fun _ => True) B]
    have hproj_eq : bernoulliProb p (fun W : ι → Bool => True ∧ B (fun u => W u.1)) =
        bernoulliProb p (fun W : ι → Bool => ¬ ∃ S' ∈ FT, S' ⊆ boolSupp W) := by
      congr 1
      funext W
      rw [true_and]
      exact congrFun hnot_eq.symm W
    rw [hproj_eq, bernoulliProb_not]
    have hrob' : 1 - ε ≤ bernoulliProb p (fun W : ι → Bool => ∃ S' ∈ FT, S' ⊆ boolSupp W) := hrob
    linarith
  exact le_trans hle1 (mul_le_mul_of_nonneg_left hB_le (pow_nonneg hp0 T.card))

/-- Layer-wise `κ`-spread-free predicate: for every size `a ≤ ℓ` and every core `T`, at most
`κ ^ (a - T.card)` sets of size `a` in `F` contain `T`. -/
def IsLayerSpreadFree {ι : Type*} [DecidableEq ι]
    (F : Finset (Finset ι)) (ℓ : Nat) (κ : ℝ) : Prop :=
  ∀ a ≤ ℓ, ∀ T : Finset ι,
    ((F.filter (fun S => S.card = a ∧ T ⊆ S)).card : ℝ) ≤ κ ^ (a - T.card)

private theorem sdiff_injOn_eqCard {ι : Type*} [DecidableEq ι]
    (F : Finset (Finset ι)) (a : Nat) (T : Finset ι) :
    Set.InjOn (· \ T) (F.filter (fun S => S.card = a ∧ T ⊆ S) : Finset (Finset ι)) := by
  intro A hA B hB hAB
  dsimp only at hAB
  rw [Finset.mem_coe, Finset.mem_filter] at hA hB
  calc A = (A \ T) ∪ T := (Finset.sdiff_union_of_subset hA.2.2).symm
    _ = (B \ T) ∪ T := by rw [hAB]
    _ = B := Finset.sdiff_union_of_subset hB.2.2

/-- **Layer-Wise Spread-Free Robust-Sunflower Plucking (`ckr_layerwise_spread_free_pluck`):**
Every family `F` of `≤ ℓ`-sets plucks in at most `F.card` steps into a layer-wise `κ`-spread-free
family `F'` (`IsLayerSpreadFree F' ℓ κ`) preserving upward monotonicity (`(∃ S ∈ F, S ⊆ W) →
(∃ S' ∈ F', S' ⊆ W)`) and incurring total `Bern(p)` false-positive error at most `F.card * ε`. -/
theorem ckr_layerwise_spread_free_pluck {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : Nat} {p ε κ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : 2 ≤ κ)
    (hκ_alwz : 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ≤ κ) :
    ∀ (m : Nat) (F : Finset (Finset ι)), F.card ≤ m → (∀ S ∈ F, S.card ≤ ℓ) →
      ∃ F' : Finset (Finset ι),
        (∀ S ∈ F', S.card ≤ ℓ) ∧
        IsLayerSpreadFree F' ℓ κ ∧
        (∀ W : Finset ι, (∃ S ∈ F, S ⊆ W) → (∃ S' ∈ F', S' ⊆ W)) ∧
        bernoulliProb p (fun W : ι → Bool =>
          (∃ S' ∈ F', S' ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) ≤
            (F.card : ℝ) * ε := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro F hFm hFlen
      classical
      by_cases hsf : IsLayerSpreadFree F ℓ κ
      · refine ⟨F, hFlen, hsf, fun _ h => h, ?_⟩
        have hzero : (fun W : ι → Bool =>
            (∃ S ∈ F, S ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) = fun _ => False := by
          funext W; simp
        rw [hzero, bernoulliProb_false]
        positivity
      · simp only [IsLayerSpreadFree, not_forall, not_le] at hsf
        obtain ⟨a, ha_le, T, hviol⟩ := hsf
        let FaT := F.filter (fun S => S.card = a ∧ T ⊆ S)
        have hFaT_ne : FaT.Nonempty := by
          rw [← Finset.card_pos]
          by_contra h0
          have hc0 : FaT.card = 0 := by omega
          have h0le : (FaT.card : ℝ) ≤ κ ^ (a - T.card) := by
            rw [hc0, Nat.cast_zero]
            exact pow_nonneg (by linarith) _
          linarith
        have hTa : T.card ≤ a := by
          obtain ⟨S0, hS0⟩ := hFaT_ne
          have hS0' := (Finset.mem_filter.mp hS0).2
          rw [← hS0'.1]
          exact Finset.card_le_card hS0'.2
        let G := FaT.image (· \ T)
        have hG_card : G.card = FaT.card :=
          Finset.card_image_of_injOn (sdiff_injOn_eqCard F a T)
        have hG_width : ∀ S' ∈ G, S'.card ≤ a - T.card := by
          intro S' hS'
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
          have hS' := (Finset.mem_filter.mp hS).2
          rw [Finset.card_sdiff_of_subset hS'.2, hS'.1]
        have hG_big : κ ^ (a - T.card) < (G.card : ℝ) := by rw [hG_card]; exact hviol
        obtain ⟨T', hT'lt, hT'ne, hGT'big, hGT'width, hGT'sp⟩ :=
          spread_reduction_core_width G κ (a - T.card) (by linarith) hG_width hG_big
        have hT'_disj : Disjoint T T' := by
          obtain ⟨S', hS'⟩ := hT'ne
          obtain ⟨hS'G, hT'S'⟩ := Finset.mem_filter.mp hS'
          obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hS'G
          rw [Finset.disjoint_right]
          intro x hxT' hxT
          exact (Finset.mem_sdiff.mp (hT'S' hxT')).2 hxT
        let U := T ∪ T'
        have hU_card : U.card = T.card + T'.card := Finset.card_union_of_disjoint hT'_disj
        have hU_lt : U.card < a := by omega
        let FUT := F.filter (U ⊆ ·)
        let FUaT := F.filter (fun S => S.card = a ∧ U ⊆ S)
        let G_T' := (G.filter (T' ⊆ ·)).image (· \ T')
        have hG_T'_sub : G_T' ⊆ (FUT.image (· \ U)) := by
          intro R hR
          obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp hR
          obtain ⟨hS'G, hT'S'⟩ := Finset.mem_filter.mp hS'
          obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp hS'G
          have hSF' := Finset.mem_filter.mp hSF
          refine Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF'.1, ?_⟩, ?_⟩
          · exact Finset.union_subset hSF'.2.2 (Finset.Subset.trans hT'S' Finset.sdiff_subset)
          · ext x
            simp only [Finset.mem_sdiff, U, Finset.mem_union]
            tauto
        have hFUa_le : (FUaT.image (· \ U)).card = G_T'.card := by
          have heq : FUaT.image (· \ U) = G_T' := by
            ext R
            simp only [Finset.mem_image, Finset.mem_filter, FUaT, G_T', G, FaT, U]
            constructor
            · rintro ⟨S, ⟨hSF, hSa, hUS⟩, rfl⟩
              refine ⟨S \ T, ⟨⟨S, ⟨hSF, hSa, Finset.Subset.trans Finset.subset_union_left hUS⟩,
                rfl⟩, Finset.subset_sdiff.mpr ⟨Finset.Subset.trans Finset.subset_union_right hUS,
                  hT'_disj.symm⟩⟩, ?_⟩
              ext x; simp [Finset.mem_sdiff, Finset.mem_union]; tauto
            · rintro ⟨S', ⟨⟨S, ⟨hSF, hSa, hTS⟩, rfl⟩, hT'S⟩, rfl⟩
              refine ⟨S, ⟨hSF, hSa, Finset.union_subset hTS
                (Finset.Subset.trans hT'S Finset.sdiff_subset)⟩, ?_⟩
              ext x; simp [Finset.mem_sdiff, Finset.mem_union]; tauto
          exact congrArg Finset.card heq
        have hG_T'_rob : IsRobustSunflower G_T' p ε := by
          have hG_T'_ne : G_T'.Nonempty := by
            obtain ⟨x, hx⟩ := hT'ne
            exact ⟨x \ T', Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
          have hw' : ∀ R ∈ G_T', R.card ≤ (a - T.card - T'.card) := hGT'width
          have hκ_step : 262144 * (Real.log (((a - T.card - T'.card + 1 : Nat) : ℝ) / ε) + 1) ≤
              p * κ := by
            have hlog_le : Real.log (((a - T.card - T'.card + 1 : Nat) : ℝ) / ε) ≤
                Real.log (((ℓ + 1 : Nat) : ℝ) / ε) := by
              refine Real.log_le_log (div_pos (by positivity) hε0) ?_
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hε0)
              exact_mod_cast (by omega : a - T.card - T'.card + 1 ≤ ℓ + 1)
            have h1 : 262144 * (Real.log (((a - T.card - T'.card + 1 : Nat) : ℝ) / ε) + 1) ≤
                262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) := by linarith
            have h2 := (div_le_iff₀ hp0).mp hκ_alwz
            linarith
          exact alwz_rao_spread_lemma G_T' κ p ε (a - T.card - T'.card)
            hG_T'_ne hp0 hp1 hε0 hε1 (by linarith) hw' hGT'sp hκ_step
        have hFUT_rob : IsRobustSunflower (FUT.image (· \ U)) p ε := by
          unfold IsRobustSunflower at hG_T'_rob ⊢
          refine le_trans hG_T'_rob (bernoulliProb_mono (le_of_lt hp0) hp1 ?_)
          rintro W ⟨R, hR, hRW⟩
          exact ⟨R, hG_T'_sub hR, hRW⟩
        have hFUT_card : 2 ≤ FUT.card := by
          have hge2 : (2 : ℝ) < (G_T'.card : ℝ) := by
            have h1 : (2 : ℝ) ≤ κ ^ (a - T.card - T'.card) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ κ ^ 1 := pow_le_pow_left₀ (by norm_num) hκ 1
                _ ≤ κ ^ (a - T.card - T'.card) := pow_le_pow_right₀ (by linarith) (by omega)
            exact lt_of_le_of_lt h1 hGT'big
          have hG2 : 2 ≤ G_T'.card := by
            by_contra hlt
            have hle1 : (G_T'.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : G_T'.card ≤ 1)
            linarith
          have hsub_le : G_T'.card ≤ (FUT.image (· \ U)).card := Finset.card_le_card hG_T'_sub
          have himg_le : (FUT.image (· \ U)).card ≤ FUT.card := Finset.card_image_le
          omega
        let F1 := insert U (F \ FUT)
        have hF1_lt : F1.card < F.card := by
          have hsub : FUT ⊆ F := Finset.filter_subset _ _
          have hle_F : FUT.card ≤ F.card := Finset.card_le_card hsub
          have hdiff : (F \ FUT).card = F.card - FUT.card := Finset.card_sdiff_of_subset hsub
          have h1 : F1.card ≤ (F \ FUT).card + 1 := Finset.card_insert_le _ _
          omega
        have hF1_len : ∀ S ∈ F1, S.card ≤ ℓ := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hSdiff
          · omega
          · exact hFlen S (Finset.mem_sdiff.mp hSdiff).1
        obtain ⟨F', hF'len, hF'sf, hF'mono, hF'err⟩ :=
          ih F1.card (lt_of_lt_of_le hF1_lt hFm) F1 (le_refl _) hF1_len
        have hstep_mono : ∀ W : Finset ι, (∃ S ∈ F, S ⊆ W) → (∃ S₁ ∈ F1, S₁ ⊆ W) := by
          rintro W ⟨S, hSF, hSW⟩
          by_cases hU : U ⊆ S
          · exact ⟨U, Finset.mem_insert_self U _, Finset.Subset.trans hU hSW⟩
          · exact ⟨S, Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨hSF, fun h => hU (Finset.mem_filter.mp h).2⟩), hSW⟩
        refine ⟨F', hF'len, hF'sf, fun W hW => hF'mono W (hstep_mono W hW), ?_⟩
        have hstep_err : bernoulliProb p (fun W : ι → Bool =>
            (∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) ≤ ε := by
          have hsub_evt : ∀ W : ι → Bool,
              ((∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) →
              (U ⊆ boolSupp W ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) := by
            rintro W ⟨⟨S₁, hS₁, hS₁W⟩, hnotF⟩
            rcases Finset.mem_insert.mp hS₁ with rfl | hS₁diff
            · exact ⟨hS₁W, hnotF⟩
            · exfalso
              exact hnotF ⟨S₁, (Finset.mem_sdiff.mp hS₁diff).1, hS₁W⟩
          have h1 := le_trans (bernoulliProb_mono (le_of_lt hp0) hp1 hsub_evt)
            (robust_pluck_error_le F U (le_of_lt hp0) hp1 hFUT_rob)
          have hp_pow : p ^ U.card ≤ 1 := pow_le_one₀ (le_of_lt hp0) hp1
          exact le_trans h1 (mul_le_of_le_one_left (le_of_lt hε0) hp_pow)
        have hunion_evt : ∀ W : ι → Bool,
            ((∃ S' ∈ F', S' ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) →
            (((∃ S' ∈ F', S' ⊆ boolSupp W) ∧ ¬ ∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) ∨
             ((∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W)) := by
          rintro W ⟨hF', hnotF⟩
          by_cases hF1 : ∃ S₁ ∈ F1, S₁ ⊆ boolSupp W
          · exact Or.inr ⟨hF1, hnotF⟩
          · exact Or.inl ⟨hF', hF1⟩
        calc bernoulliProb p (fun W : ι → Bool =>
                (∃ S' ∈ F', S' ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W)
            ≤ bernoulliProb p (fun W : ι → Bool =>
                ((∃ S' ∈ F', S' ⊆ boolSupp W) ∧ ¬ ∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) ∨
                ((∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W)) :=
              bernoulliProb_mono (le_of_lt hp0) hp1 hunion_evt
          _ ≤ bernoulliProb p (fun W : ι → Bool =>
                  (∃ S' ∈ F', S' ⊆ boolSupp W) ∧ ¬ ∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) +
              bernoulliProb p (fun W : ι → Bool =>
                  (∃ S₁ ∈ F1, S₁ ⊆ boolSupp W) ∧ ¬ ∃ S ∈ F, S ⊆ boolSupp W) :=
              bernoulliProb_or_le (le_of_lt hp0) hp1 _ _
          _ ≤ (F1.card : ℝ) * ε + ε := add_le_add hF'err hstep_err
          _ = ((F1.card + 1 : Nat) : ℝ) * ε := by push_cast; ring
          _ ≤ (F.card : ℝ) * ε := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hε0)
              exact_mod_cast hF1_lt

/-- Total cardinality bound for any layer-wise `κ`-spread-free family `F` of `≤ ℓ`-sets (`1 ≤ κ`):
`F.card ≤ (ℓ + 1) * κ ^ ℓ`. -/
theorem card_le_of_isLayerSpreadFree {ι : Type*} [DecidableEq ι]
    {F : Finset (Finset ι)} {ℓ : Nat} {κ : ℝ} (hκ : 1 ≤ κ)
    (hFlen : ∀ S ∈ F, S.card ≤ ℓ) (hsf : IsLayerSpreadFree F ℓ κ) :
    (F.card : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) * κ ^ ℓ := by
  have hpart : F = (Finset.range (ℓ + 1)).biUnion (fun a => F.filter (·.card = a)) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hS
      exact ⟨S.card, Nat.lt_succ_of_le (hFlen S hS), hS, rfl⟩
    · rintro ⟨_, _, hS, _⟩
      exact hS
  have hcard : (F.card : ℝ) ≤ ∑ a ∈ Finset.range (ℓ + 1),
      ((F.filter (·.card = a)).card : ℝ) := by
    calc (F.card : ℝ) = (((Finset.range (ℓ + 1)).biUnion
          (fun a => F.filter (·.card = a))).card : ℝ) := by rw [← hpart]
      _ ≤ ∑ a ∈ Finset.range (ℓ + 1), ((F.filter (·.card = a)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
  refine le_trans hcard ?_
  calc ∑ a ∈ Finset.range (ℓ + 1), ((F.filter (·.card = a)).card : ℝ)
      ≤ ∑ _a ∈ Finset.range (ℓ + 1), κ ^ ℓ := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_le : a ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h0 := hsf a ha_le ∅
        have heq : F.filter (fun S => S.card = a ∧ ∅ ⊆ S) = F.filter (·.card = a) := by
          ext S; simp
        rw [heq, Finset.card_empty, Nat.sub_zero] at h0
        exact le_trans h0 (pow_le_pow_right₀ hκ ha_le)
    _ = ((ℓ + 1 : Nat) : ℝ) * κ ^ ℓ := by simp

/-- **CKR `AND`-Discard Error Bound (Avoiding `M^2` Blowup):**
If `F₁` and `F₂` are both layer-wise `κ`-spread-free families of `≤ ℓ`-sets, and a distribution
`Ω` satisfies `Pr_Ω[S ⊆ suppY ω] ≤ q₀⁻¹ ^ S.card` for every `S` of size `≤ 2 * ℓ`, then the
union-discarded large sets `{A ∪ B | A ∈ F₁, B ∈ F₂, ℓ < |A ∪ B|}` have total `Ω`-weight at most
`(ℓ + 1) ^ 3 * (2 * κ / q₀) ^ (ℓ + 1)` (linear in `κ / q₀`, avoiding the classical Razborov
`κ^2 / q₀` barrier). -/
theorem ckr_and_discard_error_le {ι Ω : Type*} [Fintype Ω] [DecidableEq ι]
    {F₁ F₂ : Finset (Finset ι)} {ℓ : Nat} {κ q₀ : ℝ}
    (hκ : 1 ≤ κ) (hq₀ : 0 < q₀) (hkq : 2 * κ ≤ q₀)
    (h1_len : ∀ S ∈ F₁, S.card ≤ ℓ) (h2_len : ∀ S ∈ F₂, S.card ≤ ℓ)
    (h1_sf : IsLayerSpreadFree F₁ ℓ κ) (h2_sf : IsLayerSpreadFree F₂ ℓ κ)
    (suppY : Ω → Finset ι)
    (hbias : ∀ S : Finset ι, S.card ≤ 2 * ℓ →
      ((Finset.univ.filter (fun ω => S ⊆ suppY ω)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
        q₀⁻¹ ^ S.card)
    (hΩ : 0 < Fintype.card Ω) :
    ((Finset.univ.filter (fun ω =>
      ∃ A ∈ F₁, ∃ B ∈ F₂, ℓ < (A ∪ B).card ∧ A ∪ B ⊆ suppY ω)).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      ((ℓ + 1 : Nat) : ℝ) ^ 3 * (2 * κ / q₀) ^ (ℓ + 1) := by
  classical
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  let F1a : Nat → Finset (Finset ι) := fun a => F₁.filter (·.card = a)
  let F2b : Nat → Finset (Finset ι) := fun b => F₂.filter (·.card = b)
  let evt (a b j : Nat) : Finset Ω :=
    Finset.univ.filter (fun ω =>
      ∃ A ∈ F1a a, ∃ B ∈ F2b b, (A ∩ B).card = j ∧ ℓ < (A ∪ B).card ∧ A ∪ B ⊆ suppY ω)
  have hsub_union : Finset.univ.filter (fun ω =>
      ∃ A ∈ F₁, ∃ B ∈ F₂, ℓ < (A ∪ B).card ∧ A ∪ B ⊆ suppY ω) ⊆
      (Finset.range (ℓ + 1)).biUnion (fun a =>
        (Finset.range (ℓ + 1)).biUnion (fun b =>
          (Finset.range (ℓ + 1)).biUnion (fun j => evt a b j))) := by
    intro ω hω
    obtain ⟨A, hA1, B, hB2, hbig, hABsub⟩ := (Finset.mem_filter.mp hω).2
    have hAlen : A.card ≤ ℓ := h1_len A hA1
    have hBlen : B.card ≤ ℓ := h2_len B hB2
    have hIlen : (A ∩ B).card ≤ ℓ := le_trans (Finset.card_le_card Finset.inter_subset_left) hAlen
    refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨(A ∩ B).card, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, A,
            Finset.mem_filter.mpr ⟨hA1, rfl⟩, B,
            Finset.mem_filter.mpr ⟨hB2, rfl⟩, rfl, hbig, hABsub⟩⟩⟩⟩
  have hsum_single : ∀ a ≤ ℓ, ∀ b ≤ ℓ, ∀ j ≤ ℓ,
      ((evt a b j).card : ℝ) / (Fintype.card Ω : ℝ) ≤ (2 * κ / q₀) ^ (ℓ + 1) := by
    intro a ha b hb j hj
    by_cases hvalid : j ≤ a ∧ j ≤ b ∧ ℓ < a + b - j
    · obtain ⟨hja, hjb, hgt⟩ := hvalid
      let pairs : Finset (Finset ι × Finset ι) :=
        ((F2b b).biUnion (fun B =>
          ((B.powersetCard j).biUnion (fun T =>
            ((F1a a).filter (T ⊆ ·)).image (fun A => (A, B)))))).filter
          (fun pq => (pq.1 ∩ pq.2).card = j)
      have hevt_sub : (evt a b j).card ≤ ∑ pq ∈ pairs,
          (Finset.univ.filter (fun ω => pq.1 ∪ pq.2 ⊆ suppY ω)).card := by
        have hfilt : evt a b j ⊆ pairs.biUnion (fun pq =>
            Finset.univ.filter (fun ω => pq.1 ∪ pq.2 ⊆ suppY ω)) := by
          intro ω hω
          obtain ⟨_, A, hAa, B, hBb, hIeq, _, hABsub⟩ := Finset.mem_filter.mp hω
          refine Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_filter.mpr ⟨?_, hIeq⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hABsub⟩⟩
          exact Finset.mem_biUnion.mpr ⟨B, hBb,
            Finset.mem_biUnion.mpr ⟨A ∩ B,
              Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hIeq⟩,
              Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAa, Finset.inter_subset_left⟩, rfl⟩⟩⟩
        exact le_trans (Finset.card_le_card hfilt) Finset.card_biUnion_le
      have hpairs_le : (pairs.card : ℝ) ≤ κ ^ (a + b - j) * ((b.choose j : Nat) : ℝ) := by
        have hpc : pairs.card ≤
            ∑ B ∈ F2b b, ∑ T ∈ B.powersetCard j, ((F1a a).filter (T ⊆ ·)).card := by
          refine le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_biUnion_le
            (Finset.sum_le_sum fun B _ => le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun T _ => Finset.card_image_le)))
        have hterm_le : ∀ B ∈ F2b b, ∀ T ∈ B.powersetCard j,
            (((F1a a).filter (T ⊆ ·)).card : ℝ) ≤ κ ^ (a - j) := by
          intro B _ T hT
          have hTcard : T.card = j := (Finset.mem_powersetCard.mp hT).2
          have hs := h1_sf a ha T
          have hfeq : F₁.filter (fun S => S.card = a ∧ T ⊆ S) = (F1a a).filter (T ⊆ ·) := by
            ext S; simp [F1a, and_assoc]
          rw [hfeq, hTcard] at hs; exact hs
        have hF2b : ((F2b b).card : ℝ) ≤ κ ^ b := by
          have hs := h2_sf b hb ∅
          have hfeq : F₂.filter (fun S => S.card = b ∧ ∅ ⊆ S) = F2b b := by ext S; simp [F2b]
          simpa [hfeq] using hs
        calc (pairs.card : ℝ)
            ≤ ∑ B ∈ F2b b, ∑ T ∈ B.powersetCard j,
                (((F1a a).filter (T ⊆ ·)).card : ℝ) := by exact_mod_cast hpc
          _ ≤ ∑ B ∈ F2b b, ∑ _T ∈ B.powersetCard j, κ ^ (a - j) :=
              Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun T hT => hterm_le B hB T hT
          _ = ∑ B ∈ F2b b, ((b.choose j : Nat) : ℝ) * κ ^ (a - j) := by
              refine Finset.sum_congr rfl fun B hB => ?_
              have hBc : B.card = b := (Finset.mem_filter.mp hB).2
              rw [Finset.sum_const, Finset.card_powersetCard, hBc, nsmul_eq_mul]
          _ = ((F2b b).card : ℝ) * (((b.choose j : Nat) : ℝ) * κ ^ (a - j)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ κ ^ b * (((b.choose j : Nat) : ℝ) * κ ^ (a - j)) :=
              mul_le_mul_of_nonneg_right hF2b
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
          _ = κ ^ (a + b - j) * ((b.choose j : Nat) : ℝ) := by
              have hsplit : a + b - j = b + (a - j) := by omega
              rw [hsplit, pow_add]; ring
      have hdiv_le : ((evt a b j).card : ℝ) / (Fintype.card Ω : ℝ) ≤
          ∑ pq ∈ pairs, ((Finset.univ.filter (fun ω => pq.1 ∪ pq.2 ⊆ suppY ω)).card : ℝ) /
            (Fintype.card Ω : ℝ) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hevt_sub) (le_of_lt hΩ_pos)
      have hpairs_evt : ∀ pq ∈ pairs,
          ((Finset.univ.filter (fun ω => pq.1 ∪ pq.2 ⊆ suppY ω)).card : ℝ) /
            (Fintype.card Ω : ℝ) ≤ q₀⁻¹ ^ (a + b - j) := by
        intro pq hpq
        obtain ⟨hpq_raw, hABinter⟩ := Finset.mem_filter.mp hpq
        obtain ⟨B, hBb, hrest⟩ := Finset.mem_biUnion.mp hpq_raw
        obtain ⟨T, _, hAimg⟩ := Finset.mem_biUnion.mp hrest
        obtain ⟨A, hAa, hpqeq⟩ := Finset.mem_image.mp hAimg
        have hAcard : A.card = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hAa).1).2
        have hBcard : B.card = b := (Finset.mem_filter.mp hBb).2
        have hAB' : (A ∩ B).card = j := by rw [← hpqeq] at hABinter; exact hABinter
        have hUcard_ge : a + b - j ≤ (A ∪ B).card := by
          have hcard := Finset.card_union_add_card_inter A B
          rw [hAcard, hBcard, hAB'] at hcard; omega
        have hUcard_le : (A ∪ B).card ≤ 2 * ℓ := by
          have := Finset.card_union_le A B; omega
        have hpq12 : pq.1 ∪ pq.2 = A ∪ B := by rw [← hpqeq]
        rw [hpq12]
        refine le_trans (hbias (A ∪ B) hUcard_le) ?_
        have hqinv1 : q₀⁻¹ ≤ 1 := by
          have h1 : (1 : ℝ) ≤ q₀ := by linarith
          exact inv_le_one_of_one_le₀ h1
        exact pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt hq₀)) hqinv1 hUcard_ge
      have hsum_bd := le_trans hdiv_le (Finset.sum_le_sum hpairs_evt)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_bd
      have hchoose_le : ((b.choose j : Nat) : ℝ) ≤ 2 ^ (a + b - j) := by
        have h1 : b.choose j ≤ 2 ^ b := by
          calc b.choose j ≤ ∑ i ∈ Finset.range (b + 1), b.choose i :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            _ = 2 ^ b := Nat.sum_range_choose b
        have h2 : (2 : Nat) ^ b ≤ 2 ^ (a + b - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast le_trans h1 h2
      have hpow_ge : (2 * κ / q₀) ^ (a + b - j) ≤ (2 * κ / q₀) ^ (ℓ + 1) := by
        refine pow_le_pow_of_le_one (by positivity) ?_ hgt
        exact (div_le_one hq₀).mpr hkq
      calc ((evt a b j).card : ℝ) / (Fintype.card Ω : ℝ)
          ≤ (pairs.card : ℝ) * q₀⁻¹ ^ (a + b - j) := hsum_bd
        _ ≤ (κ ^ (a + b - j) * ((b.choose j : Nat) : ℝ)) * q₀⁻¹ ^ (a + b - j) :=
            mul_le_mul_of_nonneg_right hpairs_le (pow_nonneg (inv_nonneg.mpr (le_of_lt hq₀)) _)
        _ ≤ (κ ^ (a + b - j) * 2 ^ (a + b - j)) * q₀⁻¹ ^ (a + b - j) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hchoose_le (pow_nonneg (by linarith) _))
              (pow_nonneg (inv_nonneg.mpr (le_of_lt hq₀)) _)
        _ = (2 * κ / q₀) ^ (a + b - j) := by
            rw [div_pow, mul_pow]; ring
        _ ≤ (2 * κ / q₀) ^ (ℓ + 1) := hpow_ge
    · have hemp : evt a b j = ∅ := by
        ext ω
        simp only [evt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists, not_and]
        intro A hA B hB hI hbig
        exfalso
        have hA' : A.card = a := (Finset.mem_filter.mp hA).2
        have hB' : B.card = b := (Finset.mem_filter.mp hB).2
        have hj1 : j ≤ a := hI ▸ hA' ▸ Finset.card_le_card Finset.inter_subset_left
        have hj2 : j ≤ b := hI ▸ hB' ▸ Finset.card_le_card Finset.inter_subset_right
        have hcard := Finset.card_union_add_card_inter A B
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hcard_all : ((Finset.univ.filter (fun ω =>
      ∃ A ∈ F₁, ∃ B ∈ F₂, ℓ < (A ∪ B).card ∧ A ∪ B ⊆ suppY ω)).card : ℝ) ≤
      ∑ a ∈ Finset.range (ℓ + 1), ∑ b ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (ℓ + 1),
        ((evt a b j).card : ℝ) := by
    have h1 : (Finset.univ.filter (fun ω =>
        ∃ A ∈ F₁, ∃ B ∈ F₂, ℓ < (A ∪ B).card ∧ A ∪ B ⊆ suppY ω)).card ≤
        ∑ a ∈ Finset.range (ℓ + 1), ∑ b ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (ℓ + 1),
          (evt a b j).card := by
      refine le_trans (Finset.card_le_card hsub_union) ?_
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a _ => ?_)
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun b _ => Finset.card_biUnion_le)
    exact_mod_cast h1
  calc ((Finset.univ.filter (fun ω =>
          ∃ A ∈ F₁, ∃ B ∈ F₂, ℓ < (A ∪ B).card ∧ A ∪ B ⊆ suppY ω)).card : ℝ) /
          (Fintype.card Ω : ℝ)
      ≤ (∑ a ∈ Finset.range (ℓ + 1), ∑ b ∈ Finset.range (ℓ + 1),
          ∑ j ∈ Finset.range (ℓ + 1), ((evt a b j).card : ℝ)) / (Fintype.card Ω : ℝ) :=
        div_le_div_of_nonneg_right hcard_all (le_of_lt hΩ_pos)
    _ = ∑ a ∈ Finset.range (ℓ + 1), ∑ b ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (ℓ + 1),
          ((evt a b j).card : ℝ) / (Fintype.card Ω : ℝ) := by
        simp_rw [Finset.sum_div]
    _ ≤ ∑ _a ∈ Finset.range (ℓ + 1), ∑ _b ∈ Finset.range (ℓ + 1), ∑ _j ∈ Finset.range (ℓ + 1),
          (2 * κ / q₀) ^ (ℓ + 1) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          Finset.sum_le_sum fun j hj => ?_
        exact hsum_single a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
          b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
          j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ((ℓ + 1 : Nat) : ℝ) ^ 3 * (2 * κ / q₀) ^ (ℓ + 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ## Section 3: Explicit `exp(n^{1/2 - o(1)})` Monotone Boolean Circuit Lower Bound -/

/-- Variable coordinate index `(i, a) ∈ Fin m × Fin q` encoded in `Fin (m * q)`. -/
def blockVar (m q : Nat) (i : Fin m) (a : Fin q) : Fin (m * q) :=
  ⟨i.val * q + a.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have ha : a.val < q := a.isLt
    calc i.val * q + a.val < i.val * q + q := Nat.add_lt_add_left ha _
      _ = (i.val + 1) * q := by rw [Nat.succ_mul]
      _ ≤ m * q := Nat.mul_le_mul_right q hi⟩

/-- `blockVar` is injective on `Fin m × Fin q`. -/
theorem blockVar_inj {m q : Nat} :
    Function.Injective (fun p : Fin m × Fin q => blockVar m q p.1 p.2) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
  have hv : i₁.val * q + a₁.val = i₂.val * q + a₂.val := congrArg Fin.val heq
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : i₁.val + 1 ≤ i₂.val := hlt
      nlinarith [a₁.isLt, a₂.isLt]
    · have : i₂.val + 1 ≤ i₁.val := hlt
      nlinarith [a₁.isLt, a₂.isLt]
  have ha : a₁.val = a₂.val := by
    rw [hi] at hv; exact Nat.add_left_cancel hv
  ext <;> assumption

/-- Evaluate a degree-`< k` polynomial represented by `c : Fin k → ZMod q` at `i : Fin m`. -/
def rsEval {m q k : Nat} (c : Fin k → ZMod q) (i : Fin m) : ZMod q :=
  ∑ d : Fin k, c d * ((i.val : ZMod q) ^ d.val)

/-- Boolean assignment induced by a Reed–Solomon codeword `c : Fin k → ZMod q`. -/
def rsAssign (m q k : Nat) [NeZero q] (c : Fin k → ZMod q) : Assignment (m * q) :=
  fun v => decide (∃ (i : Fin m) (a : Fin q), v = blockVar m q i a ∧ (a.val : ZMod q) = rsEval c i)

/-- Support subset corresponding to `rsAssign m q k c`. -/
def rsSupp (m q k : Nat) [NeZero q] (c : Fin k → ZMod q) : Finset (Fin (m * q)) :=
  Finset.univ.image (fun i : Fin m => blockVar m q i ⟨(rsEval c i).val, ZMod.val_lt _⟩)

private theorem rsAssign_true_iff {m q k : Nat} [NeZero q] (c : Fin k → ZMod q) (i : Fin m)
    (a : Fin q) :
    rsAssign m q k c (blockVar m q i a) = true ↔ (a.val : ZMod q) = rsEval c i := by
  simp only [rsAssign, decide_eq_true_eq]
  constructor
  · rintro ⟨i', a', heq, hval⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (blockVar_inj heq)
    exact hval
  · intro hval
    exact ⟨i, a, rfl, hval⟩

private theorem rsSupp_eq_boolSupp {m q k : Nat} [NeZero q] (c : Fin k → ZMod q) :
    boolSupp (rsAssign m q k c) = rsSupp m q k c := by
  ext v
  rw [mem_boolSupp]
  simp only [rsSupp, Finset.mem_image, Finset.mem_univ, true_and, rsAssign, decide_eq_true_eq]
  constructor
  · rintro ⟨i, a, rfl, ha⟩
    refine ⟨i, congrArg (blockVar m q i) ?_⟩
    apply Fin.ext
    have hz : (a.val : ZMod q).val = (rsEval c i).val := congrArg ZMod.val ha
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt] at hz
    exact hz.symm
  · rintro ⟨i, rfl⟩
    exact ⟨i, ⟨(rsEval c i).val, ZMod.val_lt _⟩, rfl, ZMod.natCast_zmod_val (rsEval c i)⟩

/-- Monotone Boolean predicate testing whether assignment `z : Assignment (m * q)` contains the
graph of at least one degree-`< k` Reed–Solomon polynomial over `ZMod q`. -/
def rsCodeContains (m q k : Nat) [NeZero q] (z : Assignment (m * q)) : Prop :=
  ∃ c : Fin k → ZMod q, ∀ i : Fin m,
    z (blockVar m q i ⟨(rsEval c i).val, ZMod.val_lt _⟩) = true

/-- Every `rsAssign m q k c` satisfies `rsCodeContains`. -/
theorem rsCodeContains_rsAssign {m q k : Nat} [NeZero q] (c : Fin k → ZMod q) :
    rsCodeContains m q k (rsAssign m q k c) :=
  ⟨c, fun i => (rsAssign_true_iff c i _).mpr (ZMod.natCast_zmod_val _)⟩

/-- Union bound over all `q^k` polynomials on `Bern(1/2)` inputs:
`Pr_{Bern(1/2)}[rsCodeContains m q k] ≤ q^k * (1/2)^m`. -/
theorem bernoulliProb_rsCodeContains_le {m q k : Nat} [NeZero q] :
    bernoulliProb (1 / 2 : ℝ) (rsCodeContains m q k) ≤ (q : ℝ) ^ k * (1 / 2 : ℝ) ^ m := by
  classical
  let E (c : Fin k → ZMod q) (W : Fin (m * q) → Bool) : Prop :=
    rsSupp m q k c ⊆ boolSupp W
  have himp : ∀ W, rsCodeContains m q k W →
      ∃ c ∈ (Finset.univ : Finset (Fin k → ZMod q)), E c W := by
    rintro W ⟨c, hc⟩
    refine ⟨c, Finset.mem_univ _, fun v hv => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_boolSupp W _).mpr (hc i)
  have hmono := bernoulliProb_mono (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) himp
  have hunion := bernoulliProb_exists_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (Finset.univ : Finset (Fin k → ZMod q)) E
  have hsingle : ∀ c : Fin k → ZMod q,
      bernoulliProb (1 / 2 : ℝ) (E c) = (1 / 2 : ℝ) ^ m := by
    intro c
    have hinj : Function.Injective (fun i : Fin m =>
        blockVar m q i ⟨(rsEval c i).val, ZMod.val_lt _⟩) := fun i₁ i₂ heq =>
      (Prod.mk.inj (blockVar_inj heq)).1
    have hcard : (rsSupp m q k c).card = m := by
      rw [rsSupp, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hpart := bernoulliProb_split_and (1 / 2 : ℝ) (rsSupp m q k c)
      (fun x => ∀ t, x t = true) (fun _ : {i // i ∉ rsSupp m q k c} → Bool => True)
    have heq_evt : E c = (fun W : Fin (m * q) → Bool =>
        (fun x : rsSupp m q k c → Bool => ∀ t, x t = true) (fun t => W t.1) ∧
        (fun _ : {i // i ∉ rsSupp m q k c} → Bool => True) (fun u => W u.1)) := by
      funext W
      exact propext ⟨fun h => ⟨fun t => (mem_boolSupp W t.1).mp (h t.2), trivial⟩,
        fun ⟨h, _⟩ v hv => (mem_boolSupp W v).mpr (h ⟨v, hv⟩)⟩
    rw [heq_evt, hpart, bernoulliProb_allTrue_eq_pow, bernoulliProb_true, mul_one, hcard]
  refine le_trans hmono (le_trans hunion ?_)
  simp_rw [hsingle]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  rfl

private theorem rsEval_surj_on_small {m q k : Nat} [Fact (Nat.Prime q)] (hmq : m ≤ q)
    (I : Finset (Fin m)) (hIk : I.card ≤ k) (vals : Fin m → ZMod q) :
    ∃ c : Fin k → ZMod q, ∀ i ∈ I, rsEval c i = vals i := by
  classical
  by_cases hI : I = ∅
  · subst hI
    exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hIne
  have hinj : ∀ a b : Fin m, (a.val : ZMod q) = (b.val : ZMod q) → a = b := by
    intro a b h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hmq),
      Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt hmq)] at hv
    exact Fin.ext hv
  let term (j : Fin m) : Polynomial (ZMod q) :=
    Polynomial.C (vals j) *
      ∏ u ∈ I.erase j,
        Polynomial.C ((j.val : ZMod q) - (u.val : ZMod q))⁻¹ *
          (Polynomial.X - Polynomial.C (u.val : ZMod q))
  let P : Polynomial (ZMod q) := ∑ j ∈ I, term j
  have hterm_deg : ∀ j ∈ I, (term j).natDegree ≤ I.card - 1 := by
    intro j hj
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ u ∈ I.erase j, (Polynomial.C ((j.val : ZMod q) - (u.val : ZMod q))⁻¹ *
            (Polynomial.X - Polynomial.C (u.val : ZMod q))).natDegree
        ≤ ∑ _u ∈ I.erase j, 1 := by
          refine Finset.sum_le_sum fun u _ => ?_
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact Polynomial.natDegree_X_sub_C_le _
      _ = (I.erase j).card := by simp
      _ = I.card - 1 := Finset.card_erase_of_mem hj
  have hdeg : P.natDegree < k := by
    have hP : P.natDegree ≤ I.card - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le I term hterm_deg
    omega
  refine ⟨fun d => P.coeff d.val, fun i hi => ?_⟩
  have heval_sum : rsEval (fun d : Fin k => P.coeff d.val) i =
      P.eval (i.val : ZMod q) := by
    rw [Polynomial.eval_eq_sum_range]
    unfold rsEval
    have hfin : (∑ j ∈ Finset.range k, P.coeff j * (i.val : ZMod q) ^ j) =
        ∑ d : Fin k, P.coeff d.val * (i.val : ZMod q) ^ d.val :=
      (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (i.val : ZMod q) ^ j) k).symm
    rw [← hfin]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hdeg)) ?_).symm
    intro j _ hjnot
    have hj_gt : P.natDegree < j := by
      simp only [Finset.mem_range, not_lt] at hjnot
      exact hjnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, zero_mul]
  rw [heval_sum]
  dsimp only [P]
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp only [term, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hprod1 : (∏ u ∈ I.erase i, ((i.val : ZMod q) - (u.val : ZMod q))⁻¹ *
        ((i.val : ZMod q) - (u.val : ZMod q))) = 1 := by
      refine Finset.prod_eq_one fun u hu => ?_
      have hne : u ≠ i := (Finset.mem_erase.mp hu).1
      have hdiff : (i.val : ZMod q) - (u.val : ZMod q) ≠ 0 := by
        intro h0
        apply hne
        exact (hinj _ _ (sub_eq_zero.mp h0)).symm
      exact inv_mul_cancel₀ hdiff
    rw [hprod1, mul_one]
  · intro j hj hji
    simp only [term, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have himem : i ∈ I.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
    have hprod0 : (∏ u ∈ I.erase j, ((j.val : ZMod q) - (u.val : ZMod q))⁻¹ *
        ((i.val : ZMod q) - (u.val : ZMod q))) = 0 :=
      Finset.prod_eq_zero himem (by simp)
    rw [hprod0, mul_zero]
  · intro hi'
    exact False.elim (hi' hi)

/-- Exact `k`-wise independence bias bound for `rsSupp m q k` over `Fin k → ZMod q`:
for every `S` of cardinality `≤ k`, at most a `q⁻¹ ^ S.card` fraction of degree-`< k` polynomials
contain `S`. -/
theorem rsSupp_kwise_bias {m q k : Nat} [Fact (Nat.Prime q)] (hmq : m ≤ q)
    (S : Finset (Fin (m * q))) (hSk : S.card ≤ k) :
    ((Finset.univ.filter (fun c : Fin k → ZMod q => S ⊆ rsSupp m q k c)).card : ℝ) /
      (Fintype.card (Fin k → ZMod q) : ℝ) ≤ (q : ℝ)⁻¹ ^ S.card := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hdom : 0 < Fintype.card (Fin k → ZMod q) := Fintype.card_pos
  by_cases hfunc : ∃ vals : Fin m → ZMod q,
      ∀ v ∈ S, ∃ i : Fin m, v = blockVar m q i ⟨(vals i).val, ZMod.val_lt _⟩
  · obtain ⟨vals, hvals⟩ := hfunc
    let I : Finset (Fin m) :=
      Finset.univ.filter (fun i => blockVar m q i ⟨(vals i).val, ZMod.val_lt _⟩ ∈ S)
    have hS_eq : S = I.image (fun i => blockVar m q i ⟨(vals i).val, ZMod.val_lt _⟩) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
      constructor
      · intro hv
        obtain ⟨i, rfl⟩ := hvals v hv
        exact ⟨i, hv, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    have hinj : Function.Injective (fun i : Fin m =>
        blockVar m q i ⟨(vals i).val, ZMod.val_lt _⟩) := by
      intro i₁ i₂ heq
      exact (Prod.mk.inj (blockVar_inj heq)).1
    have hSI : S.card = I.card := by rw [hS_eq, Finset.card_image_of_injective _ hinj]
    have hIk : I.card ≤ k := hSI ▸ hSk
    let evI : (Fin k → ZMod q) →ₗ[ZMod q] (I → ZMod q) :=
      { toFun := fun c i => rsEval c i.1
        map_add' := fun c₁ c₂ => by
          ext i
          simp [rsEval, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext i
          simp [rsEval, smul_eq_mul, mul_assoc, Finset.mul_sum] }
    have hev_surj : Function.Surjective evI := by
      intro w
      let w' : Fin m → ZMod q := fun i => if h : i ∈ I then w ⟨i, h⟩ else 0
      obtain ⟨c, hc⟩ := rsEval_surj_on_small hmq I hIk w'
      refine ⟨c, ?_⟩
      ext i
      simpa [evI, w'] using hc i.1 i.2
    let target : I → ZMod q := fun i => vals i.1
    have hfilt_eq : Finset.univ.filter (fun c : Fin k → ZMod q => S ⊆ rsSupp m q k c) =
        Finset.univ.filter (fun c : Fin k → ZMod q => evI c = target) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_eq, Finset.image_subset_iff]
      constructor
      · intro hc
        ext i
        obtain ⟨j, hj⟩ := Finset.mem_image.mp (hc i.1 i.2)
        have hpair := Prod.mk.inj (blockVar_inj hj.2)
        have hij : j = i.1 := hpair.1
        have hfv : (rsEval c j).val = (vals i.1).val := congrArg Fin.val hpair.2
        rw [hij] at hfv
        change rsEval c i.1 = vals i.1
        rw [← ZMod.natCast_zmod_val (rsEval c i.1), ← ZMod.natCast_zmod_val (vals i.1), hfv]
      · intro hc i hi
        have heq : rsEval c i = vals i := congrFun hc ⟨i, hi⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        congr 1
        exact Fin.ext (congrArg ZMod.val heq)
    have hfib_all : ∀ y : I → ZMod q,
        (Finset.univ.filter (fun c : Fin k → ZMod q => evI c = y)).card =
        (Finset.univ.filter (fun c : Fin k → ZMod q => evI c = 0)).card := by
      intro y
      obtain ⟨c₀, rfl⟩ := hev_surj y
      refine Finset.card_bij (fun c _ => c - c₀) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub] at hc ⊢
        rw [hc, sub_self]
      · intro c₁ _ c₂ _ h
        exact sub_left_inj.mp h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨k + c₀, ?_, add_sub_cancel_right k c₀⟩
        simp [map_add, hk]
    have hsum_part : ∑ y : I → ZMod q,
        (Finset.univ.filter (fun c : Fin k → ZMod q => evI c = y)).card =
        Fintype.card (Fin k → ZMod q) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext c
        simp
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        apply hne
        rw [← (Finset.mem_filter.mp hc1).2, (Finset.mem_filter.mp hc2).2]
    have hker_mul : Fintype.card (I → ZMod q) *
        (Finset.univ.filter (fun c : Fin k → ZMod q => evI c = target)).card =
        Fintype.card (Fin k → ZMod q) := by
      have hsum_c := hsum_part
      simp_rw [hfib_all] at hsum_c
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hfib_all target] at hsum_c
      exact hsum_c
    rw [hfilt_eq]
    have hcard_I : (Fintype.card (I → ZMod q) : ℝ) = (q : ℝ) ^ S.card := by
      rw [Fintype.card_fun, Fintype.card_coe, ZMod.card, hSI]
      push_cast
      rfl
    have hmul_real : ((Finset.univ.filter (fun c : Fin k → ZMod q => evI c = target)).card : ℝ) *
        (q : ℝ) ^ S.card = (Fintype.card (Fin k → ZMod q) : ℝ) := by
      rw [← hcard_I, mul_comm]
      exact_mod_cast hker_mul
    have hdiv_eq : ((Finset.univ.filter (fun c : Fin k → ZMod q => evI c = target)).card : ℝ) /
        (Fintype.card (Fin k → ZMod q) : ℝ) = (q : ℝ)⁻¹ ^ S.card := by
      have hdomR : (Fintype.card (Fin k → ZMod q) : ℝ) ≠ 0 := by exact_mod_cast hdom.ne'
      have hqpow : (q : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ hqpos.ne'
      rw [inv_pow, ← one_div, div_eq_div_iff hdomR hqpow, one_mul, hmul_real]
    exact le_of_eq hdiv_eq
  · have hemp : Finset.univ.filter (fun c : Fin k → ZMod q => S ⊆ rsSupp m q k c) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hS
      apply hfunc
      refine ⟨fun i => rsEval c i, fun v hv => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS hv)
      exact ⟨i, rfl⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private def approxBoolOfWire {N : Nat} (approxes : List (Finset (Finset (Fin N)))) :
    MonoWire N → Finset (Finset (Fin N))
  | .const false => ∅
  | .const true => {∅}
  | .var v => {{v}}
  | .gate idx => approxes.getD idx ∅

private def evalFamily {N : Nat} (F : Finset (Finset (Fin N))) (z : Assignment N) : Bool :=
  decide (∃ S ∈ F, S ⊆ boolSupp z)

private theorem approxBoolOfWire_width {N ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (approxes : List (Finset (Finset (Fin N))))
    (hw : ∀ F ∈ approxes, ∀ S ∈ F, S.card ≤ ℓ) (w : MonoWire N) :
    ∀ S ∈ approxBoolOfWire approxes w, S.card ≤ ℓ := by
  cases w with
  | const b =>
      cases b
      · intro S hS; exact False.elim (Finset.notMem_empty S hS)
      · intro S hS; rw [Finset.mem_singleton.mp hS]; simp
  | var v =>
      intro S hS; rw [Finset.mem_singleton.mp hS]; simpa using hℓ
  | gate idx =>
      by_cases hlt : idx < approxes.length
      · simp only [approxBoolOfWire, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          Option.getD_some]
        exact hw _ (List.getElem_mem hlt)
      · have hnone : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp only [approxBoolOfWire, List.getD_eq_getElem?_getD, hnone, Option.getD_none]
        intro S hS; exact False.elim (Finset.notMem_empty S hS)

private theorem approxBoolOfWire_pos {N : Nat} (approxes : List (Finset (Finset (Fin N))))
    (vals : List Bool) (z : Assignment N) (_hlen : vals.length = approxes.length)
    (hgate : ∀ i < vals.length,
      vals.getD i false = true → evalFamily (approxes.getD i ∅) z = true)
    (w : MonoWire N) :
    w.eval z vals = true → evalFamily (approxBoolOfWire approxes w) z = true := by
  cases w with
  | const b =>
      cases b <;> simp [MonoWire.eval, approxBoolOfWire, evalFamily]
  | var v =>
      intro hv
      simp only [MonoWire.eval] at hv
      exact decide_eq_true ⟨{v}, Finset.mem_singleton_self _,
        Finset.singleton_subset_iff.mpr ((mem_boolSupp z v).mpr hv)⟩
  | gate idx =>
      intro h
      by_cases hlt : idx < vals.length
      · exact hgate idx hlt h
      · have hnone : vals[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp [MonoWire.eval, List.getD_eq_getElem?_getD, hnone] at h

private theorem approxBoolOfWire_neg {N : Nat} (approxes : List (Finset (Finset (Fin N))))
    (vals : List Bool) (z : Assignment N) (hlen : vals.length = approxes.length)
    (hgate : ∀ i < vals.length,
      evalFamily (approxes.getD i ∅) z = true → vals.getD i false = true)
    (w : MonoWire N) :
    evalFamily (approxBoolOfWire approxes w) z = true → w.eval z vals = true := by
  cases w with
  | const b =>
      cases b
      · intro h
        obtain ⟨S, hS, _⟩ := of_decide_eq_true h
        exact False.elim (Finset.notMem_empty S hS)
      · intro _; rfl
  | var v =>
      intro h
      obtain ⟨S, hS, hSz⟩ := of_decide_eq_true h
      rw [Finset.mem_singleton.mp hS] at hSz
      exact (mem_boolSupp z v).mp (Finset.singleton_subset_iff.mp hSz)
  | gate idx =>
      intro h
      by_cases hlt : idx < vals.length
      · exact hgate idx hlt h
      · have hlt' : ¬ idx < approxes.length := by omega
        have hnone : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt')
        simp only [approxBoolOfWire, List.getD_eq_getElem?_getD, hnone, Option.getD_none,
          evalFamily] at h
        obtain ⟨S, hS, _⟩ := of_decide_eq_true h
        exact False.elim (Finset.notMem_empty S hS)

private theorem ckr_circuit_approx_inv {m q k ℓ : Nat} [Fact (Nat.Prime q)]
    (hmq : m ≤ q) (hℓ1 : 1 ≤ ℓ) (h2lk : 2 * ℓ ≤ k)
    {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hκ : 2 ≤ κ)
    (hκ_alwz : 262144 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / (1 / 2 : ℝ) ≤ κ)
    (hq_big : 2 * κ ≤ (q : ℝ)) :
    ∀ (gs : List (MonoGate (m * q))) (prev : List (Finset (Finset (Fin (m * q))))),
      (∀ F ∈ prev, (∀ S ∈ F, S.card ≤ ℓ) ∧ IsLayerSpreadFree F ℓ κ) →
      ∃ (res : List (Finset (Finset (Fin (m * q)))))
        (yesErr : Finset (Fin k → ZMod q)) (noErr : Finset (Fin (m * q) → Bool)),
        res.length = prev.length + gs.length ∧
        (∀ F ∈ res, (∀ S ∈ F, S.card ≤ ℓ) ∧ IsLayerSpreadFree F ℓ κ) ∧
        (yesErr.card : ℝ) / ((q : ℝ) ^ k) ≤
          (gs.length : ℝ) * (((ℓ + 1 : Nat) : ℝ) ^ 3 * (2 * κ / (q : ℝ)) ^ (ℓ + 1)) ∧
        bernoulliProb (1 / 2 : ℝ) (· ∈ noErr) ≤
          (gs.length : ℝ) * (((((ℓ + 1 : Nat) : ℝ) * κ ^ ℓ) ^ 2 + 1) * ε) ∧
        (∀ c : Fin k → ZMod q, c ∉ yesErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              vals.getD i false = true → evalFamily (prev.getD i ∅) (rsAssign m q k c) = true) →
            ∀ i < (evalMonoGates (rsAssign m q k c) gs vals).length,
              (evalMonoGates (rsAssign m q k c) gs vals).getD i false = true →
              evalFamily (res.getD i ∅) (rsAssign m q k c) = true) ∧
        (∀ z : Fin (m * q) → Bool, z ∉ noErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              evalFamily (prev.getD i ∅) z = true → vals.getD i false = true) →
            ∀ i < (evalMonoGates z gs vals).length,
              evalFamily (res.getD i ∅) z = true →
              (evalMonoGates z gs vals).getD i false = true) := by
  intro gs
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hΩpos : 0 < Fintype.card (Fin k → ZMod q) := Fintype.card_pos
  have hΩcard : (Fintype.card (Fin k → ZMod q) : ℝ) = (q : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; push_cast; rfl
  induction gs with
  | nil =>
      intro prev hprev
      refine ⟨prev, ∅, ∅, by simp, hprev, ?_, ?_, ?_, ?_⟩
      · simp
      · have h0 : bernoulliProb (1 / 2 : ℝ) (· ∈ (∅ : Finset (Fin (m * q) → Bool))) = 0 := by
          simp [bernoulliProb_false]
        rw [h0]
        positivity
      · intro c _ vals _ hinv i hi hv
        exact hinv i hi hv
      · intro z _ vals _ hinv i hi hv
        exact hinv i hi hv
  | cons g gs ih =>
      intro prev hprev
      classical
      let wL : MonoWire (m * q) := match g with | .and l _ => l | .or l _ => l
      let wR : MonoWire (m * q) := match g with | .and _ r => r | .or _ r => r
      have hsf_empty : IsLayerSpreadFree (∅ : Finset (Finset (Fin (m * q)))) ℓ κ := by
        intro a _ T
        rw [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        exact pow_nonneg (by linarith) _
      have hsf_sing : ∀ X : Finset (Fin (m * q)), IsLayerSpreadFree ({X} : Finset (Finset (Fin (m * q)))) ℓ κ := by
        intro X a _ T
        have hle : ((({X} : Finset (Finset (Fin (m * q)))).filter
            (fun S => S.card = a ∧ T ⊆ S)).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_filter_le _ _ |>.trans (by simp))
        exact le_trans hle (one_le_pow₀ (by linarith))
      have hwire_prop : ∀ w : MonoWire (m * q),
          (∀ S ∈ approxBoolOfWire prev w, S.card ≤ ℓ) ∧
            IsLayerSpreadFree (approxBoolOfWire prev w) ℓ κ := by
        intro w
        cases w with
        | const b =>
            cases b
            · exact ⟨fun _ h => False.elim (Finset.notMem_empty _ h), hsf_empty⟩
            · exact ⟨fun S h => by rw [Finset.mem_singleton.mp h]; simp, hsf_sing ∅⟩
        | var v =>
            exact ⟨fun S h => by rw [Finset.mem_singleton.mp h]; simpa using hℓ1, hsf_sing {v}⟩
        | gate idx =>
            by_cases hlt : idx < prev.length
            · simpa [approxBoolOfWire, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hlt] using hprev _ (List.getElem_mem hlt)
            · have hnone : prev[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
              simp only [approxBoolOfWire, List.getD_eq_getElem?_getD, hnone, Option.getD_none]
              exact ⟨fun _ h => False.elim (Finset.notMem_empty _ h), hsf_empty⟩
      obtain ⟨hL_len, hL_sf⟩ := hwire_prop wL
      obtain ⟨hR_len, hR_sf⟩ := hwire_prop wR
      let A := approxBoolOfWire prev wL
      let B := approxBoolOfWire prev wR
      let Mbound : ℝ := ((ℓ + 1 : Nat) : ℝ) * κ ^ ℓ
      have hA_card : (A.card : ℝ) ≤ Mbound := card_le_of_isLayerSpreadFree (by linarith) hL_len hL_sf
      have hB_card : (B.card : ℝ) ≤ Mbound := card_le_of_isLayerSpreadFree (by linarith) hR_len hR_sf
      have hgate_step : ∃ (F' : Finset (Finset (Fin (m * q))))
          (yStep : Finset (Fin k → ZMod q)) (nStep : Finset (Fin (m * q) → Bool)),
          (∀ S ∈ F', S.card ≤ ℓ) ∧ IsLayerSpreadFree F' ℓ κ ∧
          (yStep.card : ℝ) / ((q : ℝ) ^ k) ≤
            ((ℓ + 1 : Nat) : ℝ) ^ 3 * (2 * κ / (q : ℝ)) ^ (ℓ + 1) ∧
          bernoulliProb (1 / 2 : ℝ) (· ∈ nStep) ≤ (Mbound ^ 2 + 1) * ε ∧
          (∀ c : Fin k → ZMod q, c ∉ yStep →
            (match g with
             | .and _ _ => evalFamily A (rsAssign m q k c) && evalFamily B (rsAssign m q k c)
             | .or _ _ => evalFamily A (rsAssign m q k c) || evalFamily B (rsAssign m q k c)) = true →
            evalFamily F' (rsAssign m q k c) = true) ∧
          (∀ z : Fin (m * q) → Bool, z ∉ nStep →
            evalFamily F' z = true →
            (match g with
             | .and _ _ => evalFamily A z && evalFamily B z
             | .or _ _ => evalFamily A z || evalFamily B z) = true) := by
        cases g with
        | or l r =>
            let U := A ∪ B
            have hUlen : ∀ S ∈ U, S.card ≤ ℓ := fun S hS => by
              rcases Finset.mem_union.mp hS with h | h
              · exact hL_len S h
              · exact hR_len S h
            obtain ⟨F', hF'len, hF'sf, hF'mono, hF'err⟩ :=
              ckr_layerwise_spread_free_pluck hp0 hp1 hε0 hε1 hκ hκ_alwz U.card U (le_refl _) hUlen
            let nStep : Finset (Fin (m * q) → Bool) :=
              Finset.univ.filter (fun z => (∃ S' ∈ F', S' ⊆ boolSupp z) ∧ ¬ ∃ S ∈ U, S ⊆ boolSupp z)
            have hnStep_prob : bernoulliProb (1 / 2 : ℝ) (· ∈ nStep) ≤ (Mbound ^ 2 + 1) * ε := by
              have hprob_eq : bernoulliProb (1 / 2 : ℝ) (· ∈ nStep) =
                  bernoulliProb (1 / 2 : ℝ) (fun z =>
                    (∃ S' ∈ F', S' ⊆ boolSupp z) ∧ ¬ ∃ S ∈ U, S ⊆ boolSupp z) := by
                congr 1; ext z; simp [nStep]
              rw [hprob_eq]
              have hUcard : (U.card : ℝ) ≤ Mbound ^ 2 + 1 := by
                have hu : (U.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
                  exact_mod_cast Finset.card_union_le A B
                nlinarith [sq_nonneg (Mbound - 1)]
              exact le_trans hF'err (mul_le_mul_of_nonneg_right hUcard (le_of_lt hε0))
            refine ⟨F', ∅, nStep, hF'len, hF'sf, ?_, hnStep_prob, ?_, ?_⟩
            · simp; positivity
            · intro c _ hor
              have hUT : ∃ S ∈ U, S ⊆ boolSupp (rsAssign m q k c) := by
                rcases Bool.or_eq_true_iff.mp hor with h1 | h2
                · obtain ⟨S, hSA, hSc⟩ := of_decide_eq_true h1
                  exact ⟨S, Finset.mem_union_left B hSA, hSc⟩
                · obtain ⟨S, hSB, hSc⟩ := of_decide_eq_true h2
                  exact ⟨S, Finset.mem_union_right A hSB, hSc⟩
              exact decide_eq_true (hF'mono _ hUT)
            · intro z hz hF'z
              obtain ⟨S', hS', hS'z⟩ := of_decide_eq_true hF'z
              by_cases hU : ∃ S ∈ U, S ⊆ boolSupp z
              · obtain ⟨S, hSU, hSz⟩ := hU
                rcases Finset.mem_union.mp hSU with hSA | hSB
                · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true ⟨S, hSA, hSz⟩))
                · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true ⟨S, hSB, hSz⟩))
              · exfalso
                exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨S', hS', hS'z⟩, hU⟩)
        | and l r =>
            let W := (A ×ˢ B).image (fun pq => pq.1 ∪ pq.2)
            let Wsm := W.filter (·.card ≤ ℓ)
            have hWsmlen : ∀ S ∈ Wsm, S.card ≤ ℓ := fun S hS => (Finset.mem_filter.mp hS).2
            obtain ⟨F', hF'len, hF'sf, hF'mono, hF'err⟩ :=
              ckr_layerwise_spread_free_pluck hp0 hp1 hε0 hε1 hκ hκ_alwz Wsm.card Wsm (le_refl _) hWsmlen
            let yStep : Finset (Fin k → ZMod q) := Finset.univ.filter (fun c =>
              ∃ S₁ ∈ A, ∃ S₂ ∈ B, ℓ < (S₁ ∪ S₂).card ∧ S₁ ∪ S₂ ⊆ rsSupp m q k c)
            let nStep : Finset (Fin (m * q) → Bool) := Finset.univ.filter (fun z =>
              (∃ S' ∈ F', S' ⊆ boolSupp z) ∧ ¬ ∃ S ∈ Wsm, S ⊆ boolSupp z)
            have hyStep_prob : (yStep.card : ℝ) / ((q : ℝ) ^ k) ≤
                ((ℓ + 1 : Nat) : ℝ) ^ 3 * (2 * κ / (q : ℝ)) ^ (ℓ + 1) := by
              rw [← hΩcard]
              exact ckr_and_discard_error_le (by linarith) hqpos hq_big hL_len hR_len hL_sf hR_sf
                (rsSupp m q k) (fun S hS => rsSupp_kwise_bias hmq S (le_trans hS h2lk)) hΩpos
            have hnStep_prob : bernoulliProb (1 / 2 : ℝ) (· ∈ nStep) ≤ (Mbound ^ 2 + 1) * ε := by
              have hprob_eq : bernoulliProb (1 / 2 : ℝ) (· ∈ nStep) =
                  bernoulliProb (1 / 2 : ℝ) (fun z =>
                    (∃ S' ∈ F', S' ⊆ boolSupp z) ∧ ¬ ∃ S ∈ Wsm, S ⊆ boolSupp z) := by
                congr 1; ext z; simp [nStep]
              rw [hprob_eq]
              have hWcard : (Wsm.card : ℝ) ≤ Mbound ^ 2 + 1 := by
                have h1 : Wsm.card ≤ W.card := Finset.card_filter_le _ _
                have h2 : W.card ≤ A.card * B.card :=
                  Finset.card_image_le.trans (by rw [Finset.card_product])
                have h3 : (Wsm.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
                  exact_mod_cast le_trans h1 h2
                have h4 : (A.card : ℝ) * (B.card : ℝ) ≤ Mbound ^ 2 := by
                  rw [sq]
                  exact mul_le_mul hA_card hB_card (Nat.cast_nonneg _) (by positivity)
                linarith
              exact le_trans hF'err (mul_le_mul_of_nonneg_right hWcard (le_of_lt hε0))
            refine ⟨F', yStep, nStep, hF'len, hF'sf, hyStep_prob, hnStep_prob, ?_, ?_⟩
            · intro c hc hand
              have ⟨hAT, hBT⟩ := Bool.and_eq_true_iff.mp hand
              obtain ⟨S₁, hS₁, hS₁c⟩ := of_decide_eq_true hAT
              obtain ⟨S₂, hS₂, hS₂c⟩ := of_decide_eq_true hBT
              have hunion : S₁ ∪ S₂ ⊆ boolSupp (rsAssign m q k c) := Finset.union_subset hS₁c hS₂c
              by_cases hle : (S₁ ∪ S₂).card ≤ ℓ
              · exact decide_eq_true (hF'mono _ ⟨S₁ ∪ S₂,
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                    ⟨(S₁, S₂), Finset.mem_product.mpr ⟨hS₁, hS₂⟩, rfl⟩, hle⟩, hunion⟩)
              · exfalso
                rw [rsSupp_eq_boolSupp] at hunion
                exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S₁, hS₁, S₂, hS₂,
                  Nat.lt_of_not_ge hle, hunion⟩)
            · intro z hz hF'z
              obtain ⟨S', hS', hS'z⟩ := of_decide_eq_true hF'z
              by_cases hWsm : ∃ S ∈ Wsm, S ⊆ boolSupp z
              · obtain ⟨S, hSW, hSz⟩ := hWsm
                obtain ⟨⟨S₁, S₂⟩, hprod, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hSW).1
                have ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hprod
                exact Bool.and_eq_true_iff.mpr
                  ⟨decide_eq_true ⟨S₁, hS₁, Finset.Subset.trans Finset.subset_union_left hSz⟩,
                   decide_eq_true ⟨S₂, hS₂, Finset.Subset.trans Finset.subset_union_right hSz⟩⟩
              · exfalso
                exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨S', hS', hS'z⟩, hWsm⟩)
      obtain ⟨F', yStep, nStep, hF'len, hF'sf, hyStep_prob, hnStep_prob, hyStep_ok, hnStep_ok⟩ :=
        hgate_step
      let prev1 := prev ++ [F']
      have hprev1 : ∀ F ∈ prev1, (∀ S ∈ F, S.card ≤ ℓ) ∧ IsLayerSpreadFree F ℓ κ := by
        intro F hF
        rcases List.mem_append.mp hF with h | h
        · exact hprev F h
        · rw [List.mem_singleton.mp h]; exact ⟨hF'len, hF'sf⟩
      obtain ⟨res, yRest, nRest, hlen, hresProp, hyRest_prob, hnRest_prob, hyRest_ok, hnRest_ok⟩ :=
        ih prev1 hprev1
      refine ⟨res, yStep ∪ yRest, nStep ∪ nRest, ?_, hresProp, ?_, ?_, ?_, ?_⟩
      · simp only [prev1, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · have hcardU : ((yStep ∪ yRest).card : ℝ) ≤ (yStep.card : ℝ) + (yRest.card : ℝ) := by
          exact_mod_cast Finset.card_union_le yStep yRest
        have hdivU : ((yStep ∪ yRest).card : ℝ) / ((q : ℝ) ^ k) ≤
            (yStep.card : ℝ) / ((q : ℝ) ^ k) + (yRest.card : ℝ) / ((q : ℝ) ^ k) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hcardU (by positivity)
        have hlen_c : ((gs.length + 1 : Nat) : ℝ) = 1 + (gs.length : ℝ) := by
          push_cast; ring
        simp only [List.length_cons]
        rw [hlen_c, add_mul, one_mul]
        exact le_trans hdivU (add_le_add hyStep_prob hyRest_prob)
      · have hprobU : bernoulliProb (1 / 2 : ℝ) (· ∈ nStep ∪ nRest) ≤
            bernoulliProb (1 / 2 : ℝ) (· ∈ nStep) + bernoulliProb (1 / 2 : ℝ) (· ∈ nRest) := by
          have heq : (fun z : Fin (m * q) → Bool => z ∈ nStep ∪ nRest) =
              (fun z => z ∈ nStep ∨ z ∈ nRest) := by
            funext z; simp
          rw [heq]
          exact bernoulliProb_or_le (by positivity) hp1 _ _
        have hlen_c : ((gs.length + 1 : Nat) : ℝ) = 1 + (gs.length : ℝ) := by
          push_cast; ring
        simp only [List.length_cons]
        rw [hlen_c, add_mul, one_mul]
        exact le_trans hprobU (add_le_add hnStep_prob hnRest_prob)
      · intro c hc vals hvalsLen hinv
        have hcyStep : c ∉ yStep := fun h => hc (Finset.mem_union_left yRest h)
        have hcyRest : c ∉ yRest := fun h => hc (Finset.mem_union_right yStep h)
        have hstep_ok : ∀ i < (vals ++ [g.eval (rsAssign m q k c) vals]).length,
            (vals ++ [g.eval (rsAssign m q k c) vals]).getD i false = true →
            evalFamily (prev1.getD i ∅) (rsAssign m q k c) = true := by
          intro i hi hval
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hval ⊢
            exact hinv i hlt hval
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hval
            rw [List.getD_eq_getElem?_getD, hvalsLen]
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            apply hyStep_ok c hcyStep
            cases g with
            | and l r =>
                dsimp only [MonoGate.eval] at hval
                have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hval
                exact Bool.and_eq_true_iff.mpr
                  ⟨approxBoolOfWire_pos prev vals (rsAssign m q k c) hvalsLen hinv l h1,
                   approxBoolOfWire_pos prev vals (rsAssign m q k c) hvalsLen hinv r h2⟩
            | or l r =>
                dsimp only [MonoGate.eval] at hval
                rcases Bool.or_eq_true_iff.mp hval with h1 | h2
                · exact Bool.or_eq_true_iff.mpr
                    (Or.inl (approxBoolOfWire_pos prev vals (rsAssign m q k c) hvalsLen hinv l h1))
                · exact Bool.or_eq_true_iff.mpr
                    (Or.inr (approxBoolOfWire_pos prev vals (rsAssign m q k c) hvalsLen hinv r h2))
        exact hyRest_ok c hcyRest (vals ++ [g.eval (rsAssign m q k c) vals])
          (by simp [prev1, hvalsLen]) hstep_ok
      · intro z hz vals hvalsLen hinv
        have hznStep : z ∉ nStep := fun h => hz (Finset.mem_union_left nRest h)
        have hznRest : z ∉ nRest := fun h => hz (Finset.mem_union_right nStep h)
        have hstep_ok : ∀ i < (vals ++ [g.eval z vals]).length,
            evalFamily (prev1.getD i ∅) z = true →
            (vals ++ [g.eval z vals]).getD i false = true := by
          intro i hi hzF
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hzF ⊢
            exact hinv i hlt hzF
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, hvalsLen] at hzF
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some] at hzF
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hcomb := hnStep_ok z hznStep hzF
            cases g with
            | and l r =>
                have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcomb
                exact Bool.and_eq_true_iff.mpr
                  ⟨approxBoolOfWire_neg prev vals z hvalsLen hinv l h1,
                   approxBoolOfWire_neg prev vals z hvalsLen hinv r h2⟩
            | or l r =>
                rcases Bool.or_eq_true_iff.mp hcomb with h1 | h2
                · exact Bool.or_eq_true_iff.mpr
                    (Or.inl (approxBoolOfWire_neg prev vals z hvalsLen hinv l h1))
                · exact Bool.or_eq_true_iff.mpr
                    (Or.inr (approxBoolOfWire_neg prev vals z hvalsLen hinv r h2))
        exact hnRest_ok z hznRest (vals ++ [g.eval z vals])
          (by simp [prev1, hvalsLen]) hstep_ok

/-- Explicit robust-sunflower spread threshold parameter `κ(t) = 2^25 * t * (Nat.log 2 (t + 2) + 30)`
for the `exp(n^{1/2 - o(1)})` monotone Boolean circuit lower bound. -/
def ckrKappa (t : Nat) : Nat :=
  2 ^ 25 * t * (Nat.log 2 (t + 2) + 30)

private theorem ckrKappa_lt_pow (t : Nat) :
    ckrKappa t < 2 ^ (2 * Nat.log 2 (t + 2) + 32) := by
  dsimp [ckrKappa]
  have ht_lt : t < 2 ^ (Nat.log 2 (t + 2) + 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 2)
    omega
  have hl_lt : Nat.log 2 (t + 2) + 30 < 2 ^ (Nat.log 2 (t + 2) + 6) := by
    have h2 : Nat.log 2 (t + 2) < 2 ^ (Nat.log 2 (t + 2)) := Nat.lt_pow_self (by norm_num)
    have h3 : 2 ^ (Nat.log 2 (t + 2) + 6) = 64 * 2 ^ (Nat.log 2 (t + 2)) := by
      rw [pow_add, mul_comm]; norm_num
    have h4 : 1 ≤ 2 ^ (Nat.log 2 (t + 2)) := Nat.one_le_two_pow
    omega
  calc 2 ^ 25 * t * (Nat.log 2 (t + 2) + 30)
      < 2 ^ 25 * 2 ^ (Nat.log 2 (t + 2) + 1) * 2 ^ (Nat.log 2 (t + 2) + 6) := by gcongr
    _ = 2 ^ (2 * Nat.log 2 (t + 2) + 32) := by ring

/-- Non-vacuous existence of prime block width `q` and block count `m` (`N = m * q = O(t^2 log^2 t)`)
satisfying all hypotheses of `ckr_hr_reed_solomon_exp_sqrt_lb`. -/
theorem ckr_hr_exists_prime_params {t : Nat} (ht : 2 ≤ t) :
    ∃ q m : Nat, Nat.Prime q ∧
      16 * ckrKappa t ≤ q ∧
      q ≤ 32 * ckrKappa t ∧
      m = 4 * t * (Nat.log 2 q + 1) + t + 6 ∧
      m ≤ q := by
  let M := 16 * ckrKappa t
  have hM : M ≠ 0 := by
    dsimp [M, ckrKappa]
    have : 0 < Nat.log 2 (t + 2) + 30 := by omega
    positivity
  obtain ⟨q, hqprime, hMq, hqM2⟩ := Nat.exists_prime_lt_and_le_two_mul M hM
  let m := 4 * t * (Nat.log 2 q + 1) + t + 6
  have hlogq : Nat.log 2 q ≤ 2 * Nat.log 2 (t + 2) + 37 := by
    have hk := ckrKappa_lt_pow t
    have hM2 : 2 * M = 32 * ckrKappa t := by dsimp [M]; ring
    have hpow : 32 * 2 ^ (2 * Nat.log 2 (t + 2) + 32) = 2 ^ (2 * Nat.log 2 (t + 2) + 37) := by
      calc 32 * 2 ^ (2 * Nat.log 2 (t + 2) + 32)
          = 2 ^ 5 * 2 ^ (2 * Nat.log 2 (t + 2) + 32) := by norm_num
        _ = 2 ^ (2 * Nat.log 2 (t + 2) + 37) := by rw [← pow_add]; congr 1; omega
    have h1 : q ≤ 32 * ckrKappa t := hM2 ▸ hqM2
    have h2 : 32 * ckrKappa t < 32 * 2 ^ (2 * Nat.log 2 (t + 2) + 32) :=
      Nat.mul_lt_mul_of_pos_left hk (by norm_num)
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow hqprime.ne_zero (lt_of_le_of_lt h1 (hpow ▸ h2)))
  have hm_le_q : m ≤ q := by
    have hlog1 : Nat.log 2 q + 1 ≤ 2 * Nat.log 2 (t + 2) + 38 := by omega
    have h1 : m ≤ 4 * t * (2 * Nat.log 2 (t + 2) + 38) + t + 6 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * t) hlog1) t) 6
    have hL : ∀ L : Nat, 4 * t * (2 * L + 38) + t + 6 ≤ 536870912 * t * (L + 30) := fun L => by
      nlinarith [ht]
    have h3 : 536870912 * t * (Nat.log 2 (t + 2) + 30) = M := by dsimp [M, ckrKappa]; ring
    exact le_trans h1 (le_trans (h3 ▸ hL (Nat.log 2 (t + 2))) (le_of_lt hMq))
  have hq32 : q ≤ 32 * ckrKappa t := le_trans hqM2 (le_of_eq (by dsimp [M]; ring))
  exact ⟨q, m, hqprime, le_of_lt hMq, hq32, rfl, hm_le_q⟩

private theorem nat_log_t_add_two_le_t {t : Nat} (ht : 2 ≤ t) : Nat.log 2 (t + 2) ≤ t := by
  by_cases ht2 : t = 2
  · subst ht2; decide
  · have hpow : ∀ u : Nat, 3 ≤ u → u + 2 < 2 ^ u := fun u hu =>
      Nat.le_induction (by norm_num) (fun k hk ih => by rw [pow_succ']; omega) u hu
    exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) (hpow t (by omega)))

/-- **CKR '22 / Harnik–Raz '00 `exp(n^{1/2 - o(1)})` Monotone Boolean Circuit Lower Bound
(`ckr_hr_reed_solomon_exp_sqrt_lb`):**
For every `t ≥ 2`, prime `q ≥ 16 * ckrKappa t` with `m = 4 * t * (Nat.log 2 q + 1) + t + 6 ≤ q`
(`N = m * q = O(t^2 * log^2 N)` variables, so `t = Ω(N^{1/2} / log N)`), every `MonotoneCircuit (m * q)`
separating Reed–Solomon codewords `rsAssign m q (2 * t)` from `Bern(1/2)` (accepting all
codewords and accepting with false-positive rate `≤ 2^{-(t+2)}` on `Bern(1/2)`) MUST have size at
least `2 ^ t`. -/
theorem ckr_hr_reed_solomon_exp_sqrt_lb {t q m : Nat} (ht : 2 ≤ t)
    [Fact (Nat.Prime q)] (hq : 16 * ckrKappa t ≤ q)
    (_hm : m = 4 * t * (Nat.log 2 q + 1) + t + 6) (hmq : m ≤ q)
    {C : MonotoneCircuit (m * q)}
    (hpos : ∀ c : Fin (2 * t) → ZMod q, C.eval (rsAssign m q (2 * t) c) = true)
    (hneg : bernoulliProb (1 / 2 : ℝ) (fun z => C.eval z = true) ≤ (1 / 2 : ℝ) ^ (t + 2)) :
    2 ^ t ≤ C.size := by
  by_contra hlt; push Not at hlt
  let E_pow := 4 * t * Nat.log 2 (t + 2) + 70 * t + 20
  let ε : ℝ := (1 / 2 : ℝ) ^ E_pow
  let κ : ℝ := (ckrKappa t : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hκ2 : 2 ≤ κ := by
    dsimp [κ]
    have hlog : 1 ≤ Nat.log 2 (t + 2) + 30 := by omega
    have hck : 2 ≤ ckrKappa t := by dsimp [ckrKappa]; nlinarith [ht, hlog]
    exact_mod_cast hck
  have hκ_alwz : 262144 * (Real.log (((t + 1 : Nat) : ℝ) / ε) + 1) / (1 / 2 : ℝ) ≤ κ := by
    have hlog_bound : Real.log (((t + 1 : Nat) : ℝ) / ε) ≤
        ((Nat.log 2 (t + 1) + 1 + E_pow : Nat) : ℝ) := by
      have hdiv : ((t + 1 : Nat) : ℝ) / ε = ((t + 1 : Nat) : ℝ) * (2 : ℝ) ^ E_pow := by
        simp only [ε, one_div, inv_pow, div_inv_eq_mul]
      have hpow_t : ((t + 1 : Nat) : ℝ) * (2 : ℝ) ^ E_pow ≤
          (2 : ℝ) ^ (Nat.log 2 (t + 1) + 1 + E_pow) := by
        rw [pow_add (2 : ℝ) (Nat.log 2 (t + 1) + 1) E_pow]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 1)))
          (by positivity)
      have hlex : Real.log (((t + 1 : Nat) : ℝ) / ε) ≤
          Real.log ((2 : ℝ) ^ (Nat.log 2 (t + 1) + 1 + E_pow)) := by
        rw [hdiv]; exact Real.log_le_log (by positivity) hpow_t
      refine le_trans hlex ?_
      rw [Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (t + 1) + 1 + E_pow)]
    have hnat : 524288 * (Nat.log 2 (t + 1) + 1 + E_pow + 1) ≤ ckrKappa t := by
      dsimp [E_pow, ckrKappa]
      have hl : Nat.log 2 (t + 1) ≤ t * Nat.log 2 (t + 2) :=
        le_trans (Nat.log_mono_right (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
      nlinarith
    have hreal : (524288 : ℝ) * (((Nat.log 2 (t + 1) + 1 + E_pow : Nat) : ℝ) + 1) ≤ κ := by
      dsimp [κ]; exact_mod_cast hnat
    have hdiv2 : 262144 * (Real.log (((t + 1 : Nat) : ℝ) / ε) + 1) / (1 / 2 : ℝ) =
        524288 * (Real.log (((t + 1 : Nat) : ℝ) / ε) + 1) := by ring
    rw [hdiv2]; linarith
  have hq_big : 2 * κ ≤ (q : ℝ) := by dsimp [κ]; exact_mod_cast (by omega : 2 * ckrKappa t ≤ q)
  obtain ⟨res, yesErr, noErr, hresLen, hresProp, hyesProb, hnoProb, hyesInv, hnoInv⟩ :=
    ckr_circuit_approx_inv hmq (by omega : 1 ≤ t) (le_refl (2 * t)) hε0 hε1 hκ2 hκ_alwz hq_big
      C.gates [] (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add] at hresLen
  let Fout := approxBoolOfWire res C.output
  have hyes_lt : (yesErr.card : ℝ) / ((q : ℝ) ^ (2 * t)) < 1 := by
    have hq16 : (16 : ℝ) * κ ≤ (q : ℝ) := by dsimp only [κ]; exact_mod_cast hq
    have hratio : 2 * κ / (q : ℝ) ≤ 1 / 8 := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
      rw [div_le_iff₀ hqpos]; linarith
    have hpow_r : (2 * κ / (q : ℝ)) ^ (t + 1) ≤ (1 / 8 : ℝ) ^ (t + 1) :=
      pow_le_pow_left₀ (by positivity) hratio _
    have hcubic : (((t + 1 : Nat) : ℝ) ^ 3) ≤ 8 * (4 : ℝ) ^ t := by
      have hbase : ∀ u : Nat, 2 ≤ u → (u + 1) ^ 3 ≤ 8 * 4 ^ u := fun u hu =>
        Nat.le_induction (by norm_num) (fun u hu' ih => by
          have h4 : 8 * 4 ^ (u + 1) = 4 * (8 * 4 ^ u) := by rw [pow_succ']; ring
          have hu2 : 4 ≤ u * u := by nlinarith
          have hu3 : 8 ≤ u * u * u := by nlinarith
          have hpoly : (u + 1 + 1) ^ 3 ≤ 4 * (u + 1) ^ 3 := by nlinarith
          exact le_trans hpoly (h4 ▸ Nat.mul_le_mul_left 4 ih)) u hu
      exact_mod_cast hbase t ht
    have hterm_le : ((t + 1 : Nat) : ℝ) ^ 3 * (2 * κ / (q : ℝ)) ^ (t + 1) ≤ (1 / 2 : ℝ) ^ t := by
      have h8 : (1 / 8 : ℝ) ^ (t + 1) = (1 / 2 : ℝ) ^ (3 * t + 3) := by
        rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_add, mul_one]
      have h4 : (8 : ℝ) * (4 : ℝ) ^ t = (2 : ℝ) ^ (2 * t + 3) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
          ← pow_mul, ← pow_add, add_comm]
      have hcan : (2 : ℝ) ^ (2 * t + 3) * (1 / 2 : ℝ) ^ (2 * t + 3) = 1 := by rw [← mul_pow]; norm_num
      calc (((t + 1 : Nat) : ℝ) ^ 3) * (2 * κ / (q : ℝ)) ^ (t + 1)
          ≤ (8 * (4 : ℝ) ^ t) * (1 / 8 : ℝ) ^ (t + 1) := mul_le_mul hcubic hpow_r (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * t + 3) * (1 / 2 : ℝ) ^ (3 * t + 3) := by rw [h4, h8]
        _ = (2 : ℝ) ^ (2 * t + 3) * ((1 / 2 : ℝ) ^ (2 * t + 3) * (1 / 2 : ℝ) ^ t) := by
            rw [← pow_add (1 / 2 : ℝ)]; congr 2; omega
        _ = (1 / 2 : ℝ) ^ t := by rw [← mul_assoc, hcan, one_mul]
    have hCsize : (C.size : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast hlt
    have hrhs : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
    have h2t : (0 : ℝ) < (1 / 2 : ℝ) ^ t := pow_pos (by norm_num) t
    have h1 : (C.size : ℝ) * (1 / 2 : ℝ) ^ t < 1 := by
      calc (C.size : ℝ) * (1 / 2 : ℝ) ^ t
          < (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t := mul_lt_mul_of_pos_right hCsize h2t
        _ = 1 := hrhs
    exact lt_of_le_of_lt hyesProb
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _)) h1)
  have hyes_exists : ∃ c : Fin (2 * t) → ZMod q, c ∉ yesErr := by
    by_contra hall; push Not at hall
    have hcard_eq : (yesErr.card : ℝ) = (q : ℝ) ^ (2 * t) := by
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]; push_cast; rfl
    have hqpow : (0 : ℝ) < (q : ℝ) ^ (2 * t) := by
      have : 0 < q := (Fact.out : Nat.Prime q).pos; positivity
    rw [hcard_eq, div_self hqpow.ne'] at hyes_lt; linarith
  obtain ⟨c₀, hc₀⟩ := hyes_exists
  have hvals_len : (evalMonoGates (rsAssign m q (2 * t) c₀) C.gates []).length = res.length := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
  have hFout_true : evalFamily Fout (rsAssign m q (2 * t) c₀) = true := by
    have hgate_ok := hyesInv c₀ hc₀ [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    exact approxBoolOfWire_pos res (evalMonoGates (rsAssign m q (2 * t) c₀) C.gates [])
      (rsAssign m q (2 * t) c₀) hvals_len hgate_ok C.output (hpos c₀)
  obtain ⟨S₀, hS₀mem, _⟩ := of_decide_eq_true hFout_true
  have hS₀len : S₀.card ≤ t :=
    approxBoolOfWire_width (by omega) res (fun F hF => (hresProp F hF).1) C.output S₀ hS₀mem
  have hS₀_prob : (1 / 2 : ℝ) ^ t ≤ bernoulliProb (1 / 2 : ℝ) (fun z => evalFamily Fout z = true) := by
    have h1 : bernoulliProb (1 / 2 : ℝ) (fun z => S₀ ⊆ boolSupp z) ≤
        bernoulliProb (1 / 2 : ℝ) (fun z => evalFamily Fout z = true) :=
      bernoulliProb_mono (by norm_num) (by norm_num) (fun z hz =>
        decide_eq_true (⟨S₀, hS₀mem, hz⟩ : ∃ S ∈ Fout, S ⊆ boolSupp z))
    have hpow : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ S₀.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hS₀len
    have hsplit : bernoulliProb (1 / 2 : ℝ) (fun z => S₀ ⊆ boolSupp z) = (1 / 2 : ℝ) ^ S₀.card := by
      have heq_evt : (fun W : Fin (m * q) → Bool => S₀ ⊆ boolSupp W) = (fun W : Fin (m * q) → Bool =>
          (fun x : S₀ → Bool => ∀ s, x s = true) (fun s => W s.1) ∧
          (fun _ : {i // i ∉ S₀} → Bool => True) (fun u => W u.1)) := by
        funext W; simp [Finset.subset_iff, mem_boolSupp]
      have hsp := bernoulliProb_split_and (1 / 2 : ℝ) S₀
        (fun x : S₀ → Bool => ∀ s, x s = true) (fun _ : {i // i ∉ S₀} → Bool => True)
      rw [bernoulliProb_allTrue_eq_pow, bernoulliProb_true, mul_one] at hsp
      rw [heq_evt]; exact hsp
    linarith
  have hno_lt : bernoulliProb (1 / 2 : ℝ) (· ∈ noErr) < (1 / 2 : ℝ) ^ (t + 2) := by
    have hMbound : (((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2 + 1 <
        (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 6) := by
      have ht1_lt : ((t + 1 : Nat) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (t + 2) + 1) := by
        have hlt_n : t + 1 < 2 ^ (Nat.log 2 (t + 2) + 1) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 2); omega
        exact_mod_cast hlt_n
      have hκ_lt : κ < (2 : ℝ) ^ (2 * Nat.log 2 (t + 2) + 32) := by
        have hlt_r : ((ckrKappa t : Nat) : ℝ) < ((2 ^ (2 * Nat.log 2 (t + 2) + 32) : Nat) : ℝ) :=
          Nat.cast_lt.mpr (ckrKappa_lt_pow t)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlt_r
      have hκ0 : 0 ≤ κ := by linarith
      have hprod_lt : ((t + 1 : Nat) : ℝ) * κ ^ t <
          (2 : ℝ) ^ (Nat.log 2 (t + 2) + 1) * ((2 : ℝ) ^ (2 * Nat.log 2 (t + 2) + 32)) ^ t :=
        mul_lt_mul' (le_of_lt ht1_lt) (pow_lt_pow_left₀ hκ_lt hκ0 (by omega))
          (pow_nonneg hκ0 t) (pow_pos (by norm_num) _)
      have hlog_le_t : Nat.log 2 (t + 2) ≤ t := nat_log_t_add_two_le_t ht
      have hsq_lt : (((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2 <
          (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 5) := by
        have hpow_eq : ((2 : ℝ) ^ (Nat.log 2 (t + 2) + 1) *
            ((2 : ℝ) ^ (2 * Nat.log 2 (t + 2) + 32)) ^ t) ^ 2 =
            (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 64 * t + 2 * Nat.log 2 (t + 2) + 2) := by
          simp only [mul_pow, ← pow_mul, ← pow_add]; congr 1; ring
        have hexp : 4 * t * Nat.log 2 (t + 2) + 64 * t + 2 * Nat.log 2 (t + 2) + 2 ≤
            4 * t * Nat.log 2 (t + 2) + 67 * t + 5 := by omega
        calc (((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2
            < ((2 : ℝ) ^ (Nat.log 2 (t + 2) + 1) *
                ((2 : ℝ) ^ (2 * Nat.log 2 (t + 2) + 32)) ^ t) ^ 2 :=
              sq_lt_sq' (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (t + 1)) (pow_nonneg hκ0 t)])
                hprod_lt
          _ = (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 64 * t + 2 * Nat.log 2 (t + 2) + 2) := hpow_eq
          _ ≤ (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 5) :=
              pow_le_pow_right₀ (by norm_num) hexp
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 5) :=
        one_le_pow₀ (by norm_num)
      have hsum : (((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2 + 1 <
          2 * (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 5) := by linarith
      rwa [show 2 * (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 5) =
          (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 6) by rw [← pow_succ']] at hsum
    have hCsize : (C.size : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast hlt
    have hprod : (C.size : ℝ) * ((((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2 + 1) <
        (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 68 * t + 6) := by
      have hκ0 : 0 ≤ κ := by linarith
      calc (C.size : ℝ) * ((((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2 + 1)
          < (2 : ℝ) ^ t * (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 67 * t + 6) :=
            mul_lt_mul' (le_of_lt hCsize) hMbound
              (add_nonneg (sq_nonneg _) zero_le_one) (pow_pos (by norm_num) _)
        _ = (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 68 * t + 6) := by
            rw [← pow_add]; congr 1; ring
    have heps_cancel : (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 68 * t + 6) * ε =
        (1 / 2 : ℝ) ^ (2 * t + 14) := by
      dsimp [ε, E_pow]
      have hsplit : 4 * t * Nat.log 2 (t + 2) + 70 * t + 20 =
          (4 * t * Nat.log 2 (t + 2) + 68 * t + 6) + (2 * t + 14) := by ring
      rw [hsplit, pow_add (1 / 2 : ℝ), ← mul_assoc]
      have hcan : (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 68 * t + 6) *
          (1 / 2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 68 * t + 6) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hcan, one_mul]
    have hle_final : (1 / 2 : ℝ) ^ (2 * t + 14) ≤ (1 / 2 : ℝ) ^ (t + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc bernoulliProb (1 / 2 : ℝ) (· ∈ noErr)
        ≤ (C.size : ℝ) * (((((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2 + 1) * ε) := hnoProb
      _ = ((C.size : ℝ) * ((((t + 1 : Nat) : ℝ) * κ ^ t) ^ 2 + 1)) * ε := by ring
      _ < (2 : ℝ) ^ (4 * t * Nat.log 2 (t + 2) + 68 * t + 6) * ε :=
          mul_lt_mul_of_pos_right hprod hε0
      _ = (1 / 2 : ℝ) ^ (2 * t + 14) := heps_cancel
      _ ≤ (1 / 2 : ℝ) ^ (t + 2) := hle_final
  have hFout_ub : bernoulliProb (1 / 2 : ℝ) (fun z => evalFamily Fout z = true) ≤
      bernoulliProb (1 / 2 : ℝ) (fun z => C.eval z = true) +
      bernoulliProb (1 / 2 : ℝ) (· ∈ noErr) := by
    have himp : ∀ z : Fin (m * q) → Bool, evalFamily Fout z = true →
        (C.eval z = true ∨ z ∈ noErr) := by
      intro z hz
      by_cases hzn : z ∈ noErr
      · exact Or.inr hzn
      · left
        have hvl : (evalMonoGates z C.gates []).length = res.length := by
          rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
        have hgate_ok := hnoInv z hzn [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
        exact approxBoolOfWire_neg res (evalMonoGates z C.gates []) z hvl hgate_ok C.output hz
    exact le_trans (bernoulliProb_mono (by norm_num) (by norm_num) himp)
      (bernoulliProb_or_le (by norm_num) (by norm_num) _ _)
  have hsum_half : (1 / 2 : ℝ) ^ (t + 2) + (1 / 2 : ℝ) ^ (t + 2) = (1 / 2 : ℝ) ^ (t + 1) := by
    ring
  have hhalf_lt : (1 / 2 : ℝ) ^ (t + 1) < (1 / 2 : ℝ) ^ t := by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t]
  linarith

/-! ## Section 4: Explicit `exp(Ω(n))` Monotone Arithmetic Circuit Lower Bound -/

/-- Encode `(i, b) ∈ Fin (m + 1) × Bool` into variable index `Fin (2 * (m + 1))`. -/
def quadBoolVar (m : Nat) (i : Fin (m + 1)) (b : Bool) : Fin (2 * (m + 1)) :=
  ⟨2 * i.val + if b then 1 else 0, by have := i.isLt; cases b <;> simp <;> omega⟩

/-- Monomial associated with bit assignment `v : Fin (m + 1) → Bool`. -/
def quadMonomial (m : Nat) (v : Fin (m + 1) → Bool) : Monomial (2 * (m + 1)) :=
  ⟨fun idx => if idx = quadBoolVar m ⟨idx.val / 2, by omega⟩ (v ⟨idx.val / 2, by omega⟩) then 1 else 0⟩

/-- Explicit quadratic parity over the edges of `explicitMGTGraph m` evaluated on `x : Fin m → Bool`. -/
def expanderQuadParity (m : Nat) (x : Fin m → Bool) : Bool :=
  decide ((∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m =>
    p.1.val < p.2.val ∧ (explicitMGTGraph m).adj p.1 p.2 = true),
    if x p.1 && x p.2 then (1 : ZMod 2) else 0) = 1)

/-- Full bit assignment extending `x : Fin m → Bool` by coordinate `0 = expanderQuadParity m x`. -/
def expanderQuadFullAssign (m : Nat) (x : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cases (expanderQuadParity m x) x

/-- Explicit degree-`(m + 1)` multilinear polynomial family `expanderQuadFamily` in `N = 2 * (m + 1)`
variables whose monomials encode `(expanderQuadParity m x, x)` (`2 ^ m` monomials). -/
def expanderQuadFamily : PolyFamily where
  numVars m := 2 * (m + 1)
  supp m := Finset.univ.image (fun x : Fin m → Bool => quadMonomial m (expanderQuadFullAssign m x))
  coeff m mon :=
    if mon ∈ Finset.univ.image (fun x : Fin m → Bool => quadMonomial m (expanderQuadFullAssign m x))
    then 1 else 0
  mem_supp_iff m mon := by
    by_cases h : mon ∈ Finset.univ.image
        (fun x : Fin m → Bool => quadMonomial m (expanderQuadFullAssign m x)) <;> simp [h]

/-- `expanderQuadFamily` is monotone (every coefficient is `0` or `1`). -/
theorem expanderQuadFamily_isMonotone : expanderQuadFamily.IsMonotone := by
  intro m mon; dsimp [expanderQuadFamily]; split_ifs <;> omega

private theorem quadBoolVar_val_div2 (m : Nat) (i : Fin (m + 1)) (b : Bool) :
    (quadBoolVar m i b).val / 2 = i.val := by
  cases b
  · change (2 * i.val + 0) / 2 = i.val; omega
  · change (2 * i.val + 1) / 2 = i.val; omega

private theorem quadBoolVar_inj (m : Nat) :
    Function.Injective (fun p : Fin (m + 1) × Bool => quadBoolVar m p.1 p.2) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
  have hv : 2 * i₁.val + (if b₁ then 1 else 0) = 2 * i₂.val + (if b₂ then 1 else 0) :=
    congrArg Fin.val heq
  have hval : i₁.val = i₂.val := by cases b₁ <;> cases b₂ <;> simp_all <;> omega
  have hbool : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
  exact Prod.ext (Fin.ext hval) hbool

private theorem quadMonomial_inj (m : Nat) :
    Function.Injective (quadMonomial m) := by
  intro v₁ v₂ heq
  ext i
  have h1 := congrArg (fun mon : Monomial (2 * (m + 1)) => mon.exp (quadBoolVar m i (v₁ i))) heq
  have hi_eq : (⟨(quadBoolVar m i (v₁ i)).val / 2, by omega⟩ : Fin (m + 1)) = i :=
    Fin.ext (quadBoolVar_val_div2 m i (v₁ i))
  dsimp [quadMonomial] at h1
  simp only [hi_eq, ite_true] at h1
  split_ifs at h1 with h2
  exact (Prod.mk.inj (quadBoolVar_inj m h2)).2

/-- Exact cardinality of `expanderQuadFamily.supp m`: equals `2 ^ m`. -/
theorem expanderQuadFamily_supp_card (m : Nat) : (expanderQuadFamily.supp m).card = 2 ^ m := by
  dsimp [expanderQuadFamily]
  have hinj : Function.Injective (fun x : Fin m → Bool =>
      quadMonomial m (expanderQuadFullAssign m x)) := fun _ _ h => by
    ext i; simpa [expanderQuadFullAssign] using congrFun (quadMonomial_inj m h) i.succ
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]

/-- Every monomial in `expanderQuadFamily.supp m` has total degree `m + 1`. -/
theorem expanderQuadFamily_degree_eq (m : Nat) :
    ∀ mon ∈ expanderQuadFamily.supp m, mon.degree = m + 1 := by
  intro mon hmon
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hmon
  let v := expanderQuadFullAssign m x
  let f : Fin (m + 1) → Fin (2 * (m + 1)) := fun i => quadBoolVar m i (v i)
  have hf_inj : Function.Injective f := fun _ _ h => (Prod.mk.inj (quadBoolVar_inj m h)).1
  have hfilter : Finset.univ.filter (fun idx : Fin (2 * (m + 1)) =>
      idx = quadBoolVar m ⟨idx.val / 2, by omega⟩ (v ⟨idx.val / 2, by omega⟩)) =
      Finset.univ.image f := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · exact fun h => ⟨⟨idx.val / 2, by omega⟩, h.symm⟩
    · rintro ⟨i, rfl⟩
      rw [show (⟨(quadBoolVar m i (v i)).val / 2, by omega⟩ : Fin (m + 1)) = i from
        Fin.ext (quadBoolVar_val_div2 m i (v i))]
  change (∑ idx : Fin (2 * (m + 1)), (quadMonomial m v).exp idx) = m + 1
  simp only [quadMonomial]
  rw [← Finset.card_filter, hfilter, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_fin]

private theorem bilinear_zero_rect_card_le {nA nB r : Nat}
    (M : Fin nA → Fin nB → ZMod 2)
    (u : Fin r ↪ Fin nA) (v : Fin r ↪ Fin nB)
    (hdiag : ∀ a b : Fin r, M (u a) (v b) = if a = b then 1 else 0)
    (A : Finset (Fin nA → ZMod 2)) (B : Finset (Fin nB → ZMod 2))
    (horth : ∀ x ∈ A, ∀ y ∈ B, ∑ i : Fin nA, ∑ j : Fin nB, M i j * x i * y j = 0) :
    A.card * B.card ≤ 2 ^ (nA + nB - r) := by
  classical
  have hr_nA : r ≤ nA := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective u u.injective
  let φ : (Fin nA → ZMod 2) →ₗ[ZMod 2] (Fin nB → ZMod 2) :=
    { toFun := fun x j => ∑ i : Fin nA, M i j * x i
      map_add' := fun x₁ x₂ => by ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring }
  let U : Finset (Fin nA) := Finset.univ.image u
  have hU_card : U.card = r := by rw [Finset.card_image_of_injective _ u.injective]; simp
  have hfib_le : ∀ y : Fin nB → ZMod 2,
      (Finset.univ.filter (fun x : Fin nA → ZMod 2 => φ x = y)).card ≤ 2 ^ (nA - r) := by
    intro y
    let rest := { i : Fin nA // i ∉ U }
    have hrest_card : Fintype.card rest = nA - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe U, hU_card]
    let proj : (Fin nA → ZMod 2) → (rest → ZMod 2) := fun x i => x i.1
    have hinj : Set.InjOn proj (Finset.univ.filter (fun x => φ x = y) :
        Finset (Fin nA → ZMod 2)) := by
      intro x₁ hx₁ x₂ hx₂ hpeq
      have hφ1 : φ x₁ = y := (Finset.mem_filter.mp hx₁).2
      have hφ2 : φ x₂ = y := (Finset.mem_filter.mp hx₂).2
      have hrest : ∀ i ∉ U, x₁ i = x₂ i := fun i hi => congrFun hpeq ⟨i, hi⟩
      ext i
      by_cases hiU : i ∈ U
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiU
        have hdiff := congrFun (hφ1.trans hφ2.symm) (v a)
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hdiff
        have hsub0 : ∑ k : Fin nA, M k (v a) * (x₁ k - x₂ k) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]; exact hdiff
        have hpart : ∑ k : Fin nA, M k (v a) * (x₁ k - x₂ k) = x₁ (u a) - x₂ (u a) := by
          rw [Finset.sum_eq_single (u a)]
          · rw [hdiag a a]; simp
          · intro k _ hka
            by_cases hkU : k ∈ U
            · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hkU
              have hba : b ≠ a := fun h => hka (by rw [h])
              rw [hdiag b a, ite_eq_right (fun h => hba h), zero_mul]
            · rw [hrest k hkU, sub_self, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        rw [hpart] at hsub0
        exact sub_eq_zero.mp hsub0
      · exact hrest i hiU
    calc (Finset.univ.filter (fun x => φ x = y)).card
        = ((Finset.univ.filter (fun x => φ x = y)).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (rest → ZMod 2) := Finset.card_le_univ _
      _ = 2 ^ (nA - r) := by rw [Fintype.card_fun, ZMod.card, hrest_card]
  let TA : Submodule (ZMod 2) (Fin nB → ZMod 2) :=
    Submodule.span (ZMod 2) (φ '' (A : Set (Fin nA → ZMod 2)))
  let SB : Submodule (ZMod 2) (Fin nB → ZMod 2) :=
    Submodule.span (ZMod 2) (B : Set (Fin nB → ZMod 2))
  have hTA_orth : ∀ t ∈ TA, ∀ w ∈ SB, ∑ j : Fin nB, t j * w j = 0 := by
    intro t ht w hw
    induction ht using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨x, hxA, rfl⟩ := hz
        induction hw using Submodule.span_induction with
        | mem y hyB =>
            have h0 := horth x hxA y hyB
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
            have hswap : (∑ j : Fin nB, (∑ i : Fin nA, M i j * x i) * y j) =
                ∑ i : Fin nA, ∑ j : Fin nB, M i j * x i * y j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
            rw [hswap]
            exact h0
        | zero => simp
        | add u₁ u₂ _ _ ih1 ih2 =>
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
        | smul c u _ ih =>
            simp only [Pi.smul_apply, smul_eq_mul]
            have hfac : (∑ j : Fin nB, (φ x j) * (c * u j)) =
                c * ∑ j : Fin nB, (φ x j) * u j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hfac, ih, mul_zero]
    | zero => simp
    | add z₁ z₂ _ _ ih1 ih2 =>
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ih1, ih2, add_zero]
    | smul c z _ ih =>
        simp only [Pi.smul_apply, smul_eq_mul]
        have hfac : (∑ j : Fin nB, (c * z j) * w j) = c * ∑ j : Fin nB, z j * w j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hfac, ih, mul_zero]
  let ψ : (Fin nB → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) SB :=
    { toFun := fun z =>
        { toFun := fun w => ∑ j : Fin nB, z j * w.1 j
          map_add' := fun w₁ w₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := fun z₁ z₂ => by
        ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring }
  have hTA_ker : TA ≤ LinearMap.ker ψ := by
    intro t ht
    rw [LinearMap.mem_ker]
    ext ⟨w, hw⟩
    exact hTA_orth t ht w hw
  have hψ_surj : Function.Surjective ψ := by
    intro ℓ
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl SB
    let projSB : (Fin nB → ZMod 2) →ₗ[ZMod 2] SB := SB.projectionOnto Q hQ
    let ℓext : (Fin nB → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ℓ.comp projSB
    refine ⟨fun j => ℓext (Pi.single j 1), ?_⟩
    ext ⟨w, hw⟩
    have hw_exp : w = ∑ j : Fin nB, w j • (Pi.single j (1 : ZMod 2) : Fin nB → ZMod 2) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_apply, hjk.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
    have hℓ_eq : ℓext w = ℓ ⟨w, hw⟩ := by
      dsimp [ℓext, projSB]
      congr 1
      exact SB.projectionOnto_apply_left hQ ⟨w, hw⟩
    rw [← hℓ_eq]
    conv_rhs => rw [hw_exp]
    simp only [map_sum, map_smul, smul_eq_mul, ψ, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hker_dim : Module.finrank (ZMod 2) TA + Module.finrank (ZMod 2) SB ≤ nB := by
    have h1 := Submodule.finrank_mono hTA_ker
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at hrk
    omega
  have hA_card : A.card ≤ Fintype.card TA * 2 ^ (nA - r) := by
    have hsubA : A ⊆ (Finset.univ : Finset TA).biUnion (fun t =>
        Finset.univ.filter (fun x => φ x = t.1)) := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨⟨φ x, Submodule.subset_span ⟨x, hx, rfl⟩⟩,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc A.card ≤ ((Finset.univ : Finset TA).biUnion (fun t =>
          Finset.univ.filter (fun x => φ x = t.1))).card := Finset.card_le_card hsubA
      _ ≤ ∑ t : TA, (Finset.univ.filter (fun x => φ x = t.1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : TA, 2 ^ (nA - r) := Finset.sum_le_sum fun t _ => hfib_le t.1
      _ = Fintype.card TA * 2 ^ (nA - r) := by simp
  have hB_card : B.card ≤ Fintype.card SB := by
    have hsubB : B ⊆ (Finset.univ : Finset SB).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro y hy
      exact Finset.mem_map.mpr ⟨⟨y, Submodule.subset_span hy⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card hsubB).trans (by simp)
  have hcardTA : Fintype.card TA = 2 ^ Module.finrank (ZMod 2) TA := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) TA).equivFun.toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcardSB : Fintype.card SB = 2 ^ Module.finrank (ZMod 2) SB := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) SB).equivFun.toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  calc A.card * B.card ≤ (Fintype.card TA * 2 ^ (nA - r)) * Fintype.card SB :=
        Nat.mul_le_mul hA_card hB_card
    _ = 2 ^ (Module.finrank (ZMod 2) TA + Module.finrank (ZMod 2) SB + (nA - r)) := by
        rw [hcardTA, hcardSB, pow_add, pow_add]; ring
    _ ≤ 2 ^ (nB + (nA - r)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ (nA + nB - r) := by congr 1; omega

private noncomputable def greedyInducedMatching {m : Nat} (G : SimpleGraphSpec m)
    (hmax : HasMaxDeg G 22) (E : Finset (Fin m × Fin m))
    (hE : ∀ p ∈ E, G.adj p.1 p.2 = true) :
    { L : List (Fin m × Fin m) //
      (∀ p ∈ L, p ∈ E) ∧
      E.card ≤ 1012 * L.length ∧
      (∀ a : Fin L.length, ∀ b : Fin L.length, a ≠ b →
        L[a.val].1 ≠ L[b.val].1 ∧ L[a.val].2 ≠ L[b.val].2 ∧
        G.adj L[a.val].1 L[b.val].2 = false) } := by
  classical
  have hrec : ∀ (k : Nat) (E : Finset (Fin m × Fin m)),
      E.card ≤ k → (∀ p ∈ E, G.adj p.1 p.2 = true) →
      ∃ L : List (Fin m × Fin m),
        (∀ p ∈ L, p ∈ E) ∧
        E.card ≤ 1012 * L.length ∧
        (∀ a : Fin L.length, ∀ b : Fin L.length, a ≠ b →
          L[a.val].1 ≠ L[b.val].1 ∧ L[a.val].2 ≠ L[b.val].2 ∧
          G.adj L[a.val].1 L[b.val].2 = false) := by
    intro k
    induction k with
    | zero =>
        intro E hk _
        have h0 : E.card = 0 := by omega
        refine ⟨[], ?_, ?_, fun a => Fin.elim0 a⟩
        · intro p hp; cases hp
        · omega
    | succ k ih =>
        intro E hk hE
        by_cases hEmp : E = ∅
        · subst hEmp
          refine ⟨[], ?_, ?_, fun a => Fin.elim0 a⟩
          · intro p hp; cases hp
          · simp
        · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
          let E' := E.filter (fun p => p.1 ≠ e.1 ∧ p.2 ≠ e.2 ∧
            G.adj e.1 p.2 = false ∧ G.adj p.1 e.2 = false)
          have hE'sub : E' ⊆ E := Finset.filter_subset _ _
          have henot : e ∉ E' := fun h => (Finset.mem_filter.mp h).2.1 rfl
          have hE'lt : E'.card < E.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE'sub, fun h => henot (h ▸ he)⟩)
          have hdiff_le : (E \ E').card ≤ 1012 := by
            let rem1 := (nbrs G e.1).toFinset.image (fun v => (e.1, v))
            let rem2 := (nbrs G e.2).toFinset.image (fun u => (u, e.2))
            let rem3 := (nbrs G e.1).toFinset.biUnion (fun v =>
              (nbrs G v).toFinset.image (fun u => (u, v)))
            let rem4 := (nbrs G e.2).toFinset.biUnion (fun u =>
              (nbrs G u).toFinset.image (fun v => (u, v)))
            have hcover : E \ E' ⊆ rem1 ∪ rem2 ∪ rem3 ∪ rem4 := by
              intro p hp
              obtain ⟨hpE, hpnot⟩ := Finset.mem_sdiff.mp hp
              have hpadj := hE p hpE
              by_cases h1 : p.1 = e.1
              · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
                exact Finset.mem_image.mpr ⟨p.2, List.mem_toFinset.mpr
                  ((mem_nbrs_iff G _ _).mpr (by rw [← h1]; exact hpadj)), Prod.ext h1.symm rfl⟩
              · by_cases h2 : p.2 = e.2
                · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
                  exact Finset.mem_image.mpr ⟨p.1, List.mem_toFinset.mpr
                    ((mem_nbrs_iff G _ _).mpr (by rw [G.symm, ← h2]; exact hpadj)), Prod.ext rfl h2.symm⟩
                · by_cases h3 : G.adj e.1 p.2 = true
                  · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                    exact Finset.mem_biUnion.mpr ⟨p.2, List.mem_toFinset.mpr ((mem_nbrs_iff G _ _).mpr h3),
                      Finset.mem_image.mpr ⟨p.1, List.mem_toFinset.mpr
                        ((mem_nbrs_iff G _ _).mpr (by rw [G.symm]; exact hpadj)), rfl⟩⟩
                  · have h4 : G.adj p.1 e.2 = true := by
                      cases hb3 : G.adj e.1 p.2 <;> cases hb4 : G.adj p.1 e.2
                      · exfalso; exact hpnot (Finset.mem_filter.mpr ⟨hpE, h1, h2, hb3, hb4⟩)
                      · rfl
                      · exact absurd hb3 h3
                      · rfl
                    refine Finset.mem_union_right _ ?_
                    exact Finset.mem_biUnion.mpr ⟨p.1, List.mem_toFinset.mpr
                      ((mem_nbrs_iff G _ _).mpr (by rw [G.symm]; exact h4)),
                      Finset.mem_image.mpr ⟨p.2, List.mem_toFinset.mpr ((mem_nbrs_iff G _ _).mpr hpadj),
                        rfl⟩⟩
            have hrem1 : rem1.card ≤ 22 :=
              Finset.card_image_le.trans ((List.toFinset_card_le _).trans (hmax e.1))
            have hrem2 : rem2.card ≤ 22 :=
              Finset.card_image_le.trans ((List.toFinset_card_le _).trans (hmax e.2))
            have hrem3 : rem3.card ≤ 484 := by
              calc rem3.card ≤ ∑ v ∈ (nbrs G e.1).toFinset,
                    ((nbrs G v).toFinset.image (fun u => (u, v))).card := Finset.card_biUnion_le
                _ ≤ ∑ _v ∈ (nbrs G e.1).toFinset, 22 := Finset.sum_le_sum fun v _ =>
                    Finset.card_image_le.trans ((List.toFinset_card_le _).trans (hmax v))
                _ ≤ 22 * 22 := by
                    simp only [Finset.sum_const, smul_eq_mul]
                    exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (hmax e.1))
                _ = 484 := by norm_num
            have hrem4 : rem4.card ≤ 484 := by
              calc rem4.card ≤ ∑ u ∈ (nbrs G e.2).toFinset,
                    ((nbrs G u).toFinset.image (fun v => (u, v))).card := Finset.card_biUnion_le
                _ ≤ ∑ _u ∈ (nbrs G e.2).toFinset, 22 := Finset.sum_le_sum fun u _ =>
                    Finset.card_image_le.trans ((List.toFinset_card_le _).trans (hmax u))
                _ ≤ 22 * 22 := by
                    simp only [Finset.sum_const, smul_eq_mul]
                    exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (hmax e.2))
                _ = 484 := by norm_num
            calc (E \ E').card ≤ (rem1 ∪ rem2 ∪ rem3 ∪ rem4).card := Finset.card_le_card hcover
              _ ≤ ((rem1.card + rem2.card) + rem3.card) + rem4.card := by
                  have := Finset.card_union_le (rem1 ∪ rem2 ∪ rem3) rem4
                  have := Finset.card_union_le (rem1 ∪ rem2) rem3
                  have := Finset.card_union_le rem1 rem2
                  omega
              _ ≤ 1012 := by omega
          obtain ⟨L', hL'mem, hL'card, hL'ind⟩ :=
            ih E' (by omega) (fun p hp => hE p (hE'sub hp))
          refine ⟨e :: L', ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact he
            · exact hE'sub (hL'mem p hp')
          · have hsplit : (E \ E').card + E'.card = E.card := by
              simpa [Finset.inter_eq_right.mpr hE'sub] using Finset.card_sdiff_add_card_inter E E'
            simp only [List.length_cons]; omega
          · intro a b hab
            rcases a with ⟨va, ha⟩
            rcases b with ⟨vb, hb⟩
            have hne : va ≠ vb := fun h => hab (Fin.ext h)
            cases va with
            | zero =>
                cases vb with
                | zero => exact absurd rfl hne
                | succ vb' =>
                    have hvb : vb' < L'.length := by simp only [List.length_cons] at hb; omega
                    have hp := (Finset.mem_filter.mp (hL'mem L'[vb'] (List.getElem_mem hvb))).2
                    exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.1⟩
            | succ va' =>
                cases vb with
                | zero =>
                    have hva : va' < L'.length := by simp only [List.length_cons] at ha; omega
                    have hp := (Finset.mem_filter.mp (hL'mem L'[va'] (List.getElem_mem hva))).2
                    exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
                | succ vb' =>
                    have hva : va' < L'.length := by simp only [List.length_cons] at ha; omega
                    have hvb : vb' < L'.length := by simp only [List.length_cons] at hb; omega
                    exact hL'ind ⟨va', hva⟩ ⟨vb', hvb⟩ (fun h => hne (by
                      have := congrArg Fin.val h; exact congrArg Nat.succ this))
  let L := Classical.choose (hrec E.card E (le_refl _) hE)
  exact ⟨L, Classical.choose_spec (hrec E.card E (le_refl _) hE)⟩

private theorem explicitMGTGraph_mid_cut_edges {m : Nat} (hm : 64 ≤ m) (J : Finset (Fin m))
    (hlo : m / 4 ≤ J.card) (hhi : J.card ≤ 3 * m / 4) :
    m / 124 ≤ ((J ×ˢ Jᶜ).filter (fun p : Fin m × Fin m =>
      (explicitMGTGraph m).adj p.1 p.2 = true)).card := by
  let G := explicitMGTGraph m
  have hexp := explicitMGTGraph_vertexExpander m hm
  let Ecut := (J ×ˢ Jᶜ).filter (fun p : Fin m × Fin m => G.adj p.1 p.2 = true)
  by_cases hhalf : J.card ≤ m / 2
  · have h1 : 1 ≤ J.toList.length := by rw [Finset.length_toList]; omega
    have h2 : J.toList.length ≤ m / 2 := by rw [Finset.length_toList]; exact hhalf
    have hbd := hexp J.toList (Finset.nodup_toList J) h1 h2
    have hsub : (extNbrs G J.toList).toFinset ⊆ Ecut.image Prod.snd := by
      intro w hw
      obtain ⟨hwJ, u, huJ, hadj⟩ := (mem_extNbrs_iff G J.toList w).mp (List.mem_toFinset.mp hw)
      have hu' : u ∈ J := Finset.mem_toList.mp huJ
      have hw' : w ∈ Jᶜ := Finset.mem_compl.mpr fun h => hwJ (Finset.mem_toList.mpr h)
      exact Finset.mem_image.mpr ⟨(u, w),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu', hw'⟩, hadj⟩, rfl⟩
    have hnd : (extNbrs G J.toList).Nodup := (List.nodup_finRange m).filter _
    have hlen : (extNbrs G J.toList).length ≤ Ecut.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.length_toList] at hbd
    have hmul : J.card ≤ 31 * Ecut.card := by dsimp [Ecut] at hlen; exact le_trans hbd (by nlinarith)
    exact le_trans (by omega : m / 124 ≤ J.card / 31) (Nat.div_le_of_le_mul hmul)
  · have hJc_card : Jᶜ.card = m - J.card := by rw [Finset.card_compl, Fintype.card_fin]
    have h1 : 1 ≤ Jᶜ.toList.length := by rw [Finset.length_toList]; omega
    have h2 : Jᶜ.toList.length ≤ m / 2 := by rw [Finset.length_toList]; omega
    have hbd := hexp Jᶜ.toList (Finset.nodup_toList Jᶜ) h1 h2
    let Ecut' := (Jᶜ ×ˢ J).filter (fun p : Fin m × Fin m => G.adj p.1 p.2 = true)
    have hsub : (extNbrs G Jᶜ.toList).toFinset ⊆ Ecut'.image Prod.snd := by
      intro u hu
      obtain ⟨huJc, w, hwJc, hadj⟩ := (mem_extNbrs_iff G Jᶜ.toList u).mp (List.mem_toFinset.mp hu)
      have hw' : w ∈ Jᶜ := Finset.mem_toList.mp hwJc
      have hu' : u ∈ J := by simpa using fun h => huJc (Finset.mem_toList.mpr h)
      exact Finset.mem_image.mpr ⟨(w, u),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw', hu'⟩, hadj⟩, rfl⟩
    have hnd : (extNbrs G Jᶜ.toList).Nodup := (List.nodup_finRange m).filter _
    have hlen : (extNbrs G Jᶜ.toList).length ≤ Ecut'.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hswap : Ecut'.card = Ecut.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨w, u⟩ hp
        have ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
        have ⟨hw, hu⟩ := Finset.mem_product.mp hprod
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hw⟩,
          by rw [G.symm]; exact hadj⟩
      · rintro ⟨w₁, u₁⟩ _ ⟨w₂, u₂⟩ _ h; cases h; rfl
      · rintro ⟨u, w⟩ hp
        have ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
        have ⟨hu, hw⟩ := Finset.mem_product.mp hprod
        exact ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hu⟩,
          by rw [G.symm]; exact hadj⟩, rfl⟩
    rw [Finset.length_toList] at hbd
    have hmul : Jᶜ.card ≤ 31 * Ecut.card := by dsimp [G, Ecut, Ecut'] at hbd hlen hswap; nlinarith
    exact le_trans (by omega : m / 124 ≤ Jᶜ.card / 31) (Nat.div_le_of_le_mul hmul)

private def quadVarEquiv (m : Nat) : (Fin (m + 1) × Bool) ≃ Fin (2 * (m + 1)) where
  toFun p := quadBoolVar m p.1 p.2
  invFun idx := (⟨idx.val / 2, by omega⟩, decide (idx.val % 2 = 1))
  left_inv := fun ⟨i, b⟩ => by
    cases b
    · exact Prod.ext (Fin.ext (quadBoolVar_val_div2 m i false))
        (by have h : (quadBoolVar m i false).val % 2 = 0 := by dsimp [quadBoolVar]; omega
            simp [h])
    · exact Prod.ext (Fin.ext (quadBoolVar_val_div2 m i true))
        (by have h : (quadBoolVar m i true).val % 2 = 1 := by dsimp [quadBoolVar]; omega
            simp [h])
  right_inv idx := by
    ext; dsimp [quadBoolVar]
    rcases Nat.mod_two_eq_zero_or_one idx.val with h | h <;> simp [h] <;> omega

private def quadBlockSupp (m : Nat) (mon : Monomial (2 * (m + 1))) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun i =>
    0 < mon.exp (quadBoolVar m i false) + mon.exp (quadBoolVar m i true)

private theorem quadBlockSupp_card_le_deg {m : Nat} (a : Monomial (2 * (m + 1))) :
    (quadBlockSupp m a).card ≤ a.degree := by
  calc (quadBlockSupp m a).card
      ≤ ∑ i ∈ quadBlockSupp m a,
          (a.exp (quadBoolVar m i false) + a.exp (quadBoolVar m i true)) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun i hi => Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin (m + 1), (a.exp (quadBoolVar m i false) + a.exp (quadBoolVar m i true)) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = a.degree := by
        unfold Monomial.degree
        rw [← Equiv.sum_comp (quadVarEquiv m), Fintype.sum_prod_type]
        exact (Finset.sum_congr rfl fun _ _ => by
          simp [quadVarEquiv, Fintype.sum_bool, add_comm]).symm

private def quadBitOf {m : Nat} (mon : Monomial (2 * (m + 1))) (i : Fin (m + 1)) : ZMod 2 :=
  if 0 < mon.exp (quadBoolVar m i true) then 1 else 0

private theorem inj_of_quadBitOf {m : Nat} {S : Finset (Monomial (2 * (m + 1)))}
    {K : Finset (Fin (m + 1))}
    (hK : ∀ c ∈ S, ∀ i : Fin (m + 1),
      (i ∈ K → c.exp (quadBoolVar m i true) ≤ 1 ∧
        c.exp (quadBoolVar m i false) = 1 - c.exp (quadBoolVar m i true)) ∧
      (i ∉ K → c.exp (quadBoolVar m i false) = 0 ∧ c.exp (quadBoolVar m i true) = 0))
    {c₁ c₂ : Monomial (2 * (m + 1))} (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S)
    (hbits : ∀ i ∈ K, quadBitOf c₁ i = quadBitOf c₂ i) : c₁ = c₂ := by
  ext idx
  rcases (quadVarEquiv m).surjective idx with ⟨⟨i, b⟩, rfl⟩
  change c₁.exp (quadBoolVar m i b) = c₂.exp (quadBoolVar m i b)
  by_cases hiK : i ∈ K
  · have hbit_eq := hbits i hiK
    have ht_eq : c₁.exp (quadBoolVar m i true) = c₂.exp (quadBoolVar m i true) := by
      have hc1t := ((hK c₁ hc₁ i).1 hiK).1
      have hc2t := ((hK c₂ hc₂ i).1 hiK).1
      dsimp [quadBitOf] at hbit_eq
      by_cases h1 : 0 < c₁.exp (quadBoolVar m i true) <;>
        by_cases h2 : 0 < c₂.exp (quadBoolVar m i true) <;>
        simp [h1, h2] at hbit_eq <;> omega
    cases b
    · rw [((hK c₁ hc₁ i).1 hiK).2, ((hK c₂ hc₂ i).1 hiK).2, ht_eq]
    · exact ht_eq
  · cases b
    · rw [((hK c₁ hc₁ i).2 hiK).1, ((hK c₂ hc₂ i).2 hiK).1]
    · rw [((hK c₁ hc₁ i).2 hiK).2, ((hK c₂ hc₂ i).2 hiK).2]

private theorem expanderQuadParity_zmod2 (m : Nat) (x : Fin m → Bool) :
    (if expanderQuadParity m x then (1 : ZMod 2) else 0) =
    ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m =>
      p.1.val < p.2.val ∧ (explicitMGTGraph m).adj p.1 p.2 = true),
      (if x p.1 then (1 : ZMod 2) else 0) * (if x p.2 then 1 else 0) := by
  unfold expanderQuadParity
  have h01 : ∀ s : ZMod 2, (if decide (s = 1) then (1 : ZMod 2) else 0) = s := by decide
  rw [h01]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases x p.1 <;> cases x p.2 <;> simp

private def mgtOrderedEdges (m : Nat) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m =>
    p.1.val < p.2.val ∧ (explicitMGTGraph m).adj p.1 p.2 = true)

private def mgtWithinSet (m : Nat) (S : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  (mgtOrderedEdges m).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)

private noncomputable def mgtCutMat (m : Nat) (J Jc : Finset (Fin m)) :
    Fin (Fintype.card J) → Fin (Fintype.card Jc) → ZMod 2 := fun u v =>
  if (explicitMGTGraph m).adj ((Fintype.equivFin J).symm u).1
    ((Fintype.equivFin Jc).symm v).1 = true then 1 else 0

private theorem mgt_bilin_vanish {m : Nat} (J Jc : Finset (Fin m)) (hJc : Jc = Jᶜ)
    (fA fB : Fin m → ZMod 2) (a0 b0 : ZMod 2) (x : Fin m → Bool)
    (hxJ : ∀ i ∈ J, (if x i then (1 : ZMod 2) else 0) = fA i)
    (hxJc : ∀ i ∈ Jc, (if x i then (1 : ZMod 2) else 0) = fB i)
    (hxPar : (if expanderQuadParity m x then (1 : ZMod 2) else 0) = a0 + b0) :
    ((∑ p ∈ mgtWithinSet m J, fA p.1 * fA p.2) + a0) +
    ((∑ p ∈ mgtWithinSet m Jc, fB p.1 * fB p.2) + b0) +
    ∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc),
      mgtCutMat m J Jc u v * fA ((Fintype.equivFin J).symm u).1 *
        fB ((Fintype.equivFin Jc).symm v).1 = 0 := by
  classical
  let E_all := mgtOrderedEdges m
  let S_JJ := mgtWithinSet m J
  let S_JcJc := mgtWithinSet m Jc
  let S_JJc := E_all.filter (fun p => p.1 ∈ J ∧ p.2 ∈ Jc)
  let S_JcJ := E_all.filter (fun p => p.1 ∈ Jc ∧ p.2 ∈ J)
  have hmem_xor : ∀ i : Fin m, (i ∈ J ∧ i ∉ Jc) ∨ (i ∈ Jc ∧ i ∉ J) := by
    intro i; subst hJc; by_cases hi : i ∈ J <;> simp [hi]
  have hpart : E_all = S_JJ ∪ S_JcJc ∪ S_JJc ∪ S_JcJ := by
    ext p
    simp only [S_JJ, S_JcJc, S_JJc, S_JcJ, mgtWithinSet, Finset.mem_union, Finset.mem_filter]
    rcases hmem_xor p.1 with ⟨h1J, h1Jc⟩ | ⟨h1Jc, h1J⟩ <;>
      rcases hmem_xor p.2 with ⟨h2J, h2Jc⟩ | ⟨h2Jc, h2J⟩ <;> tauto
  have hJc_iff : ∀ i : Fin m, i ∈ Jc ↔ i ∉ J := by subst hJc; intro i; simp
  have hd1 : Disjoint S_JJ S_JcJc := Finset.disjoint_left.mpr fun p h1 h2 =>
    (hJc_iff p.1).mp (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd2 : Disjoint (S_JJ ∪ S_JcJc) S_JJc := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hp2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · exact (hJc_iff p.2).mp hp2.2 (Finset.mem_filter.mp h).2.2
    · exact (hJc_iff p.1).mp (Finset.mem_filter.mp h).2.1 hp2.1
  have hd3 : Disjoint (S_JJ ∪ S_JcJc ∪ S_JJc) S_JcJ := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hp2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h12 | h
    · rcases Finset.mem_union.mp h12 with h | h
      · exact (hJc_iff p.1).mp hp2.1 (Finset.mem_filter.mp h).2.1
      · exact (hJc_iff p.2).mp (Finset.mem_filter.mp h).2.2 hp2.2
    · exact (hJc_iff p.1).mp hp2.1 (Finset.mem_filter.mp h).2.1
  let E_cross := (Finset.univ : Finset (Fin (Fintype.card J) × Fin (Fintype.card Jc))).filter
    (fun uv => (explicitMGTGraph m).adj ((Fintype.equivFin J).symm uv.1).1
      ((Fintype.equivFin Jc).symm uv.2).1 = true)
  let E1 := E_cross.filter (fun uv =>
    ((Fintype.equivFin J).symm uv.1).1.val < ((Fintype.equivFin Jc).symm uv.2).1.val)
  let E2 := E_cross.filter (fun uv =>
    ((Fintype.equivFin Jc).symm uv.2).1.val < ((Fintype.equivFin J).symm uv.1).1.val)
  have hE_part : E_cross = E1 ∪ E2 := by
    ext uv
    simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro huv
      have hne : ((Fintype.equivFin J).symm uv.1).1 ≠ ((Fintype.equivFin Jc).symm uv.2).1 := by
        intro h
        have huJ := ((Fintype.equivFin J).symm uv.1).2
        have hvJc := ((Fintype.equivFin Jc).symm uv.2).2
        rw [← h] at hvJc
        exact (hJc_iff _).mp hvJc huJ
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Or.inl ⟨huv, hlt⟩
      · exact Or.inr ⟨huv, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hEd : Disjoint E1 E2 := Finset.disjoint_left.mpr fun uv h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcross_eq :
      (∑ p ∈ S_JJc, fA p.1 * fB p.2) + (∑ p ∈ S_JcJ, fB p.1 * fA p.2) =
      ∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc),
        mgtCutMat m J Jc u v * fA ((Fintype.equivFin J).symm u).1 *
          fB ((Fintype.equivFin Jc).symm v).1 := by
    have hsum_filter : (∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc),
        mgtCutMat m J Jc u v * fA ((Fintype.equivFin J).symm u).1 *
          fB ((Fintype.equivFin Jc).symm v).1) =
        ∑ uv ∈ E_cross, fA ((Fintype.equivFin J).symm uv.1).1 *
          fB ((Fintype.equivFin Jc).symm uv.2).1 := by
      let g : Fin (Fintype.card J) × Fin (Fintype.card Jc) → ZMod 2 := fun uv =>
        mgtCutMat m J Jc uv.1 uv.2 * fA ((Fintype.equivFin J).symm uv.1).1 *
          fB ((Fintype.equivFin Jc).symm uv.2).1
      have hprod : (∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc), g (u, v)) =
          ∑ uv : Fin (Fintype.card J) × Fin (Fintype.card Jc), g uv :=
        (Fintype.sum_prod_type g).symm
      change (∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc), g (u, v)) = _
      have hif : (∑ uv : Fin (Fintype.card J) × Fin (Fintype.card Jc), g uv) =
          ∑ uv : Fin (Fintype.card J) × Fin (Fintype.card Jc),
            if (explicitMGTGraph m).adj ((Fintype.equivFin J).symm uv.1).1
              ((Fintype.equivFin Jc).symm uv.2).1 = true then
              fA ((Fintype.equivFin J).symm uv.1).1 * fB ((Fintype.equivFin Jc).symm uv.2).1
            else 0 := Finset.sum_congr rfl fun uv _ => by
        dsimp [g, mgtCutMat]; split_ifs <;> simp [mul_assoc]
      rw [hprod, hif, ← Finset.sum_filter]
    rw [hsum_filter, hE_part, Finset.sum_union hEd]
    have hs1 : ∑ p ∈ S_JJc, fA p.1 * fB p.2 = ∑ uv ∈ E1,
        fA ((Fintype.equivFin J).symm uv.1).1 * fB ((Fintype.equivFin Jc).symm uv.2).1 := by
      refine Finset.sum_bij (fun p hp =>
        let hp' := (Finset.mem_filter.mp hp).2
        (Fintype.equivFin J ⟨p.1, hp'.1⟩, Fintype.equivFin Jc ⟨p.2, hp'.2⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hpE := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        simp [E1, E_cross, hpE.2, Fin.lt_def.mpr hpE.1]
      · intro _ _ _ _ h
        have h1 := congrArg (fun z => ((Fintype.equivFin J).symm z.1).1) h
        have h2 := congrArg (fun z => ((Fintype.equivFin Jc).symm z.2).1) h
        simp only [Equiv.symm_apply_apply] at h1 h2; ext <;> simp [h1, h2]
      · intro uv huv
        let u1 := (Fintype.equivFin J).symm uv.1; let v1 := (Fintype.equivFin Jc).symm uv.2
        refine ⟨(u1.1, v1.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp huv).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).2⟩, u1.2, v1.2⟩,
          by ext <;> simp [u1, v1]⟩
      · intro _ _; simp
    have hs2 : ∑ p ∈ S_JcJ, fB p.1 * fA p.2 = ∑ uv ∈ E2,
        fA ((Fintype.equivFin J).symm uv.1).1 * fB ((Fintype.equivFin Jc).symm uv.2).1 := by
      refine Finset.sum_bij (fun p hp =>
        let hp' := (Finset.mem_filter.mp hp).2
        (Fintype.equivFin J ⟨p.2, hp'.2⟩, Fintype.equivFin Jc ⟨p.1, hp'.1⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hpE := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hadj : (explicitMGTGraph m).adj p.2 p.1 = true := by
          rw [(explicitMGTGraph m).symm]; exact hpE.2
        simp [E2, E_cross, hadj, Fin.lt_def.mpr hpE.1]
      · intro _ _ _ _ h
        have h1 := congrArg (fun z => ((Fintype.equivFin J).symm z.1).1) h
        have h2 := congrArg (fun z => ((Fintype.equivFin Jc).symm z.2).1) h
        simp only [Equiv.symm_apply_apply] at h1 h2; ext <;> simp [h1, h2]
      · intro uv huv
        let u1 := (Fintype.equivFin J).symm uv.1; let v1 := (Fintype.equivFin Jc).symm uv.2
        have hadj : (explicitMGTGraph m).adj v1.1 u1.1 = true := by
          rw [(explicitMGTGraph m).symm]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).2
        refine ⟨(v1.1, u1.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp huv).2, hadj⟩, v1.2, u1.2⟩,
          by ext <;> simp [u1, v1]⟩
      · intro _ _; simp [mul_comm]
    rw [hs1, hs2]
  have hpar := (expanderQuadParity_zmod2 m x).symm.trans hxPar
  change (∑ p ∈ E_all, (if x p.1 then (1 : ZMod 2) else 0) * (if x p.2 then 1 else 0)) = a0 + b0 at hpar
  rw [hpart, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1] at hpar
  have h1 : ∑ p ∈ S_JJ, (if x p.1 then (1 : ZMod 2) else 0) * (if x p.2 then 1 else 0) =
      ∑ p ∈ S_JJ, fA p.1 * fA p.2 := Finset.sum_congr rfl fun p hp => by
    have h' := (Finset.mem_filter.mp hp).2; rw [hxJ p.1 h'.1, hxJ p.2 h'.2]
  have h2 : ∑ p ∈ S_JcJc, (if x p.1 then (1 : ZMod 2) else 0) * (if x p.2 then 1 else 0) =
      ∑ p ∈ S_JcJc, fB p.1 * fB p.2 := Finset.sum_congr rfl fun p hp => by
    have h' := (Finset.mem_filter.mp hp).2; rw [hxJc p.1 h'.1, hxJc p.2 h'.2]
  have h3 : ∑ p ∈ S_JJc, (if x p.1 then (1 : ZMod 2) else 0) * (if x p.2 then 1 else 0) =
      ∑ p ∈ S_JJc, fA p.1 * fB p.2 := Finset.sum_congr rfl fun p hp => by
    have h' := (Finset.mem_filter.mp hp).2; rw [hxJ p.1 h'.1, hxJc p.2 h'.2]
  have h4 : ∑ p ∈ S_JcJ, (if x p.1 then (1 : ZMod 2) else 0) * (if x p.2 then 1 else 0) =
      ∑ p ∈ S_JcJ, fB p.1 * fA p.2 := Finset.sum_congr rfl fun p hp => by
    have h' := (Finset.mem_filter.mp hp).2; rw [hxJc p.1 h'.1, hxJ p.2 h'.2]
  rw [h1, h2, h3, h4, add_assoc (∑ p ∈ S_JJ, _ + ∑ p ∈ S_JcJc, _), hcross_eq] at hpar
  have h20 : ∀ z : ZMod 2, z + z = 0 := by decide
  have hz1 := h20 (∑ p ∈ S_JJ, fA p.1 * fA p.2)
  have hz2 := h20 (∑ p ∈ S_JcJc, fB p.1 * fB p.2)
  have hz3 := h20 (∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc),
    mgtCutMat m J Jc u v * fA ((Fintype.equivFin J).symm u).1 *
      fB ((Fintype.equivFin Jc).symm v).1)
  linear_combination -hpar + hz1 + hz2 + hz3

private theorem split_bit0_card_mul_le {m : Nat} {S T : Finset (Monomial (2 * (m + 1)))}
    {α : Type*} (projS : Monomial (2 * (m + 1)) → α)
    (hinjPair : Set.InjOn (fun c => (projS c, quadBitOf c 0)) (S : Set (Monomial (2 * (m + 1)))))
    {B : Nat}
    (hstep : ∀ S' ⊆ S, Set.InjOn projS (S' : Set (Monomial (2 * (m + 1)))) → S'.card * T.card ≤ B) :
    S.card * T.card ≤ 2 * B := by
  let S0 := S.filter (fun c => quadBitOf c 0 = 0)
  let S1 := S.filter (fun c => quadBitOf c 0 ≠ 0)
  have hsplit : S.card = S0.card + S1.card := by
    simpa [S0, S1] using (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun c => quadBitOf c 0 = 0)).symm
  have h0_inj : Set.InjOn projS (S0 : Set (Monomial (2 * (m + 1)))) := fun c₁ hc₁ c₂ hc₂ heq =>
    hinjPair (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1
      (Prod.ext heq ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm))
  have h1_inj : Set.InjOn projS (S1 : Set (Monomial (2 * (m + 1)))) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hbit : ∀ c ∈ S1, quadBitOf c 0 = 1 := fun c hc => by
      have hne := (Finset.mem_filter.mp hc).2
      dsimp [quadBitOf] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
    exact hinjPair (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1
      (Prod.ext heq ((hbit c₁ hc₁).trans (hbit c₂ hc₂).symm))
  have h0 := hstep S0 (Finset.filter_subset _ _) h0_inj
  have h1 := hstep S1 (Finset.filter_subset _ _) h1_inj
  rw [hsplit, add_mul]; omega

private theorem expanderQuad_rect_cap_aux {m : Nat} (hm : 64 ≤ m)
    (R : Finset (Monomial (2 * (m + 1))) × Finset (Monomial (2 * (m + 1))))
    (hbal : IsBalancedRect (m + 1) R)
    (hsub : minkowskiSum R.1 R.2 ⊆ expanderQuadFamily.supp m) :
    (minkowskiSum R.1 R.2).card ≤ 2 ^ (m + 1 - m / 125488) := by
  classical
  rcases R with ⟨A, B⟩
  rcases hbal with ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, k, hk_lo, hk_hi, hAdeg, hBdeg⟩
  let r₀ := m / 125488
  have mem_block : ∀ mon ∈ expanderQuadFamily.supp m,
      ∃ v : Fin (m + 1) → Bool, mon = quadMonomial m v := fun mon hmon => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hmon; exact ⟨expanderQuadFullAssign m x, rfl⟩
  have hmon_disj_card : ∀ a ∈ A, ∀ b ∈ B,
      (quadBlockSupp m a).card = k ∧ (quadBlockSupp m b).card = m + 1 - k ∧
      Disjoint (quadBlockSupp m a) (quadBlockSupp m b) ∧
      quadBlockSupp m a ∪ quadBlockSupp m b = Finset.univ := by
    intro a ha b hb
    have hab : a + b ∈ minkowskiSum A B := mem_minkowskiSum.mpr ⟨a, ha, b, hb, rfl⟩
    obtain ⟨v, hv⟩ := mem_block (a + b) (hsub hab)
    have hsingle_exp : ∀ i : Fin (m + 1),
        (a + b).exp (quadBoolVar m i false) + (a + b).exp (quadBoolVar m i true) = 1 := by
      intro i; rw [hv]
      have hne : quadBoolVar m i false ≠ quadBoolVar m i true := fun h => by
        cases (Prod.mk.inj (quadBoolVar_inj m h)).2
      have h0 : (⟨(quadBoolVar m i false).val / 2, by omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (quadBoolVar_val_div2 m i false)
      have h1 : (⟨(quadBoolVar m i true).val / 2, by omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (quadBoolVar_val_div2 m i true)
      dsimp [quadMonomial]; rw [h0, h1]
      cases hvi : v i <;> simp [hvi, hne, hne.symm]
    have hdisj : Disjoint (quadBlockSupp m a) (quadBlockSupp m b) := by
      rw [Finset.disjoint_left]
      intro i hia hib
      have ha1 := (Finset.mem_filter.mp hia).2
      have hb1 := (Finset.mem_filter.mp hib).2
      have h1 := hsingle_exp i; simp only [Monomial.add_exp] at h1; omega
    have hunion : quadBlockSupp m a ∪ quadBlockSupp m b = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, quadBlockSupp, Finset.mem_filter, true_and]
      have h1 := hsingle_exp i; simp only [Monomial.add_exp] at h1; omega
    have ha_le : (quadBlockSupp m a).card ≤ k := (quadBlockSupp_card_le_deg a).trans (le_of_eq (hAdeg a ha))
    have hb_le : (quadBlockSupp m b).card ≤ m + 1 - k :=
      (quadBlockSupp_card_le_deg b).trans (le_of_eq (hBdeg b hb))
    have htot : (quadBlockSupp m a).card + (quadBlockSupp m b).card = m + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    exact ⟨by omega, by omega, hdisj, hunion⟩
  let I := quadBlockSupp m a₀
  have hcomp_eq : ∀ {S T : Finset (Fin (m + 1))},
      Disjoint S T → S ∪ T = Finset.univ → S = Tᶜ := by
    intro S T hD hU
    rw [Finset.disjoint_left] at hD
    ext i; simp only [Finset.mem_compl]
    exact ⟨fun hi => hD hi, fun hi => by
      rcases Finset.mem_union.mp (hU ▸ Finset.mem_univ i) with h | h
      · exact h
      · exact False.elim (hi h)⟩
  have hI_eq : ∀ a ∈ A, quadBlockSupp m a = I := fun a ha => by
    have h1 := hmon_disj_card a ha b₀ hb₀
    have h0 := hmon_disj_card a₀ ha₀ b₀ hb₀
    dsimp [I]
    rw [hcomp_eq h1.2.2.1 h1.2.2.2, hcomp_eq h0.2.2.1 h0.2.2.2]
  have hIc_eq : ∀ b ∈ B, quadBlockSupp m b = Iᶜ := fun b hb => by
    have h0 := hmon_disj_card a₀ ha₀ b hb
    rw [Finset.union_comm] at h0
    exact hcomp_eq h0.2.2.1.symm h0.2.2.2
  let J : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.succ ∈ I)
  let Jc : Finset (Fin m) := Jᶜ
  have hJ_card_bound : m / 4 ≤ J.card ∧ J.card ≤ 3 * m / 4 := by
    have hkI : I.card = k := (hmon_disj_card a₀ ha₀ b₀ hb₀).1
    have hmap : J.image Fin.succ = I.erase 0 := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, J]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨Fin.succ_ne_zero j, hj⟩
      · rintro ⟨hne, hi⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd rfl hne
        · exact ⟨j, hi, rfl⟩
    have hcardJ : J.card = (I.erase 0).card := by
      rw [← hmap, Finset.card_image_of_injective _ (Fin.succ_injective m)]
    by_cases h0 : (0 : Fin (m + 1)) ∈ I
    · have := Finset.card_erase_of_mem h0; omega
    · rw [Finset.erase_eq_of_notMem h0] at hcardJ; omega
  have hcut_edges := explicitMGTGraph_mid_cut_edges hm J hJ_card_bound.1 hJ_card_bound.2
  let Ecut := (J ×ˢ Jc).filter (fun p : Fin m × Fin m => (explicitMGTGraph m).adj p.1 p.2 = true)
  obtain ⟨L, hLmem, hLlen, hLind⟩ :=
    greedyInducedMatching (explicitMGTGraph m) (explicitMGTGraph_deg_le_22 m hm) Ecut
      (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hr_ge : r₀ ≤ L.length := by
    calc r₀ = (m / 124) / 1012 := by dsimp [r₀]; rw [Nat.div_div_eq_div_mul]
      _ ≤ Ecut.card / 1012 := Nat.div_le_div_right hcut_edges
      _ ≤ L.length := Nat.div_le_of_le_mul hLlen
  have hmon_bit : ∀ a ∈ A, ∀ b ∈ B, ∃ x : Fin m → Bool,
      (∀ i : Fin m, (if x i then (1 : ZMod 2) else 0) = quadBitOf a i.succ + quadBitOf b i.succ) ∧
      (if expanderQuadParity m x then (1 : ZMod 2) else 0) = quadBitOf a 0 + quadBitOf b 0 := by
    intro a ha b hb
    obtain ⟨x, _, hmonx⟩ := Finset.mem_image.mp (hsub (mem_minkowskiSum.mpr ⟨a, ha, b, hb, rfl⟩))
    have hbit_sum : ∀ i : Fin (m + 1),
        (if expanderQuadFullAssign m x i then (1 : ZMod 2) else 0) =
          quadBitOf a i + quadBitOf b i := by
      intro i
      have hne : quadBoolVar m i true ≠ quadBoolVar m i false := fun h => by
        cases (Prod.mk.inj (quadBoolVar_inj m h)).2
      have hq := congrArg (fun mon => mon.exp (quadBoolVar m i true)) hmonx.symm
      have hi : (⟨(quadBoolVar m i true).val / 2, by omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (quadBoolVar_val_div2 m i true)
      rw [Monomial.add_exp] at hq
      dsimp [quadMonomial] at hq; rw [hi] at hq
      have hsum_single : a.exp (quadBoolVar m i true) + b.exp (quadBoolVar m i true) ≤ 1 := by
        rw [hq]; split_ifs <;> omega
      dsimp [quadBitOf]
      cases hae : a.exp (quadBoolVar m i true) with
      | zero =>
          cases hbe : b.exp (quadBoolVar m i true) with
          | zero =>
              rw [hae, hbe] at hq
              cases hx : expanderQuadFullAssign m x i
              · simp [hx, hne] at hq; simp
              · simp [hx, hne] at hq
          | succ b' =>
              have : b' = 0 := by omega
              subst this; rw [hae, hbe] at hq
              cases hx : expanderQuadFullAssign m x i
              · simp [hx, hne] at hq
              · simp [hx, hne] at hq; simp
      | succ a' =>
          have : a' = 0 := by omega
          subst this
          have hb0 : b.exp (quadBoolVar m i true) = 0 := by omega
          rw [hae, hb0] at hq
          cases hx : expanderQuadFullAssign m x i
          · simp [hx, hne] at hq
          · simp [hx, hne] at hq; simp [hb0]
    refine ⟨x, fun i => ?_, ?_⟩
    · have := hbit_sum i.succ; simp only [expanderQuadFullAssign, Fin.cases_succ] at this; exact this
    · have := hbit_sum 0; simp only [expanderQuadFullAssign, Fin.cases_zero] at this; exact this
  have hL_embed : ∃ (uEmb : Fin r₀ ↪ Fin (Fintype.card J)) (vEmb : Fin r₀ ↪ Fin (Fintype.card Jc)),
      ∀ a b : Fin r₀, mgtCutMat m J Jc (uEmb a) (vEmb b) = if a = b then 1 else 0 := by
    let uF : Fin r₀ → Fin (Fintype.card J) := fun idx =>
      let p := L[idx.val]'(lt_of_lt_of_le idx.isLt hr_ge)
      Fintype.equivFin J ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp
        (hLmem p (List.getElem_mem _))).1).1⟩
    let vF : Fin r₀ → Fin (Fintype.card Jc) := fun idx =>
      let p := L[idx.val]'(lt_of_lt_of_le idx.isLt hr_ge)
      Fintype.equivFin Jc ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp
        (hLmem p (List.getElem_mem _))).1).2⟩
    have hu_inj : Function.Injective uF := fun a b hab => by
      by_contra hne
      have ha : a.val < L.length := lt_of_lt_of_le a.isLt hr_ge
      have hb : b.val < L.length := lt_of_lt_of_le b.isLt hr_ge
      apply (hLind ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))).1
      simpa [uF] using congrArg (fun z => ((Fintype.equivFin J).symm z).1) hab
    have hv_inj : Function.Injective vF := fun a b hab => by
      by_contra hne
      have ha : a.val < L.length := lt_of_lt_of_le a.isLt hr_ge
      have hb : b.val < L.length := lt_of_lt_of_le b.isLt hr_ge
      apply (hLind ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))).2.1
      simpa [vF] using congrArg (fun z => ((Fintype.equivFin Jc).symm z).1) hab
    refine ⟨⟨uF, hu_inj⟩, ⟨vF, hv_inj⟩, fun a b => ?_⟩
    dsimp only [mgtCutMat, uF, vF]
    by_cases hab : a = b
    · subst hab
      have ha : a.val < L.length := lt_of_lt_of_le a.isLt hr_ge
      have hadj := (Finset.mem_filter.mp (hLmem L[a.val] (List.getElem_mem ha))).2
      simp [hadj]
    · have ha : a.val < L.length := lt_of_lt_of_le a.isLt hr_ge
      have hb : b.val < L.length := lt_of_lt_of_le b.isLt hr_ge
      have hadj := (hLind ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun h => hab (Fin.ext (Fin.mk.inj h)))).2.2
      simp [hab, hadj]
  obtain ⟨uEmb, vEmb, hdiag⟩ := hL_embed
  have hquad_pair : ∀ a ∈ A, ∀ b ∈ B, ∀ i : Fin (m + 1),
      (a + b).exp (quadBoolVar m i false) + (a + b).exp (quadBoolVar m i true) = 1 := by
    intro a ha b hb i
    obtain ⟨v, hv⟩ := mem_block (a + b) (hsub (mem_minkowskiSum.mpr ⟨a, ha, b, hb, rfl⟩))
    rw [hv]
    have hne : quadBoolVar m i false ≠ quadBoolVar m i true := fun h => by
      cases (Prod.mk.inj (quadBoolVar_inj m h)).2
    have h0 : (⟨(quadBoolVar m i false).val / 2, by omega⟩ : Fin (m + 1)) = i :=
      Fin.ext (quadBoolVar_val_div2 m i false)
    have h1 : (⟨(quadBoolVar m i true).val / 2, by omega⟩ : Fin (m + 1)) = i :=
      Fin.ext (quadBoolVar_val_div2 m i true)
    dsimp [quadMonomial]; rw [h0, h1]
    cases hvi : v i <;> simp [hvi, hne, hne.symm]
  have ha_exp : ∀ a ∈ A, ∀ i : Fin (m + 1),
      (i ∈ I → a.exp (quadBoolVar m i true) ≤ 1 ∧
        a.exp (quadBoolVar m i false) = 1 - a.exp (quadBoolVar m i true)) ∧
      (i ∉ I → a.exp (quadBoolVar m i false) = 0 ∧ a.exp (quadBoolVar m i true) = 0) := by
    intro a ha i
    have hsum1 := hquad_pair a ha b₀ hb₀ i; simp only [Monomial.add_exp] at hsum1
    constructor
    · intro hiI
      have hnotb : i ∉ quadBlockSupp m b₀ := by rw [hIc_eq b₀ hb₀]; simpa using hiI
      simp only [quadBlockSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hnotb
      omega
    · intro hnotI
      have hnota : i ∉ quadBlockSupp m a := by rw [hI_eq a ha]; exact hnotI
      simp only [quadBlockSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hnota
      omega
  have hb_exp : ∀ b ∈ B, ∀ i : Fin (m + 1),
      (i ∈ Iᶜ → b.exp (quadBoolVar m i true) ≤ 1 ∧
        b.exp (quadBoolVar m i false) = 1 - b.exp (quadBoolVar m i true)) ∧
      (i ∉ Iᶜ → b.exp (quadBoolVar m i false) = 0 ∧ b.exp (quadBoolVar m i true) = 0) := by
    intro b hb i
    have hsum1 := hquad_pair a₀ ha₀ b hb i; simp only [Monomial.add_exp] at hsum1
    constructor
    · intro hiIc
      have hnota : i ∉ I := by simpa using hiIc
      simp only [I, quadBlockSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hnota
      omega
    · intro hnotIc
      have hnotb : i ∉ quadBlockSupp m b := by rw [hIc_eq b hb]; exact hnotIc
      simp only [quadBlockSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hnotb
      omega
  let projA : Monomial (2 * (m + 1)) → (Fin (Fintype.card J) → ZMod 2) := fun a u =>
    quadBitOf a ((Fintype.equivFin J).symm u).1.succ
  let projB : Monomial (2 * (m + 1)) → (Fin (Fintype.card Jc) → ZMod 2) := fun b v =>
    quadBitOf b ((Fintype.equivFin Jc).symm v).1.succ
  have hA_inj_pair : Set.InjOn (fun a => (projA a, quadBitOf a 0))
      (A : Set (Monomial (2 * (m + 1)))) := fun a₁ ha₁ a₂ ha₂ heq => by
    refine inj_of_quadBitOf ha_exp ha₁ ha₂ fun i hiI => ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact congrArg Prod.snd heq
    · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩
      simpa [projA] using congrFun (congrArg Prod.fst heq) (Fintype.equivFin J ⟨j, hjJ⟩)
  have hB_inj_pair : Set.InjOn (fun b => (projB b, quadBitOf b 0))
      (B : Set (Monomial (2 * (m + 1)))) := fun b₁ hb₁ b₂ hb₂ heq => by
    refine inj_of_quadBitOf hb_exp hb₁ hb₂ fun i hiIc => ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact congrArg Prod.snd heq
    · have hjJc : j ∈ Jc := by
        simp only [Jc, J, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hiIc ⊢
        simpa using hiIc
      simpa [projB] using congrFun (congrArg Prod.fst heq) (Fintype.equivFin Jc ⟨j, hjJc⟩)
  let diagA : Monomial (2 * (m + 1)) → ZMod 2 := fun a =>
    (∑ p ∈ mgtWithinSet m J, quadBitOf a p.1.succ * quadBitOf a p.2.succ) + quadBitOf a 0
  let diagB : Monomial (2 * (m + 1)) → ZMod 2 := fun b =>
    (∑ p ∈ mgtWithinSet m Jc, quadBitOf b p.1.succ * quadBitOf b p.2.succ) + quadBitOf b 0
  have hdiag_bilin : ∀ a ∈ A, ∀ b ∈ B,
      diagA a + diagB b +
        ∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc),
          mgtCutMat m J Jc u v * projA a u * projB b v = 0 := by
    intro a ha b hb
    obtain ⟨x, hx_bits, hx_par⟩ := hmon_bit a ha b hb
    refine mgt_bilin_vanish J Jc rfl (fun i => quadBitOf a i.succ) (fun i => quadBitOf b i.succ)
      (quadBitOf a 0) (quadBitOf b 0) x (fun i hi => ?_) (fun i hi => ?_) hx_par
    · have hiIc : i.succ ∉ Iᶜ := by
        simp only [Finset.mem_compl, not_not]; exact (Finset.mem_filter.mp hi).2
      rw [hx_bits i, show quadBitOf b i.succ = 0 from by
        simp [quadBitOf, ((hb_exp b hb i.succ).2 hiIc).2], add_zero]
    · have hiI : i.succ ∉ I := fun hm =>
        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      rw [hx_bits i, show quadBitOf a i.succ = 0 from by
        simp [quadBitOf, ((ha_exp a ha i.succ).2 hiI).2], zero_add]
  have hshifted_card_le : ∀ (A' B' : Finset (Monomial (2 * (m + 1)))),
      A' ⊆ A → B' ⊆ B →
      Set.InjOn projA (A' : Set (Monomial (2 * (m + 1)))) →
      Set.InjOn projB (B' : Set (Monomial (2 * (m + 1)))) →
      A'.card * B'.card ≤ 2 ^ (m - r₀) := by
    intro A' B' hAsub hBsub hinjA hinjB
    by_cases hAne : A'.Nonempty
    · by_cases hBne : B'.Nonempty
      · obtain ⟨a_ref, ha_ref⟩ := hAne; obtain ⟨b_ref, hb_ref⟩ := hBne
        let Ap := A'.image (fun a => projA a - projA a_ref)
        let Bp := B'.image (fun b => projB b - projB b_ref)
        have horth : ∀ x' ∈ Ap, ∀ y' ∈ Bp,
            ∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc),
              mgtCutMat m J Jc u v * x' u * y' v = 0 := by
          intro x' hx' y' hy'
          obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hx'
          obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hy'
          have h1 := hdiag_bilin a (hAsub ha') b (hBsub hb')
          have h2 := hdiag_bilin a (hAsub ha') b_ref (hBsub hb_ref)
          have h3 := hdiag_bilin a_ref (hAsub ha_ref) b (hBsub hb')
          have h4 := hdiag_bilin a_ref (hAsub ha_ref) b_ref (hBsub hb_ref)
          have hexp : ∑ u : Fin (Fintype.card J), ∑ v : Fin (Fintype.card Jc),
              mgtCutMat m J Jc u v * (projA a - projA a_ref) u * (projB b - projB b_ref) v =
              (∑ u, ∑ v, mgtCutMat m J Jc u v * projA a u * projB b v) -
              (∑ u, ∑ v, mgtCutMat m J Jc u v * projA a u * projB b_ref v) -
              (∑ u, ∑ v, mgtCutMat m J Jc u v * projA a_ref u * projB b v) +
              (∑ u, ∑ v, mgtCutMat m J Jc u v * projA a_ref u * projB b_ref v) := by
            simp only [Pi.sub_apply]; simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]; ring
          rw [hexp]; linear_combination h1 - h2 - h3 + h4
        have hlin := bilinear_zero_rect_card_le (mgtCutMat m J Jc) uEmb vEmb hdiag Ap Bp horth
        have hJsum : Fintype.card J + Fintype.card Jc = m := by
          rw [Fintype.card_coe J, Fintype.card_coe Jc]
          have hc : Jc.card = m - J.card := by dsimp [Jc]; rw [Finset.card_compl, Fintype.card_fin]
          have hle : J.card ≤ m := le_trans (Finset.card_le_univ J) (by simp)
          omega
        rw [hJsum] at hlin
        have hAp_card : A'.card = Ap.card := (Finset.card_image_of_injOn
          (fun a₁ ha₁ a₂ ha₂ h => hinjA ha₁ ha₂ (sub_left_inj.mp h))).symm
        have hBp_card : B'.card = Bp.card := (Finset.card_image_of_injOn
          (fun b₁ hb₁ b₂ hb₂ h => hinjB hb₁ hb₂ (sub_left_inj.mp h))).symm
        rwa [← hAp_card, ← hBp_card] at hlin
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne; simp [hBne]
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne; simp [hAne]
  have hAB_bound : A.card * B.card ≤ 2 ^ (m + 1 - r₀) := by
    have hcard_mul2 : A.card * B.card ≤ 2 * 2 ^ (m - r₀) := by
      by_cases h0 : (0 : Fin (m + 1)) ∈ I
      · have hB_inj : Set.InjOn projB (B : Set (Monomial (2 * (m + 1)))) := fun b₁ hb₁ b₂ hb₂ heq =>
          hB_inj_pair hb₁ hb₂ (Prod.ext heq (by
            have h0Ic : (0 : Fin (m + 1)) ∉ Iᶜ := by simpa using h0
            simp [quadBitOf, ((hb_exp b₁ hb₁ 0).2 h0Ic).2, ((hb_exp b₂ hb₂ 0).2 h0Ic).2]))
        exact split_bit0_card_mul_le projA hA_inj_pair fun A' hA'sub hA'inj =>
          hshifted_card_le A' B hA'sub (Finset.Subset.refl _) hA'inj hB_inj
      · have hA_inj : Set.InjOn projA (A : Set (Monomial (2 * (m + 1)))) := fun a₁ ha₁ a₂ ha₂ heq =>
          hA_inj_pair ha₁ ha₂ (Prod.ext heq (by
            simp [quadBitOf, ((ha_exp a₁ ha₁ 0).2 h0).2, ((ha_exp a₂ ha₂ 0).2 h0).2]))
        rw [Nat.mul_comm]
        exact split_bit0_card_mul_le projB hB_inj_pair fun B' hB'sub hB'inj => by
          rw [Nat.mul_comm]
          exact hshifted_card_le A B' (Finset.Subset.refl _) hB'sub hA_inj hB'inj
    have hexp1 : 2 * 2 ^ (m - r₀) = 2 ^ (m + 1 - r₀) := by
      have hm1 : m - r₀ + 1 = m + 1 - r₀ := by omega
      rw [mul_comm, ← pow_succ, hm1]
    exact hcard_mul2.trans_eq hexp1
  have hmink_le : (minkowskiSum A B).card ≤ A.card * B.card := by
    unfold minkowskiSum
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]))
  exact hmink_le.trans hAB_bound

/-- **Explicit `exp(Ω(n))` Monotone Arithmetic Circuit Lower Bound (`expanderQuadFamily_exp_monotone_lb`):**
For every `m ≥ 64`, every well-formed `MonotoneAlgCirc (2 * (m + 1))` computing `expanderQuadFamily m`
on `Int` inputs must have size satisfying `2 ^ (m / 125488 - 1) ≤ 2 * (m + 1) * C.size`
(exponential `2 ^ Ω(N)` in the number of input variables `N = 2 * (m + 1)`). -/
theorem expanderQuadFamily_exp_monotone_lb {m : Nat} (hm : 64 ≤ m)
    (C : MonotoneAlgCirc (2 * (m + 1))) (hWF : C.WellFormed)
    (heval : ∀ x : Fin (2 * (m + 1)) → Int, evalMonotone C x = expanderQuadFamily.eval m x) :
    2 ^ (m / 125488 - 1) ≤ 2 * (m + 1) * C.size := by
  classical
  have hm_pos : 0 < m := by omega
  obtain ⟨_, hsupp⟩ := monomialSupport_eq_of_eval_int C (expanderQuadFamily.toMonoFormalPoly m)
    (expanderQuadFamily.toMonoFormalPoly_valid expanderQuadFamily_isMonotone m).1
    (fun x => (heval x).trans
      ((expanderQuadFamily.toMonoFormalPoly_valid expanderQuadFamily_isMonotone m).2 x).symm)
  have hT_eq : homogSlice (monomialSupport C) (m + 1) = expanderQuadFamily.supp m := by
    rw [hsupp]; exact homogSlice_eq_self_of_homog (expanderQuadFamily_degree_eq m)
  let r₀ := m / 125488
  have hmain := monotone_size_lower_bound_of_rect_cap C hWF (by omega : 2 ≤ m + 1)
    (expanderQuadFamily.supp m) hT_eq 1 (2 ^ (m + 1 - r₀)) fun R hbal hsub => by
      rw [one_mul]; exact expanderQuad_rect_cap_aux hm R hbal hsub
  rw [one_mul] at hmain
  change (expanderQuadFamily.supp m).card ≤ _ at hmain
  rw [expanderQuadFamily_supp_card] at hmain
  by_cases hr1 : 1 ≤ r₀
  · have hpow_le : 2 ^ (r₀ - 1) * 2 ^ (m + 1 - r₀) ≤ 2 ^ m := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul_le : 2 ^ (r₀ - 1) * 2 ^ (m + 1 - r₀) ≤
        (2 * C.size * (m + 1)) * 2 ^ (m + 1 - r₀) := le_trans hpow_le hmain
    have hres := Nat.le_of_mul_le_mul_right hmul_le (Nat.two_pow_pos _)
    calc 2 ^ (m / 125488 - 1) ≤ 2 * C.size * (m + 1) := hres
      _ = 2 * (m + 1) * C.size := by ring
  · have hsub0 : m / 125488 - 1 = 0 := by dsimp [r₀] at hr1; omega
    have hCpos : 1 ≤ C.size := by
      by_contra h0; have hCz : C.size = 0 := by omega
      rw [hCz, mul_zero, zero_mul, zero_mul] at hmain
      exact absurd hmain (Nat.not_le.mpr (Nat.two_pow_pos m))
    rw [hsub0, pow_zero]; nlinarith

/-- **Unconditional `expanderQuadFamily ∉ mVP` Separation:**
Because `expanderQuadFamily` requires `2 ^ Ω(N)` monotone algebraic circuit size in `N` variables,
it lies strictly outside Valiant's monotone class `mVP`. -/
theorem expanderQuadFamily_not_inMVP : ¬ InMVP expanderQuadFamily := by
  refine not_inMVP_of_exp_lower_bound (n₀ := 250976) (step := 250976) (a := 2) (b := 1)
    (by norm_num) ?_
  intro m hm C hWF heval
  have hlb := expanderQuadFamily_exp_monotone_lb (by omega : 64 ≤ m) C hWF heval
  have hdiv : m / 250976 ≤ m / 125488 - 1 := by omega
  calc 2 ^ (m / 250976) ≤ 2 ^ (m / 125488 - 1) := Nat.pow_le_pow_right (by norm_num) hdiv
    _ ≤ 2 * (m + 1) * C.size := hlb
    _ = 2 * (m + 1) ^ 1 * C.size := by ring

/-! ## Section 5: `CLIQUE_{k,n}` Lower Bounds Beyond Razborov–Alon–Boppana -/

private def ValidALWZApprox {n : Nat} (ℓ m : Nat) (A : Finset (Finset (Fin n))) : Prop :=
  A.card ≤ m ∧ ∀ X ∈ A, X.card ≤ ℓ

private theorem exists_alwz_pluckChain {n : Nat} (c ℓ p : Nat) (hp : 2 ≤ p) (_hℓ : 1 ≤ ℓ) :
    let m := Nat.floor (((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ)
    ∀ (k : Nat) (F : Finset (Finset (Fin n))),
      F.card ≤ k →
      (∀ X ∈ F, X.card ≤ ℓ) →
      ∃ F' steps bads,
        PluckChain c ℓ p F F' steps bads ∧
        ValidALWZApprox ℓ m F' ∧
        steps ≤ F.card - m := by
  intro m k
  induction k with
  | zero =>
      intro F hFcard hFsize
      have h0 : F.card = 0 := Nat.eq_zero_of_le_zero hFcard
      refine ⟨F, 0, ∅, PluckChain.refl F, ⟨by omega, hFsize⟩, Nat.zero_le _⟩
  | succ k ih =>
      intro F hFcard hFsize
      by_cases hle : F.card ≤ m
      · refine ⟨F, 0, ∅, PluckChain.refl F, ⟨hle, hFsize⟩, Nat.zero_le _⟩
      · have hgt : m < F.card := Nat.lt_of_not_ge hle
        have hbig : ((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ <
            (F.card : ℝ) := by
          have h1 : ((m : Nat) : ℝ) + 1 ≤ (F.card : ℝ) := by
            have := Nat.cast_le (α := ℝ).mpr (by omega : m + 1 ≤ F.card)
            push_cast at this; exact this
          exact lt_of_lt_of_le (Nat.lt_floor_add_one _) h1
        obtain ⟨S, hSF, core, hScard, hsun⟩ :=
          alwz_improved_sunflower_lemma p ℓ (by omega) F hFsize hbig
        let F₁ := insert core (F \ S)
        have hF₁_card_le : F₁.card ≤ F.card - 1 := by
          have h1 : F₁.card ≤ (F \ S).card + 1 := Finset.card_insert_le core (F \ S)
          have h2 : (F \ S).card = F.card - S.card := Finset.card_sdiff_of_subset hSF
          have hSp : S.card ≤ F.card := Finset.card_le_card hSF
          omega
        have hF₁_k : F₁.card ≤ k := by omega
        have hF₁_size : ∀ X ∈ F₁, X.card ≤ ℓ := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hXd
          · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨A, hAS⟩ := hSne
            exact Nat.le_trans
              (Finset.card_le_card (core_subset_of_isSunflower (by omega) hsun hAS))
              (hFsize A (hSF hAS))
          · exact hFsize X (Finset.mem_sdiff.mp hXd).1
        obtain ⟨F', steps, bads, hch, hval, hsteps⟩ := ih F₁ hF₁_k hF₁_size
        refine ⟨F', steps + 1, badColoringsForPluck S core ∪ bads, ?_, hval, by omega⟩
        convert PluckChain.step hSF hScard hsun hch

private theorem approxOfWire_alwz_valid {n ℓ m : Nat} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m)
    (approxes : List (Finset (Finset (Fin n))))
    (happrox : ∀ A ∈ approxes, ValidALWZApprox ℓ m A)
    (w : MonoWire (n * n)) :
    ValidALWZApprox ℓ m (approxOfWire approxes w) := by
  cases w with
  | const b =>
      cases b
      · exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩
      · refine ⟨by simpa [approxOfWire] using hm, fun X hX => ?_⟩
        rw [Finset.mem_singleton.mp hX, Finset.card_empty]
        exact Nat.zero_le ℓ
  | var e =>
      dsimp only [approxOfWire]
      split_ifs with heq
      · exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩
      · refine ⟨by simpa using hm, fun X hX => ?_⟩
        rw [Finset.mem_singleton.mp hX]
        exact Nat.le_trans (Finset.card_le_two) hℓ
  | gate idx =>
      dsimp only [approxOfWire]
      by_cases hlt : idx < approxes.length
      · have hget : approxes.getD idx ∅ = approxes[idx] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rw [hget]
        exact happrox approxes[idx] (List.getElem_mem hlt)
      · have hnone : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
        exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩

/-- Single-gate layer-wise ALWZ sunflower approximation step for `AND` and `OR` gates over
`ValidALWZApprox ℓ m` approximators. -/
theorem alwz_approx_gate_exists {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (_hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ c) :
    let m := Nat.floor (((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ)
    ∀ {A B : Finset (Finset (Fin n))}, ValidALWZApprox ℓ m A → ValidALWZApprox ℓ m B →
      (isOr : Bool) →
      ∃ (A' : Finset (Finset (Fin n))) (posErr : Finset (Finset (Fin n)))
        (negErr : Finset (Fin n → Fin c)),
        ValidALWZApprox ℓ m A' ∧
        posErr.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr.card * 2 ^ p ≤ m ^ 2 * c ^ n ∧
        (∀ S ∈ allKCliques n k,
          (if isOr then (approxClique A S || approxClique B S)
           else (approxClique A S && approxClique B S)) = true →
          approxClique A' S = false → S ∈ posErr) ∧
        (∀ col : Fin n → Fin c,
          approxColor A' col = true →
          (if isOr then (approxColor A col || approxColor B col)
           else (approxColor A col && approxColor B col)) = false →
          col ∈ negErr) := by
  intro m A B hA hB isOr
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : Nat) : ℝ) ≤ ((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ := by
      rw [Nat.cast_one]
      refine one_le_pow₀ ?_
      have hlog : 0 ≤ Real.log ((ℓ + 1 : Nat) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ + 1))
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
    exact Nat.le_floor h1
  cases isOr with
  | true =>
      let U := A ∪ B
      have hUsize : ∀ X ∈ U, X.card ≤ ℓ := fun X hX => by
        rcases Finset.mem_union.mp hX with h | h
        · exact hA.2 X h
        · exact hB.2 X h
      have hUcard : U.card ≤ 2 * m := by
        calc U.card ≤ A.card + B.card := Finset.card_union_le A B
          _ ≤ m + m := Nat.add_le_add hA.1 hB.1
          _ = 2 * m := by omega
      obtain ⟨A', steps, bads, hch, hval, hsteps⟩ :=
        exists_alwz_pluckChain c ℓ p hp (by omega) U.card U (le_refl _) hUsize
      have hsteps_m2 : steps ≤ m ^ 2 := by
        have h1 : steps ≤ m := by omega
        have h2 : m ≤ m * m := Nat.le_mul_of_pos_right m hm1
        rw [Nat.pow_two]
        exact le_trans h1 h2
      refine ⟨A', ∅, bads, hval, Nat.zero_le _, ?_, ?_, ?_⟩
      · exact le_trans (hch.bads_card_le_two_pow hp h2l hUsize) (Nat.mul_le_mul_right _ hsteps_m2)
      · intro S _ hor hA'F
        exfalso
        have hUT : approxClique U S = true := by
          rcases Bool.or_eq_true_iff.mp hor with h1 | h2
          · obtain ⟨X, hXA, hXS⟩ := of_decide_eq_true h1
            exact decide_eq_true ⟨X, Finset.mem_union_left B hXA, hXS⟩
          · obtain ⟨X, hXB, hXS⟩ := of_decide_eq_true h2
            exact decide_eq_true ⟨X, Finset.mem_union_right A hXB, hXS⟩
        have hA'T := hch.pos_mono hp S hUT
        rw [hA'T] at hA'F
        cases hA'F
      · intro col hA'T horF
        have hUF : approxColor U col = false := by
          cases hU : approxColor U col with
          | false => rfl
          | true =>
              obtain ⟨X, hXU, hrain⟩ := of_decide_eq_true hU
              rcases Finset.mem_union.mp hXU with hXA | hXB
              · have h1 : approxColor A col = true := decide_eq_true ⟨X, hXA, hrain⟩
                simp [h1] at horF
              · have h2 : approxColor B col = true := decide_eq_true ⟨X, hXB, hrain⟩
                simp [h2] at horF
        exact hch.neg_err_mem col hA'T hUF
  | false =>
      let W := (A ×ˢ B).image (fun pq => pq.1 ∪ pq.2)
      have hWcard : W.card ≤ m ^ 2 := by
        calc W.card ≤ (A ×ˢ B).card := Finset.card_image_le
          _ = A.card * B.card := Finset.card_product A B
          _ ≤ m * m := Nat.mul_le_mul hA.1 hB.1
          _ = m ^ 2 := (Nat.pow_two m).symm
      let Wsmall := W.filter (fun Z => Z.card ≤ ℓ)
      let Wbig := W.filter (fun Z => ℓ < Z.card)
      have hWsmall_size : ∀ Z ∈ Wsmall, Z.card ≤ ℓ := fun Z hZ => (Finset.mem_filter.mp hZ).2
      have hWsmall_card : Wsmall.card ≤ m ^ 2 := le_trans (Finset.card_filter_le _ _) hWcard
      have hWbig_card : Wbig.card ≤ m ^ 2 := le_trans (Finset.card_filter_le _ _) hWcard
      obtain ⟨A', steps, bads, hch, hval, hsteps⟩ :=
        exists_alwz_pluckChain c ℓ p hp (by omega) Wsmall.card Wsmall (le_refl _) hWsmall_size
      let posErr := Wbig.biUnion (fun Z => (allKCliques n k).filter (fun S => Z ⊆ S))
      have hpos_card : posErr.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
        calc posErr.card ≤ Wbig.card * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
              refine card_biUnion_le_mul Wbig _ _ fun Z hZ => ?_
              have hZgt : ℓ + 1 ≤ Z.card := (Finset.mem_filter.mp hZ).2
              exact card_kCliques_containing_le hkn Z hZgt
          _ ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := Nat.mul_le_mul_right _ hWbig_card
      have hsteps_m2 : steps ≤ m ^ 2 := by omega
      refine ⟨A', posErr, bads, hval, hpos_card, ?_, ?_, ?_⟩
      · exact le_trans (hch.bads_card_le_two_pow hp h2l hWsmall_size) (Nat.mul_le_mul_right _ hsteps_m2)
      · intro S hSk hand hA'F
        have ⟨hAT, hBT⟩ := Bool.and_eq_true_iff.mp hand
        obtain ⟨X, hXA, hXS⟩ := of_decide_eq_true hAT
        obtain ⟨Y, hYB, hYS⟩ := of_decide_eq_true hBT
        let Z := X ∪ Y
        have hZW : Z ∈ W := Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hXA, hYB⟩, rfl⟩
        have hZS : Z ⊆ S := Finset.union_subset hXS hYS
        by_cases hZle : Z.card ≤ ℓ
        · exfalso
          have hWT : approxClique Wsmall S = true :=
            decide_eq_true ⟨Z, Finset.mem_filter.mpr ⟨hZW, hZle⟩, hZS⟩
          have hA'T := hch.pos_mono hp S hWT
          rw [hA'T] at hA'F
          cases hA'F
        · have hZbig : Z ∈ Wbig := Finset.mem_filter.mpr ⟨hZW, Nat.lt_of_not_ge hZle⟩
          exact Finset.mem_biUnion.mpr ⟨Z, hZbig, Finset.mem_filter.mpr ⟨hSk, hZS⟩⟩
      · intro col hA'T handF
        have hWF : approxColor Wsmall col = false := by
          cases hW : approxColor Wsmall col with
          | false => rfl
          | true =>
              obtain ⟨Z, hZsm, hZrain⟩ := of_decide_eq_true hW
              have hZW := (Finset.mem_filter.mp hZsm).1
              obtain ⟨⟨X, Y⟩, hXY, rfl⟩ := Finset.mem_image.mp hZW
              have ⟨hXA, hYB⟩ := Finset.mem_product.mp hXY
              have hXrain : isRainbow col X := fun u hu v hv huv =>
                hZrain u (Finset.mem_union_left Y hu) v (Finset.mem_union_left Y hv) huv
              have hYrain : isRainbow col Y := fun u hu v hv huv =>
                hZrain u (Finset.mem_union_right X hu) v (Finset.mem_union_right X hv) huv
              have hAT : approxColor A col = true := decide_eq_true ⟨X, hXA, hXrain⟩
              have hBT : approxColor B col = true := decide_eq_true ⟨Y, hYB, hYrain⟩
              simp [hAT, hBT] at handF
        exact hch.neg_err_mem col hA'T hWF

private theorem evalMonoGates_alwz_approx_inv {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ c) :
    let m := Nat.floor (((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ)
    ∀ (gs : List (MonoGate (n * n))) (prev : List (Finset (Finset (Fin n))))
      (posAcc : Finset (Finset (Fin n))) (negAcc : Finset (Fin n → Fin c)),
      (∀ A ∈ prev, ValidALWZApprox ℓ m A) →
      ∃ (res : List (Finset (Finset (Fin n))))
        (posErr : Finset (Finset (Fin n))) (negErr : Finset (Fin n → Fin c)),
        res.length = prev.length + gs.length ∧
        posAcc ⊆ posErr ∧
        negAcc ⊆ negErr ∧
        (∀ A ∈ res, ValidALWZApprox ℓ m A) ∧
        posErr.card ≤ posAcc.card +
          gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p + gs.length * m ^ 2 * c ^ n ∧
        (∀ S ∈ allKCliques n k, S ∉ posErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              vals.getD i false = true → approxClique (prev.getD i ∅) S = true) →
            ∀ i < (evalMonoGates (cliqueAssign S) gs vals).length,
              (evalMonoGates (cliqueAssign S) gs vals).getD i false = true →
              approxClique (res.getD i ∅) S = true) ∧
        (∀ col : Fin n → Fin c, col ∉ negErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              approxColor (prev.getD i ∅) col = true → vals.getD i false = true) →
            ∀ i < (evalMonoGates (coloringAssign col) gs vals).length,
              approxColor (res.getD i ∅) col = true →
              (evalMonoGates (coloringAssign col) gs vals).getD i false = true) := by
  intro m gs
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : Nat) : ℝ) ≤ ((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ := by
      rw [Nat.cast_one]
      refine one_le_pow₀ ?_
      have hlog : 0 ≤ Real.log ((ℓ + 1 : Nat) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ + 1))
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
    exact Nat.le_floor h1
  induction gs with
  | nil =>
      intro prev posAcc negAcc hprev
      refine ⟨prev, posAcc, negAcc, by simp, Finset.Subset.refl _, Finset.Subset.refl _,
        hprev, by simp, by simp, fun _ _ _ _ _ h i hi hv => h i hi hv,
        fun _ _ _ _ h i hi hc => h i hi hc⟩
  | cons g gs ih =>
      intro prev posAcc negAcc hprev
      let wL : MonoWire (n * n) := match g with | .and l _ => l | .or l _ => l
      let wR : MonoWire (n * n) := match g with | .and _ r => r | .or _ r => r
      let isOr : Bool := match g with | .and _ _ => false | .or _ _ => true
      have hAL := approxOfWire_alwz_valid hℓ hm1 prev hprev wL
      have hAR := approxOfWire_alwz_valid hℓ hm1 prev hprev wR
      obtain ⟨A', pStep, nStep, hA'val, hpStep, hnStep, hposStep, hnegStep⟩ :=
        alwz_approx_gate_exists hp hℓ hℓk hkn h2l hAL hAR isOr
      let prev1 := prev ++ [A']
      have hprev1 : ∀ A ∈ prev1, ValidALWZApprox ℓ m A := by
        intro A hA
        rcases List.mem_append.mp hA with h | h
        · exact hprev A h
        · rw [List.mem_singleton.mp h]; exact hA'val
      obtain ⟨res, posErr, negErr, hlen, hposSub, hnegSub, hresVal, hposCard, hnegCard,
          hposInv, hnegInv⟩ := ih prev1 (posAcc ∪ pStep) (negAcc ∪ nStep) hprev1
      refine ⟨res, posErr, negErr, ?_, Finset.Subset.trans Finset.subset_union_left hposSub,
        Finset.Subset.trans Finset.subset_union_left hnegSub, hresVal, ?_, ?_, ?_, ?_⟩
      · simp only [prev1, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · have hu : (posAcc ∪ pStep).card ≤ posAcc.card + pStep.card := Finset.card_union_le _ _
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) =
            m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) +
              gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change posErr.card ≤ posAcc.card +
          (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))
        rw [hstep_eq]
        change pStep.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hpStep
        change posErr.card ≤ (posAcc ∪ pStep).card +
          gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hposCard
        omega
      · have hu : (negAcc ∪ nStep).card * 2 ^ p ≤
            negAcc.card * 2 ^ p + nStep.card * 2 ^ p := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * c ^ n =
            m ^ 2 * c ^ n + gs.length * m ^ 2 * c ^ n := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p + (gs.length + 1) * m ^ 2 * c ^ n
        rw [hstep_eq]
        change nStep.card * 2 ^ p ≤ m ^ 2 * c ^ n at hnStep
        change negErr.card * 2 ^ p ≤
          (negAcc ∪ nStep).card * 2 ^ p + gs.length * m ^ 2 * c ^ n at hnegCard
        omega
      · intro S hSk hSnot vals hvalsLen hinv
        have hSnotStep : S ∉ pStep := fun h => hSnot (hposSub (Finset.mem_union_right posAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (cliqueAssign S) vals]).length,
            (vals ++ [g.eval (cliqueAssign S) vals]).getD i false = true →
            approxClique (prev1.getD i ∅) S = true := by
          intro i hi hval
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hval ⊢
            exact hinv i hlt hval
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hval
            rw [List.getD_eq_getElem?_getD, hvalsLen]
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            cases hA' : approxClique A' S with
            | true => rfl
            | false =>
                exfalso
                apply hSnotStep
                apply hposStep S hSk _ hA'
                cases g with
                | and l r =>
                    dsimp only [MonoGate.eval] at hval
                    have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hval
                    have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                    have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                    simp [wL, wR, isOr, hAL', hAR']
                | or l r =>
                    dsimp only [MonoGate.eval] at hval
                    rcases Bool.or_eq_true_iff.mp hval with hL | hR
                    · have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                      simp [wL, wR, isOr, hAL']
                    · have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                      simp [wL, wR, isOr, hAR']
        exact hposInv S hSk hSnot (vals ++ [g.eval (cliqueAssign S) vals])
          (by simp [prev1, hvalsLen]) hstep_ok
      · intro col hcolNot vals hvalsLen hinv
        have hcolNotStep : col ∉ nStep :=
          fun h => hcolNot (hnegSub (Finset.mem_union_right negAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (coloringAssign col) vals]).length,
            approxColor (prev1.getD i ∅) col = true →
            (vals ++ [g.eval (coloringAssign col) vals]).getD i false = true := by
          intro i hi hcol
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hcol ⊢
            exact hinv i hlt hcol
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, hvalsLen] at hcol
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some] at hcol
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hcomb : (if isOr then
                (approxColor (approxOfWire prev wL) col || approxColor (approxOfWire prev wR) col)
              else
                (approxColor (approxOfWire prev wL) col &&
                  approxColor (approxOfWire prev wR) col)) = true := by
              cases hres : (if isOr then
                  (approxColor (approxOfWire prev wL) col ||
                    approxColor (approxOfWire prev wR) col)
                else
                  (approxColor (approxOfWire prev wL) col &&
                    approxColor (approxOfWire prev wR) col)) with
              | true => rfl
              | false => exact False.elim (hcolNotStep (hnegStep col hcol hres))
            cases g with
            | and l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcomb
                have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hcomb.1
                have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hcomb.2
                simp [MonoGate.eval, hL, hR]
            | or l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [↓reduceIte, Bool.or_eq_true] at hcomb
                rcases hcomb with hL' | hR'
                · have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hL'
                  simp [MonoGate.eval, hL]
                · have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hR'
                  simp [MonoGate.eval, hR]
        exact hnegInv col hcolNot (vals ++ [g.eval (coloringAssign col) vals])
          (by simp [prev1, hvalsLen]) hstep_ok

/-- **ALWZ-Enhanced `CLIQUE_{k,n}` Master Dichotomy (`ckr_alwz_clique_master_dichotomy`):**
Using `alwz_improved_sunflower_lemma` to eliminate Erdős–Rado's `ℓ!` bottleneck, every
`MonotoneCircuit (n * n)` separating `k`-cliques from `(k - 1)`-colorings satisfies
`n ^ (ℓ + 1) ≤ C.size * m ^ 2 * k ^ (ℓ + 1) ∨ 2 ^ (p - 1) ≤ C.size * m ^ 2` with
`m = ⌊(2097152 * p * (log (ℓ + 1) + 1)) ^ ℓ⌋`. -/
theorem ckr_alwz_clique_master_dichotomy {n k ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ k - 1)
    {C : MonotoneCircuit (n * n)} (hsep : SeparatesCliqueColoring n k C) :
    let m := Nat.floor (((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ)
    n ^ (ℓ + 1) ≤ C.size * m ^ 2 * k ^ (ℓ + 1) ∨
    2 ^ (p - 1) ≤ C.size * m ^ 2 := by
  intro m
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : Nat) : ℝ) ≤ ((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ := by
      rw [Nat.cast_one]
      refine one_le_pow₀ ?_
      have hlog : 0 ≤ Real.log ((ℓ + 1 : Nat) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ + 1))
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
    exact Nat.le_floor h1
  obtain ⟨res, posErr, negErr, hresLen, _, _, hresVal, hposCard, hnegCard, hposInv, hnegInv⟩ :=
    evalMonoGates_alwz_approx_inv (c := k - 1) hp hℓ hℓk hkn h2l C.gates [] ∅ ∅
      (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hresLen hposCard
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hnegCard
  let Aout := approxOfWire res C.output
  have hAout_val : ValidALWZApprox ℓ m Aout := approxOfWire_alwz_valid hℓ hm1 res hresVal C.output
  by_cases hAempty : Aout = ∅
  · left
    have hall_err : allKCliques n k ⊆ posErr := by
      intro S hSk
      by_contra hnot
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
      have hCT : C.eval (cliqueAssign S) = true := hsep.1 S hScard
      have hvals_len : (evalMonoGates (cliqueAssign S) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hposInv S hSk hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxClique Aout S = true :=
        approxOfWire_clique_exact res (evalMonoGates (cliqueAssign S) C.gates []) S
          hvals_len hgate_ok C.output hCT
      rw [hAempty] at hAoutT
      obtain ⟨X, hX, _⟩ := of_decide_eq_true hAoutT
      exact Finset.notMem_empty X hX
    have hchoose_le : n.choose k ≤ C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      calc n.choose k = (allKCliques n k).card := (card_allKCliques n k).symm
        _ ≤ posErr.card := Finset.card_le_card hall_err
        _ ≤ C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := hposCard
    have hchoose_pos : 0 < n.choose k := Nat.choose_pos hkn
    have hmul : n ^ (ℓ + 1) * n.choose k ≤ (C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by
      calc n ^ (ℓ + 1) * n.choose k
          ≤ n ^ (ℓ + 1) * (C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))) :=
            Nat.mul_le_mul_left _ hchoose_le
        _ = (C.size * m ^ 2) * (n ^ (ℓ + 1) * (n - (ℓ + 1)).choose (k - (ℓ + 1))) := by ac_rfl
        _ ≤ (C.size * m ^ 2) * (k ^ (ℓ + 1) * n.choose k) :=
            Nat.mul_le_mul_left _ (pow_mul_choose_sub_le hℓk hkn)
        _ = (C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  · right
    have hAne : Aout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    obtain ⟨X, hXA⟩ := hAne
    have hXsize : X.card ≤ ℓ := hAout_val.2 X hXA
    have hrain_sub : Finset.univ.filter (fun col : Fin n → Fin (k - 1) => isRainbow col X) ⊆
        negErr := by
      intro col hcol
      have hrain : isRainbow col X := (Finset.mem_filter.mp hcol).2
      by_contra hnot
      have hvals_len : (evalMonoGates (coloringAssign col) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hnegInv col hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxColor Aout col = true := decide_eq_true ⟨X, hXA, hrain⟩
      have hCT : C.eval (coloringAssign col) = true :=
        approxOfWire_color_exact res (evalMonoGates (coloringAssign col) C.gates []) col
          hvals_len hgate_ok C.output hAoutT
      rw [hsep.2 col] at hCT
      cases hCT
    have hhalf : (k - 1) ^ n ≤ 2 * negErr.card := by
      calc (k - 1) ^ n ≤ 2 * (Finset.univ.filter
            (fun col : Fin n → Fin (k - 1) => isRainbow col X)).card :=
          card_rainbow_ge_half h2l X hXsize
        _ ≤ 2 * negErr.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hrain_sub)
    have hpow_split : 2 ^ p = 2 ^ (p - 1) * 2 := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Nat.pow_succ]
    have hc_pos : 0 < (k - 1) ^ n := Nat.pow_pos (by omega)
    have hmul : 2 ^ (p - 1) * (k - 1) ^ n ≤ (C.size * m ^ 2) * (k - 1) ^ n := by
      calc 2 ^ (p - 1) * (k - 1) ^ n ≤ 2 ^ (p - 1) * (2 * negErr.card) :=
            Nat.mul_le_mul_left _ hhalf
        _ = negErr.card * (2 ^ (p - 1) * 2) := by ac_rfl
        _ = negErr.card * 2 ^ p := by rw [← hpow_split]
        _ ≤ (C.size * m ^ 2) * (k - 1) ^ n := hnegCard
    exact Nat.le_of_mul_le_mul_right hmul hc_pos

/-- **Quantitative `CLIQUE_{k,n}` Lower Bound Up to `k ≤ n^{1/3 - o(1)}`:**
Setting `k = t^2 + 1`, `ℓ = t`, and `p = 2 * t * (Nat.log 2 n + 1) + 1`, every `MonotoneCircuit (n * n)`
separating `k`-cliques from `(k - 1)`-colorings satisfies `C.size ≥ n ^ (t / 3)` whenever
`n ≥ (2097152 * 4 * (t^2 + 1) * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)) ^ 3`
(covering the full `k ≤ n^{1/3 - o(1)}` clique regime, with size `n^{Ω(√k)}`). -/
theorem ckr_alwz_clique_one_third_lb {t n : Nat} (ht : 2 ≤ t) (hn2 : 4 ≤ n)
    (hk_thresh : (2097152 * 4 * (t ^ 2 + 1) * (Nat.log 2 n + 2) *
      (Nat.log 2 (t + 1) + 2)) ^ 3 ≤ n)
    {C : MonotoneCircuit (n * n)} (hsep : SeparatesCliqueColoring n (t ^ 2 + 1) C) :
    n ^ (t / 3) ≤ C.size := by
  let k := t ^ 2 + 1
  let ℓ := t
  let p := 2 * t * (Nat.log 2 n + 1) + 1
  have hp : 2 ≤ p := by dsimp [p]; nlinarith
  have hℓk : ℓ + 1 ≤ k := by
    have : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right t (by omega)
    omega
  let B := 2097152 * 4 * (t ^ 2 + 1) * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)
  have hk_le_B : k ≤ B := by
    dsimp [k, B]; have h1 : 1 ≤ Nat.log 2 n + 2 := by omega
    have h2 : 1 ≤ Nat.log 2 (t + 1) + 2 := by omega
    have hc : 1 ≤ 2097152 * 4 * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2) := by nlinarith
    nlinarith
  have hkn : k ≤ n := le_trans hk_le_B (le_trans (Nat.le_self_pow (by norm_num) _) hk_thresh)
  have h2l : 2 * ℓ.choose 2 ≤ k - 1 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le (t * (t - 1)) 2
    have hmul : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    rw [← Nat.pow_two] at hmul; exact le_trans hdiv (by omega)
  have hdich := ckr_alwz_clique_master_dichotomy hp ht hℓk hkn h2l hsep
  dsimp only at hdich
  let m := Nat.floor (((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ)
  have hm_le_B : m ≤ (2097152 * p * (Nat.log 2 (t + 1) + 2)) ^ t := by
    have hlog_t : Real.log ((t + 1 : Nat) : ℝ) + 1 ≤ ((Nat.log 2 (t + 1) + 2 : Nat) : ℝ) := by
      have hlt : ((t + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (t + 1) + 1) := by
        exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (t + 1))
      have hlog : Real.log ((t + 1 : Nat) : ℝ) ≤
          ((Nat.log 2 (t + 1) + 1 : Nat) : ℝ) * Real.log 2 := by
        have := Real.log_le_log (by positivity) hlt; rwa [Real.log_pow] at this
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcast : ((Nat.log 2 (t + 1) + 2 : Nat) : ℝ) = ((Nat.log 2 (t + 1) + 1 : Nat) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast]; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (t + 1) + 1)]
    have hbase : (2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1) ≤
        ((2097152 * p * (Nat.log 2 (t + 1) + 2) : Nat) : ℝ) := by
      have hℓ_eq : ℓ = t := rfl; rw [hℓ_eq]; push_cast
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      have hlog_t' : Real.log ((t : ℝ) + 1) + 1 ≤ (Nat.log 2 (t + 1) : ℝ) + 2 := by
        simpa [Nat.cast_add, add_assoc] using hlog_t
      nlinarith
    have hpow : ((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ ≤
        (((2097152 * p * (Nat.log 2 (t + 1) + 2)) ^ t : Nat) : ℝ) := by
      have hnn : 0 ≤ (2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1) := by
        have hlog0 : 0 ≤ Real.log ((ℓ + 1 : Nat) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ + 1))
        positivity
      calc ((2097152 : ℝ) * (p : ℝ) * (Real.log ((ℓ + 1 : Nat) : ℝ) + 1)) ^ ℓ
          ≤ (((2097152 * p * (Nat.log 2 (t + 1) + 2) : Nat) : ℝ)) ^ ℓ := pow_le_pow_left₀ hnn hbase ℓ
        _ = (((2097152 * p * (Nat.log 2 (t + 1) + 2)) ^ t : Nat) : ℝ) := by
            show _ = _; push_cast; rfl
    exact Nat.floor_le_of_le hpow
  have hp_le : p ≤ 4 * t * (Nat.log 2 n + 2) := by
    dsimp [p]; have ht1 : 1 ≤ t := by omega
    have hmul : 2 * t * Nat.log 2 n ≤ 4 * t * Nat.log 2 n := Nat.mul_le_mul_right _ (by omega)
    rw [mul_add, mul_add]; omega
  have hm2_k_le : m ^ 2 * k ^ t ≤ B ^ (2 * t) := by
    have hbase_sq : (2097152 * (4 * t * (Nat.log 2 n + 2)) * (Nat.log 2 (t + 1) + 2)) ^ 2 *
        (t ^ 2 + 1) ≤ B ^ 2 := by
      dsimp [B]
      have ht_sq : t ^ 2 ≤ t ^ 2 + 1 := Nat.le_succ _
      have h1 : (2097152 * (4 * t * (Nat.log 2 n + 2)) * (Nat.log 2 (t + 1) + 2)) ^ 2 * (t ^ 2 + 1) =
          (2097152 * 4 * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)) ^ 2 * (t ^ 2 * (t ^ 2 + 1)) := by ring
      have h2 : (2097152 * 4 * (t ^ 2 + 1) * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)) ^ 2 =
          (2097152 * 4 * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)) ^ 2 *
            ((t ^ 2 + 1) * (t ^ 2 + 1)) := by ring
      rw [h1, h2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht_sq)
    calc m ^ 2 * k ^ t ≤ ((2097152 * p * (Nat.log 2 (t + 1) + 2)) ^ t) ^ 2 * k ^ t :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm_le_B 2)
      _ = ((2097152 * p * (Nat.log 2 (t + 1) + 2)) ^ 2 * k) ^ t := by
          rw [← pow_mul, mul_comm t 2, pow_mul, ← mul_pow]
      _ ≤ ((2097152 * (4 * t * (Nat.log 2 n + 2)) * (Nat.log 2 (t + 1) + 2)) ^ 2 *
            (t ^ 2 + 1)) ^ t := by gcongr
      _ ≤ (B ^ 2) ^ t := Nat.pow_le_pow_left hbase_sq t
      _ = B ^ (2 * t) := (pow_mul B 2 t).symm
  have hmk_cube : (m ^ 2 * k ^ t) ^ 3 ≤ n ^ (2 * t) :=
    calc (m ^ 2 * k ^ t) ^ 3 ≤ (B ^ (2 * t)) ^ 3 := Nat.pow_le_pow_left hm2_k_le 3
      _ = (B ^ 3) ^ (2 * t) := by rw [← pow_mul, mul_comm (2 * t) 3, pow_mul]
      _ ≤ n ^ (2 * t) := Nat.pow_le_pow_left hk_thresh (2 * t)
  have hk_cube : k ^ 3 ≤ n := le_trans (Nat.pow_le_pow_left hk_le_B 3) hk_thresh
  have hC_cube : (n ^ (t / 3)) ^ 3 ≤ C.size ^ 3 := by
    rcases hdich with hleft | hright
    · have hpow_l : (n ^ (t + 1)) ^ 3 ≤ (C.size * (m ^ 2 * k ^ t) * k) ^ 3 := by
        refine Nat.pow_le_pow_left ?_ 3
        calc n ^ (t + 1) ≤ C.size * m ^ 2 * k ^ (t + 1) := hleft
          _ = C.size * (m ^ 2 * k ^ t) * k := by rw [pow_succ']; ring
      have hrhs : (C.size * (m ^ 2 * k ^ t) * k) ^ 3 ≤ C.size ^ 3 * n ^ (2 * t + 1) := by
        calc (C.size * (m ^ 2 * k ^ t) * k) ^ 3 = C.size ^ 3 * (m ^ 2 * k ^ t) ^ 3 * k ^ 3 := by ring
          _ ≤ C.size ^ 3 * n ^ (2 * t) * n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hmk_cube) hk_cube
          _ = C.size ^ 3 * n ^ (2 * t + 1) := by rw [mul_assoc, ← pow_succ]
      have hLHS : (n ^ (t + 1)) ^ 3 = n ^ (t + 2) * n ^ (2 * t + 1) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hcut : n ^ (t + 2) ≤ C.size ^ 3 :=
        Nat.le_of_mul_le_mul_right (hLHS ▸ le_trans hpow_l hrhs) (Nat.pow_pos (by omega))
      calc (n ^ (t / 3)) ^ 3 = n ^ (3 * (t / 3)) := by rw [← pow_mul, mul_comm]
        _ ≤ n ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ C.size ^ 3 := hcut
    · have hp2 : n ^ (2 * t) ≤ 2 ^ (p - 1) := by
        have hn_lt : n ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
        have hp_eq : p - 1 = (Nat.log 2 n + 1) * (2 * t) := by dsimp [p]; ring
        conv_rhs => rw [hp_eq, pow_mul]
        exact Nat.pow_le_pow_left hn_lt (2 * t)
      have hm_cube : (m ^ 2) ^ 3 ≤ n ^ (2 * t) := le_trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow t k (by dsimp [k]; omega))) 3) hmk_cube
      have hpow_r : (n ^ (2 * t)) ^ 3 ≤ (C.size * m ^ 2) ^ 3 := Nat.pow_le_pow_left (le_trans hp2 hright) 3
      have hrhs : (C.size * m ^ 2) ^ 3 ≤ C.size ^ 3 * n ^ (2 * t) := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ hm_cube
      have hLHS : (n ^ (2 * t)) ^ 3 = n ^ (4 * t) * n ^ (2 * t) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hcut : n ^ (4 * t) ≤ C.size ^ 3 :=
        Nat.le_of_mul_le_mul_right (hLHS ▸ le_trans hpow_r hrhs) (Nat.pow_pos (by omega))
      calc (n ^ (t / 3)) ^ 3 = n ^ (3 * (t / 3)) := by rw [← pow_mul, mul_comm]
        _ ≤ n ^ (4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ C.size ^ 3 := hcut
  by_contra hlt; push Not at hlt
  have hpow : C.size ^ 3 < (n ^ (t / 3)) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num); omega

/-- Summary comparison theorem contrasting:
1. Razborov–Alon–Boppana (`MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound`:
   `k ≤ n^{1/4}`, `2^{Ω(√k)}` size lower bound),
2. CKR '22 ALWZ-enhanced `CLIQUE` (`ckr_alwz_clique_master_dichotomy` and
   `ckr_alwz_clique_one_third_lb` up to `k ≤ n^{1/3 - o(1)}`), and
3. Rossman '14 average-case `G(n, n^{-2/(k-1)})` (`> n^{k/4}` for constant `k ≥ 4`). -/
theorem ckr_alwz_clique_one_third_comparison :
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MonotoneCircuit (n * n),
      SeparatesCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ {t n : Nat}, 2 ≤ t → 4 ≤ n →
      (2097152 * 4 * (t ^ 2 + 1) * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)) ^ 3 ≤ n →
      ∀ C : MonotoneCircuit (n * n), SeparatesCliqueColoring n (t ^ 2 + 1) C →
        n ^ (t / 3) ≤ C.size) ∧
    (∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c₀ p ε : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 / 2 → 0 < ε →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
        ∀ C : MonotoneCircuit (n * n), C.WellFormed →
          ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) →
          (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false) →
          (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ)) := by
  exact ⟨fun ht hn C hsep => razborov_alon_boppana_exp_bound ht hn hsep,
    fun ht hn hth C hsep => ckr_alwz_clique_one_third_lb ht hn hth hsep,
    fun {n k} hk hn2k {c₀ p ε} hc₀ hp0 hp_half hε hpeq hn_thresh C hWF hacc hrej =>
      (rossman_monotone_kclique_size_lb hk hn2k hc₀ hp0 hp_half hε hpeq hn_thresh
        C hWF hacc hrej).2⟩

end PNP.CKRRobustSunflowerMonotoneLB
