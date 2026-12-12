/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import PNP.BT13SpecialSubcubeDNFApproxCore
import PNP.BFT97SharpnessAndWitnessTheorem
import PNP.KOS04HalfspaceLearningAndPTFTheorem
import PNP.IndexCodingConfusionAndMinrankGapCore

/-!
# Hamming-Ball Coverings, Unate and PTF Sub-Approximators, and Universal Depth-2 Bounds (`TR13-051` §§4–5)

This module formalizes Sections 4 and 5 (`Lemma 4.1`, `Proposition 4.2`, `Corollary 4.3`, repaired
`Proposition 4.4`, `Lemma 4.5`, `Theorem 2`, `Theorem 3`, `Theorem 4`, and the `[Cho61]` PTF count
needed by Section 5) of Eric Blais and Li-Yang Tan, *"Approximating Boolean functions with depth-2
circuits"*, *ECCC* TR13-051 (`https://eccc.weizmann.ac.il/report/2013/051/`), *CCC '13*
(`https://doi.org/10.1109/ccc.2013.17`), and *SIAM J. Comput.* 44(5), 2015
(`https://doi.org/10.1137/14097402x`), without Theorems 13–14 (`[KP88]` omitted):

1. **Hamming Geometry, `Lemma 4.5`, and Binomial-Entropy Bounds (`Section 1`):**
   - `hammingDist`, `hammingBall`, `hammingSphere`, `hammingBallVol`, exact sphere/ball counts,
     surface-to-volume inequality `lem_4_5_surface_to_volume` (`Vol(d - 1) ≤ (d / (n - d + 1)) Vol(d)`),
     and elementary binomial-entropy upper (`Vol(n, d) ≤ 2^{H(p) n}`) and lower
     (`C(n, d) ≥ 2^{H(d/n) n} / (n + 1)`) bounds.
2. **Greedy Cover and Sub-Approximators (`Section 2`):**
   - `lem_4_1_hamming_ball_cover`: deterministic greedy cover of all but a `δ` fraction of `{0,1}^n`
     using `⌈ln(1/δ) · 2^n / Vol(n, d)⌉` Hamming balls of radius `d`.
   - `prop_4_2_ball_dnf` and `cor_4_3_ball_unate`: width-`(n - d)` DNF (conjoining literals on the
     `n - d` matching coordinates `y_i = z_i`, fixing the paper proof's `y_i ≠ z_i` slip so width
     is `n - d` and `g` rejects all inputs at distance `> d`) and uniform-polarity unate
     sub-approximator on a Hamming ball.
   - `prop_4_4_ball_ptf_repaired` (`[BT13-E2]`): fixes the paper's threshold `θ = n - d + 1/(2 C(n,d))`
     and inverted sign inequalities by using `θ = n - d + 1/(4 C(n, d))` in `HasPTFDegree`.
   - Bridges between `HasPTFDegree f 1`, `IsHalfspace f`, and `IsUnate f`.
3. **Theorems 2, 3, 4 and Inline `[Cho61]` PTF Count (`Section 3`):**
   - `thm_2_universal_dnf_width` (`(1 - Ω(ε / log(1/ε))) n` width DNF approximator),
   - `thm_3_universal_unate_approx` (`2^{(1 - Ω_ε(1)) n}` unate disjunction/intersection),
   - `thm_4_universal_ptf_approx` (`O_ε(2^n / Vol(n, d))` degree-`d` PTF intersection and explicit
     `O((d ln n) / n)` / `ε + O_{d,ε}(1/n)` constant-`d` corollaries), and
   - `cho61_ptf_count_le`: Chow's degree-`d` PTF counting bound via linear dependence of evaluations
     against `{χ_S : |S| ≤ d}` together with `BFT97SharpnessAndWitnessTheorem.sauer_shelah_tight_hamming_ball`.
-/

set_option autoImplicit false

namespace PNP.BT13HammingCoverUnatePTFCore

open scoped BigOperators
open Finset
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.BT13SpecialSubcubeDNFApproxCore
open PNP.BFT97SixHypothesesAndSauerCore
open PNP.BFT97SharpnessAndWitnessTheorem
open PNP.KOS04PeresHalfspaceNoiseCore
open PNP.KOS04HalfspaceLearningAndPTFTheorem
open PNP.HypergraphEntropy
open PNP.IndexCodingConfusionAndMinrankGapCore

/-! ## Section 1: Hamming Metric, Surface-to-Volume Ratio (`Lem 4.5`), and Binomial Entropy Bounds -/

section HammingGeometry

/-- Hamming distance `dist(x, y) = |{i : Fin n | x i ≠ y i}|`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

/-- Hamming distance is reflexive: `hammingDist x x = 0`. -/
@[simp] theorem hammingDist_self {n : ℕ} (x : Fin n → Bool) : hammingDist x x = 0 := by
  simp [hammingDist]

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {n : ℕ} (x y : Fin n → Bool) : hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

/-- `hammingDist x y = 0` iff `x = y`. -/
theorem hammingDist_eq_zero_iff {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

/-- Hamming distance is at most `n`. -/
theorem hammingDist_le_n {n : ℕ} (x y : Fin n → Bool) : hammingDist x y ≤ n := by
  unfold hammingDist
  calc (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- Triangle inequality for Hamming distance. -/
theorem hammingDist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  have hsub : Finset.univ.filter (fun i : Fin n => x i ≠ z i) ⊆
      Finset.univ.filter (fun i : Fin n => x i ≠ y i) ∪
        Finset.univ.filter (fun i : Fin n => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra hnone
    push Not at hnone
    exact hi (hnone.1.trans hnone.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Hamming distance to the bit-complement `(fun i => !(x i))` equals `n - hammingDist x z`. -/
theorem hammingDist_not_left {n : ℕ} (x z : Fin n → Bool) :
    hammingDist (fun i => !(x i)) z = n - hammingDist x z := by
  unfold hammingDist
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => (!x i) ≠ z i))
      (Finset.univ.filter (fun i : Fin n => x i ≠ z i)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2
    cases hx : x i <;> cases hz : z i <;> simp_all
  have hunion :
      Finset.univ.filter (fun i : Fin n => (!x i) ≠ z i) ∪
        Finset.univ.filter (fun i : Fin n => x i ≠ z i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> cases z i <;> simp
  have hsum : (Finset.univ.filter (fun i : Fin n => (!x i) ≠ z i)).card +
      (Finset.univ.filter (fun i : Fin n => x i ≠ z i)).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle : (Finset.univ.filter (fun i : Fin n => x i ≠ z i)).card ≤ n := by omega
  dsimp only
  omega

/-- Hamming distance after flipping coordinate `i` changes by `+1` when `x i = z i` and `-1`
when `x i ≠ z i`. -/
theorem hammingDist_flipBit {n : ℕ} (x z : Fin n → Bool) (i : Fin n) :
    (x i = z i → hammingDist (flipBit x i) z = hammingDist x z + 1) ∧
    (x i ≠ z i → hammingDist (flipBit x i) z + 1 = hammingDist x z) := by
  have heq_erase :
      (Finset.univ.filter (fun j : Fin n => flipBit x i j ≠ z j)).erase i =
        (Finset.univ.filter (fun j : Fin n => x j ≠ z j)).erase i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hd⟩
      exact ⟨hne, by rwa [flipBit_ne x hne] at hd⟩
    · rintro ⟨hne, hd⟩
      exact ⟨hne, by rwa [flipBit_ne x hne]⟩
  constructor
  · intro hxi
    have hi_src : i ∉ Finset.univ.filter (fun j : Fin n => x j ≠ z j) := by simp [hxi]
    have hi_dst : i ∈ Finset.univ.filter (fun j : Fin n => flipBit x i j ≠ z j) := by
      simp [flipBit_self, hxi]
    have h1 := Finset.card_erase_add_one hi_dst
    have h2 : ((Finset.univ.filter (fun j : Fin n => x j ≠ z j)).erase i).card =
        hammingDist x z := by
      rw [Finset.erase_eq_of_notMem hi_src]
      rfl
    unfold hammingDist at h2 ⊢
    rw [← h1, heq_erase, h2]
  · intro hxi
    have hi_src : i ∈ Finset.univ.filter (fun j : Fin n => x j ≠ z j) := by simp [hxi]
    have hi_dst : i ∉ Finset.univ.filter (fun j : Fin n => flipBit x i j ≠ z j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipBit_self, not_not]
      cases hx : x i <;> cases hz : z i <;> simp_all
    have h1 := Finset.card_erase_add_one hi_src
    have h2 : ((Finset.univ.filter (fun j : Fin n => flipBit x i j ≠ z j)).erase i).card =
        hammingDist (flipBit x i) z := by
      rw [Finset.erase_eq_of_notMem hi_dst]
      rfl
    unfold hammingDist at h2 ⊢
    rw [← h1, ← heq_erase, h2]

/-- Closed Hamming ball of radius `d` centered at `z`: `{x | hammingDist x z ≤ d}`. -/
def hammingBall {n : ℕ} (z : Fin n → Bool) (d : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x : Fin n → Bool => hammingDist x z ≤ d)

/-- Hamming sphere of radius `k` centered at `z`: `{x | hammingDist x z = k}`. -/
def hammingSphere {n : ℕ} (z : Fin n → Bool) (k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x : Fin n → Bool => hammingDist x z = k)

/-- Volume `Vol(n, d) = ∑_{k ≤ d} C(n, k)` of a radius-`d` Hamming ball in `{0, 1}^n`. -/
def hammingBallVol (n d : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (d + 1), Nat.choose n k

/-- The Hamming sphere of radius `k` around any center `z` has cardinality `Nat.choose n k`. -/
theorem card_hammingSphere {n : ℕ} (z : Fin n → Bool) (k : ℕ) :
    (hammingSphere z k).card = Nat.choose n k := by
  have hbij : (hammingSphere z k).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij
      (fun x _ => Finset.univ.filter (fun i : Fin n => x i ≠ z i)) ?_ ?_ ?_
    · intro x hx
      simp only [hammingSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ heq
      funext i
      have him : (i ∈ Finset.univ.filter (fun j => x₁ j ≠ z j)) ↔
          (i ∈ Finset.univ.filter (fun j => x₂ j ≠ z j)) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at him
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> cases hz : z i <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      let x : Fin n → Bool := fun i => if i ∈ S then !(z i) else z i
      have hdiff : Finset.univ.filter (fun i : Fin n => x i ≠ z i) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
        by_cases hi : i ∈ S <;> simp [hi]
      refine ⟨x, ?_, hdiff⟩
      simp only [hammingSphere, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold hammingDist
      rw [hdiff]
      exact hS.2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact volume of a Hamming ball of radius `d` around any center `z`. -/
theorem card_hammingBall {n : ℕ} (z : Fin n → Bool) (d : ℕ) :
    (hammingBall z d).card = hammingBallVol n d := by
  unfold hammingBall hammingBallVol
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → Bool => hammingDist x z) (t := Finset.range (d + 1))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hset : (Finset.univ.filter (fun x => hammingDist x z ≤ d)).filter
        (fun x => hammingDist x z = k) = hammingSphere z k := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingSphere]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [hset, card_hammingSphere z k]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hx))

/-- Every Hamming ball is nonempty (`0 < Vol(n, d)`). -/
theorem hammingBallVol_pos (n d : ℕ) : 0 < hammingBallVol n d := by
  have hz : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
  have h1 : Nat.choose n 0 ≤ hammingBallVol n d :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
  rw [Nat.choose_zero_right] at h1
  exact h1

/-- `Vol(n, d) ≤ 2^n` for all `n, d`. -/
theorem hammingBallVol_le_two_pow (n d : ℕ) : hammingBallVol n d ≤ 2 ^ n := by
  let z0 : Fin n → Bool := fun _ => false
  rw [← card_hammingBall z0 d]
  calc (hammingBall z0 d).card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Whenever `2 * d < n`, `2 * Vol(n, d) ≤ 2^n`. -/
theorem hammingBallVol_le_half_two_pow {n d : ℕ} (hd : 2 * d < n) :
    2 * hammingBallVol n d ≤ 2 ^ n := by
  let z0 : Fin n → Bool := fun _ => false
  let B := hammingBall z0 d
  let Bc := B.image (fun x i => !(x i))
  have hdisj : Disjoint B Bc := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Bc, Finset.mem_image] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    simp only [B, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hy
    rw [hammingDist_not_left] at hx1
    omega
  have hcard_eq : Bc.card = B.card :=
    Finset.card_image_of_injective B fun x y hxy => by
      funext i
      have hi := congrFun hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
  have hle : B.card + Bc.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcard_eq,
    card_hammingBall z0 d] at hle
  omega

/-- **Surface-to-Volume Combinatorial Inequality (`Lem 4.5` in `ℕ`):**
For `1 ≤ d ≤ n`, `(n - d + 1) * Vol(n, d - 1) ≤ d * Vol(n, d)` by double counting bit flips. -/
theorem lem_4_5_surface_to_volume_nat {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (n - d + 1) * hammingBallVol n (d - 1) ≤ d * hammingBallVol n d := by
  let z0 : Fin n → Bool := fun _ => false
  let E₁ : Finset ((Fin n → Bool) × Fin n) :=
    Finset.univ.filter (fun xi => xi.1 ∈ hammingBall z0 (d - 1) ∧ xi.1 xi.2 = z0 xi.2)
  let E₂ : Finset ((Fin n → Bool) × Fin n) :=
    Finset.univ.filter (fun yi => yi.1 ∈ hammingBall z0 d ∧ yi.1 yi.2 ≠ z0 yi.2)
  have hE1_ge : (n - d + 1) * hammingBallVol n (d - 1) ≤ E₁.card := by
    have hfib : E₁.card = ∑ x ∈ hammingBall z0 (d - 1),
        (Finset.univ.filter (fun i : Fin n => x i = z0 i)).card := by
      have heq : E₁ = (hammingBall z0 (d - 1)).biUnion (fun x =>
          (Finset.univ.filter (fun i : Fin n => x i = z0 i)).map
            ⟨fun i => (x, i), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
        ext ⟨x, i⟩
        simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨hx, hxi⟩
          exact ⟨x, hx, i, hxi, rfl⟩
        · rintro ⟨x', hx', i', hi', hpair⟩
          rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact ⟨hx', hi'⟩
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨x, i⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        have hx1 : x₁ = x := (Prod.ext_iff.mp h1').1
        have hx2 : x₂ = x := (Prod.ext_iff.mp h2').1
        exact hne (hx1.trans hx2.symm)
    rw [hfib, ← card_hammingBall z0 (d - 1), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hcomp : (Finset.univ.filter (fun i : Fin n => x i = z0 i)).card + hammingDist x z0 = n := by
      unfold hammingDist
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin n => x i = z0 i))
          (Finset.univ.filter (fun i : Fin n => x i ≠ z0 i)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      have hunion :
          Finset.univ.filter (fun i : Fin n => x i = z0 i) ∪
            Finset.univ.filter (fun i : Fin n => x i ≠ z0 i) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact eq_or_ne (x i) (z0 i)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hE1_le_E2 : E₁.card ≤ E₂.card := by
    refine Finset.card_le_card_of_injOn (fun xi => (flipBit xi.1 xi.2, xi.2)) ?_ ?_
    · rintro ⟨x, i⟩ hx
      simp only [E₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        hammingBall] at hx
      have hinc := (hammingDist_flipBit x z0 i).1 hx.2
      simp only [E₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        hammingBall]
      refine ⟨by omega, ?_⟩
      simp [flipBit_self, hx.2]
    · rintro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
      have hprod := Prod.ext_iff.mp heq
      have hi : i₁ = i₂ := hprod.2
      subst hi
      have hfl := hprod.1
      have hx : x₁ = x₂ := by
        have := congrArg (fun u => flipBit u i₁) hfl
        simpa using this
      exact Prod.ext hx rfl
  have hE2_le : E₂.card ≤ d * hammingBallVol n d := by
    have hfib : E₂.card = ∑ y ∈ hammingBall z0 d,
        (Finset.univ.filter (fun i : Fin n => y i ≠ z0 i)).card := by
      have heq : E₂ = (hammingBall z0 d).biUnion (fun y =>
          (Finset.univ.filter (fun i : Fin n => y i ≠ z0 i)).map
            ⟨fun i => (y, i), fun _ _ h => by injection h⟩) := by
        ext ⟨y, i⟩
        simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨hy, hyi⟩
          exact ⟨y, hy, i, hyi, rfl⟩
        · rintro ⟨y', hy', i', hi', hpair⟩
          rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact ⟨hy', hi'⟩
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => Finset.card_map _
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨y, i⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        have hy1 : y₁ = y := (Prod.ext_iff.mp h1').1
        have hy2 : y₂ = y := (Prod.ext_iff.mp h2').1
        exact hne (hy1.trans hy2.symm)
    rw [hfib, ← card_hammingBall z0 d, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy
  exact hE1_ge.trans (hE1_le_E2.trans hE2_le)

/-- **Surface-to-Volume Inequality (`Lem 4.5`):** for `1 ≤ d ≤ n`,
`Vol(n, d - 1) ≤ (d / (n - d + 1)) · Vol(n, d)`. -/
theorem lem_4_5_surface_to_volume {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (hammingBallVol n (d - 1) : ℝ) ≤
      (d : ℝ) / ((n - d + 1 : ℕ) : ℝ) * (hammingBallVol n d : ℝ) := by
  have hden_pos : (0 : ℝ) < ((n - d + 1 : ℕ) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]
  exact_mod_cast lem_4_5_surface_to_volume_nat hd1 hdn

/-- **Rho-Parameterized `Lem 4.5`:** whenever `1 ≤ d`, `(d : ℝ) ≤ ρ * n`, and `ρ ≤ 1 / 2`,
we have `Vol(n, d - 1) ≤ 2 * ρ * Vol(n, d)`. -/
theorem lem_4_5_surface_to_volume_rho {n d : ℕ} {ρ : ℝ}
    (hd1 : 1 ≤ d) (hρn : (d : ℝ) ≤ ρ * (n : ℝ)) (hρ_half : ρ ≤ 1 / 2) :
    (hammingBallVol n (d - 1) : ℝ) ≤ 2 * ρ * (hammingBallVol n d : ℝ) := by
  have hρ_pos : 0 < ρ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_contra hle
    push Not at hle
    have : ρ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hn_nonneg
    linarith
  have h2d_le_n : 2 * d ≤ n := by
    have h1 : (2 : ℝ) * (d : ℝ) ≤ 2 * (ρ * (n : ℝ)) := by linarith
    have h2 : (2 : ℝ) * (ρ * (n : ℝ)) ≤ (n : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact_mod_cast (by linarith : (2 * d : ℝ) ≤ n)
  have hdn : d ≤ n := by omega
  have hbase := lem_4_5_surface_to_volume hd1 hdn
  have hn_cast : ((n - d + 1 : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hdn, Nat.cast_one]
  have hden_ge : (n : ℝ) / 2 ≤ ((n - d + 1 : ℕ) : ℝ) := by
    rw [hn_cast]
    have : (2 * d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2d_le_n
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : (0 : ℝ) < ((n - d + 1 : ℕ) : ℝ) := by positivity
  have hratio : (d : ℝ) / ((n - d + 1 : ℕ) : ℝ) ≤ 2 * ρ := by
    rw [div_le_iff₀ hden_pos]
    calc (d : ℝ) ≤ ρ * (n : ℝ) := hρn
      _ = 2 * ρ * ((n : ℝ) / 2) := by ring
      _ ≤ 2 * ρ * ((n - d + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
  refine hbase.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))

/-- Exact binary-entropy identity `p^(p n) * (1 - p)^((1 - p) n) = 2^(-(h₂(p) * n))`
for `0 < p < 1`. -/
theorem pow_mul_one_sub_pow_eq_two_pow_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) :
    p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) =
      (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hp_rpow : p ^ (p * (n : ℝ)) = (2 : ℝ) ^ (p * (n : ℝ) * Real.logb 2 p) := by
    nth_rw 1 [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp0]
    rw [← Real.rpow_mul (by norm_num), mul_comm (Real.logb 2 p)]
  have hq_rpow : (1 - p) ^ ((1 - p) * (n : ℝ)) =
      (2 : ℝ) ^ ((1 - p) * (n : ℝ) * Real.logb 2 (1 - p)) := by
    nth_rw 1 [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hq0]
    rw [← Real.rpow_mul (by norm_num), mul_comm (Real.logb 2 (1 - p))]
  rw [hp_rpow, hq_rpow, ← Real.rpow_add (by norm_num)]
  congr 1
  unfold binaryEntropy
  ring

/-- **Binomial-Sum Entropy Upper Bound:** for `0 < p ≤ 1 / 2` and `d ≤ p * n`,
`Vol(n, d) ≤ 2 ^ (binaryEntropy p * n)`. -/
theorem hammingBallVol_le_two_pow_binaryEntropy {n d : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hd : (d : ℝ) ≤ p * (n : ℝ)) :
    (hammingBallVol n d : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) := by
  have hp1 : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hdn : d ≤ n := by
    have : (d : ℝ) ≤ (n : ℝ) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast this
  have hratio_le1 : p / (1 - p) ≤ 1 := by
    rw [div_le_one hq0]
    linarith
  have hexp_le : (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) ≤
      p ^ d * (1 - p) ^ (n - d) := by
    rw [← pow_mul_one_sub_pow_eq_two_pow_binaryEntropy hp0 hp1 n]
    have hr1 : (p / (1 - p)) ^ (p * (n : ℝ)) ≤ (p / (1 - p)) ^ (d : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hp0 hq0) hratio_le1 hd
    have hmul := mul_le_mul_of_nonneg_right hr1 (Real.rpow_nonneg hq0.le (n : ℝ))
    have hL : (p / (1 - p)) ^ (p * (n : ℝ)) * (1 - p) ^ (n : ℝ) =
        p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) := by
      calc (p / (1 - p)) ^ (p * (n : ℝ)) * (1 - p) ^ (n : ℝ)
          = p ^ (p * (n : ℝ)) * ((1 - p) ^ (n : ℝ) / (1 - p) ^ (p * (n : ℝ))) := by
              rw [Real.div_rpow hp0.le hq0.le]; ring
        _ = p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) := by
              rw [← Real.rpow_sub hq0]
              congr 2; ring
    have hR : (p / (1 - p)) ^ (d : ℝ) * (1 - p) ^ (n : ℝ) =
        p ^ d * (1 - p) ^ (n - d) := by
      calc (p / (1 - p)) ^ (d : ℝ) * (1 - p) ^ (n : ℝ)
          = p ^ (d : ℝ) * ((1 - p) ^ (n : ℝ) / (1 - p) ^ (d : ℝ)) := by
              rw [Real.div_rpow hp0.le hq0.le]; ring
        _ = p ^ d * (1 - p) ^ (n - d) := by
              rw [← Real.rpow_sub hq0, Real.rpow_natCast]
              have hdiff : (n : ℝ) - (d : ℝ) = ((n - d : ℕ) : ℝ) := (Nat.cast_sub hdn).symm
              rw [hdiff, Real.rpow_natCast]
    rw [hL, hR] at hmul
    exact hmul
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (Nat.choose n k : ℝ) * (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) ≤
        (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := hkd.trans hdn
    have hk_mono : p ^ d * (1 - p) ^ (n - d) ≤ p ^ k * (1 - p) ^ (n - k) := by
      have hdiff : p ^ d = p ^ k * p ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hkd]
      have hdiff2 : (1 - p) ^ (n - k) = (1 - p) ^ (d - k) * (1 - p) ^ (n - d) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hdiff, hdiff2]
      have hpow_le : p ^ (d - k) ≤ (1 - p) ^ (d - k) :=
        pow_le_pow_left₀ hp0.le (by linarith) _
      calc p ^ k * p ^ (d - k) * (1 - p) ^ (n - d)
          = p ^ k * (p ^ (d - k) * (1 - p) ^ (n - d)) := by ring
        _ ≤ p ^ k * ((1 - p) ^ (d - k) * (1 - p) ^ (n - d)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hq0.le _)) (pow_nonneg hp0.le _)
        _ = p ^ k * ((1 - p) ^ (d - k) * (1 - p) ^ (n - d)) := rfl
    exact mul_le_mul_of_nonneg_left (hexp_le.trans hk_mono) (Nat.cast_nonneg _)
  have hsum_le :
      (hammingBallVol n d : ℝ) * (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) ≤ 1 := by
    unfold hammingBallVol
    rw [Nat.cast_sum, Finset.sum_mul]
    have h1 := Finset.sum_le_sum hterm
    have hsub : Finset.range (d + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    have h2 : ∑ k ∈ Finset.range (d + 1), (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) ≤
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hbin : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) =
        (p + (1 - p)) ^ n := by
      have hb := add_pow p (1 - p) n
      rw [hb]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hbin, show p + (1 - p) = (1 : ℝ) by ring, one_pow] at h2
    exact h1.trans h2
  calc (hammingBallVol n d : ℝ)
      = ((hammingBallVol n d : ℝ) * (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ)))) *
          (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ 1 * (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) := one_mul _

/-- **Binomial-Coefficient Entropy Lower Bound:** for `1 ≤ d < n`,
`2 ^ (binaryEntropy (d / n) * n) ≤ (n + 1) * Nat.choose n d ≤ (n + 1) * Vol(n, d)`. -/
theorem two_pow_binaryEntropy_le_mul_choose {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (2 : ℝ) ^ (binaryEntropy ((d : ℝ) / (n : ℝ)) * (n : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n d : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := (d : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hd1) hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hdn)
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  let term : ℕ → ℝ := fun k => (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k))
  have hstep_up : ∀ k, k < d → term k ≤ term (k + 1) := by
    intro k hk
    have hkn : k < n := hk.trans hdn
    have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
      have hnat : (Nat.choose n (k + 1)) * (k + 1) = (Nat.choose n k) * (n - k) :=
        Nat.choose_succ_right_eq n k
      exact_mod_cast (by linarith : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k)
    have hnk : 1 - p = ((n - d : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [p]
      rw [Nat.cast_sub hdn.le]
      field_simp [hn_pos.ne']
    have hdiff : (n - k : ℕ) = (n - (k + 1)) + 1 := by omega
    have hpk1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
    have hqk : (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) := by
      conv_lhs => rw [hdiff, pow_succ]
    dsimp only [term]
    rw [hpk1, hqk]
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)
    calc ((k + 1 : ℕ) : ℝ) * ((Nat.choose n k : ℝ) * (p ^ k * ((1 - p) ^ (n - (k + 1)) * (1 - p))))
        = p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((Nat.choose n k : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 - p))) := by ring
      _ ≤ p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((Nat.choose n k : ℝ) * (((n - k : ℕ) : ℝ) * p)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by positivity)
          rw [hnk]
          dsimp only [p]
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
          have hnat_ineq : (k + 1) * (n - d) ≤ (n - k) * d := by
            have hk1 : k + 1 ≤ d := hk
            have hnd : n - d ≤ n - k := by omega
            nlinarith
          exact_mod_cast hnat_ineq
      _ = p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ)) * p) := by ring
      _ = p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ)) * p) := by rw [← hch]
      _ = ((k + 1 : ℕ) : ℝ) *
            ((Nat.choose n (k + 1) : ℝ) * (p ^ k * p * (1 - p) ^ (n - (k + 1)))) := by ring
  have hstep_dn : ∀ k, d ≤ k → k < n → term (k + 1) ≤ term k := by
    intro k hk hkn
    have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
      have hnat : (Nat.choose n (k + 1)) * (k + 1) = (Nat.choose n k) * (n - k) :=
        Nat.choose_succ_right_eq n k
      exact_mod_cast (by linarith : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k)
    have hnk : 1 - p = ((n - d : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [p]
      rw [Nat.cast_sub hdn.le]
      field_simp [hn_pos.ne']
    have hdiff : (n - k : ℕ) = (n - (k + 1)) + 1 := by omega
    have hpk1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
    have hqk : (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) := by
      conv_lhs => rw [hdiff, pow_succ]
    dsimp only [term]
    rw [hpk1, hqk]
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)
    calc ((k + 1 : ℕ) : ℝ) * ((Nat.choose n (k + 1) : ℝ) * (p ^ k * p * (1 - p) ^ (n - (k + 1))))
        = p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ)) * p) := by ring
      _ = p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ)) * p) := by rw [hch]
      _ = p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((Nat.choose n k : ℝ) * (((n - k : ℕ) : ℝ) * p)) := by ring
      _ ≤ p ^ k * (1 - p) ^ (n - (k + 1)) *
            ((Nat.choose n k : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 - p))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by positivity)
          rw [hnk]
          dsimp only [p]
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
          have hnat_ineq : (n - k) * d ≤ (k + 1) * (n - d) := by
            have hnk_le : n - k ≤ n - d := by omega
            nlinarith
          exact_mod_cast hnat_ineq
      _ = ((k + 1 : ℕ) : ℝ) * ((Nat.choose n k : ℝ) * (p ^ k * ((1 - p) ^ (n - (k + 1)) * (1 - p)))) := by
          ring
  have hle_below : ∀ m k, k + m = d → term k ≤ term d := by
    intro m
    induction m with
    | zero =>
        intro k hk
        obtain rfl : k = d := by omega
        exact le_rfl
    | succ m ih =>
        intro k hk
        exact (hstep_up k (by omega)).trans (ih (k + 1) (by omega))
  have hle_above : ∀ k, d ≤ k → k ≤ n → term k ≤ term d := by
    intro k hdk
    induction k, hdk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m hm ih =>
        intro hm_le
        exact (hstep_dn m hm (by omega)).trans (ih (by omega))
  have hmax : ∀ k ∈ Finset.range (n + 1), term k ≤ term d := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases le_or_gt k d with hkd | hdk
    · exact hle_below (d - k) k (by omega)
    · exact hle_above k hdk.le hkn
  have hbin : ∑ k ∈ Finset.range (n + 1), term k = 1 := by
    calc ∑ k ∈ Finset.range (n + 1), term k
        = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by dsimp only [term]; ring
      _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
      _ = 1 := by simp
  have hsum_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * term d := by
    rw [← hbin]
    calc ∑ k ∈ Finset.range (n + 1), term k
        ≤ ∑ _k ∈ Finset.range (n + 1), term d := Finset.sum_le_sum hmax
      _ = ((n + 1 : ℕ) : ℝ) * term d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow_eq : p ^ d * (1 - p) ^ (n - d) = (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) := by
    rw [← pow_mul_one_sub_pow_eq_two_pow_binaryEntropy hp0 hp1 n]
    have hpn : p * (n : ℝ) = (d : ℝ) := by
      dsimp only [p]
      field_simp [hn_pos.ne']
    have hqn : (1 - p) * (n : ℝ) = ((n - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub hdn.le]
      dsimp only [p]
      field_simp [hn_pos.ne']
    rw [hpn, hqn, Real.rpow_natCast, Real.rpow_natCast]
  have htermd : term d = (Nat.choose n d : ℝ) * (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) := by
    dsimp only [term]
    rw [hpow_eq]
  rw [htermd] at hsum_le
  calc (2 : ℝ) ^ (binaryEntropy ((d : ℝ) / (n : ℝ)) * (n : ℝ))
      = 1 * (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) := (one_mul _).symm
    _ ≤ (((n + 1 : ℕ) : ℝ) * ((Nat.choose n d : ℝ) * (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))))) *
          (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n d : ℝ) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel,
          Real.rpow_zero, mul_one]

/-- `Vol(n, d) ≥ C(n, d)` for every `n, d`. -/
theorem choose_le_hammingBallVol (n d : ℕ) : Nat.choose n d ≤ hammingBallVol n d :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self d))

end HammingGeometry

/-! ## Section 2: Greedy Ball Cover (`Lem 4.1`), Sub-Approximators (`Prop 4.2`, `Cor 4.3`, Repaired `Prop 4.4`) -/

section GreedyCoverAndSubApproximators

private lemma greedy_cover_step {n d : ℕ} (U : Finset (Fin n → Bool)) (_hU : U.Nonempty) :
    ∃ z : Fin n → Bool,
      ((U \ hammingBall z d).card : ℝ) ≤
        (U.card : ℝ) * (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) := by
  have hdouble :
      ∑ z : Fin n → Bool, (U ∩ hammingBall z d).card = U.card * hammingBallVol n d := by
    have hcomm :
        ∑ z : Fin n → Bool, (U ∩ hammingBall z d).card =
          ∑ x ∈ U, (hammingBall x d).card := by
      have hite : ∀ z x : Fin n → Bool,
          (if x ∈ hammingBall z d then (1 : ℕ) else 0) =
            if z ∈ hammingBall x d then 1 else 0 := by
        intro z x
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, hammingDist_comm]
      calc ∑ z : Fin n → Bool, (U ∩ hammingBall z d).card
          = ∑ z : Fin n → Bool, ∑ x ∈ U, if x ∈ hammingBall z d then (1 : ℕ) else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
        _ = ∑ x ∈ U, ∑ z : Fin n → Bool, if z ∈ hammingBall x d then (1 : ℕ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => hite z x
        _ = ∑ x ∈ U, (hammingBall x d).card := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hcomm]
    simp_rw [card_hammingBall _ d, Finset.sum_const, smul_eq_mul]
  have hex : ∃ z : Fin n → Bool,
      U.card * hammingBallVol n d ≤ 2 ^ n * (U ∩ hammingBall z d).card := by
    by_contra hnone
    push Not at hnone
    have hsum_lt :
        ∑ z : Fin n → Bool, (2 ^ n * (U ∩ hammingBall z d).card) <
          ∑ _z : Fin n → Bool, (U.card * hammingBallVol n d) :=
      Finset.sum_lt_sum (fun z _ => (hnone z).le)
        ⟨fun _ => false, Finset.mem_univ _, hnone _⟩
    rw [← Finset.mul_sum, hdouble, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, smul_eq_mul, mul_comm (2 ^ n)] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, ?_⟩
  have hsplit : (U \ hammingBall z d).card + (U ∩ hammingBall z d).card = U.card := by
    have hs := Finset.card_sdiff_add_card_inter U (hammingBall z d)
    exact hs
  have hreal_inter : (U.card : ℝ) * (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n ≤
      ((U ∩ hammingBall z d).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by linarith : U.card * hammingBallVol n d ≤ (U ∩ hammingBall z d).card * 2 ^ n)
  have hreal_split : ((U \ hammingBall z d).card : ℝ) + ((U ∩ hammingBall z d).card : ℝ) =
      (U.card : ℝ) := by exact_mod_cast hsplit
  rw [mul_sub, mul_one, mul_div_assoc']
  linarith

private lemma greedy_cover_iter {n d : ℕ} (t : ℕ) :
    ∃ centers : List (Fin n → Bool), centers.length = t ∧
      ((Finset.univ.filter (fun x : Fin n → Bool =>
          ∀ z ∈ centers, x ∉ hammingBall z d)).card : ℝ) ≤
        (2 : ℝ) ^ n * (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) ^ t := by
  induction t with
  | zero =>
      refine ⟨[], rfl, ?_⟩
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, pow_zero, mul_one, le_rfl]
  | succ t ih =>
      obtain ⟨cs, hlen, hcard⟩ := ih
      let U : Finset (Fin n → Bool) :=
        Finset.univ.filter (fun x : Fin n → Bool => ∀ z ∈ cs, x ∉ hammingBall z d)
      have hfac_nn : 0 ≤ 1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n := by
        have hle : (hammingBallVol n d : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast hammingBallVol_le_two_pow n d
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hle
      by_cases hU : U.Nonempty
      · obtain ⟨z, hz⟩ := greedy_cover_step U hU
        refine ⟨z :: cs, by simp [hlen], ?_⟩
        have hU_next : Finset.univ.filter (fun x : Fin n → Bool =>
            ∀ w ∈ z :: cs, x ∉ hammingBall w d) = U \ hammingBall z d := by
          ext x
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
            forall_eq_or_imp, Finset.mem_sdiff]
          tauto
        rw [hU_next]
        calc ((U \ hammingBall z d).card : ℝ)
            ≤ (U.card : ℝ) * (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) := hz
          _ ≤ ((2 : ℝ) ^ n * (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) ^ t) *
                (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_right hcard hfac_nn
          _ = (2 : ℝ) ^ n * (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) ^ (t + 1) := by
              rw [pow_succ]; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hU
        refine ⟨(fun _ => false) :: cs, by simp [hlen], ?_⟩
        have hsub : Finset.univ.filter (fun x : Fin n → Bool =>
            ∀ w ∈ (fun _ => false) :: cs, x ∉ hammingBall w d) ⊆ U := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
            forall_eq_or_imp, U] at hx ⊢
          exact hx.2
        have hzero : (Finset.univ.filter (fun x : Fin n → Bool =>
            ∀ w ∈ (fun _ => false) :: cs, x ∉ hammingBall w d)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hmem := hsub hx
          rw [hU] at hmem
          cases hmem
        rw [hzero, Nat.cast_zero]
        exact mul_nonneg (by positivity) (pow_nonneg hfac_nn _)

/-- **Greedy Hamming-Ball Covering (`Lemma 4.1`):**
For every `n`, `d`, and `0 < δ ≤ 1`, there exists a list `centers` of at most
`⌈ln(1/δ) · 2^n / Vol(n, d)⌉` centers such that the Hamming balls `B(z, d)` (`z ∈ centers`)
cover all but at most a `δ` fraction of `{0, 1}^n`. -/
theorem lem_4_1_hamming_ball_cover (n d : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ centers : List (Fin n → Bool),
      centers.length ≤ Nat.ceil (Real.log (1 / δ) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) ∧
      ((Finset.univ.filter (fun x : Fin n → Bool =>
          ∀ z ∈ centers, x ∉ hammingBall z d)).card : ℝ) ≤ δ * (2 : ℝ) ^ n := by
  let t : ℕ := Nat.ceil (Real.log (1 / δ) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ))
  obtain ⟨centers, hlen, hcard⟩ := greedy_cover_iter (n := n) (d := d) t
  refine ⟨centers, hlen.le, ?_⟩
  have hvol_pos : (0 : ℝ) < (hammingBallVol n d : ℝ) :=
    Nat.cast_pos.mpr (hammingBallVol_pos n d)
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have ht_ge : Real.log (1 / δ) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) ≤ (t : ℝ) :=
    Nat.le_ceil _
  have hfac_nn : 0 ≤ 1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n := by
    have hle : (hammingBallVol n d : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hammingBallVol_le_two_pow n d
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hle
  have hexp_bound : (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) ^ t ≤ δ := by
    have h1 : 1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n ≤
        Real.exp (-((hammingBallVol n d : ℝ) / (2 : ℝ) ^ n)) := by
      linarith [Real.add_one_le_exp (-((hammingBallVol n d : ℝ) / (2 : ℝ) ^ n))]
    have h2 : (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) ^ t ≤
        Real.exp (-((hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) * (t : ℝ)) := by
      calc (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) ^ t
          ≤ (Real.exp (-((hammingBallVol n d : ℝ) / (2 : ℝ) ^ n))) ^ t :=
            pow_le_pow_left₀ hfac_nn h1 t
        _ = Real.exp (-((hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) * (t : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.log (1 / δ) ≤ ((hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) * (t : ℝ) := by
      have hmul := (div_le_iff₀ hvol_pos).mp ht_ge
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h4 : Real.exp (-((hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) * (t : ℝ)) ≤
        Real.exp (-Real.log (1 / δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h5 : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    exact h2.trans (h4.trans_eq h5)
  calc ((Finset.univ.filter (fun x : Fin n → Bool =>
          ∀ z ∈ centers, x ∉ hammingBall z d)).card : ℝ)
      ≤ (2 : ℝ) ^ n * (1 - (hammingBallVol n d : ℝ) / (2 : ℝ) ^ n) ^ t := hcard
    _ ≤ (2 : ℝ) ^ n * δ := mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = δ * (2 : ℝ) ^ n := mul_comm _ _

/-- Literal term for `y` on a Hamming sphere around `z`: conjoins `x_i = z_i` over all
coordinates where `y i = z i` (exactly `n - d` literals when `hammingDist y z = d`). -/
def ballTerm {n : ℕ} (z y : Fin n → Bool) : Term n :=
  ((List.finRange n).filter (fun i => y i == z i)).map (fun i => ⟨i, z i⟩)

/-- Every literal in `ballTerm z y` has polarity `z l.var`. -/
theorem ballTerm_uniform_polarity {n : ℕ} (z y : Fin n → Bool) :
    ∀ l ∈ ballTerm z y, l.pos = z l.var := by
  intro l hl
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
  rfl

/-- `ballTerm z y` accepts `x` iff `x` agrees with `z` wherever `y` agrees with `z`. -/
theorem ballTerm_eval_iff {n : ℕ} (z y x : Fin n → Bool) :
    (ballTerm z y).eval x = true ↔ ∀ i : Fin n, y i = z i → x i = z i := by
  unfold ballTerm Term.eval
  rw [List.all_eq_true]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · intro h i hyz
    have hlit := h ⟨i, z i⟩ ⟨i, hyz, rfl⟩
    cases hz : z i <;> simp only [Lit.eval, hz, ↓reduceIte, Bool.false_eq_true] at hlit
    · cases hx : x i <;> simp_all
    · exact hlit
  · rintro h l ⟨i, hyz, rfl⟩
    have hx := h i hyz
    cases hz : z i <;> simp [Lit.eval, hx, hz]

/-- Width of `ballTerm z y` equals `n - hammingDist y z`. -/
theorem ballTerm_length {n : ℕ} (z y : Fin n → Bool) :
    (ballTerm z y).length = n - hammingDist y z := by
  unfold ballTerm
  rw [List.length_map]
  have hnd : ((List.finRange n).filter (fun i => y i == z i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hto : ((List.finRange n).filter (fun i => y i == z i)).toFinset =
      Finset.univ.filter (fun i : Fin n => y i = z i) := by
    ext i
    simp
  rw [hto]
  have hcomp : (Finset.univ.filter (fun i : Fin n => y i = z i)).card + hammingDist y z = n := by
    unfold hammingDist
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin n => y i = z i))
        (Finset.univ.filter (fun i : Fin n => y i ≠ z i)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion :
        Finset.univ.filter (fun i : Fin n => y i = z i) ∪
          Finset.univ.filter (fun i : Fin n => y i ≠ z i) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact eq_or_ne (y i) (z i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- DNF sub-approximator for `f` restricted to `hammingBall z d`. -/
noncomputable def ballDNF {n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → Bool) (d : ℕ) :
    DNF n :=
  ((Finset.univ.filter (fun y : Fin n → Bool => hammingDist y z = d ∧ f y = true)).toList).map
    (ballTerm z)

/-- **DNF Sub-Approximator on a Hamming Ball (`Proposition 4.2`):**
`ballDNF f z d` has width at most `n - d`, satisfies uniform literal polarity `z`, equals `f` on
the boundary sphere `hammingDist x z = d`, and rejects every input with `hammingDist x z > d`. -/
theorem prop_4_2_ball_dnf {n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → Bool) (d : ℕ) :
    (ballDNF f z d).hasWidth (n - d) ∧
    (∀ T ∈ ballDNF f z d, ∀ l ∈ T, l.pos = z l.var) ∧
    (∀ x : Fin n → Bool, hammingDist x z = d → (ballDNF f z d).eval x = f x) ∧
    (∀ x : Fin n → Bool, d < hammingDist x z → (ballDNF f z d).eval x = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    unfold ballDNF at hT
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨y, ⟨hdy, _⟩, rfl⟩ := hT
    rw [ballTerm_length, hdy]
  · intro T hT
    unfold ballDNF at hT
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨y, _, rfl⟩ := hT
    exact ballTerm_uniform_polarity z y
  · intro x hdx
    cases hfx : f x
    · rw [Bool.eq_false_iff]
      intro hev
      unfold ballDNF DNF.eval at hev
      rw [List.any_eq_true] at hev
      obtain ⟨T, hT, hTev⟩ := hev
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      obtain ⟨y, ⟨hdy, hfy⟩, rfl⟩ := hT
      have hagree := (ballTerm_eval_iff z y x).mp hTev
      have hsub : Finset.univ.filter (fun i : Fin n => x i ≠ z i) ⊆
          Finset.univ.filter (fun i : Fin n => y i ≠ z i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hyz
        exact hi (hagree i hyz)
      have heq_set : Finset.univ.filter (fun i : Fin n => x i ≠ z i) =
          Finset.univ.filter (fun i : Fin n => y i ≠ z i) :=
        Finset.eq_of_subset_of_card_le hsub (by unfold hammingDist at hdx hdy; omega)
      have hxy : x = y := by
        funext i
        have him : (i ∈ Finset.univ.filter (fun j => x j ≠ z j)) ↔
            (i ∈ Finset.univ.filter (fun j => y j ≠ z j)) := by rw [heq_set]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at him
        by_cases hyz : y i = z i
        · exact (hagree i hyz).trans hyz.symm
        · have hxz : x i ≠ z i := him.mpr hyz
          cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all
      subst hxy
      rw [hfx] at hfy
      cases hfy
    · unfold ballDNF DNF.eval
      rw [List.any_eq_true]
      refine ⟨ballTerm z x, List.mem_map.mpr ⟨x, ?_, rfl⟩, (ballTerm_eval_iff z x x).mpr fun _ h => h⟩
      simp [hdx, hfx]
  · intro x hdx
    rw [Bool.eq_false_iff]
    intro hev
    unfold ballDNF DNF.eval at hev
    rw [List.any_eq_true] at hev
    obtain ⟨T, hT, hTev⟩ := hev
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨y, ⟨hdy, _⟩, rfl⟩ := hT
    have hagree := (ballTerm_eval_iff z y x).mp hTev
    have hsub : Finset.univ.filter (fun i : Fin n => x i ≠ z i) ⊆
        Finset.univ.filter (fun i : Fin n => y i ≠ z i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hyz
      exact hi (hagree i hyz)
    have hcard_le : hammingDist x z ≤ hammingDist y z := Finset.card_le_card hsub
    omega

/-- **Unate Sub-Approximator on a Hamming Ball (`Corollary 4.3`):**
For any `f`, center `z`, and radius `d`, there is a unate function `g` matching `f` on
`hammingDist x z = d` and evaluating to `false` for `hammingDist x z > d`. -/
theorem cor_4_3_ball_unate {n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → Bool) (d : ℕ) :
    ∃ g : (Fin n → Bool) → Bool, IsUnate g ∧
      (∀ x : Fin n → Bool, hammingDist x z = d → g x = f x) ∧
      (∀ x : Fin n → Bool, d < hammingDist x z → g x = false) := by
  obtain ⟨_, hpol, hsurf, hout⟩ := prop_4_2_ball_dnf f z d
  exact ⟨(ballDNF f z d).eval, isUnate_of_uniform_polarity_dnf _ z hpol, hsurf, hout⟩

private noncomputable def ptfLinearPart {n : ℕ} (z : Cube n) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if z i then (if x i then 1 else 0) else (if x i then 0 else 1)

private lemma ptfLinearPart_mem_polyDegLE {n : ℕ} (z : Cube n) :
    ptfLinearPart z ∈ polyDegLE n 1 := by
  unfold ptfLinearPart
  have heq : (fun x : Cube n =>
      ∑ i : Fin n, if z i then (if x i then (1 : ℝ) else 0) else (if x i then 0 else 1)) =
      ∑ i : Fin n, fun x : Cube n =>
        if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2 := by
    funext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases z i <;> cases x i <;> simp [sgn]
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hz : z i
  · simp only [hz, ↓reduceIte]
    have h1 : (fun x : Cube n => (1 - sgn (x i)) / 2) =
        ((1 / 2 : ℝ) • (fun _ : Cube n => (1 : ℝ))) - ((1 / 2 : ℝ) • fun x : Cube n => sgn (x i)) := by
      funext x; simp; ring
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (const_mem_polyDegLE 1 1))
      (Submodule.smul_mem _ _ (coord_mem_polyDegLE i))
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have h1 : (fun x : Cube n => (1 + sgn (x i)) / 2) =
        ((1 / 2 : ℝ) • (fun _ : Cube n => (1 : ℝ))) + ((1 / 2 : ℝ) • fun x : Cube n => sgn (x i)) := by
      funext x; simp; ring
    rw [h1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (const_mem_polyDegLE 1 1))
      (Submodule.smul_mem _ _ (coord_mem_polyDegLE i))

private lemma ptfLinearPart_eq {n : ℕ} (z x : Cube n) :
    ptfLinearPart z x = (n : ℝ) - (hammingDist x z : ℝ) := by
  unfold ptfLinearPart hammingDist
  have hterm : ∀ i : Fin n,
      (if z i then (if x i then (1 : ℝ) else 0) else (if x i then 0 else 1)) =
        if x i = z i then 1 else 0 := by
    intro i
    cases z i <;> cases x i <;> simp
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcomp : (Finset.univ.filter (fun i : Fin n => x i = z i)).card +
      (Finset.univ.filter (fun i : Fin n => x i ≠ z i)).card = n := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin n => x i = z i))
        (Finset.univ.filter (fun i : Fin n => x i ≠ z i)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion :
        Finset.univ.filter (fun i : Fin n => x i = z i) ∪
          Finset.univ.filter (fun i : Fin n => x i ≠ z i) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact eq_or_ne (x i) (z i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hr : ((Finset.univ.filter (fun i : Fin n => x i = z i)).card : ℝ) +
      ((Finset.univ.filter (fun i : Fin n => x i ≠ z i)).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hcomp
  linarith

private noncomputable def ptfDifferInd {n : ℕ} (z y x : Cube n) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => y i ≠ z i),
    if y i then (if x i then 1 else 0) else (if x i then 0 else 1)

private lemma ptfDifferInd_mem_polyDegLE {n d : ℕ} (z y : Cube n)
    (hdy : hammingDist y z = d) : ptfDifferInd z y ∈ polyDegLE n d := by
  let S := Finset.univ.filter (fun i : Fin n => y i ≠ z i)
  let q : Fin n → Cube n → ℝ := fun i x =>
    if y i then (if x i then 1 else 0) else (if x i then 0 else 1)
  have hq : ∀ i ∈ S, q i ∈ polyDegLE n 1 := by
    intro i _
    by_cases hy : y i
    · have heq : q i = ((1 / 2 : ℝ) • (fun _ : Cube n => (1 : ℝ))) -
          ((1 / 2 : ℝ) • fun x : Cube n => sgn (x i)) := by
        funext x; dsimp only [q]; by_cases hx : x i <;> (simp [hy, hx, sgn]; try norm_num)
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (const_mem_polyDegLE 1 1))
        (Submodule.smul_mem _ _ (coord_mem_polyDegLE i))
    · have heq : q i = ((1 / 2 : ℝ) • (fun _ : Cube n => (1 : ℝ))) +
          ((1 / 2 : ℝ) • fun x : Cube n => sgn (x i)) := by
        funext x; dsimp only [q]; by_cases hx : x i <;> (simp [hy, hx, sgn]; try norm_num)
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (const_mem_polyDegLE 1 1))
        (Submodule.smul_mem _ _ (coord_mem_polyDegLE i))
  have hprod := prod_mem_polyDegLE S q hq
  have hcard : S.card = d := hdy
  rw [hcard, mul_one] at hprod
  have heq_fn : ptfDifferInd z y = ∏ i ∈ S, q i := by
    funext x
    rw [Finset.prod_apply]
    rfl
  rwa [heq_fn]

private lemma ptfDifferInd_nonneg {n : ℕ} (z y x : Cube n) : 0 ≤ ptfDifferInd z y x := by
  unfold ptfDifferInd
  refine Finset.prod_nonneg fun i _ => ?_
  cases y i <;> cases x i <;> norm_num

private lemma ptfDifferInd_le_one {n : ℕ} (z y x : Cube n) : ptfDifferInd z y x ≤ 1 := by
  unfold ptfDifferInd
  refine Finset.induction_on (Finset.univ.filter (fun i : Fin n => y i ≠ z i)) ?_ ?_
  · simp
  · intro i s his ih
    rw [Finset.prod_insert his]
    have h01 : (if y i then (if x i then (1 : ℝ) else 0) else (if x i then 0 else 1)) = 0 ∨
        (if y i then (if x i then (1 : ℝ) else 0) else (if x i then 0 else 1)) = 1 := by
      cases y i <;> cases x i <;> simp
    have hs_nn : 0 ≤ ∏ j ∈ s, if y j then (if x j then (1 : ℝ) else 0) else (if x j then 0 else 1) :=
      Finset.prod_nonneg fun j _ => by cases y j <;> cases x j <;> norm_num
    rcases h01 with h0 | h1 <;> nlinarith

private lemma ptfDifferInd_eq_one_or_zero {n : ℕ} (z y x : Cube n) :
    (ptfDifferInd z y x = 1 ↔ ∀ i : Fin n, y i ≠ z i → x i = y i) ∧
    (ptfDifferInd z y x = 0 ∨ ptfDifferInd z y x = 1) := by
  have hval : ∀ i : Fin n,
      (if y i then (if x i then (1 : ℝ) else 0) else (if x i then 0 else 1)) =
        if x i = y i then 1 else 0 := by
    intro i; cases y i <;> cases x i <;> simp
  have hrew : ptfDifferInd z y x =
      if ∀ i ∈ Finset.univ.filter (fun j : Fin n => y j ≠ z j), x i = y i then 1 else 0 := by
    unfold ptfDifferInd
    simp_rw [hval]
    split_ifs with h
    · exact Finset.prod_eq_one fun i hi => by simp [h i hi]
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact Finset.prod_eq_zero hi (by simp [hne])
  constructor
  · rw [hrew]
    constructor
    · intro h1 i hyz
      split_ifs at h1 with hall
      · exact hall i (by simp [hyz])
      · norm_num at h1
    · intro hall
      split_ifs with h'
      · rfl
      · exact False.elim (h' fun i hi => hall i (Finset.mem_filter.mp hi).2)
  · rw [hrew]
    split_ifs <;> simp

/-- **Repaired Degree-`d` PTF Sub-Approximator (`Proposition 4.4`, `[BT13-E2]`):**
Fixes the published proof's threshold `θ = n - d + 1/(2 C(n, d))` (which vanished at `dist = d,
f = 1`) and inverted sign inequalities (`p > 0` for `dist > d` vs `HasPTFDegree` where `g = true ↔ p > 0`)
by taking `p(x) = L(x) + D(x) - (n - d + 1/(4 C(n, d)))`. For any `d ≤ n`, there exists `g` with
`HasPTFDegree g d` matching `f` on `dist = d`, equal to `false` on `dist > d`, and `true` on `dist < d`. -/
theorem prop_4_4_ball_ptf_repaired {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (f : Cube n → Bool) (z : Cube n) :
    ∃ g : Cube n → Bool, HasPTFDegree g d ∧
      (∀ x : Cube n, hammingDist x z = d → g x = f x) ∧
      (∀ x : Cube n, d < hammingDist x z → g x = false) ∧
      (∀ x : Cube n, hammingDist x z < d → g x = true) := by
  have hc_pos_nat : 0 < Nat.choose n d := Nat.choose_pos hdn
  have hc_pos : (0 : ℝ) < (Nat.choose n d : ℝ) := Nat.cast_pos.mpr hc_pos_nat
  let S1 := (hammingSphere z d).filter (fun y : Cube n => f y = true)
  let Dfn : Cube n → ℝ := fun x =>
    (1 / (2 * (Nat.choose n d : ℝ))) * ∑ y ∈ S1, ptfDifferInd z y x
  let θ : ℝ := (n : ℝ) - (d : ℝ) + 1 / (4 * (Nat.choose n d : ℝ))
  let p : Cube n → ℝ := fun x => ptfLinearPart z x + Dfn x - θ
  have hp_deg : p ∈ polyDegLE n d := by
    have hL : ptfLinearPart z ∈ polyDegLE n d :=
      polyDegLE_mono hd1 (ptfLinearPart_mem_polyDegLE z)
    have hD_sum : (fun x : Cube n => ∑ y ∈ S1, ptfDifferInd z y x) ∈ polyDegLE n d := by
      have heq : (fun x : Cube n => ∑ y ∈ S1, ptfDifferInd z y x) =
          ∑ y ∈ S1, ptfDifferInd z y := by
        funext x; rw [Finset.sum_apply]
      rw [heq]
      refine Submodule.sum_mem _ fun y hy => ?_
      have hdy : hammingDist y z = d := by
        simp only [S1, hammingSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hy.1
      exact ptfDifferInd_mem_polyDegLE z y hdy
    have hD : Dfn ∈ polyDegLE n d := by
      have heq : Dfn = (1 / (2 * (Nat.choose n d : ℝ))) •
          (fun x : Cube n => ∑ y ∈ S1, ptfDifferInd z y x) := rfl
      rw [heq]
      exact Submodule.smul_mem _ _ hD_sum
    have hθ : (fun _ : Cube n => θ) ∈ polyDegLE n d := const_mem_polyDegLE θ d
    have hp_eq : p = ptfLinearPart z + Dfn - (fun _ : Cube n => θ) := rfl
    rw [hp_eq]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hL hD) hθ
  have hD_bounds : ∀ x : Cube n, 0 ≤ Dfn x ∧ Dfn x ≤ 1 / 2 := by
    intro x
    have hS1_card : (S1.card : ℝ) ≤ (Nat.choose n d : ℝ) := by
      have hle : S1.card ≤ (hammingSphere z d).card := Finset.card_filter_le _ _
      rw [card_hammingSphere] at hle
      exact_mod_cast hle
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ptfDifferInd_nonneg z y x),
      ?_⟩
    have hsum_le : ∑ y ∈ S1, ptfDifferInd z y x ≤ (Nat.choose n d : ℝ) := by
      calc ∑ y ∈ S1, ptfDifferInd z y x
          ≤ ∑ _y ∈ S1, (1 : ℝ) := Finset.sum_le_sum fun y _ => ptfDifferInd_le_one z y x
        _ = (S1.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (Nat.choose n d : ℝ) := hS1_card
    calc Dfn x = (1 / (2 * (Nat.choose n d : ℝ))) * ∑ y ∈ S1, ptfDifferInd z y x := rfl
      _ ≤ (1 / (2 * (Nat.choose n d : ℝ))) * (Nat.choose n d : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / 2 := by field_simp [hc_pos.ne']
  have hD_surf : ∀ x : Cube n, hammingDist x z = d →
      Dfn x = if f x = true then 1 / (2 * (Nat.choose n d : ℝ)) else 0 := by
    intro x hdx
    have hterm : ∀ y ∈ S1, ptfDifferInd z y x = if y = x then 1 else 0 := by
      intro y hy
      have hdy : hammingDist y z = d := by
        simp only [S1, hammingSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hy.1
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl]
        exact (ptfDifferInd_eq_one_or_zero z y y).1.mpr fun _ _ => rfl
      · rw [ite_eq_right hyx]
        rcases (ptfDifferInd_eq_one_or_zero z y x).2 with h0 | h1
        · exact h0
        · exfalso
          have hagree := (ptfDifferInd_eq_one_or_zero z y x).1.mp h1
          have hsub : Finset.univ.filter (fun i : Fin n => y i ≠ z i) ⊆
              Finset.univ.filter (fun i : Fin n => x i ≠ z i) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [hagree i hi]
            exact hi
          have heq_set : Finset.univ.filter (fun i : Fin n => y i ≠ z i) =
              Finset.univ.filter (fun i : Fin n => x i ≠ z i) :=
            Finset.eq_of_subset_of_card_le hsub (by unfold hammingDist at hdx hdy; omega)
          apply hyx
          funext i
          by_cases hyz : y i = z i
          · have him : i ∉ Finset.univ.filter (fun j => y j ≠ z j) := by simp [hyz]
            rw [heq_set] at him
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at him
            exact hyz.trans him.symm
          · exact (hagree i hyz).symm
    dsimp only [Dfn]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hxS : x ∈ S1
    · have hfx : f x = true := (Finset.mem_filter.mp hxS).2
      simp [hxS, hfx]
    · have hfx : ¬ f x = true := fun h => hxS (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx⟩, h⟩)
      simp [hxS, hfx]
  let g : Cube n → Bool := fun x => decide (0 < p x)
  have hp_pos_d : 0 < 1 / (4 * (Nat.choose n d : ℝ)) := by positivity
  have hp_surf : ∀ x : Cube n, hammingDist x z = d →
      (f x = true → 0 < p x) ∧ (f x = false → p x < 0) := by
    intro x hdx
    have hL : ptfLinearPart z x = (n : ℝ) - (d : ℝ) := by
      rw [ptfLinearPart_eq, hdx]
    have hD := hD_surf x hdx
    constructor
    · intro hfx
      simp only [hfx, ↓reduceIte] at hD
      dsimp only [p, θ]
      rw [hL, hD]
      have : (n : ℝ) - (d : ℝ) + 1 / (2 * (Nat.choose n d : ℝ)) -
          ((n : ℝ) - (d : ℝ) + 1 / (4 * (Nat.choose n d : ℝ))) =
          1 / (4 * (Nat.choose n d : ℝ)) := by ring
      rw [this]
      exact hp_pos_d
    · intro hfx
      simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hD
      dsimp only [p, θ]
      rw [hL, hD]
      linarith
  have hq_lt1 : 1 / (4 * (Nat.choose n d : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (Nat.choose n d : ℝ) := by exact_mod_cast hc_pos_nat
    linarith
  have hp_gt : ∀ x : Cube n, d < hammingDist x z → p x < 0 := by
    intro x hdx
    have hle : (hammingDist x z : ℝ) ≥ (d : ℝ) + 1 := by exact_mod_cast hdx
    have hL : ptfLinearPart z x ≤ (n : ℝ) - (d : ℝ) - 1 := by
      rw [ptfLinearPart_eq]; linarith
    have hD := (hD_bounds x).2
    dsimp only [p, θ]
    linarith
  have hp_lt : ∀ x : Cube n, hammingDist x z < d → 0 < p x := by
    intro x hdx
    have hle : (hammingDist x z : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hdx
    have hL : (n : ℝ) - (d : ℝ) + 1 ≤ ptfLinearPart z x := by
      rw [ptfLinearPart_eq]; linarith
    have hD := (hD_bounds x).1
    dsimp only [p, θ]
    linarith
  refine ⟨g, ⟨p, hp_deg, fun x => ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro hgx
      exact of_decide_eq_true hgx
    · intro hgx
      have hnp : ¬ 0 < p x := of_decide_eq_false hgx
      rcases lt_trichotomy (hammingDist x z) d with hlt | heq | hgt
      · exact False.elim (hnp (hp_lt x hlt))
      · cases hfx : f x
        · exact (hp_surf x heq).2 hfx
        · exact False.elim (hnp ((hp_surf x heq).1 hfx))
      · exact hp_gt x hgt
  · intro x hdx
    cases hfx : f x
    · exact decide_eq_false (not_lt.mpr ((hp_surf x hdx).2 hfx).le)
    · exact decide_eq_true ((hp_surf x hdx).1 hfx)
  · intro x hdx
    exact decide_eq_false (not_lt.mpr (hp_gt x hdx).le)
  · intro x hdx
    exact decide_eq_true (hp_lt x hdx)

/-- Every `f` with `HasPTFDegree f d` has `!f` with `HasPTFDegree (fun x => !(f x)) d`. -/
theorem hasPTFDegree_not {n d : ℕ} {f : Cube n → Bool} (hf : HasPTFDegree f d) :
    HasPTFDegree (fun x => !(f x)) d := by
  obtain ⟨q, hq, hsign⟩ := hf
  refine ⟨-q, Submodule.neg_mem _ hq, fun x => ?_⟩
  constructor
  · intro hx
    have hfx : f x = false := by cases hv : f x <;> simp_all
    have hneg := (hsign x).2 hfx
    show 0 < -q x
    linarith
  · intro hx
    have hfx : f x = true := by cases hv : f x <;> simp_all
    have hpos := (hsign x).1 hfx
    show -q x < 0
    linarith

/-- Any degree-`1` PTF (`HasPTFDegree f 1`) is a `KOS04` halfspace (`IsHalfspace f`). -/
theorem isHalfspace_of_hasPTFDegree_one {n : ℕ} {f : Cube n → Bool} (hf : HasPTFDegree f 1) :
    IsHalfspace f := by
  obtain ⟨q, hq, hsign⟩ := hf
  have hq_affine : ∃ c : ℝ, ∃ w : Fin n → ℝ,
      ∀ x : Cube n, q x = c + ∑ i : Fin n, w i * sgn (x i) := by
    clear hsign
    unfold polyDegLE at hq
    induction hq using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨T, hT, rfl⟩ := hp
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with h0 | h1
        · rw [Finset.card_eq_zero] at h0
          subst h0
          refine ⟨1, fun _ => 0, fun x => by simp⟩
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          refine ⟨0, fun j => if j = i then 1 else 0, fun x => ?_⟩
          simp
    | zero => exact ⟨0, fun _ => 0, fun _ => by simp⟩
    | add p₁ p₂ _ _ ih1 ih2 =>
        obtain ⟨c₁, w₁, h1⟩ := ih1
        obtain ⟨c₂, w₂, h2⟩ := ih2
        refine ⟨c₁ + c₂, fun i => w₁ i + w₂ i, fun x => ?_⟩
        show p₁ x + p₂ x = _
        rw [h1 x, h2 x]
        calc c₁ + ∑ i, w₁ i * sgn (x i) + (c₂ + ∑ i, w₂ i * sgn (x i))
            = c₁ + c₂ + ∑ i, (w₁ i * sgn (x i) + w₂ i * sgn (x i)) := by
                rw [Finset.sum_add_distrib]; ring
          _ = c₁ + c₂ + ∑ i, (w₁ i + w₂ i) * sgn (x i) := by
                congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    | smul a p _ ih =>
        obtain ⟨c, w, h1⟩ := ih
        refine ⟨a * c, fun i => a * w i, fun x => ?_⟩
        show a * p x = _
        rw [h1 x, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨c, w, hq_eq⟩ := hq_affine
  have heq : f = ltfStrict w (-c) := by
    funext x
    unfold ltfStrict linForm
    have hq_x : q x = c + ∑ i : Fin n, w i * sgn (x i) := hq_eq x
    cases hfx : f x
    · have hlt := (hsign x).2 hfx
      have hnot : ¬ -c < ∑ i : Fin n, w i * sgn (x i) := by linarith
      simp [decide_eq_false hnot]
    · have hgt := (hsign x).1 hfx
      have hpos : -c < ∑ i : Fin n, w i * sgn (x i) := by linarith
      simp [decide_eq_true hpos]
  rw [heq]
  exact isHalfspace_ltfStrict w (-c)

/-- Every `KOS04` halfspace (`IsHalfspace h`) is a unate function (`IsUnate h`). -/
theorem isUnate_of_isHalfspace {n : ℕ} {h : Cube n → Bool} (hh : IsHalfspace h) :
    IsUnate h := by
  obtain ⟨w, τ, hτ, hw⟩ := hh
  intro i
  refine ⟨decide (w i ≤ 0), fun x => ?_⟩
  have hsum_upd : ∀ b : Bool,
      linForm w (Function.update x i b) =
        w i * sgn b + ∑ j ∈ Finset.univ.erase i, w j * sgn (x j) := by
    intro b
    unfold linForm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  by_cases hle_w : w i ≤ 0
  · simp only [decide_eq_true hle_w, ↓reduceIte]
    intro hf
    have hform_le :
        linForm w (Function.update x i false) ≤ linForm w (Function.update x i true) := by
      rw [hsum_upd false, hsum_upd true, sgn_false, sgn_true]
      linarith
    have hbool_le : h (Function.update x i false) ≤ h (Function.update x i true) := by
      rw [hw, hw]
      exact hτ hform_le
    rw [hf] at hbool_le
    cases hv : h (Function.update x i true)
    · simp [hv] at hbool_le
      exact absurd hbool_le (by decide)
    · rfl
  · have hgt_w : 0 < w i := lt_of_not_ge hle_w
    simp only [decide_eq_false hle_w, Bool.false_eq_true, ↓reduceIte]
    intro ht
    have hform_le :
        linForm w (Function.update x i true) ≤ linForm w (Function.update x i false) := by
      rw [hsum_upd true, hsum_upd false, sgn_true, sgn_false]
      linarith
    have hbool_le : h (Function.update x i true) ≤ h (Function.update x i false) := by
      rw [hw, hw]
      exact hτ hform_le
    rw [ht] at hbool_le
    cases hv : h (Function.update x i false)
    · simp [hv] at hbool_le
      exact absurd hbool_le (by decide)
    · rfl

/-- Every degree-`1` PTF is a unate Boolean function. -/
theorem isUnate_of_hasPTFDegree_one {n : ℕ} {f : Cube n → Bool} (hf : HasPTFDegree f 1) :
    IsUnate f :=
  isUnate_of_isHalfspace (isHalfspace_of_hasPTFDegree_one hf)

end GreedyCoverAndSubApproximators

/-! ## Section 3: Universal Bounds (`Thms 2–4`) and `[Cho61]` PTF Counting -/

section UniversalBoundsAndCho61

private lemma disagreeProb_disjunction_of_ball_subapprox {n d : ℕ} (hd1 : 1 ≤ d)
    (f : (Fin n → Bool) → Bool) (centers : List (Fin n → Bool))
    (gs : List ((Fin n → Bool) → Bool)) (hlen : gs.length = centers.length)
    (hmatch : ∀ (j : Fin centers.length),
      let z := centers[j]
      let g := gs[j]'(by omega)
      (∀ x, hammingDist x z = d → g x = f x) ∧
      (∀ x, d < hammingDist x z → g x = false)) :
    disagreeProb f (fun x => gs.any (fun g => g x)) ≤
      ((Finset.univ.filter (fun x : Fin n → Bool =>
          ∀ z ∈ centers, x ∉ hammingBall z d)).card : ℝ) / (2 : ℝ) ^ n +
        (centers.length : ℝ) * (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := by
  let U : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool => ∀ z ∈ centers, x ∉ hammingBall z d)
  let IntUnion : Finset (Fin n → Bool) :=
    (Finset.univ : Finset (Fin centers.length)).biUnion fun j => hammingBall centers[j] (d - 1)
  have hsub : Finset.univ.filter (fun x : Fin n → Bool =>
      f x ≠ gs.any (fun g => g x)) ⊆ U ∪ IntUnion := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, U, IntUnion,
      Finset.mem_biUnion, hammingBall] at hx ⊢
    cases hfx : f x
    · right
      have hany_true : gs.any (fun g => g x) = true := by
        cases ha : gs.any (fun g => g x) <;> simp_all
      rw [List.any_eq_true] at hany_true
      obtain ⟨g', hg'_mem, hg'x⟩ := hany_true
      obtain ⟨j'_nat, hj'_lt, hj'_eq⟩ := List.getElem_of_mem hg'_mem
      let j' : Fin centers.length := ⟨j'_nat, by omega⟩
      have hm' := hmatch j'
      dsimp only at hm'
      have hg'_eval : (gs[j'.1]'(by simp [j']; omega)) x = true := by simpa [j', hj'_eq] using hg'x
      have hnot_gt : ¬ d < hammingDist x centers[j'.1] := by
        intro hgt
        have hf' := hm'.2 x hgt
        exact Bool.false_ne_true (hf'.symm.trans hg'_eval)
      have hnot_eq : hammingDist x centers[j'.1] ≠ d := by
        intro heq
        have hf' := hm'.1 x heq
        rw [hfx] at hf'
        exact Bool.false_ne_true (hf'.symm.trans hg'_eval)
      refine ⟨j', ?_⟩
      change hammingDist x centers[j'.1] ≤ d - 1
      omega
    · have hany_false : gs.any (fun g => g x) = false := by
        cases ha : gs.any (fun g => g x) <;> simp_all
      by_cases hxU : ∀ z ∈ centers, ¬ hammingDist x z ≤ d
      · exact Or.inl hxU
      · right
        push Not at hxU
        obtain ⟨z, hz_mem, hdz⟩ := hxU
        obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem hz_mem
        let j : Fin centers.length := ⟨j_nat, hj_lt⟩
        have hm := hmatch j
        dsimp only at hm
        have hzc : centers[j] = z := hj_eq
        have hgj_false : (gs[j_nat]'(by omega)) x = false := by
          by_contra htrue
          have hgj_t : (gs[j_nat]'(by omega)) x = true := Bool.eq_true_of_not_eq_false htrue
          have hmem_g : gs[j_nat]'(by omega) ∈ gs := List.getElem_mem (by omega)
          have h_any_t : gs.any (fun g => g x) = true :=
            List.any_eq_true.mpr ⟨gs[j_nat]'(by omega), hmem_g, hgj_t⟩
          rw [h_any_t] at hany_false
          cases hany_false
        have hnot_eq : hammingDist x z ≠ d := by
          intro heq
          have hf' := hm.1 x (by rwa [hzc])
          rw [hfx] at hf'
          exact Bool.false_ne_true (hgj_false.symm.trans hf')
        refine ⟨j, ?_⟩
        change hammingDist x centers[j.1] ≤ d - 1
        have hzc1 : centers[j.1] = z := hj_eq
        rw [hzc1]
        omega
  have hcard_le : (Finset.univ.filter (fun x : Fin n → Bool =>
      f x ≠ gs.any (fun g => g x))).card ≤
      U.card + centers.length * hammingBallVol n (d - 1) := by
    calc (Finset.univ.filter (fun x : Fin n → Bool => f x ≠ gs.any (fun g => g x))).card
        ≤ (U ∪ IntUnion).card := Finset.card_le_card hsub
      _ ≤ U.card + IntUnion.card := Finset.card_union_le U IntUnion
      _ ≤ U.card + ∑ _j : Fin centers.length, hammingBallVol n (d - 1) := by
          refine Nat.add_le_add_left ?_ _
          calc IntUnion.card
              ≤ ∑ j : Fin centers.length, (hammingBall centers[j] (d - 1)).card :=
                Finset.card_biUnion_le
            _ = ∑ _j : Fin centers.length, hammingBallVol n (d - 1) := by
                refine Finset.sum_congr rfl fun j _ => card_hammingBall centers[j] (d - 1)
      _ = U.card + centers.length * hammingBallVol n (d - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold disagreeProb
  rw [inv_pow, inv_mul_eq_div]
  have hreal_le : ((Finset.univ.filter (fun x : Fin n → Bool =>
      f x ≠ gs.any (fun g => g x))).card : ℝ) ≤
      (U.card : ℝ) + (centers.length : ℝ) * (hammingBallVol n (d - 1) : ℝ) := by
    exact_mod_cast hcard_le
  calc ((Finset.univ.filter (fun x : Fin n → Bool =>
          f x ≠ gs.any (fun g => g x))).card : ℝ) / (2 : ℝ) ^ n
      ≤ ((U.card : ℝ) + (centers.length : ℝ) * (hammingBallVol n (d - 1) : ℝ)) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hreal_le (by positivity)
    _ = (U.card : ℝ) / (2 : ℝ) ^ n +
          (centers.length : ℝ) * (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := add_div _ _ _

/-- **Concavity of Binary Entropy on `[0, 1]`:** for `a, b, t ∈ [0, 1]`,
`t · h₂(a) + (1 - t) · h₂(b) ≤ h₂(t · a + (1 - t) · b)`. -/
theorem binaryEntropy_concave {a b t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * binaryEntropy a + (1 - t) * binaryEntropy b ≤ binaryEntropy (t * a + (1 - t) * b) := by
  let q : Fin 2 → ℝ := ![t, 1 - t]
  let pA : Fin 2 → ℝ := ![t * a, (1 - t) * b]
  let pB : Fin 2 → ℝ := ![t * (1 - a), (1 - t) * (1 - b)]
  have hq_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ q i := by
    intro i _
    fin_cases i <;> simp [q, ht0, sub_nonneg.mpr ht1]
  have hpA_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ pA i := by
    intro i _
    fin_cases i <;> simp [pA, mul_nonneg, ht0, sub_nonneg.mpr ht1, ha0, hb0]
  have hpB_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ pB i := by
    intro i _
    fin_cases i <;> simp [pB, mul_nonneg, ht0, sub_nonneg.mpr ht1, sub_nonneg.mpr ha1, sub_nonneg.mpr hb1]
  have hdomA : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < pA i → 0 < q i := by
    intro i _ hpi
    fin_cases i
    · dsimp only [pA, q, Matrix.cons_val_zero] at hpi ⊢
      by_contra hle
      have ht0' : t = 0 := le_antisymm (not_lt.mp hle) ht0
      simp [ht0'] at hpi
    · dsimp only [pA, q, Matrix.cons_val_one, Matrix.cons_val_zero] at hpi ⊢
      by_contra hle
      have ht1' : 1 - t = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr ht1)
      simp [ht1'] at hpi
  have hdomB : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < pB i → 0 < q i := by
    intro i _ hpi
    fin_cases i
    · dsimp only [pB, q, Matrix.cons_val_zero] at hpi ⊢
      by_contra hle
      have ht0' : t = 0 := le_antisymm (not_lt.mp hle) ht0
      simp [ht0'] at hpi
    · dsimp only [pB, q, Matrix.cons_val_one, Matrix.cons_val_zero] at hpi ⊢
      by_contra hle
      have ht1' : 1 - t = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr ht1)
      simp [ht1'] at hpi
  have lsA := logSum_ineq Finset.univ pA q hpA_nn hq_nn hdomA
  have lsB := logSum_ineq Finset.univ pB q hpB_nn hq_nn hdomB
  have hsum_q : ∑ i : Fin 2, q i = 1 := by simp [q, Fin.sum_univ_two]
  have hsum_A : ∑ i : Fin 2, pA i = t * a + (1 - t) * b := by simp [pA, Fin.sum_univ_two]
  have hsum_B : ∑ i : Fin 2, pB i = 1 - (t * a + (1 - t) * b) := by
    simp [pB, Fin.sum_univ_two]
    ring
  have hrhs_A : ∑ i : Fin 2, pA i * Real.logb 2 (pA i / q i) =
      t * a * Real.logb 2 a + (1 - t) * b * Real.logb 2 b := by
    rw [Fin.sum_univ_two]
    dsimp only [pA, q, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (t * a) * Real.logb 2 ((t * a) / t) = t * a * Real.logb 2 a := by
      by_cases ht : t = 0
      · simp [ht]
      · rw [mul_div_cancel_left₀ _ ht]
    have h1 : ((1 - t) * b) * Real.logb 2 (((1 - t) * b) / (1 - t)) = (1 - t) * b * Real.logb 2 b := by
      by_cases ht : 1 - t = 0
      · simp [ht]
      · rw [mul_div_cancel_left₀ _ ht]
    rw [h0, h1]
  have hrhs_B : ∑ i : Fin 2, pB i * Real.logb 2 (pB i / q i) =
      t * (1 - a) * Real.logb 2 (1 - a) + (1 - t) * (1 - b) * Real.logb 2 (1 - b) := by
    rw [Fin.sum_univ_two]
    dsimp only [pB, q, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (t * (1 - a)) * Real.logb 2 ((t * (1 - a)) / t) = t * (1 - a) * Real.logb 2 (1 - a) := by
      by_cases ht : t = 0
      · simp [ht]
      · rw [mul_div_cancel_left₀ _ ht]
    have h1 : ((1 - t) * (1 - b)) * Real.logb 2 (((1 - t) * (1 - b)) / (1 - t)) =
        (1 - t) * (1 - b) * Real.logb 2 (1 - b) := by
      by_cases ht : 1 - t = 0
      · simp [ht]
      · rw [mul_div_cancel_left₀ _ ht]
    rw [h0, h1]
  rw [hsum_q, hsum_A, div_one, hrhs_A] at lsA
  rw [hsum_q, hsum_B, div_one, hrhs_B] at lsB
  unfold binaryEntropy
  linarith

/-- Binary entropy is strictly positive on the open unit interval `(0, 1)`. -/
theorem binaryEntropy_pos_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binaryEntropy p := by
  have hlogp : Real.logb 2 p < 0 := Real.logb_neg one_lt_two hp0 hp1
  have hlogq : Real.logb 2 (1 - p) < 0 := Real.logb_neg one_lt_two (sub_pos.mpr hp1) (by linarith)
  have h1 : 0 < -(p * Real.logb 2 p) := by nlinarith
  have h2 : 0 < -((1 - p) * Real.logb 2 (1 - p)) := by nlinarith
  unfold binaryEntropy
  linarith

/-- On `[0, 1/2]`, `h₂(a) ≤ h₂(p)` whenever `a ≤ p ≤ 1/2`. -/
theorem binaryEntropy_le_of_le_half {a p : ℝ} (ha0 : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ 1 / 2) :
    binaryEntropy a ≤ binaryEntropy p := by
  rcases eq_or_lt_of_le (show a ≤ 1 / 2 from hap.trans hp) with rfl | ha_half
  · have : p = 1 / 2 := le_antisymm hp hap
    subst this; exact le_rfl
  · let t : ℝ := (p - a) / (1 / 2 - a)
    have hden : 0 < 1 / 2 - a := sub_pos.mpr ha_half
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hap) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hconv := binaryEntropy_concave (a := 1 / 2) (b := a) (t := t)
      (by norm_num) (by norm_num) ha0 (by linarith) ht0 ht1
    have hden2 : 1 - a * 2 ≠ 0 := by linarith
    have hp_eq : t * (1 / 2 : ℝ) + (1 - t) * a = p := by
      dsimp only [t]
      field_simp [hden.ne', hden2]
      ring
    rw [hp_eq, binaryEntropy_half] at hconv
    have hle1 : binaryEntropy a ≤ 1 := binaryEntropy_le_one ha0 (by linarith)
    have hmul1 : t * binaryEntropy a ≤ t * 1 := mul_le_mul_of_nonneg_left hle1 ht0
    linarith

private lemma sq_le_two_pow_of_four_le (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hsq
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma succ_pow_le_two_pow_of_large (K : ℕ) (hK : 1 ≤ K) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ((n + 1 : ℕ) : ℝ) ^ K ≤ (2 : ℝ) ^ n := by
  let Q := max 4 (2 * K)
  refine ⟨K * Q, fun n hn => ?_⟩
  let q := n / K
  have hq_ge : Q ≤ q := (Nat.le_div_iff_mul_le hK).mpr (by simpa [mul_comm] using hn)
  have hq4 : 4 ≤ q := (le_max_left _ _).trans hq_ge
  have hq2K : 2 * K ≤ q := (le_max_right _ _).trans hq_ge
  have hsq : q ^ 2 ≤ 2 ^ q := sq_le_two_pow_of_four_le q hq4
  have hKq : K * (q + 1) ≤ 2 ^ q := by
    have h1 : K * (q + 1) ≤ q * q := by nlinarith
    exact h1.trans (by simpa [sq] using hsq)
  have hn_lt : n + 1 ≤ K * (q + 1) := by
    have hdiv := Nat.div_add_mod n K
    have hmod := Nat.mod_lt n hK
    dsimp only [q]
    nlinarith
  have hpow_nat : (n + 1) ^ K ≤ (2 ^ q) ^ K :=
    Nat.pow_le_pow_left (hn_lt.trans hKq) K
  have hpow2 : (2 ^ q) ^ K ≤ 2 ^ n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self n K |>.trans (le_of_eq rfl))
  have htot : (n + 1) ^ K ≤ 2 ^ n := by
    have hmul : q * K ≤ n := Nat.div_mul_le_self n K
    exact hpow_nat.trans ((Nat.pow_le_pow_right (by norm_num) hmul).trans_eq' (by rw [pow_mul]))
  exact_mod_cast htot

/-- **Parametric Universal DNF Width Bound (`Theorem 2`):**
For any `0 < ε ≤ 1` and radius `1 ≤ d` with `(d : ℝ) ≤ (ε / (4 * ln(4/ε))) * n`, every
`f : (Fin n → Bool) → Bool` is `ε`-approximated by a DNF of width at most `n - d`. -/
theorem thm_2_universal_dnf_width_of_params {n d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd1 : 1 ≤ d)
    (hdr : (d : ℝ) ≤ (ε / (4 * Real.log (4 / ε))) * (n : ℝ))
    (f : (Fin n → Bool) → Bool) :
    ∃ F : DNF n, F.hasWidth (n - d) ∧ EpsApprox ε f F.eval := by
  let ρ : ℝ := ε / (4 * Real.log (4 / ε))
  have hlog4 : 1 < Real.log (4 / ε) := by
    have h4 : (4 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_lt_of_le (by simpa using Real.log_lt_log (Real.exp_pos 1) hexp)
      (Real.log_le_log (by norm_num) h4)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_quarter : ρ < 1 / 4 := by
    dsimp only [ρ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hρ_half : ρ ≤ 1 / 2 := hρ_lt_quarter.le.trans (by norm_num)
  have h2d_lt_n : 2 * d < n := by
    have h1 : (2 * d : ℝ) ≤ 2 * (ρ * (n : ℝ)) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      by_contra hle; push Not at hle
      have : ρ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ_pos.le hle
      have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
      subst hn0
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      simp only [Nat.cast_zero, mul_zero] at hdr
      linarith
    have h2 : 2 * (ρ * (n : ℝ)) < (n : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (2 * d : ℝ) < n)
  have hδ0 : 0 < ε / 4 := by linarith
  have hδ1 : ε / 4 ≤ 1 := by linarith
  obtain ⟨centers, hlen_c, huncov⟩ := lem_4_1_hamming_ball_cover n d hδ0 hδ1
  let F : DNF n := centers.flatMap (fun z => ballDNF f z d)
  let gs : List ((Fin n → Bool) → Bool) := centers.map (fun z => (ballDNF f z d).eval)
  have hF_eval : ∀ x, F.eval x = gs.any (fun g => g x) := by
    intro x
    unfold F DNF.eval gs
    simp only [List.any_flatMap, List.any_map]
    rfl
  have hF_width : F.hasWidth (n - d) := by
    intro T hT
    unfold F at hT
    rw [List.mem_flatMap] at hT
    obtain ⟨z, _, hTz⟩ := hT
    exact (prop_4_2_ball_dnf f z d).1 T hTz
  have hmatch : ∀ j : Fin centers.length,
      (∀ x, hammingDist x centers[j.1] = d → (gs[j.1]'(by simp [gs])) x = f x) ∧
      (∀ x, d < hammingDist x centers[j.1] → (gs[j.1]'(by simp [gs])) x = false) := by
    intro j
    have hm := prop_4_2_ball_dnf f centers[j.1] d
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [gs, List.getElem_map]; exact hm.2.2.1 x hx
    · simp only [gs, List.getElem_map]; exact hm.2.2.2 x hx
  have herr_raw := disagreeProb_disjunction_of_ball_subapprox hd1 f centers gs (by simp [gs]) hmatch
  have hF_err : disagreeProb f F.eval = disagreeProb f (fun x => gs.any (fun g => g x)) := by
    unfold disagreeProb
    congr 2
    exact congrArg Nat.cast (congrArg Finset.card (by ext x; simp [hF_eval x]))
  have hsurf : (hammingBallVol n (d - 1) : ℝ) ≤ 2 * ρ * (hammingBallVol n d : ℝ) :=
    lem_4_5_surface_to_volume_rho hd1 hdr hρ_half
  have hhalf : 2 * (hammingBallVol n d : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hammingBallVol_le_half_two_pow h2d_lt_n
  have hvol_prev : (hammingBallVol n (d - 1) : ℝ) ≤ ρ * (2 : ℝ) ^ n := by
    calc (hammingBallVol n (d - 1) : ℝ) ≤ 2 * ρ * (hammingBallVol n d : ℝ) := hsurf
      _ = ρ * (2 * (hammingBallVol n d : ℝ)) := by ring
      _ ≤ ρ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hhalf hρ_pos.le
  have hvol_pos : (0 : ℝ) < (hammingBallVol n d : ℝ) :=
    Nat.cast_pos.mpr (hammingBallVol_pos n d)
  have hceil_lt : (centers.length : ℝ) ≤
      Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1 := by
    have hc1 : (centers.length : ℝ) ≤
        (Nat.ceil (Real.log (1 / (ε / 4)) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) : ℝ) := by
      exact_mod_cast hlen_c
    have hlog_eq : Real.log (1 / (ε / 4)) = Real.log (4 / ε) := by rw [one_div, inv_div]
    have hceil_nn : 0 ≤ Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) := by positivity
    rw [hlog_eq] at hc1
    exact hc1.trans (Nat.ceil_lt_add_one hceil_nn).le
  have herr_bound : disagreeProb f F.eval ≤ ε := by
    rw [hF_err]
    have h1 : ((Finset.univ.filter (fun x : Fin n → Bool =>
        ∀ z ∈ centers, x ∉ hammingBall z d)).card : ℝ) / (2 : ℝ) ^ n ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      exact huncov
    have h2 : (centers.length : ℝ) * (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤
        (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1) *
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hceil_lt (Nat.cast_nonneg _)) (by positivity)
    have hsplit : (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1) *
        (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n =
        Real.log (4 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ)) +
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := by
      field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0), hvol_pos.ne']
    have hterm1 : Real.log (4 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ)) ≤
        ε / 2 := by
      have hr : (hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ) ≤ 2 * ρ :=
        (div_le_iff₀ hvol_pos).mpr hsurf
      calc Real.log (4 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ))
          ≤ Real.log (4 / ε) * (2 * ρ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = ε / 2 := by dsimp only [ρ]; field_simp [hlog4.ne']; ring
    have hterm2 : (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤ ε / 4 := by
      have hr : (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤ ρ :=
        (div_le_iff₀ (by positivity)).mpr hvol_prev
      have hρ_le : ρ ≤ ε / 4 := by
        dsimp only [ρ]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact hr.trans hρ_le
    linarith
  exact ⟨F, hF_width, herr_bound⟩

/-- **Universal `(1 - Ω(ε / ln(1/ε))) n`-Width DNF Approximator (`Theorem 2`):**
For every `0 < ε ≤ 1` and `n ≥ 8 * ln(4 / ε) / ε`, every `f : (Fin n → Bool) → Bool` is
`ε`-approximated by a DNF of width at most `(1 - ε / (8 * ln(4 / ε))) * n`. -/
theorem thm_2_universal_dnf_width {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : 8 * Real.log (4 / ε) / ε ≤ (n : ℝ)) (f : (Fin n → Bool) → Bool) :
    ∃ F : DNF n,
      (∀ T ∈ F, (T.length : ℝ) ≤ (1 - ε / (8 * Real.log (4 / ε))) * (n : ℝ)) ∧
      EpsApprox ε f F.eval := by
  let ρ₀ : ℝ := ε / (8 * Real.log (4 / ε))
  have hlog4 : 1 < Real.log (4 / ε) := by
    have h4 : (4 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_lt_of_le (by simpa using Real.log_lt_log (Real.exp_pos 1) hexp)
      (Real.log_le_log (by norm_num) h4)
  have hρ0_pos : 0 < ρ₀ := by positivity
  have h1_le : 1 ≤ ρ₀ * (n : ℝ) := by
    dsimp only [ρ₀]
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    have hmul := (div_le_iff₀ hε0).mp hn
    linarith
  let d : ℕ := Nat.ceil (ρ₀ * (n : ℝ))
  have hd1 : 1 ≤ d := Nat.one_le_ceil_iff.mpr (by linarith)
  have hd_ge : ρ₀ * (n : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le : (d : ℝ) ≤ (ε / (4 * Real.log (4 / ε))) * (n : ℝ) := by
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ₀ * (n : ℝ))
    have hd_le2 : (d : ℝ) ≤ 2 * (ρ₀ * (n : ℝ)) := by linarith
    calc (d : ℝ) ≤ 2 * (ρ₀ * (n : ℝ)) := hd_le2
      _ = (ε / (4 * Real.log (4 / ε))) * (n : ℝ) := by dsimp only [ρ₀]; ring
  obtain ⟨F, hw, ha⟩ := thm_2_universal_dnf_width_of_params hε0 hε1 hd1 hd_le f
  have hdn : d ≤ n := by
    have hρ_lt : ε / (4 * Real.log (4 / ε)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have : (d : ℝ) ≤ (n : ℝ) := hd_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ_lt.le)
    exact_mod_cast this
  refine ⟨F, fun T hT => ?_, ha⟩
  have hTl : (T.length : ℝ) ≤ ((n - d : ℕ) : ℝ) := by exact_mod_cast hw T hT
  rw [Nat.cast_sub hdn] at hTl
  linarith

/-- **Absolute-Constant `0.01`-Approximation Corollary (`Theorem 2` Part 2):**
There exists `c < 1` and `N₀` such that for all `n ≥ N₀`, every Boolean function is
`0.01`-approximated by a DNF of width at most `c · n`. -/
theorem thm_2_constant_eps_001 :
    ∃ c : ℝ, c < 1 ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ f : (Fin n → Bool) → Bool,
      ∃ F : DNF n, (∀ T ∈ F, (T.length : ℝ) ≤ c * (n : ℝ)) ∧ EpsApprox (1 / 100) f F.eval := by
  let ε : ℝ := 1 / 100
  let ρ₀ : ℝ := ε / (8 * Real.log (4 / ε))
  have hlog_pos : 0 < Real.log (4 / ε) := Real.log_pos (by norm_num [ε])
  have hρ0_pos : 0 < ρ₀ := by positivity
  let N₀ : ℕ := Nat.ceil (8 * Real.log (4 / ε) / ε) + 1
  refine ⟨1 - ρ₀, by linarith, N₀, fun n hn f => ?_⟩
  have hn_r : 8 * Real.log (4 / ε) / ε ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (8 * Real.log (4 / ε) / ε)
    have h2 : (Nat.ceil (8 * Real.log (4 / ε) / ε) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (8 * Real.log (4 / ε) / ε) ≤ n)
    exact h1.trans h2
  exact thm_2_universal_dnf_width (by norm_num [ε]) (by norm_num [ε]) hn_r f

/-- **Parametric Unate Disjunction Approximator (`Theorem 3`):**
Under the same parameters as `thm_2_universal_dnf_width_of_params` (and `d < n`), `f` is
`ε`-approximated by the disjunction of `t ≤ ⌈ln(4/ε) · 2^n / Vol(n, d)⌉` unate functions,
where `t ≤ ln(4/ε) · (n + 1) · 2^((1 - h₂(d/n)) n) + 1`. -/
theorem thm_3_universal_unate_approx_of_params {n d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd1 : 1 ≤ d)
    (hdr : (d : ℝ) ≤ (ε / (4 * Real.log (4 / ε))) * (n : ℝ))
    (f : (Fin n → Bool) → Bool) :
    ∃ gs : List ((Fin n → Bool) → Bool),
      (∀ g ∈ gs, IsUnate g) ∧
      gs.length ≤ Nat.ceil (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) ∧
      (gs.length : ℝ) ≤
        Real.log (4 / ε) * ((n + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) + 1 ∧
      EpsApprox ε f (fun x => gs.any (fun g => g x)) := by
  let ρ : ℝ := ε / (4 * Real.log (4 / ε))
  have hlog4 : 1 < Real.log (4 / ε) := by
    have h4 : (4 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_lt_of_le (by simpa using Real.log_lt_log (Real.exp_pos 1) hexp)
      (Real.log_le_log (by norm_num) h4)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_quarter : ρ < 1 / 4 := by
    dsimp only [ρ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hρ_half : ρ ≤ 1 / 2 := hρ_lt_quarter.le.trans (by norm_num)
  have h2d_lt_n : 2 * d < n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      by_contra hle
      have : ρ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ_pos.le (not_lt.mp hle)
      linarith
    have : 2 * (d : ℝ) ≤ 2 * (ρ * (n : ℝ)) := by linarith
    have : 2 * (ρ * (n : ℝ)) < (n : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (2 * d : ℝ) < n)
  have hdn_lt : d < n := by omega
  obtain ⟨centers, hlen_c, huncov⟩ :=
    lem_4_1_hamming_ball_cover n d (by linarith : 0 < ε / 4) (by linarith : ε / 4 ≤ 1)
  let gs : List ((Fin n → Bool) → Bool) := centers.map (fun z => (ballDNF f z d).eval)
  have hgs_unate : ∀ g ∈ gs, IsUnate g := by
    intro g hg
    simp only [gs, List.mem_map] at hg
    obtain ⟨z, _, rfl⟩ := hg
    exact isUnate_of_uniform_polarity_dnf _ z (prop_4_2_ball_dnf f z d).2.1
  have hmatch : ∀ j : Fin centers.length,
      (∀ x, hammingDist x centers[j.1] = d → (gs[j.1]'(by simp [gs])) x = f x) ∧
      (∀ x, d < hammingDist x centers[j.1] → (gs[j.1]'(by simp [gs])) x = false) := by
    intro j
    have hm := prop_4_2_ball_dnf f centers[j.1] d
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [gs, List.getElem_map]; exact hm.2.2.1 x hx
    · simp only [gs, List.getElem_map]; exact hm.2.2.2 x hx
  have herr_raw := disagreeProb_disjunction_of_ball_subapprox hd1 f centers gs (by simp [gs]) hmatch
  have hsurf : (hammingBallVol n (d - 1) : ℝ) ≤ 2 * ρ * (hammingBallVol n d : ℝ) :=
    lem_4_5_surface_to_volume_rho hd1 hdr hρ_half
  have hhalf : 2 * (hammingBallVol n d : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hammingBallVol_le_half_two_pow h2d_lt_n
  have hvol_prev : (hammingBallVol n (d - 1) : ℝ) ≤ ρ * (2 : ℝ) ^ n := by
    calc (hammingBallVol n (d - 1) : ℝ) ≤ 2 * ρ * (hammingBallVol n d : ℝ) := hsurf
      _ = ρ * (2 * (hammingBallVol n d : ℝ)) := by ring
      _ ≤ ρ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hhalf hρ_pos.le
  have hvol_pos : (0 : ℝ) < (hammingBallVol n d : ℝ) :=
    Nat.cast_pos.mpr (hammingBallVol_pos n d)
  have hlog_eq : Real.log (1 / (ε / 4)) = Real.log (4 / ε) := by rw [one_div, inv_div]
  have hlen_gs : gs.length ≤
      Nat.ceil (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) := by
    simpa [gs, hlog_eq] using hlen_c
  have hceil_lt : (gs.length : ℝ) ≤
      Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1 := by
    have hc1 : (gs.length : ℝ) ≤
        (Nat.ceil (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) : ℝ) := by
      exact_mod_cast hlen_gs
    exact hc1.trans (Nat.ceil_lt_add_one (by positivity)).le
  have hch_lb : (2 : ℝ) ^ (binaryEntropy ((d : ℝ) / (n : ℝ)) * (n : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) * (hammingBallVol n d : ℝ) := by
    refine (two_pow_binaryEntropy_le_mul_choose hd1 hdn_lt).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast choose_le_hammingBallVol n d) (by positivity)
  have hdiv_vol : (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) := by
    have hsplit : (2 : ℝ) ^ n =
        (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) *
          (2 : ℝ) ^ (binaryEntropy ((d : ℝ) / (n : ℝ)) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
      congr 1; ring
    rw [div_le_iff₀ hvol_pos]
    calc (2 : ℝ) ^ n
        = (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) *
            (2 : ℝ) ^ (binaryEntropy ((d : ℝ) / (n : ℝ)) * (n : ℝ)) := hsplit
      _ ≤ (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * (hammingBallVol n d : ℝ)) :=
          mul_le_mul_of_nonneg_left hch_lb (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) *
            (hammingBallVol n d : ℝ) := by ring
  have hentropy_bound : (gs.length : ℝ) ≤
      Real.log (4 / ε) * ((n + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) + 1 := by
    have hmul_div := mul_le_mul_of_nonneg_left hdiv_vol (by linarith : 0 ≤ Real.log (4 / ε))
    have hceil_lt' : (gs.length : ℝ) ≤
        Real.log (4 / ε) * ((2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) + 1 := by
      simpa [mul_div_assoc] using hceil_lt
    linarith
  have herr_bound : disagreeProb f (fun x => gs.any (fun g => g x)) ≤ ε := by
    have h1 : ((Finset.univ.filter (fun x : Fin n → Bool =>
        ∀ z ∈ centers, x ∉ hammingBall z d)).card : ℝ) / (2 : ℝ) ^ n ≤ ε / 4 :=
      (div_le_iff₀ (by positivity)).mpr huncov
    have hlen_c_real : (centers.length : ℝ) ≤
        Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1 := by
      simpa [gs, List.length_map] using hceil_lt
    have h2 : (centers.length : ℝ) * (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤
        (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1) *
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlen_c_real (Nat.cast_nonneg _)) (by positivity)
    have hsplit : (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1) *
        (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n =
        Real.log (4 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ)) +
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := by
      field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0), hvol_pos.ne']
    have hterm1 : Real.log (4 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ)) ≤
        ε / 2 := by
      have hr : (hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ) ≤ 2 * ρ :=
        (div_le_iff₀ hvol_pos).mpr hsurf
      calc Real.log (4 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ))
          ≤ Real.log (4 / ε) * (2 * ρ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = ε / 2 := by dsimp only [ρ]; field_simp [hlog4.ne']; ring
    have hterm2 : (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤ ε / 4 := by
      have hdiv : (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤ ρ :=
        (div_le_iff₀ (by positivity)).mpr hvol_prev
      have hρ_le : ρ ≤ ε / 4 := by
        dsimp only [ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact hdiv.trans hρ_le
    linarith
  exact ⟨gs, hgs_unate, hlen_gs, hentropy_bound, herr_bound⟩

private lemma all_map_not_eq_not_any {α : Type*} (xs : List (α → Bool)) (x : α) :
    (xs.map (fun g y => !(g y))).all (fun h => h x) = !(xs.any (fun g => g x)) := by
  induction xs with
  | nil => rfl
  | cons g xs ih => simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_or, ih]

/-- **Unate Intersection Approximator (`Theorem 3` Dual Form):**
Every `f` can be `ε`-approximated by the intersection (`List.all`) of the same number of unate
functions (applying `thm_3_universal_unate_approx_of_params` to `!f` and negating via
`isUnate_not`). -/
theorem thm_3_universal_unate_inter_of_params {n d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd1 : 1 ≤ d)
    (hdr : (d : ℝ) ≤ (ε / (4 * Real.log (4 / ε))) * (n : ℝ))
    (f : (Fin n → Bool) → Bool) :
    ∃ hs : List ((Fin n → Bool) → Bool),
      (∀ h ∈ hs, IsUnate h) ∧
      hs.length ≤ Nat.ceil (Real.log (4 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) ∧
      (hs.length : ℝ) ≤
        Real.log (4 / ε) * ((n + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) + 1 ∧
      EpsApprox ε f (fun x => hs.all (fun h => h x)) := by
  obtain ⟨gs, hgu, hlen, hent, herr⟩ :=
    thm_3_universal_unate_approx_of_params hε0 hε1 hd1 hdr (fun x => !(f x))
  let hs : List ((Fin n → Bool) → Bool) := gs.map (fun g x => !(g x))
  refine ⟨hs, fun h hh => ?_, by simpa [hs] using hlen, by simpa [hs] using hent, ?_⟩
  · simp only [hs, List.mem_map] at hh
    obtain ⟨g, hg, rfl⟩ := hh
    exact isUnate_not (hgu g hg)
  · unfold EpsApprox disagreeProb at herr ⊢
    have heq : Finset.univ.filter (fun x : Fin n → Bool =>
        f x ≠ hs.all (fun h => h x)) =
        Finset.univ.filter (fun x : Fin n → Bool => (!(f x)) ≠ gs.any (fun g => g x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdem : hs.all (fun h => h x) = !(gs.any (fun g => g x)) :=
        all_map_not_eq_not_any gs x
      rw [hdem]
      cases f x <;> cases gs.any (fun g => g x) <;> decide
    rwa [heq]

/-- **Absolute-Constant Unate Intersection Corollary (`Theorem 3` Part 2):**
There exists `c < 1` and `N₀` such that for all `n ≥ N₀`, every Boolean function is
`0.01`-approximated by the intersection of at most `2 ^ (c * n)` unate functions. -/
theorem thm_3_constant_eps_001 :
    ∃ c : ℝ, c < 1 ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ f : (Fin n → Bool) → Bool,
      ∃ hs : List ((Fin n → Bool) → Bool),
        (∀ h ∈ hs, IsUnate h) ∧
        (hs.length : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) ∧
        EpsApprox (1 / 100) f (fun x => hs.all (fun h => h x)) := by
  let ε : ℝ := 1 / 100
  let ρ₀ : ℝ := ε / (8 * Real.log (4 / ε))
  let ρ : ℝ := ε / (4 * Real.log (4 / ε))
  have hlog4 : 1 < Real.log (4 / ε) := by
    have hexp : Real.exp 1 < 4 / ε := lt_trans Real.exp_one_lt_d9 (by norm_num [ε])
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hρ0_pos : 0 < ρ₀ := by positivity
  have hρ_lt_quarter : ρ < 1 / 4 := by
    dsimp only [ρ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hρ0_lt_half : ρ₀ < 1 / 2 := by
    have hhalf : ρ₀ < ρ := by
      dsimp only [ρ₀, ρ]
      exact div_lt_div_of_pos_left (by norm_num [ε]) (by positivity) (by nlinarith)
    linarith
  have hH_pos : 0 < binaryEntropy ρ₀ := binaryEntropy_pos_of_mem_Ioo hρ0_pos (by linarith)
  let N_min : ℕ := Nat.ceil (1 / ρ₀) + 1
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (4 / binaryEntropy ρ₀)
  have hK2_1 : 1 ≤ K₂ := by
    have : 0 < (4 : ℝ) / binaryEntropy ρ₀ := by positivity
    exact_mod_cast (by linarith : (0 : ℝ) < (K₂ : ℝ))
  obtain ⟨N_p2, hN_p2⟩ := succ_pow_le_two_pow_of_large K₂ hK2_1
  let N_L : ℕ := Nat.ceil ((Real.log (4 / ε) + 1) * 4 / binaryEntropy ρ₀) + K₂ + 1
  let N₀ : ℕ := max N_min (max N_p2 N_L)
  refine ⟨1 - binaryEntropy ρ₀ / 2, by linarith, N₀, fun n hn f => ?_⟩
  have hn_min : N_min ≤ n := (le_max_left _ _).trans hn
  have hn_p2 : N_p2 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_L : N_L ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have h1_le : 1 ≤ ρ₀ * (n : ℝ) := by
    have h1 : 1 / ρ₀ ≤ (n : ℝ) := by
      have hc := Nat.le_ceil (1 / ρ₀)
      have hn' : (Nat.ceil (1 / ρ₀) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (1 / ρ₀) ≤ n)
      exact hc.trans hn'
    have h1' := (div_le_iff₀ hρ0_pos).mp h1
    linarith
  let d : ℕ := Nat.ceil (ρ₀ * (n : ℝ))
  have hd1 : 1 ≤ d := Nat.one_le_ceil_iff.mpr (by linarith)
  have hd_ge : ρ₀ * (n : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le : (d : ℝ) ≤ ρ * (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ₀ * (n : ℝ))
    have : (d : ℝ) ≤ 2 * (ρ₀ * (n : ℝ)) := by linarith
    calc (d : ℝ) ≤ 2 * (ρ₀ * (n : ℝ)) := this
      _ = ρ * (n : ℝ) := by dsimp only [ρ₀, ρ]; ring
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε ≤ 1 := by norm_num [ε]
  obtain ⟨hs, hhu, _, hent, herr⟩ :=
    thm_3_universal_unate_inter_of_params hε0 hε1 hd1 hd_le f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_ge : ρ₀ ≤ (d : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hd_ge
  have hdn_le_half : (d : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    calc (d : ℝ) ≤ ρ * (n : ℝ) := hd_le
      _ ≤ (1 / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hρ_lt_quarter.le hn_pos.le
      _ ≤ 1 / 2 * (n : ℝ) := by linarith
  have hH_ge : binaryEntropy ρ₀ ≤ binaryEntropy ((d : ℝ) / (n : ℝ)) :=
    binaryEntropy_le_of_le_half hρ0_pos.le hdn_ge hdn_le_half
  have hpow_H : (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) ≤
      (2 : ℝ) ^ ((1 - binaryEntropy ρ₀) * (n : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  have hn1_bound : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((binaryEntropy ρ₀ / 4) * (n : ℝ)) := by
    have hnat := hN_p2 n hn_p2
    have hK2_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr hK2_1
    have hpow_r : ((n + 1 : ℕ) : ℝ) ^ (K₂ : ℝ) ≤ ((2 : ℝ) ^ ((n : ℝ) / (K₂ : ℝ))) ^ (K₂ : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hK2_pos.ne', Real.rpow_natCast,
        Real.rpow_natCast]
      exact hnat
    have hle_k : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (K₂ : ℝ)) := by
      by_contra hlt
      push Not at hlt
      have hgt := Real.rpow_lt_rpow (by positivity) hlt hK2_pos
      linarith
    have hinv2 : 1 / (K₂ : ℝ) < binaryEntropy ρ₀ / 4 := by
      rw [div_lt_iff₀ hK2_pos]
      have h1 := mul_lt_mul_of_pos_right hK₂ (by positivity : 0 < binaryEntropy ρ₀ / 4)
      have hs : (4 / binaryEntropy ρ₀) * (binaryEntropy ρ₀ / 4) = 1 := by field_simp [hH_pos.ne']
      linarith
    have hexp : (2 : ℝ) ^ ((n : ℝ) / (K₂ : ℝ)) ≤ (2 : ℝ) ^ ((binaryEntropy ρ₀ / 4) * (n : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [div_eq_mul_inv, mul_comm (n : ℝ) (K₂ : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hinv2.le) hn_pos.le
    exact hle_k.trans hexp
  have hlog_bound : Real.log (4 / ε) + 1 ≤ (2 : ℝ) ^ ((binaryEntropy ρ₀ / 4) * (n : ℝ)) := by
    have hn_ge_L : (Real.log (4 / ε) + 1) * 4 / binaryEntropy ρ₀ ≤ (n : ℝ) := by
      have hc := Nat.le_ceil ((Real.log (4 / ε) + 1) * 4 / binaryEntropy ρ₀)
      have hn' : (Nat.ceil ((Real.log (4 / ε) + 1) * 4 / binaryEntropy ρ₀) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega :
          Nat.ceil ((Real.log (4 / ε) + 1) * 4 / binaryEntropy ρ₀) ≤ n)
      exact hc.trans hn'
    have hexp_ge : Real.log (4 / ε) + 1 ≤ (binaryEntropy ρ₀ / 4) * (n : ℝ) := by
      have := (div_le_iff₀ hH_pos).mp hn_ge_L
      linarith
    have hself : ∀ y : ℝ, 0 ≤ y → y ≤ (2 : ℝ) ^ y := by
      intro y hy
      have hnat_pow : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (m - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m' hm' ih' =>
            have hpow : 2 ^ m' = 2 * 2 ^ (m' - 1) := by
              conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ']
            rw [Nat.add_sub_cancel, hpow]
            omega
      by_cases hm0 : Nat.ceil y = 0
      · have hy0 : y ≤ 0 := Nat.ceil_eq_zero.mp hm0
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ y from by positivity]
      · have hm1 : 1 ≤ Nat.ceil y := Nat.one_le_iff_ne_zero.mpr hm0
        have hle_m : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
        have hm_pow : (Nat.ceil y : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil y - 1) := by
          exact_mod_cast hnat_pow (Nat.ceil y) hm1
        have hm_le_y : ((Nat.ceil y - 1 : ℕ) : ℝ) ≤ y := by
          have hlt := Nat.ceil_lt_add_one hy
          rw [Nat.cast_sub hm1, Nat.cast_one]
          linarith
        have h2pow : (2 : ℝ) ^ ((Nat.ceil y - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ y :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_y
        rw [Real.rpow_natCast] at h2pow
        exact hle_m.trans (hm_pow.trans h2pow)
    have hbase : Real.log (4 / ε) + 1 ≤ (2 : ℝ) ^ (Real.log (4 / ε) + 1) :=
      hself _ (by positivity)
    exact hbase.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge)
  have hfinal_len : (hs.length : ℝ) ≤ (2 : ℝ) ^ ((1 - binaryEntropy ρ₀ / 2) * (n : ℝ)) := by
    have hpow_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) := by
      have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h1sub : 0 ≤ (1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ) := by
        have hb1 := binaryEntropy_le_one (by positivity) (hdn_le_half.trans (by norm_num))
        nlinarith
      have hp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) h1sub
      nlinarith
    have h1 : (hs.length : ℝ) ≤
        (Real.log (4 / ε) + 1) * ((n + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) := by
      linarith
    calc (hs.length : ℝ)
        ≤ (Real.log (4 / ε) + 1) * ((n + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ ((1 - binaryEntropy ((d : ℝ) / (n : ℝ))) * (n : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ ((binaryEntropy ρ₀ / 4) * (n : ℝ)) *
            (2 : ℝ) ^ ((binaryEntropy ρ₀ / 4) * (n : ℝ)) *
            (2 : ℝ) ^ ((1 - binaryEntropy ρ₀) * (n : ℝ)) := by
          refine mul_le_mul (mul_le_mul hlog_bound hn1_bound (by positivity) (by positivity))
            hpow_H (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((1 - binaryEntropy ρ₀ / 2) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
  exact ⟨hs, hhu, hfinal_len, herr⟩

/-- **Parametric Degree-`d` PTF Approximation (`Theorem 4`):**
For any `0 < ε ≤ 1`, `1 ≤ d`, `d ≤ n`, every `f : Cube n → Bool` is approximated to error at most
`ε + ⌈ln(1/ε) · 2^n / Vol(n, d)⌉ · Vol(n, d - 1) / 2^n` by the disjunction (or intersection) of
at most `⌈ln(1/ε) · 2^n / Vol(n, d)⌉` degree-`d` PTFs. When `d ≤ ρ n` with `ρ ≤ 1 / 4`, the error is
at most `ε + ρ · (2 ln(1/ε) + 1)`. -/
theorem thm_4_universal_ptf_approx_of_params {n d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (f : Cube n → Bool) :
    ∃ gs : List (Cube n → Bool),
      (∀ g ∈ gs, HasPTFDegree g d) ∧
      gs.length ≤ Nat.ceil (Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) ∧
      disagreeProb f (fun x => gs.all (fun g => g x)) ≤
        ε + (Nat.ceil (Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) : ℝ) *
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := by
  let fnot : Cube n → Bool := fun x => !(f x)
  obtain ⟨centers, hlen_c, huncov⟩ := lem_4_1_hamming_ball_cover n d hε0 hε1
  let gChoice : (z : Cube n) →
      {g : Cube n → Bool // HasPTFDegree g d ∧
        (∀ x : Cube n, hammingDist x z = d → g x = fnot x) ∧
        (∀ x : Cube n, d < hammingDist x z → g x = false)} := fun z =>
    let ex := prop_4_4_ball_ptf_repaired hd1 hdn fnot z
    ⟨Classical.choose ex, (Classical.choose_spec ex).1,
      (Classical.choose_spec ex).2.1, (Classical.choose_spec ex).2.2.1⟩
  let gs_or : List (Cube n → Bool) := centers.map (fun z => (gChoice z).1)
  have hmatch : ∀ j : Fin centers.length,
      (∀ x, hammingDist x centers[j.1] = d → (gs_or[j.1]'(by simp [gs_or])) x = fnot x) ∧
      (∀ x, d < hammingDist x centers[j.1] → (gs_or[j.1]'(by simp [gs_or])) x = false) := by
    intro j
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [gs_or, List.getElem_map]; exact (gChoice centers[j.1]).2.2.1 x hx
    · simp only [gs_or, List.getElem_map]; exact (gChoice centers[j.1]).2.2.2 x hx
  have herr_or := disagreeProb_disjunction_of_ball_subapprox hd1 fnot centers gs_or
    (by simp [gs_or]) hmatch
  let hs : List (Cube n → Bool) := gs_or.map (fun g x => !(g x))
  refine ⟨hs, fun h hh => ?_, by simpa [hs, gs_or] using hlen_c, ?_⟩
  · simp only [hs, gs_or, List.mem_map] at hh
    obtain ⟨g, ⟨z, _, rfl⟩, rfl⟩ := hh
    exact hasPTFDegree_not (gChoice z).2.1
  · have herr_eq : disagreeProb f (fun x => hs.all (fun h => h x)) =
        disagreeProb fnot (fun x => gs_or.any (fun g => g x)) := by
      unfold disagreeProb
      congr 2
      refine congrArg Nat.cast (congrArg Finset.card (by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fnot]
        have hdem : hs.all (fun h => h x) = !(gs_or.any (fun g => g x)) :=
          all_map_not_eq_not_any gs_or x
        rw [hdem]
        cases f x <;> cases gs_or.any (fun g => g x) <;> simp))
    rw [herr_eq]
    have h1 : ((Finset.univ.filter (fun x : Cube n =>
        ∀ z ∈ centers, x ∉ hammingBall z d)).card : ℝ) / (2 : ℝ) ^ n ≤ ε :=
      (div_le_iff₀ (by positivity)).mpr huncov
    have h2 : (centers.length : ℝ) * (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤
        (Nat.ceil (Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) : ℝ) *
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_c) (Nat.cast_nonneg _))
        (by positivity)
    linarith

private lemma choose_ge_sub_pow_div_factorial {n d : ℕ} (_hdn : d ≤ n) :
    ((n - d : ℕ) : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ (Nat.choose n d : ℝ) := by
  have hnat : (n - d) ^ d ≤ Nat.descFactorial n d := by
    induction d with
    | zero => simp
    | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left (by omega) k
        exact Nat.mul_le_mul (by omega) (h1.trans (ih (by omega)))
  have hch := Nat.choose_eq_descFactorial_div_factorial n d
  have hdvd : Nat.factorial d ∣ Nat.descFactorial n d := Nat.factorial_dvd_descFactorial n d
  have hmul_nat : (n - d) ^ d ≤ Nat.choose n d * Nat.factorial d := by
    refine hnat.trans ?_
    rw [hch, Nat.div_mul_cancel hdvd]
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [div_le_iff₀ hfac_pos]
  exact_mod_cast hmul_nat

/-- **Constant-`d` `Theorem 4` Corollaries:**
1. For any fixed `1 ≤ d`, `0 < ε ≤ 1`, and `n ≥ 4 * d`, every `f` is
   `(ε + (2 * d * ln(1/ε) + d) / n)`-approximated by the intersection of at most
   `Nat.factorial d * ln(1/ε) * 2^n / (n - d)^d + 1` degree-`d` PTFs.
2. Setting `ε = 1 / n` for `n ≥ max 3 (4 * d)` gives error at most `(1 + 2 * d * ln n + d) / n`
   with at most `Nat.factorial d * ln n * 2^n / (n - d)^d + 1` degree-`d` PTFs. -/
theorem thm_4_constant_d_corollaries {n d : ℕ} (hd1 : 1 ≤ d) (hd4n : 4 * d ≤ n) :
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f : Cube n → Bool,
      ∃ hs : List (Cube n → Bool),
        (∀ h ∈ hs, HasPTFDegree h d) ∧
        (hs.length : ℝ) ≤
          (Nat.factorial d : ℝ) * Real.log (1 / ε) * (2 : ℝ) ^ n /
            ((n - d : ℕ) : ℝ) ^ d + 1 ∧
        EpsApprox (ε + (2 * (d : ℝ) * Real.log (1 / ε) + (d : ℝ)) / (n : ℝ)) f
          (fun x => hs.all (fun h => h x))) ∧
    (3 ≤ n → ∀ f : Cube n → Bool,
      ∃ hs : List (Cube n → Bool),
        (∀ h ∈ hs, HasPTFDegree h d) ∧
        (hs.length : ℝ) ≤
          (Nat.factorial d : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ n /
            ((n - d : ℕ) : ℝ) ^ d + 1 ∧
        EpsApprox ((1 + 2 * (d : ℝ) * Real.log (n : ℝ) + (d : ℝ)) / (n : ℝ)) f
          (fun x => hs.all (fun h => h x))) := by
  have hdn : d ≤ n := by omega
  have h2d_lt_n : 2 * d < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by
    have : 0 < n - d := by omega
    exact Nat.cast_pos.mpr this
  have hvol_pos : (0 : ℝ) < (hammingBallVol n d : ℝ) :=
    Nat.cast_pos.mpr (hammingBallVol_pos n d)
  have hrho : (d : ℝ) ≤ ((d : ℝ) / (n : ℝ)) * (n : ℝ) := by
    rw [div_mul_cancel₀ _ hn_pos.ne']
  have hrho_half : (d : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h2dn : 2 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ n)
    linarith
  have hsurf := lem_4_5_surface_to_volume_rho hd1 hrho hrho_half
  have hhalf : 2 * (hammingBallVol n d : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hammingBallVol_le_half_two_pow h2d_lt_n
  have hvol_prev : (hammingBallVol n (d - 1) : ℝ) ≤ ((d : ℝ) / (n : ℝ)) * (2 : ℝ) ^ n := by
    calc (hammingBallVol n (d - 1) : ℝ)
        ≤ 2 * ((d : ℝ) / (n : ℝ)) * (hammingBallVol n d : ℝ) := hsurf
      _ = ((d : ℝ) / (n : ℝ)) * (2 * (hammingBallVol n d : ℝ)) := by ring
      _ ≤ ((d : ℝ) / (n : ℝ)) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hhalf (by positivity)
  have hvol_lb : ((n - d : ℕ) : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ (hammingBallVol n d : ℝ) :=
    (choose_ge_sub_pow_div_factorial hdn).trans (by exact_mod_cast choose_le_hammingBallVol n d)
  have core : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f : Cube n → Bool,
      ∃ hs : List (Cube n → Bool),
        (∀ h ∈ hs, HasPTFDegree h d) ∧
        (hs.length : ℝ) ≤
          (Nat.factorial d : ℝ) * Real.log (1 / ε) * (2 : ℝ) ^ n /
            ((n - d : ℕ) : ℝ) ^ d + 1 ∧
        EpsApprox (ε + (2 * (d : ℝ) * Real.log (1 / ε) + (d : ℝ)) / (n : ℝ)) f
          (fun x => hs.all (fun h => h x)) := by
    intro ε hε0 hε1 f
    obtain ⟨hs, hptf, hlen, herr⟩ := thm_4_universal_ptf_approx_of_params hε0 hε1 hd1 hdn f
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    have hceil_lt : (Nat.ceil (Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) : ℝ) ≤
        Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsz : (hs.length : ℝ) ≤
        (Nat.factorial d : ℝ) * Real.log (1 / ε) * (2 : ℝ) ^ n / ((n - d : ℕ) : ℝ) ^ d + 1 := by
      have h1 : (hs.length : ℝ) ≤
          Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1 :=
        (by exact_mod_cast hlen : (hs.length : ℝ) ≤ _).trans hceil_lt
      have h2 : Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) ≤
          (Nat.factorial d : ℝ) * Real.log (1 / ε) * (2 : ℝ) ^ n / ((n - d : ℕ) : ℝ) ^ d := by
        have hinv : 1 / (hammingBallVol n d : ℝ) ≤
            (Nat.factorial d : ℝ) / ((n - d : ℕ) : ℝ) ^ d := by
          rw [div_le_div_iff₀ hvol_pos (by positivity)]
          have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial d : ℝ))).mp hvol_lb
          linarith
        calc Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)
            = Real.log (1 / ε) * (2 : ℝ) ^ n * (1 / (hammingBallVol n d : ℝ)) := by ring
          _ ≤ Real.log (1 / ε) * (2 : ℝ) ^ n *
              ((Nat.factorial d : ℝ) / ((n - d : ℕ) : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (Nat.factorial d : ℝ) * Real.log (1 / ε) * (2 : ℝ) ^ n /
              ((n - d : ℕ) : ℝ) ^ d := by ring
      linarith
    have herr' : disagreeProb f (fun x => hs.all (fun h => h x)) ≤
        ε + (2 * (d : ℝ) * Real.log (1 / ε) + (d : ℝ)) / (n : ℝ) := by
      have hsub : (Nat.ceil (Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ)) : ℝ) *
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤
          (Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1) *
            (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hceil_lt (Nat.cast_nonneg _)) (by positivity)
      have hsplit : (Real.log (1 / ε) * (2 : ℝ) ^ n / (hammingBallVol n d : ℝ) + 1) *
          (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n =
          Real.log (1 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ)) +
            (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n := by
        field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0), hvol_pos.ne']
      have ht1 : Real.log (1 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ)) ≤
          2 * (d : ℝ) * Real.log (1 / ε) / (n : ℝ) := by
        have hr : (hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ) ≤
            2 * ((d : ℝ) / (n : ℝ)) := (div_le_iff₀ hvol_pos).mpr hsurf
        calc Real.log (1 / ε) * ((hammingBallVol n (d - 1) : ℝ) / (hammingBallVol n d : ℝ))
            ≤ Real.log (1 / ε) * (2 * ((d : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hr hlog_nn
          _ = 2 * (d : ℝ) * Real.log (1 / ε) / (n : ℝ) := by ring
      have ht2 : (hammingBallVol n (d - 1) : ℝ) / (2 : ℝ) ^ n ≤ (d : ℝ) / (n : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr hvol_prev
      have hsum_t : (2 * (d : ℝ) * Real.log (1 / ε) + (d : ℝ)) / (n : ℝ) =
          2 * (d : ℝ) * Real.log (1 / ε) / (n : ℝ) + (d : ℝ) / (n : ℝ) := add_div _ _ _
      linarith
    exact ⟨hs, hptf, hsz, herr'⟩
  refine ⟨core, fun hn3 f => ?_⟩
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hinv_le1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
  obtain ⟨hs, hptf, hsz, herr⟩ := core hinv_pos hinv_le1 f
  have hlog_inv : Real.log (1 / (1 / (n : ℝ))) = Real.log (n : ℝ) := by rw [one_div_one_div]
  rw [hlog_inv] at hsz herr
  have herr_rew : 1 / (n : ℝ) + (2 * (d : ℝ) * Real.log (n : ℝ) + (d : ℝ)) / (n : ℝ) =
      (1 + 2 * (d : ℝ) * Real.log (n : ℝ) + (d : ℝ)) / (n : ℝ) := by ring
  rw [herr_rew] at herr
  exact ⟨hs, hptf, hsz, herr⟩

/-- Canonical `2^n`-bit truth-table word of `f : Cube n → Bool` ordered along `allBitvecs n`. -/
def truthWord {n : ℕ} (f : Cube n → Bool) : Word :=
  (allBitvecs n).map (fun v => f (wordToAssign n v))

/-- `truthWord f` has exact length `2 ^ n`. -/
theorem truthWord_length {n : ℕ} (f : Cube n → Bool) : (truthWord f).length = 2 ^ n := by
  unfold truthWord
  rw [List.length_map, allBitvecs_length]

/-- `truthWord` is injective on `Cube n → Bool`. -/
theorem truthWord_injective (n : ℕ) : Function.Injective (@truthWord n) := by
  intro f g heq
  funext x
  let w : Word := assignToWord x
  have hmem : w ∈ allBitvecs n := mem_allBitvecs_iff.mpr (assignToWord_length x)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
  have hget := congrArg (fun l => l[k]?) heq
  have hk_f : (truthWord f)[k]? = some (f (wordToAssign n w)) := by
    unfold truthWord
    rw [List.getElem?_map, List.getElem?_eq_getElem hk_lt, hk_eq]
    rfl
  have hk_g : (truthWord g)[k]? = some (g (wordToAssign n w)) := by
    unfold truthWord
    rw [List.getElem?_map, List.getElem?_eq_getElem hk_lt, hk_eq]
    rfl
  rw [hk_f, hk_g, Option.some.injEq] at hget
  simpa [w] using hget

/-- The `i`-th point in `Cube n` along `allBitvecs n` (defaulting safely to `false`). -/
def pointAt (n i : ℕ) : Cube n :=
  wordToAssign n ((allBitvecs n).getD i (List.replicate n false))

/-- Reading bit `i < 2^n` of `truthWord f` yields `f (pointAt n i)`. -/
theorem truthWord_getD {n : ℕ} (f : Cube n → Bool) {i : ℕ} (hi : i < 2 ^ n) :
    (truthWord f).getD i false = f (pointAt n i) := by
  have hi' : i < (allBitvecs n).length := by simpa [allBitvecs_length] using hi
  unfold truthWord pointAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  rfl

private theorem finrank_lowDegreeSubsets_eq (n d : ℕ) :
    Module.finrank ℝ ({S : Finset (Fin n) // S.card ≤ d} → ℝ) = numLowDegree n d := by
  rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Fintype.card_subtype]
  rfl

private theorem exists_linearRel_pts (n d : ℕ) (idx : List ℕ) :
    ∃ lam : Fin (numLowDegree n d + 1) → ℝ,
      lam ≠ 0 ∧
      ∀ S : Finset (Fin n), S.card ≤ d →
        ∑ j : Fin (numLowDegree n d + 1), lam j * chi S (pointAt n (idx.getD j.1 0)) = 0 := by
  let k := numLowDegree n d + 1
  let B := {S : Finset (Fin n) // S.card ≤ d}
  let L : (Fin k → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun lam S => ∑ j : Fin k, lam j * chi S.1 (pointAt n (idx.getD j.1 0))
      map_add' := fun lam₁ lam₂ => by
        funext S
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r lam => by
        funext S
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, finrank_lowDegreeSubsets_eq] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨lam, hker, hne⟩ := hnot_inj
  refine ⟨lam, hne, fun S hS => ?_⟩
  exact congrFun hker ⟨S, hS⟩

private noncomputable def ptfExcl (n d : ℕ) (idx : List ℕ) : Word :=
  (List.finRange (numLowDegree n d + 1)).map
    (fun j => decide (0 < (Classical.choose (exists_linearRel_pts n d idx)) j))

private theorem ptfExcl_length (n d : ℕ) (idx : List ℕ) :
    (ptfExcl n d idx).length = numLowDegree n d + 1 := by
  simp [ptfExcl]

private theorem sum_mul_eq_zero_of_mem_polyDegLE {n d k : ℕ} {pts : Fin k → Cube n}
    {lam : Fin k → ℝ} (hlam : ∀ S : Finset (Fin n), S.card ≤ d →
      ∑ j : Fin k, lam j * chi S (pts j) = 0)
    {p : Cube n → ℝ} (hp : p ∈ polyDegLE n d) :
    ∑ j : Fin k, lam j * p (pts j) = 0 := by
  unfold polyDegLE at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
      obtain ⟨T, hT, rfl⟩ := hq
      exact hlam T hT
  | zero => simp
  | add x y _ _ hx hy =>
      have heq : ∑ j : Fin k, lam j * (x + y) (pts j) =
          (∑ j : Fin k, lam j * x (pts j)) + (∑ j : Fin k, lam j * y (pts j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [Pi.add_apply, mul_add]
      rw [heq, hx, hy, add_zero]
  | smul r x _ hx =>
      have heq : ∑ j : Fin k, lam j * (r • x) (pts j) =
          r * ∑ j : Fin k, lam j * x (pts j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, hx, mul_zero]

private theorem isConsistentVec_truthWord_of_hasPTFDegree {n d : ℕ} {f : Cube n → Bool}
    (hf : HasPTFDegree f d) :
    isConsistentVec (2 ^ n) (numLowDegree n d + 1) (ptfExcl n d) (truthWord f) = true := by
  unfold isConsistentVec
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨truthWord_length f, fun idx hidx => ?_⟩
  rw [decide_eq_true_eq]
  intro hbad
  have hidx_len := mem_increasingTuples_length hidx
  have hidx_lt := mem_increasingTuples_lt hidx
  let k := numLowDegree n d + 1
  let lam := Classical.choose (exists_linearRel_pts n d idx)
  have hlam_spec := Classical.choose_spec (exists_linearRel_pts n d idx)
  obtain ⟨q, hq_deg, hq_sign⟩ := hf
  have hsum_zero : ∑ j : Fin k, lam j * q (pointAt n (idx.getD j.1 0)) = 0 :=
    sum_mul_eq_zero_of_mem_polyDegLE hlam_spec.2 hq_deg
  have hcoord : ∀ j : Fin k,
      f (pointAt n (idx.getD j.1 0)) = decide (0 < lam j) := by
    intro j
    have hj_lt : j.1 < idx.length := by rw [hidx_len]; exact j.isLt
    have hi_mem : idx[j.1] ∈ idx := List.getElem_mem hj_lt
    have hi_lt2n : idx[j.1] < 2 ^ n := hidx_lt _ hi_mem
    have hidx_get : idx.getD j.1 0 = idx[j.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
      rfl
    have hj_map : (idx.map (fun i => (truthWord f).getD i false))[j.1]? =
        some ((truthWord f).getD (idx.getD j.1 0) false) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt, hidx_get]
      rfl
    have hj_ex : (ptfExcl n d idx)[j.1]? = some (decide (0 < lam j)) := by
      rw [List.getElem?_eq_getElem (by rw [ptfExcl_length]; exact j.isLt)]
      simp only [ptfExcl, List.getElem_map, List.getElem_finRange]
      exact congrArg (fun x => some (decide (0 < lam x))) (Fin.eta j _)
    have hget := congrArg (fun l => l[j.1]?) hbad
    rw [hj_map, hj_ex, Option.some.injEq] at hget
    rw [hidx_get] at hget ⊢
    rw [← truthWord_getD f hi_lt2n]
    exact hget
  have hnonneg : ∀ j : Fin k, 0 ≤ lam j * q (pointAt n (idx.getD j.1 0)) := by
    intro j
    have hc := hcoord j
    by_cases hpos : 0 < lam j
    · have hf_t : f (pointAt n (idx.getD j.1 0)) = true := by simpa [hpos] using hc
      exact mul_nonneg hpos.le ((hq_sign _).1 hf_t).le
    · have hf_f : f (pointAt n (idx.getD j.1 0)) = false := by simpa [hpos] using hc
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hpos) ((hq_sign _).2 hf_f).le
  have hex_pos : ∃ j₀ : Fin k, 0 < lam j₀ * q (pointAt n (idx.getD j₀.1 0)) := by
    have hne : ∃ j₀ : Fin k, lam j₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hlam_spec.1 (funext hnone)
    obtain ⟨j₀, hj0⟩ := hne
    refine ⟨j₀, ?_⟩
    have hc := hcoord j₀
    rcases lt_or_gt_of_ne hj0 with hlt | hgt
    · have hnot : ¬ 0 < lam j₀ := not_lt.mpr hlt.le
      have hf_f : f (pointAt n (idx.getD j₀.1 0)) = false := by simpa [hnot] using hc
      exact mul_pos_of_neg_of_neg hlt ((hq_sign _).2 hf_f)
    · have hf_t : f (pointAt n (idx.getD j₀.1 0)) = true := by simpa [hgt] using hc
      exact mul_pos hgt ((hq_sign _).1 hf_t)
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hsum_pos : 0 < ∑ j : Fin k, lam j * q (pointAt n (idx.getD j.1 0)) :=
    Finset.sum_pos' (fun j _ => hnonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
  linarith

/-- Finite set of all Boolean functions `Cube n → Bool` computable by a degree-`d` PTF. -/
noncomputable def ptfClass (n d : ℕ) : Finset (Cube n → Bool) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun f : Cube n → Bool => HasPTFDegree f d)

/-- **Chow's Polynomial Threshold Function Count (`[Cho61]` via `BFT97` Tight Sauer–Shelah):**
Using linear dependence of evaluations of `D + 1 = numLowDegree n d + 1` points against
`{χ_S : |S| ≤ d}`, every degree-`d` PTF lies in `sauerEnum (2^n) (D + 1) (ptfExcl n d)`, so the
class size is bounded by `(sauerEnum (2^n) (D + 1) allTrueExcl).length ≤ (2^n + 1)^D ≤ 2^((n+1)^{d+1})`. -/
theorem cho61_ptf_count_le (n d : ℕ) :
    (ptfClass n d).card ≤ (sauerEnum (2 ^ n) (numLowDegree n d + 1) allTrueExcl).length ∧
    (sauerEnum (2 ^ n) (numLowDegree n d + 1) allTrueExcl).length ≤
      (2 ^ n + 1) ^ (numLowDegree n d) ∧
    (ptfClass n d).card ≤ 2 ^ ((n + 1) ^ (d + 1)) := by
  let D := numLowDegree n d
  have hexcl_len : ∀ idx, idx.length = D + 1 → (ptfExcl n d idx).length = D + 1 :=
    fun idx _ => ptfExcl_length n d idx
  have hsub : (ptfClass n d).card ≤ (sauerEnum (2 ^ n) (D + 1) (ptfExcl n d)).length := by
    have hmap : (ptfClass n d).card ≤ (sauerEnum (2 ^ n) (D + 1) (ptfExcl n d)).toFinset.card := by
      refine Finset.card_le_card_of_injOn truthWord (fun f hf => ?_) (fun f _ g _ h =>
        truthWord_injective n h)
      simp only [Finset.mem_coe, List.mem_toFinset]
      have hptf : HasPTFDegree f d := by
        dsimp only [ptfClass] at hf
        classical
        exact (Finset.mem_filter.mp hf).2
      exact (mem_sauerEnum_iff (2 ^ n) (D + 1) (ptfExcl n d) hexcl_len (truthWord f)).mpr
        (isConsistentVec_truthWord_of_hasPTFDegree hptf)
    exact hmap.trans (List.toFinset_card_le _)
  have htight : sauerBound (2 ^ n) (D + 1) =
      (sauerEnum (2 ^ n) (D + 1) allTrueExcl).length :=
    (BFT97SharpnessAndWitnessTheorem.sauer_shelah_tight_hamming_ball (2 ^ n) (D + 1)).symm
  have hsauer : (sauerEnum (2 ^ n) (D + 1) (ptfExcl n d)).length ≤
      (sauerEnum (2 ^ n) (D + 1) allTrueExcl).length := by
    rw [← htight]
    exact sauerEnum_length_le (2 ^ n) (D + 1) (ptfExcl n d) hexcl_len
  have hpow1 : (sauerEnum (2 ^ n) (D + 1) allTrueExcl).length ≤ (2 ^ n + 1) ^ D := by
    rw [← htight]
    simpa using sauerBound_le_pow (2 ^ n) (D + 1) (by omega)
  have hpow2 : (2 ^ n + 1) ^ D ≤ 2 ^ ((n + 1) ^ (d + 1)) := by
    have hbase : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [pow_succ']
      omega
    have h1 : (2 ^ n + 1) ^ D ≤ (2 ^ (n + 1)) ^ D := Nat.pow_le_pow_left hbase D
    have h2 : (2 ^ (n + 1)) ^ D = 2 ^ ((n + 1) * D) := by rw [← pow_mul]
    have hD_le : D ≤ (n + 1) ^ d := numLowDegree_le_pow n d
    have hexp : (n + 1) * D ≤ (n + 1) ^ (d + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left (n + 1) hD_le
    exact h1.trans (h2 ▸ Nat.pow_le_pow_right (by norm_num) hexp)
  exact ⟨hsub.trans hsauer, hpow1, ((hsub.trans hsauer).trans hpow1).trans hpow2⟩

end UniversalBoundsAndCho61

end PNP.BT13HammingCoverUnatePTFCore