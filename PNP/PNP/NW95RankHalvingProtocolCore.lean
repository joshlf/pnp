/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.DeterministicQueryLiftingCore
import PNP.LovettDiscrepancyAndRankCore

/-!
# Nisan–Wigderson (1995) Rank-Halving Protocol & Log-Rank Equivalence

This module formalizes the first main theorem of Noam Nisan and Avi Wigderson, *On rank vs.
communication complexity* (*Combinatorica* 15(4):557–565, 1995, `doi:10.1007/bf01192527`;
preliminary version in *FOCS 1994*, `doi:10.1109/sfcs.1994.365711`): the exact equivalence between
the Log-Rank Conjecture and the existence of large monochromatic rectangles in every low-rank
Boolean communication matrix.

## Main Results

1. **Real Rank, Submatrix Restriction, & Mehlhorn–Schmidt Lower Bound (`Section 1`):**
   - Bridges `boolMatrix`, `matRank`, and `subMatRank` (`PNP.LovettDiscrepancyAndRankCore`) with
     deterministic communication protocols (`DetCommProtocol`, `HasCCCost` from
     `PNP.DeterministicQueryLiftingCore`).
   - Proves `matRank_submatrix_eq_subMatRank`: restricting `M : X → Y → Bool` to subtypes `A` and
     `B` preserves real rank (`matRank (restrictMatrix M A B) = subMatRank M A B`).
   - Packages Mehlhorn–Schmidt in both discrete (`Nat.clog 2 (matRank M) ≤ c`) and real-logarithm
     (`Real.logb 2 (matRank M : ℝ) ≤ (c : ℝ)`) forms (`mehlhorn_schmidt_real_logb_le_ccCost`).
2. **Monochromatic Rectangle Density & Exact Protocol Converse (`Section 2`):**
   - Defines `HasLargeMonoRect M δ` (existence of a nonempty monochromatic rectangle `A × B` of
     density `≥ δ`, i.e., `δ * (|X| * |Y|) ≤ |A| * |B|`) and its submatrix analogue
     `HasLargeMonoSubRect M A B δ`.
   - Proves the exact converse `hasLargeMonoRect_of_detComm`: every nonempty Boolean matrix `M`
     with `HasCCCost M c` contains a monochromatic rectangle of density at least `2 ^ (-(c : ℤ))`
     (and `Fintype.card X * Fintype.card Y ≤ A.card * B.card * 2 ^ c`).
3. **Nisan–Wigderson Rank-Halving Protocol & Log-Rank Equivalence (`Section 3`):**
   - Proves `nw95_rank_halving_protocol`: if every nonempty rank-`≥ 2` submatrix `A × B` of `M`
     of rank `s = subMatRank M A B` contains a monochromatic rectangle of real density at least
     `((2 : ℝ) ^ f s)⁻¹` (for monotone `f : Nat → Nat`), then
     `HasCCCost M (2 * Nat.clog 2 r * (f r + Nat.clog 2 (2 * r + 2)) + 2)` where `r = matRank M`,
     together with the explicit `O((f r + 1) * (Nat.clog 2 r + 1))` bound when `Nat.clog 2 r ≤ f r`.
   - Defines `LogRankConjecture` (`D^{cc}(M) ≤ poly(log₂ rank_ℝ(M))`) and
     `PolyLogMonoRectConjecture` (every nonempty Boolean matrix has a monochromatic rectangle of
     density `≥ 2^{-poly(log₂ rank_ℝ(M))}`), and proves their exact equivalence
     `nw95_log_rank_iff_large_mono_rect`.

## References

- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565, `doi:10.1007/bf01192527`; preliminary version in *FOCS 1994*,
  `doi:10.1109/sfcs.1994.365711`.
- Kurt Mehlhorn and Erik M. Schmidt (1982), *Las Vegas is better than determinism in VLSI and
  distributed computing*, *STOC 1982*, pp. 330–337.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NW95RankHalvingProtocolCore

open scoped BigOperators
open Matrix
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  HasRectPartition rectPartition_le_two_pow_ccCost)
open PNP.LovettDiscrepancyAndRankCore (boolMatrix matRank subMatRank subMatRank_univ
  subMatRank_mono mehlhorn_schmidt_rank_le_two_pow_ccCost mehlhorn_schmidt_log2_rank_le_ccCost
  mehlhorn_schmidt_clog2_rank_le_ccCost nisan_wigderson_protocol_of_rect_density
  nisan_wigderson_partition_of_rect_density nwPartBound block_rank_halving_of_mono_rect
  mono_rect_halves_rank)

/-! ## Section 1: Submatrix Restriction, Rank Preservation, and Mehlhorn–Schmidt -/

/-- Restriction of a Boolean communication matrix `M : X → Y → Bool` to subtypes `A : Finset X`
and `B : Finset Y`. -/
def restrictMatrix {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    {x : X // x ∈ A} → {y : Y // y ∈ B} → Bool :=
  fun x y => M x.1 y.1

/-- The real rank of `restrictMatrix M A B` equals `subMatRank M A B`. -/
theorem matRank_restrictMatrix_eq_subMatRank {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) :
    matRank (restrictMatrix M A B) = subMatRank M A B := by
  rfl

/-- Mehlhorn–Schmidt lower bound in real base-`2` logarithm form:
`Real.logb 2 (matRank M : ℝ) ≤ (c : ℝ)` whenever `HasCCCost M c`. -/
theorem mehlhorn_schmidt_real_logb_le_ccCost {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {c : Nat} (hcc : HasCCCost M c) :
    Real.logb 2 (matRank M : ℝ) ≤ (c : ℝ) := by
  by_cases h0 : matRank M = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (matRank M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : matRank M ≤ 2 ^ c := mehlhorn_schmidt_rank_le_two_pow_ccCost hcc
    have hleR : (matRank M : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast hle
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hleR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    exact hlog

/-- Discrete ceiling-logarithm Mehlhorn–Schmidt lower bound `Nat.clog 2 (matRank M) ≤ c`. -/
theorem mehlhorn_schmidt_clog_le_ccCost {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {c : Nat} (hcc : HasCCCost M c) :
    Nat.clog 2 (matRank M) ≤ c :=
  mehlhorn_schmidt_clog2_rank_le_ccCost hcc

/-! ## Section 2: Monochromatic Rectangle Density & Exact Protocol Converse -/

/-- Monochromatic rectangle density predicate `HasLargeMonoRect M δ`: there exist nonempty
`A : Finset X`, `B : Finset Y`, and `v : Bool` such that `M` is identically `v` on `A × B` and
`δ * (|X| * |Y|) ≤ |A| * |B|`. -/
def HasLargeMonoRect {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (δ : ℝ) : Prop :=
  ∃ (A : Finset X) (B : Finset Y) (v : Bool),
    A.Nonempty ∧ B.Nonempty ∧
    (∀ x ∈ A, ∀ y ∈ B, M x y = v) ∧
    δ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (A.card : ℝ) * (B.card : ℝ)

/-- Submatrix monochromatic rectangle density predicate `HasLargeMonoSubRect M A B δ`: inside
`A × B`, there exist nonempty `A' ⊆ A`, `B' ⊆ B`, and `v : Bool` such that `M` is identically `v`
on `A' × B'` and `δ * (|A| * |B|) ≤ |A'| * |B'|`. -/
def HasLargeMonoSubRect {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (δ : ℝ) : Prop :=
  ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
    A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
    (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
    δ * ((A.card : ℝ) * (B.card : ℝ)) ≤ (A'.card : ℝ) * (B'.card : ℝ)

/-- Equivalence between `HasLargeMonoRect (restrictMatrix M A B) δ` and
`HasLargeMonoSubRect M A B δ`. -/
theorem hasLargeMonoRect_restrictMatrix_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (δ : ℝ) :
    HasLargeMonoRect (restrictMatrix M A B) δ ↔ HasLargeMonoSubRect M A B δ := by
  constructor
  · rintro ⟨A', B', v, hAne, hBne, hmono, hdens⟩
    let A₀ : Finset X := A'.image Subtype.val
    let B₀ : Finset Y := B'.image Subtype.val
    have hA₀sub : A₀ ⊆ A := by
      intro x hx
      obtain ⟨⟨x', hx'⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact hx'
    have hB₀sub : B₀ ⊆ B := by
      intro y hy
      obtain ⟨⟨y', hy'⟩, _, rfl⟩ := Finset.mem_image.mp hy
      exact hy'
    have hA₀card : A₀.card = A'.card := Finset.card_image_of_injective A' Subtype.val_injective
    have hB₀card : B₀.card = B'.card := Finset.card_image_of_injective B' Subtype.val_injective
    refine ⟨A₀, B₀, v, hA₀sub, hB₀sub, hAne.image _, hBne.image _, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨⟨x', hx'⟩, hxm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨y', hy'⟩, hym, rfl⟩ := Finset.mem_image.mp hy
      exact hmono ⟨x', hx'⟩ hxm ⟨y', hy'⟩ hym
    · rw [hA₀card, hB₀card]
      simpa [Fintype.card_coe] using hdens
  · rintro ⟨A', B', v, hA'sub, hB'sub, hAne, hBne, hmono, hdens⟩
    let fA : {x : X // x ∈ A'} ↪ {x : X // x ∈ A} :=
      ⟨fun x => ⟨x.1, hA'sub x.2⟩,
       fun a b h => Subtype.ext (congrArg (Subtype.val : {x : X // x ∈ A} → X) h)⟩
    let fB : {y : Y // y ∈ B'} ↪ {y : Y // y ∈ B} :=
      ⟨fun y => ⟨y.1, hB'sub y.2⟩,
       fun a b h => Subtype.ext (congrArg (Subtype.val : {y : Y // y ∈ B} → Y) h)⟩
    let A₀ : Finset {x : X // x ∈ A} := A'.attach.map fA
    let B₀ : Finset {y : Y // y ∈ B} := B'.attach.map fB
    have hA₀card : A₀.card = A'.card := by simp [A₀]
    have hB₀card : B₀.card = B'.card := by simp [B₀]
    refine ⟨A₀, B₀, v, ?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hAne
      exact ⟨⟨x, hA'sub hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
    · obtain ⟨y, hy⟩ := hBne
      exact ⟨⟨y, hB'sub hy⟩, Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩⟩
    · intro x hx y hy
      obtain ⟨⟨x', hx'⟩, _, hxeq⟩ := Finset.mem_map.mp hx
      obtain ⟨⟨y', hy'⟩, _, hyeq⟩ := Finset.mem_map.mp hy
      have hx1 : x.1 = x' := congrArg (Subtype.val : {x : X // x ∈ A} → X) hxeq.symm
      have hy1 : y.1 = y' := congrArg (Subtype.val : {y : Y // y ∈ B} → Y) hyeq.symm
      dsimp only [restrictMatrix]
      rw [hx1, hy1]
      exact hmono x' hx' y' hy'
    · rw [hA₀card, hB₀card]
      simpa [Fintype.card_coe] using hdens

/-- Converting a real density inequality `((2 : ℝ) ^ d)⁻¹ * (a * b) ≤ a' * b'` to the exact
natural-number form `a * b ≤ a' * b' * 2 ^ d`. -/
theorem nat_density_of_real_inv_two_pow {a b a' b' d : Nat}
    (h : ((2 : ℝ) ^ d)⁻¹ * ((a : ℝ) * (b : ℝ)) ≤ (a' : ℝ) * (b' : ℝ)) :
    a * b ≤ a' * b' * 2 ^ d := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hmul : (a : ℝ) * (b : ℝ) ≤ (a' : ℝ) * (b' : ℝ) * (2 : ℝ) ^ d := by
    have := mul_le_mul_of_nonneg_right h hpos.le
    have hcancel : ((2 : ℝ) ^ d)⁻¹ * ((a : ℝ) * (b : ℝ)) * (2 : ℝ) ^ d = (a : ℝ) * (b : ℝ) := by
      field_simp [hpos.ne']
    rwa [hcancel] at this
  exact_mod_cast hmul

/-- Converting the natural-number density inequality `a * b ≤ a' * b' * 2 ^ d` to real density
`((2 : ℝ) ^ d)⁻¹ * (a * b) ≤ a' * b'`. -/
theorem real_inv_two_pow_of_nat_density {a b a' b' d : Nat}
    (h : a * b ≤ a' * b' * 2 ^ d) :
    ((2 : ℝ) ^ d)⁻¹ * ((a : ℝ) * (b : ℝ)) ≤ (a' : ℝ) * (b' : ℝ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hR : (a : ℝ) * (b : ℝ) ≤ (a' : ℝ) * (b' : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hpos.le)
  have hcancel : ((2 : ℝ) ^ d)⁻¹ * ((a' : ℝ) * (b' : ℝ) * (2 : ℝ) ^ d) = (a' : ℝ) * (b' : ℝ) := by
    field_simp [hpos.ne']
  rwa [hcancel] at this

private theorem list_sum_rect_card_ge {X Y : Type} [Fintype X] [Fintype Y]
    (rs : List (MonoRect X Y Bool))
    (hcov : ∀ x : X, ∀ y : Y, ∃ r ∈ rs, r.mem x y = true) :
    Fintype.card X * Fintype.card Y ≤
      (rs.map fun r => (Finset.univ.filter fun x : X => r.A x = true).card *
        (Finset.univ.filter fun y : Y => r.B y = true).card).sum := by
  classical
  let rectSet : MonoRect X Y Bool → Finset (X × Y) := fun r =>
    (Finset.univ.filter fun x : X => r.A x = true) ×ˢ
      (Finset.univ.filter fun y : Y => r.B y = true)
  have hcard_rect : ∀ r : MonoRect X Y Bool, (rectSet r).card =
      (Finset.univ.filter fun x : X => r.A x = true).card *
        (Finset.univ.filter fun y : Y => r.B y = true).card := fun r =>
    Finset.card_product _ _
  have hunion : ∀ (l : List (MonoRect X Y Bool)) (S : Finset (X × Y)),
      (∀ p ∈ S, ∃ r ∈ l, p ∈ rectSet r) →
      S.card ≤ (l.map fun r => (rectSet r).card).sum := by
    intro l
    induction l with
    | nil =>
        intro S hS
        have hSe : S = ∅ := by
          ext p
          simp only [Finset.notMem_empty, iff_false]
          intro hp
          obtain ⟨_, hr, _⟩ := hS p hp
          cases hr
        simp [hSe]
    | cons r ls ih =>
        intro S hS
        let S₁ := S ∩ rectSet r
        let S₂ := S \ rectSet r
        have hSsplit : S.card = S₁.card + S₂.card := by
          dsimp only [S₁, S₂]
          rw [Nat.add_comm]
          exact (Finset.card_sdiff_add_card_inter S (rectSet r)).symm
        have hS₁le : S₁.card ≤ (rectSet r).card := Finset.card_le_card Finset.inter_subset_right
        have hS₂cov : ∀ p ∈ S₂, ∃ r' ∈ ls, p ∈ rectSet r' := by
          intro p hp
          obtain ⟨hpS, hpnot⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨r', hr', hpr'⟩ := hS p hpS
          rcases List.mem_cons.mp hr' with rfl | hmem
          · exact absurd hpr' hpnot
          · exact ⟨r', hmem, hpr'⟩
        have hS₂le := ih S₂ hS₂cov
        simp only [List.map_cons, List.sum_cons]
        omega
  have hcov_univ : ∀ p ∈ (Finset.univ : Finset (X × Y)), ∃ r ∈ rs, p ∈ rectSet r := by
    intro ⟨x, y⟩ _
    obtain ⟨r, hr, hmem⟩ := hcov x y
    have hAB := Bool.and_eq_true_iff.mp hmem
    refine ⟨r, hr, Finset.mem_product.mpr ⟨?_, ?_⟩⟩ <;> simp [hAB]
  have htot := hunion rs Finset.univ hcov_univ
  have hcard_univ : (Finset.univ : Finset (X × Y)).card = Fintype.card X * Fintype.card Y := by
    rw [Finset.card_univ, Fintype.card_prod]
  rw [hcard_univ] at htot
  simpa only [hcard_rect] using htot

private theorem exists_mem_le_mul_length_of_sum_ge {α : Type*} (l : List α) (f : α → Nat)
    (T : Nat) (hT : T ≤ (l.map f).sum) (hne : l ≠ []) :
    ∃ a ∈ l, T ≤ f a * l.length := by
  induction l generalizing T with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil =>
          refine ⟨x, List.mem_cons_self, ?_⟩
          simpa using hT
      | cons y ys =>
          set t := y :: ys
          have ht_ne : t ≠ [] := List.cons_ne_nil y ys
          obtain ⟨m, hm_mem, hm_ge⟩ := ih (t.map f).sum (Nat.le_refl _) ht_ne
          have hT' : T ≤ f x + (t.map f).sum := by simpa [t] using hT
          by_cases hcmp : f x ≤ f m
          · refine ⟨m, List.mem_cons_of_mem x hm_mem, ?_⟩
            have hstep : T ≤ f m + f m * t.length :=
              hT'.trans (Nat.add_le_add hcmp hm_ge)
            have hmul : f m + f m * t.length = f m * (t.length + 1) := by ring
            rw [List.length_cons]
            exact hstep.trans_eq hmul
          · refine ⟨x, List.mem_cons_self, ?_⟩
            have hlt : f m ≤ f x := Nat.le_of_not_ge hcmp
            have hsum_le : (t.map f).sum ≤ f x * t.length :=
              hm_ge.trans (Nat.mul_le_mul_right _ hlt)
            have hstep : T ≤ f x + f x * t.length :=
              hT'.trans (Nat.add_le_add_left hsum_le (f x))
            have hmul : f x + f x * t.length = f x * (t.length + 1) := by ring
            rw [List.length_cons]
            exact hstep.trans_eq hmul

/-- **Exact Converse (`hasLargeMonoRect_of_detComm` — Natural-Number Form):**
Every nonempty Boolean matrix `M : X → Y → Bool` with deterministic communication complexity at
most `c` contains a nonempty monochromatic rectangle `A × B` satisfying
`|X| * |Y| ≤ |A| * |B| * 2 ^ c`. -/
theorem hasLargeMonoRect_nat_of_detComm {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {M : X → Y → Bool} {c : Nat} (hcc : HasCCCost M c) :
    ∃ (A : Finset X) (B : Finset Y) (v : Bool),
      A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, ∀ y ∈ B, M x y = v) ∧
      Fintype.card X * Fintype.card Y ≤ A.card * B.card * 2 ^ c := by
  classical
  obtain ⟨π, hcost, hcomp⟩ := hcc
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hcomp
  have hPsize : P.parts.length ≤ 2 ^ c := hP.trans (Nat.pow_le_pow_right (by decide) hcost)
  have hposXY : 0 < Fintype.card X * Fintype.card Y :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hne : P.parts ≠ [] := by
    intro hemp
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    obtain ⟨_, hr, _⟩ := P.covers x₀ y₀
    rw [hemp] at hr
    cases hr
  have hsum := list_sum_rect_card_ge P.parts P.covers
  obtain ⟨r, hr_mem, hr_ge⟩ := exists_mem_le_mul_length_of_sum_ge P.parts
    (fun r => (Finset.univ.filter fun x : X => r.A x = true).card *
      (Finset.univ.filter fun y : Y => r.B y = true).card)
    (Fintype.card X * Fintype.card Y) hsum hne
  let A : Finset X := Finset.univ.filter fun x : X => r.A x = true
  let B : Finset Y := Finset.univ.filter fun y : Y => r.B y = true
  have hbound : Fintype.card X * Fintype.card Y ≤ A.card * B.card * 2 ^ c :=
    hr_ge.trans (Nat.mul_le_mul_left _ hPsize)
  have hABpos : 0 < A.card * B.card := by
    by_contra h0
    have hzero : A.card * B.card = 0 := by omega
    rw [hzero, zero_mul] at hbound
    omega
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hABpos)
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hABpos)
  refine ⟨A, B, r.val, hAne, hBne, fun x hx y hy => ?_, hbound⟩
  have hx' : r.A x = true := (Finset.mem_filter.mp hx).2
  have hy' : r.B y = true := (Finset.mem_filter.mp hy).2
  exact P.monochromatic r hr_mem x y (by simp [MonoRect.mem, hx', hy'])

/-- **Exact Converse (`hasLargeMonoRect_of_detComm` — Real Density Form):**
Every nonempty Boolean matrix `M : X → Y → Bool` with `HasCCCost M c` contains a monochromatic
rectangle of density at least `((2 : ℝ) ^ c)⁻¹` (`2 ^ (-(c : ℤ))`). -/
theorem hasLargeMonoRect_of_detComm {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {M : X → Y → Bool} {c : Nat} (hcc : HasCCCost M c) :
    HasLargeMonoRect M (((2 : ℝ) ^ c)⁻¹) := by
  obtain ⟨A, B, v, hAne, hBne, hmono, hdens⟩ := hasLargeMonoRect_nat_of_detComm hcc
  exact ⟨A, B, v, hAne, hBne, hmono, real_inv_two_pow_of_nat_density hdens⟩

/-! ## Section 3: Nisan–Wigderson Main Theorem 1 & Log-Rank Equivalence -/

/-- **Nisan–Wigderson (1995) Rank-Halving Protocol Theorem (`nw95_rank_halving_protocol`):**
If `f : Nat → Nat` is monotone and every nonempty rank-`≥ 2` submatrix `A × B` of `M` contains a
monochromatic rectangle of real density at least `((2 : ℝ) ^ f (subMatRank M A B))⁻¹`, then `M`
has a deterministic communication protocol of cost at most
`2 * Nat.clog 2 r * (f r + Nat.clog 2 (2 * r + 2)) + 2`, where `r = matRank M`. -/
theorem nw95_rank_halving_protocol {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (f : Nat → Nat) (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subMatRank M A B → HasLargeMonoSubRect M A B (((2 : ℝ) ^ f (subMatRank M A B))⁻¹)) :
    HasCCCost M (2 * Nat.clog 2 (matRank M) *
      (f (matRank M) + Nat.clog 2 (2 * matRank M + 2)) + 2) := by
  refine nisan_wigderson_protocol_of_rect_density M f hf_mono ?_
  intro A B hAne hBne hrk
  obtain ⟨A', B', v, hA'sub, hB'sub, hA'ne, hB'ne, hmono, hdens⟩ := hRect A B hAne hBne hrk
  exact ⟨A', B', v, hA'sub, hB'sub, hA'ne, hB'ne, hmono, nat_density_of_real_inv_two_pow hdens⟩

/-- Elementary ceiling-logarithm bound `Nat.clog 2 (2 * r + 2) ≤ Nat.clog 2 r + 2` for `r ≥ 1`
(and `≤ Nat.clog 2 r + 3` for all `r : Nat`). -/
theorem clog2_two_mul_add_two_le_clog2_add_three (r : Nat) :
    Nat.clog 2 (2 * r + 2) ≤ Nat.clog 2 r + 3 := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  have hr : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by decide) r
  have hpos : 1 ≤ 2 ^ Nat.clog 2 r := Nat.one_le_pow _ _ (by decide)
  rw [show Nat.clog 2 r + 3 = Nat.clog 2 r + 2 + 1 by omega, pow_succ, pow_succ, pow_succ]
  omega

/-- **Simplified Explicit Form of Nisan–Wigderson Rank-Halving (`nw95_rank_halving_protocol_simple`):**
Under the hypotheses of `nw95_rank_halving_protocol`, if `Nat.clog 2 (matRank M) ≤ f (matRank M)`,
then `M` has a deterministic protocol of cost at most
`8 * (f (matRank M) + 1) * (Nat.clog 2 (matRank M) + 1)`. -/
theorem nw95_rank_halving_protocol_simple {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (f : Nat → Nat) (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subMatRank M A B → HasLargeMonoSubRect M A B (((2 : ℝ) ^ f (subMatRank M A B))⁻¹))
    (hge : Nat.clog 2 (matRank M) ≤ f (matRank M)) :
    HasCCCost M (8 * (f (matRank M) + 1) * (Nat.clog 2 (matRank M) + 1)) := by
  obtain ⟨π, hcost, hcomp⟩ := nw95_rank_halving_protocol M f hf_mono hRect
  refine ⟨π, hcost.trans ?_, hcomp⟩
  have hclog := clog2_two_mul_add_two_le_clog2_add_three (matRank M)
  set L := Nat.clog 2 (matRank M)
  set F := f (matRank M)
  have h1 : F + Nat.clog 2 (2 * matRank M + 2) ≤ 2 * F + 3 := by omega
  have h2 : 2 * L * (F + Nat.clog 2 (2 * matRank M + 2)) ≤ 2 * L * (2 * F + 3) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

/-- **The Log-Rank Conjecture (`LogRankConjecture`):**
There exist constants `C, k : Nat` such that every finite Boolean communication matrix `M` has a
deterministic communication protocol of cost at most `C * (Nat.clog 2 (matRank M) + 1) ^ k + C`. -/
def LogRankConjecture : Prop :=
  ∃ C k : Nat, ∀ (X Y : Type) [Fintype X] [Fintype Y] (M : X → Y → Bool),
    HasCCCost M (C * (Nat.clog 2 (matRank M) + 1) ^ k + C)

/-- **The Polylogarithmic Monochromatic Rectangle Conjecture (`PolyLogMonoRectConjecture`):**
There exist constants `C, k : Nat` such that every nonempty finite Boolean communication matrix `M`
contains a monochromatic rectangle of density at least
`((2 : ℝ) ^ (C * (Nat.clog 2 (matRank M) + 1) ^ k + C))⁻¹`. -/
def PolyLogMonoRectConjecture : Prop :=
  ∃ C k : Nat, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (M : X → Y → Bool),
    HasLargeMonoRect M (((2 : ℝ) ^ (C * (Nat.clog 2 (matRank M) + 1) ^ k + C))⁻¹)

/-- **Nisan–Wigderson (1995) Main Theorem 1 (`nw95_log_rank_iff_large_mono_rect`):**
The Log-Rank Conjecture holds if and only if every nonempty finite Boolean matrix of real rank `r`
contains a monochromatic rectangle of density at least `2 ^ (-poly(log₂ r))`. -/
theorem nw95_log_rank_iff_large_mono_rect :
    LogRankConjecture ↔ PolyLogMonoRectConjecture := by
  constructor
  · rintro ⟨C, k, hLR⟩
    refine ⟨C, k, fun X Y _ _ _ _ M => ?_⟩
    exact hasLargeMonoRect_of_detComm (hLR X Y M)
  · rintro ⟨C, k, hRect⟩
    refine ⟨4 * C + 8, k + 2, fun X Y _ _ M => ?_⟩
    classical
    let φ : Nat → Nat := fun r => C * (Nat.clog 2 r + 1) ^ k + C
    have hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b := by
      intro a b hab
      dsimp only [φ]
      have hclog : Nat.clog 2 a ≤ Nat.clog 2 b := Nat.clog_mono_right 2 hab
      have hpow : (Nat.clog 2 a + 1) ^ k ≤ (Nat.clog 2 b + 1) ^ k :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hclog 1) k
      exact Nat.add_le_add_right (Nat.mul_le_mul_left C hpow) C
    have hsubRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
        2 ≤ subMatRank M A B →
        HasLargeMonoSubRect M A B (((2 : ℝ) ^ φ (subMatRank M A B))⁻¹) := by
      intro A B hAne hBne _
      have : Nonempty {x : X // x ∈ A} := hAne.to_subtype
      have : Nonempty {y : Y // y ∈ B} := hBne.to_subtype
      have hR := hRect {x : X // x ∈ A} {y : Y // y ∈ B} (restrictMatrix M A B)
      rw [matRank_restrictMatrix_eq_subMatRank] at hR
      exact (hasLargeMonoRect_restrictMatrix_iff M A B _).mp hR
    obtain ⟨π, hcost, hcomp⟩ := nw95_rank_halving_protocol M φ hφ_mono hsubRect
    refine ⟨π, hcost.trans ?_, hcomp⟩
    set L := Nat.clog 2 (matRank M) + 1
    have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hclog_le : Nat.clog 2 (2 * matRank M + 2) ≤ 3 * L := by
      have h3 := clog2_two_mul_add_two_le_clog2_add_three (matRank M)
      omega
    have hLpow1 : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ hL1
    have hLpowL : L ≤ L ^ (k + 1) := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (k + 1) := Nat.pow_le_pow_right hL1 (Nat.succ_le_succ (Nat.zero_le k))
    have hLpowk : L ^ k ≤ L ^ (k + 1) :=
      Nat.pow_le_pow_right hL1 (Nat.le_succ k)
    have hinner : φ (matRank M) + Nat.clog 2 (2 * matRank M + 2) ≤ (2 * C + 3) * L ^ (k + 1) := by
      dsimp only [φ]
      calc C * L ^ k + C + Nat.clog 2 (2 * matRank M + 2)
          ≤ C * L ^ (k + 1) + C * L ^ (k + 1) + 3 * L ^ (k + 1) := by
            have h1 : C * L ^ k ≤ C * L ^ (k + 1) := Nat.mul_le_mul_left C hLpowk
            have h2 : C ≤ C * L ^ (k + 1) := Nat.le_mul_of_pos_right C hLpow1
            have h3 : Nat.clog 2 (2 * matRank M + 2) ≤ 3 * L ^ (k + 1) :=
              hclog_le.trans (Nat.mul_le_mul_left 3 hLpowL)
            omega
        _ = (2 * C + 3) * L ^ (k + 1) := by ring
    have hmul : 2 * Nat.clog 2 (matRank M) * (φ (matRank M) + Nat.clog 2 (2 * matRank M + 2)) ≤
        (4 * C + 6) * L ^ (k + 2) := by
      calc 2 * Nat.clog 2 (matRank M) * (φ (matRank M) + Nat.clog 2 (2 * matRank M + 2))
          ≤ 2 * L * ((2 * C + 3) * L ^ (k + 1)) := by
            refine Nat.mul_le_mul ?_ hinner
            omega
        _ = (4 * C + 6) * (L ^ (k + 1) * L) := by ring
        _ = (4 * C + 6) * L ^ (k + 2) := by rw [← pow_succ]
    have hLpow2 : 1 ≤ L ^ (k + 2) := Nat.one_le_pow _ _ hL1
    have hle_final : (4 * C + 6) * L ^ (k + 2) + 2 ≤ (4 * C + 8) * L ^ (k + 2) + (4 * C + 8) := by
      have : (4 * C + 6) * L ^ (k + 2) + 2 * 1 ≤ (4 * C + 6) * L ^ (k + 2) + 2 * L ^ (k + 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLpow2) _
      have hring : (4 * C + 6) * L ^ (k + 2) + 2 * L ^ (k + 2) = (4 * C + 8) * L ^ (k + 2) := by
        ring
      omega
    exact (Nat.add_le_add_right hmul 2).trans hle_final

end PNP.NW95RankHalvingProtocolCore
