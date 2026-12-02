/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConstDepthMultilinearCircuitCore
import PNP.RazPermanentDeterminantMultilinearLB
import Mathlib.Data.Nat.Log

/-!
# Raz–Yehudayoff Constant-Depth Product Decomposition & Partial-Derivative Rank Upper Bound

This module formalizes the core structural and probabilistic-counting engine behind Ran Raz and
Amir Yehudayoff's exponential lower bounds for constant-depth syntactically multilinear arithmetic
circuits (*Comput. Complex.* **18**(2):171–207, 2009, `doi:10.1007/s00037-009-0270-8`; conf.
*CCC* 2008, `doi:10.1109/ccc.2008.8`).

## Contents

1. **Pure-Integer Exponential Moment Bound for Disjoint Blocks (`Section 1`):**
   - Defines `exactBalancedSubsets B` (`|A| = |B \ A|`) and proves via a single-element toggle
     involution that at most half of all subsets of any non-empty block `B` are exactly balanced:
     `2 * (exactBalancedSubsets B).card ≤ 2 ^ B.card`.
   - Proves the multiplicative `5`-moment inequality over pairwise disjoint non-empty blocks
     (`sum_five_pow_exactBalanced_le`):
     `∑ Y ∈ U.powerset, 5 ^ (#balanced blocks) ≤ 3 ^ Bs.length * 2 ^ U.card`.
   - Using `2 * 3 ^ 5 = 486 ≤ 625 = 5 ^ 4`, deduces the exponential tail bound
     (`card_few_unbalanced_le`): for any `5 * t` pairwise disjoint non-empty blocks in `Fin n`,
     at most a `2 ^ (-t)` fraction of subsets `Y ⊆ Fin n` have fewer than `t` unbalanced blocks.
   - Connects unbalanced-block count directly to partial-derivative matrix rank deficiency
     (`blockProd_rank_le_of_unbalanced_count`): at least `t` unbalanced blocks imply
     `(partMatrix Y Z P.eval).rank ≤ 2 ^ (m - t / 2)`.
2. **Product-Depth Distribution & Iterative Raz–Yehudayoff Decomposition (`Section 2`):**
   - Formalizes Cartesian-product distribution `distributeProdList` of low-fan-in product gates
     over their `Σ`-children, preserving syntactic multilinearity and internal `Σ` fan-in bound `B`.
   - Proves the one-step decomposition `ry_decomp_step` splitting `SumMLTree R n (d + 1)` into a
     high-fan-in bag of `BlockProd`s (each having `≥ k` non-empty disjoint blocks) plus a residual
     `SumMLTree R n d` of top fan-in `≤ M * B ^ k` and unchanged internal `Σ` fan-in `≤ B`.
   - Iterates `d` times along the exact geometric schedule `ryX L A t = (10 * L + 1) ^ t * (L + A)`
     (`RYProductDecomp`, `ry_multi_step_decomp`), decomposing any product-depth-`(d + 1)` formula
     tree into `d + 1` high-fan-in bags plus a low-fan-in depth-3 `ΣΠΣ` residual.
3. **Master Constant-Depth Rank Upper Bound (`Section 3`):**
   - Applies a union bound over all `d + 1` bags together with `central_choose_lower` to prove
     `ry_exists_low_rank_balanced_partition` and `ry_constDepth_multilin_rank_ub`: for any
     `MultilinAC0Circuit R (2 * m)` of product depth `≤ d + 1` and size `s` satisfying
     `11 * (10 * L + 1) ^ d * (L + A) + δ + 1 ≤ m` (where `L = Nat.log 2 (s + 2) + 1` and
     `A = Nat.log 2 (2 * m + 1) + Nat.log 2 (d + 2) + 4`), there exists a balanced bipartition
     `(Y, Z)` of `Fin (2 * m)` under which `(partMatrix Y Z (MvPolynomial.map ψ C.eval)).rank ≤ 2 ^ (m - δ)`
     simultaneously for every field `F` and every ring homomorphism `ψ : R →+* F`.
-/

namespace PNP.RazYehudayoffProductDecompositionCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.RazPermanentDeterminantMultilinearLB
open PNP.ConstDepthMultilinearCircuitCore

/-! ## Section 1: Pure-Integer Exponential Moment Bound for Disjoint Blocks -/

/-- Collection of subsets `A ⊆ B` that are exactly balanced (`A.card = (B \ A).card`). -/
def exactBalancedSubsets {n : Nat} (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  B.powerset.filter fun A => A.card = (B \ A).card

/-- Single-block anti-concentration via element-flip involution: for every non-empty block `B`,
at most half of all subsets of `B` are exactly balanced:
`2 * (exactBalancedSubsets B).card ≤ 2 ^ B.card`. -/
theorem two_mul_card_exactBalancedSubsets_le {n : Nat} {B : Finset (Fin n)} (hB : B.Nonempty) :
    2 * (exactBalancedSubsets B).card ≤ 2 ^ B.card := by
  classical
  obtain ⟨x, hxB⟩ := hB
  let flip : Finset (Fin n) → Finset (Fin n) :=
    fun A => if x ∈ A then A.erase x else insert x A
  have hflip_invol : ∀ A, flip (flip A) = A := by
    intro A
    dsimp only [flip]
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
      exact Finset.insert_erase hx
    · simp only [hx, ↓reduceIte, Finset.mem_insert, true_or]
      exact Finset.erase_insert hx
  have hflip_inj : Function.Injective flip :=
    Function.LeftInverse.injective hflip_invol
  let S := exactBalancedSubsets B
  let T := S.image flip
  have hS_sub : S ⊆ B.powerset := Finset.filter_subset _ _
  have hT_sub : T ⊆ B.powerset := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    have hAB : A ⊆ B := Finset.mem_powerset.mp (hS_sub hA)
    refine Finset.mem_powerset.mpr ?_
    dsimp only [flip]
    split_ifs
    · exact (Finset.erase_subset x A).trans hAB
    · exact Finset.insert_subset hxB hAB
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro A' hA'S hA'T
    obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp hA'T
    have hA_mem := Finset.mem_filter.mp hAS
    have hA'_mem := Finset.mem_filter.mp hA'S
    have hAB : A ⊆ B := Finset.mem_powerset.mp hA_mem.1
    have hA'B : flip A ⊆ B := Finset.mem_powerset.mp hA'_mem.1
    have hsumA : A.card + (B \ A).card = B.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
      have := Finset.card_le_card hAB; omega
    have hsumA' : (flip A).card + (B \ flip A).card = B.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA'B]
      have := Finset.card_le_card hA'B; omega
    have hcard_diff : (flip A).card ≠ A.card := by
      dsimp only [flip]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte, Finset.card_erase_of_mem hx]
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      · simp only [hx, ↓reduceIte, Finset.card_insert_of_notMem hx]
        omega
    have hbalA : A.card = (B \ A).card := hA_mem.2
    have hbalA' : (flip A).card = (B \ flip A).card := hA'_mem.2
    omega
  have hcardT : T.card = S.card := Finset.card_image_of_injective S hflip_inj
  have hunion : (S ∪ T).card ≤ B.powerset.card :=
    Finset.card_le_card (Finset.union_subset hS_sub hT_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcardT, Finset.card_powerset] at hunion
  dsimp only [S] at hunion
  omega

/-- Number of blocks in `Bs` on which subset `Y` is exactly balanced. -/
def countExactBalanced {n : Nat} (Bs : List (Finset (Fin n))) (Y : Finset (Fin n)) : Nat :=
  (Bs.filter fun B => decide (Y ∩ B ∈ exactBalancedSubsets B)).length

/-- **Multiplicative `5`-Moment Inequality (`sum_five_pow_exactBalanced_le`):**
For any ambient set `U` and pairwise disjoint list `Bs` of non-empty subsets of `U`,
`∑ Y ∈ U.powerset, 5 ^ countExactBalanced Bs Y ≤ 3 ^ Bs.length * 2 ^ U.card`. -/
theorem sum_five_pow_exactBalanced_le {n : Nat} :
    ∀ (Bs : List (Finset (Fin n))) (U : Finset (Fin n)),
      Bs.Pairwise Disjoint →
      (∀ B ∈ Bs, B ⊆ U) →
      (∀ B ∈ Bs, B.Nonempty) →
      ∑ Y ∈ U.powerset, 5 ^ countExactBalanced Bs Y ≤ 3 ^ Bs.length * 2 ^ U.card
  | [], U, _, _, _ => by
      simp [countExactBalanced, Finset.card_powerset]
  | B :: tl, U, hpd, hsubU, hne => by
      classical
      obtain ⟨hB_disj, htl_pd⟩ := List.pairwise_cons.mp hpd
      have hBU : B ⊆ U := hsubU B List.mem_cons_self
      have hBne : B.Nonempty := hne B List.mem_cons_self
      have htl_sub : ∀ B' ∈ tl, B' ⊆ U \ B := fun B' hB' x hx =>
        Finset.mem_sdiff.mpr ⟨hsubU B' (List.mem_cons_of_mem B hB') hx,
          Finset.disjoint_right.mp (hB_disj B' hB') hx⟩
      have htl_ne : ∀ B' ∈ tl, B'.Nonempty :=
        fun B' hB' => hne B' (List.mem_cons_of_mem B hB')
      let S_B := B.powerset
      let S_U := (U \ B).powerset
      have hbij : ∑ Y ∈ U.powerset, 5 ^ countExactBalanced (B :: tl) Y =
          ∑ p ∈ S_B ×ˢ S_U,
            (if p.1 ∈ exactBalancedSubsets B then 5 else 1) * 5 ^ countExactBalanced tl p.2 := by
        refine (Finset.sum_bij (fun (p : Finset (Fin n) × Finset (Fin n)) _ => p.1 ∪ p.2)
          (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hEq => ?_) (fun Y hY => ?_) (fun p hp => ?_)).symm
        · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          exact Finset.mem_powerset.mpr
            (Finset.union_subset ((Finset.mem_powerset.mp h1).trans hBU)
              ((Finset.mem_powerset.mp h2).trans Finset.sdiff_subset))
        · obtain ⟨h1₁, h2₁⟩ := Finset.mem_product.mp hp₁
          obtain ⟨h1₂, h2₂⟩ := Finset.mem_product.mp hp₂
          have hp1₁ : p₁.1 ⊆ B := Finset.mem_powerset.mp h1₁
          have hp2₁ : p₁.2 ⊆ U \ B := Finset.mem_powerset.mp h2₁
          have hp1₂ : p₂.1 ⊆ B := Finset.mem_powerset.mp h1₂
          have hp2₂ : p₂.2 ⊆ U \ B := Finset.mem_powerset.mp h2₂
          refine Prod.ext ?_ ?_
          · ext x
            have hx := Finset.ext_iff.mp hEq x
            simp only [Finset.mem_union] at hx
            constructor
            · intro h
              exact (hx.mp (Or.inl h)).resolve_right
                (fun h2 => (Finset.mem_sdiff.mp (hp2₂ h2)).2 (hp1₁ h))
            · intro h
              exact (hx.mpr (Or.inl h)).resolve_right
                (fun h2 => (Finset.mem_sdiff.mp (hp2₁ h2)).2 (hp1₂ h))
          · ext x
            have hx := Finset.ext_iff.mp hEq x
            simp only [Finset.mem_union] at hx
            constructor
            · intro h
              exact (hx.mp (Or.inr h)).resolve_left
                (fun h1 => (Finset.mem_sdiff.mp (hp2₁ h)).2 (hp1₂ h1))
            · intro h
              exact (hx.mpr (Or.inr h)).resolve_left
                (fun h1 => (Finset.mem_sdiff.mp (hp2₂ h)).2 (hp1₁ h1))
        · refine ⟨(Y ∩ B, Y \ B), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hY)
              (Finset.Subset.refl _))⟩, ?_⟩
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hxB : x ∈ B <;> tauto
        · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          have hp1 : p.1 ⊆ B := Finset.mem_powerset.mp h1
          have hp2 : p.2 ⊆ U \ B := Finset.mem_powerset.mp h2
          have hinterB : (p.1 ∪ p.2) ∩ B = p.1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hxB⟩ => h.resolve_right (fun h2' => (Finset.mem_sdiff.mp (hp2 h2')).2 hxB),
              fun h1' => ⟨Or.inl h1', hp1 h1'⟩⟩
          have htl_eq : countExactBalanced tl (p.1 ∪ p.2) = countExactBalanced tl p.2 := by
            unfold countExactBalanced
            congr 1
            refine List.filter_congr fun B' hB' => ?_
            have hdisjBB' : Disjoint B B' := hB_disj B' hB'
            have hinter : (p.1 ∪ p.2) ∩ B' = p.2 ∩ B' := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hxB'⟩ =>
                  ⟨h.resolve_left (fun h1' => Finset.disjoint_left.mp hdisjBB' (hp1 h1') hxB'), hxB'⟩,
                fun ⟨h2', hxB'⟩ => ⟨Or.inr h2', hxB'⟩⟩
            rw [hinter]
          unfold countExactBalanced
          simp only [List.filter_cons, hinterB]
          by_cases hbal : p.1 ∈ exactBalancedSubsets B
          · simp only [hbal, decide_true, ↓reduceIte, List.length_cons, Nat.pow_succ]
            change 5 * 5 ^ countExactBalanced tl p.2 = 5 ^ countExactBalanced tl (p.1 ∪ p.2) * 5
            rw [htl_eq, Nat.mul_comm]
          · simp only [hbal, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
            exact congrArg (5 ^ ·) htl_eq.symm
      rw [hbij, Finset.sum_product]
      dsimp only
      have hprod_sum : (∑ x ∈ S_B, ∑ y ∈ S_U,
            (if x ∈ exactBalancedSubsets B then 5 else 1) * 5 ^ countExactBalanced tl y) =
          (∑ x ∈ S_B, if x ∈ exactBalancedSubsets B then 5 else 1) *
          (∑ y ∈ S_U, 5 ^ countExactBalanced tl y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
      rw [hprod_sum]
      have hfirst : (∑ A ∈ S_B, if A ∈ exactBalancedSubsets B then 5 else 1) ≤ 3 * 2 ^ B.card := by
        have hsplit : (∑ A ∈ S_B, if A ∈ exactBalancedSubsets B then 5 else 1) =
            (∑ A ∈ S_B, (1 : Nat)) + ∑ A ∈ S_B, if A ∈ exactBalancedSubsets B then 4 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun A _ => by split_ifs <;> omega
        rw [hsplit]
        have hs1 : (∑ _A ∈ S_B, (1 : Nat)) = 2 ^ B.card := by
          simp [S_B, Finset.card_powerset]
        have hs2 : (∑ A ∈ S_B, if A ∈ exactBalancedSubsets B then 4 else 0) =
            4 * (exactBalancedSubsets B).card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            Nat.mul_comm]
          congr 1
          have hfeq : S_B.filter (fun A => A ∈ exactBalancedSubsets B) = exactBalancedSubsets B := by
            ext A
            simp only [Finset.mem_filter, S_B]
            exact ⟨fun h => h.2, fun h => ⟨Finset.filter_subset _ _ h, h⟩⟩
          rw [hfeq]
        have hhalf := two_mul_card_exactBalancedSubsets_le hBne
        rw [hs1, hs2]; omega
      have ih := sum_five_pow_exactBalanced_le tl (U \ B) htl_pd htl_sub htl_ne
      have hcardU : B.card + (U \ B).card = U.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBU]
        have := Finset.card_le_card hBU; omega
      calc (∑ A ∈ S_B, if A ∈ exactBalancedSubsets B then 5 else 1) *
            (∑ Y' ∈ S_U, 5 ^ countExactBalanced tl Y')
          ≤ (3 * 2 ^ B.card) * (3 ^ tl.length * 2 ^ (U \ B).card) := Nat.mul_le_mul hfirst ih
        _ = (3 * 3 ^ tl.length) * (2 ^ B.card * 2 ^ (U \ B).card) := by ring
        _ = 3 ^ (B :: tl).length * 2 ^ U.card := by
            rw [List.length_cons, Nat.pow_succ, Nat.mul_comm 3, ← Nat.pow_add, hcardU]

/-- Equivalence between positive unbalance on `B` and failing to lie in `exactBalancedSubsets B`
for complementary partitions `(Y, univ \ Y)`. -/
theorem one_le_blockUnbalance_iff_not_exactBalanced {n : Nat}
    (Y B : Finset (Fin n)) :
    1 ≤ blockUnbalance Y (Finset.univ \ Y) B ↔ Y ∩ B ∉ exactBalancedSubsets B := by
  have hinter : (Finset.univ \ Y) ∩ B = B \ (Y ∩ B) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  unfold blockUnbalance exactBalancedSubsets
  rw [hinter]
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.inter_subset_right, true_and]
  omega

/-- **Exponential Disjoint-Block Tail Bound (`card_few_unbalanced_le`):**
For any pairwise disjoint list `Bs` of length `5 * t` consisting of non-empty blocks in `Fin n`,
at most a `2 ^ (-t)` fraction of all subsets `Y ⊆ Fin n` have fewer than `t` unbalanced blocks:
`2 ^ t * (Finset.univ.filter (fewUnbalanced Bs t)).card ≤ 2 ^ n`. -/
theorem card_few_unbalanced_le {n t : Nat} (Bs : List (Finset (Fin n)))
    (hlen : Bs.length = 5 * t) (hpd : Bs.Pairwise Disjoint)
    (hne : ∀ B ∈ Bs, B.Nonempty) :
    2 ^ t * (Finset.univ.filter fun Y : Finset (Fin n) =>
      (Bs.filter fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length < t).card ≤
      2 ^ n := by
  classical
  let bad : Finset (Finset (Fin n)) := Finset.univ.filter fun Y =>
    (Bs.filter fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length < t
  have hsum_part : ∀ Y : Finset (Fin n),
      (Bs.filter fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length +
        countExactBalanced Bs Y = Bs.length := by
    intro Y
    unfold countExactBalanced
    have haux : ∀ l : List (Finset (Fin n)),
        (l.filter fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length +
          (l.filter fun B => decide (Y ∩ B ∈ exactBalancedSubsets B)).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons B tl ih =>
          simp only [List.filter_cons, List.length_cons]
          have hiff := one_le_blockUnbalance_iff_not_exactBalanced Y B
          by_cases h : Y ∩ B ∈ exactBalancedSubsets B
          · have h1 : ¬ (1 ≤ blockUnbalance Y (Finset.univ \ Y) B) := fun hle => hiff.mp hle h
            simp only [h, h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            omega
          · have h1 : 1 ≤ blockUnbalance Y (Finset.univ \ Y) B := hiff.mpr h
            simp only [h, h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            omega
    exact haux Bs
  have hge_bad : ∀ Y ∈ bad, 5 ^ (4 * t) ≤ 5 ^ countExactBalanced Bs Y := by
    intro Y hY
    have hlt := (Finset.mem_filter.mp hY).2
    have htot := hsum_part Y
    exact Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
  have hpow_cmp : 2 ^ t * 3 ^ (5 * t) ≤ 5 ^ (4 * t) := by
    have hbase : 2 * 3 ^ 5 ≤ 5 ^ 4 := by decide
    calc 2 ^ t * 3 ^ (5 * t)
        = 2 ^ t * (3 ^ 5) ^ t := by rw [← Nat.pow_mul]
      _ = (2 * 3 ^ 5) ^ t := (Nat.mul_pow 2 (3 ^ 5) t).symm
      _ ≤ (5 ^ 4) ^ t := Nat.pow_le_pow_left hbase t
      _ = 5 ^ (4 * t) := (Nat.pow_mul 5 4 t).symm
  have hmom := sum_five_pow_exactBalanced_le Bs (Finset.univ : Finset (Fin n)) hpd
    (fun _ _ => Finset.subset_univ _) hne
  have hpow_univ : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext Y; simp
  rw [hpow_univ, hlen, Finset.card_univ, Fintype.card_fin] at hmom
  have hmul : 3 ^ (5 * t) * (2 ^ t * bad.card) ≤ 3 ^ (5 * t) * 2 ^ n := by
    calc 3 ^ (5 * t) * (2 ^ t * bad.card)
        = (2 ^ t * 3 ^ (5 * t)) * bad.card := by ring
      _ ≤ 5 ^ (4 * t) * bad.card := Nat.mul_le_mul_right _ hpow_cmp
      _ = ∑ _Y ∈ bad, 5 ^ (4 * t) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ Y ∈ bad, 5 ^ countExactBalanced Bs Y := Finset.sum_le_sum hge_bad
      _ ≤ ∑ Y ∈ (Finset.univ : Finset (Finset (Fin n))), 5 ^ countExactBalanced Bs Y :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ 3 ^ (5 * t) * 2 ^ n := hmom
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 3))

/-- **Unbalanced-Blocks Rank Deficiency (`blockProd_rank_le_of_unbalanced_blocks`):**
Over any field `F` and any partition `(Y, Z)` of `Fin (2 * m)`, if a `BlockProd F (2 * m)` has
at least `t` blocks with `1 ≤ blockUnbalance Y Z b.1`, then
`(partMatrix Y Z P.eval).rank ≤ 2 ^ (m - t / 2)`. -/
theorem blockProd_rank_le_of_unbalanced_blocks {m t : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    (P : BlockProd F (2 * m))
    (hunbal : t ≤ (P.blocks.filter fun b => decide (1 ≤ blockUnbalance Y Z b.1)).length) :
    (partMatrix Y Z P.eval).rank ≤ 2 ^ (m - t / 2) := by
  have hbal := blockProd_min_add_unbalance_eq hdisj hcov P
  have hcov_le : P.covered.card ≤ 2 * m := (Finset.card_le_univ _).trans (by simp)
  have hsum_ge : t ≤ (P.blocks.map fun b => blockUnbalance Y Z b.1).sum := by
    have haux : ∀ (l : List (Finset (Fin (2 * m)) × MvPolynomial (Fin (2 * m)) F)),
        (l.filter fun b => decide (1 ≤ blockUnbalance Y Z b.1)).length ≤
          (l.map fun b => blockUnbalance Y Z b.1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons b tl ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h : 1 ≤ blockUnbalance Y Z b.1
          · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
          · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    exact hunbal.trans (haux P.blocks)
  have hexp : (P.blocks.map fun b => min (Y ∩ b.1).card (Z ∩ b.1).card).sum ≤ m - t / 2 := by
    omega
  exact (blockProd_rank_le_two_pow_sum_min Y Z P).trans
    (Nat.pow_le_pow_right (by omega) hexp)

/-! ## Section 2: Product-Depth Distribution & Iterative Raz–Yehudayoff Decomposition -/

/-- Cartesian-product distribution of a list of sum-factors `List (RawProdML R n d) × Finset (Fin n)`
into a flat list of merged `RawProdML R n d` product trees. -/
def distributeProdList {R : Type} [CommSemiring R] {n d : Nat} :
    List (List (RawProdML R n d) × Finset (Fin n)) → List (RawProdML R n d)
  | [] => [RawProdML.const 1 d]
  | p :: rest =>
      let tail := distributeProdList rest
      p.1.flatMap fun t => tail.map fun u => RawProdML.merge t u

private theorem length_flatMap_le_mul {α β : Type} (l : List α) (f : α → List β) (M : Nat)
    (hf : ∀ a ∈ l, (f a).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hf a List.mem_cons_self
      have h2 := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem map_eval_flatMap_merge {R : Type} [CommSemiring R] {n d : Nat}
    (ts us : List (RawProdML R n d)) :
    ((ts.flatMap fun t => us.map fun u => RawProdML.merge t u).map RawProdML.eval).sum =
      (ts.map RawProdML.eval).sum * (us.map RawProdML.eval).sum := by
  induction ts with
  | nil => simp
  | cons t tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ih]
      have hinner : ((us.map fun u => RawProdML.merge t u).map RawProdML.eval).sum =
          RawProdML.eval t * (us.map RawProdML.eval).sum := by
        clear ih
        induction us with
        | nil => simp
        | cons u us' ihu =>
            simp only [List.map_cons, List.sum_cons, RawProdML.eval_merge, ihu]
            ring
      rw [hinner]
      ring

private theorem mem_foldr_union_iff' {α β : Type} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      exact ⟨fun h => by rcases h with h1 | ⟨b, hb, hx⟩; exact ⟨a, Or.inl rfl, h1⟩; exact ⟨b, Or.inr hb, hx⟩,
        fun ⟨b, hb, hx⟩ => by rcases hb with rfl | hb'; exact Or.inl hx; exact Or.inr ⟨b, hb', hx⟩⟩

/-- Specification of `distributeProdList`: preserves polynomial sum identically, preserves
validity and internal `Σ` fan-in `≤ B`, and has length at most `B ^ factors.length`. -/
theorem distributeProdList_spec {R : Type} [CommSemiring R] {n d B : Nat} :
    ∀ (fs : List (List (RawProdML R n d) × Finset (Fin n))),
      (fs.map Prod.snd).Pairwise Disjoint →
      (∀ p ∈ fs, p.1.length ≤ B ∧
        ∀ t ∈ p.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ p.2 ∧ RawProdML.InternalSumFanInLe B t) →
      (distributeProdList fs).length ≤ B ^ fs.length ∧
      (∀ w ∈ distributeProdList fs,
        RawProdML.IsValid w ∧
        RawProdML.vars w ⊆ fs.foldr (fun p acc => p.2 ∪ acc) ∅ ∧
        RawProdML.InternalSumFanInLe B w) ∧
      ((distributeProdList fs).map RawProdML.eval).sum =
        (fs.map fun p => (p.1.map RawProdML.eval).sum).prod
  | [], _, _ => by
      refine ⟨by simp [distributeProdList], fun w hw => ?_, by simp [distributeProdList]⟩
      simp only [distributeProdList, List.mem_singleton] at hw
      subst hw
      exact ⟨RawProdML.isValid_const 1 d, by simp, RawProdML.internalSumFanInLe_const 1 d B⟩
  | p :: rest, hpd, hsup => by
      obtain ⟨hp_disj, hrest_pd⟩ := List.pairwise_cons.mp hpd
      have hp := hsup p List.mem_cons_self
      have hrest_sup : ∀ q ∈ rest, q.1.length ≤ B ∧
          ∀ t ∈ q.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ q.2 ∧
            RawProdML.InternalSumFanInLe B t :=
        fun q hq => hsup q (List.mem_cons_of_mem p hq)
      have ih := distributeProdList_spec rest hrest_pd hrest_sup
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [distributeProdList]
        have hlen := length_flatMap_le_mul p.1
          (fun t => (distributeProdList rest).map fun u => RawProdML.merge t u)
          (distributeProdList rest).length (fun _ _ => by simp)
        calc (p.1.flatMap fun t => (distributeProdList rest).map fun u => RawProdML.merge t u).length
            ≤ p.1.length * (distributeProdList rest).length := hlen
          _ ≤ B * B ^ rest.length := Nat.mul_le_mul hp.1 ih.1
          _ = B ^ (p :: rest).length := by rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      · intro w hw
        dsimp only [distributeProdList] at hw
        obtain ⟨t, ht, hwu⟩ := List.mem_flatMap.mp hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwu
        have ht_spec := hp.2 t ht
        have hu_spec := ih.2.1 u hu
        have hdisj_p_rest : Disjoint p.2 (rest.foldr (fun q acc => q.2 ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro x hxp hxrest
          obtain ⟨q, hq, hxq⟩ := (mem_foldr_union_iff' Prod.snd rest x).mp hxrest
          exact Finset.disjoint_left.mp (hp_disj q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)) hxp hxq
        have hdisj_tu : Disjoint (RawProdML.vars t) (RawProdML.vars u) :=
          hdisj_p_rest.mono ht_spec.2.1 hu_spec.2.1
        refine ⟨RawProdML.isValid_merge ht_spec.1 hu_spec.1 hdisj_tu, ?_,
          RawProdML.internalSumFanInLe_merge ht_spec.2.2 hu_spec.2.2⟩
        rw [RawProdML.vars_merge, List.foldr_cons]
        exact Finset.union_subset_union ht_spec.2.1 hu_spec.2.1
      · dsimp only [distributeProdList]
        rw [map_eval_flatMap_merge, ih.2.2, List.map_cons, List.prod_cons]

/-- **One-Step Product-Depth Reduction (`ry_decomp_step`):**
Given a `SumMLTree R n (d + 1)` with internal `Σ` fan-in `≤ B` (`1 ≤ B`) and any product fan-in
threshold `k`, splits `Φ` into:
1. a high-fan-in bag `H : List (R × BlockProd R n)` of length `≤ Φ.terms.length` whose every
   entry has at least `k` pairwise-disjoint non-empty variable blocks; and
2. a residual `Φ' : SumMLTree R n d` of product depth reduced by `1`, top fan-in
   `≤ Φ.terms.length * B ^ k`, and unchanged internal `Σ` fan-in `≤ B`,
with exact formal identity `Φ.eval = (H.map fun p => C p.1 * p.2.eval).sum + Φ'.eval`. -/
theorem ry_decomp_step {R : Type} [CommSemiring R] {n d B : Nat} (hB : 1 ≤ B)
    (Φ : SumMLTree R n (d + 1)) (hfan : Φ.InternalSumFanInLe B) (k : Nat) :
    ∃ (H : List (R × BlockProd R n)) (Φ' : SumMLTree R n d),
      H.length ≤ Φ.terms.length ∧
      (∀ p ∈ H, k ≤ p.2.blocks.length ∧ ∀ b ∈ p.2.blocks, b.1.Nonempty) ∧
      Φ'.terms.length ≤ Φ.terms.length * B ^ k ∧
      Φ'.InternalSumFanInLe B ∧
      Φ.eval = (H.map fun p => MvPolynomial.C p.1 * p.2.eval).sum + Φ'.eval := by
  have haux : ∀ (ts : List (RawProdML R n (d + 1))),
      (∀ t ∈ ts, RawProdML.IsValid t ∧ RawProdML.InternalSumFanInLe B t) →
      ∃ (H : List (R × BlockProd R n)) (low : List (RawProdML R n d)),
        H.length ≤ ts.length ∧
        (∀ p ∈ H, k ≤ p.2.blocks.length ∧ ∀ b ∈ p.2.blocks, b.1.Nonempty) ∧
        low.length ≤ ts.length * B ^ k ∧
        (∀ w ∈ low, RawProdML.IsValid w ∧ RawProdML.InternalSumFanInLe B w) ∧
        (ts.map RawProdML.eval).sum =
          (H.map fun p => MvPolynomial.C p.1 * p.2.eval).sum + (low.map RawProdML.eval).sum := by
    intro ts hts
    induction ts with
    | nil =>
        exact ⟨[], [], by simp, fun _ h => False.elim (List.not_mem_nil h), by simp,
          fun _ h => False.elim (List.not_mem_nil h), by simp⟩
    | cons t tl ih =>
        have ht := hts t List.mem_cons_self
        obtain ⟨Htl, lowtl, hHlen, hHspec, hlowlen, hlowspec, hevaltl⟩ :=
          ih fun u hu => hts u (List.mem_cons_of_mem t hu)
        let c : R := RawProdML.outerCoeff t
        let fs : List (List (RawProdML R n d) × Finset (Fin n)) := t.2
        by_cases hhigh : k ≤ fs.length
        · let bp := RawProdML.toBlockProd (d := d + 1) t ht.1
          have hbp := RawProdML.toBlockProd_spec (d := d + 1) t ht.1
          have htop_eq : RawProdML.topProdFanIn (d := d + 1) t = fs.length := rfl
          refine ⟨(c, bp) :: Htl, lowtl, by simp; omega, ?_, ?_, hlowspec, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨by rw [hbp.1, htop_eq]; exact hhigh, hbp.2⟩
            · exact hHspec p hp'
          · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
            omega
          · simp only [List.map_cons, List.sum_cons, hevaltl]
            have heq := RawProdML.eval_eq_outerCoeff_mul_toBlockProd (d := d + 1) t ht.1
            rw [heq]
            ring
        · have hlt : fs.length < k := Nat.lt_of_not_ge hhigh
          have hsup : ∀ p ∈ fs, p.1.length ≤ B ∧
              ∀ u ∈ p.1, RawProdML.IsValid u ∧ RawProdML.vars u ⊆ p.2 ∧
                RawProdML.InternalSumFanInLe B u := fun p hp =>
            ⟨(ht.2 p hp).1, fun u hu =>
              ⟨((ht.1.2 p hp).2 u hu).1, ((ht.1.2 p hp).2 u hu).2, (ht.2 p hp).2 u hu⟩⟩
          have hd := distributeProdList_spec fs ht.1.1 hsup
          let distScaled : List (RawProdML R n d) :=
            (distributeProdList fs).map (RawProdML.scale c)
          have hdist_len : distScaled.length ≤ B ^ k := by
            dsimp only [distScaled]
            rw [List.length_map]
            exact hd.1.trans (Nat.pow_le_pow_right hB (Nat.le_of_lt hlt))
          have hdist_eval : (distScaled.map RawProdML.eval).sum =
              RawProdML.eval (d := d + 1) t := by
            dsimp only [distScaled]
            rw [List.map_map]
            have hsc : ∀ (l : List (RawProdML R n d)),
                (l.map (RawProdML.eval ∘ RawProdML.scale c)).sum =
                  MvPolynomial.C c * (l.map RawProdML.eval).sum := by
              intro l
              induction l with
              | nil => simp
              | cons a ls ihs =>
                  simp only [List.map_cons, List.sum_cons, Function.comp_apply]
                  rw [RawProdML.eval_scale, ihs]
                  ring
            rw [hsc, hd.2.2]
            rfl
          refine ⟨Htl, distScaled ++ lowtl, by simp; omega, hHspec, ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
            omega
          · intro w hw
            rcases List.mem_append.mp hw with h1 | h2
            · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp h1
              have h0 := hd.2.1 w0 hw0
              exact ⟨RawProdML.isValid_scale c h0.1, RawProdML.internalSumFanInLe_scale c h0.2.2⟩
            · exact hlowspec w h2
          · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
              hdist_eval, hevaltl]
            ring
  obtain ⟨H, low, hHl, hHs, hll, hls, hev⟩ :=
    haux Φ.terms fun t ht => ⟨Φ.valid t ht, hfan t ht⟩
  exact ⟨H, ⟨low, fun w hw => (hls w hw).1⟩, hHl, hHs, hll, fun w hw => (hls w hw).2, hev⟩

/-- Exact geometric schedule `ryX L A t = (10 * L + 1) ^ t * (L + A)` governing the Raz–Yehudayoff
fan-in thresholds across product-depth reduction steps. -/
def ryX (L A : Nat) : Nat → Nat
  | 0 => L + A
  | t + 1 => (10 * L + 1) * ryX L A t

/-- Closed-form identity `ryX L A t = (10 * L + 1) ^ t * (L + A)`. -/
theorem ryX_eq (L A t : Nat) : ryX L A t = (10 * L + 1) ^ t * (L + A) := by
  induction t with
  | zero => simp [ryX]
  | succ t ih =>
      simp only [ryX, ih, Nat.pow_succ]
      ring

/-- Monotonicity of `ryX L A t` in the step index `t`. -/
theorem ryX_mono {L A t₁ t₂ : Nat} (h : t₁ ≤ t₂) : ryX L A t₁ ≤ ryX L A t₂ := by
  rw [ryX_eq, ryX_eq]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

/-- `A ≤ ryX L A t` for every step `t`. -/
theorem le_ryX_A (L A t : Nat) : A ≤ ryX L A t := by
  have h0 : A ≤ ryX L A 0 := by simp [ryX]
  exact h0.trans (ryX_mono (Nat.zero_le t))

/-- Log-fan-in schedule `ryL L A t = ryX L A t - A` tracking `log₂` of the top `Σ` fan-in after
`t` reduction steps. -/
def ryL (L A t : Nat) : Nat :=
  ryX L A t - A

/-- Exact identity `ryL L A t + A = ryX L A t`. -/
theorem ryL_add_A (L A t : Nat) : ryL L A t + A = ryX L A t := by
  unfold ryL
  have h := le_ryX_A L A t
  omega

/-- Initial value `ryL L A 0 = L`. -/
@[simp] theorem ryL_zero (L A : Nat) : ryL L A 0 = L := by
  simp [ryL, ryX]

/-- Exact recurrence `ryL L A (t + 1) = ryL L A t + 10 * ryX L A t * L`. -/
theorem ryL_succ (L A t : Nat) : ryL L A (t + 1) = ryL L A t + 10 * ryX L A t * L := by
  have h1 := ryL_add_A L A (t + 1)
  have h2 := ryL_add_A L A t
  have hrec : ryX L A (t + 1) = (10 * L + 1) * ryX L A t := rfl
  have hexp : (10 * L + 1) * ryX L A t = ryX L A t + 10 * ryX L A t * L := by ring
  omega

/-- **Iterative Raz–Yehudayoff Decomposition (`ry_multi_step_decomp`):**
Given any `Φ : SumMLTree R n d` with top fan-in `≤ 2 ^ ryL L A s` and internal `Σ` fan-in
`≤ 2 ^ L`, decomposes `Φ` into `d + 1` high-fan-in `BlockProd` bags `bags 0, …, bags d` (bag `j`
has length `≤ 2 ^ ryL L A (s + j)` and every entry has `≥ 10 * ryX L A (s + j)` non-empty
disjoint blocks) plus a base-level low-fan-in residual `lowBase` of length `≤ 2 ^ ryL L A (s + d)`
whose every `RawProdML R n 0` term has `< 10 * ryX L A (s + d)` linear factors. -/
theorem ry_multi_step_decomp {R : Type} [CommSemiring R] {n L A : Nat} :
    ∀ (d s : Nat) (Φ : SumMLTree R n d),
      Φ.terms.length ≤ 2 ^ ryL L A s →
      Φ.InternalSumFanInLe (2 ^ L) →
      ∃ (bags : Fin (d + 1) → List (R × BlockProd R n)) (lowBase : List (RawProdML R n 0)),
        (∀ j : Fin (d + 1), (bags j).length ≤ 2 ^ ryL L A (s + j.val) ∧
          ∀ p ∈ bags j, 10 * ryX L A (s + j.val) ≤ p.2.blocks.length ∧
            ∀ b ∈ p.2.blocks, b.1.Nonempty) ∧
        lowBase.length ≤ 2 ^ ryL L A (s + d) ∧
        (∀ u ∈ lowBase, RawProdML.IsValid u ∧ RawProdML.topProdFanIn u ≤ 10 * ryX L A (s + d)) ∧
        Φ.eval =
          (∑ j : Fin (d + 1), ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum) +
            (lowBase.map RawProdML.eval).sum
  | 0, s, Φ, htop, _ => by
      let k := 10 * ryX L A s
      have haux : ∀ (ts : List (RawProdML R n 0)),
          (∀ t ∈ ts, RawProdML.IsValid t) →
          ∃ (H : List (R × BlockProd R n)) (low : List (RawProdML R n 0)),
            H.length ≤ ts.length ∧
            (∀ p ∈ H, k ≤ p.2.blocks.length ∧ ∀ b ∈ p.2.blocks, b.1.Nonempty) ∧
            low.length ≤ ts.length ∧
            (∀ u ∈ low, RawProdML.IsValid u ∧ RawProdML.topProdFanIn u ≤ k) ∧
            (ts.map RawProdML.eval).sum =
              (H.map fun p => MvPolynomial.C p.1 * p.2.eval).sum + (low.map RawProdML.eval).sum := by
        intro ts hts
        induction ts with
        | nil =>
            exact ⟨[], [], by simp, fun _ h => False.elim (List.not_mem_nil h), by simp,
              fun _ h => False.elim (List.not_mem_nil h), by simp⟩
        | cons t tl ih =>
            have ht := hts t List.mem_cons_self
            obtain ⟨Htl, lowtl, hHl, hHs, hll, hls, hev⟩ :=
              ih fun u hu => hts u (List.mem_cons_of_mem t hu)
            by_cases hhigh : k ≤ RawProdML.topProdFanIn t
            · let bp := RawProdML.toBlockProd t ht
              have hbp := RawProdML.toBlockProd_spec t ht
              refine ⟨(RawProdML.outerCoeff t, bp) :: Htl, lowtl, by simp; omega, ?_,
                by simp; omega, hls, ?_⟩
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hbp.1.symm ▸ hhigh, hbp.2⟩
                · exact hHs p hp'
              · simp only [List.map_cons, List.sum_cons, hev]
                rw [RawProdML.eval_eq_outerCoeff_mul_toBlockProd t ht]
                ring
            · refine ⟨Htl, t :: lowtl, by simp; omega, hHs, by simp; omega, ?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact ⟨ht, by omega⟩
                · exact hls u hu'
              · simp only [List.map_cons, List.sum_cons, hev]
                ring
      obtain ⟨H, low, hHl, hHs, hll, hls, hev⟩ := haux Φ.terms Φ.valid
      refine ⟨fun _ => H, low, fun j => ?_, hll.trans htop, fun u hu => ?_, ?_⟩
      · have hj0 : j.val = 0 := by omega
        simp only [hj0, Nat.add_zero]
        exact ⟨hHl.trans htop, hHs⟩
      · rw [Nat.add_zero]; exact hls u hu
      · change Φ.eval = (∑ _j : Fin 1, _) + _
        rw [Fin.sum_univ_one]
        exact hev
  | d + 1, s, Φ, htop, hfan => by
      have hB1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
      obtain ⟨H0, Φ', hH0len, hH0spec, hΦ'len, hΦ'fan, hstep_eval⟩ :=
        ry_decomp_step hB1 Φ hfan (10 * ryX L A s)
      have hΦ'top : Φ'.terms.length ≤ 2 ^ ryL L A (s + 1) := by
        calc Φ'.terms.length
            ≤ Φ.terms.length * (2 ^ L) ^ (10 * ryX L A s) := hΦ'len
          _ ≤ 2 ^ ryL L A s * (2 ^ L) ^ (10 * ryX L A s) := Nat.mul_le_mul_right _ htop
          _ = 2 ^ ryL L A s * 2 ^ (L * (10 * ryX L A s)) := by rw [← Nat.pow_mul]
          _ = 2 ^ (ryL L A s + L * (10 * ryX L A s)) := (Nat.pow_add 2 _ _).symm
          _ = 2 ^ ryL L A (s + 1) := by rw [ryL_succ]; congr 1; ring
      obtain ⟨bagsTail, lowBase, hbagsTail, hlowLen, hlowSpec, htail_eval⟩ :=
        ry_multi_step_decomp d (s + 1) Φ' hΦ'top hΦ'fan
      let bags : Fin (d + 2) → List (R × BlockProd R n) :=
        Fin.cases H0 bagsTail
      refine ⟨bags, lowBase, fun j => ?_, ?_, ?_, ?_⟩
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [bags, Fin.cases_zero, Fin.val_zero, Nat.add_zero]
          exact ⟨hH0len.trans htop, hH0spec⟩
        · simp only [bags, Fin.cases_succ, Fin.val_succ]
          have hadd : s + (j'.val + 1) = (s + 1) + j'.val := by omega
          rw [hadd]
          exact hbagsTail j'
      · have hadd : s + (d + 1) = (s + 1) + d := by omega
        rw [hadd]; exact hlowLen
      · have hadd : s + (d + 1) = (s + 1) + d := by omega
        rw [hadd]; exact hlowSpec
      · rw [hstep_eval, htail_eval]
        conv_rhs => rw [Fin.sum_univ_succ]; simp only [bags, Fin.cases_zero, Fin.cases_succ]
        ring

/-! ## Section 3: Master Raz–Yehudayoff Rank Upper Bound -/

/-- Auxiliary shift parameter `ryA m d = Nat.log 2 (2 * m + 1) + Nat.log 2 (d + 2) + 4`
absorbing both the central-binomial conditioning factor `(2 * m + 1)` and the union bound across
`d + 1` product-depth layers. -/
def ryA (m d : Nat) : Nat :=
  Nat.log 2 (2 * m + 1) + Nat.log 2 (d + 2) + 4

/-- Lower bound `4 * (2 * m + 1) * (d + 1) ≤ 2 ^ ryA m d`. -/
theorem four_mul_le_two_pow_ryA (m d : Nat) :
    4 * (2 * m + 1) * (d + 1) ≤ 2 ^ ryA m d := by
  have hm : 2 * m + 1 < 2 ^ (Nat.log 2 (2 * m + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * m + 1)
  have hd : d + 1 < 2 ^ (Nat.log 2 (d + 2) + 1) :=
    (by omega : d + 1 < d + 2).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d + 2))
  calc 4 * (2 * m + 1) * (d + 1)
      ≤ 2 ^ 2 * 2 ^ (Nat.log 2 (2 * m + 1) + 1) * 2 ^ (Nat.log 2 (d + 2) + 1) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_of_lt hm)) (Nat.le_of_lt hd)
    _ = 2 ^ (2 + (Nat.log 2 (2 * m + 1) + 1) + (Nat.log 2 (d + 2) + 1)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
    _ = 2 ^ ryA m d := by unfold ryA; congr 1; omega

/-- Strict lower bound `4 * (2 * m + 1) * (d + 1) < 2 ^ ryA m d` (for strict union bounds). -/
theorem four_mul_lt_two_pow_ryA (m d : Nat) :
    4 * (2 * m + 1) * (d + 1) < 2 ^ ryA m d := by
  have hm : 2 * m + 1 < 2 ^ (Nat.log 2 (2 * m + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * m + 1)
  have hd : d + 1 < 2 ^ (Nat.log 2 (d + 2) + 1) :=
    (by omega : d + 1 < d + 2).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d + 2))
  have h1 : 4 * (2 * m + 1) < 2 ^ 2 * 2 ^ (Nat.log 2 (2 * m + 1) + 1) :=
    Nat.mul_lt_mul_of_pos_left hm (by decide)
  have h2 : 4 * (2 * m + 1) * (d + 1) <
      (2 ^ 2 * 2 ^ (Nat.log 2 (2 * m + 1) + 1)) * 2 ^ (Nat.log 2 (d + 2) + 1) :=
    Nat.mul_lt_mul_of_lt_of_le' h1 (Nat.le_of_lt hd) (by omega)
  calc 4 * (2 * m + 1) * (d + 1)
      < (2 ^ 2 * 2 ^ (Nat.log 2 (2 * m + 1) + 1)) * 2 ^ (Nat.log 2 (d + 2) + 1) := h2
    _ = 2 ^ ryA m d := by rw [← Nat.pow_add, ← Nat.pow_add]; unfold ryA; congr 1; omega

/-- Coefficient-homomorphism lift of a `BlockProd R n` to `BlockProd F n`. -/
noncomputable def mapBlockProd {R F : Type} [CommSemiring R] [CommSemiring F] {n : Nat}
    (ψ : R →+* F) (P : BlockProd R n) : BlockProd F n where
  blocks := P.blocks.map fun b => (b.1, MvPolynomial.map ψ b.2)
  pairwiseDisjoint := by
    rw [List.pairwise_map]
    exact P.pairwiseDisjoint
  supported := fun b hb => by
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    exact dependsOnlyOn_map ψ (P.supported b0 hb0)

/-- `mapBlockProd ψ` commutes with `BlockProd.eval` and `MvPolynomial.map ψ`. -/
theorem mapBlockProd_eval {R F : Type} [CommSemiring R] [CommSemiring F] {n : Nat}
    (ψ : R →+* F) (P : BlockProd R n) :
    (mapBlockProd ψ P).eval = MvPolynomial.map ψ P.eval := by
  rcases P with ⟨bs, _, _⟩
  dsimp only [mapBlockProd, BlockProd.eval]
  clear * - ψ
  induction bs with
  | nil => simp
  | cons b tl ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]

private theorem map_list_sum_poly {R F : Type} [CommSemiring R] [CommSemiring F] {n : Nat}
    (ψ : R →+* F) (Ps : List (MvPolynomial (Fin n) R)) :
    MvPolynomial.map ψ Ps.sum = (Ps.map (MvPolynomial.map ψ)).sum := by
  induction Ps with
  | nil => simp
  | cons P tl ih => simp only [List.sum_cons, List.map_cons, map_add, ih]

/-- Bad-partition set for a single `BlockProd R (2 * m)` at unbalance threshold `t`: all subsets
`Y ⊆ Fin (2 * m)` for which fewer than `t` of the first `5 * t` blocks are unbalanced. -/
def badSetsForBlockProd {R : Type} [CommSemiring R] {m : Nat}
    (P : BlockProd R (2 * m)) (t : Nat) : Finset (Finset (Fin (2 * m))) :=
  Finset.univ.filter fun Y =>
    (((P.blocks.map Prod.fst).take (5 * t)).filter
      fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length < t

/-- Size bound `2 ^ t * (badSetsForBlockProd P t).card ≤ 2 ^ (2 * m)` whenever `P` has at least
`5 * t` non-empty blocks. -/
theorem card_badSetsForBlockProd_le {R : Type} [CommSemiring R] {m t : Nat}
    (P : BlockProd R (2 * m)) (hlen : 5 * t ≤ P.blocks.length)
    (hne : ∀ b ∈ P.blocks, b.1.Nonempty) :
    2 ^ t * (badSetsForBlockProd P t).card ≤ 2 ^ (2 * m) := by
  let Bs := (P.blocks.map Prod.fst).take (5 * t)
  have hBslen : Bs.length = 5 * t := by
    dsimp only [Bs]
    rw [List.length_take, List.length_map]
    exact Nat.min_eq_left hlen
  have hBspd : Bs.Pairwise Disjoint := by
    have hpd0 : (P.blocks.map Prod.fst).Pairwise Disjoint :=
      List.pairwise_map.mpr P.pairwiseDisjoint
    exact hpd0.sublist (List.take_sublist _ _)
  have hBsne : ∀ B ∈ Bs, B.Nonempty := fun B hB => by
    have hmem : B ∈ P.blocks.map Prod.fst := List.mem_of_mem_take hB
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
    exact hne b hb
  exact card_few_unbalanced_le Bs hBslen hBspd hBsne

/-- If `Y ∉ badSetsForBlockProd P t`, then `P` has at least `t` unbalanced blocks under
`(Y, Finset.univ \ Y)`. -/
theorem unbalanced_count_ge_of_not_mem_bad {R : Type} [CommSemiring R] {m t : Nat}
    {P : BlockProd R (2 * m)} {Y : Finset (Fin (2 * m))}
    (hnot : Y ∉ badSetsForBlockProd P t) :
    t ≤ (P.blocks.filter fun b =>
      decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) b.1)).length := by
  have hge : t ≤ (((P.blocks.map Prod.fst).take (5 * t)).filter
      fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length := by
    simp only [badSetsForBlockProd, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  have hsub : (((P.blocks.map Prod.fst).take (5 * t)).filter
      fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length ≤
      ((P.blocks.map Prod.fst).filter
        fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length :=
    (List.Sublist.filter _ (List.take_sublist _ _)).length_le
  have hmap : ((P.blocks.map Prod.fst).filter
      fun B => decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) B)).length =
      (P.blocks.filter fun b =>
        decide (1 ≤ blockUnbalance Y (Finset.univ \ Y) b.1)).length := by
    rw [List.filter_map, List.length_map]; rfl
  omega

/-- Union of bad sets over a list `H : List (R × BlockProd R (2 * m))` at threshold `t`. -/
def badSetsForBag {R : Type} [CommSemiring R] {m : Nat}
    (H : List (R × BlockProd R (2 * m))) (t : Nat) : Finset (Finset (Fin (2 * m))) :=
  H.foldr (fun p acc => badSetsForBlockProd p.2 t ∪ acc) ∅

/-- Membership in `badSetsForBag H t` implies membership in `badSetsForBlockProd p.2 t` for some
`p ∈ H`. -/
theorem mem_badSetsForBag_iff {R : Type} [CommSemiring R] {m : Nat}
    (H : List (R × BlockProd R (2 * m))) (t : Nat) (Y : Finset (Fin (2 * m))) :
    Y ∈ badSetsForBag H t ↔ ∃ p ∈ H, Y ∈ badSetsForBlockProd p.2 t := by
  induction H with
  | nil => simp [badSetsForBag]
  | cons p tl ih =>
      simp only [badSetsForBag, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
      constructor
      · rintro (h | h)
        · exact ⟨p, Or.inl rfl, h⟩
        · obtain ⟨q, hq, hY⟩ := ih.mp h
          exact ⟨q, Or.inr hq, hY⟩
      · rintro ⟨q, rfl | hq, hY⟩
        · exact Or.inl hY
        · exact Or.inr (ih.mpr ⟨q, hq, hY⟩)

/-- Union-bound cardinality estimate for `badSetsForBag H t`. -/
theorem card_badSetsForBag_le {R : Type} [CommSemiring R] {m t : Nat}
    (H : List (R × BlockProd R (2 * m)))
    (hspec : ∀ p ∈ H, 5 * t ≤ p.2.blocks.length ∧ ∀ b ∈ p.2.blocks, b.1.Nonempty) :
    2 ^ t * (badSetsForBag H t).card ≤ H.length * 2 ^ (2 * m) := by
  induction H with
  | nil => simp [badSetsForBag]
  | cons p tl ih =>
      have hp := hspec p List.mem_cons_self
      have htl := ih fun q hq => hspec q (List.mem_cons_of_mem p hq)
      have hunion : (badSetsForBag (p :: tl) t).card ≤
          (badSetsForBlockProd p.2 t).card + (badSetsForBag tl t).card :=
        Finset.card_union_le _ _
      have h1 := card_badSetsForBlockProd_le p.2 hp.1 hp.2
      calc 2 ^ t * (badSetsForBag (p :: tl) t).card
          ≤ 2 ^ t * ((badSetsForBlockProd p.2 t).card + (badSetsForBag tl t).card) :=
            Nat.mul_le_mul_left _ hunion
        _ = 2 ^ t * (badSetsForBlockProd p.2 t).card + 2 ^ t * (badSetsForBag tl t).card :=
            Nat.mul_add _ _ _
        _ ≤ 2 ^ (2 * m) + tl.length * 2 ^ (2 * m) := Nat.add_le_add h1 htl
        _ = (p :: tl).length * 2 ^ (2 * m) := by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Master Raz–Yehudayoff Rank Upper Bound (`ry_constDepth_multilin_rank_ub`):**
Over any commutative semiring `R`, for any `Φ : SumMLTree R (2 * m) d` with top fan-in `≤ 2 ^ L`
and internal `Σ` fan-in `≤ 2 ^ L`, and any rank-deficiency parameter `δ : Nat` satisfying
`11 * ryX L (ryA m d + δ) d + δ + 2 ≤ m`, there exists a balanced bipartition `(Y, Z)` of
`Fin (2 * m)` (`Disjoint Y Z`, `Y ∪ Z = Finset.univ`, `Y.card = m`, `Z.card = m`) such that
for **every** field `F` and **every** ring homomorphism `ψ : R →+* F`:
`(partMatrix Y Z (MvPolynomial.map ψ Φ.eval)).rank ≤ 2 ^ (m - (δ + 1))`. -/
theorem ry_constDepth_multilin_rank_ub {R : Type} [CommSemiring R] {m d L δ : Nat}
    (Φ : SumMLTree R (2 * m) d)
    (htop : Φ.terms.length ≤ 2 ^ L)
    (hfan : Φ.InternalSumFanInLe (2 ^ L))
    (hparam : 11 * ryX L (ryA m d + δ) d + δ + 2 ≤ m) :
    ∃ Y Z : Finset (Fin (2 * m)),
      Disjoint Y Z ∧ Y ∪ Z = Finset.univ ∧ Y.card = m ∧ Z.card = m ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F),
        (partMatrix Y Z (MvPolynomial.map ψ Φ.eval)).rank ≤ 2 ^ (m - (δ + 1)) := by
  classical
  let A := ryA m d + δ
  obtain ⟨bags, lowBase, hbags, hlowLen, hlowSpec, heval⟩ :=
    ry_multi_step_decomp (L := L) (A := A) d 0 Φ (by simpa using htop) hfan
  let allBad : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.biUnion fun j : Fin (d + 1) => badSetsForBag (bags j) (2 * ryX L A j.val)
  have hbad_each : ∀ j : Fin (d + 1),
      2 ^ A * (badSetsForBag (bags j) (2 * ryX L A j.val)).card ≤ 4 ^ m := by
    intro j
    have hbj := hbags j
    rw [Nat.zero_add] at hbj
    have hbag := card_badSetsForBag_le (bags j) (t := 2 * ryX L A j.val) fun p hp =>
      ⟨by have := (hbj.2 p hp).1; omega, (hbj.2 p hp).2⟩
    have hlen_le : (bags j).length ≤ 2 ^ ryL L A j.val := hbj.1
    have h4m : 2 ^ (2 * m) = 4 ^ m := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
    have hexp_eq : 2 * ryX L A j.val = ryL L A j.val + (A + ryX L A j.val) := by
      have := ryL_add_A L A j.val; omega
    have hmul : 2 ^ ryL L A j.val * (2 ^ A * (badSetsForBag (bags j) (2 * ryX L A j.val)).card) ≤
        2 ^ ryL L A j.val * 4 ^ m := by
      have hle1 : 2 ^ ryL L A j.val * (2 ^ A * (badSetsForBag (bags j) (2 * ryX L A j.val)).card) ≤
          2 ^ (2 * ryX L A j.val) * (badSetsForBag (bags j) (2 * ryX L A j.val)).card := by
        have hpow : 2 ^ (2 * ryX L A j.val) = 2 ^ ryL L A j.val * (2 ^ A * 2 ^ ryX L A j.val) := by
          rw [hexp_eq, Nat.pow_add, Nat.pow_add]
        rw [hpow, mul_assoc]
        have h1le : 1 ≤ 2 ^ ryX L A j.val := Nat.one_le_pow _ 2 (by decide)
        calc 2 ^ ryL L A j.val * (2 ^ A * (badSetsForBag (bags j) (2 * ryX L A j.val)).card)
            = 2 ^ ryL L A j.val *
                (2 ^ A * 1 * (badSetsForBag (bags j) (2 * ryX L A j.val)).card) := by
              ring
          _ ≤ 2 ^ ryL L A j.val *
                (2 ^ A * 2 ^ ryX L A j.val *
                  (badSetsForBag (bags j) (2 * ryX L A j.val)).card) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1le))
          _ = 2 ^ ryL L A j.val *
                (2 ^ A * 2 ^ ryX L A j.val *
                  (badSetsForBag (bags j) (2 * ryX L A j.val)).card) := rfl
      calc 2 ^ ryL L A j.val * (2 ^ A * (badSetsForBag (bags j) (2 * ryX L A j.val)).card)
          ≤ 2 ^ (2 * ryX L A j.val) * (badSetsForBag (bags j) (2 * ryX L A j.val)).card := hle1
        _ ≤ (bags j).length * 2 ^ (2 * m) := hbag
        _ ≤ 2 ^ ryL L A j.val * 4 ^ m := h4m ▸ Nat.mul_le_mul_right _ hlen_le
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))
  have hallBad_lt : allBad.card < Nat.choose (2 * m) m := by
    have hbi : allBad.card ≤
        ∑ j : Fin (d + 1), (badSetsForBag (bags j) (2 * ryX L A j.val)).card :=
      Finset.card_biUnion_le
    have hmulA : 2 ^ A * allBad.card ≤ (d + 1) * 4 ^ m := by
      calc 2 ^ A * allBad.card
          ≤ 2 ^ A * ∑ j : Fin (d + 1), (badSetsForBag (bags j) (2 * ryX L A j.val)).card :=
            Nat.mul_le_mul_left _ hbi
        _ = ∑ j : Fin (d + 1), 2 ^ A * (badSetsForBag (bags j) (2 * ryX L A j.val)).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _j : Fin (d + 1), 4 ^ m := Finset.sum_le_sum fun j _ => hbad_each j
        _ = (d + 1) * 4 ^ m := by simp
    have hA_gt : 4 * (2 * m + 1) * (d + 1) < 2 ^ A :=
      (four_mul_lt_two_pow_ryA m d).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have h4pos : 0 < 4 ^ m := Nat.pow_pos (by decide : 0 < 4)
    have hcent := central_choose_lower m
    have hstrict : (2 * m + 1) * (d + 1) * allBad.card <
        (2 * m + 1) * (d + 1) * Nat.choose (2 * m) m := by
      by_cases h0 : allBad.card = 0
      · rw [h0, Nat.mul_zero]
        have hch_pos : 0 < Nat.choose (2 * m) m := by
          have : 0 < (2 * m + 1) * Nat.choose (2 * m) m := lt_of_lt_of_le h4pos hcent
          exact Nat.pos_of_mul_pos_left this
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hch_pos
      · have hcard_pos : 0 < allBad.card := Nat.pos_of_ne_zero h0
        calc (2 * m + 1) * (d + 1) * allBad.card
            < 4 * (2 * m + 1) * (d + 1) * allBad.card := by
              have : 1 * ((2 * m + 1) * (d + 1) * allBad.card) <
                  4 * ((2 * m + 1) * (d + 1) * allBad.card) :=
                Nat.mul_lt_mul_of_pos_right (by decide : 1 < 4)
                  (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hcard_pos)
              linarith
          _ < 2 ^ A * allBad.card := Nat.mul_lt_mul_of_pos_right hA_gt hcard_pos
          _ ≤ (d + 1) * 4 ^ m := hmulA
          _ ≤ (d + 1) * ((2 * m + 1) * Nat.choose (2 * m) m) := Nat.mul_le_mul_left _ hcent
          _ = (2 * m + 1) * (d + 1) * Nat.choose (2 * m) m := by ring
    exact Nat.lt_of_mul_lt_mul_left hstrict
  let balSets : Finset (Finset (Fin (2 * m))) :=
    (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  have hbal_card : balSets.card = Nat.choose (2 * m) m := by
    simp [balSets, Finset.card_powersetCard]
  have hex : (balSets \ allBad).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hdiff := Finset.le_card_sdiff allBad balSets
    omega
  obtain ⟨Y, hYdiff⟩ := hex
  have hYbal := (Finset.mem_sdiff.mp hYdiff).1
  have hYgood := (Finset.mem_sdiff.mp hYdiff).2
  have hYcard : Y.card = m := (Finset.mem_powersetCard.mp hYbal).2
  let Z : Finset (Fin (2 * m)) := Finset.univ \ Y
  have hdisj : Disjoint Y Z := Finset.disjoint_sdiff
  have hcov : Y ∪ Z = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Y)
  have hZcard : Z.card = m := by
    dsimp only [Z]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hYcard]
    omega
  refine ⟨Y, Z, hdisj, hcov, hYcard, hZcard, fun F _ ψ => ?_⟩
  rw [heval, map_add, map_sum]
  have hrank_add := partMatrix_rank_add_le Y Z
    (∑ j : Fin (d + 1), MvPolynomial.map ψ
      ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum)
    (MvPolynomial.map ψ (lowBase.map RawProdML.eval).sum)
  have hparamA : 11 * ryX L A d + δ + 2 ≤ m := hparam
  have hAm : A ≤ m := by
    have := le_ryX_A L A d; omega
  have hrank_bags :
      (partMatrix Y Z (∑ j : Fin (d + 1), MvPolynomial.map ψ
        ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum)).rank ≤
      2 ^ (m - (δ + 2)) := by
    have hsum_le : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → MvPolynomial (Fin (2 * m)) F),
        (partMatrix Y Z (∑ j ∈ s, f j)).rank ≤ ∑ j ∈ s, (partMatrix Y Z (f j)).rank := by
      intro s f
      induction s using Finset.induction with
      | empty => simp [partMatrix_zero]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (partMatrix_rank_add_le Y Z _ _).trans (Nat.add_le_add_left ih _)
    have hbag_rank : ∀ j : Fin (d + 1),
        (partMatrix Y Z (MvPolynomial.map ψ
          ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum)).rank ≤
        2 ^ (m - A) := by
      intro j
      have hbj := hbags j
      rw [Nat.zero_add] at hbj
      rw [map_list_sum_poly, List.map_map]
      refine (partMatrix_rank_list_sum_le Y Z _).trans ?_
      have heach : ∀ p ∈ bags j,
          (partMatrix Y Z (MvPolynomial.map ψ (MvPolynomial.C p.1 * p.2.eval))).rank ≤
            2 ^ (m - ryX L A j.val) := by
        intro p hp
        rw [map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
        refine (partMatrix_rank_smul_le Y Z (ψ p.1) _).trans ?_
        rw [← mapBlockProd_eval ψ p.2]
        have hnot_bad : Y ∉ badSetsForBlockProd p.2 (2 * ryX L A j.val) := by
          intro hmem
          apply hYgood
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            (mem_badSetsForBag_iff (bags j) (2 * ryX L A j.val) Y).mpr ⟨p, hp, hmem⟩⟩
        have hunb := unbalanced_count_ge_of_not_mem_bad hnot_bad
        have hunb_map : 2 * ryX L A j.val ≤ ((mapBlockProd ψ p.2).blocks.filter
            fun b => decide (1 ≤ blockUnbalance Y Z b.1)).length := by
          dsimp only [mapBlockProd, Z]
          rw [List.filter_map, List.length_map]
          exact hunb
        have hrb := blockProd_rank_le_of_unbalanced_blocks hdisj hcov (mapBlockProd ψ p.2) hunb_map
        have hdiv : 2 * ryX L A j.val / 2 = ryX L A j.val := by omega
        rwa [hdiv] at hrb
      have hlist_sum : (((bags j).map fun p =>
            MvPolynomial.map ψ (MvPolynomial.C p.1 * p.2.eval)).map
            fun P => (partMatrix Y Z P).rank).sum ≤
          (bags j).length * 2 ^ (m - ryX L A j.val) := by
        rw [List.map_map]
        have haux : ∀ (l : List (R × BlockProd R (2 * m))) (M : Nat),
            (∀ p ∈ l, (partMatrix Y Z (MvPolynomial.map ψ (MvPolynomial.C p.1 * p.2.eval))).rank ≤ M) →
            (l.map fun p => (partMatrix Y Z
              (MvPolynomial.map ψ (MvPolynomial.C p.1 * p.2.eval))).rank).sum ≤ l.length * M := by
          intro l M hl
          induction l with
          | nil => simp
          | cons q qs ihq =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 := hl q List.mem_cons_self
              have h2 := ihq fun q' hq' => hl q' (List.mem_cons_of_mem q hq')
              omega
        exact haux (bags j) _ heach
      have hXle : ryX L A j.val ≤ m := by
        have hmono : ryX L A j.val ≤ ryX L A d := ryX_mono (Nat.lt_succ_iff.mp j.isLt)
        omega
      have hLA := ryL_add_A L A j.val
      calc (((bags j).map fun p =>
              MvPolynomial.map ψ (MvPolynomial.C p.1 * p.2.eval)).map
              fun P => (partMatrix Y Z P).rank).sum
          ≤ (bags j).length * 2 ^ (m - ryX L A j.val) := hlist_sum
        _ ≤ 2 ^ ryL L A j.val * 2 ^ (m - ryX L A j.val) := Nat.mul_le_mul_right _ hbj.1
        _ = 2 ^ (ryL L A j.val + (m - ryX L A j.val)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (m - A) := by congr 1; omega
    have hd_pow : d + 1 ≤ 2 ^ (ryA m d - 2) := by
      have h4 := four_mul_le_two_pow_ryA m d
      have hA2 : 2 ≤ ryA m d := by unfold ryA; omega
      have h2le : 4 * (d + 1) ≤ 2 ^ ryA m d := by
        calc 4 * (d + 1) = 4 * 1 * (d + 1) := by ring
          _ ≤ 4 * (2 * m + 1) * (d + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by omega))
          _ ≤ 2 ^ ryA m d := h4
      have hpow : 2 ^ ryA m d = 4 * 2 ^ (ryA m d - 2) := by
        have : ryA m d = (ryA m d - 2) + 2 := by omega
        conv_lhs => rw [this, Nat.pow_add]
        ring
      omega
    calc (partMatrix Y Z (∑ j : Fin (d + 1), MvPolynomial.map ψ
            ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum)).rank
        ≤ ∑ j : Fin (d + 1), (partMatrix Y Z (MvPolynomial.map ψ
            ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum)).rank := hsum_le _ _
      _ ≤ ∑ _j : Fin (d + 1), 2 ^ (m - A) := Finset.sum_le_sum fun j _ => hbag_rank j
      _ = (d + 1) * 2 ^ (m - A) := by simp
      _ ≤ 2 ^ (ryA m d - 2) * 2 ^ (m - A) := Nat.mul_le_mul_right _ hd_pow
      _ = 2 ^ ((ryA m d - 2) + (m - A)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (m - (δ + 2)) := by
          have hA2 : 2 ≤ ryA m d := by unfold ryA; omega
          congr 1; dsimp only [A]; omega
  have hrank_low :
      (partMatrix Y Z (MvPolynomial.map ψ (lowBase.map RawProdML.eval).sum)).rank ≤
      2 ^ (m - (δ + 2)) := by
    rw [map_list_sum_poly, List.map_map]
    refine (partMatrix_rank_list_sum_le Y Z _).trans ?_
    rw [Nat.zero_add] at hlowLen hlowSpec
    have heach : ∀ u ∈ lowBase,
        (partMatrix Y Z (MvPolynomial.map ψ (RawProdML.eval u))).rank ≤
          2 ^ (10 * ryX L A d) := by
      intro u hu
      have huSpec := hlowSpec u hu
      rw [← RawProdML.eval_mapCoeff ψ u]
      rcases u with ⟨c, fs⟩
      have hval_map : RawProdML.IsValid (d := 0) (RawProdML.mapCoeff ψ (d := 0) (c, fs)) := by
        dsimp only [RawProdML.mapCoeff, RawProdML.IsValid]
        refine ⟨?_, fun L' hL' => ?_⟩
        · have hmap : ((fs.map (RawLinForm.mapCoeff ψ)).map RawLinForm.vars) =
              fs.map RawLinForm.vars := by
            rw [List.map_map]
            refine List.map_congr_left fun L _ => rfl
          rw [hmap]
          exact huSpec.1.1
        · obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hL'
          refine ⟨fun p hp => ?_, (huSpec.1.2 L0 hL0).2⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact (huSpec.1.2 L0 hL0).1 q hq
      have hrb := base_prod_rank_le_two_pow hdisj hval_map
      have hlen_map : (fs.map (RawLinForm.mapCoeff ψ)).length ≤ 10 * ryX L A d := by
        rw [List.length_map]; exact huSpec.2
      exact hrb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hlen_map)
    have hlist_sum : ((lowBase.map (MvPolynomial.map ψ ∘ RawProdML.eval)).map
          fun P => (partMatrix Y Z P).rank).sum ≤
        lowBase.length * 2 ^ (10 * ryX L A d) := by
      rw [List.map_map]
      have haux : ∀ (l : List (RawProdML R (2 * m) 0)) (M : Nat),
          (∀ u ∈ l, (partMatrix Y Z (MvPolynomial.map ψ (RawProdML.eval u))).rank ≤ M) →
          (l.map fun u => (partMatrix Y Z (MvPolynomial.map ψ (RawProdML.eval u))).rank).sum ≤
            l.length * M := by
        intro l M hl
        induction l with
        | nil => simp
        | cons u us ihu =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 := hl u List.mem_cons_self
            have h2 := ihu fun w hw => hl w (List.mem_cons_of_mem u hw)
            omega
      exact haux lowBase _ heach
    have hLleX : ryL L A d ≤ ryX L A d := by have := ryL_add_A L A d; omega
    calc ((lowBase.map (MvPolynomial.map ψ ∘ RawProdML.eval)).map
            fun P => (partMatrix Y Z P).rank).sum
        ≤ lowBase.length * 2 ^ (10 * ryX L A d) := hlist_sum
      _ ≤ 2 ^ ryL L A d * 2 ^ (10 * ryX L A d) := Nat.mul_le_mul_right _ hlowLen
      _ = 2 ^ (ryL L A d + 10 * ryX L A d) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (11 * ryX L A d) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      _ ≤ 2 ^ (m - (δ + 2)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpow_half : 2 ^ (m - (δ + 2)) + 2 ^ (m - (δ + 2)) = 2 ^ (m - (δ + 1)) := by
    have hsub : m - (δ + 1) = (m - (δ + 2)) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    ring
  calc (partMatrix Y Z (∑ j : Fin (d + 1), MvPolynomial.map ψ
          ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum +
        MvPolynomial.map ψ (lowBase.map RawProdML.eval).sum)).rank
      ≤ (partMatrix Y Z (∑ j : Fin (d + 1), MvPolynomial.map ψ
          ((bags j).map fun p => MvPolynomial.C p.1 * p.2.eval).sum)).rank +
        (partMatrix Y Z (MvPolynomial.map ψ (lowBase.map RawProdML.eval).sum)).rank := hrank_add
    _ ≤ 2 ^ (m - (δ + 2)) + 2 ^ (m - (δ + 2)) := Nat.add_le_add hrank_bags hrank_low
    _ = 2 ^ (m - (δ + 1)) := hpow_half

/-- **Circuit-Level Raz–Yehudayoff Rank Upper Bound (`ry_circuit_rank_ub`):**
For any alternating syntactically multilinear DAG circuit `C : MultilinAC0Circuit R (2 * m)` of
product depth `≤ d + 1`, with `L = Nat.log 2 (C.size + 1) + 1`, and any deficiency parameter `δ`
satisfying `11 * ryX L (ryA m d + δ) d + δ + 2 ≤ m`, there exists a balanced bipartition `(Y, Z)`
of `Fin (2 * m)` under which
`(partMatrix Y Z (MvPolynomial.map ψ C.eval)).rank ≤ 2 ^ (m - (δ + 1))`
simultaneously for every field `F` and ring homomorphism `ψ : R →+* F`. -/
theorem ry_circuit_rank_ub {R : Type} [CommSemiring R] {m d δ : Nat}
    (C : MultilinAC0Circuit R (2 * m)) (hpd : C.prodDepth C.output ≤ d + 1)
    (hparam : 11 * ryX (Nat.log 2 (C.size + 1) + 1) (ryA m d + δ) d + δ + 2 ≤ m) :
    ∃ Y Z : Finset (Fin (2 * m)),
      Disjoint Y Z ∧ Y ∪ Z = Finset.univ ∧ Y.card = m ∧ Z.card = m ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F),
        (partMatrix Y Z (MvPolynomial.map ψ C.eval)).rank ≤ 2 ^ (m - (δ + 1)) := by
  obtain ⟨Φ, htop, hfan, heval⟩ := C.exists_sumMLTree hpd
  have hsz_le : C.size ≤ 2 ^ (Nat.log 2 (C.size + 1) + 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (C.size + 1)
    omega
  have hfan' : Φ.InternalSumFanInLe (2 ^ (Nat.log 2 (C.size + 1) + 1)) := by
    have hmono : ∀ {d' : Nat} (t : RawProdML R (2 * m) d') {B₁ B₂ : Nat},
        B₁ ≤ B₂ → RawProdML.InternalSumFanInLe B₁ t → RawProdML.InternalSumFanInLe B₂ t := by
      intro d'
      induction d' with
      | zero => intro _ _ _ _ _; trivial
      | succ d'' ih =>
          intro ⟨c, fs⟩ B₁ B₂ hle h1 p hp
          exact ⟨(h1 p hp).1.trans hle, fun u hu => ih u hle ((h1 p hp).2 u hu)⟩
    exact fun t ht => hmono t hsz_le (hfan t ht)
  obtain ⟨Y, Z, hdisj, hcov, hY, hZ, hrank⟩ :=
    ry_constDepth_multilin_rank_ub Φ (htop.trans hsz_le) hfan' hparam
  refine ⟨Y, Z, hdisj, hcov, hY, hZ, fun F _ ψ => ?_⟩
  rw [← heval]
  exact hrank F ψ

/-- **Strict Sub-Full-Rank Corollary (`ry_circuit_exists_lt_full_rank`):**
Setting `δ = 0` in `ry_circuit_rank_ub`, whenever
`11 * ryX (Nat.log 2 (C.size + 1) + 1) (ryA m d) d + 2 ≤ m`, there exists a balanced bipartition
`(Y, Z)` of `Fin (2 * m)` under which `(partMatrix Y Z (MvPolynomial.map ψ C.eval)).rank < 2 ^ m`
for every field `F` and ring homomorphism `ψ : R →+* F`. -/
theorem ry_circuit_exists_lt_full_rank {R : Type} [CommSemiring R] {m d : Nat}
    (C : MultilinAC0Circuit R (2 * m)) (hpd : C.prodDepth C.output ≤ d + 1)
    (hparam : 11 * ryX (Nat.log 2 (C.size + 1) + 1) (ryA m d) d + 2 ≤ m) :
    ∃ Y Z : Finset (Fin (2 * m)),
      Disjoint Y Z ∧ Y ∪ Z = Finset.univ ∧ Y.card = m ∧ Z.card = m ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F),
        (partMatrix Y Z (MvPolynomial.map ψ C.eval)).rank < 2 ^ m := by
  have hparam' : 11 * ryX (Nat.log 2 (C.size + 1) + 1) (ryA m d + 0) d + 0 + 2 ≤ m := by
    simpa using hparam
  obtain ⟨Y, Z, hdisj, hcov, hY, hZ, hrank⟩ := ry_circuit_rank_ub (δ := 0) C hpd hparam'
  refine ⟨Y, Z, hdisj, hcov, hY, hZ, fun F _ ψ => ?_⟩
  have h1 := hrank F ψ
  have hlt : 2 ^ (m - 1) < 2 ^ m :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact lt_of_le_of_lt h1 hlt

end PNP.RazYehudayoffProductDecompositionCore
