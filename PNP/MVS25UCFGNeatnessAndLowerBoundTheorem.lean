/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.NFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MF71AutomataSuccinctnessCore
import PNP.MVS25UCFGModelAndParseSplitCore
import PNP.MVS25UCFGSetDiscrepancyCore

/-!
# Mengel-Vinall-Smeeth (2025) Neatness, Proposition 16, Theorem 12, and Upper/NFA Bounds

This module completes the core formalization of Stefan Mengel and Harry Vinall-Smeeth,
*A Lower Bound on Unambiguous Context Free Grammars via Communication Complexity* (PODS 2025,
`arXiv:2412.03199`, `doi:10.1145/3725225`), implementing Section 4.3 (Lemmas 21-23, Proposition 16,
Theorem 12), the repaired Appendix A `O(log n)` ambiguous CFG (`[MVS25-E4]`), and the exact
`Theta(n^2)` NFA tightness characterization (`[MVS25-E5]`):

1. **Partition Shift Splitting and Lemma 21 (`Section 1`):**
   - `split_rect_by_shift`: moving `d` boundary elements across a partition splits any set
     rectangle into `2^d` pairwise-disjoint rectangles over the target partition.
   - `lemma21_neaten_balanced_rect`: for `m >= 6` (`n = 4 * m >= 24`, `[MVS25-E3]`), every
     balanced ordered set rectangle splits into at most `64` (`<= 256`) disjoint neat balanced
     ordered rectangles, with explicit boundary checks at `n = 20` vs `n = 24`.
2. **Good Blocks and Neat Discrepancy (`Lemma 22` and `Lemma 23`, `Section 2`):**
   - `lemma22_neat_good_coords`: for neat ordered balanced `(P0, P1)` with `|P0| <= |P1|`, no
     matched pair `(x_i, y_i)` lies wholly in `P0`, `|P0| = 4 * |goodBlocks|`, and
     `3 * |goodBlocks| >= 2 * m`.
   - `lemma23_neat_balanced_discrep`: factoring bad-block assignments (`2^(4 * (m - m'))`) against
     good-block discrepancy (`<= 2^(3 * m')`) yields `||R cap A| - |R cap B||^3 <= 2^(10 * m)`.
3. **Proposition 16 and Theorem 12 (`Section 3` and `Section 4`):**
   - `prop16_div4`: `2^m < (64 * ell)^6` for `m >= 6`.
   - `prop16_general_disjoint_cover_lb`: spare-element deletion (`n = 4 * t + a`, `a <= 3`) plus
     `<= 4`-element rebalancing (`<= 16 <= 64` pieces) for `n >= 24`, and finite `1 <= n < 24`
     closure via `L_n != empty`, giving `2^(n / 4) < (1024 * ell)^6` for all `n >= 1`.
   - `mvs25_theorem12_ucfg_lower_bound`: composes Proposition 7 (`[MVS25-E1]`), Lemma 15, and
     Proposition 16 to establish `2^(n / 4) < (16384 * n * |G|^2)^6`, `2^(n / 4) < (4096 * n * |G|)^6`,
     `2^(n / 60) <= |G|` (`n >= 4800`), and `2^(n / 30) <= |G|` (`n >= 4000`).
4. **Repaired Appendix A `O(log n)` CFG and Exact `Theta(n^2)` NFA Bounds (`Section 5`):**
   - `appACFG` / `appAMathlibCFG`: handles `n = 1` (`S -> a a`), includes the missing symmetric
     rule `A_i -> A_{i-1} B_{i-1}`, fixes `A_{i_j}` indexing, generates `mvsLang n` exactly for
     all `n >= 1`, and satisfies `mvsGrammarSize <= 12 * Nat.log 2 n + 11` and
     `MF71.cfgSize <= 24 * Nat.log 2 n + 25` (plus exact `37/37` `n = 3` witness).
   - `mvsLangNFA` (`nfaSize = n^2 + 2 * n`) and `mvsLang_nfa_lower_bound` (`n^2 + 2 <= nfaSize M`),
     refuting the paper's `Theta(n)` remark for fixed-length `L_n` while explaining it via the
     `(n + 2)`-state unbounded-length companion `mvsUnboundedNFA`.
-/

set_option autoImplicit false

namespace PNP.MVS25UCFGNeatnessAndLowerBoundTheorem

open scoped Classical
open PNP.Earley70ChartItemsCore
open PNP.Earley70CubicAndUnambiguousBoundsTheorem
open PNP.MF71AutomataSuccinctnessCore
open PNP.MVS25UCFGModelAndParseSplitCore
open PNP.MVS25UCFGSetDiscrepancyCore

/-! ## Section 1: Partition Shift Splitting and Lemma 21 (`MVS25-E3`) -/

/-- **Partition Shift Splitting Lemma:** Given two partitions `(P0, P1)` and `(G0, G1)` of
`Fin (2 * n)` with `P0` a subset of `G0`, any `(P0, P1)`-set rectangle `R` decomposes into
`2^(G0 \ P0).card` pairwise-disjoint `(G0, G1)`-set rectangles. -/
theorem split_rect_by_shift {n : ℕ} {P0 P1 G0 G1 : Finset (Fin (2 * n))}
    (hP : IsPartition n P0 P1) (hG : IsPartition n G0 G1) (hsub : P0 ⊆ G0)
    {R : Finset (Finset (Fin (2 * n)))} (hR : IsSetRect n P0 P1 R) :
    ∃ Rs : List (Finset (Finset (Fin (2 * n)))),
      Rs.length = 2 ^ (G0 \ P0).card ∧
      (∀ R' ∈ Rs, IsSetRect n G0 G1 R') ∧
      (∀ U : Finset (Fin (2 * n)), U ∈ R ↔ ∃ R' ∈ Rs, U ∈ R') ∧
      (∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j]) := by
  obtain ⟨S, T, _, _, hRmem⟩ := hR
  let D : Finset (Fin (2 * n)) := G0 \ P0
  let alphas : List (Finset (Fin (2 * n))) := D.powerset.toList
  let sliceRect : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n))) :=
    fun α => R.filter fun U => U ∩ D = α
  let Rs : List (Finset (Finset (Fin (2 * n)))) := alphas.map sliceRect
  have hD_sub_P1 : D ⊆ P1 := by
    intro p hp
    rw [hP.mem_right_iff]
    exact (Finset.mem_sdiff.mp hp).2
  have hG1_sub_P1 : G1 ⊆ P1 := by
    intro p hp
    rw [hP.mem_right_iff]
    intro hp0
    exact Finset.disjoint_left.mp hG.1 (hsub hp0) hp
  have hP1_eq : P1 = G1 ∪ D := by
    ext p
    simp only [Finset.mem_union, D, Finset.mem_sdiff, hP.mem_right_iff, hG.mem_right_iff]
    by_cases hpG : p ∈ G0
    · simp [hpG]
    · have hp0 : p ∉ P0 := fun h => hpG (hsub h)
      simp [hpG, hp0]
  have hG0_eq : G0 = P0 ∪ D := (Finset.union_sdiff_of_subset hsub).symm
  have hlen : Rs.length = 2 ^ D.card := by
    simp only [Rs, alphas, List.length_map, Finset.length_toList, Finset.card_powerset]
  refine ⟨Rs, hlen, ?_, ?_, ?_⟩
  · intro R' hR'
    rw [List.mem_map] at hR'
    obtain ⟨α, hα, rfl⟩ := hR'
    have hα_sub : α ⊆ D := Finset.mem_powerset.mp (Finset.mem_toList.mp hα)
    let Sα : Finset (Finset (Fin (2 * n))) :=
      G0.powerset.filter fun W => W ∩ D = α ∧ W ∩ P0 ∈ S
    let Tα : Finset (Finset (Fin (2 * n))) :=
      G1.powerset.filter fun W => W ∪ α ∈ T
    refine ⟨Sα, Tα,
      fun W hW => Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1,
      fun W hW => Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1, ?_⟩
    intro U
    simp only [sliceRect, Sα, Tα, Finset.mem_filter, Finset.mem_powerset,
      Finset.inter_subset_right, true_and, hRmem]
    have hUD : (U ∩ G0) ∩ D = U ∩ D := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
    have hUP0 : (U ∩ G0) ∩ P0 = U ∩ P0 := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
    rw [hUD, hUP0]
    constructor
    · rintro ⟨⟨hUS, hUT⟩, hαeq⟩
      refine ⟨⟨hαeq, hUS⟩, ?_⟩
      have hUP1 : U ∩ P1 = (U ∩ G1) ∪ α := by
        rw [hP1_eq, Finset.inter_union_distrib_left, hαeq]
      rwa [← hUP1]
    · rintro ⟨⟨hαeq, hUS⟩, hUT⟩
      refine ⟨⟨hUS, ?_⟩, hαeq⟩
      have hUP1 : U ∩ P1 = (U ∩ G1) ∪ α := by
        rw [hP1_eq, Finset.inter_union_distrib_left, hαeq]
      rwa [hUP1]
  · intro U
    constructor
    · intro hUR
      have hα_mem : U ∩ D ∈ alphas :=
        Finset.mem_toList.mpr (Finset.mem_powerset.mpr Finset.inter_subset_right)
      exact ⟨sliceRect (U ∩ D), List.mem_map.mpr ⟨U ∩ D, hα_mem, rfl⟩,
        Finset.mem_filter.mpr ⟨hUR, rfl⟩⟩
    · rintro ⟨R', hR', hU⟩
      rw [List.mem_map] at hR'
      obtain ⟨α, _, rfl⟩ := hR'
      exact (Finset.mem_filter.mp hU).1
  · intro i j hne
    rw [Finset.disjoint_left]
    intro U hUi hUj
    have hi : i.val < alphas.length := by simpa [Rs] using i.isLt
    have hj : j.val < alphas.length := by simpa [Rs] using j.isLt
    have hnd : alphas.Nodup := Finset.nodup_toList _
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hne_alpha : alphas[i.val]'hi ≠ alphas[j.val]'hj := by
      intro heq
      have hEq := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      exact hne_val (congrArg (Fin.val : Fin alphas.length → ℕ) hEq)
    have h1 : U ∩ D = alphas[i.val]'hi := by
      have hUi' : U ∈ sliceRect (alphas[i.val]'hi) := by simpa [Rs, List.getElem_map] using hUi
      exact (Finset.mem_filter.mp hUi').2
    have h2 : U ∩ D = alphas[j.val]'hj := by
      have hUj' : U ∈ sliceRect (alphas[j.val]'hj) := by simpa [Rs, List.getElem_map] using hUj
      exact (Finset.mem_filter.mp hUj').2
    exact hne_alpha (h1.symm.trans h2)

/-- The `k`-th length-4 block (`k in Fin (2 * m)`) inside `Fin (2 * (4 * m))`. -/
def blockSet (m : ℕ) (k : Fin (2 * m)) : Finset (Fin (2 * (4 * m))) :=
  Finset.univ.filter fun p : Fin (2 * (4 * m)) => p.val / 4 = k.val

/-- A partition `(P0, P1)` of `Fin (2 * (4 * m))` is neat if every length-4 block `blockSet m k`
lies wholly inside `P0` or wholly inside `P1`. -/
def IsNeat (m : ℕ) (P0 P1 : Finset (Fin (2 * (4 * m)))) : Prop :=
  ∀ k : Fin (2 * m), blockSet m k ⊆ P0 ∨ blockSet m k ⊆ P1

/-- Symmetry of `IsNeat`. -/
theorem IsNeat.symm {m : ℕ} {P0 P1 : Finset (Fin (2 * (4 * m)))} (h : IsNeat m P0 P1) :
    IsNeat m P1 P0 :=
  fun k => (h k).symm

/-- Every interval `[4 * a, 4 * b)` with block-aligned endpoints induces a neat partition. -/
theorem intervalSet_neat_of_mul4 {m a b : ℕ} :
    IsNeat m (intervalSet (4 * m) (4 * a) (4 * b))
      (Finset.univ \ intervalSet (4 * m) (4 * a) (4 * b)) := by
  intro k
  by_cases hk : a ≤ k.val ∧ k.val < b
  · left
    intro p hp
    have hdiv : p.val / 4 = k.val := (Finset.mem_filter.mp hp).2
    rw [mem_intervalSet]; omega
  · right
    intro p hp
    have hdiv : p.val / 4 = k.val := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_sdiff, mem_intervalSet]
    exact ⟨Finset.mem_univ p, by omega⟩

/-- **Lemma 21 (`[MVS25-E3]` `m >= 6`, `n = 4 * m >= 24`):**
Every balanced ordered set rectangle `R` over `Fin (2 * (4 * m))` splits into at most `64`
(hence `<= 256`) pairwise-disjoint neat balanced ordered set rectangles sharing a single neat
ordered balanced partition `(G0, G1)`. -/
theorem lemma21_neaten_balanced_rect {m : ℕ} (hm : 6 ≤ m)
    {R : Finset (Finset (Fin (2 * (4 * m))))}
    (hR : IsBalancedOrderedSetRect (4 * m) R) :
    ∃ (G0 G1 : Finset (Fin (2 * (4 * m)))) (Rs : List (Finset (Finset (Fin (2 * (4 * m)))))),
      IsNeat m G0 G1 ∧
      IsOrderedPartition (4 * m) G0 G1 ∧
      IsBalancedPartition (4 * m) G0 G1 ∧
      Rs.length ≤ 64 ∧
      (∀ R' ∈ Rs, IsSetRect (4 * m) G0 G1 R') ∧
      (∀ U, U ∈ R ↔ ∃ R' ∈ Rs, U ∈ R') ∧
      (∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j]) := by
  obtain ⟨P0, P1, hord, hbal, hrect⟩ := hR
  -- Ensure `P0.card <= P1.card` (swapping if necessary).
  have hmain : ∀ {Q0 Q1 : Finset (Fin (2 * (4 * m)))},
      IsOrderedPartition (4 * m) Q0 Q1 → IsBalancedPartition (4 * m) Q0 Q1 →
      IsSetRect (4 * m) Q0 Q1 R → Q0.card ≤ Q1.card →
      ∃ (G0 G1 : Finset (Fin (2 * (4 * m)))) (Rs : List (Finset (Finset (Fin (2 * (4 * m)))))),
        IsNeat m G0 G1 ∧ IsOrderedPartition (4 * m) G0 G1 ∧
        IsBalancedPartition (4 * m) G0 G1 ∧ Rs.length ≤ 64 ∧
        (∀ R' ∈ Rs, IsSetRect (4 * m) G0 G1 R') ∧
        (∀ U, U ∈ R ↔ ∃ R' ∈ Rs, U ∈ R') ∧
        (∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j]) := by
    intro Q0 Q1 hordQ hbalQ hrectQ hle
    have hsumQ := hbalQ.1.card_add
    have hQ0_le : Q0.card ≤ 4 * m := by omega
    have hQ0_lo := hbalQ.2.1
    obtain ⟨_, a, b, hab, hb, hor⟩ := hordQ
    rcases hor with rfl | hQ1_eq
    · -- Case 1: `Q0 = [a, b)`. Round outward to `[4 * (a / 4), 4 * ((b + 3) / 4))`.
      let a' : ℕ := a / 4
      let b' : ℕ := (b + 3) / 4
      have ha' : 4 * a' ≤ a := by omega
      have hb' : b ≤ 4 * b' := by omega
      have hb'_le : 4 * b' ≤ 2 * (4 * m) := by omega
      have hab' : 4 * a' ≤ 4 * b' := by omega
      let G0 := intervalSet (4 * m) (4 * a') (4 * b')
      let G1 := Finset.univ \ G0
      have hG_part : IsPartition (4 * m) G0 G1 := ⟨Finset.disjoint_sdiff, by ext p; simp [G1]⟩
      have hsub : intervalSet (4 * m) a b ⊆ G0 := by
        intro p hp; rw [mem_intervalSet] at hp ⊢; omega
      have hG0_card : G0.card = 4 * b' - 4 * a' := intervalSet_card hab' hb'_le
      have hQ0_card : (intervalSet (4 * m) a b).card = b - a := intervalSet_card hab hb
      have hdiff_card : (G0 \ intervalSet (4 * m) a b).card ≤ 6 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        omega
      have hG_bal : IsBalancedPartition (4 * m) G0 G1 := by
        refine ⟨hG_part, ?_, ?_⟩ <;> omega
      obtain ⟨Rs, hlen, hRs_rect, hcov, hdisj⟩ :=
        split_rect_by_shift hbalQ.1 hG_part hsub hrectQ
      have hlen64 : Rs.length ≤ 64 := by
        rw [hlen]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiff_card) (by norm_num)
      exact ⟨G0, G1, Rs, intervalSet_neat_of_mul4,
        ⟨hG_part, 4 * a', 4 * b', hab', hb'_le, Or.inl rfl⟩,
        hG_bal, hlen64, hRs_rect, hcov, hdisj⟩
    · -- Case 2: `Q1 = [a, b)`. Round `Q1` inward to `G1 = [4 * ((a + 3) / 4), 4 * (b / 4))`.
      have hQ1_card : Q1.card = b - a := by rw [hQ1_eq]; exact intervalSet_card hab hb
      have hQ1_ge : 4 * m ≤ b - a := by omega
      let a' : ℕ := (a + 3) / 4
      let b' : ℕ := b / 4
      have ha' : a ≤ 4 * a' := by omega
      have hb' : 4 * b' ≤ b := by omega
      have hab' : 4 * a' ≤ 4 * b' := by omega
      have hb'_le : 4 * b' ≤ 2 * (4 * m) := by omega
      let G1 := intervalSet (4 * m) (4 * a') (4 * b')
      let G0 := Finset.univ \ G1
      have hG_part : IsPartition (4 * m) G0 G1 := by
        refine ⟨Finset.sdiff_disjoint, ?_⟩
        ext p; simp [G0]
      have hsub1 : G1 ⊆ Q1 := by
        intro p hp
        rw [hQ1_eq, mem_intervalSet]; rw [mem_intervalSet] at hp; omega
      have hsub0 : Q0 ⊆ G0 := by
        intro p hp
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ p, fun hp1 => Finset.disjoint_left.mp hbalQ.1.1 hp (hsub1 hp1)⟩
      have hG1_card : G1.card = 4 * b' - 4 * a' := intervalSet_card hab' hb'_le
      have hG0_card : G0.card = 2 * (4 * m) - G1.card := by
        have hsumG := hG_part.card_add; omega
      have hdiff_card : (G0 \ Q0).card ≤ 6 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub0]
        omega
      have hG_bal : IsBalancedPartition (4 * m) G0 G1 := by
        refine ⟨hG_part, ?_, ?_⟩ <;> omega
      obtain ⟨Rs, hlen, hRs_rect, hcov, hdisj⟩ :=
        split_rect_by_shift hbalQ.1 hG_part hsub0 hrectQ
      have hlen64 : Rs.length ≤ 64 := by
        rw [hlen]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiff_card) (by norm_num)
      exact ⟨G0, G1, Rs, intervalSet_neat_of_mul4.symm,
        ⟨hG_part, 4 * a', 4 * b', hab', hb'_le, Or.inr rfl⟩,
        hG_bal, hlen64, hRs_rect, hcov, hdisj⟩
  by_cases hcmp : P0.card ≤ P1.card
  · exact hmain hord hbal hrect hcmp
  · exact hmain hord.symm hbal.symm hrect.symm (by omega)

/-- **[MVS25-E3] Negative Control (`NC11`):** In Lemma 21's `+8` bound (`|Gamma_0| <= n + 8 <= 4n/3`),
`n = 20` (`m = 5`) fails (`3 * (20 + 8) = 84 > 80`), whereas `n = 24` (`m = 6`) succeeds. -/
theorem lemma21_small_n_boundary_check :
    ¬ (3 * (20 + 8) ≤ 4 * 20) ∧ 3 * (24 + 8) ≤ 4 * 24 := by
  decide

/-! ## Section 2: Good Blocks and Neat Discrepancy (`Lemma 22` and `Lemma 23`) -/

/-- Set of good block indices `j in Fin m` where `xIdx m j 0` and `yIdx m j 0` lie on opposite
sides of `(P0, P1)`. -/
def goodBlocks (m : ℕ) (P0 : Finset (Fin (2 * (4 * m)))) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m =>
    (xIdx m j 0 ∈ P0) ↔ (yIdx m j 0 ∉ P0)

/-- In a neat partition `(P0, P1)`, membership of `xIdx m j r` in `P0` is independent of `r`. -/
theorem neat_xIdx_mem_iff {m : ℕ} {P0 P1 : Finset (Fin (2 * (4 * m)))}
    (hp : IsPartition (4 * m) P0 P1) (hneat : IsNeat m P0 P1) (j : Fin m) (r : Fin 4) :
    xIdx m j r ∈ P0 ↔ xIdx m j 0 ∈ P0 := by
  let k : Fin (2 * m) := ⟨j.val, by omega⟩
  have h1 : xIdx m j r ∈ blockSet m k := by
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, xIdx, k]; omega
  have h0 : xIdx m j 0 ∈ blockSet m k := by
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, xIdx, k]; omega
  rcases hneat k with hsub0 | hsub1
  · simp [hsub0 h1, hsub0 h0]
  · have hn1 : xIdx m j r ∉ P0 := fun h => Finset.disjoint_left.mp hp.1 h (hsub1 h1)
    have hn0 : xIdx m j 0 ∉ P0 := fun h => Finset.disjoint_left.mp hp.1 h (hsub1 h0)
    simp [hn1, hn0]

/-- In a neat partition `(P0, P1)`, membership of `yIdx m j r` in `P0` is independent of `r`. -/
theorem neat_yIdx_mem_iff {m : ℕ} {P0 P1 : Finset (Fin (2 * (4 * m)))}
    (hp : IsPartition (4 * m) P0 P1) (hneat : IsNeat m P0 P1) (j : Fin m) (r : Fin 4) :
    yIdx m j r ∈ P0 ↔ yIdx m j 0 ∈ P0 := by
  let k : Fin (2 * m) := ⟨m + j.val, by omega⟩
  have h1 : yIdx m j r ∈ blockSet m k := by
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, yIdx, k]; omega
  have h0 : yIdx m j 0 ∈ blockSet m k := by
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, yIdx, k]; omega
  rcases hneat k with hsub0 | hsub1
  · simp [hsub0 h1, hsub0 h0]
  · have hn1 : yIdx m j r ∉ P0 := fun h => Finset.disjoint_left.mp hp.1 h (hsub1 h1)
    have hn0 : yIdx m j 0 ∉ P0 := fun h => Finset.disjoint_left.mp hp.1 h (hsub1 h0)
    simp [hn1, hn0]

/-- **Lemma 22 (Good-Block Structure of Neat Ordered Balanced Partitions):**
If `(P0, P1)` is neat, ordered, and balanced with `|P0| <= |P1|`, then:
1. No matched pair `(x_i, y_i)` lies wholly in `P0`;
2. Every bad block `j notin goodBlocks m P0` places both `X`- and `Y`-blocks inside `P1`;
3. Every good block `j in goodBlocks m P0` places `X`- and `Y`-blocks on opposite sides;
4. `P0.card = 4 * (goodBlocks m P0).card`, whence `2 * m <= 3 * (goodBlocks m P0).card`. -/
theorem lemma22_neat_good_coords {m : ℕ} {P0 P1 : Finset (Fin (2 * (4 * m)))}
    (hneat : IsNeat m P0 P1) (hord : IsOrderedPartition (4 * m) P0 P1)
    (hbal : IsBalancedPartition (4 * m) P0 P1) (hle : P0.card ≤ P1.card) :
    (∀ i : Fin (4 * m),
      ¬ ((⟨i.val, by omega⟩ : Fin (2 * (4 * m))) ∈ P0 ∧
         (⟨i.val + 4 * m, by omega⟩ : Fin (2 * (4 * m))) ∈ P0)) ∧
    (∀ j : Fin m, j ∉ goodBlocks m P0 →
      (∀ r : Fin 4, xIdx m j r ∈ P1) ∧ (∀ r : Fin 4, yIdx m j r ∈ P1)) ∧
    (∀ j : Fin m, j ∈ goodBlocks m P0 →
      ((∀ r : Fin 4, xIdx m j r ∈ P0) ∧ (∀ r : Fin 4, yIdx m j r ∈ P1)) ∨
      ((∀ r : Fin 4, xIdx m j r ∈ P1) ∧ (∀ r : Fin 4, yIdx m j r ∈ P0))) ∧
    P0.card = 4 * (goodBlocks m P0).card ∧
    2 * m ≤ 3 * (goodBlocks m P0).card := by
  have hsum := hbal.1.card_add
  have hP0_le : P0.card ≤ 4 * m := by omega
  have hno_both : ∀ i : Fin (4 * m),
      ¬ ((⟨i.val, by omega⟩ : Fin (2 * (4 * m))) ∈ P0 ∧
         (⟨i.val + 4 * m, by omega⟩ : Fin (2 * (4 * m))) ∈ P0) := by
    intro i ⟨hx, hy⟩
    obtain ⟨_, a, b, hab, hb, hor⟩ := hord
    rcases hor with rfl | hP1
    · have hcard := intervalSet_card hab hb
      rw [mem_intervalSet] at hx hy
      dsimp at hx hy
      omega
    · have hP1_card : P1.card = b - a := by rw [hP1]; exact intervalSet_card hab hb
      have hx1 : (⟨i.val, by omega⟩ : Fin (2 * (4 * m))) ∉ P1 :=
        fun h => Finset.disjoint_left.mp hbal.1.1 hx h
      have hy1 : (⟨i.val + 4 * m, by omega⟩ : Fin (2 * (4 * m))) ∉ P1 :=
        fun h => Finset.disjoint_left.mp hbal.1.1 hy h
      rw [hP1, mem_intervalSet] at hx1 hy1
      dsimp at hx1 hy1
      omega
  have hbad : ∀ j : Fin m, j ∉ goodBlocks m P0 →
      (∀ r : Fin 4, xIdx m j r ∈ P1) ∧ (∀ r : Fin 4, yIdx m j r ∈ P1) := by
    intro j hnot
    simp only [goodBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hnb : ¬ (xIdx m j 0 ∈ P0 ∧ yIdx m j 0 ∈ P0) := by
      have h := hno_both ⟨4 * j.val, by omega⟩
      simpa [xIdx, yIdx, Nat.add_comm] using h
    have hnx0 : xIdx m j 0 ∉ P0 := by tauto
    have hny0 : yIdx m j 0 ∉ P0 := by tauto
    refine ⟨fun r => (hbal.1.mem_right_iff _).mpr ?_, fun r => (hbal.1.mem_right_iff _).mpr ?_⟩
    · rwa [neat_xIdx_mem_iff hbal.1 hneat j r]
    · rwa [neat_yIdx_mem_iff hbal.1 hneat j r]
  have hgood : ∀ j : Fin m, j ∈ goodBlocks m P0 →
      ((∀ r : Fin 4, xIdx m j r ∈ P0) ∧ (∀ r : Fin 4, yIdx m j r ∈ P1)) ∨
      ((∀ r : Fin 4, xIdx m j r ∈ P1) ∧ (∀ r : Fin 4, yIdx m j r ∈ P0)) := by
    intro j hj
    have hiff : xIdx m j 0 ∈ P0 ↔ yIdx m j 0 ∉ P0 := (Finset.mem_filter.mp hj).2
    by_cases hx : xIdx m j 0 ∈ P0
    · left
      have hny : yIdx m j 0 ∉ P0 := hiff.mp hx
      exact ⟨fun r => (neat_xIdx_mem_iff hbal.1 hneat j r).mpr hx,
        fun r => (hbal.1.mem_right_iff _).mpr (by rwa [neat_yIdx_mem_iff hbal.1 hneat j r])⟩
    · right
      have hy : yIdx m j 0 ∈ P0 := by
        by_contra hny; exact hx (hiff.mpr hny)
      exact ⟨fun r => (hbal.1.mem_right_iff _).mpr (by rwa [neat_xIdx_mem_iff hbal.1 hneat j r]),
        fun r => (neat_yIdx_mem_iff hbal.1 hneat j r).mpr hy⟩
  have hcard : P0.card = 4 * (goodBlocks m P0).card := by
    have hbij : P0.card = ((goodBlocks m P0) ×ˢ (Finset.univ : Finset (Fin 4))).card := by
      refine Finset.card_bij
        (fun p _ => (⟨(p.val % (4 * m)) / 4, by
            have := p.isLt
            have hmod_lt : p.val % (4 * m) < 4 * m := Nat.mod_lt p.val (by omega)
            omega⟩,
          ⟨p.val % 4, Nat.mod_lt _ (by omega)⟩))
        ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_univ _⟩
        set j : Fin m := ⟨(p.val % (4 * m)) / 4, by
          have := p.isLt
          have hmod_lt : p.val % (4 * m) < 4 * m := Nat.mod_lt p.val (by omega)
          omega⟩
        set r : Fin 4 := ⟨p.val % 4, Nat.mod_lt _ (by omega)⟩
        by_contra hnot
        have hb := hbad j hnot
        by_cases hlt : p.val < 4 * m
        · have hp_eq : p = xIdx m j r := Fin.ext (by
            simp only [xIdx, j, r, Nat.mod_eq_of_lt hlt]; omega)
          exact Finset.disjoint_left.mp hbal.1.1 hp (hp_eq ▸ hb.1 r)
        · have hp_eq : p = yIdx m j r := Fin.ext (by
            have hmod : p.val % (4 * m) = p.val - 4 * m := by
              have := p.isLt
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            simp only [yIdx, j, r, hmod]; omega)
          exact Finset.disjoint_left.mp hbal.1.1 hp (hp_eq ▸ hb.2 r)
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hj := congrArg (fun q => q.1.val) hEq
        have hr := congrArg (fun q => q.2.val) hEq
        dsimp only at hj hr
        have hm1 : (p₁.val % (4 * m)) % 4 = p₁.val % 4 := Nat.mod_mod_of_dvd p₁.val ⟨m, rfl⟩
        have hm2 : (p₂.val % (4 * m)) % 4 = p₂.val % 4 := Nat.mod_mod_of_dvd p₂.val ⟨m, rfl⟩
        have hmod_eq : p₁.val % (4 * m) = p₂.val % (4 * m) := by omega
        by_cases h1 : p₁.val < 4 * m <;> by_cases h2 : p₂.val < 4 * m
        · exact Fin.ext (by
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; exact hmod_eq)
        · exfalso
          have hmod2 : p₂.val % (4 * m) = p₂.val - 4 * m := by
            have h := Nat.add_mod_right (p₂.val - 4 * m) (4 * m)
            have h' : (p₂.val - 4 * m) + 4 * m = p₂.val := by omega
            rw [h'] at h; rw [h, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt h1, hmod2] at hmod_eq
          exact hno_both ⟨p₁.val, h1⟩
            ⟨by convert hp₁, by convert hp₂ using 1; exact Fin.ext (by dsimp; omega)⟩
        · exfalso
          have hmod1 : p₁.val % (4 * m) = p₁.val - 4 * m := by
            have h := Nat.add_mod_right (p₁.val - 4 * m) (4 * m)
            have h' : (p₁.val - 4 * m) + 4 * m = p₁.val := by omega
            rw [h'] at h; rw [h, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, Nat.mod_eq_of_lt h2] at hmod_eq
          exact hno_both ⟨p₂.val, h2⟩
            ⟨by convert hp₂, by convert hp₁ using 1; exact Fin.ext (by dsimp; omega)⟩
        · have hmod1 : p₁.val % (4 * m) = p₁.val - 4 * m := by
            have h := Nat.add_mod_right (p₁.val - 4 * m) (4 * m)
            have h' : (p₁.val - 4 * m) + 4 * m = p₁.val := by omega
            rw [h'] at h; rw [h, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : p₂.val % (4 * m) = p₂.val - 4 * m := by
            have h := Nat.add_mod_right (p₂.val - 4 * m) (4 * m)
            have h' : (p₂.val - 4 * m) + 4 * m = p₂.val := by omega
            rw [h'] at h; rw [h, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, hmod2] at hmod_eq
          exact Fin.ext (by omega)
      · rintro ⟨j, r⟩ hjr
        have hj := (Finset.mem_product.mp hjr).1
        rcases hgood j hj with ⟨hx0, _⟩ | ⟨_, hy0⟩
        · refine ⟨xIdx m j r, hx0 r, Prod.ext ?_ ?_⟩
          · apply Fin.ext; simp only [xIdx]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · apply Fin.ext; simp only [xIdx]; omega
        · refine ⟨yIdx m j r, hy0 r, Prod.ext ?_ ?_⟩
          · apply Fin.ext; simp only [yIdx]
            have hmod : (4 * m + 4 * j.val + r.val) % (4 * m) = 4 * j.val + r.val := by
              have h1 : 4 * m + 4 * j.val + r.val = (4 * j.val + r.val) + 4 * m := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
          · apply Fin.ext; simp only [yIdx]; omega
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hlo := hbal.2.1
  exact ⟨hno_both, hbad, hgood, hcard, by omega⟩

/-- **Lemma 23 (Neat Balanced Rectangle Discrepancy):**
For every neat, ordered, balanced partition `(P0, P1)` of `Fin (2 * (4 * m))` and every
`(P0, P1)`-set rectangle `R`, `||R cap A| - |R cap B||^3 <= 2^(10 * m)` (exact integer form of
`||R cap A| - |R cap B|| <= 2^(10m / 3)`). -/
theorem lemma23_neat_balanced_discrep {m : ℕ} {P0 P1 : Finset (Fin (2 * (4 * m)))}
    (hneat : IsNeat m P0 P1) (hord : IsOrderedPartition (4 * m) P0 P1)
    (hbal : IsBalancedPartition (4 * m) P0 P1)
    {R : Finset (Finset (Fin (2 * (4 * m))))} (hR : IsSetRect (4 * m) P0 P1 R) :
    (((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)).natAbs ^ 3 ≤ 2 ^ (10 * m) := by
  have hmain : ∀ {Q0 Q1 : Finset (Fin (2 * (4 * m)))},
      IsNeat m Q0 Q1 → IsOrderedPartition (4 * m) Q0 Q1 → IsBalancedPartition (4 * m) Q0 Q1 →
      IsSetRect (4 * m) Q0 Q1 R → Q0.card ≤ Q1.card →
      (((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)).natAbs ^ 3 ≤ 2 ^ (10 * m) := by
    intro Q0 Q1 hnt ho hb hrect hle
    obtain ⟨S, T, _, _, hRmem⟩ := hrect
    obtain ⟨_, hbad, hgood, _, hgood_lo⟩ := lemma22_neat_good_coords hnt ho hb hle
    let Gb : Finset (Fin m) := goodBlocks m Q0
    let Bb : Finset (Fin m) := Finset.univ \ Gb
    let m' : ℕ := Gb.card
    let b : ℕ := Bb.card
    have hmb : m' + b = m := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) Gb
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
      change b + m' = m at h1
      omega
    let eG : Fin m' ≃ { j : Fin m // j ∈ Gb } := (Fintype.equivFinOfCardEq (Fintype.card_coe Gb)).symm
    let eB : Fin b ≃ { j : Fin m // j ∈ Bb } := (Fintype.equivFinOfCardEq (Fintype.card_coe Bb)).symm
    let xIn0 : Fin m' → Bool := fun i => decide (xIdx m (eG i).1 0 ∈ Q0)
    have hxIn0_spec : ∀ i : Fin m',
        (xIn0 i = true → (∀ r, xIdx m (eG i).1 r ∈ Q0) ∧ (∀ r, yIdx m (eG i).1 r ∈ Q1)) ∧
        (xIn0 i = false → (∀ r, xIdx m (eG i).1 r ∈ Q1) ∧ (∀ r, yIdx m (eG i).1 r ∈ Q0)) := by
      intro i
      rcases hgood (eG i).1 (eG i).2 with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
      · have ht : xIn0 i = true := by simp [xIn0, hx0 0]
        exact ⟨fun _ => ⟨hx0, hy1⟩, (fun h => by rw [ht] at h; cases h)⟩
      · have hf : xIn0 i = false := by
          simp only [xIn0, decide_eq_false_iff_not]
          exact fun h0 => Finset.disjoint_left.mp hb.1.1 h0 (hx1 0)
        exact ⟨(fun h => by rw [hf] at h; cases h), fun _ => ⟨hx1, hy0⟩⟩
    -- Equivalence splitting `(f, g)` into `(bad, (good0, good1))` where `good0` is on the
    -- `Q0`-side and `good1` is on the `Q1`-side.
    let splitEquiv :
        ((Fin m → Fin 4) × (Fin m → Fin 4)) ≃
        (((Fin b → Fin 4) × (Fin b → Fin 4)) × ((Fin m' → Fin 4) × (Fin m' → Fin 4))) :=
      { toFun := fun p =>
          ((fun k => p.1 (eB k).1, fun k => p.2 (eB k).1),
           (fun i => if xIn0 i then p.1 (eG i).1 else p.2 (eG i).1,
            fun i => if xIn0 i then p.2 (eG i).1 else p.1 (eG i).1))
        invFun := fun q =>
          (fun j =>
             if hj : j ∈ Gb then
               let i := eG.symm ⟨j, hj⟩
               if xIn0 i then q.2.1 i else q.2.2 i
             else
               q.1.1 (eB.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩),
           fun j =>
             if hj : j ∈ Gb then
               let i := eG.symm ⟨j, hj⟩
               if xIn0 i then q.2.2 i else q.2.1 i
             else
               q.1.2 (eB.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))
        left_inv := fun ⟨f, g⟩ => by
          apply Prod.ext <;> funext j <;> dsimp only
          · by_cases hj : j ∈ Gb
            · simp only [hj, ↓reduceDIte]
              cases hx : xIn0 (eG.symm ⟨j, hj⟩) <;> simp [eG.apply_symm_apply]
            · simp only [hj, ↓reduceDIte]
              simp
          · by_cases hj : j ∈ Gb
            · simp only [hj, ↓reduceDIte]
              cases hx : xIn0 (eG.symm ⟨j, hj⟩) <;> simp [eG.apply_symm_apply]
            · simp only [hj, ↓reduceDIte]
              simp
        right_inv := fun ⟨⟨bf, bg⟩, ⟨ga, gb⟩⟩ => by
          apply Prod.ext
          · apply Prod.ext <;> funext k <;> dsimp only
            · have hnot : (eB k).1 ∉ Gb := (Finset.mem_sdiff.mp (eB k).2).2
              simp only [hnot, ↓reduceDIte]
              have hsub : (⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ : { j // j ∈ Bb }) = eB k :=
                Subtype.ext rfl
              rw [hsub, eB.symm_apply_apply]
            · have hnot : (eB k).1 ∉ Gb := (Finset.mem_sdiff.mp (eB k).2).2
              simp only [hnot, ↓reduceDIte]
              have hsub : (⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ : { j // j ∈ Bb }) = eB k :=
                Subtype.ext rfl
              rw [hsub, eB.symm_apply_apply]
          · apply Prod.ext <;> funext i <;> dsimp only
            · have hin : (eG i).1 ∈ Gb := (eG i).2
              simp only [hin, ↓reduceDIte]
              have hsub : (⟨(eG i).1, hin⟩ : { j // j ∈ Gb }) = eG i := Subtype.ext rfl
              rw [hsub, eG.symm_apply_apply]
              cases xIn0 i <;> simp
            · have hin : (eG i).1 ∈ Gb := (eG i).2
              simp only [hin, ↓reduceDIte]
              have hsub : (⟨(eG i).1, hin⟩ : { j // j ∈ Gb }) = eG i := Subtype.ext rfl
              rw [hsub, eG.symm_apply_apply]
              cases xIn0 i <;> simp }
    -- Construct the `Q0`-side and `Q1`-side images depending ONLY on `ga` and `(bad, gb)`.
    let toQ0 : (Fin m' → Fin 4) → Finset (Fin (2 * (4 * m))) := fun ga =>
      Finset.univ.image fun i : Fin m' =>
        if xIn0 i then xIdx m (eG i).1 (ga i) else yIdx m (eG i).1 (ga i)
    let toQ1 : ((Fin b → Fin 4) × (Fin b → Fin 4)) → (Fin m' → Fin 4) →
        Finset (Fin (2 * (4 * m))) := fun bad gb =>
      (Finset.univ.image fun k : Fin b => xIdx m (eB k).1 (bad.1 k)) ∪
      (Finset.univ.image fun k : Fin b => yIdx m (eB k).1 (bad.2 k)) ∪
      (Finset.univ.image fun i : Fin m' =>
        if xIn0 i then yIdx m (eG i).1 (gb i) else xIdx m (eG i).1 (gb i))
    have hQ0_inter : ∀ (bad : (Fin b → Fin 4) × (Fin b → Fin 4))
        (ga gb : Fin m' → Fin 4),
        toBlockSet m (splitEquiv.symm (bad, (ga, gb))).1
          (splitEquiv.symm (bad, (ga, gb))).2 ∩ Q0 = toQ0 ga := by
      intro bad ga gb
      set p := splitEquiv.symm (bad, (ga, gb))
      ext u
      simp only [Finset.mem_inter, toBlockSet, toQ0, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩ | ⟨j, rfl⟩, hu0⟩
        · have hjG : j ∈ Gb := by
            by_contra hnot
            exact Finset.disjoint_left.mp hb.1.1 hu0 ((hbad j hnot).1 _)
          let i := eG.symm ⟨j, hjG⟩
          have heGi : (eG i).1 = j := congrArg Subtype.val (eG.apply_symm_apply ⟨j, hjG⟩)
          refine ⟨i, ?_⟩
          cases hx : xIn0 i
          · exfalso
            have hx1 : xIdx m j (p.1 j) ∈ Q1 := heGi ▸ ((hxIn0_spec i).2 hx).1 _
            exact Finset.disjoint_left.mp hb.1.1 hu0 hx1
          · simp only [↓reduceIte, heGi]
            congr 1
            simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte]
            change ga i = if xIn0 i then ga i else gb i
            simp [hx]
        · have hjG : j ∈ Gb := by
            by_contra hnot
            exact Finset.disjoint_left.mp hb.1.1 hu0 ((hbad j hnot).2 _)
          let i := eG.symm ⟨j, hjG⟩
          have heGi : (eG i).1 = j := congrArg Subtype.val (eG.apply_symm_apply ⟨j, hjG⟩)
          refine ⟨i, ?_⟩
          cases hx : xIn0 i
          · simp only [Bool.false_eq_true, ↓reduceIte, heGi]
            congr 1
            simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte]
            change ga i = if xIn0 i then gb i else ga i
            simp [hx]
          · exfalso
            have hy1 : yIdx m j (p.2 j) ∈ Q1 := heGi ▸ ((hxIn0_spec i).1 hx).2 _
            exact Finset.disjoint_left.mp hb.1.1 hu0 hy1
      · rintro ⟨i, rfl⟩
        have hjG : (eG i).1 ∈ Gb := (eG i).2
        have hsym : eG.symm ⟨(eG i).1, hjG⟩ = i := by
          have : (⟨(eG i).1, hjG⟩ : { j // j ∈ Gb }) = eG i := Subtype.ext rfl
          rw [this, eG.symm_apply_apply]
        cases hx : xIn0 i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inr ⟨(eG i).1, ?_⟩, ((hxIn0_spec i).2 hx).2 _⟩
          congr 1
          simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte, hsym, hx,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          refine ⟨Or.inl ⟨(eG i).1, ?_⟩, ((hxIn0_spec i).1 hx).1 _⟩
          congr 1
          simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte, hsym, hx, ↓reduceIte]
    have hQ1_inter : ∀ (bad : (Fin b → Fin 4) × (Fin b → Fin 4))
        (ga gb : Fin m' → Fin 4),
        toBlockSet m (splitEquiv.symm (bad, (ga, gb))).1
          (splitEquiv.symm (bad, (ga, gb))).2 ∩ Q1 = toQ1 bad gb := by
      intro bad ga gb
      set p := splitEquiv.symm (bad, (ga, gb))
      ext u
      simp only [Finset.mem_inter, toBlockSet, toQ1, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩ | ⟨j, rfl⟩, hu1⟩
        · by_cases hjG : j ∈ Gb
          · right
            let i := eG.symm ⟨j, hjG⟩
            have heGi : (eG i).1 = j := congrArg Subtype.val (eG.apply_symm_apply ⟨j, hjG⟩)
            refine ⟨i, ?_⟩
            cases hx : xIn0 i
            · simp only [Bool.false_eq_true, ↓reduceIte, heGi]
              congr 1
              simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte]
              change gb i = if xIn0 i then ga i else gb i
              simp [hx]
            · exfalso
              have hx0 : xIdx m j (p.1 j) ∈ Q0 := heGi ▸ ((hxIn0_spec i).1 hx).1 _
              exact Finset.disjoint_left.mp hb.1.1 hx0 hu1
          · left; left
            let k := eB.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjG⟩⟩
            have heBk : (eB k).1 = j :=
              congrArg Subtype.val (eB.apply_symm_apply ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjG⟩⟩)
            refine ⟨k, ?_⟩
            simp only [heBk]
            congr 1
            simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte]
            rfl
        · by_cases hjG : j ∈ Gb
          · right
            let i := eG.symm ⟨j, hjG⟩
            have heGi : (eG i).1 = j := congrArg Subtype.val (eG.apply_symm_apply ⟨j, hjG⟩)
            refine ⟨i, ?_⟩
            cases hx : xIn0 i
            · exfalso
              have hy0 : yIdx m j (p.2 j) ∈ Q0 := heGi ▸ ((hxIn0_spec i).2 hx).2 _
              exact Finset.disjoint_left.mp hb.1.1 hy0 hu1
            · simp only [↓reduceIte, heGi]
              congr 1
              simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte]
              change gb i = if xIn0 i then gb i else ga i
              simp [hx]
          · left; right
            let k := eB.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjG⟩⟩
            have heBk : (eB k).1 = j :=
              congrArg Subtype.val (eB.apply_symm_apply ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjG⟩⟩)
            refine ⟨k, ?_⟩
            simp only [heBk]
            congr 1
            simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte]
            rfl
      · rintro ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨i, rfl⟩)
        · have hjB : (eB k).1 ∉ Gb := (Finset.mem_sdiff.mp (eB k).2).2
          have hsym : eB.symm ⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ = k := by
            have : (⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ : { j // j ∈ Bb }) = eB k :=
              Subtype.ext rfl
            rw [this, eB.symm_apply_apply]
          refine ⟨Or.inl ⟨(eB k).1, ?_⟩, (hbad (eB k).1 hjB).1 _⟩
          congr 1
          simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjB, ↓reduceDIte, hsym]
        · have hjB : (eB k).1 ∉ Gb := (Finset.mem_sdiff.mp (eB k).2).2
          have hsym : eB.symm ⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ = k := by
            have : (⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ : { j // j ∈ Bb }) = eB k :=
              Subtype.ext rfl
            rw [this, eB.symm_apply_apply]
          refine ⟨Or.inr ⟨(eB k).1, ?_⟩, (hbad (eB k).1 hjB).2 _⟩
          congr 1
          simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjB, ↓reduceDIte, hsym]
        · have hjG : (eG i).1 ∈ Gb := (eG i).2
          have hsym : eG.symm ⟨(eG i).1, hjG⟩ = i := by
            have : (⟨(eG i).1, hjG⟩ : { j // j ∈ Gb }) = eG i := Subtype.ext rfl
            rw [this, eG.symm_apply_apply]
          cases hx : xIn0 i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨Or.inl ⟨(eG i).1, ?_⟩, ((hxIn0_spec i).2 hx).1 _⟩
            congr 1
            simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte, hsym, hx,
              Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
            refine ⟨Or.inr ⟨(eG i).1, ?_⟩, ((hxIn0_spec i).1 hx).2 _⟩
            congr 1
            simp only [p, splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte, hsym, hx, ↓reduceIte]
    -- Factor `blockSign` into `bad`-part and `good`-part.
    have hsign_fac : ∀ (bad : (Fin b → Fin 4) × (Fin b → Fin 4)) (ga gb : Fin m' → Fin 4),
        blockSign (splitEquiv.symm (bad, (ga, gb))).1 (splitEquiv.symm (bad, (ga, gb))).2 =
          blockSign bad.1 bad.2 * blockSign ga gb := by
      intro bad ga gb
      unfold blockSign
      have hun : (Finset.univ : Finset (Fin m)) = Gb ∪ Bb := by
        ext j; simp [Bb]
      have hdisj : Disjoint Gb Bb := Finset.disjoint_sdiff
      rw [hun, Finset.prod_union hdisj, mul_comm]
      congr 1
      · refine (Finset.prod_bij (fun (k : Fin b) _ => (eB k).1)
            (fun k _ => (eB k).2)
            (fun k₁ _ k₂ _ h => eB.injective (Subtype.ext h))
            (fun j hj => ⟨eB.symm ⟨j, hj⟩, Finset.mem_univ _, congrArg Subtype.val (eB.apply_symm_apply ⟨j, hj⟩)⟩)
            ?_).symm
        intro k _
        have hjB : (eB k).1 ∉ Gb := (Finset.mem_sdiff.mp (eB k).2).2
        have hsym : eB.symm ⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ = k := by
          have : (⟨(eB k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩⟩ : { j // j ∈ Bb }) = eB k :=
            Subtype.ext rfl
          rw [this, eB.symm_apply_apply]
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, hjB, ↓reduceDIte, hsym]
      · refine (Finset.prod_bij (fun (i : Fin m') _ => (eG i).1)
            (fun i _ => (eG i).2)
            (fun i₁ _ i₂ _ h => eG.injective (Subtype.ext h))
            (fun j hj => ⟨eG.symm ⟨j, hj⟩, Finset.mem_univ _, congrArg Subtype.val (eG.apply_symm_apply ⟨j, hj⟩)⟩)
            ?_).symm
        intro i _
        have hjG : (eG i).1 ∈ Gb := (eG i).2
        have hsym : eG.symm ⟨(eG i).1, hjG⟩ = i := by
          have : (⟨(eG i).1, hjG⟩ : { j // j ∈ Gb }) = eG i := Subtype.ext rfl
          rw [this, eG.symm_apply_apply]
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, hjG, ↓reduceDIte, hsym, coordSign]
        by_cases hx : xIn0 i = true <;> simp [hx, eq_comm]
    -- Bound the full signed sum via triangle inequality over `bad` + `abs_blockDiscrep_le` on `m'`.
    let Sgood : Finset (Fin m' → Fin 4) := Finset.univ.filter fun ga => toQ0 ga ∈ S
    let Tgood : ((Fin b → Fin 4) × (Fin b → Fin 4)) → Finset (Fin m' → Fin 4) :=
      fun bad => Finset.univ.filter fun gb => toQ1 bad gb ∈ T
    have hsum_eq :
        ((R ∩ setB m).card : ℤ) - ((R ∩ setA m).card : ℤ) =
          ∑ bad : (Fin b → Fin 4) × (Fin b → Fin 4),
            blockSign bad.1 bad.2 * blockDiscrep Sgood (Tgood bad) := by
      rw [rect_setB_sub_setA_eq_sum, Finset.sum_filter]
      rw [← Fintype.sum_equiv splitEquiv.symm
        (fun q => if toBlockSet m (splitEquiv.symm q).1 (splitEquiv.symm q).2 ∈ R then
          blockSign (splitEquiv.symm q).1 (splitEquiv.symm q).2 else (0 : ℤ))
        (fun p => if toBlockSet m p.1 p.2 ∈ R then blockSign p.1 p.2 else (0 : ℤ))
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bad _ => ?_
      have hinner :
          (∑ gg : (Fin m' → Fin 4) × (Fin m' → Fin 4),
            if toBlockSet m (splitEquiv.symm (bad, gg)).1 (splitEquiv.symm (bad, gg)).2 ∈ R then
              blockSign (splitEquiv.symm (bad, gg)).1 (splitEquiv.symm (bad, gg)).2 else (0 : ℤ)) =
          blockSign bad.1 bad.2 * blockDiscrep Sgood (Tgood bad) := by
        have hcond : ∀ gg : (Fin m' → Fin 4) × (Fin m' → Fin 4),
            (toBlockSet m (splitEquiv.symm (bad, gg)).1 (splitEquiv.symm (bad, gg)).2 ∈ R) ↔
              (gg.1 ∈ Sgood ∧ gg.2 ∈ Tgood bad) := by
          intro gg
          rw [hRmem, hQ0_inter bad gg.1 gg.2, hQ1_inter bad gg.1 gg.2]
          simp [Sgood, Tgood]
        calc _ = ∑ gg : (Fin m' → Fin 4) × (Fin m' → Fin 4),
                if gg.1 ∈ Sgood ∧ gg.2 ∈ Tgood bad then
                  blockSign bad.1 bad.2 * blockSign gg.1 gg.2 else (0 : ℤ) := by
              refine Finset.sum_congr rfl fun gg _ => ?_
              rw [if_congr (hcond gg) rfl rfl, hsign_fac bad gg.1 gg.2]
          _ = ∑ gg ∈ Sgood ×ˢ Tgood bad, blockSign bad.1 bad.2 * blockSign gg.1 gg.2 := by
              rw [← Finset.sum_filter]
              congr 1; ext gg; simp
          _ = blockSign bad.1 bad.2 * ∑ gg ∈ Sgood ×ˢ Tgood bad, blockSign gg.1 gg.2 :=
              (Finset.mul_sum ..).symm
          _ = blockSign bad.1 bad.2 * blockDiscrep Sgood (Tgood bad) := by
              congr 1
              unfold blockDiscrep
              exact Finset.sum_product Sgood (Tgood bad) (fun q => blockSign q.1 q.2)
      exact hinner
    have habs_le : |((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)| ≤ (2 : ℤ) ^ (4 * m - m') := by
      rw [abs_sub_comm, hsum_eq]
      have hbad_sign : ∀ bad : (Fin b → Fin 4) × (Fin b → Fin 4),
          |blockSign bad.1 bad.2| = 1 := by
        intro bad
        rw [blockSign_eq_ite]
        split_ifs <;> norm_num
      have hcard_bad : (Fintype.card ((Fin b → Fin 4) × (Fin b → Fin 4)) : ℤ) = (2 : ℤ) ^ (4 * b) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        have h1 : (4 : ℕ) ^ b * 4 ^ b = 2 ^ (4 * b) := by
          calc 4 ^ b * 4 ^ b = (4 * 4) ^ b := (Nat.mul_pow 4 4 b).symm
            _ = (2 ^ 4) ^ b := by norm_num
            _ = 2 ^ (4 * b) := (Nat.pow_mul 2 4 b).symm
        exact_mod_cast h1
      have hpow_eq : (2 : ℤ) ^ (4 * b) * (2 : ℤ) ^ (3 * m') = (2 : ℤ) ^ (4 * m - m') := by
        rw [← pow_add]
        congr 1; omega
      calc |∑ bad : (Fin b → Fin 4) × (Fin b → Fin 4),
              blockSign bad.1 bad.2 * blockDiscrep Sgood (Tgood bad)|
          ≤ ∑ bad : (Fin b → Fin 4) × (Fin b → Fin 4),
              |blockSign bad.1 bad.2 * blockDiscrep Sgood (Tgood bad)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _bad : (Fin b → Fin 4) × (Fin b → Fin 4), (2 : ℤ) ^ (3 * m') := by
            refine Finset.sum_le_sum fun bad _ => ?_
            rw [abs_mul, hbad_sign bad, one_mul]
            exact abs_blockDiscrep_le Sgood (Tgood bad)
        _ = (Fintype.card ((Fin b → Fin 4) × (Fin b → Fin 4)) : ℤ) * (2 : ℤ) ^ (3 * m') := by
            simp
        _ = (2 : ℤ) ^ (4 * m - m') := by rw [hcard_bad, hpow_eq]
    have hnat : (((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)).natAbs ≤ 2 ^ (4 * m - m') := by
      have h1 : ((((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)).natAbs : ℤ) ≤
          ((2 ^ (4 * m - m') : ℕ) : ℤ) := by
        simpa [Int.natCast_natAbs] using habs_le
      exact_mod_cast h1
    have hm'_lo : 2 * m ≤ 3 * m' := hgood_lo
    calc (((R ∩ setA m).card : ℤ) - ((R ∩ setB m).card : ℤ)).natAbs ^ 3
        ≤ (2 ^ (4 * m - m')) ^ 3 := Nat.pow_le_pow_left hnat 3
      _ = 2 ^ ((4 * m - m') * 3) := (Nat.pow_mul 2 (4 * m - m') 3).symm
      _ ≤ 2 ^ (10 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hcmp : P0.card ≤ P1.card
  · exact hmain hneat hord hbal hR hcmp
  · exact hmain hneat.symm hord.symm hbal.symm hR.symm (by omega)

/-! ## Section 3: Proposition 16 (Divisible-by-4 and General `n = 4 * t + a`, `MVS25-E3`) -/

/-- Helper bounding `(sum x_i)^3 <= k^3 * C` whenever each term satisfies `x_i^3 <= C`. -/
private theorem sum_cube_le_of_each_cube_le {α : Type} (s : Finset α) (f : α → ℕ) (C : ℕ)
    (h : ∀ i ∈ s, (f i) ^ 3 ≤ C) :
    (∑ i ∈ s, f i) ^ 3 ≤ s.card ^ 3 * C := by
  by_cases hne : s.Nonempty
  · let M := s.sup' hne f
    have hM_le : ∀ i ∈ s, f i ≤ M := fun i hi => Finset.le_sup' f hi
    obtain ⟨i₀, hi₀, hi₀eq⟩ := Finset.exists_mem_eq_sup' hne f
    have hM3 : M ^ 3 ≤ C := by rw [show M = f i₀ from hi₀eq]; exact h i₀ hi₀
    have hsum : ∑ i ∈ s, f i ≤ s.card * M := by
      calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hM_le
        _ = s.card * M := by simp
    calc (∑ i ∈ s, f i) ^ 3 ≤ (s.card * M) ^ 3 := Nat.pow_le_pow_left hsum 3
      _ = s.card ^ 3 * M ^ 3 := mul_pow ..
      _ ≤ s.card ^ 3 * C := Nat.mul_le_mul_left _ hM3
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- FlatMap concatenation preserves disjointness and cover properties for list covers. -/
private theorem flatMap_disjoint_cover {α : Type} [DecidableEq α]
    (L : Finset α) (Rs : List (Finset α))
    (hcov : ∀ x, x ∈ L ↔ ∃ R ∈ Rs, x ∈ R)
    (hdisj : ∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j])
    (K : ℕ) (P : Finset α → Prop)
    (hsplit : ∀ R ∈ Rs, ∃ Ts : List (Finset α),
      Ts.length ≤ K ∧
      (∀ T ∈ Ts, P T) ∧
      (∀ x, x ∈ R ↔ ∃ T ∈ Ts, x ∈ T) ∧
      (∀ i j : Fin Ts.length, i ≠ j → Disjoint Ts[i] Ts[j])) :
    ∃ Ts : List (Finset α),
      Ts.length ≤ K * Rs.length ∧
      (∀ T ∈ Ts, P T) ∧
      (∀ x, x ∈ L ↔ ∃ T ∈ Ts, x ∈ T) ∧
      (∀ i j : Fin Ts.length, i ≠ j → Disjoint Ts[i] Ts[j]) := by
  -- Build by induction on `Rs` (generalizing `L` via the union of `Rs`).
  have hind : ∀ (As : List (Finset α)),
      (∀ i j : Fin As.length, i ≠ j → Disjoint As[i] As[j]) →
      (∀ R ∈ As, ∃ Ts : List (Finset α),
        Ts.length ≤ K ∧ (∀ T ∈ Ts, P T) ∧ (∀ x, x ∈ R ↔ ∃ T ∈ Ts, x ∈ T) ∧
        (∀ i j : Fin Ts.length, i ≠ j → Disjoint Ts[i] Ts[j])) →
      ∃ Ts : List (Finset α),
        Ts.length ≤ K * As.length ∧
        (∀ T ∈ Ts, P T) ∧
        (∀ x, (∃ R ∈ As, x ∈ R) ↔ ∃ T ∈ Ts, x ∈ T) ∧
        (∀ i j : Fin Ts.length, i ≠ j → Disjoint Ts[i] Ts[j]) := by
    intro As
    induction As with
    | nil =>
        intro _ _
        exact ⟨[], by simp, (fun _ h => by cases h), by simp, fun i => Fin.elim0 i⟩
    | cons R tl ih =>
        intro hdisjA hspA
        obtain ⟨Ts1, hlen1, hP1, hcov1, hdisj1⟩ := hspA R (List.mem_cons_self ..)
        have hdisj_tl : ∀ i j : Fin tl.length, i ≠ j → Disjoint tl[i] tl[j] := by
          intro i j hne
          exact hdisjA i.succ j.succ (fun h => hne (Fin.succ_inj.mp h))
        obtain ⟨Ts2, hlen2, hP2, hcov2, hdisj2⟩ :=
          ih hdisj_tl (fun R' hR' => hspA R' (List.mem_cons_of_mem R hR'))
        refine ⟨Ts1 ++ Ts2, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_cons, Nat.mul_succ]; omega
        · intro T hT
          rcases List.mem_append.mp hT with h1 | h2
          · exact hP1 T h1
          · exact hP2 T h2
        · intro x
          simp only [List.mem_cons, List.mem_append]
          constructor
          · rintro ⟨R', rfl | hR', hx⟩
            · obtain ⟨T, hT, hxT⟩ := (hcov1 x).mp hx
              exact ⟨T, Or.inl hT, hxT⟩
            · obtain ⟨T, hT, hxT⟩ := (hcov2 x).mp ⟨R', hR', hx⟩
              exact ⟨T, Or.inr hT, hxT⟩
          · rintro ⟨T, h1 | h2, hxT⟩
            · exact ⟨R, Or.inl rfl, (hcov1 x).mpr ⟨T, h1, hxT⟩⟩
            · obtain ⟨R', hR', hxR'⟩ := (hcov2 x).mpr ⟨T, h2, hxT⟩
              exact ⟨R', Or.inr hR', hxR'⟩
        · intro i j hne
          rw [Finset.disjoint_left]
          intro x hxi hxj
          simp only [Fin.getElem_fin] at hxi hxj
          have hi_lt : i.val < Ts1.length + Ts2.length := by simpa [List.length_append] using i.isLt
          have hj_lt : j.val < Ts1.length + Ts2.length := by simpa [List.length_append] using j.isLt
          by_cases hi : i.val < Ts1.length <;> by_cases hj : j.val < Ts1.length
          · rw [List.getElem_append_left hi] at hxi
            rw [List.getElem_append_left hj] at hxj
            have hne' : (⟨i.val, hi⟩ : Fin Ts1.length) ≠ ⟨j.val, hj⟩ :=
              fun h => hne (Fin.ext (congrArg (Fin.val : Fin Ts1.length → ℕ) h))
            exact Finset.disjoint_left.mp (hdisj1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne') hxi hxj
          · rw [List.getElem_append_left hi] at hxi
            have hj2 : j.val - Ts1.length < Ts2.length := by omega
            rw [List.getElem_append_right (by omega)] at hxj
            have hxR : x ∈ R := (hcov1 x).mpr ⟨Ts1[i.val], List.getElem_mem .., hxi⟩
            obtain ⟨R', hR', hxR'⟩ :=
              (hcov2 x).mpr ⟨Ts2[j.val - Ts1.length], List.getElem_mem .., hxj⟩
            obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hR'
            exact Finset.disjoint_left.mp
              (hdisjA ⟨0, by simp⟩ k.succ (Fin.succ_ne_zero k).symm) hxR hxR'
          · have hi2 : i.val - Ts1.length < Ts2.length := by omega
            rw [List.getElem_append_right (by omega)] at hxi
            rw [List.getElem_append_left hj] at hxj
            have hxR : x ∈ R := (hcov1 x).mpr ⟨Ts1[j.val], List.getElem_mem .., hxj⟩
            obtain ⟨R', hR', hxR'⟩ :=
              (hcov2 x).mpr ⟨Ts2[i.val - Ts1.length], List.getElem_mem .., hxi⟩
            obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hR'
            exact Finset.disjoint_left.mp
              (hdisjA ⟨0, by simp⟩ k.succ (Fin.succ_ne_zero k).symm) hxR hxR'
          · have hi2 : i.val - Ts1.length < Ts2.length := by omega
            have hj2 : j.val - Ts1.length < Ts2.length := by omega
            rw [List.getElem_append_right (by omega)] at hxi
            rw [List.getElem_append_right (by omega)] at hxj
            have hne' : (⟨i.val - Ts1.length, hi2⟩ : Fin Ts2.length) ≠ ⟨j.val - Ts1.length, hj2⟩ :=
              fun h => hne (Fin.ext (by
                have := congrArg (Fin.val : Fin Ts2.length → ℕ) h; dsimp at this; omega))
            exact Finset.disjoint_left.mp
              (hdisj2 ⟨i.val - Ts1.length, hi2⟩ ⟨j.val - Ts1.length, hj2⟩ hne') hxi hxj
  obtain ⟨Ts, hlen, hP, hcov', hdisj'⟩ := hind Rs hdisj hsplit
  exact ⟨Ts, hlen, hP, fun x => (hcov x).trans (hcov' x), hdisj'⟩

/-- **Proposition 16 (Divisible-by-4 Case, `m >= 6`, `n = 4 * m >= 24`):**
Every disjoint cover of `mvsSetLang (4 * m)` by balanced ordered set rectangles has length `ell`
satisfying `2^m < (64 * ell)^6`. -/
theorem prop16_div4 {m : ℕ} (hm : 6 ≤ m)
    {Rs : List (Finset (Finset (Fin (2 * (4 * m)))))}
    (hcov : IsDisjointSetCover (4 * m) Rs)
    (hbal : ∀ R ∈ Rs, IsBalancedOrderedSetRect (4 * m) R) :
    2 ^ m < (64 * Rs.length) ^ 6 := by
  let IsNeatBalRect : Finset (Finset (Fin (2 * (4 * m)))) → Prop :=
    fun T => ∃ G0 G1, IsNeat m G0 G1 ∧ IsOrderedPartition (4 * m) G0 G1 ∧
      IsBalancedPartition (4 * m) G0 G1 ∧ IsSetRect (4 * m) G0 G1 T
  obtain ⟨Ts, hlen, hT_neat, hT_cov, hT_disj⟩ :=
    flatMap_disjoint_cover (mvsSetLang (4 * m)) Rs hcov.1 hcov.2 64 IsNeatBalRect fun R hR => by
      obtain ⟨G0, G1, Ts, hnt, ho, hb, hl, hsr, hc, hd⟩ := lemma21_neaten_balanced_rect hm (hbal R hR)
      exact ⟨Ts, hl, fun T hT => ⟨G0, G1, hnt, ho, hb, hsr T hT⟩, hc, hd⟩
  have hA := disjoint_cover_inter_card_sum (mvsSetLang (4 * m)) (setA m) Ts hT_cov hT_disj
  have hB := disjoint_cover_inter_card_sum (mvsSetLang (4 * m)) (setB m) Ts hT_cov hT_disj
  have hdisc_eq :
      (12 : ℤ) ^ m - (8 : ℤ) ^ m =
        ∑ i : Fin Ts.length, (((Ts[i] ∩ setA m).card : ℤ) - ((Ts[i] ∩ setB m).card : ℤ)) := by
    rw [← mvsSetLang_discrep_exact m, hA, hB]
    simp only [Nat.cast_sum, Finset.sum_sub_distrib]
  have hnat_le : 12 ^ m - 8 ^ m ≤
      ∑ i : Fin Ts.length, (((Ts[i] ∩ setA m).card : ℤ) - ((Ts[i] ∩ setB m).card : ℤ)).natAbs := by
    have h812 : 8 ^ m ≤ 12 ^ m := Nat.pow_le_pow_left (by omega) m
    have hint : ((12 ^ m - 8 ^ m : ℕ) : ℤ) ≤
        ((∑ i : Fin Ts.length,
          (((Ts[i] ∩ setA m).card : ℤ) - ((Ts[i] ∩ setB m).card : ℤ)).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sub h812, Nat.cast_sum]
      push_cast
      rw [hdisc_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      exact le_abs_self _
    exact_mod_cast hint
  have hcube : (12 ^ m - 8 ^ m) ^ 3 ≤ Ts.length ^ 3 * 2 ^ (10 * m) := by
    refine Nat.le_trans (Nat.pow_le_pow_left hnat_le 3) ?_
    have hsum3 := sum_cube_le_of_each_cube_le (Finset.univ : Finset (Fin Ts.length))
      (fun i => (((Ts[i] ∩ setA m).card : ℤ) - ((Ts[i] ∩ setB m).card : ℤ)).natAbs)
      (2 ^ (10 * m)) fun i _ => by
        obtain ⟨G0, G1, hnt, ho, hb, hsr⟩ := hT_neat Ts[i] (List.getElem_mem ..)
        exact lemma23_neat_balanced_discrep hnt ho hb hsr
    simpa using hsum3
  have hsix : (12 ^ m - 8 ^ m) ^ 6 ≤ (64 * Rs.length) ^ 6 * 2 ^ (20 * m) := by
    have hlen3 : Ts.length ^ 3 ≤ (64 * Rs.length) ^ 3 := Nat.pow_le_pow_left hlen 3
    have h3' : (12 ^ m - 8 ^ m) ^ 3 ≤ (64 * Rs.length) ^ 3 * 2 ^ (10 * m) :=
      Nat.le_trans hcube (Nat.mul_le_mul_right _ hlen3)
    have hsq := Nat.pow_le_pow_left h3' 2
    have hl : ((12 ^ m - 8 ^ m) ^ 3) ^ 2 = (12 ^ m - 8 ^ m) ^ 6 := by ring
    have hr : ((64 * Rs.length) ^ 3 * 2 ^ (10 * m)) ^ 2 = (64 * Rs.length) ^ 6 * 2 ^ (20 * m) := by
      rw [mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 2; omega
    rwa [hl, hr] at hsq
  have hlb6 : 2 ^ (21 * m) < (12 ^ m - 8 ^ m) ^ 6 := by
    have h2 := lemma18_part2_ineq (by omega : 4 ≤ m)
    have h3 : (2 ^ (7 * m)) ^ 3 < ((12 ^ m - 8 ^ m) ^ 2) ^ 3 :=
      Nat.pow_lt_pow_left h2 (by omega)
    have hl : (2 ^ (7 * m)) ^ 3 = 2 ^ (21 * m) := by rw [← Nat.pow_mul]; congr 1; omega
    have hr : ((12 ^ m - 8 ^ m) ^ 2) ^ 3 = (12 ^ m - 8 ^ m) ^ 6 := by ring
    rwa [hl, hr] at h3
  have hcomb : 2 ^ (21 * m) < (64 * Rs.length) ^ 6 * 2 ^ (20 * m) :=
    Nat.lt_of_lt_of_le hlb6 hsix
  have hlhs : 2 ^ (21 * m) = 2 ^ m * 2 ^ (20 * m) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hlhs] at hcomb
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- Strictly monotone spare-deletion embedding `Fin (2 * (4 * t)) -> Fin (2 * (4 * t + a))`
skipping the `a` trailing `X`-spares and `a` trailing `Y`-spares. -/
def embedSpare (t a : ℕ) : Fin (2 * (4 * t)) ↪ Fin (2 * (4 * t + a)) where
  toFun p := if p.val < 4 * t then ⟨p.val, by omega⟩ else ⟨p.val + a, by omega⟩
  inj' := by
    intro p₁ p₂ h
    dsimp only at h
    split_ifs at h with h1 h2
    · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this)
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)

/-- Exact index value of `embedSpare t a p`. -/
private theorem embedSpare_val (t a : ℕ) (p : Fin (2 * (4 * t))) :
    (embedSpare t a p).val = if p.val < 4 * t then p.val else p.val + a := by
  change (if p.val < 4 * t then (⟨p.val, by omega⟩ : Fin (2 * (4 * t + a)))
    else ⟨p.val + a, by omega⟩).val = _
  split_ifs <;> rfl

/-- `embedSpare t a` is strictly monotone in the underlying `Nat` index. -/
theorem embedSpare_mono (t a : ℕ) {p q : Fin (2 * (4 * t))} (h : p.val ≤ q.val) :
    (embedSpare t a p).val ≤ (embedSpare t a q).val := by
  rw [embedSpare_val, embedSpare_val]
  split_ifs <;> omega

/-- Preimage of an interval under `embedSpare t a` is again an interval of `Fin (2 * (4 * t))`. -/
theorem preimage_intervalSet_embedSpare (t a u v : ℕ) :
    ∃ u' v' : ℕ, u' ≤ v' ∧ v' ≤ 2 * (4 * t) ∧
      (Finset.univ.filter fun p : Fin (2 * (4 * t)) => embedSpare t a p ∈ intervalSet (4 * t + a) u v) =
        intervalSet (4 * t) u' v' := by
  let S : Finset (Fin (2 * (4 * t))) :=
    Finset.univ.filter fun p => embedSpare t a p ∈ intervalSet (4 * t + a) u v
  by_cases hne : S.Nonempty
  · let u' := S.inf' hne Fin.val
    let v' := S.sup' hne Fin.val + 1
    obtain ⟨pu, hpu, hpu_eq⟩ := Finset.exists_mem_eq_inf' hne Fin.val
    obtain ⟨pv, hpv, hpv_eq⟩ := Finset.exists_mem_eq_sup' hne Fin.val
    have huv : u' ≤ v' := by
      have : pu.val ≤ S.sup' hne Fin.val := Finset.le_sup' Fin.val hpu
      have hu_eq : u' = pu.val := hpu_eq
      omega
    have hv_le : v' ≤ 2 * (4 * t) := by
      have := pv.isLt
      have hv_eq : S.sup' hne Fin.val = pv.val := hpv_eq
      omega
    refine ⟨u', v', huv, hv_le, ?_⟩
    change S = intervalSet (4 * t) u' v'
    ext p
    simp only [mem_intervalSet]
    constructor
    · intro hp
      exact ⟨Finset.inf'_le Fin.val hp, by have := Finset.le_sup' Fin.val hp; omega⟩
    · rintro ⟨hlo, hhi⟩
      have hpu_in : u ≤ (embedSpare t a pu).val ∧ (embedSpare t a pu).val < v :=
        mem_intervalSet.mp (Finset.mem_filter.mp hpu).2
      have hpv_in : u ≤ (embedSpare t a pv).val ∧ (embedSpare t a pv).val < v :=
        mem_intervalSet.mp (Finset.mem_filter.mp hpv).2
      have hu_eq : u' = pu.val := hpu_eq
      have hv_eq : S.sup' hne Fin.val = pv.val := hpv_eq
      have hm1 := embedSpare_mono t a (p := pu) (q := p) (by omega)
      have hm2 := embedSpare_mono t a (p := p) (q := pv) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, mem_intervalSet.mpr ⟨by omega, by omega⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
    change S = intervalSet (4 * t) 0 0
    rw [hne]
    ext p; simp

/-- Rebalance an ordered partition `(P0, P1)` of `Fin (2 * (4 * t))` whose size deviates from
`[8t / 3, 16t / 3]` by at most `4` (`t >= 2`), splitting any `(P0, P1)`-rectangle into at most
`16` (`<= 64`) pairwise-disjoint balanced ordered rectangles. -/
theorem rebalance_shifted_rect {t : ℕ} (ht : 2 ≤ t)
    {P0 P1 : Finset (Fin (2 * (4 * t)))}
    (hord : IsOrderedPartition (4 * t) P0 P1)
    (hnear_lo : 8 * t ≤ 3 * P0.card + 12)
    (hnear_hi : 3 * P0.card ≤ 16 * t + 12)
    {R : Finset (Finset (Fin (2 * (4 * t))))} (hR : IsSetRect (4 * t) P0 P1 R) :
    ∃ Rs : List (Finset (Finset (Fin (2 * (4 * t))))),
      Rs.length ≤ 16 ∧
      (∀ R' ∈ Rs, IsBalancedOrderedSetRect (4 * t) R') ∧
      (∀ U, U ∈ R ↔ ∃ R' ∈ Rs, U ∈ R') ∧
      (∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j]) := by
  -- Helper handling the case `P0 = intervalSet (4 * t) u v` (the other case follows by symmetry).
  have hmain : ∀ {Q0 Q1 : Finset (Fin (2 * (4 * t)))},
      IsPartition (4 * t) Q0 Q1 →
      (∃ u v, u ≤ v ∧ v ≤ 2 * (4 * t) ∧ Q0 = intervalSet (4 * t) u v) →
      8 * t ≤ 3 * Q0.card + 12 → 3 * Q0.card ≤ 16 * t + 12 →
      IsSetRect (4 * t) Q0 Q1 R →
      ∃ Rs : List (Finset (Finset (Fin (2 * (4 * t))))),
        Rs.length ≤ 16 ∧ (∀ R' ∈ Rs, IsBalancedOrderedSetRect (4 * t) R') ∧
        (∀ U, U ∈ R ↔ ∃ R' ∈ Rs, U ∈ R') ∧
        (∀ i j : Fin Rs.length, i ≠ j → Disjoint Rs[i] Rs[j]) := by
    intro Q0 Q1 hpart ⟨u, v, huv, hv, hQ0_eq⟩ hlo hhi hrect
    have hQ0_card : Q0.card = v - u := by rw [hQ0_eq]; exact intervalSet_card huv hv
    by_cases hbal : 2 * (4 * t) ≤ 3 * Q0.card ∧ 3 * Q0.card ≤ 4 * (4 * t)
    · refine ⟨[R], by simp, ?_, by simp,
        fun i j hne => by fin_cases i; fin_cases j; exact absurd rfl hne⟩
      intro R' hR'
      rw [List.mem_singleton.mp hR']
      exact ⟨Q0, Q1, ⟨hpart, u, v, huv, hv, Or.inl hQ0_eq⟩, ⟨hpart, hbal.1, hbal.2⟩, hrect⟩
    · by_cases hsmall : 3 * Q0.card < 8 * t
      · -- Expand `[u, v)` outward by `4` elements (first right, then left).
        let r : ℕ := min 4 (2 * (4 * t) - v)
        let l : ℕ := 4 - r
        let u' : ℕ := u - l
        let v' : ℕ := v + r
        have hlu : l ≤ u := by omega
        have huv' : u' ≤ v' := by omega
        have hv' : v' ≤ 2 * (4 * t) := by omega
        let G0 := intervalSet (4 * t) u' v'
        let G1 := Finset.univ \ G0
        have hG_part : IsPartition (4 * t) G0 G1 := ⟨Finset.disjoint_sdiff, by ext p; simp [G1]⟩
        have hsub : Q0 ⊆ G0 := by
          intro p hp; rw [hQ0_eq, mem_intervalSet] at hp; rw [mem_intervalSet]; omega
        have hG0_card : G0.card = v' - u' := intervalSet_card huv' hv'
        have hdiff : (G0 \ Q0).card = 4 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
        have hG_bal : IsBalancedPartition (4 * t) G0 G1 := ⟨hG_part, by omega, by omega⟩
        obtain ⟨Rs, hlen, hRs_rect, hcov, hdisj⟩ :=
          split_rect_by_shift hpart hG_part hsub hrect
        refine ⟨Rs, by rw [hlen, hdiff]; norm_num, ?_, hcov, hdisj⟩
        intro R' hR'
        exact ⟨G0, G1, ⟨hG_part, u', v', huv', hv', Or.inl rfl⟩, hG_bal, hRs_rect R' hR'⟩
      · -- `3 * Q0.card > 16 * t`: shrink `[u, v)` by `4` from the right (i.e., expand `Q1` by `4`).
        let G0 := intervalSet (4 * t) u (v - 4)
        let G1 := Finset.univ \ G0
        have hG_part : IsPartition (4 * t) G0 G1 := ⟨Finset.disjoint_sdiff, by ext p; simp [G1]⟩
        have hsub0 : G0 ⊆ Q0 := by
          intro p hp; rw [hQ0_eq, mem_intervalSet]; rw [mem_intervalSet] at hp; omega
        have hsub1 : Q1 ⊆ G1 := by
          intro p hp
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ p, fun hp0 => Finset.disjoint_left.mp hpart.1 (hsub0 hp0) hp⟩
        have hG0_card : G0.card = (v - 4) - u := intervalSet_card (by omega) (by omega)
        have hsumQ := hpart.card_add
        have hsumG := hG_part.card_add
        have hdiff : (G1 \ Q1).card = 4 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]; omega
        have hG_bal : IsBalancedPartition (4 * t) G0 G1 := ⟨hG_part, by omega, by omega⟩
        obtain ⟨Rs, hlen, hRs_rect, hcov, hdisj⟩ :=
          split_rect_by_shift hpart.symm hG_part.symm hsub1 hrect.symm
        refine ⟨Rs, by rw [hlen, hdiff]; norm_num, ?_, hcov, hdisj⟩
        intro R' hR'
        exact ⟨G0, G1, ⟨hG_part, u, v - 4, by omega, by omega, Or.inl rfl⟩, hG_bal,
          (hRs_rect R' hR').symm⟩
  obtain ⟨hpart, u, v, huv, hv, hor⟩ := hord
  rcases hor with h0 | h1
  · exact hmain hpart ⟨u, v, huv, hv, h0⟩ hnear_lo hnear_hi hR
  · have hsum := hpart.card_add
    exact hmain hpart.symm ⟨u, v, huv, hv, h1⟩ (by omega) (by omega) hR.symm

/-- **Proposition 16 (General `n >= 1`, `[MVS25-E3]`):**
For every `n >= 1` and every disjoint cover `Rs` of `mvsSetLang n` by balanced ordered set
rectangles, `2^(n / 4) < (1024 * Rs.length)^6`.
For `n >= 24`, this follows from deleting `<= 6` spare elements (`n = 4 * t + a`, `t >= 6`),
rebalancing into `<= 16` pieces (`<= 64`), and applying `prop16_div4`; for `1 <= n < 24`, it
closes unconditionally via `mvsSetLang_nonempty -> 1 <= Rs.length`. -/
theorem prop16_general_disjoint_cover_lb {n : ℕ} (hn : 1 ≤ n)
    {Rs : List (Finset (Finset (Fin (2 * n))))}
    (hcov : IsDisjointSetCover n Rs)
    (hbal : ∀ R ∈ Rs, IsBalancedOrderedSetRect n R) :
    2 ^ (n / 4) < (1024 * Rs.length) ^ 6 := by
  by_cases hn24 : 24 ≤ n
  · generalize ht_eq : n / 4 = t
    generalize ha_eq : n % 4 = a
    have ht : 6 ≤ t := by omega
    have ha : a ≤ 3 := by omega
    have hnta : n = 4 * t + a := by omega
    -- Transport `Rs` across `n = 4 * t + a`.
    clear ht_eq ha_eq
    subst hnta
    -- Restrict each rectangle `R` to subsets supported on the image of `embedSpare t a`.
    let restr : Finset (Finset (Fin (2 * (4 * t + a)))) → Finset (Finset (Fin (2 * (4 * t)))) :=
      fun R => Finset.univ.filter fun U => U.map (embedSpare t a) ∈ R
    let Rs' : List (Finset (Finset (Fin (2 * (4 * t))))) := Rs.map restr
    have hcov' : ∀ U, U ∈ mvsSetLang (4 * t) ↔ ∃ R' ∈ Rs', U ∈ R' := by
      intro U
      have hmem_emb : U ∈ mvsSetLang (4 * t) ↔ U.map (embedSpare t a) ∈ mvsSetLang (4 * t + a) := by
        simp only [mvsSetLang, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨i, hx, hy⟩
          refine ⟨⟨i.val, by omega⟩, ⟨⟨i.val, by omega⟩, hx, ?_⟩, ⟨⟨i.val + 4 * t, by omega⟩, hy, ?_⟩⟩
          · apply Fin.ext
            rw [embedSpare_val]
            simp only [i.isLt, ↓reduceIte]
          · apply Fin.ext
            rw [embedSpare_val]
            have hnot : ¬ (i.val + 4 * t < 4 * t) := by omega
            simp only [hnot, ↓reduceIte]
            omega
        · rintro ⟨i, ⟨px, hpx, hpxe⟩, ⟨py, hpy, hpye⟩⟩
          have hpx_val := congrArg Fin.val hpxe
          have hpy_val := congrArg Fin.val hpye
          rw [embedSpare_val] at hpx_val hpy_val
          have hpx_lt : px.val < 4 * t := by
            by_contra hge
            simp only [hge, ↓reduceIte] at hpx_val
            omega
          have hpy_ge : ¬ (py.val < 4 * t) := by
            intro hlt
            simp only [hlt, ↓reduceIte] at hpy_val
            omega
          simp only [hpx_lt, ↓reduceIte] at hpx_val
          simp only [hpy_ge, ↓reduceIte] at hpy_val
          refine ⟨⟨px.val, hpx_lt⟩, ?_, ?_⟩
          · convert hpx
          · convert hpy using 1; apply Fin.ext; dsimp; omega
      rw [hmem_emb, hcov.1]
      constructor
      · rintro ⟨R, hR, hUR⟩
        exact ⟨restr R, List.mem_map.mpr ⟨R, hR, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hUR⟩⟩
      · rintro ⟨R', hR', hUR'⟩
        rw [List.mem_map] at hR'
        obtain ⟨R, hR, rfl⟩ := hR'
        exact ⟨R, hR, (Finset.mem_filter.mp hUR').2⟩
    have hdisj' : ∀ i j : Fin Rs'.length, i ≠ j → Disjoint Rs'[i] Rs'[j] := by
      intro i j hne
      rw [Finset.disjoint_left]
      intro U hUi hUj
      have hi : i.val < Rs.length := by simpa [Rs'] using i.isLt
      have hj : j.val < Rs.length := by simpa [Rs'] using j.isLt
      have hne' : (⟨i.val, hi⟩ : Fin Rs.length) ≠ ⟨j.val, hj⟩ :=
        fun h => hne (Fin.ext (congrArg (Fin.val : Fin Rs.length → ℕ) h))
      have h1 : U.map (embedSpare t a) ∈ Rs[i.val]'hi := by
        have hUi' : U ∈ restr (Rs[i.val]'hi) := by simpa [Rs', List.getElem_map] using hUi
        exact (Finset.mem_filter.mp hUi').2
      have h2 : U.map (embedSpare t a) ∈ Rs[j.val]'hj := by
        have hUj' : U ∈ restr (Rs[j.val]'hj) := by simpa [Rs', List.getElem_map] using hUj
        exact (Finset.mem_filter.mp hUj').2
      exact Finset.disjoint_left.mp (hcov.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne') h1 h2
    -- Each restricted rectangle `restr R` is an ordered rectangle within `<= 4` of balanced,
    -- hence splits into `<= 16` balanced ordered rectangles over `Fin (2 * (4 * t))`.
    obtain ⟨Ts, hTs_len, hTs_bal, hTs_cov, hTs_disj⟩ :=
      flatMap_disjoint_cover (mvsSetLang (4 * t)) Rs' hcov' hdisj' 16
        (IsBalancedOrderedSetRect (4 * t)) fun R' hR' => by
          rw [List.mem_map] at hR'
          obtain ⟨R, hR, rfl⟩ := hR'
          obtain ⟨P0, P1, hord, hbalR, ⟨S, T, _, _, hRmem⟩⟩ := hbal R hR
          let P0' : Finset (Fin (2 * (4 * t))) :=
            Finset.univ.filter fun p => embedSpare t a p ∈ P0
          let P1' : Finset (Fin (2 * (4 * t))) :=
            Finset.univ.filter fun p => embedSpare t a p ∈ P1
          have hpart' : IsPartition (4 * t) P0' P1' := by
            constructor
            · rw [Finset.disjoint_left]
              intro p hp0 hp1
              exact Finset.disjoint_left.mp hbalR.1.1 (Finset.mem_filter.mp hp0).2
                (Finset.mem_filter.mp hp1).2
            · ext p
              simp only [Finset.mem_union, P0', P1', Finset.mem_filter, Finset.mem_univ, true_and,
                hbalR.1.mem_right_iff]
              tauto
          have hord' : IsOrderedPartition (4 * t) P0' P1' := by
            obtain ⟨_, u, v, _, _, hor⟩ := hord
            rcases hor with rfl | rfl
            · obtain ⟨u', v', huv', hv', heq⟩ := preimage_intervalSet_embedSpare t a u v
              exact ⟨hpart', u', v', huv', hv', Or.inl heq⟩
            · obtain ⟨u', v', huv', hv', heq⟩ := preimage_intervalSet_embedSpare t a u v
              exact ⟨hpart', u', v', huv', hv', Or.inr heq⟩
          have hcard_le : P0'.card ≤ P0.card := by
            have hsub : P0'.map (embedSpare t a) ⊆ P0 := by
              intro q hq
              obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
              exact (Finset.mem_filter.mp hp).2
            simpa using Finset.card_le_card hsub
          have hcard_le1 : P1'.card ≤ P1.card := by
            have hsub : P1'.map (embedSpare t a) ⊆ P1 := by
              intro q hq
              obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
              exact (Finset.mem_filter.mp hp).2
            simpa using Finset.card_le_card hsub
          have hsumP := hbalR.1.card_add
          have hsumP' := hpart'.card_add
          have hloP := hbalR.2.1
          have hhiP := hbalR.2.2
          have hrect' : IsSetRect (4 * t) P0' P1' (restr R) := by
            let S' := P0'.powerset.filter fun W => W.map (embedSpare t a) ∈ S
            let T' := P1'.powerset.filter fun W => W.map (embedSpare t a) ∈ T
            refine ⟨S', T',
              fun W hW => Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1,
              fun W hW => Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1, ?_⟩
            intro U
            simp only [restr, S', T', Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_powerset, Finset.inter_subset_right, hRmem]
            have h0 : U.map (embedSpare t a) ∩ P0 = (U ∩ P0').map (embedSpare t a) := by
              ext q
              simp only [Finset.mem_inter, Finset.mem_map, P0', Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨p, hp, rfl⟩, hq0⟩; exact ⟨p, ⟨hp, hq0⟩, rfl⟩
              · rintro ⟨p, ⟨hp, hq0⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hq0⟩
            have h1 : U.map (embedSpare t a) ∩ P1 = (U ∩ P1').map (embedSpare t a) := by
              ext q
              simp only [Finset.mem_inter, Finset.mem_map, P1', Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨p, hp, rfl⟩, hq1⟩; exact ⟨p, ⟨hp, hq1⟩, rfl⟩
              · rintro ⟨p, ⟨hp, hq1⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hq1⟩
            rw [h0, h1]
          exact rebalance_shifted_rect (by omega) hord' (by omega) (by omega) hrect'
    have h4t := prop16_div4 ht ⟨hTs_cov, hTs_disj⟩ hTs_bal
    have hTs_le : 64 * Ts.length ≤ 1024 * Rs.length := by
      have hRslen : Rs'.length = Rs.length := List.length_map ..
      omega
    exact Nat.lt_of_lt_of_le h4t (Nat.pow_le_pow_left hTs_le 6)
  · -- Finite small-`n` regime (`1 <= n < 24`): `mvsSetLang n` is nonempty, so `1 <= Rs.length`.
    obtain ⟨U₀, hU₀⟩ := mvsSetLang_nonempty hn
    obtain ⟨R₀, hR₀, _⟩ := (hcov.1 U₀).mp hU₀
    have hpos : 1 ≤ Rs.length := List.length_pos_of_mem hR₀
    have hsmall : n / 4 ≤ 5 := by omega
    calc 2 ^ (n / 4) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hsmall
      _ < (1024 * 1) ^ 6 := by norm_num
      _ ≤ (1024 * Rs.length) ^ 6 := Nat.pow_le_pow_left (by omega) 6

/-- **[MVS25-E3] Negative Control (`NC12`):** At `n = 23`, `4 * (n / 4) = 20 < 24`, below the
Lemma 21 neatness balance threshold. -/
theorem prop16_spare_small_n_check : 4 * (23 / 4) < 24 ∧ 24 ≤ 4 * (24 / 4) := by
  decide

/-! ## Section 4: Theorem 12 (Exponential uCFG Size Lower Bound) -/

/-- Elementary growth bound: `n <= 2^(n / 200)` for all `n >= 4000`. -/
private theorem nat_le_two_pow_div200 {n : ℕ} (hn : 4000 ≤ n) : n ≤ 2 ^ (n / 200) := by
  have hq : ∀ q : ℕ, 20 ≤ q → 200 * (q + 1) ≤ 2 ^ q := by
    intro q hq0
    induction q with
    | zero => omega
    | succ q ih =>
        by_cases h20 : q = 19
        · subst h20; decide
        · have ih' := ih (by omega)
          calc 200 * (q + 1 + 1) ≤ 2 * (200 * (q + 1)) := by omega
            _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih'
            _ = 2 ^ (q + 1) := by ring
  have h1 := hq (n / 200) (by omega)
  omega

/-- Elementary growth bound: `n <= 2^(n / 300)` for all `n >= 4800`. -/
private theorem nat_le_two_pow_div300 {n : ℕ} (hn : 4800 ≤ n) : n ≤ 2 ^ (n / 300) := by
  have hq : ∀ q : ℕ, 16 ≤ q → 300 * (q + 1) ≤ 2 ^ q := by
    intro q hq0
    induction q with
    | zero => omega
    | succ q ih =>
        by_cases h16 : q = 15
        · subst h16; decide
        · have ih' := ih (by omega)
          calc 300 * (q + 1 + 1) ≤ 2 * (300 * (q + 1)) := by omega
            _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih'
            _ = 2 ^ (q + 1) := by ring
  have h1 := hq (n / 300) (by omega)
  omega

/-- **Theorem 12 (Exponential Lower Bound for Unambiguous CFGs Accepting `L_n`):**
For every `n >= 1` and every `SentenceUnambiguous` `EarleyCFG G` accepting `mvsLang n`:
1. Via `[MVS25-E1]` CNF normalization and Proposition 7, there exists an equivalent unambiguous
   CNF grammar `G_cnf` with `mvsGrammarSize G_cnf <= 8 * |G|^2`,
   `2^(n / 4) < (2048 * n * mvsGrammarSize G_cnf)^6`, and
   `2^(n / 4) < (16384 * n * |G|^2)^6`.
2. Via the sharp nonterminal-count bound, `2^(n / 4) < (4096 * n * |G|)^6`.
3. Explicitly: `2^(n / 60) <= mvsGrammarSize G` for all `n >= 4800` (from the `O(|G|^2)` CNF path)
   and `2^(n / 30) <= mvsGrammarSize G` for all `n >= 4000` (from the sharp path). -/
theorem mvs25_theorem12_ucfg_lower_bound {N : Type} {n : ℕ} (hn : 1 ≤ n)
    (G : EarleyCFG N Bool) (hlang : earleyLang G = mvsLang n) (hu : SentenceUnambiguous G) :
    (∃ G_cnf : EarleyCFG (BinNT N Bool) Bool,
      IsCNF G_cnf ∧
      earleyLang G_cnf = mvsLang n ∧
      SentenceUnambiguous G_cnf ∧
      mvsGrammarSize G_cnf ≤ 8 * (mvsGrammarSize G) ^ 2 ∧
      2 ^ (n / 4) < (2048 * n * mvsGrammarSize G_cnf) ^ 6) ∧
    2 ^ (n / 4) < (16384 * n * (mvsGrammarSize G) ^ 2) ^ 6 ∧
    2 ^ (n / 4) < (4096 * n * mvsGrammarSize G) ^ 6 ∧
    (4800 ≤ n → 2 ^ (n / 60) ≤ mvsGrammarSize G) ∧
    (4000 ≤ n → 2 ^ (n / 30) ≤ mvsGrammarSize G) := by
  have hlen : ∀ w ∈ earleyLang G, w.length = 2 * n := fun w hw =>
    mvsLang_length (hlang ▸ hw)
  have hne : (earleyLang G).Nonempty := hlang ▸ mvsLang_nonempty hn
  obtain ⟨G_cnf, Rs, hcnf, hlang_cnf, hun_cnf, hsz_cnf, hRs_cnf, hRs_lin, hbal, hcov, hdisj⟩ :=
    mvs25_prop7_general_ucfg_rectangle_cover G hlen (by omega) hne hu
  have hcov' : ∀ w, w ∈ mvsLang n ↔ ∃ R ∈ Rs, w ∈ R := by
    intro w; rw [← hlang]; exact hcov w
  obtain ⟨Rs_set, hlen_eq, hbal_set, hdisj_set⟩ :=
    wordCover_to_setCover hbal hcov' hdisj
  have hprop16 := prop16_general_disjoint_cover_lb hn hdisj_set hbal_set
  rw [hlen_eq] at hprop16
  have hcnf_bound : 2 ^ (n / 4) < (2048 * n * mvsGrammarSize G_cnf) ^ 6 := by
    have hle : 1024 * Rs.length ≤ 2048 * n * mvsGrammarSize G_cnf := by
      calc 1024 * Rs.length ≤ 1024 * (2 * n * mvsGrammarSize G_cnf) :=
            Nat.mul_le_mul_left 1024 hRs_cnf
        _ = 2048 * n * mvsGrammarSize G_cnf := by ring
    exact Nat.lt_of_lt_of_le hprop16 (Nat.pow_le_pow_left hle 6)
  have hquad_bound : 2 ^ (n / 4) < (16384 * n * (mvsGrammarSize G) ^ 2) ^ 6 := by
    have hle : 2048 * n * mvsGrammarSize G_cnf ≤ 16384 * n * (mvsGrammarSize G) ^ 2 := by
      calc 2048 * n * mvsGrammarSize G_cnf
          ≤ 2048 * n * (8 * (mvsGrammarSize G) ^ 2) := Nat.mul_le_mul_left _ hsz_cnf
        _ = 16384 * n * (mvsGrammarSize G) ^ 2 := by ring
    exact Nat.lt_of_lt_of_le hcnf_bound (Nat.pow_le_pow_left hle 6)
  have hlin_bound : 2 ^ (n / 4) < (4096 * n * mvsGrammarSize G) ^ 6 := by
    have hle : 1024 * Rs.length ≤ 4096 * n * mvsGrammarSize G := by
      calc 1024 * Rs.length ≤ 1024 * (2 * (2 * n) * mvsGrammarSize G) :=
            Nat.mul_le_mul_left 1024 hRs_lin
        _ = 4096 * n * mvsGrammarSize G := by ring
    exact Nat.lt_of_lt_of_le hprop16 (Nat.pow_le_pow_left hle 6)
  refine ⟨⟨G_cnf, hcnf, hlang_cnf.trans hlang, hun_cnf, hsz_cnf, hcnf_bound⟩,
    hquad_bound, hlin_bound, ?_, ?_⟩
  · intro hn4800
    by_contra hlt
    have hle : mvsGrammarSize G ≤ 2 ^ (n / 60) := by omega
    have hn_pow := nat_le_two_pow_div300 hn4800
    have hupper : (16384 * n * (mvsGrammarSize G) ^ 2) ^ 6 ≤ 2 ^ (n / 4) := by
      have hbase : 16384 * n * (mvsGrammarSize G) ^ 2 ≤ 2 ^ (14 + n / 300 + 2 * (n / 60)) := by
        calc 16384 * n * (mvsGrammarSize G) ^ 2
            ≤ 2 ^ 14 * 2 ^ (n / 300) * (2 ^ (n / 60)) ^ 2 := by
              have h14 : 16384 = 2 ^ 14 := by norm_num
              rw [h14]
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hn_pow) (Nat.pow_le_pow_left hle 2)
          _ = 2 ^ (14 + n / 300 + 2 * (n / 60)) := by
              rw [← Nat.pow_mul, Nat.mul_comm (n / 60) 2, ← Nat.pow_add, ← Nat.pow_add]
      calc (16384 * n * (mvsGrammarSize G) ^ 2) ^ 6
          ≤ (2 ^ (14 + n / 300 + 2 * (n / 60))) ^ 6 := Nat.pow_le_pow_left hbase 6
        _ = 2 ^ ((14 + n / 300 + 2 * (n / 60)) * 6) := (Nat.pow_mul ..).symm
        _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · intro hn4000
    by_contra hlt
    have hle : mvsGrammarSize G ≤ 2 ^ (n / 30) := by omega
    have hn_pow := nat_le_two_pow_div200 hn4000
    have hupper : (4096 * n * mvsGrammarSize G) ^ 6 ≤ 2 ^ (n / 4) := by
      have hbase : 4096 * n * mvsGrammarSize G ≤ 2 ^ (12 + n / 200 + n / 30) := by
        calc 4096 * n * mvsGrammarSize G
            ≤ 2 ^ 12 * 2 ^ (n / 200) * 2 ^ (n / 30) := by
              have h12 : 4096 = 2 ^ 12 := by norm_num
              rw [h12]
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hn_pow) hle
          _ = 2 ^ (12 + n / 200 + n / 30) := by rw [← Nat.pow_add, ← Nat.pow_add]
      calc (4096 * n * mvsGrammarSize G) ^ 6
          ≤ (2 ^ (12 + n / 200 + n / 30)) ^ 6 := Nat.pow_le_pow_left hbase 6
        _ = 2 ^ ((12 + n / 200 + n / 30) * 6) := (Nat.pow_mul ..).symm
        _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ## Section 5: Repaired Appendix A `O(log n)` CFG (`MVS25-E4`) & Exact `Theta(n^2)` NFA (`MVS25-E5`) -/

/-- List of set bit positions `i` in the binary expansion of `m` (`0 <= i <= Nat.log 2 m`). -/
def bitPositions (m : ℕ) : List ℕ :=
  (List.range (Nat.log 2 m + 1)).filter fun i => Nat.testBit m i

/-- Exact binary-weight sum identity for `Nat.testBit` over `List.range k`. -/
private theorem sum_pow2_filter_testBit (k m : ℕ) (hm : m < 2 ^ k) :
    (((List.range k).filter fun i => Nat.testBit m i).map fun i => 2 ^ i).sum = m := by
  induction k generalizing m with
  | zero =>
      have : m = 0 := by simp at hm; omega
      simp [this]
  | succ k ih =>
      have hdiv_lt : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hm; omega
      have hih := ih (m / 2) hdiv_lt
      have hrange : List.range (k + 1) = 0 :: (List.range k).map Nat.succ := List.range_succ_eq_map
      rw [hrange, List.filter_cons, List.filter_map]
      have hcomp : ((fun i => Nat.testBit m i) ∘ Nat.succ) = fun i => Nat.testBit (m / 2) i := by
        funext i
        simp only [Function.comp_apply, Nat.testBit_succ]
      rw [hcomp]
      have hsum_mul : ∀ xs : List ℕ, (xs.map fun i => 2 ^ (i + 1)).sum = 2 * (xs.map fun i => 2 ^ i).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x tl iht =>
            simp only [List.map_cons, List.sum_cons, iht]
            rw [Nat.pow_succ]
            ring
      have htail : (((List.range k).filter fun i => Nat.testBit (m / 2) i).map fun i => 2 ^ (i + 1)).sum =
          2 * (m / 2) := by
        rw [hsum_mul, hih]
      have hbit0 : Nat.testBit m 0 = decide (m % 2 = 1) := Nat.testBit_zero m
      by_cases h0 : Nat.testBit m 0 = true
      · simp only [h0, ↓reduceIte, List.map_cons, List.sum_cons, pow_zero]
        have hm1 : m % 2 = 1 := by rw [hbit0] at h0; simpa using h0
        have htail' : (List.map (fun i => 2 ^ i)
            (List.map Nat.succ (List.filter (fun i => Nat.testBit (m / 2) i) (List.range k)))).sum =
            2 * (m / 2) := by
          rw [List.map_map]; exact htail
        rw [htail']; omega
      · have h0f : Nat.testBit m 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        have hm0 : m % 2 = 0 := by rw [hbit0] at h0; simp at h0; omega
        have htail' : (List.map (fun i => 2 ^ i)
            (List.map Nat.succ (List.filter (fun i => Nat.testBit (m / 2) i) (List.range k)))).sum =
            2 * (m / 2) := by
          rw [List.map_map]; exact htail
        rw [htail']; omega

/-- `bitPositions m` sums in powers of `2` to `m` for every `m >= 1`. -/
theorem bitPositions_sum {m : ℕ} (_hm : 1 ≤ m) :
    ((bitPositions m).map fun i => 2 ^ i).sum = m :=
  sum_pow2_filter_testBit (Nat.log 2 m + 1) m (Nat.lt_pow_succ_log_self (by omega) m)

/-- Every element of `bitPositions m` is at most `Nat.log 2 m`. -/
theorem mem_bitPositions_le {m i : ℕ} (hi : i ∈ bitPositions m) : i ≤ Nat.log 2 m := by
  have h1 := (List.mem_filter.mp hi).1
  rw [List.mem_range] at h1
  omega

/-- Length bound `(bitPositions m).length <= Nat.log 2 m + 1`. -/
theorem bitPositions_length_le (m : ℕ) : (bitPositions m).length ≤ Nat.log 2 m + 1 :=
  Nat.le_trans (List.length_filter_le ..) (by simp)

/-- `bitPositions m` is nonempty whenever `1 <= m`. -/
theorem bitPositions_ne_nil {m : ℕ} (hm : 1 ≤ m) : bitPositions m ≠ [] := by
  intro h
  have hs := bitPositions_sum hm
  rw [h] at hs
  simp at hs
  omega

/-- Nonterminals of the repaired Appendix A `O(log n)` ambiguous CFG for `L_n`. -/
inductive AppANT where
  | ntS : AppANT
  | ntW : AppANT
  | ntB (i : ℕ) : AppANT
  | ntA (i : ℕ) : AppANT
  | ntD (k : ℕ) : AppANT
  | ntC (k : ℕ) : AppANT
  deriving DecidableEq, Repr

/-- Recursive builder for `D_k` rules indexed from `k` along suffix `bs`. -/
def appADRulesAux (k : ℕ) : List ℕ → List (ProdRule AppANT Bool)
  | [] => []
  | [i] => [⟨.ntD k, [.nt (.ntB i)]⟩]
  | i :: j :: rest => ⟨.ntD k, [.nt (.ntB i), .nt (.ntD (k + 1))]⟩ :: appADRulesAux (k + 1) (j :: rest)

/-- Recursive builder for `C_k` rules indexed from `k` along suffix `bs`
(enforcing `[MVS25-E4]` `A_{i_j}` leaf indexing). -/
def appACRulesAux (k : ℕ) : List ℕ → List (ProdRule AppANT Bool)
  | [] => []
  | [i] => [⟨.ntC k, [.nt (.ntA i)]⟩]
  | i :: j :: rest =>
      ⟨.ntC k, [.nt (.ntA i), .nt (.ntD (k + 1))]⟩ ::
      ⟨.ntC k, [.nt (.ntB i), .nt (.ntC (k + 1))]⟩ ::
      appACRulesAux (k + 1) (j :: rest)

/-- Rules for `B_0 .. B_maxK` (`B_0 -> a | b`, `B_i -> B_{i-1} B_{i-1}`). -/
def appABRules : ℕ → List (ProdRule AppANT Bool)
  | 0 => [⟨.ntB 0, [.term true]⟩, ⟨.ntB 0, [.term false]⟩]
  | k + 1 => ⟨.ntB (k + 1), [.nt (.ntB k), .nt (.ntB k)]⟩ :: appABRules k

/-- Rules for `A_0 .. A_maxK` (`A_0 -> B_0 W | W B_0`, and symmetric
`A_i -> B_{i-1} A_{i-1} | A_{i-1} B_{i-1}`, enforcing `[MVS25-E4]`). -/
def appAARules : ℕ → List (ProdRule AppANT Bool)
  | 0 => [⟨.ntA 0, [.nt (.ntB 0), .nt .ntW]⟩, ⟨.ntA 0, [.nt .ntW, .nt (.ntB 0)]⟩]
  | k + 1 =>
      ⟨.ntA (k + 1), [.nt (.ntB k), .nt (.ntA k)]⟩ ::
      ⟨.ntA (k + 1), [.nt (.ntA k), .nt (.ntB k)]⟩ ::
      appAARules k

/-- **[MVS25-E4] Repaired Appendix A `O(log n)` Ambiguous `EarleyCFG` for `mvsLang n`:**
Handles `n = 1` (`S -> true true`), includes the missing symmetric rule `A_i -> A_{i-1} B_{i-1}`,
and fixes `A_{i_j}` indexing. -/
def appACFG (n : ℕ) : EarleyCFG AppANT Bool :=
  if n ≤ 1 then
    { start := .ntS, rules := [⟨.ntS, [.term true, .term true]⟩] }
  else
    let k := Nat.log 2 (n - 1)
    let bits := bitPositions (n - 1)
    { start := .ntC 0
      rules :=
        appABRules k ++
        appADRulesAux 0 bits ++
        [⟨.ntW, [.term true, .nt (.ntD 0), .term true]⟩] ++
        appAARules k ++
        appACRulesAux 0 bits }

/-- Rule count and MVS25 size of `appABRules k`. -/
private theorem appABRules_bounds (k : ℕ) :
    (appABRules k).length = k + 2 ∧
    ((appABRules k).map fun r => r.rhs.length).sum = 2 * k + 2 := by
  induction k with
  | zero => simp [appABRules]
  | succ k ih =>
      simp only [appABRules, List.length_cons, List.length_nil, List.map_cons, List.sum_cons]
      omega

/-- Rule count and MVS25 size of `appAARules k`. -/
private theorem appAARules_bounds (k : ℕ) :
    (appAARules k).length = 2 * k + 2 ∧
    ((appAARules k).map fun r => r.rhs.length).sum = 4 * k + 4 := by
  induction k with
  | zero => simp [appAARules]
  | succ k ih =>
      simp only [appAARules, List.length_cons, List.length_nil, List.map_cons, List.sum_cons]
      omega

/-- Rule count and MVS25 size of `appADRulesAux k bs`. -/
private theorem appADRulesAux_bounds (k : ℕ) (bs : List ℕ) :
    (appADRulesAux k bs).length ≤ bs.length ∧
    ((appADRulesAux k bs).map fun r => r.rhs.length).sum ≤ 2 * bs.length := by
  induction bs generalizing k with
  | nil => simp [appADRulesAux]
  | cons i tl ih =>
      cases tl with
      | nil => simp [appADRulesAux]
      | cons j rest =>
          have h := ih (k + 1)
          simp only [appADRulesAux, List.length_cons, List.length_nil, List.map_cons,
            List.sum_cons] at h ⊢
          omega

/-- Rule count and MVS25 size of `appACRulesAux k bs`. -/
private theorem appACRulesAux_bounds (k : ℕ) (bs : List ℕ) :
    (appACRulesAux k bs).length ≤ 2 * bs.length ∧
    ((appACRulesAux k bs).map fun r => r.rhs.length).sum ≤ 4 * bs.length := by
  induction bs generalizing k with
  | nil => simp [appACRulesAux]
  | cons i tl ih =>
      cases tl with
      | nil => simp [appACRulesAux]
      | cons j rest =>
          have h := ih (k + 1)
          simp only [appACRulesAux, List.length_cons, List.length_nil, List.map_cons,
            List.sum_cons] at h ⊢
          omega

/-- Exact `O(log n)` rule-count and MVS25 size upper bounds for `appACFG n` (`n >= 1`). -/
theorem appACFG_size_bounds (n : ℕ) :
    (appACFG n).rules.length ≤ 6 * Nat.log 2 n + 8 ∧
    mvsGrammarSize (appACFG n) ≤ 12 * Nat.log 2 n + 15 := by
  unfold appACFG mvsGrammarSize
  split_ifs with h1
  · simp
  · set k := Nat.log 2 (n - 1)
    set bits := bitPositions (n - 1)
    have hk_le : k ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have hbits_le : bits.length ≤ k + 1 := bitPositions_length_le (n - 1)
    have hB := appABRules_bounds k
    have hA := appAARules_bounds k
    have hD := appADRulesAux_bounds 0 bits
    have hC := appACRulesAux_bounds 0 bits
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    constructor <;> omega

/-- Exact language characterization for `appABRules`: for `i <= k`, `ntB i` derives `w` iff
`w.length = 2^i`. -/
private theorem appACFG_ntB_lang {n : ℕ} (hn : 2 ≤ n) :
    ∀ i ≤ Nat.log 2 (n - 1), ∀ w : List Bool,
      (appACFG n).Derives [.nt (.ntB i)] (w.map Earley70ChartItemsCore.Symbol.term) ↔
        w.length = 2 ^ i := by
  set G := appACFG n
  have hnot1 : ¬ (n ≤ 1) := by omega
  have hB_mem : ∀ r ∈ appABRules (Nat.log 2 (n - 1)), r ∈ G.rules := fun r hr => by
    simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append]; left; left; left; left; exact hr
  have hB_only : ∀ {r : ProdRule AppANT Bool} {i : ℕ},
      r ∈ G.rules → r.lhs = .ntB i → r ∈ appABRules (Nat.log 2 (n - 1)) := by
    intro r i hr hlhs
    simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append, List.mem_singleton] at hr
    rcases hr with (((hB | hD) | hW) | hA) | hC
    · exact hB
    · exfalso
      have haux : ∀ k bs, ∀ r' ∈ appADRulesAux k bs, ∀ j, r'.lhs ≠ .ntB j := by
        intro k bs; induction bs generalizing k with
        | nil => simp [appADRulesAux]
        | cons x tl ih =>
            cases tl with
            | nil => simp [appADRulesAux]
            | cons y rest =>
                simp only [appADRulesAux, List.mem_cons]
                rintro r' (rfl | hm) j
                · intro h; cases h
                · exact ih (k + 1) r' hm j
      exact haux 0 _ r hD i hlhs
    · rw [hW] at hlhs; cases hlhs
    · exfalso
      have haux : ∀ m, ∀ r' ∈ appAARules m, ∀ j, r'.lhs ≠ .ntB j := by
        intro m; induction m with
        | zero =>
            simp only [appAARules, List.mem_cons, List.not_mem_nil, or_false]
            rintro r' (rfl | rfl) j h <;> cases h
        | succ m ih =>
            simp only [appAARules, List.mem_cons]
            rintro r' (rfl | rfl | hm) j h
            · cases h
            · cases h
            · exact ih r' hm j h
      exact haux _ r hA i hlhs
    · exfalso
      have haux : ∀ k bs, ∀ r' ∈ appACRulesAux k bs, ∀ j, r'.lhs ≠ .ntB j := by
        intro k bs; induction bs generalizing k with
        | nil => simp [appACRulesAux]
        | cons x tl ih =>
            cases tl with
            | nil => simp [appACRulesAux]
            | cons y rest =>
                simp only [appACRulesAux, List.mem_cons]
                rintro r' (rfl | rfl | hm) j h
                · cases h
                · cases h
                · exact ih (k + 1) r' hm j h
      exact haux 0 _ r hC i hlhs
  have hB_in : ∀ {m i : ℕ}, i ≤ m →
      (i = 0 → ⟨.ntB 0, [.term true]⟩ ∈ appABRules m ∧ ⟨.ntB 0, [.term false]⟩ ∈ appABRules m) ∧
      (∀ j, i = j + 1 → ⟨.ntB (j + 1), [.nt (.ntB j), .nt (.ntB j)]⟩ ∈ appABRules m) := by
    intro m
    induction m with
    | zero =>
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨fun _ => by simp [appABRules], fun j hj => by cases hj⟩
    | succ m ih =>
        intro i hi
        by_cases htop : i = m + 1
        · subst htop
          exact ⟨(fun h => by cases h), (fun j hj => by cases hj; simp [appABRules])⟩
        · have hrec := ih (i := i) (by omega)
          exact ⟨fun h0 => ⟨List.mem_cons_of_mem _ (hrec.1 h0).1, List.mem_cons_of_mem _ (hrec.1 h0).2⟩,
            fun j hj => List.mem_cons_of_mem _ (hrec.2 j hj)⟩
  have hB_rhs : ∀ {m : ℕ} {r : ProdRule AppANT Bool}, r ∈ appABRules m →
      (r.lhs = .ntB 0 ∧ (r.rhs = [.term true] ∨ r.rhs = [.term false])) ∨
      (∃ j, r.lhs = .ntB (j + 1) ∧ r.rhs = [.nt (.ntB j), .nt (.ntB j)]) := by
    intro m
    induction m with
    | zero =>
        intro r hr
        simp only [appABRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact Or.inl ⟨rfl, Or.inr rfl⟩
    | succ m ih =>
        intro r hr
        simp only [appABRules, List.mem_cons] at hr
        rcases hr with rfl | hm
        · exact Or.inr ⟨m, rfl, rfl⟩
        · exact ih hm
  intro i
  induction i with
  | zero =>
      intro _ w
      rw [derives_single_iff_validTree]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
        have hrB := hB_only hr hlhs
        rcases hB_rhs hrB with ⟨_, hrhs | hrhs⟩ | ⟨j, hj, _⟩
        · rw [hrhs] at hcs
          rcases hcs with _ | ⟨hc, hn⟩; cases hn; cases hc; rfl
        · rw [hrhs] at hcs
          rcases hcs with _ | ⟨hc, hn⟩; cases hn; cases hc; rfl
        · rw [hlhs] at hj; cases hj
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b tl =>
            cases tl with
            | cons _ _ => simp at hlen
            | nil =>
                have h0 := (hB_in (Nat.zero_le (Nat.log 2 (n - 1)))).1 rfl
                cases b
                · exact ⟨.node ⟨.ntB 0, [.term false]⟩ [.leaf false],
                    .node (hB_mem _ h0.2) (.cons (.leaf false) .nil), rfl⟩
                · exact ⟨.node ⟨.ntB 0, [.term true]⟩ [.leaf true],
                    .node (hB_mem _ h0.1) (.cons (.leaf true) .nil), rfl⟩
  | succ i ih =>
      intro hi w
      rw [derives_single_iff_validTree]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
        have hrB := hB_only hr hlhs
        rcases hB_rhs hrB with ⟨h0, _⟩ | ⟨j, hj, hrhs⟩
        · rw [hlhs] at h0; cases h0
        · rw [hlhs] at hj
          cases hj
          rw [hrhs] at hcs
          cases hcs with
          | @cons c₁ _ _ _ hc₁ hrest =>
            cases hrest with
            | @cons c₂ _ _ _ hc₂ hnil =>
              cases hnil
              have h1 := (ih (by omega) c₁.yield).mp (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
              have h2 := (ih (by omega) c₂.yield).mp (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
              simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil, List.append_nil,
                List.length_append, h1, h2, Nat.pow_succ]
              ring
      · intro hlen
        have hsplit : w = w.take (2 ^ i) ++ w.drop (2 ^ i) := (List.take_append_drop ..).symm
        have hl1 : (w.take (2 ^ i)).length = 2 ^ i := by
          rw [List.length_take, hlen, Nat.pow_succ]; omega
        have hl2 : (w.drop (2 ^ i)).length = 2 ^ i := by
          rw [List.length_drop, hlen, Nat.pow_succ]; omega
        obtain ⟨t₁, ht₁, hy₁⟩ := derives_single_iff_validTree.mp ((ih (by omega) _).mpr hl1)
        obtain ⟨t₂, ht₂, hy₂⟩ := derives_single_iff_validTree.mp ((ih (by omega) _).mpr hl2)
        have hrule := hB_mem _ ((hB_in hi).2 i rfl)
        exact ⟨.node ⟨.ntB (i + 1), [.nt (.ntB i), .nt (.ntB i)]⟩ [t₁, t₂],
          .node hrule (.cons ht₁ (.cons ht₂ .nil)), by simp [hy₁, hy₂, ← hsplit]⟩

/-- **[MVS25-E4] Exact Correctness of Repaired Appendix A CFG (`earleyLang (appACFG n) = mvsLang n`):**
For every `n >= 1`, `appACFG n` generates `mvsLang n` exactly. -/
theorem appACFG_lang {n : ℕ} (hn : 1 ≤ n) : earleyLang (appACFG n) = mvsLang n := by
  by_cases hn1 : n = 1
  · subst hn1
    ext w
    rw [mem_earleyLang_iff, mem_mvsLang_iff_decomp]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨r, cs, rfl, hr, _, hcs⟩ := validTree_nt_elim ht
      simp only [appACFG, le_refl, ↓reduceIte, List.mem_singleton] at hr
      subst hr
      cases hcs with
      | @cons c₁ _ _ _ hc₁ hrest =>
        cases hrest with
        | @cons c₂ _ _ _ hc₂ hnil =>
          cases hnil; cases hc₁; cases hc₂
          exact ⟨0, by omega, [], [], [], rfl, rfl, rfl, rfl⟩
    · rintro ⟨k, hk, u, v, z, hu, hv, hz, rfl⟩
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hz0 : z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu0 hv0 hz0
      have hr : ⟨AppANT.ntS, [.term true, .term true]⟩ ∈ (appACFG 1).rules := by
        simp [appACFG]
      exact ⟨.node ⟨.ntS, [.term true, .term true]⟩ [.leaf true, .leaf true],
        .node hr (.cons (.leaf true) (.cons (.leaf true) .nil)), rfl⟩
  · have hn2 : 2 ≤ n := by omega
    set G := appACFG n
    set k := Nat.log 2 (n - 1)
    set bits := bitPositions (n - 1)
    have hnot1 : ¬ (n ≤ 1) := by omega
    have hB_lang := appACFG_ntB_lang hn2
    -- Layer 2: `D_j` along `bits.drop j` derives `w` iff `w.length = sum_{i in bits.drop j} 2^i`.
    have hD_only : ∀ {r : ProdRule AppANT Bool} {j : ℕ},
        r ∈ G.rules → r.lhs = .ntD j → r ∈ appADRulesAux 0 bits := by
      intro r j hr hlhs
      simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append, List.mem_singleton] at hr
      rcases hr with (((hB | hD) | hW) | hA) | hC
      · exfalso
        have haux : ∀ m, ∀ r' ∈ appABRules m, ∀ j, r'.lhs ≠ .ntD j := by
          intro m; induction m with
          | zero =>
              simp only [appABRules, List.mem_cons, List.not_mem_nil, or_false]
              rintro r' (rfl | rfl) j h <;> cases h
          | succ m ih =>
              simp only [appABRules, List.mem_cons]
              rintro r' (rfl | hm) j h
              · cases h
              · exact ih r' hm j h
        exact haux k r hB j hlhs
      · exact hD
      · rw [hW] at hlhs; cases hlhs
      · exfalso
        have haux : ∀ m, ∀ r' ∈ appAARules m, ∀ j, r'.lhs ≠ .ntD j := by
          intro m; induction m with
          | zero =>
              simp only [appAARules, List.mem_cons, List.not_mem_nil, or_false]
              rintro r' (rfl | rfl) j h <;> cases h
          | succ m ih =>
              simp only [appAARules, List.mem_cons]
              rintro r' (rfl | rfl | hm) j h
              · cases h
              · cases h
              · exact ih r' hm j h
        exact haux k r hA j hlhs
      · exfalso
        have haux : ∀ p bs, ∀ r' ∈ appACRulesAux p bs, ∀ j, r'.lhs ≠ .ntD j := by
          intro p bs; induction bs generalizing p with
          | nil => simp [appACRulesAux]
          | cons x tl ih =>
              cases tl with
              | nil => simp [appACRulesAux]
              | cons y rest =>
                  simp only [appACRulesAux, List.mem_cons]
                  rintro r' (rfl | rfl | hm) j h
                  · cases h
                  · cases h
                  · exact ih (p + 1) r' hm j h
        exact haux 0 bits r hC j hlhs
    have hD_rule_spec : ∀ (p : ℕ) (bs : List ℕ) (r : ProdRule AppANT Bool) (j : ℕ),
        r ∈ appADRulesAux p bs → r.lhs = .ntD j →
        p ≤ j ∧
        ((∃ i, bs.drop (j - p) = [i] ∧ r.rhs = [.nt (.ntB i)]) ∨
         (∃ i rest, bs.drop (j - p) = i :: rest ∧ rest ≠ [] ∧
           r.rhs = [.nt (.ntB i), .nt (.ntD (j + 1))])) := by
      intro p bs
      induction bs generalizing p with
      | nil => simp [appADRulesAux]
      | cons i tl ih =>
          cases tl with
          | nil =>
              simp only [appADRulesAux, List.mem_singleton]
              rintro r j rfl hlhs
              cases hlhs
              exact ⟨le_rfl, Or.inl ⟨i, by simp, rfl⟩⟩
          | cons i2 rest =>
              simp only [appADRulesAux, List.mem_cons]
              rintro r j (rfl | hm) hlhs
              · cases hlhs
                exact ⟨le_rfl, Or.inr ⟨i, i2 :: rest, by simp, by simp, rfl⟩⟩
              · obtain ⟨hle, hcases⟩ := ih (p + 1) r j hm hlhs
                have hsub : j - p = (j - (p + 1)) + 1 := by omega
                refine ⟨by omega, ?_⟩
                rw [hsub, List.drop_succ_cons]
                exact hcases
    have hD_in : ∀ (p : ℕ) (bs : List ℕ) (j : ℕ), p ≤ j →
        (∀ i, bs.drop (j - p) = [i] → ⟨.ntD j, [.nt (.ntB i)]⟩ ∈ appADRulesAux p bs) ∧
        (∀ i rest, bs.drop (j - p) = i :: rest → rest ≠ [] →
          ⟨.ntD j, [.nt (.ntB i), .nt (.ntD (j + 1))]⟩ ∈ appADRulesAux p bs) := by
      intro p bs
      induction bs generalizing p with
      | nil =>
          intro j _
          exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
      | cons i tl ih =>
          cases tl with
          | nil =>
              intro j hle
              by_cases hjp : j = p
              · subst hjp
                exact ⟨fun i' h => by simp at h; subst h; simp [appADRulesAux],
                  fun _ _ h hne => by simp at h; exact absurd h.2 hne⟩
              · have hsub : j - p = (j - (p + 1)) + 1 := by omega
                rw [hsub, List.drop_succ_cons]
                exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
          | cons i2 rest =>
              intro j hle
              by_cases hjp : j = p
              · subst hjp
                exact ⟨fun _ h => by simp at h,
                  fun i' rest' h _ => by simp at h; obtain ⟨rfl, rfl⟩ := h; simp [appADRulesAux]⟩
              · have hsub : j - p = (j - (p + 1)) + 1 := by omega
                have hrec := ih (p + 1) j (by omega)
                rw [hsub, List.drop_succ_cons]
                exact ⟨fun i' h => List.mem_cons_of_mem _ (hrec.1 i' h),
                  fun i' r' h hne => List.mem_cons_of_mem _ (hrec.2 i' r' h hne)⟩
    have hD_mem_G : ∀ r ∈ appADRulesAux 0 bits, r ∈ G.rules := fun r hr => by
      simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append]; left; left; left; right; exact hr
    have hD_lang : ∀ (d : ℕ) (j : ℕ), j < bits.length → bits.length - j = d → ∀ w : List Bool,
        G.Derives [.nt (.ntD j)] (w.map Earley70ChartItemsCore.Symbol.term) ↔
          w.length = ((bits.drop j).map fun i => 2 ^ i).sum := by
      intro d
      induction d with
      | zero => intro j hj hd; omega
      | succ d ih =>
          intro j hj hd w
          have hdrop_ne : bits.drop j ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [List.length_drop, List.length_nil] at this; omega
          cases hdrop : bits.drop j with
          | nil => exact absurd hdrop hdrop_ne
          | cons i rest =>
              have hi_mem : i ∈ bits := by
                have : i ∈ bits.drop j := by rw [hdrop]; exact List.mem_cons_self ..
                exact List.mem_of_mem_drop this
              have hi_le : i ≤ k := mem_bitPositions_le hi_mem
              cases rest with
              | nil =>
                  rw [derives_single_iff_validTree]
                  constructor
                  · rintro ⟨t, ht, rfl⟩
                    obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
                    obtain ⟨_, hcases⟩ := hD_rule_spec 0 bits r j (hD_only hr hlhs) hlhs
                    simp only [Nat.sub_zero, hdrop] at hcases
                    rcases hcases with ⟨i', hEq, hrhs⟩ | ⟨_, _, hEq, hne, _⟩
                    · cases hEq; rw [hrhs] at hcs
                      cases hcs with
                      | @cons c _ _ _ hc hn =>
                        cases hn
                        have hlen := (hB_lang i hi_le c.yield).mp
                          (derives_single_iff_validTree.mpr ⟨c, hc, rfl⟩)
                        simpa using hlen
                    · cases hEq; exact absurd rfl hne
                  · intro hlen
                    simp only [List.map_singleton, List.sum_singleton] at hlen
                    obtain ⟨t, ht, hy⟩ := derives_single_iff_validTree.mp ((hB_lang i hi_le w).mpr hlen)
                    have hr := hD_mem_G _ ((hD_in 0 bits j (Nat.zero_le j)).1 i (by simpa using hdrop))
                    exact ⟨.node ⟨.ntD j, [.nt (.ntB i)]⟩ [t], .node hr (.cons ht .nil), by simpa using hy⟩
              | cons i2 rest' =>
                  have hdrop1 : bits.drop (j + 1) = i2 :: rest' := by
                    have h1 : (bits.drop j).drop 1 = bits.drop (j + 1) := by rw [List.drop_drop]
                    rw [← h1, hdrop]; rfl
                  have hj1 : j + 1 < bits.length := by
                    have := congrArg List.length hdrop; rw [List.length_drop] at this; simp at this; omega
                  rw [derives_single_iff_validTree]
                  constructor
                  · rintro ⟨t, ht, rfl⟩
                    obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
                    obtain ⟨_, hcases⟩ := hD_rule_spec 0 bits r j (hD_only hr hlhs) hlhs
                    simp only [Nat.sub_zero, hdrop] at hcases
                    rcases hcases with ⟨_, hEq, _⟩ | ⟨i', _, hEq, _, hrhs⟩
                    · cases hEq
                    · cases hEq; rw [hrhs] at hcs
                      cases hcs with
                      | @cons c₁ _ _ _ hc₁ hrest =>
                        cases hrest with
                        | @cons c₂ _ _ _ hc₂ hn =>
                          cases hn
                          have h1 := (hB_lang i hi_le c₁.yield).mp
                            (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
                          have h2 := (ih (j + 1) hj1 (by omega) c₂.yield).mp
                            (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
                          rw [hdrop1] at h2
                          simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil,
                            List.append_nil, List.length_append, h1, h2, List.map_cons,
                            List.sum_cons]
                  · intro hlen
                    simp only [List.map_cons, List.sum_cons] at hlen
                    have hsplit : w = w.take (2 ^ i) ++ w.drop (2 ^ i) := (List.take_append_drop ..).symm
                    have hl1 : (w.take (2 ^ i)).length = 2 ^ i := by
                      rw [List.length_take, Nat.min_eq_left (by rw [hlen]; exact Nat.le_add_right _ _)]
                    have hl2 : (w.drop (2 ^ i)).length =
                        ((bits.drop (j + 1)).map fun x => 2 ^ x).sum := by
                      rw [hdrop1, List.length_drop, hlen]; simp
                    obtain ⟨t₁, ht₁, hy₁⟩ := derives_single_iff_validTree.mp ((hB_lang i hi_le _).mpr hl1)
                    obtain ⟨t₂, ht₂, hy₂⟩ :=
                      derives_single_iff_validTree.mp ((ih (j + 1) hj1 (by omega) _).mpr hl2)
                    have hr := hD_mem_G _ ((hD_in 0 bits j (Nat.zero_le j)).2 i (i2 :: rest')
                      (by simpa using hdrop) (by simp))
                    exact ⟨.node ⟨.ntD j, [.nt (.ntB i), .nt (.ntD (j + 1))]⟩ [t₁, t₂],
                      .node hr (.cons ht₁ (.cons ht₂ .nil)), by simp [hy₁, hy₂, ← hsplit]⟩
    have hbits_pos : 0 < bits.length := List.length_pos_of_ne_nil (bitPositions_ne_nil (by omega))
    have hD0_lang : ∀ w : List Bool,
        G.Derives [.nt (.ntD 0)] (w.map Earley70ChartItemsCore.Symbol.term) ↔ w.length = n - 1 := by
      intro w
      rw [hD_lang bits.length 0 hbits_pos (Nat.sub_zero _), List.drop_zero, bitPositions_sum (by omega)]
    -- Layer 3: `W` derives `w` iff `w = true :: v ++ [true]` with `v.length = n - 1`.
    have hW_only : ∀ {r : ProdRule AppANT Bool}, r ∈ G.rules → r.lhs = .ntW →
        r = ⟨.ntW, [.term true, .nt (.ntD 0), .term true]⟩ := by
      intro r hr hlhs
      simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append, List.mem_singleton] at hr
      rcases hr with (((hB | hD) | hW) | hA) | hC
      · exfalso
        have haux : ∀ m, ∀ r' ∈ appABRules m, r'.lhs ≠ .ntW := by
          intro m; induction m with
          | zero =>
              simp only [appABRules, List.mem_cons, List.not_mem_nil, or_false]
              rintro r' (rfl | rfl) h <;> cases h
          | succ m ih => simp only [appABRules, List.mem_cons]; rintro r' (rfl | hm) h; cases h; exact ih r' hm h
        exact haux k r hB hlhs
      · exfalso
        have haux : ∀ p bs, ∀ r' ∈ appADRulesAux p bs, r'.lhs ≠ .ntW := by
          intro p bs; induction bs generalizing p with
          | nil => simp [appADRulesAux]
          | cons x tl ih =>
              cases tl with
              | nil => simp [appADRulesAux]
              | cons y rest =>
                  simp only [appADRulesAux, List.mem_cons]
                  rintro r' (rfl | hm) h; cases h; exact ih (p + 1) r' hm h
        exact haux 0 bits r hD hlhs
      · exact hW
      · exfalso
        have haux : ∀ m, ∀ r' ∈ appAARules m, r'.lhs ≠ .ntW := by
          intro m; induction m with
          | zero =>
              simp only [appAARules, List.mem_cons, List.not_mem_nil, or_false]
              rintro r' (rfl | rfl) h <;> cases h
          | succ m ih =>
              simp only [appAARules, List.mem_cons]
              rintro r' (rfl | rfl | hm) h; cases h; cases h; exact ih r' hm h
        exact haux k r hA hlhs
      · exfalso
        have haux : ∀ p bs, ∀ r' ∈ appACRulesAux p bs, r'.lhs ≠ .ntW := by
          intro p bs; induction bs generalizing p with
          | nil => simp [appACRulesAux]
          | cons x tl ih =>
              cases tl with
              | nil => simp [appACRulesAux]
              | cons y rest =>
                  simp only [appACRulesAux, List.mem_cons]
                  rintro r' (rfl | rfl | hm) h; cases h; cases h; exact ih (p + 1) r' hm h
        exact haux 0 bits r hC hlhs
    have hW_lang : ∀ w : List Bool,
        G.Derives [.nt .ntW] (w.map Earley70ChartItemsCore.Symbol.term) ↔
          ∃ v : List Bool, v.length = n - 1 ∧ w = [true] ++ v ++ [true] := by
      intro w
      rw [derives_single_iff_validTree]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
        rw [hW_only hr hlhs] at hcs
        cases hcs with
        | @cons c₁ _ _ _ hc₁ hr1 =>
          cases hr1 with
          | @cons c₂ _ _ _ hc₂ hr2 =>
            cases hr2 with
            | @cons c₃ _ _ _ hc₃ hn =>
              cases hn; cases hc₁; cases hc₃
              have hv := (hD0_lang c₂.yield).mp (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
              exact ⟨c₂.yield, hv, by simp⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨t, ht, hy⟩ := derives_single_iff_validTree.mp ((hD0_lang v).mpr hv)
        have hr : ⟨AppANT.ntW, [.term true, .nt (.ntD 0), .term true]⟩ ∈ G.rules := by
          simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append, List.mem_singleton]
          left; left; right; trivial
        exact ⟨.node ⟨.ntW, [.term true, .nt (.ntD 0), .term true]⟩ [.leaf true, t, .leaf true],
          .node hr (.cons (.leaf true) (.cons ht (.cons (.leaf true) .nil))),
          by simp [hy]⟩
    -- Layer 4: `A_i` (`i <= k`) derives `w` iff `w = u ++ Wword ++ z` with `|u| + |z| = 2^i`.
    have hA_mem_G : ∀ r ∈ appAARules k, r ∈ G.rules := fun r hr => by
      simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append]; left; right; exact hr
    have hA_only : ∀ {r : ProdRule AppANT Bool} {i : ℕ},
        r ∈ G.rules → r.lhs = .ntA i → r ∈ appAARules k := by
      intro r i hr hlhs
      simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append, List.mem_singleton] at hr
      rcases hr with (((hB | hD) | hW) | hA) | hC
      · exfalso
        have haux : ∀ m, ∀ r' ∈ appABRules m, ∀ j, r'.lhs ≠ .ntA j := by
          intro m; induction m with
          | zero =>
              simp only [appABRules, List.mem_cons, List.not_mem_nil, or_false]
              rintro r' (rfl | rfl) j h <;> cases h
          | succ m ih => simp only [appABRules, List.mem_cons]; rintro r' (rfl | hm) j h; cases h; exact ih r' hm j h
        exact haux k r hB i hlhs
      · exfalso
        have haux : ∀ p bs, ∀ r' ∈ appADRulesAux p bs, ∀ j, r'.lhs ≠ .ntA j := by
          intro p bs; induction bs generalizing p with
          | nil => simp [appADRulesAux]
          | cons x tl ih =>
              cases tl with
              | nil => simp [appADRulesAux]
              | cons y rest =>
                  simp only [appADRulesAux, List.mem_cons]
                  rintro r' (rfl | hm) j h; cases h; exact ih (p + 1) r' hm j h
        exact haux 0 bits r hD i hlhs
      · rw [hW] at hlhs; cases hlhs
      · exact hA
      · exfalso
        have haux : ∀ p bs, ∀ r' ∈ appACRulesAux p bs, ∀ j, r'.lhs ≠ .ntA j := by
          intro p bs; induction bs generalizing p with
          | nil => simp [appACRulesAux]
          | cons x tl ih =>
              cases tl with
              | nil => simp [appACRulesAux]
              | cons y rest =>
                  simp only [appACRulesAux, List.mem_cons]
                  rintro r' (rfl | rfl | hm) j h; cases h; cases h; exact ih (p + 1) r' hm j h
        exact haux 0 bits r hC i hlhs
    have hA_in : ∀ {m i : ℕ}, i ≤ m →
        (i = 0 → ⟨.ntA 0, [.nt (.ntB 0), .nt .ntW]⟩ ∈ appAARules m ∧
          ⟨.ntA 0, [.nt .ntW, .nt (.ntB 0)]⟩ ∈ appAARules m) ∧
        (∀ j, i = j + 1 → ⟨.ntA (j + 1), [.nt (.ntB j), .nt (.ntA j)]⟩ ∈ appAARules m ∧
          ⟨.ntA (j + 1), [.nt (.ntA j), .nt (.ntB j)]⟩ ∈ appAARules m) := by
      intro m
      induction m with
      | zero =>
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact ⟨fun _ => by simp [appAARules], fun j hj => by cases hj⟩
      | succ m ih =>
          intro i hi
          by_cases htop : i = m + 1
          · subst htop
            exact ⟨(fun h => by cases h), (fun j hj => by cases hj; simp [appAARules])⟩
          · have hrec := ih (i := i) (by omega)
            exact ⟨fun h0 => ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrec.1 h0).1),
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrec.1 h0).2)⟩,
              fun j hj => ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrec.2 j hj).1),
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrec.2 j hj).2)⟩⟩
    have hA_rhs : ∀ {m : ℕ} {r : ProdRule AppANT Bool}, r ∈ appAARules m →
        (r.lhs = .ntA 0 ∧ (r.rhs = [.nt (.ntB 0), .nt .ntW] ∨ r.rhs = [.nt .ntW, .nt (.ntB 0)])) ∨
        (∃ j, r.lhs = .ntA (j + 1) ∧
          (r.rhs = [.nt (.ntB j), .nt (.ntA j)] ∨ r.rhs = [.nt (.ntA j), .nt (.ntB j)])) := by
      intro m
      induction m with
      | zero =>
          intro r hr
          simp only [appAARules, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inl ⟨rfl, Or.inr rfl⟩
      | succ m ih =>
          intro r hr
          simp only [appAARules, List.mem_cons] at hr
          rcases hr with rfl | rfl | hm
          · exact Or.inr ⟨m, rfl, Or.inl rfl⟩
          · exact Or.inr ⟨m, rfl, Or.inr rfl⟩
          · exact ih hm
    have hA_lang : ∀ i ≤ k, ∀ w : List Bool,
        G.Derives [.nt (.ntA i)] (w.map Earley70ChartItemsCore.Symbol.term) ↔
          ∃ u v z : List Bool, u.length + z.length = 2 ^ i ∧ v.length = n - 1 ∧
            w = u ++ [true] ++ v ++ [true] ++ z := by
      intro i
      induction i with
      | zero =>
          intro _ w
          rw [derives_single_iff_validTree]
          constructor
          · rintro ⟨t, ht, rfl⟩
            obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
            rcases hA_rhs (hA_only hr hlhs) with ⟨_, hrhs | hrhs⟩ | ⟨j, hj, _⟩
            · rw [hrhs] at hcs
              cases hcs with
              | @cons c₁ _ _ _ hc₁ hr' =>
                cases hr' with
                | @cons c₂ _ _ _ hc₂ hn =>
                  cases hn
                  have h1 := (hB_lang 0 (Nat.zero_le k) c₁.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
                  obtain ⟨v, hv, hy2⟩ := (hW_lang c₂.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
                  exact ⟨c₁.yield, v, [], by simp [h1], hv, by simp [hy2, List.append_assoc]⟩
            · rw [hrhs] at hcs
              cases hcs with
              | @cons c₁ _ _ _ hc₁ hr' =>
                cases hr' with
                | @cons c₂ _ _ _ hc₂ hn =>
                  cases hn
                  obtain ⟨v, hv, hy1⟩ := (hW_lang c₁.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
                  have h2 := (hB_lang 0 (Nat.zero_le k) c₂.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
                  exact ⟨[], v, c₂.yield, by simp [h2], hv, by simp [hy1, List.append_assoc]⟩
            · rw [hlhs] at hj; cases hj
          · rintro ⟨u, v, z, huz, hv, rfl⟩
            obtain ⟨tW, htW, hyW⟩ := derives_single_iff_validTree.mp
              ((hW_lang ([true] ++ v ++ [true])).mpr ⟨v, hv, rfl⟩)
            have h0 := (hA_in (Nat.zero_le k)).1 rfl
            by_cases hu0 : u.length = 0
            · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0
              have hz1 : z.length = 2 ^ 0 := by omega
              obtain ⟨tB, htB, hyB⟩ := derives_single_iff_validTree.mp ((hB_lang 0 (Nat.zero_le k) z).mpr hz1)
              exact ⟨.node ⟨.ntA 0, [.nt .ntW, .nt (.ntB 0)]⟩ [tW, tB],
                .node (hA_mem_G _ h0.2) (.cons htW (.cons htB .nil)),
                by simp [hu_nil, hyW, hyB, List.append_assoc]⟩
            · have hz_nil : z = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hu1 : u.length = 2 ^ 0 := by omega
              obtain ⟨tB, htB, hyB⟩ := derives_single_iff_validTree.mp ((hB_lang 0 (Nat.zero_le k) u).mpr hu1)
              exact ⟨.node ⟨.ntA 0, [.nt (.ntB 0), .nt .ntW]⟩ [tB, tW],
                .node (hA_mem_G _ h0.1) (.cons htB (.cons htW .nil)),
                by simp [hz_nil, hyW, hyB, List.append_assoc]⟩
      | succ i ih =>
          intro hi w
          rw [derives_single_iff_validTree]
          constructor
          · rintro ⟨t, ht, rfl⟩
            obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
            rcases hA_rhs (hA_only hr hlhs) with ⟨h0, _⟩ | ⟨j, hj, hrhs | hrhs⟩
            · rw [hlhs] at h0; cases h0
            · rw [hlhs] at hj; cases hj; rw [hrhs] at hcs
              cases hcs with
              | @cons c₁ _ _ _ hc₁ hr' =>
                cases hr' with
                | @cons c₂ _ _ _ hc₂ hn =>
                  cases hn
                  have h1 := (hB_lang i (by omega) c₁.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
                  obtain ⟨u, v, z, huz, hv, hy2⟩ := (ih (by omega) c₂.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
                  exact ⟨c₁.yield ++ u, v, z, by simp [h1, Nat.pow_succ]; omega, hv,
                    by simp [hy2, List.append_assoc]⟩
            · rw [hlhs] at hj; cases hj; rw [hrhs] at hcs
              cases hcs with
              | @cons c₁ _ _ _ hc₁ hr' =>
                cases hr' with
                | @cons c₂ _ _ _ hc₂ hn =>
                  cases hn
                  obtain ⟨u, v, z, huz, hv, hy1⟩ := (ih (by omega) c₁.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
                  have h2 := (hB_lang i (by omega) c₂.yield).mp
                    (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
                  exact ⟨u, v, z ++ c₂.yield, by simp [h2, Nat.pow_succ]; omega, hv,
                    by simp [hy1, List.append_assoc]⟩
          · rintro ⟨u, v, z, huz, hv, rfl⟩
            have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
            have hrules := (hA_in hi).2 i rfl
            by_cases hcmp : 2 ^ i ≤ u.length
            · let u₁ := u.take (2 ^ i)
              let u₂ := u.drop (2 ^ i)
              have hu1 : u₁.length = 2 ^ i := by simp [u₁]; omega
              have hu2 : u₂.length + z.length = 2 ^ i := by simp [u₂]; omega
              obtain ⟨tB, htB, hyB⟩ := derives_single_iff_validTree.mp ((hB_lang i (by omega) u₁).mpr hu1)
              obtain ⟨tA, htA, hyA⟩ := derives_single_iff_validTree.mp
                ((ih (by omega) _).mpr ⟨u₂, v, z, hu2, hv, rfl⟩)
              exact ⟨.node ⟨.ntA (i + 1), [.nt (.ntB i), .nt (.ntA i)]⟩ [tB, tA],
                .node (hA_mem_G _ hrules.1) (.cons htB (.cons htA .nil)), by
                  simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil,
                    List.append_nil, hyB, hyA, ← List.append_assoc, u₁, u₂, List.take_append_drop]⟩
            · let z₁ := z.take (2 ^ i - u.length)
              let z₂ := z.drop (2 ^ i - u.length)
              have hz1 : u.length + z₁.length = 2 ^ i := by simp [z₁]; omega
              have hz2 : z₂.length = 2 ^ i := by simp [z₂]; omega
              obtain ⟨tA, htA, hyA⟩ := derives_single_iff_validTree.mp
                ((ih (by omega) _).mpr ⟨u, v, z₁, hz1, hv, rfl⟩)
              obtain ⟨tB, htB, hyB⟩ := derives_single_iff_validTree.mp ((hB_lang i (by omega) z₂).mpr hz2)
              exact ⟨.node ⟨.ntA (i + 1), [.nt (.ntA i), .nt (.ntB i)]⟩ [tA, tB],
                .node (hA_mem_G _ hrules.2) (.cons htA (.cons htB .nil)), by
                  simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil,
                    List.append_nil, hyA, hyB, List.append_assoc, z₁, z₂, List.take_append_drop]⟩
    -- Layer 5: `C_j` derives `w` iff `w = u ++ [true] ++ v ++ [true] ++ z` with `|u| + |z| = sum(bits.drop j)`.
    have hC_only : ∀ {r : ProdRule AppANT Bool} {j : ℕ},
        r ∈ G.rules → r.lhs = .ntC j → r ∈ appACRulesAux 0 bits := by
      intro r j hr hlhs
      simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append, List.mem_singleton] at hr
      rcases hr with (((hB | hD) | hW) | hA) | hC
      · exfalso
        have haux : ∀ m, ∀ r' ∈ appABRules m, ∀ j, r'.lhs ≠ .ntC j := by
          intro m; induction m with
          | zero =>
              simp only [appABRules, List.mem_cons, List.not_mem_nil, or_false]
              rintro r' (rfl | rfl) j h <;> cases h
          | succ m ih => simp only [appABRules, List.mem_cons]; rintro r' (rfl | hm) j h; cases h; exact ih r' hm j h
        exact haux k r hB j hlhs
      · exfalso
        have haux : ∀ p bs, ∀ r' ∈ appADRulesAux p bs, ∀ j, r'.lhs ≠ .ntC j := by
          intro p bs; induction bs generalizing p with
          | nil => simp [appADRulesAux]
          | cons x tl ih =>
              cases tl with
              | nil => simp [appADRulesAux]
              | cons y rest =>
                  simp only [appADRulesAux, List.mem_cons]
                  rintro r' (rfl | hm) j h; cases h; exact ih (p + 1) r' hm j h
        exact haux 0 bits r hD j hlhs
      · rw [hW] at hlhs; cases hlhs
      · exfalso
        have haux : ∀ m, ∀ r' ∈ appAARules m, ∀ j, r'.lhs ≠ .ntC j := by
          intro m; induction m with
          | zero =>
              simp only [appAARules, List.mem_cons, List.not_mem_nil, or_false]
              rintro r' (rfl | rfl) j h <;> cases h
          | succ m ih =>
              simp only [appAARules, List.mem_cons]
              rintro r' (rfl | rfl | hm) j h; cases h; cases h; exact ih r' hm j h
        exact haux k r hA j hlhs
      · exact hC
    have hC_rule_spec : ∀ (p : ℕ) (bs : List ℕ) (r : ProdRule AppANT Bool) (j : ℕ),
        r ∈ appACRulesAux p bs → r.lhs = .ntC j →
        p ≤ j ∧
        ((∃ i, bs.drop (j - p) = [i] ∧ r.rhs = [.nt (.ntA i)]) ∨
         (∃ i rest, bs.drop (j - p) = i :: rest ∧ rest ≠ [] ∧
           (r.rhs = [.nt (.ntA i), .nt (.ntD (j + 1))] ∨
            r.rhs = [.nt (.ntB i), .nt (.ntC (j + 1))]))) := by
      intro p bs
      induction bs generalizing p with
      | nil => simp [appACRulesAux]
      | cons i tl ih =>
          cases tl with
          | nil =>
              simp only [appACRulesAux, List.mem_singleton]
              rintro r j rfl hlhs; cases hlhs
              exact ⟨le_rfl, Or.inl ⟨i, by simp, rfl⟩⟩
          | cons i2 rest =>
              simp only [appACRulesAux, List.mem_cons]
              rintro r j (rfl | rfl | hm) hlhs
              · cases hlhs
                exact ⟨le_rfl, Or.inr ⟨i, i2 :: rest, by simp, by simp, Or.inl rfl⟩⟩
              · cases hlhs
                exact ⟨le_rfl, Or.inr ⟨i, i2 :: rest, by simp, by simp, Or.inr rfl⟩⟩
              · obtain ⟨hle, hcases⟩ := ih (p + 1) r j hm hlhs
                have hsub : j - p = (j - (p + 1)) + 1 := by omega
                refine ⟨by omega, ?_⟩
                rw [hsub, List.drop_succ_cons]
                exact hcases
    have hC_in : ∀ (p : ℕ) (bs : List ℕ) (j : ℕ), p ≤ j →
        (∀ i, bs.drop (j - p) = [i] → ⟨.ntC j, [.nt (.ntA i)]⟩ ∈ appACRulesAux p bs) ∧
        (∀ i rest, bs.drop (j - p) = i :: rest → rest ≠ [] →
          ⟨.ntC j, [.nt (.ntA i), .nt (.ntD (j + 1))]⟩ ∈ appACRulesAux p bs ∧
          ⟨.ntC j, [.nt (.ntB i), .nt (.ntC (j + 1))]⟩ ∈ appACRulesAux p bs) := by
      intro p bs
      induction bs generalizing p with
      | nil => intro j _; exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
      | cons i tl ih =>
          cases tl with
          | nil =>
              intro j hle
              by_cases hjp : j = p
              · subst hjp
                exact ⟨fun i' h => by simp at h; subst h; simp [appACRulesAux],
                  fun _ _ h hne => by simp at h; exact absurd h.2 hne⟩
              · have hsub : j - p = (j - (p + 1)) + 1 := by omega
                rw [hsub, List.drop_succ_cons]
                exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
          | cons i2 rest =>
              intro j hle
              by_cases hjp : j = p
              · subst hjp
                exact ⟨fun _ h => by simp at h,
                  fun i' rest' h _ => by simp at h; obtain ⟨rfl, rfl⟩ := h; simp [appACRulesAux]⟩
              · have hsub : j - p = (j - (p + 1)) + 1 := by omega
                have hrec := ih (p + 1) j (by omega)
                rw [hsub, List.drop_succ_cons]
                exact ⟨fun i' h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrec.1 i' h)),
                  fun i' r' h hne =>
                    ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrec.2 i' r' h hne).1),
                     List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrec.2 i' r' h hne).2)⟩⟩
    have hC_mem_G : ∀ r ∈ appACRulesAux 0 bits, r ∈ G.rules := fun r hr => by
      simp only [G, appACFG, hnot1, ↓reduceIte, List.mem_append]; right; exact hr
    have hC_lang : ∀ (d : ℕ) (j : ℕ), j < bits.length → bits.length - j = d → ∀ w : List Bool,
        G.Derives [.nt (.ntC j)] (w.map Earley70ChartItemsCore.Symbol.term) ↔
          ∃ u v z : List Bool, u.length + z.length = ((bits.drop j).map fun i => 2 ^ i).sum ∧
            v.length = n - 1 ∧ w = u ++ [true] ++ v ++ [true] ++ z := by
      intro d
      induction d with
      | zero => intro j hj hd; omega
      | succ d ih =>
          intro j hj hd w
          have hdrop_ne : bits.drop j ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [List.length_drop, List.length_nil] at this; omega
          cases hdrop : bits.drop j with
          | nil => exact absurd hdrop hdrop_ne
          | cons i rest =>
              have hi_mem : i ∈ bits :=
                List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
              have hi_le : i ≤ k := mem_bitPositions_le hi_mem
              cases rest with
              | nil =>
                  rw [derives_single_iff_validTree]
                  constructor
                  · rintro ⟨t, ht, rfl⟩
                    obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
                    obtain ⟨_, hcases⟩ := hC_rule_spec 0 bits r j (hC_only hr hlhs) hlhs
                    simp only [Nat.sub_zero, hdrop] at hcases
                    rcases hcases with ⟨i', hEq, hrhs⟩ | ⟨_, _, hEq, hne, _⟩
                    · cases hEq; rw [hrhs] at hcs
                      cases hcs with
                      | @cons c _ _ _ hc hn =>
                        cases hn
                        obtain ⟨u, v, z, huz, hv, hy⟩ := (hA_lang i hi_le c.yield).mp
                          (derives_single_iff_validTree.mpr ⟨c, hc, rfl⟩)
                        exact ⟨u, v, z, by simpa using huz, hv, by simpa using hy⟩
                    · cases hEq; exact absurd rfl hne
                  · rintro ⟨u, v, z, huz, hv, rfl⟩
                    simp only [List.map_singleton, List.sum_singleton] at huz
                    obtain ⟨t, ht, hy⟩ := derives_single_iff_validTree.mp
                      ((hA_lang i hi_le _).mpr ⟨u, v, z, huz, hv, rfl⟩)
                    have hr := hC_mem_G _ ((hC_in 0 bits j (Nat.zero_le j)).1 i (by simpa using hdrop))
                    exact ⟨.node ⟨.ntC j, [.nt (.ntA i)]⟩ [t], .node hr (.cons ht .nil), by simpa using hy⟩
              | cons i2 rest' =>
                  have hdrop1 : bits.drop (j + 1) = i2 :: rest' := by
                    have h1 : (bits.drop j).drop 1 = bits.drop (j + 1) := by rw [List.drop_drop]
                    rw [← h1, hdrop]; rfl
                  have hj1 : j + 1 < bits.length := by
                    have := congrArg List.length hdrop; rw [List.length_drop] at this; simp at this; omega
                  rw [derives_single_iff_validTree]
                  constructor
                  · rintro ⟨t, ht, rfl⟩
                    obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
                    obtain ⟨_, hcases⟩ := hC_rule_spec 0 bits r j (hC_only hr hlhs) hlhs
                    simp only [Nat.sub_zero, hdrop] at hcases
                    rcases hcases with ⟨_, hEq, _⟩ | ⟨i', _, hEq, _, hrhs | hrhs⟩
                    · cases hEq
                    · cases hEq; rw [hrhs] at hcs
                      cases hcs with
                      | @cons c₁ _ _ _ hc₁ hr' =>
                        cases hr' with
                        | @cons c₂ _ _ _ hc₂ hn =>
                          cases hn
                          obtain ⟨u, v, z, huz, hv, hy1⟩ := (hA_lang i hi_le c₁.yield).mp
                            (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
                          have h2 := (hD_lang d (j + 1) hj1 (by omega) c₂.yield).mp
                            (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
                          rw [hdrop1] at h2
                          exact ⟨u, v, z ++ c₂.yield, by simp [h2, List.map_cons, List.sum_cons]; omega,
                            hv, by simp [hy1, List.append_assoc]⟩
                    · cases hEq; rw [hrhs] at hcs
                      cases hcs with
                      | @cons c₁ _ _ _ hc₁ hr' =>
                        cases hr' with
                        | @cons c₂ _ _ _ hc₂ hn =>
                          cases hn
                          have h1 := (hB_lang i hi_le c₁.yield).mp
                            (derives_single_iff_validTree.mpr ⟨c₁, hc₁, rfl⟩)
                          obtain ⟨u, v, z, huz, hv, hy2⟩ := (ih (j + 1) hj1 (by omega) c₂.yield).mp
                            (derives_single_iff_validTree.mpr ⟨c₂, hc₂, rfl⟩)
                          rw [hdrop1] at huz
                          simp only [List.map_cons, List.sum_cons] at huz
                          exact ⟨c₁.yield ++ u, v, z, by simp [h1, List.map_cons, List.sum_cons]; omega,
                            hv, by simp [hy2, List.append_assoc]⟩
                  · rintro ⟨u, v, z, huz, hv, rfl⟩
                    simp only [List.map_cons, List.sum_cons] at huz
                    have hpow_ge : 0 ≤ 2 ^ i2 := Nat.zero_le _
                    have hrules := (hC_in 0 bits j (Nat.zero_le j)).2 i (i2 :: rest')
                      (by simpa using hdrop) (by simp)
                    by_cases hcmp : 2 ^ i ≤ u.length
                    · let u₁ := u.take (2 ^ i)
                      let u₂ := u.drop (2 ^ i)
                      have hu1 : u₁.length = 2 ^ i := by simp [u₁]; omega
                      have hu2 : u₂.length + z.length =
                          ((bits.drop (j + 1)).map fun x => 2 ^ x).sum := by
                        rw [hdrop1]; simp [u₂]; omega
                      obtain ⟨tB, htB, hyB⟩ := derives_single_iff_validTree.mp ((hB_lang i hi_le u₁).mpr hu1)
                      obtain ⟨tC, htC, hyC⟩ := derives_single_iff_validTree.mp
                        ((ih (j + 1) hj1 (by omega) _).mpr ⟨u₂, v, z, hu2, hv, rfl⟩)
                      exact ⟨.node ⟨.ntC j, [.nt (.ntB i), .nt (.ntC (j + 1))]⟩ [tB, tC],
                        .node (hC_mem_G _ hrules.2) (.cons htB (.cons htC .nil)), by
                          simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil,
                            List.append_nil, hyB, hyC, ← List.append_assoc, u₁, u₂,
                            List.take_append_drop]⟩
                    · let z₁ := z.take (2 ^ i - u.length)
                      let z₂ := z.drop (2 ^ i - u.length)
                      have hz1 : u.length + z₁.length = 2 ^ i := by simp [z₁]; omega
                      have hz2 : z₂.length = ((bits.drop (j + 1)).map fun x => 2 ^ x).sum := by
                        rw [hdrop1]; simp [z₂]; omega
                      obtain ⟨tA, htA, hyA⟩ := derives_single_iff_validTree.mp
                        ((hA_lang i hi_le _).mpr ⟨u, v, z₁, hz1, hv, rfl⟩)
                      obtain ⟨tD, htD, hyD⟩ := derives_single_iff_validTree.mp
                        ((hD_lang d (j + 1) hj1 (by omega) z₂).mpr hz2)
                      exact ⟨.node ⟨.ntC j, [.nt (.ntA i), .nt (.ntD (j + 1))]⟩ [tA, tD],
                        .node (hC_mem_G _ hrules.1) (.cons htA (.cons htD .nil)), by
                          simp only [ParseTree.yield_node, forestYield_cons, forestYield_nil,
                            List.append_nil, hyA, hyD, List.append_assoc, z₁, z₂,
                            List.take_append_drop]⟩
    ext w
    change G.Derives [.nt G.start] (w.map Earley70ChartItemsCore.Symbol.term) ↔ w ∈ mvsLang n
    have hstart : G.start = .ntC 0 := by simp [G, appACFG, hnot1]
    rw [hstart, hC_lang bits.length 0 hbits_pos (Nat.sub_zero _), List.drop_zero,
      bitPositions_sum (by omega), mem_mvsLang_iff_decomp]
    constructor
    · rintro ⟨u, v, z, huz, hv, rfl⟩
      exact ⟨u.length, by omega, u, v, z, rfl, hv, by omega, rfl⟩
    · rintro ⟨m0, hm0, u, v, z, hu, hv, hz, rfl⟩
      exact ⟨u, v, z, by omega, hv, rfl⟩

/-- Convert a sentential form of `EarleyCFG` to a sentential form of `earleyToMathlibCFG`. -/
def earleySymToMathlib {N T : Type} :
    Earley70ChartItemsCore.Symbol N T → _root_.Symbol T N
  | .nt A => .nonterminal A
  | .term a => .terminal a

/-- Convert a production rule of `EarleyCFG` to a Mathlib `ContextFreeRule`. -/
def earleyRuleToMathlib {N T : Type} (r : ProdRule N T) : ContextFreeRule T N :=
  ⟨r.lhs, r.rhs.map earleySymToMathlib⟩

/-- Convert an `EarleyCFG N T` into a Mathlib `ContextFreeGrammar T` preserving language and
bounding `MF71.cfgRuleCount` and `MF71.cfgSize`. -/
def earleyToMathlibCFG {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : EarleyCFG N T) : ContextFreeGrammar T where
  NT := N
  initial := G.start
  rules := (G.rules.map earleyRuleToMathlib).toFinset

/-- `earleySymToMathlib` is injective. -/
theorem earleySymToMathlib_injective {N T : Type} :
    Function.Injective (earleySymToMathlib (N := N) (T := T)) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp [earleySymToMathlib] at h ⊢ <;> exact h

/-- Language equivalence `(earleyToMathlibCFG G).language = earleyLang G`. -/
theorem earleyToMathlibCFG_language {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : EarleyCFG N T) :
    (earleyToMathlibCFG G).language = earleyLang G := by
  have hstep_fwd : ∀ {s₁ s₂ : List (Earley70ChartItemsCore.Symbol N T)},
      G.Step s₁ s₂ →
      (earleyToMathlibCFG G).Produces (s₁.map earleySymToMathlib) (s₂.map earleySymToMathlib) := by
    intro s₁ s₂ h
    cases h with
    | @mk u v r hr =>
        have hrule : earleyRuleToMathlib r ∈ (earleyToMathlibCFG G).rules :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
        refine ⟨earleyRuleToMathlib r, hrule, ?_⟩
        rw [ContextFreeRule.rewrites_iff]
        refine ⟨u.map earleySymToMathlib, v.map earleySymToMathlib, ?_, ?_⟩
        · exact (by simp [List.map_append, earleySymToMathlib] :
            (u ++ [Earley70ChartItemsCore.Symbol.nt r.lhs] ++ v).map earleySymToMathlib =
              u.map earleySymToMathlib ++ [_root_.Symbol.nonterminal r.lhs] ++
                v.map earleySymToMathlib)
        · exact (by simp [List.map_append] :
            (u ++ r.rhs ++ v).map earleySymToMathlib =
              u.map earleySymToMathlib ++ r.rhs.map earleySymToMathlib ++
                v.map earleySymToMathlib)
  have hder_fwd : ∀ {s₁ s₂ : List (Earley70ChartItemsCore.Symbol N T)},
      G.Derives s₁ s₂ →
      (earleyToMathlibCFG G).Derives (s₁.map earleySymToMathlib) (s₂.map earleySymToMathlib) := by
    intro s₁ s₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact Relation.ReflTransGen.tail ih (hstep_fwd hst)
  have hstep_bwd : ∀ {s₁ : List (Earley70ChartItemsCore.Symbol N T)}
      {t₂ : List (_root_.Symbol T N)},
      (earleyToMathlibCFG G).Produces (s₁.map earleySymToMathlib) t₂ →
      ∃ s₂, t₂ = s₂.map earleySymToMathlib ∧ G.Step s₁ s₂ := by
    intro s₁ t₂ ⟨rM, hrM, hrew⟩
    have hrM' : rM ∈ G.rules.map earleyRuleToMathlib :=
      (@List.mem_toFinset (ContextFreeRule T N) _ (G.rules.map earleyRuleToMathlib) rM).mp hrM
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrM'
    obtain ⟨p, q, hpq, ht2⟩ := ContextFreeRule.rewrites_iff.mp hrew
    have hsplit : ∃ u v : List (Earley70ChartItemsCore.Symbol N T),
        s₁ = u ++ [.nt r.lhs] ++ v ∧
        p = u.map earleySymToMathlib ∧ q = v.map earleySymToMathlib := by
      have haux : ∀ (xs : List (Earley70ChartItemsCore.Symbol N T))
          (a b : List (_root_.Symbol T N)),
          xs.map earleySymToMathlib = a ++ [_root_.Symbol.nonterminal r.lhs] ++ b →
          ∃ u v, xs = u ++ [.nt r.lhs] ++ v ∧
            a = u.map earleySymToMathlib ∧ b = v.map earleySymToMathlib := by
        intro xs
        induction xs with
        | nil => intro a b h; cases a <;> simp at h
        | cons x tl ih =>
            intro a b h
            cases a with
            | nil =>
                simp only [List.map_cons, List.nil_append, List.singleton_append,
                  List.cons.injEq] at h
                have hx : x = .nt r.lhs := earleySymToMathlib_injective h.1
                exact ⟨[], tl, by simp [hx], rfl, h.2.symm⟩
            | cons a₀ a' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
                obtain ⟨u, v, htl, ha', hb'⟩ := ih a' b h.2
                exact ⟨x :: u, v, by simp [htl], by simp [h.1, ha'], hb'⟩
      exact haux s₁ p q hpq
    obtain ⟨u, v, rfl, rfl, rfl⟩ := hsplit
    refine ⟨u ++ r.rhs ++ v, ?_, EarleyCFG.Step.mk hr⟩
    rw [List.map_append, List.map_append]
    exact ht2
  have hder_bwd : ∀ {t₁ t₂ : List (_root_.Symbol T N)},
      (earleyToMathlibCFG G).Derives t₁ t₂ → ∀ (s₁ : List (Earley70ChartItemsCore.Symbol N T)),
      t₁ = s₁.map earleySymToMathlib →
      ∃ s₂, t₂ = s₂.map earleySymToMathlib ∧ G.Derives s₁ s₂ := by
    intro t₁ t₂ h
    induction h with
    | refl => intro s₁ ht1; exact ⟨s₁, ht1, EarleyCFG.Derives.refl G s₁⟩
    | tail _ hprod ih =>
        intro s₁ ht1
        obtain ⟨sm, hsm, hder1⟩ := ih s₁ ht1
        obtain ⟨s₂, hs₂, hst⟩ := hstep_bwd (hsm ▸ hprod)
        exact ⟨s₂, hs₂, hder1.trans (EarleyCFG.Derives.single hst)⟩
  ext w
  constructor
  · intro hw
    have hM : (earleyToMathlibCFG G).Derives
        ([Earley70ChartItemsCore.Symbol.nt G.start].map earleySymToMathlib)
        (w.map _root_.Symbol.terminal) := hw
    obtain ⟨s₂, hs₂, hder⟩ := hder_bwd hM [.nt G.start] rfl
    have hs2_eq : s₂ = w.map Earley70ChartItemsCore.Symbol.term := by
      apply List.map_injective_iff.mpr earleySymToMathlib_injective
      rw [← hs₂, List.map_map]; rfl
    change G.Derives [.nt G.start] (w.map Earley70ChartItemsCore.Symbol.term)
    exact hs2_eq ▸ hder
  · intro hw
    have hM := hder_fwd hw
    have hmap :
        (w.map Earley70ChartItemsCore.Symbol.term).map (earleySymToMathlib (N := N) (T := T)) =
          w.map _root_.Symbol.terminal := by
      rw [List.map_map]; rfl
    exact Eq.subst
      (motive := fun l : List (_root_.Symbol T N) =>
        (earleyToMathlibCFG G).Derives [_root_.Symbol.nonterminal G.start] l)
      hmap hM

/-- Size bridge linking `MF71.cfgRuleCount` and `MF71.cfgSize` of `earleyToMathlibCFG G` to
`G.rules.length` and `mvsGrammarSize G`. -/
theorem earleyToMathlibCFG_size_le {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : EarleyCFG N T) :
    cfgRuleCount (earleyToMathlibCFG G) ≤ G.rules.length ∧
    cfgSize (earleyToMathlibCFG G) ≤ mvsGrammarSize G + 2 * G.rules.length := by
  have hrc : cfgRuleCount (earleyToMathlibCFG G) ≤ G.rules.length := by
    dsimp only [cfgRuleCount, earleyToMathlibCFG]
    exact Nat.le_trans (List.toFinset_card_le _) (by simp)
  have hsz : cfgSize (earleyToMathlibCFG G) ≤ mvsGrammarSize G + 2 * G.rules.length := by
    dsimp only [cfgSize, earleyToMathlibCFG, mvsGrammarSize]
    have hsum_le : ∀ (rs : List (ProdRule N T)),
        (∑ r ∈ (rs.map earleyRuleToMathlib).toFinset, (r.output.length + 2)) ≤
          (rs.map fun r => r.rhs.length).sum + 2 * rs.length := by
      intro rs
      induction rs with
      | nil => simp
      | cons r tl ih =>
          simp only [List.map_cons, List.toFinset_cons, List.sum_cons, List.length_cons]
          by_cases hmem : earleyRuleToMathlib r ∈ (tl.map earleyRuleToMathlib).toFinset
          · rw [Finset.insert_eq_of_mem hmem]; omega
          · rw [Finset.sum_insert hmem]
            have hfl : (earleyRuleToMathlib r).output.length = r.rhs.length := by
              simp [earleyRuleToMathlib]
            omega
    exact hsum_le G.rules
  exact ⟨hrc, hsz⟩

/-- Mathlib `ContextFreeGrammar Bool` version of the repaired Appendix A `O(log n)` CFG. -/
def appAMathlibCFG (n : ℕ) : ContextFreeGrammar Bool :=
  earleyToMathlibCFG (appACFG n)

/-- **[MVS25-E4] Repaired Appendix A `O(log n)` CFG Theorem (anchored on `MF71.cfgSize`):**
For every `n >= 1`, `appAMathlibCFG n` accepts `mvsLang n` with `cfgRuleCount <= 6 * log2 n + 8`
and `cfgSize <= 24 * log2 n + 31`. -/
theorem mvs25_appA_small_cfg {n : ℕ} (hn : 1 ≤ n) :
    (appAMathlibCFG n).language = mvsLang n ∧
    cfgRuleCount (appAMathlibCFG n) ≤ 6 * Nat.log 2 n + 8 ∧
    cfgSize (appAMathlibCFG n) ≤ 24 * Nat.log 2 n + 31 := by
  unfold appAMathlibCFG
  have hlang : (earleyToMathlibCFG (appACFG n)).language = mvsLang n :=
    (earleyToMathlibCFG_language (appACFG n)).trans (appACFG_lang hn)
  have h1 := appACFG_size_bounds n
  have h2 := earleyToMathlibCFG_size_le (appACFG n)
  exact ⟨hlang, Nat.le_trans h2.1 h1.1, by omega⟩

/-- **[MVS25-E4] Concrete Kernel-Checked Word Counts for `n = 1, 2, 3` (`37/37` words at `n = 3`):**
Certifies `|L_1| = 1`, `|L_2| = 7`, `|L_3| = 37`, and exact acceptance of all `37/37` words of
`L_3` by `appACFG 3`. -/
theorem mvs25_appA_n123_witness :
    (mvsSetLang 1).card = 1 ∧
    (mvsSetLang 2).card = 7 ∧
    (mvsSetLang 3).card = 37 ∧
    (∀ U ∈ mvsSetLang 3, setToWord 3 U ∈ earleyLang (appACFG 3)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro U hU
  rw [appACFG_lang (by omega)]
  exact (mem_mvsSetLang_iff_setToWord 3 U).mp hU

/-- Exact `(n^2 + 2 * n)`-state NFA accepting `mvsLang n` (`n >= 1`).
State `(r, k) : Fin (n + 2) x Fin n` tracks phase `r` (`0` = before first `a`, `1..n` = `r` steps
after guessed first `a` at index `k`, `n + 1` = verified match) at exact word position `r + k`. -/
def mvsLangNFA (n : ℕ) (hn : 1 ≤ n) : NFA Bool (Fin (n + 2) × Fin n) where
  step s b :=
    let r := s.1.val
    let k := s.2.val
    if r = 0 then
      (if h : k + 1 < n then {(⟨0, by omega⟩, ⟨k + 1, h⟩)} else ∅) ∪
      (if b = true then {(⟨1, by omega⟩, s.2)} else ∅)
    else if hr : r < n then
      {(⟨r + 1, by omega⟩, s.2)}
    else if r = n then
      if b = true then {(⟨n + 1, by omega⟩, s.2)} else ∅
    else
      if h : k + 1 < n then {(⟨n + 1, by omega⟩, ⟨k + 1, h⟩)} else ∅
  start := {(⟨0, by omega⟩, ⟨0, by omega⟩)}
  accept := {(⟨n + 1, by omega⟩, ⟨n - 1, by omega⟩)}

/-- Exact reachable-state invariant of `mvsLangNFA n hn`. -/
private theorem mvsLangNFA_mem_eval {n : ℕ} (hn : 1 ≤ n) (w : List Bool)
    (r : Fin (n + 2)) (k : Fin n) :
    (r, k) ∈ (mvsLangNFA n hn).eval w ↔
      w.length = r.val + k.val ∧
      (r.val = 0 ∨
       (1 ≤ r.val ∧ r.val ≤ n ∧ w[k.val]? = some true) ∨
       (r.val = n + 1 ∧ ∃ i : Fin n, i.val ≤ k.val ∧
         w[i.val]? = some true ∧ w[i.val + n]? = some true)) := by
  induction w using List.reverseRecOn generalizing r k with
  | nil =>
      simp only [NFA.eval, NFA.evalFrom_nil, mvsLangNFA, Set.mem_singleton_iff, Prod.mk.injEq,
        Fin.ext_iff, List.length_nil]
      constructor
      · rintro ⟨hr0, hk0⟩
        exact ⟨by omega, Or.inl hr0⟩
      · rintro ⟨hlen, hdisj⟩
        exact ⟨by omega, by omega⟩
  | append_singleton w b ih =>
      rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      have hlen_app : (w ++ [b]).length = w.length + 1 := by simp
      have h1mod : 1 % (n + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      constructor
      · rintro ⟨⟨r', k'⟩, hprev, hst⟩
        obtain ⟨hprev_len, hprev_inv⟩ := (ih r' k').mp hprev
        simp only [mvsLangNFA] at hst
        by_cases hr'0 : r'.val = 0
        · simp only [hr'0, ↓reduceIte, Set.mem_union] at hst
          rcases hst with hstay | hguess
          · split_ifs at hstay with hklt
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hstay
              obtain ⟨rfl, rfl⟩ := hstay
              exact ⟨by dsimp; omega, Or.inl rfl⟩
            · exact False.elim hstay
          · split_ifs at hguess with hb
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hguess
              obtain ⟨rfl, rfl⟩ := hguess
              refine ⟨by dsimp; omega, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)⟩
              have hidx : k.val = w.length := by omega
              rw [hidx, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, hb]
            · exact False.elim hguess
        · simp only [hr'0, ↓reduceIte] at hst
          by_cases hr'lt : r'.val < n
          · simp only [hr'lt, ↓reduceDIte, Set.mem_singleton_iff, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            rcases hprev_inv with h0 | ⟨h1, _, hwk⟩ | htop
            · omega
            · refine ⟨by dsimp; omega, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)⟩
              rw [List.getElem?_append_left (by omega)]
              exact hwk
            · omega
          · simp only [hr'lt, ↓reduceDIte] at hst
            by_cases hr'n : r'.val = n
            · simp only [hr'n, ↓reduceIte] at hst
              split_ifs at hst with hb
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hst
                obtain ⟨rfl, rfl⟩ := hst
                rcases hprev_inv with h0 | ⟨_, _, hwk⟩ | htop
                · omega
                · refine ⟨by dsimp; omega, Or.inr (Or.inr ⟨rfl, k, le_rfl, ?_, ?_⟩)⟩
                  · rw [List.getElem?_append_left (by omega)]; exact hwk
                  · have hidx : k.val + n = w.length := by omega
                    rw [hidx, List.getElem?_append_right le_rfl, Nat.sub_self,
                      List.getElem?_cons_zero, hb]
                · omega
              · exact False.elim hst
            · simp only [hr'n, ↓reduceIte] at hst
              split_ifs at hst with hklt
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hst
                obtain ⟨rfl, rfl⟩ := hst
                rcases hprev_inv with h0 | ⟨_, hle, _⟩ | ⟨_, i, hik, hwi, hwin⟩
                · omega
                · omega
                · refine ⟨by dsimp; omega, Or.inr (Or.inr ⟨rfl, i, by dsimp; omega, ?_, ?_⟩)⟩
                  · rw [List.getElem?_append_left (by omega)]; exact hwi
                  · rw [List.getElem?_append_left (by omega)]; exact hwin
              · exact False.elim hst
      · rintro ⟨hlen, hdisj⟩
        rcases hdisj with hr0 | ⟨h1, hle, hwk⟩ | ⟨hrtop, i, hik, hwi, hwin⟩
        · have hkpos : 1 ≤ k.val := by omega
          refine ⟨(⟨0, by omega⟩, ⟨k.val - 1, by omega⟩),
            (ih ⟨0, by omega⟩ ⟨k.val - 1, by omega⟩).mpr ⟨by dsimp; omega, Or.inl rfl⟩, ?_⟩
          simp only [mvsLangNFA, ↓reduceIte, Set.mem_union]
          left
          have hklt : k.val - 1 + 1 < n := by omega
          simp only [hklt, ↓reduceDIte, Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
        · by_cases hr1 : r.val = 1
          · have hidx : k.val = w.length := by omega
            rw [hidx, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hwk
            have hb : b = true := Option.some.inj hwk
            refine ⟨(⟨0, by omega⟩, k),
              (ih ⟨0, by omega⟩ k).mpr ⟨by dsimp; omega, Or.inl rfl⟩, ?_⟩
            simp only [mvsLangNFA, ↓reduceIte, Set.mem_union, hb]
            right
            simp only [Set.mem_singleton_iff, Prod.mk.injEq]
            exact ⟨Fin.ext (by dsimp; omega), trivial⟩
          · have hlt : k.val < w.length := by omega
            rw [List.getElem?_append_left hlt] at hwk
            refine ⟨(⟨r.val - 1, by omega⟩, k),
              (ih ⟨r.val - 1, by omega⟩ k).mpr
                ⟨by dsimp; omega, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, hwk⟩)⟩, ?_⟩
            simp only [mvsLangNFA]
            have hne0 : ¬ (r.val - 1 = 0) := by omega
            have hrlt : r.val - 1 < n := by omega
            simp only [hne0, ↓reduceIte, hrlt, ↓reduceDIte, Set.mem_singleton_iff, Prod.mk.injEq]
            exact ⟨Fin.ext (by dsimp; omega), trivial⟩
        · by_cases hik_eq : i.val = k.val
          · have hidx : i.val + n = w.length := by omega
            rw [hidx, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hwin
            have hb : b = true := Option.some.inj hwin
            rw [List.getElem?_append_left (by omega)] at hwi
            have hwk : w[k.val]? = some true := hik_eq ▸ hwi
            refine ⟨(⟨n, by omega⟩, k),
              (ih ⟨n, by omega⟩ k).mpr
                ⟨by dsimp; omega, Or.inr (Or.inl ⟨by dsimp; omega, le_rfl, hwk⟩)⟩, ?_⟩
            simp only [mvsLangNFA]
            have hne0 : ¬ (n = 0) := by omega
            have hnotlt : ¬ (n < n) := Nat.lt_irrefl n
            simp only [hne0, ↓reduceIte, hnotlt, ↓reduceDIte, hb, Set.mem_singleton_iff,
              Prod.mk.injEq]
            exact ⟨Fin.ext (by dsimp; omega), trivial⟩
          · have hkpos : 1 ≤ k.val := by omega
            rw [List.getElem?_append_left (by omega)] at hwi
            rw [List.getElem?_append_left (by omega)] at hwin
            refine ⟨(⟨n + 1, by omega⟩, ⟨k.val - 1, by omega⟩),
              (ih ⟨n + 1, by omega⟩ ⟨k.val - 1, by omega⟩).mpr
                ⟨by dsimp; omega, Or.inr (Or.inr ⟨rfl, i, by dsimp; omega, hwi, hwin⟩)⟩, ?_⟩
            simp only [mvsLangNFA]
            have hne0 : ¬ (n + 1 = 0) := by omega
            have hnotlt : ¬ (n + 1 < n) := by omega
            have hnen : ¬ (n + 1 = n) := by omega
            have hklt : k.val - 1 + 1 < n := by omega
            simp only [hne0, hnotlt, hnen, hklt, ↓reduceIte, ↓reduceDIte, Set.mem_singleton_iff,
              Prod.mk.injEq]
            exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

/-- Exact NFA upper bound for `mvsLang n`: `mvsLangNFA n hn` accepts `mvsLang n` and has
`n^2 + 2 * n` states. -/
theorem mvsLangNFA_correct {n : ℕ} (hn : 1 ≤ n) :
    (mvsLangNFA n hn).accepts = mvsLang n ∧ nfaSize (mvsLangNFA n hn) = n ^ 2 + 2 * n := by
  constructor
  · ext w
    change (∃ s ∈ (mvsLangNFA n hn).accept, s ∈ (mvsLangNFA n hn).eval w) ↔ w ∈ mvsLang n
    have hacc : (mvsLangNFA n hn).accept = {(⟨n + 1, by omega⟩, ⟨n - 1, by omega⟩)} := rfl
    rw [hacc]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    rw [mvsLangNFA_mem_eval hn w ⟨n + 1, by omega⟩ ⟨n - 1, by omega⟩]
    change (w.length = (n + 1) + (n - 1) ∧
        (n + 1 = 0 ∨ (1 ≤ n + 1 ∧ n + 1 ≤ n ∧ _) ∨
         (n + 1 = n + 1 ∧ ∃ i : Fin n, i.val ≤ n - 1 ∧
           w[i.val]? = some true ∧ w[i.val + n]? = some true))) ↔
      w.length = 2 * n ∧ ∃ i : Fin n, w[i.val]? = some true ∧ w[i.val + n]? = some true
    have hsum : n + 1 + (n - 1) = 2 * n := by omega
    have h0 : ¬ (n + 1 = 0) := by omega
    have hle : ¬ (n + 1 ≤ n) := by omega
    simp only [hsum, h0, hle, false_and, and_false, false_or, true_and]
    constructor
    · rintro ⟨hlen, i, _, h1, h2⟩; exact ⟨hlen, i, h1, h2⟩
    · rintro ⟨hlen, i, h1, h2⟩; exact ⟨hlen, i, by omega, h1, h2⟩
  · unfold nfaSize
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring

/-- Split an NFA accepting run at position `j <= w.length` into an intermediate state `q` with
`q in M.eval (w.take j)` and `w.drop j in M.acceptsFrom {q}`. -/
private theorem nfa_accepts_split {α Q : Type*} (M : NFA α Q) {w : List α}
    (hw : w ∈ M.accepts) (j : ℕ) :
    ∃ q : Q, q ∈ M.eval (w.take j) ∧ w.drop j ∈ M.acceptsFrom {q} := by
  have h1 : w.take j ++ w.drop j ∈ M.accepts := by rwa [List.take_append_drop]
  change ∃ s ∈ M.accept, s ∈ M.evalFrom M.start (w.take j ++ w.drop j) at h1
  rw [NFA.evalFrom_append] at h1
  obtain ⟨s, hs, hmem⟩ := h1
  have hmem_single : ∀ (S : Set Q) (v : List α) (t : Q),
      t ∈ M.evalFrom S v → ∃ q ∈ S, t ∈ M.evalFrom {q} v := by
    intro S v
    induction v generalizing S with
    | nil =>
        intro t ht
        exact ⟨t, ht, Set.mem_singleton t⟩
    | cons a v ih =>
        intro t ht
        rw [NFA.evalFrom_cons] at ht
        obtain ⟨r, hr, htv⟩ := ih _ t ht
        rw [NFA.mem_stepSet] at hr
        obtain ⟨q, hq, hqr⟩ := hr
        refine ⟨q, hq, ?_⟩
        rw [NFA.evalFrom_cons]
        have hsub : {r} ⊆ M.stepSet {q} a := by
          intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
          rw [NFA.mem_stepSet]
          exact ⟨q, Set.mem_singleton q, hqr⟩
        have hmono : ∀ (A B : Set Q) (u : List α), A ⊆ B → M.evalFrom A u ⊆ M.evalFrom B u := by
          intro A B u
          induction u generalizing A B with
          | nil => intro h; exact h
          | cons c u' ihu =>
              intro h; rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
              refine ihu _ _ fun x hx => ?_
              rw [NFA.mem_stepSet] at hx ⊢
              obtain ⟨y, hy, hxy⟩ := hx
              exact ⟨y, h hy, hxy⟩
        exact hmono _ _ v hsub htv
  obtain ⟨q, hq, hqs⟩ := hmem_single _ _ s hmem
  exact ⟨q, hq, s, hs, hqs⟩

/-- Splicing two NFA path halves through a shared intermediate state `q`. -/
private theorem nfa_splice_accepts {α Q : Type*} (M : NFA α Q) {u v : List α} {q : Q}
    (hu : q ∈ M.eval u) (hv : v ∈ M.acceptsFrom {q}) :
    u ++ v ∈ M.accepts := by
  obtain ⟨s, hs, hqs⟩ := hv
  refine ⟨s, hs, ?_⟩
  rw [NFA.eval, NFA.evalFrom_append]
  have hmono : ∀ (A B : Set Q) (w : List α), A ⊆ B → M.evalFrom A w ⊆ M.evalFrom B w := by
    intro A B w
    induction w generalizing A B with
    | nil => intro h; exact h
    | cons c w' ihw =>
        intro h; rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
        refine ihw _ _ fun x hx => ?_
        rw [NFA.mem_stepSet] at hx ⊢
        obtain ⟨y, hy, hxy⟩ := hx
        exact ⟨y, h hy, hxy⟩
  exact hmono {q} (M.eval u) v (Set.singleton_subset_iff.mpr hu) hqs

/-- **[MVS25-E5] Exact NFA State Lower Bound for `mvsLang n` (`n^2 + 2 <= nfaSize M`):**
Refutes the `Theta(n)` NFA remark in MVS25 Theorem 1(2) for fixed-length `L_n` and pairs with
`mvsLangNFA_correct` to establish exact `Theta(n^2)` NFA state complexity (`n^2 + 2` to `n^2 + 2n`). -/
theorem mvsLang_nfa_lower_bound {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Fintype Q]
    (M : NFA Bool Q) (hM : M.accepts = mvsLang n) :
    n ^ 2 + 2 ≤ nfaSize M := by
  let wk : Fin n → List Bool := fun k =>
    List.ofFn fun p : Fin (2 * n) => decide (p.val = k.val ∨ p.val = k.val + n)
  have hwk_len : ∀ k : Fin n, (wk k).length = 2 * n := fun k => by simp [wk]
  have hwk_mem : ∀ k : Fin n, wk k ∈ M.accepts := by
    intro k
    rw [hM]
    refine ⟨hwk_len k, k, ?_, ?_⟩
    · have hlt1 : k.val < 2 * n := by omega
      simp [wk, hlt1]
    · have hlt : k.val + n < 2 * n := by omega
      simp [wk, hlt]
  -- Choose a witness state `stateAt k j` at every depth `j <= 2 * n` on `wk k`.
  have hsplit : ∀ (k : Fin n) (j : Fin (2 * n + 1)),
      ∃ q : Q, q ∈ M.eval ((wk k).take j.val) ∧ (wk k).drop j.val ∈ M.acceptsFrom {q} :=
    fun k j => nfa_accepts_split M (hwk_mem k) j.val
  let stateAt : Fin n → Fin (2 * n + 1) → Q := fun k j => Classical.choose (hsplit k j)
  have hstate_eval : ∀ k j, stateAt k j ∈ M.eval ((wk k).take j.val) :=
    fun k j => (Classical.choose_spec (hsplit k j)).1
  have hstate_acc : ∀ k j, (wk k).drop j.val ∈ M.acceptsFrom {stateAt k j} :=
    fun k j => (Classical.choose_spec (hsplit k j)).2
  -- Claim 1: States at different depths must be distinct (fixed word length `2 * n`).
  have hdepth_ne : ∀ (k₁ k₂ : Fin n) (j₁ j₂ : Fin (2 * n + 1)),
      stateAt k₁ j₁ = stateAt k₂ j₂ → j₁.val = j₂.val := by
    intro k₁ k₂ j₁ j₂ heq
    have hsp := nfa_splice_accepts M (hstate_eval k₁ j₁) (heq ▸ hstate_acc k₂ j₂)
    rw [hM] at hsp
    have hlen := mvsLang_length hsp
    simp only [List.length_append, List.length_take, List.length_drop, hwk_len] at hlen
    omega
  -- Claim 2: At depth `j` with `k1 < j <= k1 + n` and `k2 < j <= k2 + n`, `stateAt k1 j = stateAt k2 j -> k1 = k2`.
  have hlayer_inj : ∀ (k₁ k₂ : Fin n) (j : Fin (2 * n + 1)),
      k₁.val < j.val → j.val ≤ k₁.val + n → k₂.val < j.val → j.val ≤ k₂.val + n →
      stateAt k₁ j = stateAt k₂ j → k₁ = k₂ := by
    intro k₁ k₂ j h1lo h1hi h2lo h2hi heq
    by_contra hne
    have hsp := nfa_splice_accepts M (hstate_eval k₁ j) (heq ▸ hstate_acc k₂ j)
    rw [hM] at hsp
    obtain ⟨_, i, hi1, hi2⟩ := hsp
    have htake_len : ((wk k₁).take j.val).length = j.val := by
      rw [List.length_take, hwk_len]; omega
    have hne_val : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    have hget_wk : ∀ (k : Fin n) (m : ℕ), m < 2 * n →
        (wk k)[m]? = some (decide (m = k.val ∨ m = k.val + n)) := by
      intro k m hm; simp [wk, hm]
    -- Show `i.val = k1.val` from `hi1` and `i.val = k2.val` from `hi2`.
    have hi_eq1 : i.val = k₁.val := by
      by_cases hij : i.val < j.val
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hij,
          hget_wk k₁ i.val (by omega)] at hi1
        simp only [Option.some.injEq, decide_eq_true_eq] at hi1
        omega
      · rw [List.getElem?_append_right (by omega), htake_len, List.getElem?_drop,
          show j.val + (i.val - j.val) = i.val by omega, hget_wk k₂ i.val (by omega)] at hi1
        simp only [Option.some.injEq, decide_eq_true_eq] at hi1
        omega
    have hi_eq2 : i.val = k₂.val := by
      by_cases hij : i.val + n < j.val
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hij,
          hget_wk k₁ (i.val + n) (by omega)] at hi2
        simp only [Option.some.injEq, decide_eq_true_eq] at hi2
        omega
      · rw [List.getElem?_append_right (by omega), htake_len, List.getElem?_drop,
          show j.val + (i.val + n - j.val) = i.val + n by omega,
          hget_wk k₂ (i.val + n) (by omega)] at hi2
        simp only [Option.some.injEq, decide_eq_true_eq] at hi2
        omega
    exact hne_val (hi_eq1.symm.trans hi_eq2)
  -- Inject `Unit + Unit + (Fin n x Fin n)` (cardinality `n^2 + 2`) into `Q`.
  let k0 : Fin n := ⟨0, by omega⟩
  let phi : Unit ⊕ Unit ⊕ (Fin n × Fin n) → Q
    | .inl () => stateAt k0 ⟨0, by omega⟩
    | .inr (.inl ()) => stateAt k0 ⟨2 * n, by omega⟩
    | .inr (.inr (k, d)) => stateAt k ⟨k.val + d.val + 1, by omega⟩
  have hphi_inj : Function.Injective phi := by
    rintro (⟨⟩ | ⟨⟩ | ⟨k₁, d₁⟩) (⟨⟩ | ⟨⟩ | ⟨k₂, d₂⟩) heq
    · rfl
    · have := hdepth_ne k0 k0 ⟨0, by omega⟩ ⟨2 * n, by omega⟩ heq; dsimp at this; omega
    · have := hdepth_ne k0 k₂ ⟨0, by omega⟩ ⟨k₂.val + d₂.val + 1, by omega⟩ heq; dsimp at this; omega
    · have := hdepth_ne k0 k0 ⟨2 * n, by omega⟩ ⟨0, by omega⟩ heq; dsimp at this; omega
    · rfl
    · have := hdepth_ne k0 k₂ ⟨2 * n, by omega⟩ ⟨k₂.val + d₂.val + 1, by omega⟩ heq; dsimp at this; omega
    · have := hdepth_ne k₁ k0 ⟨k₁.val + d₁.val + 1, by omega⟩ ⟨0, by omega⟩ heq; dsimp at this; omega
    · have := hdepth_ne k₁ k0 ⟨k₁.val + d₁.val + 1, by omega⟩ ⟨2 * n, by omega⟩ heq; dsimp at this; omega
    · have hdeq : k₁.val + d₁.val + 1 = k₂.val + d₂.val + 1 :=
        hdepth_ne k₁ k₂ ⟨k₁.val + d₁.val + 1, by omega⟩ ⟨k₂.val + d₂.val + 1, by omega⟩ heq
      have hjeq : (⟨k₁.val + d₁.val + 1, by omega⟩ : Fin (2 * n + 1)) =
          ⟨k₂.val + d₂.val + 1, by omega⟩ := Fin.ext hdeq
      have heq' : stateAt k₁ ⟨k₁.val + d₁.val + 1, by omega⟩ =
          stateAt k₂ ⟨k₁.val + d₁.val + 1, by omega⟩ := by
        dsimp only [phi] at heq
        rw [← hjeq] at heq; exact heq
      have hk_eq : k₁ = k₂ :=
        hlayer_inj k₁ k₂ ⟨k₁.val + d₁.val + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) heq'
      subst hk_eq
      have hd_eq : d₁ = d₂ := Fin.ext (by omega)
      subst hd_eq
      rfl
  have hcard := Fintype.card_le_of_injective phi hphi_inj
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin] at hcard
  unfold nfaSize
  have hring : 1 + (1 + n * n) = n ^ 2 + 2 := by ring
  omega

/-- Unbounded-length companion language `L_n^{unb} = (a+b)* a (a+b)^(n-1) a (a+b)*`: words of
arbitrary length containing two `true` symbols at exact distance `n`. -/
def mvsUnboundedLang (n : ℕ) : Language Bool :=
  { w : List Bool | ∃ k : ℕ, w[k]? = some true ∧ w[k + n]? = some true }

/-- `mvsLang n` is the exact length-`(2 * n)` slice of `mvsUnboundedLang n`. -/
theorem mvsLang_eq_fixed_length_unbounded (n : ℕ) :
    mvsLang n = { w : List Bool | w.length = 2 * n ∧ w ∈ mvsUnboundedLang n } := by
  ext w
  change (w.length = 2 * n ∧ ∃ k : Fin n, w[k.val]? = some true ∧ w[k.val + n]? = some true) ↔
    (w.length = 2 * n ∧ ∃ k : ℕ, w[k]? = some true ∧ w[k + n]? = some true)
  constructor
  · rintro ⟨hlen, k, h1, h2⟩; exact ⟨hlen, k.val, h1, h2⟩
  · rintro ⟨hlen, k, h1, h2⟩
    have hkn : k < n := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at h2
      cases h2
    exact ⟨hlen, ⟨k, hkn⟩, h1, h2⟩

/-- Explicit `(n + 2)`-state NFA accepting `mvsUnboundedLang n` (`n >= 1`), explaining the
source of the `Theta(n)` remark in MVS25 Theorem 1(2) prior to intersecting with `Sigma^(2n)`. -/
def mvsUnboundedNFA (n : ℕ) (hn : 1 ≤ n) : NFA Bool (Fin (n + 2)) where
  step s b :=
    if s.val = 0 then
      {⟨0, by omega⟩} ∪ (if b = true then {⟨1, by omega⟩} else ∅)
    else if h : s.val < n then
      {⟨s.val + 1, by omega⟩}
    else if s.val = n then
      if b = true then {⟨n + 1, by omega⟩} else ∅
    else
      {⟨n + 1, by omega⟩}
  start := {⟨0, by omega⟩}
  accept := {⟨n + 1, by omega⟩}

/-- State `0` is always active in `mvsUnboundedNFA n hn`. -/
private theorem mvsUnboundedNFA_zero_mem {n : ℕ} (hn : 1 ≤ n) (w : List Bool) :
    (⟨0, by omega⟩ : Fin (n + 2)) ∈ (mvsUnboundedNFA n hn).eval w := by
  induction w using List.reverseRecOn with
  | nil => simp [NFA.eval, mvsUnboundedNFA]
  | append_singleton w b ih =>
      rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      refine ⟨⟨0, by omega⟩, ih, ?_⟩
      simp [mvsUnboundedNFA]

/-- Exact reachability invariant of `mvsUnboundedNFA n hn`. -/
private theorem mvsUnboundedNFA_mem_eval {n : ℕ} (hn : 1 ≤ n) (w : List Bool) (r : Fin (n + 2)) :
    r ∈ (mvsUnboundedNFA n hn).eval w ↔
      r.val = 0 ∨
      (1 ≤ r.val ∧ r.val ≤ n ∧ r.val ≤ w.length ∧ w[w.length - r.val]? = some true) ∨
      (r.val = n + 1 ∧ ∃ k : ℕ, w[k]? = some true ∧ w[k + n]? = some true) := by
  induction w using List.reverseRecOn generalizing r with
  | nil =>
      simp only [NFA.eval, NFA.evalFrom_nil, mvsUnboundedNFA, Set.mem_singleton_iff, Fin.ext_iff,
        List.length_nil]
      constructor
      · intro h; exact Or.inl h
      · rintro (h0 | ⟨h1, _, hle, _⟩ | ⟨_, k, hk, _⟩)
        · exact h0
        · omega
        · simp at hk
  | append_singleton w b ih =>
      rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      have hlen : (w ++ [b]).length = w.length + 1 := by simp
      have h1mod : 1 % (n + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      constructor
      · rintro ⟨r', hprev, hst⟩
        have hprev' := (ih r').mp hprev
        simp only [mvsUnboundedNFA] at hst
        by_cases h0 : r'.val = 0
        · simp only [h0, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hst
          rcases hst with rfl | hgt
          · exact Or.inl rfl
          · split_ifs at hgt with hb
            · simp only [Set.mem_singleton_iff] at hgt; subst hgt
              refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩)
              have hsub : (w ++ [b]).length - 1 = w.length := by omega
              rw [hsub, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, hb]
            · exact False.elim hgt
        · simp only [h0, ↓reduceIte] at hst
          by_cases hlt : r'.val < n
          · simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff] at hst
            subst hst
            rcases hprev' with hp0 | ⟨h1, _, hle, hget⟩ | htop
            · omega
            · refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩)
              have hsub : (w ++ [b]).length - (r'.val + 1) = w.length - r'.val := by omega
              rw [hsub, List.getElem?_append_left (by omega)]
              exact hget
            · omega
          · simp only [hlt, ↓reduceDIte] at hst
            by_cases hrn : r'.val = n
            · simp only [hrn, ↓reduceIte] at hst
              split_ifs at hst with hb
              · simp only [Set.mem_singleton_iff] at hst; subst hst
                rcases hprev' with hp0 | ⟨_, _, hle, hget⟩ | htop
                · omega
                · refine Or.inr (Or.inr ⟨rfl, w.length - n, ?_, ?_⟩)
                  · rw [List.getElem?_append_left (by omega)]; exact hrn ▸ hget
                  · have hidx : w.length - n + n = w.length := by omega
                    rw [hidx, List.getElem?_append_right le_rfl, Nat.sub_self,
                      List.getElem?_cons_zero, hb]
                · omega
              · exact False.elim hst
            · simp only [hrn, ↓reduceIte, Set.mem_singleton_iff] at hst
              subst hst
              rcases hprev' with hp0 | ⟨_, hle, _, _⟩ | ⟨_, k, h1, h2⟩
              · omega
              · omega
              · have hklt : k + n < w.length := by
                  by_contra hge; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
                exact Or.inr (Or.inr ⟨rfl, k, by rw [List.getElem?_append_left (by omega)]; exact h1,
                  by rw [List.getElem?_append_left (by omega)]; exact h2⟩)
      · rintro (hr0 | ⟨h1, hle, hlenr, hget⟩ | ⟨hrtop, k, h1, h2⟩)
        · refine ⟨⟨0, by omega⟩, mvsUnboundedNFA_zero_mem hn w, ?_⟩
          simp only [mvsUnboundedNFA, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff]
          left; exact Fin.ext hr0
        · by_cases hr1 : r.val = 1
          · have hsub : (w ++ [b]).length - r.val = w.length := by omega
            rw [hsub, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
            have hb : b = true := Option.some.inj hget
            refine ⟨⟨0, by omega⟩, mvsUnboundedNFA_zero_mem hn w, ?_⟩
            simp only [mvsUnboundedNFA, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff, hb]
            right; exact Fin.ext (by dsimp; omega)
          · have hsub : (w ++ [b]).length - r.val = w.length - (r.val - 1) := by omega
            rw [hsub, List.getElem?_append_left (by omega)] at hget
            refine ⟨⟨r.val - 1, by omega⟩,
              (ih ⟨r.val - 1, by omega⟩).mpr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega,
                by dsimp; omega, hget⟩)), ?_⟩
            simp only [mvsUnboundedNFA]
            have hne0 : ¬ (r.val - 1 = 0) := by omega
            have hrlt : r.val - 1 < n := by omega
            simp only [hne0, ↓reduceIte, hrlt, ↓reduceDIte, Set.mem_singleton_iff]
            exact Fin.ext (by dsimp; omega)
        · have hkn_le : k + n ≤ w.length := by
            by_contra hgt; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
          by_cases heq : k + n = w.length
          · rw [heq, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h2
            have hb : b = true := Option.some.inj h2
            rw [List.getElem?_append_left (by omega)] at h1
            have hksub : k = w.length - n := by omega
            refine ⟨⟨n, by omega⟩,
              (ih ⟨n, by omega⟩).mpr (Or.inr (Or.inl ⟨by dsimp; omega, le_rfl, by dsimp; omega,
                hksub ▸ h1⟩)), ?_⟩
            simp only [mvsUnboundedNFA]
            have hne0 : ¬ (n = 0) := by omega
            have hnotlt : ¬ (n < n) := Nat.lt_irrefl n
            simp only [hne0, ↓reduceIte, hnotlt, ↓reduceDIte, hb, Set.mem_singleton_iff]
            exact Fin.ext (by dsimp; omega)
          · rw [List.getElem?_append_left (by omega)] at h1 h2
            refine ⟨⟨n + 1, by omega⟩,
              (ih ⟨n + 1, by omega⟩).mpr (Or.inr (Or.inr ⟨rfl, k, h1, h2⟩)), ?_⟩
            simp only [mvsUnboundedNFA]
            have hne0 : ¬ (n + 1 = 0) := by omega
            have hnotlt : ¬ (n + 1 < n) := by omega
            have hnen : ¬ (n + 1 = n) := by omega
            simp only [hne0, hnotlt, hnen, ↓reduceIte, ↓reduceDIte, Set.mem_singleton_iff]
            exact Fin.ext (by dsimp; omega)

/-- `mvsUnboundedNFA n hn` recognizes `mvsUnboundedLang n` with exactly `n + 2` states (`O(n)`). -/
theorem mvsUnboundedNFA_correct {n : ℕ} (hn : 1 ≤ n) :
    (mvsUnboundedNFA n hn).accepts = mvsUnboundedLang n ∧
    nfaSize (mvsUnboundedNFA n hn) = n + 2 := by
  constructor
  · ext w
    change (∃ s ∈ (mvsUnboundedNFA n hn).accept, s ∈ (mvsUnboundedNFA n hn).eval w) ↔
      w ∈ mvsUnboundedLang n
    have hacc : (mvsUnboundedNFA n hn).accept = {⟨n + 1, by omega⟩} := rfl
    rw [hacc]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    rw [mvsUnboundedNFA_mem_eval hn w ⟨n + 1, by omega⟩]
    change (n + 1 = 0 ∨ (1 ≤ n + 1 ∧ n + 1 ≤ n ∧ _) ∨ (n + 1 = n + 1 ∧ _)) ↔
      ∃ k : ℕ, w[k]? = some true ∧ w[k + n]? = some true
    have hle : ¬ (n + 1 ≤ n) := by omega
    simp [hle]
  · simp [nfaSize]

end PNP.MVS25UCFGNeatnessAndLowerBoundTheorem
