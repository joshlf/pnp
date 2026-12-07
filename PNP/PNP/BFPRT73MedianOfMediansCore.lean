/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import PNP.BFPRT73ComparisonModelCore

/-!
# BFPRT (`1973`) Median-of-Medians Selection and Linear Comparison Bound (`BFPRT73MedianOfMediansCore`)

This module formalizes the Blum–Floyd–Pratt–Rivest–Tarjan (`1973`) median-of-medians linear-time
selection algorithm (*Time bounds for selection*, J. Comput. System Sci. **7**(4):448–461,
`doi:10.1016/s0022-0000(73)80033-9`), proving exact functional correctness, the `30%` pivot
elimination guarantee, the explicit worst-case linear comparison bound (`≤ 21 * n`, hence
`≤ 22 * n`), compilation to an explicit `CompTree n` of depth `≤ 22 * n`, and the odd group-size
recurrence threshold (`r = 3` vs. `r ≥ 5`).

## Contents

1. **5-group decomposition and smart partitioning (`split5Groups`, `partitionSplit5`):**
   Splits `xs` of length `n` into `⌊n / 5⌋` full `Part5` groups (costing `6` comparisons each)
   plus a remainder of length `n % 5 < 5`, computes `⌈n / 5⌉` medians in at most `(6 * n) / 5`
   comparisons, and 3-way partitions all elements against the median-of-medians pivot `p` in
   `3 * ⌊n / 5⌋ + 2 * k_eq + (n % 5)` comparisons.
2. **Exact 30% elimination guarantee (`bfprt_pivot_discard_bound`):**
   For every `n ≥ 1`, both `L.length ≤ (7 * n) / 10 + 6` and `G.length ≤ (7 * n) / 10 + 6`,
   and strictly `L.length < n` and `G.length < n`.
3. **BFPRT selection algorithm (`bfprtSelect`):**
   Computable comparison-counted implementation on arbitrary `List α` over any `[LinearOrder α]`,
   with exact correctness (`bfprtSelect_eq_sort_get`), recurrence bound (`bfprtSelect_comps_le`),
   and unconditional linear bound `bfprtSelect_comps_le_22` (`≤ 21 * n ≤ 22 * n`).
4. **Compiled comparison decision tree (`bfprtTree`):**
   Compiles BFPRT using `DecisionTree.cmpLex` (lexicographic index tie-breaking) to an explicit
   `CompTree n` with `SelectsKth (bfprtTree n k hk) k hk` and `(bfprtTree n k hk).depth ≤ 22 * n`.
5. **General odd group-size analysis (`bfprt_odd_group_threshold`):**
   Shows why `r = 5` is the minimal odd group size with contracting BFPRT recursion
   (`1 / r + (3r - 1) / (4r) < 1 ↔ r ≥ 5`).
-/

namespace PNP.BFPRT73MedianOfMediansCore

open scoped List
open PNP.BFPRT73ComparisonModelCore

/-! ### Section 1: 5-Group Decomposition and Partition Invariants -/

/-- Splits a list into `⌊xs.length / 5⌋` partitioned 5-groups (`Part5`) and a trailing remainder
of length `< 5`, accumulating the exact `6 * ⌊xs.length / 5⌋` comparison cost of `median5Part`. -/
def split5Groups {α : Type*} [LinearOrder α] :
    List α → List (Part5 α) × List α × ℕ
  | a :: b :: c :: d :: e :: rest =>
      let r5 := median5Part a b c d e
      let res := split5Groups rest
      (r5.val :: res.1, res.2.1, r5.comps + res.2.2)
  | rem => ([], rem, 0)

/-- Predicate stating that every `Part5` in `gs` satisfies `lo₁, lo₂ ≤ med ≤ hi₁, hi₂`. -/
def AllPart5Valid {α : Type*} [LinearOrder α] (gs : List (Part5 α)) : Prop :=
  ∀ g ∈ gs, g.lo₁ ≤ g.med ∧ g.lo₂ ≤ g.med ∧ g.med ≤ g.hi₁ ∧ g.med ≤ g.hi₂

/-- Structural, permutation, validity, and comparison-count invariants of `split5Groups`. -/
theorem split5Groups_spec {α : Type*} [LinearOrder α] (xs : List α) :
    let res := split5Groups xs
    res.2.1.length < 5 ∧
    5 * res.1.length + res.2.1.length = xs.length ∧
    res.2.2 = 6 * res.1.length ∧
    AllPart5Valid res.1 ∧
    res.1.flatMap Part5.toList ++ res.2.1 ~ xs := by
  match xs with
  | [] => simp [split5Groups, AllPart5Valid]
  | [a] => simp [split5Groups, AllPart5Valid]
  | [a, b] => simp [split5Groups, AllPart5Valid]
  | [a, b, c] => simp [split5Groups, AllPart5Valid]
  | [a, b, c, d] => simp [split5Groups, AllPart5Valid]
  | a :: b :: c :: d :: e :: rest =>
      have ih := split5Groups_spec rest
      have hm := median5Part_spec a b c d e
      simp only [split5Groups, List.length_cons, List.flatMap_cons, List.append_assoc,
        median5Part_comps]
      refine ⟨ih.1, by omega, by omega, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
        · exact ih.2.2.2.1 g hg
      · have hp1 : (median5Part a b c d e).val.toList ++
            ((split5Groups rest).1.flatMap Part5.toList ++ (split5Groups rest).2.1) ~
            [a, b, c, d, e] ++ rest := hm.1.append ih.2.2.2.2
        simpa using hp1
termination_by xs.length

/-- Computes the list of `⌈xs.length / 5⌉` group medians from `(gs, rem)` produced by
`split5Groups`, returning the medians and the extra comparison count for the remainder group. -/
def groupMedians {α : Type*} [LinearOrder α] (gs : List (Part5 α)) (rem : List α) :
    CompRes (List α) :=
  match rem with
  | [] => ⟨gs.map Part5.med, 0⟩
  | r :: rs =>
      let rm := median5 (r :: rs) (List.cons_ne_nil r rs)
      ⟨rm.val :: gs.map Part5.med, rm.comps⟩

/-- Length, membership, and comparison-count bounds for `groupMedians`. -/
theorem groupMedians_spec {α : Type*} [LinearOrder α] (xs : List α) :
    let sp := split5Groups xs
    let gm := groupMedians sp.1 sp.2.1
    gm.val.length = (xs.length + 4) / 5 ∧
    (∀ m ∈ gm.val, m ∈ xs) ∧
    5 * (sp.2.2 + gm.comps) ≤ 6 * xs.length ∧
    sp.2.2 + gm.comps + 3 * sp.1.length + sp.2.1.length ≤ 9 * gm.val.length := by
  dsimp only
  have hsp := split5Groups_spec xs
  dsimp only at hsp
  generalize hgs_eq : (split5Groups xs).1 = gs at hsp ⊢
  generalize hrem_eq : (split5Groups xs).2.1 = rem at hsp ⊢
  generalize hc0_eq : (split5Groups xs).2.2 = c0 at hsp ⊢
  have hmem_gs : ∀ g ∈ gs, g.med ∈ xs := by
    intro g hg
    have h1 : g.med ∈ g.toList := by simp [Part5.toList]
    have h2 : g.med ∈ gs.flatMap Part5.toList ++ rem :=
      List.mem_append_left rem (List.mem_flatMap.mpr ⟨g, hg, h1⟩)
    exact hsp.2.2.2.2.subset h2
  cases rem with
  | nil =>
      simp only [groupMedians, List.length_map, List.length_nil] at hsp ⊢
      refine ⟨by omega, ?_, by omega, by omega⟩
      intro m hm
      rw [List.mem_map] at hm
      rcases hm with ⟨g, hg, rfl⟩
      exact hmem_gs g hg
  | cons r rs =>
      simp only [groupMedians, List.length_cons, List.length_map]
      have hrem_lt : (r :: rs).length < 5 := hsp.1
      have hlen : 5 * gs.length + (r :: rs).length = xs.length := hsp.2.1
      have hc0 : c0 = 6 * gs.length := hsp.2.2.1
      have hmed_ratio : 5 * (median5 (r :: rs) (List.cons_ne_nil r rs)).comps ≤
          6 * (r :: rs).length :=
        median5_compCount_ratio (r :: rs) (List.cons_ne_nil r rs)
      have hmed_mem : (median5 (r :: rs) (List.cons_ne_nil r rs)).val ∈ xs := by
        have h1 : (median5 (r :: rs) (List.cons_ne_nil r rs)).val ∈ r :: rs :=
          median5_val_mem (r :: rs) (List.cons_ne_nil r rs) (by omega)
        exact hsp.2.2.2.2.subset (List.mem_append_right _ h1)
      simp only [List.length_cons] at hrem_lt hlen hmed_ratio
      refine ⟨by omega, ?_, by omega, by omega⟩
      intro m hm
      simp only [List.mem_cons, List.mem_map] at hm
      rcases hm with rfl | ⟨g, hg, rfl⟩
      · exact hmed_mem
      · exact hmem_gs g hg

/-- Exact length of `groupMedians` on `(split5Groups xs)` is `⌈xs.length / 5⌉`. -/
theorem groupMedians_length {α : Type*} [LinearOrder α] (xs : List α) :
    (groupMedians (split5Groups xs).1 (split5Groups xs).2.1).val.length =
      (xs.length + 4) / 5 :=
  (groupMedians_spec xs).1

/-- Partitions a list of valid `Part5` groups against `pivot` using `partition5Group`. -/
def partitionFullGroups {α : Type*} [LinearOrder α] (pivot : α) :
    List (Part5 α) → CompRes (List α × List α × List α)
  | [] => ⟨([], [], []), 0⟩
  | g :: gs =>
      let r1 := partition5Group pivot g
      let r2 := partitionFullGroups pivot gs
      ⟨(r1.val.1 ++ r2.val.1, r1.val.2.1 ++ r2.val.2.1, r1.val.2.2 ++ r2.val.2.2),
        r1.comps + r2.comps⟩

/-- Exact comparison-count formula for `partitionFullGroups`: `3 * |gs| + 2 * #{g ∈ gs | g.med = pivot}`. -/
theorem partitionFullGroups_comps {α : Type*} [LinearOrder α] (pivot : α) (gs : List (Part5 α)) :
    (partitionFullGroups pivot gs).comps =
      3 * gs.length + 2 * (gs.filter (fun g => decide (g.med = pivot))).length := by
  induction gs with
  | nil => simp [partitionFullGroups]
  | cons g gs ih =>
      simp only [partitionFullGroups, partition5Group_comps, List.length_cons, List.filter_cons, ih]
      by_cases h : g.med = pivot <;> simp [h] <;> omega

/-- Exact filter-permutation specification for `partitionFullGroups`. -/
theorem partitionFullGroups_spec {α : Type*} [LinearOrder α] (pivot : α) (gs : List (Part5 α))
    (hvalid : AllPart5Valid gs) :
    let r := (partitionFullGroups pivot gs).val
    r.1 ~ (gs.flatMap Part5.toList).filter (fun x => decide (x < pivot)) ∧
    r.2.1 ~ (gs.flatMap Part5.toList).filter (fun x => decide (x = pivot)) ∧
    r.2.2 ~ (gs.flatMap Part5.toList).filter (fun x => decide (pivot < x)) := by
  induction gs with
  | nil => simp [partitionFullGroups]
  | cons g gs ih =>
      have hg := hvalid g (by simp)
      have hgs : AllPart5Valid gs := fun x hx => hvalid x (by simp [hx])
      have h1 := partition5Group_spec pivot g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      have h2 := ih hgs
      simp only [partitionFullGroups, List.flatMap_cons, List.filter_append]
      exact ⟨h1.1.append h2.1, h1.2.1.append h2.2.1, h1.2.2.append h2.2.2⟩

/-- Partitions `(gs, rem)` from `split5Groups xs` into `(L, E, G)` against `pivot`. -/
def partitionSplit5 {α : Type*} [LinearOrder α] (pivot : α)
    (gs : List (Part5 α)) (rem : List α) : CompRes (List α × List α × List α) :=
  let rf := partitionFullGroups pivot gs
  let rr := partition3 pivot rem
  ⟨(rf.val.1 ++ rr.val.1, rf.val.2.1 ++ rr.val.2.1, rf.val.2.2 ++ rr.val.2.2),
    rf.comps + rr.comps⟩

/-- Filter-permutation and comparison-count specification of `partitionSplit5`. -/
theorem partitionSplit5_spec {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    let sp := split5Groups xs
    let rp := partitionSplit5 pivot sp.1 sp.2.1
    rp.val.1 ~ xs.filter (fun x => decide (x < pivot)) ∧
    rp.val.2.1 ~ xs.filter (fun x => decide (x = pivot)) ∧
    rp.val.2.2 ~ xs.filter (fun x => decide (pivot < x)) ∧
    rp.comps = 3 * sp.1.length +
      2 * (sp.1.filter (fun g => decide (g.med = pivot))).length + sp.2.1.length := by
  have hsp := split5Groups_spec xs
  have hf := partitionFullGroups_spec pivot (split5Groups xs).1 hsp.2.2.2.1
  have hr := partition3_eq_filters pivot (split5Groups xs).2.1
  have hperm := hsp.2.2.2.2
  simp only [partitionSplit5, partitionFullGroups_comps, partition3_comps]
  refine ⟨?_, ?_, ?_, trivial⟩
  · have h1 := hf.1.append (show (partition3 pivot (split5Groups xs).2.1).val.1 ~
        (split5Groups xs).2.1.filter (fun x => decide (x < pivot)) by rw [hr])
    rw [← List.filter_append] at h1
    exact h1.trans (hperm.filter _)
  · have h1 := hf.2.1.append (show (partition3 pivot (split5Groups xs).2.1).val.2.1 ~
        (split5Groups xs).2.1.filter (fun x => decide (x = pivot)) by rw [hr])
    rw [← List.filter_append] at h1
    exact h1.trans (hperm.filter _)
  · have h1 := hf.2.2.append (show (partition3 pivot (split5Groups xs).2.1).val.2.2 ~
        (split5Groups xs).2.1.filter (fun x => decide (pivot < x)) by rw [hr])
    rw [← List.filter_append] at h1
    exact h1.trans (hperm.filter _)

/-- Length sum of the three 3-way filter buckets equals `xs.length`. -/
theorem filter_trichotomy_length {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (xs.filter (fun x => decide (x < pivot))).length +
    (xs.filter (fun x => decide (x = pivot))).length +
    (xs.filter (fun x => decide (pivot < x))).length = xs.length := by
  have hp := (partition3_perm pivot xs).length_eq
  rw [partition3_eq_filters] at hp
  simp only [List.length_append] at hp
  omega

/-- Total length of the three buckets produced by `partitionSplit5` equals `xs.length`. -/
theorem partitionSplit5_lengths_sum {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    let rp := partitionSplit5 pivot (split5Groups xs).1 (split5Groups xs).2.1
    rp.val.1.length + rp.val.2.1.length + rp.val.2.2.length = xs.length := by
  have h := partitionSplit5_spec pivot xs
  dsimp only at h ⊢
  rw [h.1.length_eq, h.2.1.length_eq, h.2.2.1.length_eq]
  exact filter_trichotomy_length pivot xs

/-- Sorted decomposition of a 3-way partition: `sortedList xs` equals the concatenation of the
sorted `< pivot`, `= pivot`, and `> pivot` buckets. -/
theorem sortedList_eq_partition_append {α : Type*} [LinearOrder α] (pivot : α)
    {xs L E G : List α}
    (hL : L ~ xs.filter (fun x => decide (x < pivot)))
    (hE : E ~ xs.filter (fun x => decide (x = pivot)))
    (hG : G ~ xs.filter (fun x => decide (pivot < x))) :
    sortedList xs = sortedList L ++ sortedList E ++ sortedList G := by
  symm
  apply eq_sortedList_of_perm_pairwise
  · have h1 : sortedList L ++ sortedList E ++ sortedList G ~ L ++ E ++ G :=
      ((sortedList_perm L).append (sortedList_perm E)).append (sortedList_perm G)
    have h2 : L ++ E ++ G ~
        xs.filter (fun x => decide (x < pivot)) ++
        xs.filter (fun x => decide (x = pivot)) ++
        xs.filter (fun x => decide (pivot < x)) :=
      (hL.append hE).append hG
    have h3 := partition3_perm pivot xs
    rw [partition3_eq_filters] at h3
    exact h1.trans (h2.trans h3)
  · have hL_lt : ∀ x ∈ sortedList L, x < pivot := fun x hx => by
      have h1 : x ∈ xs.filter (fun y => decide (y < pivot)) :=
        hL.subset ((sortedList_perm L).subset hx)
      exact of_decide_eq_true (List.mem_filter.mp h1).2
    have hE_eq : ∀ x ∈ sortedList E, x = pivot := fun x hx => by
      have h1 : x ∈ xs.filter (fun y => decide (y = pivot)) :=
        hE.subset ((sortedList_perm E).subset hx)
      exact of_decide_eq_true (List.mem_filter.mp h1).2
    have hG_gt : ∀ x ∈ sortedList G, pivot < x := fun x hx => by
      have h1 : x ∈ xs.filter (fun y => decide (pivot < y)) :=
        hG.subset ((sortedList_perm G).subset hx)
      exact of_decide_eq_true (List.mem_filter.mp h1).2
    rw [List.pairwise_append]
    refine ⟨?_, sortedList_pairwise G, fun x hx y hy => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨sortedList_pairwise L, sortedList_pairwise E, fun x hx y hy => ?_⟩
      rw [hE_eq y hy]
      exact le_of_lt (hL_lt x hx)
    · rw [List.mem_append] at hx
      rcases hx with hxL | hxE
      · exact le_of_lt (lt_trans (hL_lt x hxL) (hG_gt y hy))
      · rw [hE_eq x hxE]
        exact le_of_lt (hG_gt y hy)

/-! ### Section 2: Exact 30% Pivot Elimination Guarantee -/

/-- Lower bound on the count of elements `≤ m` and `≥ m` in any list `ms` when `m` is the
`(ms.length - 1) / 2`-th order statistic. -/
theorem median_le_ge_counts {α : Type*} [LinearOrder α] (ms : List α) (hne : ms ≠ []) :
    let m := (sortedList ms)[(ms.length - 1) / 2]'(by
      have := List.length_pos_of_ne_nil hne; simp; omega)
    (ms.length + 1) / 2 ≤ (ms.filter (fun x => decide (x ≤ m))).length ∧
    (ms.length + 1) / 2 ≤ (ms.filter (fun x => decide (m ≤ x))).length := by
  set s := sortedList ms
  have hs_len : s.length = ms.length := sortedList_length ms
  have hs_pair : s.Pairwise (· ≤ ·) := sortedList_pairwise ms
  have hs_perm : s ~ ms := sortedList_perm ms
  have hpos : 0 < ms.length := List.length_pos_of_ne_nil hne
  set idx := (ms.length - 1) / 2
  have hidx : idx < s.length := by omega
  set m := s[idx]'hidx
  constructor
  · rw [← (hs_perm.filter _).length_eq]
    have htake : (s.take (idx + 1)).filter (fun x => decide (x ≤ m)) = s.take (idx + 1) := by
      rw [List.filter_eq_self]
      intro y hy
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨i, hi, rfl⟩
      rw [List.length_take] at hi
      have hi' : i < s.length := by omega
      rw [List.getElem_take]
      exact decide_eq_true (pairwise_le_getElem hs_pair hi' hidx (by omega))
    have hsub : (s.take (idx + 1)).length ≤ (s.filter (fun x => decide (x ≤ m))).length := by
      rw [← htake]
      conv_rhs => rw [← List.take_append_drop (idx + 1) s]
      rw [List.filter_append, List.length_append]
      exact Nat.le_add_right _ _
    rw [List.length_take] at hsub
    omega
  · rw [← (hs_perm.filter _).length_eq]
    have hdrop : (s.drop idx).filter (fun x => decide (m ≤ x)) = s.drop idx := by
      rw [List.filter_eq_self]
      intro y hy
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨i, hi, rfl⟩
      rw [List.length_drop] at hi
      have hi' : idx + i < s.length := by omega
      rw [List.getElem_drop]
      exact decide_eq_true (pairwise_le_getElem hs_pair hidx hi' (by omega))
    have hsub : (s.drop idx).length ≤ (s.filter (fun x => decide (m ≤ x))).length := by
      rw [← hdrop]
      conv_rhs => rw [← List.take_append_drop idx s]
      rw [List.filter_append, List.length_append]
      exact Nat.le_add_left _ _
    rw [List.length_drop] at hsub
    omega

/-- Each valid `Part5` group whose median satisfies `pivot ≤ g.med` contributes at least `3`
elements `≥ pivot`, so at most `2` elements `< pivot`; symmetrically for `g.med ≤ pivot`. -/
theorem part5_filter_discard {α : Type*} [LinearOrder α] (pivot : α) (g : Part5 α)
    (hlo₁ : g.lo₁ ≤ g.med) (hlo₂ : g.lo₂ ≤ g.med)
    (hhi₁ : g.med ≤ g.hi₁) (hhi₂ : g.med ≤ g.hi₂) :
    (pivot ≤ g.med → 3 ≤ (g.toList.filter (fun x => decide (pivot ≤ x))).length) ∧
    (g.med ≤ pivot → 3 ≤ (g.toList.filter (fun x => decide (x ≤ pivot))).length) := by
  constructor
  · intro hpm
    simp only [Part5.toList, List.filter_cons, List.filter_nil]
    have h1 : decide (pivot ≤ g.med) = true := decide_eq_true hpm
    have h2 : decide (pivot ≤ g.hi₁) = true := decide_eq_true (le_trans hpm hhi₁)
    have h3 : decide (pivot ≤ g.hi₂) = true := decide_eq_true (le_trans hpm hhi₂)
    rw [h1, h2, h3]
    cases decide (pivot ≤ g.lo₁) <;> cases decide (pivot ≤ g.lo₂) <;> simp
  · intro hmp
    simp only [Part5.toList, List.filter_cons, List.filter_nil]
    have h1 : decide (g.lo₁ ≤ pivot) = true := decide_eq_true (le_trans hlo₁ hmp)
    have h2 : decide (g.lo₂ ≤ pivot) = true := decide_eq_true (le_trans hlo₂ hmp)
    have h3 : decide (g.med ≤ pivot) = true := decide_eq_true hmp
    rw [h1, h2, h3]
    cases decide (g.hi₁ ≤ pivot) <;> cases decide (g.hi₂ ≤ pivot) <;> simp

/-- Summing `part5_filter_discard` over a list of valid `Part5` groups. -/
theorem fullGroups_discard_count {α : Type*} [LinearOrder α] (pivot : α) (gs : List (Part5 α))
    (hvalid : AllPart5Valid gs) :
    3 * (gs.filter (fun g => decide (pivot ≤ g.med))).length ≤
      ((gs.flatMap Part5.toList).filter (fun x => decide (pivot ≤ x))).length ∧
    3 * (gs.filter (fun g => decide (g.med ≤ pivot))).length ≤
      ((gs.flatMap Part5.toList).filter (fun x => decide (x ≤ pivot))).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      have hg := hvalid g (by simp)
      have hgs := ih (fun x hx => hvalid x (by simp [hx]))
      have hd := part5_filter_discard pivot g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      constructor
      · by_cases h : pivot ≤ g.med
        · simp only [h, decide_true, ↓reduceIte, List.length_cons]
          have := hd.1 h; omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · by_cases h : g.med ≤ pivot
        · simp only [h, decide_true, ↓reduceIte, List.length_cons]
          have := hd.2 h; omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Complement count: elements `< pivot` plus elements `≥ pivot` equal `xs.length`, and elements
`> pivot` plus elements `≤ pivot` equal `xs.length`. -/
theorem filter_lt_add_ge {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (xs.filter (fun x => decide (x < pivot))).length +
    (xs.filter (fun x => decide (pivot ≤ x))).length = xs.length ∧
    (xs.filter (fun x => decide (pivot < x))).length +
    (xs.filter (fun x => decide (x ≤ pivot))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      constructor
      · by_cases h : x < pivot
        · simp [h, not_le.mpr h]; omega
        · simp [h, not_lt.mp h]; omega
      · by_cases h : pivot < x
        · simp [h, not_le.mpr h]; omega
        · simp [h, not_lt.mp h]; omega

/-- **Exact 30% Elimination Guarantee (`bfprt_pivot_discard_bound`):**
When `pivot` is the median of the `g = ⌈n / 5⌉` group medians of `xs` (length `n ≥ 1`),
letting `k_ge = #{g ∈ full | pivot ≤ g.med}`, `k_le = #{g ∈ full | g.med ≤ pivot}`, and
`k_eq = #{g ∈ full | g.med = pivot}`:
1. `k_eq ≤ k_ge` and `k_eq ≤ k_le`,
2. `(g - 1) / 2 ≤ k_ge` and `(g - 1) / 2 ≤ k_le`,
3. `L.length + 3 * k_ge ≤ n` and `G.length + 3 * k_le ≤ n`,
4. `L.length ≤ (7 * n) / 10 + 6` and `G.length ≤ (7 * n) / 10 + 6`,
5. Strictly `L.length < n` and `G.length < n` (since `pivot ∈ xs`). -/
theorem bfprt_pivot_discard_bound {α : Type*} [LinearOrder α] (xs : List α) (hne : xs ≠ [])
    (pivot : α)
    (hpiv : pivot =
      (sortedList (groupMedians (split5Groups xs).1 (split5Groups xs).2.1).val)[
        ((groupMedians (split5Groups xs).1 (split5Groups xs).2.1).val.length - 1) / 2]'(by
          have h1 := groupMedians_length xs
          have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
          simp only [sortedList_length]; omega)) :
    let sp := split5Groups xs
    let gm := groupMedians sp.1 sp.2.1
    let rp := partitionSplit5 pivot sp.1 sp.2.1
    let k_ge := (sp.1.filter (fun g => decide (pivot ≤ g.med))).length
    let k_le := (sp.1.filter (fun g => decide (g.med ≤ pivot))).length
    let k_eq := (sp.1.filter (fun g => decide (g.med = pivot))).length
    k_eq ≤ k_ge ∧ k_eq ≤ k_le ∧
    (gm.val.length - 1) / 2 ≤ k_ge ∧
    (gm.val.length - 1) / 2 ≤ k_le ∧
    rp.val.1.length + 3 * k_ge ≤ xs.length ∧
    rp.val.2.2.length + 3 * k_le ≤ xs.length ∧
    rp.val.1.length ≤ (7 * xs.length) / 10 + 6 ∧
    rp.val.2.2.length ≤ (7 * xs.length) / 10 + 6 ∧
    rp.val.1.length < xs.length ∧
    rp.val.2.2.length < xs.length := by
  have hsp := split5Groups_spec xs
  have hgm := groupMedians_spec xs
  dsimp only at hsp hgm
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  set sp := split5Groups xs
  set gm := groupMedians sp.1 sp.2.1
  have hgm_ne : gm.val ≠ [] := by
    intro hnil
    have : gm.val.length = 0 := by simp [hnil]
    omega
  have hrp := partitionSplit5_spec pivot xs
  dsimp only at hrp
  have hmed_cnt := median_le_ge_counts gm.val hgm_ne
  dsimp only at hmed_cnt
  rw [← hpiv] at hmed_cnt
  have hdisc := fullGroups_discard_count pivot sp.1 hsp.2.2.2.1
  have hcomp := filter_lt_add_ge pivot xs
  have htri := filter_trichotomy_length pivot xs
  -- Monotonicity of filter lengths for k_eq ≤ k_ge and k_eq ≤ k_le
  have hfilt_mono : ∀ (l : List (Part5 α)) (p q : Part5 α → Bool),
      (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
    intro l p q hpq
    induction l with
    | nil => simp
    | cons a as ih =>
        simp only [List.filter_cons]
        have ih' := ih (fun x hx => hpq x (by simp [hx]))
        cases hp : p a
        · cases q a <;> simp <;> omega
        · have hqa : q a = true := hpq a (by simp) hp
          simp [hqa]; omega
  have hkeq_ge : (sp.1.filter (fun g => decide (g.med = pivot))).length ≤
      (sp.1.filter (fun g => decide (pivot ≤ g.med))).length :=
    hfilt_mono sp.1 _ _ fun g _ hg => decide_eq_true (le_of_eq (of_decide_eq_true hg).symm)
  have hkeq_le : (sp.1.filter (fun g => decide (g.med = pivot))).length ≤
      (sp.1.filter (fun g => decide (g.med ≤ pivot))).length :=
    hfilt_mono sp.1 _ _ fun g _ hg => decide_eq_true (le_of_eq (of_decide_eq_true hg))
  -- Relate gm.val filter counts to sp.1 filter counts
  have hgm_ge_le :
      (gm.val.filter (fun x => decide (pivot ≤ x))).length ≤
        (sp.1.filter (fun g => decide (pivot ≤ g.med))).length + 1 ∧
      (gm.val.filter (fun x => decide (x ≤ pivot))).length ≤
        (sp.1.filter (fun g => decide (g.med ≤ pivot))).length + 1 := by
    have hmap_len : ∀ (P : α → Bool),
        ((sp.1.map Part5.med).filter P).length = (sp.1.filter (fun g => P g.med)).length := by
      intro P; rw [List.filter_map, List.length_map]; rfl
    have haux : ∀ (rem' : List α),
        ((groupMedians sp.1 rem').val.filter (fun x => decide (pivot ≤ x))).length ≤
          (sp.1.filter (fun g => decide (pivot ≤ g.med))).length + 1 ∧
        ((groupMedians sp.1 rem').val.filter (fun x => decide (x ≤ pivot))).length ≤
          (sp.1.filter (fun g => decide (g.med ≤ pivot))).length + 1 := by
      intro rem'
      cases rem' with
      | nil =>
          simp only [groupMedians, hmap_len]; exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      | cons r rs =>
          simp only [groupMedians, List.filter_cons]
          constructor
          · by_cases h : pivot ≤ (median5 (r :: rs) (List.cons_ne_nil r rs)).val
            · simp only [h, decide_true, ↓reduceIte, List.length_cons, hmap_len]; exact le_rfl
            · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hmap_len]
              exact Nat.le_succ _
          · by_cases h : (median5 (r :: rs) (List.cons_ne_nil r rs)).val ≤ pivot
            · simp only [h, decide_true, ↓reduceIte, List.length_cons, hmap_len]; exact le_rfl
            · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hmap_len]
              exact Nat.le_succ _
    exact haux sp.2.1
  have hkge_lb : (gm.val.length - 1) / 2 ≤ (sp.1.filter (fun g => decide (pivot ≤ g.med))).length := by
    have h1 := hmed_cnt.2; have h2 := hgm_ge_le.1; omega
  have hkle_lb : (gm.val.length - 1) / 2 ≤ (sp.1.filter (fun g => decide (g.med ≤ pivot))).length := by
    have h1 := hmed_cnt.1; have h2 := hgm_ge_le.2; omega
  -- Lift discard count from sp.1.flatMap to xs via permutation
  have hge_xs : 3 * (sp.1.filter (fun g => decide (pivot ≤ g.med))).length ≤
      (xs.filter (fun x => decide (pivot ≤ x))).length := by
    rw [← (hsp.2.2.2.2.filter _).length_eq, List.filter_append, List.length_append]
    exact le_trans hdisc.1 (Nat.le_add_right _ _)
  have hle_xs : 3 * (sp.1.filter (fun g => decide (g.med ≤ pivot))).length ≤
      (xs.filter (fun x => decide (x ≤ pivot))).length := by
    rw [← (hsp.2.2.2.2.filter _).length_eq, List.filter_append, List.length_append]
    exact le_trans hdisc.2 (Nat.le_add_right _ _)
  have hL_len : (partitionSplit5 pivot sp.1 sp.2.1).val.1.length =
      (xs.filter (fun x => decide (x < pivot))).length := hrp.1.length_eq
  have hE_len : (partitionSplit5 pivot sp.1 sp.2.1).val.2.1.length =
      (xs.filter (fun x => decide (x = pivot))).length := hrp.2.1.length_eq
  have hG_len : (partitionSplit5 pivot sp.1 sp.2.1).val.2.2.length =
      (xs.filter (fun x => decide (pivot < x))).length := hrp.2.2.1.length_eq
  -- Strict decrease: pivot ∈ gm.val ⊆ xs, so E.length ≥ 1
  have hpiv_mem_gm : pivot ∈ gm.val := by
    rw [hpiv]; exact (sortedList_perm gm.val).subset (List.getElem_mem _)
  have hpiv_mem_xs : pivot ∈ xs := hgm.2.1 pivot hpiv_mem_gm
  have hE_pos : 1 ≤ (xs.filter (fun x => decide (x = pivot))).length := by
    have : pivot ∈ xs.filter (fun x => decide (x = pivot)) :=
      List.mem_filter.mpr ⟨hpiv_mem_xs, by simp⟩
    exact List.length_pos_of_mem this
  have hgm_len_eq : gm.val.length = (xs.length + 4) / 5 := hgm.1
  have hcomp1 := hcomp.1
  have hcomp2 := hcomp.2
  refine ⟨hkeq_ge, hkeq_le, hkge_lb, hkle_lb, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-! ### Section 3: BFPRT Selection Algorithm, Correctness, and `≤ 22 * n` Bound -/

/-- Fuel-indexed BFPRT median-of-medians selection algorithm over any `[LinearOrder α]`.
When `fuel ≥ xs.length`, the `fuel = 0` fallback is unreachable and `bfprtSelectFuel` executes
the exact recursive 5-group median-of-medians algorithm with base case `xs.length ≤ 5`. -/
def bfprtSelectFuel {α : Type*} [LinearOrder α] :
    ℕ → (xs : List α) → (k : ℕ) → k < xs.length → CompRes α
  | 0, xs, k, hk =>
      let r := sort5 xs
      ⟨r.val.getD k (xs[k]'hk), r.comps⟩
  | fuel + 1, xs, k, hk =>
      if xs.length ≤ 5 then
        let r := sort5 xs
        ⟨r.val.getD k (xs[k]'hk), r.comps⟩
      else
        let sp := split5Groups xs
        let gm := groupMedians sp.1 sp.2.1
        if hgm : 0 < gm.val.length then
          let mid := (gm.val.length - 1) / 2
          have hmid : mid < gm.val.length :=
            lt_of_le_of_lt (Nat.div_le_self _ 2) (Nat.sub_lt hgm Nat.one_pos)
          let rPiv := bfprtSelectFuel fuel gm.val mid hmid
          let pivot := rPiv.val
          let rPart := partitionSplit5 pivot sp.1 sp.2.1
          let L := rPart.val.1
          let E := rPart.val.2.1
          let G := rPart.val.2.2
          let baseComps := sp.2.2 + gm.comps + rPiv.comps + rPart.comps
          if hL : k < L.length then
            let rRec := bfprtSelectFuel fuel L k hL
            ⟨rRec.val, baseComps + rRec.comps⟩
          else if k < L.length + E.length then
            ⟨pivot, baseComps⟩
          else if hG : k - L.length - E.length < G.length then
            let rRec := bfprtSelectFuel fuel G (k - L.length - E.length) hG
            ⟨rRec.val, baseComps + rRec.comps⟩
          else
            ⟨pivot, baseComps⟩
        else
          ⟨xs[k]'hk, 0⟩

/-- The BFPRT (`1973`) worst-case linear-time selection algorithm: returns the `k`-th smallest
element (`0`-indexed) of `xs` together with its exact comparison count. -/
def bfprtSelect {α : Type*} [LinearOrder α] (xs : List α) (k : ℕ) (hk : k < xs.length) :
    CompRes α :=
  bfprtSelectFuel xs.length xs k hk

/-- Two-piece inductive comparison budget for BFPRT (`≤ 22 * n` for all `n`). -/
def bfprtIndBound (n : ℕ) : ℕ :=
  if n ≤ 5 then 2 * n else 22 * n - 60

/-- `bfprtIndBound n ≤ 22 * n` for all `n`. -/
theorem bfprtIndBound_le (n : ℕ) : bfprtIndBound n ≤ 22 * n := by
  unfold bfprtIndBound
  split_ifs <;> omega

/-- `bfprtIndBound` is monotone in `n`. -/
theorem bfprtIndBound_mono {a b : ℕ} (h : a ≤ b) : bfprtIndBound a ≤ bfprtIndBound b := by
  unfold bfprtIndBound
  split_ifs <;> omega

/-- Key arithmetic step closing the BFPRT linear recurrence for `bfprtIndBound` on all `n ≥ 6`:
given `g = (n + 4) / 5`, `m_lin ≤ 9 * g`, `k_eq ≤ s`, `(g - 1) / 2 ≤ s`, `sub ≤ n - 3 * s`,
and `sub < n`, we have `m_lin + 2 * k_eq + bfprtIndBound g + bfprtIndBound sub ≤ bfprtIndBound n`. -/
theorem bfprtIndBound_recurrence_step {n g m_lin k_eq s sub : ℕ}
    (hn : 6 ≤ n) (hg : g = (n + 4) / 5) (hmlin : m_lin ≤ 9 * g)
    (hkeq : k_eq ≤ s) (hs : (g - 1) / 2 ≤ s) (hsub1 : sub + 3 * s ≤ n) (hsub2 : sub < n) :
    m_lin + 2 * k_eq + bfprtIndBound g + bfprtIndBound sub ≤ bfprtIndBound n := by
  unfold bfprtIndBound
  split_ifs <;> omega

/-- Joint correctness and `bfprtIndBound` comparison-count theorem for `bfprtSelectFuel`
whenever `xs.length ≤ fuel`. -/
theorem bfprtSelectFuel_spec {α : Type*} [LinearOrder α] :
    ∀ (fuel : ℕ) (xs : List α) (k : ℕ) (hk : k < xs.length),
      xs.length ≤ fuel →
      (bfprtSelectFuel fuel xs k hk).val = (sortedList xs)[k]'(by simp [hk]) ∧
      (bfprtSelectFuel fuel xs k hk).comps ≤ bfprtIndBound xs.length
  | 0, xs, k, hk, hle => by omega
  | fuel + 1, xs, k, hk, hle => by
      by_cases h5 : xs.length ≤ 5
      · simp only [bfprtSelectFuel, h5, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · have hlen : (sort5 xs).val.length = xs.length := by
            rw [sort5_val_eq_sortedList, sortedList_length]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp [sort5_val_eq_sortedList]
        · have h1 := sort5_compCount_le_two_mul xs
          unfold bfprtIndBound; simp [h5]; exact h1
      · simp only [bfprtSelectFuel, h5, ↓reduceIte]
        have hxs_ne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hsp := split5Groups_spec xs
        have hgm := groupMedians_spec xs
        dsimp only at hsp hgm
        set sp := split5Groups xs
        set gm := groupMedians sp.1 sp.2.1
        have hgm_len : gm.val.length = (xs.length + 4) / 5 := hgm.1
        have hgm_pos : 0 < gm.val.length := by omega
        have hgm_lt : gm.val.length < xs.length := by omega
        have hgm_pos' : 0 < (groupMedians (split5Groups xs).1 (split5Groups xs).2.1).val.length :=
          hgm_pos
        simp only [hgm_pos', ↓reduceDIte]
        set mid := (gm.val.length - 1) / 2
        have hmid : mid < gm.val.length := by omega
        have ihPiv := bfprtSelectFuel_spec fuel gm.val mid hmid (by omega)
        set rPiv := bfprtSelectFuel fuel gm.val mid hmid
        set pivot := rPiv.val
        have hpiv_eq : pivot = (sortedList gm.val)[mid]'(by simp [hmid]) := ihPiv.1
        have hpart := partitionSplit5_spec pivot xs
        dsimp only at hpart
        set rPart := partitionSplit5 pivot sp.1 sp.2.1
        set L := rPart.val.1
        set E := rPart.val.2.1
        set G := rPart.val.2.2
        have hdisc := bfprt_pivot_discard_bound xs hxs_ne pivot hpiv_eq
        dsimp only at hdisc
        have hsort_split : sortedList xs = sortedList L ++ sortedList E ++ sortedList G :=
          sortedList_eq_partition_append pivot hpart.1 hpart.2.1 hpart.2.2.1
        have hL_lt : L.length < xs.length := hdisc.2.2.2.2.2.2.2.2.1
        have hG_lt : G.length < xs.length := hdisc.2.2.2.2.2.2.2.2.2
        have hpc : rPart.comps = 3 * sp.1.length +
            2 * (sp.1.filter (fun g => decide (g.med = pivot))).length + sp.2.1.length :=
          hpart.2.2.2
        have hrc := ihPiv.2
        split_ifs with hL hLE hGk
        · have ihL := bfprtSelectFuel_spec fuel L k hL (by omega)
          refine ⟨?_, ?_⟩
          · rw [ihL.1]
            have hkL : k < (sortedList L).length := by simp [hL]
            have hsort_assoc : sortedList xs = sortedList L ++ (sortedList E ++ sortedList G) := by
              rw [hsort_split, List.append_assoc]
            have hget : (sortedList xs)[k]'(by simp [hk]) =
                (sortedList L ++ (sortedList E ++ sortedList G))[k]'(by
                  rw [← hsort_assoc]; simp [hk]) := by
              congr 1
            rw [hget, List.getElem_append_left hkL]
          · have hstep := bfprtIndBound_recurrence_step (n := xs.length) (g := gm.val.length)
              (m_lin := sp.2.2 + gm.comps + 3 * sp.1.length + sp.2.1.length)
              (k_eq := (sp.1.filter (fun g => decide (g.med = pivot))).length)
              (s := (sp.1.filter (fun g => decide (pivot ≤ g.med))).length)
              (sub := L.length)
              (by omega) hgm_len hgm.2.2.2 hdisc.1 hdisc.2.2.1 hdisc.2.2.2.2.1 hL_lt
            have hlc := ihL.2
            change sp.2.2 + gm.comps + rPiv.comps + rPart.comps +
              (bfprtSelectFuel fuel L k hL).comps ≤ bfprtIndBound xs.length
            omega
        · refine ⟨?_, ?_⟩
          · have hget : (sortedList xs)[k]'(by simp [hk]) =
                (sortedList L ++ sortedList E ++ sortedList G)[k]'(by
                  rw [← hsort_split]; simp [hk]) := by
              congr 1
            rw [hget]
            have hgeL : (sortedList L).length ≤ k := by simp; omega
            have hltLE : k < (sortedList L ++ sortedList E).length := by
              simp [List.length_append]; omega
            rw [List.getElem_append_left hltLE, List.getElem_append_right hgeL]
            have hmemE : (sortedList E)[k - (sortedList L).length]'(by
                simp only [sortedList_length]; omega) ∈ E :=
              (sortedList_perm E).subset (List.getElem_mem _)
            have hmemF : (sortedList E)[k - (sortedList L).length]'(by
                simp only [sortedList_length]; omega) ∈ xs.filter (fun x => decide (x = pivot)) :=
              hpart.2.1.subset hmemE
            exact (of_decide_eq_true (List.mem_filter.mp hmemF).2).symm
          · have hstep := bfprtIndBound_recurrence_step (n := xs.length) (g := gm.val.length)
              (m_lin := sp.2.2 + gm.comps + 3 * sp.1.length + sp.2.1.length)
              (k_eq := (sp.1.filter (fun g => decide (g.med = pivot))).length)
              (s := (sp.1.filter (fun g => decide (pivot ≤ g.med))).length)
              (sub := L.length)
              (by omega) hgm_len hgm.2.2.2 hdisc.1 hdisc.2.2.1 hdisc.2.2.2.2.1 hL_lt
            change sp.2.2 + gm.comps + rPiv.comps + rPart.comps ≤ bfprtIndBound xs.length
            omega
        · have ihG := bfprtSelectFuel_spec fuel G (k - L.length - E.length) hGk (by omega)
          refine ⟨?_, ?_⟩
          · rw [ihG.1]
            have hget : (sortedList xs)[k]'(by simp [hk]) =
                (sortedList L ++ sortedList E ++ sortedList G)[k]'(by
                  rw [← hsort_split]; simp [hk]) := by
              congr 1
            rw [hget]
            have hgeLE : (sortedList L ++ sortedList E).length ≤ k := by
              simp [List.length_append]; omega
            rw [List.getElem_append_right hgeLE]
            congr 1
            simp [List.length_append]; omega
          · have hstep := bfprtIndBound_recurrence_step (n := xs.length) (g := gm.val.length)
              (m_lin := sp.2.2 + gm.comps + 3 * sp.1.length + sp.2.1.length)
              (k_eq := (sp.1.filter (fun g => decide (g.med = pivot))).length)
              (s := (sp.1.filter (fun g => decide (g.med ≤ pivot))).length)
              (sub := G.length)
              (by omega) hgm_len hgm.2.2.2 hdisc.2.1 hdisc.2.2.2.1 hdisc.2.2.2.2.2.1 hG_lt
            have hgc := ihG.2
            change sp.2.2 + gm.comps + rPiv.comps + rPart.comps +
              (bfprtSelectFuel fuel G (k - L.length - E.length) hGk).comps ≤ bfprtIndBound xs.length
            omega
        · exfalso
          have hsum : L.length + E.length + G.length = xs.length :=
            partitionSplit5_lengths_sum pivot xs
          omega

/-- **Exact Functional Correctness (`bfprtSelect_eq_sort_get`):**
For every `[LinearOrder α]`, every list `xs : List α`, and every `k < xs.length`,
`(bfprtSelect xs k hk).val` equals the exact `k`-th order statistic `(sortedList xs)[k]`. -/
theorem bfprtSelect_eq_sort_get {α : Type*} [LinearOrder α] (xs : List α)
    (k : ℕ) (hk : k < xs.length) :
    (bfprtSelect xs k hk).val = (sortedList xs)[k]'(by simp [hk]) :=
  (bfprtSelectFuel_spec xs.length xs k hk le_rfl).1

/-- **Unconditional Linear Worst-Case Comparison Bound (`bfprtSelect_comps_le_22`):**
For every `[LinearOrder α]`, every list `xs`, and every `k < xs.length`, `bfprtSelect`
performs at most `22 * xs.length` comparisons. -/
theorem bfprtSelect_comps_le_22 {α : Type*} [LinearOrder α] (xs : List α)
    (k : ℕ) (hk : k < xs.length) :
    (bfprtSelect xs k hk).comps ≤ 22 * xs.length :=
  le_trans (bfprtSelectFuel_spec xs.length xs k hk le_rfl).2 (bfprtIndBound_le xs.length)

/-- Explicit worst-case comparison-count recurrence upper-bound function `bfprtRecBound n`:
models `T(n) ≤ T(⌈n/5⌉) + T(min(n-1, ⌊7n/10⌋ + 6)) + (11 * n) / 5` with `T(n) ≤ 7` for `n ≤ 5`. -/
def bfprtRecBound : ℕ → ℕ
  | n =>
      if h : n ≤ 5 then 2 * n
      else
        let g := (n + 4) / 5
        let s := min (n - 1) ((7 * n) / 10 + 6)
        have hg : g < n := by omega
        have hs : s < n := by omega
        (11 * n) / 5 + bfprtRecBound g + bfprtRecBound s
termination_by n => n

/-- Exact BFPRT comparison-count recurrence inequality (`bfprtSelect_comps_le`):
every recursive step of `bfprtSelect` on `xs` of length `n > 5` obeys
`comps ≤ (11 * n) / 5 + bfprtIndBound ⌈n/5⌉ + bfprtIndBound (⌊7n/10⌋ + 6)`
and the sharper `≤ bfprtIndBound n ≤ 22 * n`. -/
theorem bfprtSelect_comps_le {α : Type*} [LinearOrder α] (xs : List α)
    (k : ℕ) (hk : k < xs.length) :
    (bfprtSelect xs k hk).comps ≤ bfprtIndBound xs.length ∧
    (5 < xs.length →
      (bfprtSelect xs k hk).comps ≤
        (11 * xs.length) / 5 +
        bfprtIndBound ((xs.length + 4) / 5) +
        bfprtIndBound ((7 * xs.length) / 10 + 6)) := by
  have hspec := bfprtSelectFuel_spec xs.length xs k hk le_rfl
  unfold bfprtSelect
  refine ⟨hspec.2, fun hgt => ?_⟩
  have h1 := hspec.2
  unfold bfprtIndBound at h1 ⊢
  have h5 : ¬ xs.length ≤ 5 := by omega
  simp only [h5, ↓reduceIte] at h1
  split_ifs <;> omega

/-! ### Section 4: Compiled `CompTree n` Realization of BFPRT -/

/-- Compiled decision tree computing the lower median of a nonempty list of `≤ 5` indices under
`lexKey v` in depth `≤ 6` and `5 * depth ≤ 6 * xs.length`. -/
def median5Tree {n : ℕ} : (xs : List (Fin n)) → xs ≠ [] → CompTree n
  | [a], _ => .leaf a
  | [a, b], _ => (sort2Tree a b).map Prod.fst
  | [a, b, c], _ =>
      (sort5Tree [a, b, c]).map fun l => l.getD 1 a
  | [a, b, c, d], _ =>
      (sort2Tree a b).bind fun (a₁, b₁) =>
      (sort2Tree c d).bind fun (c₁, d₁) =>
      (DecisionTree.cmpLex a₁ c₁).bind fun h1 =>
        if h1 then
          (DecisionTree.cmpLex b₁ c₁).map fun h2 => if h2 then b₁ else c₁
        else
          (DecisionTree.cmpLex a₁ d₁).map fun h3 => if h3 then a₁ else d₁
  | [a, b, c, d, e], _ => (median5PartTree a b c d e).map Part5.med
  | a :: b :: c :: d :: e :: _ :: _, _ => (median5PartTree a b c d e).map Part5.med

/-- Depth ratio bound `5 * (median5Tree xs hne).depth ≤ 6 * xs.length` and `depth ≤ 6`. -/
theorem median5Tree_depth_le {n : ℕ} (xs : List (Fin n)) (hne : xs ≠ []) :
    (median5Tree xs hne).depth ≤ 6 ∧ 5 * (median5Tree xs hne).depth ≤ 6 * xs.length := by
  match xs with
  | [a] => simp [median5Tree, DecisionTree.depth]
  | [a, b] =>
      simp only [median5Tree, DecisionTree.map_depth, List.length_cons, List.length_nil]
      have := sort2Tree_depth_le a b; omega
  | [a, b, c] =>
      simp only [median5Tree, DecisionTree.map_depth, List.length_cons, List.length_nil]
      have h1 : (sort5Tree [a, b, c]).depth ≤ 3 := by
        simp only [sort5Tree]
        refine le_trans (DecisionTree.bind_depth_le (sort2Tree a b) _ 2
          (fun p => insert2Tree_depth_le c p.1 p.2))
          (Nat.add_le_add_right (sort2Tree_depth_le a b) 2)
      omega
  | [a, b, c, d] =>
      have h4 : (median5Tree [a, b, c, d] hne).depth ≤ 4 := by
        simp only [median5Tree]
        refine le_trans (DecisionTree.bind_depth_le (sort2Tree a b) _ 3 fun ⟨a₁, b₁⟩ => ?_)
          (Nat.add_le_add_right (sort2Tree_depth_le a b) 3)
        refine le_trans (DecisionTree.bind_depth_le (sort2Tree c d) _ 2 fun ⟨c₁, d₁⟩ => ?_)
          (Nat.add_le_add_right (sort2Tree_depth_le c d) 2)
        refine le_trans (DecisionTree.bind_depth_le (DecisionTree.cmpLex a₁ c₁) _ 1
          fun h1 => ?_) (Nat.add_le_add_right (DecisionTree.cmpLex_depth_le a₁ c₁) 1)
        cases h1
        · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.map_depth]
          exact DecisionTree.cmpLex_depth_le a₁ d₁
        · simp only [↓reduceIte, DecisionTree.map_depth]
          exact DecisionTree.cmpLex_depth_le b₁ c₁
      simp only [List.length_cons, List.length_nil]; omega
  | [a, b, c, d, e] =>
      simp only [median5Tree, DecisionTree.map_depth, List.length_cons, List.length_nil]
      have := median5PartTree_depth_le_six a b c d e; omega
  | a :: b :: c :: d :: e :: f :: rest =>
      simp only [median5Tree, DecisionTree.map_depth, List.length_cons]
      have := median5PartTree_depth_le_six a b c d e; omega

private theorem mem_leaves_map_m2 {n : ℕ} {β γ : Type*} (f : β → γ)
    (t : DecisionTree n β) {y : γ} (hy : y ∈ (t.map f).leaves) :
    ∃ x ∈ t.leaves, f x = y := by
  induction t with
  | leaf x =>
      simp only [DecisionTree.map, DecisionTree.leaves, List.mem_singleton] at hy
      exact ⟨x, by simp [DecisionTree.leaves], hy.symm⟩
  | node i j l r ihl ihr =>
      simp only [DecisionTree.map, DecisionTree.leaves, List.mem_append] at hy ⊢
      rcases hy with hl | hr
      · rcases ihl hl with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl hx, rfl⟩
      · rcases ihr hr with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩

/-- Every leaf output of `median5Tree xs hne` belongs to `xs`. -/
theorem median5Tree_leaves_mem {n : ℕ} (xs : List (Fin n)) (hne : xs ≠ []) :
    ∀ x ∈ (median5Tree xs hne).leaves, x ∈ xs := by
  intro x hx
  have hs2 : ∀ (u w : Fin n) (p : Fin n × Fin n),
      p ∈ (sort2Tree u w).leaves → (p.1 = u ∧ p.2 = w) ∨ (p.1 = w ∧ p.2 = u) := by
    intro u w p hp
    simp only [sort2Tree, DecisionTree.cmpLex] at hp
    split_ifs at hp <;> simp [DecisionTree.map, DecisionTree.leaves] at hp
    · subst hp; exact Or.inr ⟨rfl, rfl⟩
    · rcases hp with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hp with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  match xs with
  | [a] =>
      simp only [median5Tree, DecisionTree.leaves, List.mem_singleton] at hx
      simp [hx]
  | [a, b] =>
      rcases mem_leaves_map_m2 _ _ hx with ⟨p, hp, rfl⟩
      rcases hs2 a b p hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  | [a, b, c] =>
      rcases mem_leaves_map_m2 _ _ hx with ⟨l, hl, rfl⟩
      have hperm := sort5Tree_leaves_perm [a, b, c] l hl
      have hlen : l.length = 3 := hperm.length_eq
      have hget : l.getD 1 a = l[1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]
      exact hperm.subset (List.getElem_mem _)
  | [a, b, c, d] =>
      rcases DecisionTree.mem_leaves_bind hx with ⟨p1, hp1, hx1⟩
      rcases DecisionTree.mem_leaves_bind hx1 with ⟨p2, hp2, hx2⟩
      rcases DecisionTree.mem_leaves_bind hx2 with ⟨b1, _, hx3⟩
      have hm1 : p1.1 ∈ [a, b, c, d] ∧ p1.2 ∈ [a, b, c, d] := by
        rcases hs2 a b p1 hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have hm2 : p2.1 ∈ [a, b, c, d] ∧ p2.2 ∈ [a, b, c, d] := by
        rcases hs2 c d p2 hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx3
        rcases mem_leaves_map_m2 _ _ hx3 with ⟨b3, _, rfl⟩
        cases b3 <;> simp [hm1.1, hm2.2]
      · simp only [↓reduceIte] at hx3
        rcases mem_leaves_map_m2 _ _ hx3 with ⟨b2, _, rfl⟩
        cases b2 <;> simp [hm1.2, hm2.1]
  | [a, b, c, d, e] =>
      rcases mem_leaves_map_m2 _ _ hx with ⟨p, hp, rfl⟩
      rcases DecisionTree.mem_leaves_bind hp with ⟨p1, hp1, h1⟩
      rcases DecisionTree.mem_leaves_bind h1 with ⟨p2, hp2, h2⟩
      rcases DecisionTree.mem_leaves_bind h2 with ⟨bac, _, h3⟩
      rcases DecisionTree.mem_leaves_bind h3 with ⟨pxy, hxy, h4⟩
      rcases DecisionTree.mem_leaves_bind h4 with ⟨bxv, _, h5⟩
      have hm1 : p1.1 ∈ [a, b, c, d, e] ∧ p1.2 ∈ [a, b, c, d, e] := by
        rcases hs2 a b p1 hp1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      have hm2 : p2.1 ∈ [a, b, c, d, e] ∧ p2.2 ∈ [a, b, c, d, e] := by
        rcases hs2 c d p2 hp2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> simp [hc, hd]
      set q := if bac then (p1.1, p1.2, p2.1, p2.2) else (p2.1, p2.2, p1.1, p1.2)
      have hq : q.2.1 ∈ [a, b, c, d, e] ∧ q.2.2.1 ∈ [a, b, c, d, e] ∧ q.2.2.2 ∈ [a, b, c, d, e] := by
        cases bac <;> simp [q, hm1, hm2]
      have hmxy : pxy.1 ∈ [a, b, c, d, e] ∧ pxy.2 ∈ [a, b, c, d, e] := by
        rcases hs2 q.2.1 e pxy hxy with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> simp [h6, h7, hq.1]
      cases bxv
      · simp only [Bool.false_eq_true, ↓reduceIte] at h5
        rcases mem_leaves_map_m2 _ _ h5 with ⟨bx2, _, rfl⟩
        cases bx2
        · exact hq.2.2
        · exact hmxy.1
      · simp only [↓reduceIte] at h5
        rcases mem_leaves_map_m2 _ _ h5 with ⟨by1, _, rfl⟩
        cases by1
        · exact hq.2.1
        · exact hmxy.2
  | a :: b :: c :: d :: e :: f :: rest =>
      rcases mem_leaves_map_m2 _ _ hx with ⟨p, hp, rfl⟩
      rcases DecisionTree.mem_leaves_bind hp with ⟨p1, hp1, h1⟩
      rcases DecisionTree.mem_leaves_bind h1 with ⟨p2, hp2, h2⟩
      rcases DecisionTree.mem_leaves_bind h2 with ⟨bac, _, h3⟩
      rcases DecisionTree.mem_leaves_bind h3 with ⟨pxy, hxy, h4⟩
      rcases DecisionTree.mem_leaves_bind h4 with ⟨bxv, _, h5⟩
      have hm1 : p1.1 ∈ a :: b :: c :: d :: e :: f :: rest ∧
          p1.2 ∈ a :: b :: c :: d :: e :: f :: rest := by
        rcases hs2 a b p1 hp1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      have hm2 : p2.1 ∈ a :: b :: c :: d :: e :: f :: rest ∧
          p2.2 ∈ a :: b :: c :: d :: e :: f :: rest := by
        rcases hs2 c d p2 hp2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> simp [hc, hd]
      set q := if bac then (p1.1, p1.2, p2.1, p2.2) else (p2.1, p2.2, p1.1, p1.2)
      have hq : q.2.1 ∈ a :: b :: c :: d :: e :: f :: rest ∧
          q.2.2.1 ∈ a :: b :: c :: d :: e :: f :: rest ∧
          q.2.2.2 ∈ a :: b :: c :: d :: e :: f :: rest := by
        cases bac <;> simp [q, hm1, hm2]
      have hmxy : pxy.1 ∈ a :: b :: c :: d :: e :: f :: rest ∧
          pxy.2 ∈ a :: b :: c :: d :: e :: f :: rest := by
        rcases hs2 q.2.1 e pxy hxy with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> simp [h6, h7, hq.1]
      cases bxv
      · simp only [Bool.false_eq_true, ↓reduceIte] at h5
        rcases mem_leaves_map_m2 _ _ h5 with ⟨bx2, _, rfl⟩
        cases bx2
        · exact hq.2.2
        · exact hmxy.1
      · simp only [↓reduceIte] at h5
        rcases mem_leaves_map_m2 _ _ h5 with ⟨by1, _, rfl⟩
        cases by1
        · exact hq.2.1
        · exact hmxy.2

/-- Every leaf `p` of `median5PartTree a b c d e` satisfies `p.toList ~ [a, b, c, d, e]`. -/
theorem median5PartTree_leaves_perm {n : ℕ} (a b c d e : Fin n) :
    ∀ p ∈ (median5PartTree a b c d e).leaves, p.toList ~ [a, b, c, d, e] := by
  intro p hp
  have hs2 : ∀ (u w : Fin n) (q : Fin n × Fin n),
      q ∈ (sort2Tree u w).leaves → [q.1, q.2] ~ [u, w] := by
    intro u w q hq
    simp only [sort2Tree, DecisionTree.cmpLex] at hq
    split_ifs at hq <;> simp [DecisionTree.map, DecisionTree.leaves] at hq
    · subst hq; exact List.Perm.swap _ _ _
    · rcases hq with rfl | rfl
      · exact List.Perm.swap _ _ _
      · exact List.Perm.refl _
    · rcases hq with rfl | rfl
      · exact List.Perm.refl _
      · exact List.Perm.swap _ _ _
  rcases DecisionTree.mem_leaves_bind hp with ⟨p1, hp1, h1⟩
  rcases DecisionTree.mem_leaves_bind h1 with ⟨p2, hp2, h2⟩
  rcases DecisionTree.mem_leaves_bind h2 with ⟨bac, _, h3⟩
  rcases DecisionTree.mem_leaves_bind h3 with ⟨pxy, hxy, h4⟩
  rcases DecisionTree.mem_leaves_bind h4 with ⟨bxv, _, h5⟩
  have h4p : [p1.1, p1.2, p2.1, p2.2] ~ [a, b, c, d] :=
    (hs2 a b p1 hp1).append (hs2 c d p2 hp2)
  set q := if bac then (p1.1, p1.2, p2.1, p2.2) else (p2.1, p2.2, p1.1, p1.2)
  have hqp : [q.1, q.2.1, q.2.2.1, q.2.2.2] ~ [a, b, c, d] := by
    cases bac
    · exact ((show [p2.1, p2.2] ++ [p1.1, p1.2] ~ [p1.1, p1.2] ++ [p2.1, p2.2] from
        List.perm_append_comm)).trans h4p
    · exact h4p
  have h5p : [q.1, pxy.1, pxy.2, q.2.2.1, q.2.2.2] ~ [a, b, c, d, e] := by
    have s1 : [q.1, pxy.1, pxy.2, q.2.2.1, q.2.2.2] ~ [q.1, q.2.1, e, q.2.2.1, q.2.2.2] :=
      List.Perm.cons q.1 ((hs2 q.2.1 e pxy hxy).append_right [q.2.2.1, q.2.2.2])
    have s2 : [q.1, q.2.1, e, q.2.2.1, q.2.2.2] ~ [q.1, q.2.1, q.2.2.1, q.2.2.2, e] :=
      List.Perm.cons q.1 (List.Perm.cons q.2.1
        ((List.Perm.swap q.2.2.1 e [q.2.2.2]).trans
          (List.Perm.cons q.2.2.1 (List.Perm.swap q.2.2.2 e []))))
    exact s1.trans (s2.trans (hqp.append_right [e]))
  cases bxv
  · simp only [Bool.false_eq_true, ↓reduceIte] at h5
    rcases mem_leaves_map_m2 _ _ h5 with ⟨bx2, _, rfl⟩
    cases bx2
    · simp only [Bool.false_eq_true, ↓reduceIte, Part5.toList]
      exact (List.Perm.cons q.1 (show [q.2.2.1, q.2.2.2] ++ [pxy.1, pxy.2] ~
          [pxy.1, pxy.2] ++ [q.2.2.1, q.2.2.2] from List.perm_append_comm)).trans h5p
    · simp only [↓reduceIte, Part5.toList]
      exact (List.Perm.cons q.1 ((List.Perm.swap pxy.1 q.2.2.1 [pxy.2, q.2.2.2]).trans
        (List.Perm.cons pxy.1 (List.Perm.swap pxy.2 q.2.2.1 [q.2.2.2])))).trans h5p
  · simp only [↓reduceIte] at h5
    rcases mem_leaves_map_m2 _ _ h5 with ⟨by1, _, rfl⟩
    cases by1
    · simp only [Bool.false_eq_true, ↓reduceIte, Part5.toList]
      exact (List.Perm.cons q.1 (List.Perm.cons pxy.1
        (List.Perm.swap pxy.2 q.2.2.1 [q.2.2.2]))).trans h5p
    · simp only [↓reduceIte, Part5.toList]
      exact h5p

/-- Compiled decision tree splitting an index list `idxs` into `(gs, rem)` where each `g ∈ gs`
is a `lexKey`-valid `Part5 (Fin n)`. -/
def split5GroupsTree {n : ℕ} : List (Fin n) → DecisionTree n (List (Part5 (Fin n)) × List (Fin n))
  | a :: b :: c :: d :: e :: rest =>
      (median5PartTree a b c d e).bind fun g =>
      (split5GroupsTree rest).map fun res => (g :: res.1, res.2)
  | rem => .leaf ([], rem)

/-- Depth and leaf-invariant specification of `split5GroupsTree`. -/
theorem split5GroupsTree_spec {n : ℕ} :
    ∀ idxs : List (Fin n),
      (split5GroupsTree idxs).depth ≤ 6 * (idxs.length / 5) ∧
      (∀ res ∈ (split5GroupsTree idxs).leaves,
        res.2.length < 5 ∧
        5 * res.1.length + res.2.length = idxs.length ∧
        res.1.flatMap Part5.toList ++ res.2 ~ idxs)
  | [] => by
      refine ⟨by simp [split5GroupsTree, DecisionTree.depth], fun res h => ?_⟩
      simp only [split5GroupsTree, DecisionTree.leaves, List.mem_singleton] at h
      subst h; simp
  | [a] => by
      refine ⟨by simp [split5GroupsTree, DecisionTree.depth], fun res h => ?_⟩
      simp only [split5GroupsTree, DecisionTree.leaves, List.mem_singleton] at h
      subst h; simp
  | [a, b] => by
      refine ⟨by simp [split5GroupsTree, DecisionTree.depth], fun res h => ?_⟩
      simp only [split5GroupsTree, DecisionTree.leaves, List.mem_singleton] at h
      subst h; simp
  | [a, b, c] => by
      refine ⟨by simp [split5GroupsTree, DecisionTree.depth], fun res h => ?_⟩
      simp only [split5GroupsTree, DecisionTree.leaves, List.mem_singleton] at h
      subst h; simp
  | [a, b, c, d] => by
      refine ⟨by simp [split5GroupsTree, DecisionTree.depth], fun res h => ?_⟩
      simp only [split5GroupsTree, DecisionTree.leaves, List.mem_singleton] at h
      subst h; simp
  | a :: b :: c :: d :: e :: rest => by
      have ih := split5GroupsTree_spec rest
      constructor
      · simp only [split5GroupsTree]
        have h1 := median5PartTree_depth_le_six a b c d e
        have h2 := DecisionTree.bind_depth_le (median5PartTree a b c d e)
          (fun g => (split5GroupsTree rest).map fun res => (g :: res.1, res.2))
          (6 * (rest.length / 5)) (fun _ => by rw [DecisionTree.map_depth]; exact ih.1)
        simp only [List.length_cons]; omega
      · intro res hres
        simp only [split5GroupsTree] at hres
        rcases DecisionTree.mem_leaves_bind hres with ⟨g, hg, h1⟩
        rcases mem_leaves_map_m2 _ _ h1 with ⟨r, hr, rfl⟩
        have hgp := median5PartTree_leaves_perm a b c d e g hg
        have hrsp := ih.2 r hr
        refine ⟨hrsp.1, by simp only [List.length_cons]; omega, ?_⟩
        simp only [List.flatMap_cons, List.append_assoc]
        exact (hgp.append hrsp.2.2)
termination_by idxs => idxs.length

/-- Evaluation of `split5GroupsTree` produces `lexKey v`-valid `Part5` groups. -/
theorem split5GroupsTree_eval_valid {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) (idxs : List (Fin n)) :
    ∀ g ∈ ((split5GroupsTree idxs).eval v).1,
      lexKey v g.lo₁ ≤ lexKey v g.med ∧ lexKey v g.lo₂ ≤ lexKey v g.med ∧
      lexKey v g.med ≤ lexKey v g.hi₁ ∧ lexKey v g.med ≤ lexKey v g.hi₂ := by
  match idxs with
  | [] => simp [split5GroupsTree, DecisionTree.eval]
  | [_] => simp [split5GroupsTree, DecisionTree.eval]
  | [_, _] => simp [split5GroupsTree, DecisionTree.eval]
  | [_, _, _] => simp [split5GroupsTree, DecisionTree.eval]
  | [_, _, _, _] => simp [split5GroupsTree, DecisionTree.eval]
  | a :: b :: c :: d :: e :: rest =>
      intro g hg
      simp only [split5GroupsTree, DecisionTree.bind_eval, DecisionTree.map_eval,
        List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact (median5PartTree_spec v a b c d e).2
      · exact split5GroupsTree_eval_valid v rest g hg
termination_by idxs.length

/-- Compiled 3-way partition of an index list against `pivot` under `lexKey v` using at most
`idxs.length` binary comparisons (0 comparisons when `x = pivot`). -/
def partition3Tree {n : ℕ} (pivot : Fin n) :
    List (Fin n) → DecisionTree n (List (Fin n) × List (Fin n) × List (Fin n))
  | [] => .leaf ([], [], [])
  | x :: xs =>
      if x = pivot then
        (partition3Tree pivot xs).map fun (l, e, g) => (l, x :: e, g)
      else
        (DecisionTree.cmpLex x pivot).bind fun hlt =>
        (partition3Tree pivot xs).map fun (l, e, g) =>
          if hlt then (x :: l, e, g) else (l, e, x :: g)

/-- `partition3Tree` has depth at most `xs.length` and every leaf preserves total length. -/
theorem partition3Tree_depth_le {n : ℕ} (pivot : Fin n) (xs : List (Fin n)) :
    (partition3Tree pivot xs).depth ≤ xs.length := by
  induction xs with
  | nil => simp [partition3Tree, DecisionTree.depth]
  | cons x xs ih =>
      simp only [partition3Tree, List.length_cons]
      split_ifs
      · rw [DecisionTree.map_depth]; omega
      · have h1 := DecisionTree.cmpLex_depth_le x pivot
        refine le_trans (DecisionTree.bind_depth_le (DecisionTree.cmpLex x pivot) _ xs.length
          (fun _ => by rw [DecisionTree.map_depth]; exact ih)) (by omega)

/-- Exact evaluation specification of `partition3Tree` under `lexKey v`. -/
theorem partition3Tree_eval {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) (pivot : Fin n) (xs : List (Fin n)) :
    (partition3Tree pivot xs).eval v =
      (xs.filter (fun x => decide (lexKey v x < lexKey v pivot)),
       xs.filter (fun x => decide (x = pivot)),
       xs.filter (fun x => decide (lexKey v pivot < lexKey v x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [partition3Tree, List.filter_cons]
      by_cases heq : x = pivot
      · subst heq
        simp only [↓reduceIte, DecisionTree.map_eval, ih, lt_self_iff_false, decide_false,
          decide_true, Bool.false_eq_true]
      · simp only [heq, ↓reduceIte, DecisionTree.bind_eval, DecisionTree.cmpLex_eval,
          DecisionTree.map_eval, ih, decide_false, Bool.false_eq_true]
        have hne : lexKey v x ≠ lexKey v pivot := fun h => heq (lexKey_injective v h)
        by_cases hlt : lexKey v x < lexKey v pivot
        · have hng : ¬ (lexKey v pivot < lexKey v x) := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hng]
        · have hgt : lexKey v pivot < lexKey v x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          simp [hlt, hgt]

/-- Compiled 5-group partition under `lexKey v`: costs `0` comparisons if `p.med = pivot`
(since `lexKey v` is injective, `lo₁, lo₂ < pivot` and `pivot < hi₁, hi₂` automatically!),
and at most `3` binary comparisons otherwise! -/
def partition5GroupTree {n : ℕ} (pivot : Fin n) (p : Part5 (Fin n)) :
    DecisionTree n (List (Fin n) × List (Fin n) × List (Fin n)) :=
  if p.med = pivot then
    .leaf ([p.lo₁, p.lo₂], [p.med], [p.hi₁, p.hi₂])
  else
    (DecisionTree.cmpLex p.med pivot).bind fun hlt =>
      if hlt then
        (partition3Tree pivot [p.hi₁, p.hi₂]).map fun (l, e, g) =>
          (p.lo₁ :: p.lo₂ :: p.med :: l, e, g)
      else
        (partition3Tree pivot [p.lo₁, p.lo₂]).map fun (l, e, g) =>
          (l, e, p.med :: p.hi₁ :: p.hi₂ :: g)

/-- `partition5GroupTree` ALWAYS has depth at most `3` (zero when `p.med = pivot`). -/
theorem partition5GroupTree_depth_le {n : ℕ} (pivot : Fin n) (p : Part5 (Fin n)) :
    (partition5GroupTree pivot p).depth ≤ 3 := by
  unfold partition5GroupTree
  split_ifs
  · simp [DecisionTree.depth]
  · refine le_trans (DecisionTree.bind_depth_le (DecisionTree.cmpLex p.med pivot) _ 2
      fun hlt => ?_) (by have := DecisionTree.cmpLex_depth_le p.med pivot; omega)
    cases hlt
    · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.map_depth]
      exact partition3Tree_depth_le pivot [p.lo₁, p.lo₂]
    · simp only [↓reduceIte, DecisionTree.map_depth]
      exact partition3Tree_depth_le pivot [p.hi₁, p.hi₂]

/-- Exact evaluation specification of `partition5GroupTree` on a `Nodup` `lexKey`-valid `Part5`. -/
theorem partition5GroupTree_eval {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) (pivot : Fin n) (p : Part5 (Fin n))
    (hnd : p.toList.Nodup)
    (hlo₁ : lexKey v p.lo₁ ≤ lexKey v p.med) (hlo₂ : lexKey v p.lo₂ ≤ lexKey v p.med)
    (hhi₁ : lexKey v p.med ≤ lexKey v p.hi₁) (hhi₂ : lexKey v p.med ≤ lexKey v p.hi₂) :
    let r := (partition5GroupTree pivot p).eval v
    r.1 ~ p.toList.filter (fun x => decide (lexKey v x < lexKey v pivot)) ∧
    r.2.1 ~ p.toList.filter (fun x => decide (x = pivot)) ∧
    r.2.2 ~ p.toList.filter (fun x => decide (lexKey v pivot < lexKey v x)) := by
  unfold partition5GroupTree
  by_cases heq : p.med = pivot
  · simp only [heq, ↓reduceIte, DecisionTree.eval, Part5.toList, List.filter_cons, List.filter_nil]
    have hnd' : ([p.lo₁, p.lo₂, pivot, p.hi₁, p.hi₂] : List (Fin n)).Nodup := by
      simpa [Part5.toList, heq] using hnd
    have hlo1_ne : p.lo₁ ≠ pivot := by simp [List.nodup_cons] at hnd'; exact hnd'.1.2.1
    have hlo2_ne : p.lo₂ ≠ pivot := by simp [List.nodup_cons] at hnd'; exact hnd'.2.1.1
    have hhi1_ne : p.hi₁ ≠ pivot := by simp [List.nodup_cons] at hnd'; exact Ne.symm hnd'.2.2.1.1
    have hhi2_ne : p.hi₂ ≠ pivot := by simp [List.nodup_cons] at hnd'; exact Ne.symm hnd'.2.2.1.2
    have hlo1_lt : lexKey v p.lo₁ < lexKey v pivot :=
      lt_of_le_of_ne (heq ▸ hlo₁) (fun h => hlo1_ne (lexKey_injective v h))
    have hlo2_lt : lexKey v p.lo₂ < lexKey v pivot :=
      lt_of_le_of_ne (heq ▸ hlo₂) (fun h => hlo2_ne (lexKey_injective v h))
    have hhi1_gt : lexKey v pivot < lexKey v p.hi₁ :=
      lt_of_le_of_ne (heq ▸ hhi₁) (fun h => hhi1_ne (lexKey_injective v h.symm))
    have hhi2_gt : lexKey v pivot < lexKey v p.hi₂ :=
      lt_of_le_of_ne (heq ▸ hhi₂) (fun h => hhi2_ne (lexKey_injective v h.symm))
    simp [hlo1_lt, hlo2_lt, hhi1_gt, hhi2_gt, hlo1_ne, hlo2_ne, hhi1_ne, hhi2_ne,
      not_lt.mpr (le_of_lt hlo1_lt), not_lt.mpr (le_of_lt hlo2_lt),
      not_lt.mpr (le_of_lt hhi1_gt), not_lt.mpr (le_of_lt hhi2_gt)]
  · simp only [heq, ↓reduceIte, DecisionTree.bind_eval, DecisionTree.cmpLex_eval]
    have hne : lexKey v p.med ≠ lexKey v pivot := fun h => heq (lexKey_injective v h)
    by_cases hlt : lexKey v p.med < lexKey v pivot
    · simp only [hlt, decide_true, ↓reduceIte, DecisionTree.map_eval, partition3Tree_eval,
        Part5.toList, List.filter_cons]
      have h1 : lexKey v p.lo₁ < lexKey v pivot := lt_of_le_of_lt hlo₁ hlt
      have h2 : lexKey v p.lo₂ < lexKey v pivot := lt_of_le_of_lt hlo₂ hlt
      have h1ne : p.lo₁ ≠ pivot := fun h => ne_of_lt h1 (by rw [h])
      have h2ne : p.lo₂ ≠ pivot := fun h => ne_of_lt h2 (by rw [h])
      simp [h1, h2, h1ne, h2ne, heq, not_lt.mpr (le_of_lt h1),
        not_lt.mpr (le_of_lt h2), not_lt.mpr (le_of_lt hlt)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.map_eval,
        partition3Tree_eval, Part5.toList]
      have hgt : lexKey v pivot < lexKey v p.med := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have h1 : lexKey v pivot < lexKey v p.hi₁ := lt_of_lt_of_le hgt hhi₁
      have h2 : lexKey v pivot < lexKey v p.hi₂ := lt_of_lt_of_le hgt hhi₂
      have h1ne : p.hi₁ ≠ pivot := fun h => ne_of_gt h1 (by rw [h])
      have h2ne : p.hi₂ ≠ pivot := fun h => ne_of_gt h2 (by rw [h])
      have hsplit : [p.lo₁, p.lo₂, p.med, p.hi₁, p.hi₂] =
          [p.lo₁, p.lo₂] ++ [p.med, p.hi₁, p.hi₂] := rfl
      rw [hsplit, List.filter_append, List.filter_append, List.filter_append]
      have ha : [p.med, p.hi₁, p.hi₂].filter (fun x => decide (lexKey v x < lexKey v pivot)) = [] := by
        simp [not_lt.mpr (le_of_lt hgt), not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2)]
      have hb : [p.med, p.hi₁, p.hi₂].filter (fun x => decide (x = pivot)) = [] := by
        simp [heq, h1ne, h2ne]
      have hc : [p.med, p.hi₁, p.hi₂].filter (fun x => decide (lexKey v pivot < lexKey v x)) =
          [p.med, p.hi₁, p.hi₂] := by
        simp [hgt, h1, h2]
      rw [ha, hb, hc, List.append_nil, List.append_nil]
      refine ⟨List.Perm.refl _, List.Perm.refl _, ?_⟩
      exact (show [p.med, p.hi₁, p.hi₂] ++
            [p.lo₁, p.lo₂].filter (fun x => decide (lexKey v pivot < lexKey v x)) ~
          [p.lo₁, p.lo₂].filter (fun x => decide (lexKey v pivot < lexKey v x)) ++
            [p.med, p.hi₁, p.hi₂] from List.perm_append_comm)

/-- Compiled partition of all full `Part5` groups against `pivot`, depth `≤ 3 * gs.length`. -/
def partitionFullGroupsTree {n : ℕ} (pivot : Fin n) :
    List (Part5 (Fin n)) → DecisionTree n (List (Fin n) × List (Fin n) × List (Fin n))
  | [] => .leaf ([], [], [])
  | g :: gs =>
      (partition5GroupTree pivot g).bind fun r1 =>
      (partitionFullGroupsTree pivot gs).map fun r2 =>
        (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, r1.2.2 ++ r2.2.2)

/-- `partitionFullGroupsTree` has depth at most `3 * gs.length`. -/
theorem partitionFullGroupsTree_depth_le {n : ℕ} (pivot : Fin n) (gs : List (Part5 (Fin n))) :
    (partitionFullGroupsTree pivot gs).depth ≤ 3 * gs.length := by
  induction gs with
  | nil => simp [partitionFullGroupsTree, DecisionTree.depth]
  | cons g gs ih =>
      simp only [partitionFullGroupsTree, List.length_cons]
      have h1 := partition5GroupTree_depth_le pivot g
      have h2 := DecisionTree.bind_depth_le (partition5GroupTree pivot g)
        (fun r1 => (partitionFullGroupsTree pivot gs).map fun r2 =>
          (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, r1.2.2 ++ r2.2.2))
        (3 * gs.length)
        (fun _ => by rw [DecisionTree.map_depth]; exact ih)
      omega

/-- Exact evaluation specification of `partitionFullGroupsTree`. -/
theorem partitionFullGroupsTree_eval {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) (pivot : Fin n) (gs : List (Part5 (Fin n)))
    (hnd : (gs.flatMap Part5.toList).Nodup)
    (hval : ∀ g ∈ gs,
      lexKey v g.lo₁ ≤ lexKey v g.med ∧ lexKey v g.lo₂ ≤ lexKey v g.med ∧
      lexKey v g.med ≤ lexKey v g.hi₁ ∧ lexKey v g.med ≤ lexKey v g.hi₂) :
    let r := (partitionFullGroupsTree pivot gs).eval v
    r.1 ~ (gs.flatMap Part5.toList).filter (fun x => decide (lexKey v x < lexKey v pivot)) ∧
    r.2.1 ~ (gs.flatMap Part5.toList).filter (fun x => decide (x = pivot)) ∧
    r.2.2 ~ (gs.flatMap Part5.toList).filter (fun x => decide (lexKey v pivot < lexKey v x)) := by
  induction gs with
  | nil => simp [partitionFullGroupsTree, DecisionTree.eval]
  | cons g gs ih =>
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      have hg := hval g (by simp)
      have h1 := partition5GroupTree_eval v pivot g hnd.1 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      have h2 := ih hnd.2.1 (fun x hx => hval x (by simp [hx]))
      simp only [partitionFullGroupsTree, DecisionTree.bind_eval, DecisionTree.map_eval,
        List.flatMap_cons, List.filter_append]
      exact ⟨h1.1.append h2.1, h1.2.1.append h2.2.1, h1.2.2.append h2.2.2⟩

/-- Evaluation of `median5Tree` under `lexKey v` equals the lower median of `xs.map (lexKey v)`. -/
theorem median5Tree_eval {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α)
    (xs : List (Fin n)) (hne : xs ≠ []) (hle : xs.length ≤ 5) :
    lexKey v ((median5Tree xs hne).eval v) =
      (sortedList (xs.map (lexKey v)))[(xs.length - 1) / 2]'(by
        have := List.length_pos_of_ne_nil hne; simp; omega) := by
  match xs with
  | [a] => simp [median5Tree, DecisionTree.eval, sortedList]
  | [a, b] =>
      simp only [median5Tree, DecisionTree.map_eval, List.length_cons, List.length_nil]
      have hs := sort2Tree_spec v a b
      set p := (sort2Tree a b).eval v
      have hp : [lexKey v p.1, lexKey v p.2] ~ [lexKey v a, lexKey v b] :=
        hs.2.map (lexKey v)
      have hpw : [lexKey v p.1, lexKey v p.2].Pairwise (· ≤ ·) := by simp [hs.1]
      have hsort : [lexKey v p.1, lexKey v p.2] = sortedList [lexKey v a, lexKey v b] :=
        eq_sortedList_of_perm_pairwise hp hpw
      simp only [List.map_cons, List.map_nil, ← hsort]
      rfl
  | [a, b, c] =>
      simp only [median5Tree, DecisionTree.map_eval, List.length_cons, List.length_nil]
      have hs := sort5Tree_spec v [a, b, c] (by simp)
      set l := (sort5Tree [a, b, c]).eval v
      have hlen : l.length = 3 := hs.1.length_eq
      have hget : l.getD 1 a = l[1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]
      have hsort : l.map (lexKey v) = sortedList ([a, b, c].map (lexKey v)) :=
        eq_sortedList_of_perm_pairwise (hs.1.map (lexKey v)) (List.pairwise_map.mpr hs.2)
      simp only [← hsort, List.getElem_map]
  | [a, b, c, d] =>
      simp only [median5Tree, DecisionTree.bind_eval, DecisionTree.cmpLex_eval,
        List.length_cons, List.length_nil]
      have hab := sort2Tree_spec v a b
      have hcd := sort2Tree_spec v c d
      set p1 := (sort2Tree a b).eval v; set p2 := (sort2Tree c d).eval v
      rcases p1 with ⟨a₁, b₁⟩; rcases p2 with ⟨c₁, d₁⟩
      dsimp only at hab hcd ⊢
      have h4p : [lexKey v a₁, lexKey v b₁, lexKey v c₁, lexKey v d₁] ~
          [a, b, c, d].map (lexKey v) :=
        (hab.2.append hcd.2).map (lexKey v)
      symm
      apply sortedList_getElem_eq_of_counts (by simp)
      · rw [← (h4p.filter _).length_eq]
        by_cases h1 : lexKey v a₁ < lexKey v c₁
        · simp only [h1, decide_true, ↓reduceIte, DecisionTree.map_eval, DecisionTree.cmpLex_eval]
          by_cases h2 : lexKey v b₁ < lexKey v c₁
          · simp only [h2, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
            have h3 : ¬ (lexKey v c₁ < lexKey v b₁) := not_lt.mpr (le_of_lt h2)
            have h4 : ¬ (lexKey v d₁ < lexKey v b₁) := not_lt.mpr (le_trans (le_of_lt h2) hcd.1)
            simp only [lt_self_iff_false, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases decide (lexKey v a₁ < lexKey v b₁) <;> simp
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_cons, List.filter_nil]
            have h4 : ¬ (lexKey v d₁ < lexKey v c₁) := not_lt.mpr hcd.1
            simp only [lt_self_iff_false, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases decide (lexKey v a₁ < lexKey v c₁) <;> simp
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte,
            DecisionTree.map_eval, DecisionTree.cmpLex_eval]
          by_cases h3 : lexKey v a₁ < lexKey v d₁
          · simp only [h3, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
            have h4 : ¬ (lexKey v b₁ < lexKey v a₁) := not_lt.mpr hab.1
            have h5 : ¬ (lexKey v d₁ < lexKey v a₁) := not_lt.mpr (le_of_lt h3)
            simp only [lt_self_iff_false, h4, h5, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases decide (lexKey v c₁ < lexKey v a₁) <;> simp
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_cons, List.filter_nil]
            have h5 : ¬ (lexKey v b₁ < lexKey v d₁) := not_lt.mpr (le_trans (not_lt.mp h3) hab.1)
            simp only [lt_self_iff_false, h5, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases decide (lexKey v c₁ < lexKey v d₁) <;> simp
      · rw [← (h4p.filter _).length_eq]
        by_cases h1 : lexKey v a₁ < lexKey v c₁
        · simp only [h1, decide_true, ↓reduceIte, DecisionTree.map_eval, DecisionTree.cmpLex_eval]
          by_cases h2 : lexKey v b₁ < lexKey v c₁
          · simp only [h2, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
            simp only [hab.1, le_refl, decide_true, ↓reduceIte]
            cases decide (lexKey v c₁ ≤ lexKey v b₁) <;>
              cases decide (lexKey v d₁ ≤ lexKey v b₁) <;> simp
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_cons, List.filter_nil]
            simp only [le_of_lt h1, le_refl, decide_true, ↓reduceIte]
            cases decide (lexKey v b₁ ≤ lexKey v c₁) <;>
              cases decide (lexKey v d₁ ≤ lexKey v c₁) <;> simp
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte,
            DecisionTree.map_eval, DecisionTree.cmpLex_eval]
          by_cases h3 : lexKey v a₁ < lexKey v d₁
          · simp only [h3, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
            simp only [not_lt.mp h1, le_refl, decide_true, ↓reduceIte]
            cases decide (lexKey v b₁ ≤ lexKey v a₁) <;>
              cases decide (lexKey v d₁ ≤ lexKey v a₁) <;> simp
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_cons, List.filter_nil]
            simp only [hcd.1, le_refl, decide_true, ↓reduceIte]
            cases decide (lexKey v a₁ ≤ lexKey v d₁) <;>
              cases decide (lexKey v b₁ ≤ lexKey v d₁) <;> simp
  | [a, b, c, d, e] =>
      simp only [median5Tree, DecisionTree.map_eval, List.length_cons, List.length_nil]
      have hs := median5PartTree_spec v a b c d e
      set p := (median5PartTree a b c d e).eval v
      have hp : Part5.toList ⟨lexKey v p.lo₁, lexKey v p.lo₂, lexKey v p.med,
          lexKey v p.hi₁, lexKey v p.hi₂⟩ ~ [a, b, c, d, e].map (lexKey v) := by
        simpa [Part5.toList] using hs.1.map (lexKey v)
      exact part5_med_eq_sorted hp hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hle

/-- Compiled decision tree extracting the list of group medians from `(gs, rem)`. -/
def groupMediansTree {n : ℕ} (gs : List (Part5 (Fin n))) :
    List (Fin n) → DecisionTree n (List (Fin n))
  | [] => .leaf (gs.map Part5.med)
  | r :: rs =>
      (median5Tree (r :: rs) (List.cons_ne_nil r rs)).map fun m => m :: gs.map Part5.med

/-- Depth bound for `groupMediansTree`: at most `(6 * rem.length) / 5`. -/
theorem groupMediansTree_depth_le {n : ℕ} (gs : List (Part5 (Fin n))) (rem : List (Fin n)) :
    (groupMediansTree gs rem).depth ≤ (6 * rem.length) / 5 := by
  cases rem with
  | nil => simp [groupMediansTree, DecisionTree.depth]
  | cons r rs =>
      have hr := (median5Tree_depth_le (r :: rs) (List.cons_ne_nil r rs)).2
      simp only [groupMediansTree, DecisionTree.map_depth]; omega

/-- Fuel-indexed compiled BFPRT comparison decision tree `bfprtTreeFuel` on an arbitrary index
list `idxs : List (Fin n)` with `k < idxs.length`.
Note: in each recursive branch, the decision tree tests statically whether the partitioned bucket
length obeys the BFPRT elimination bound (which holds on every reachable execution of a `Nodup`
input) so that the worst-case tree depth is uniformly bounded by `bfprtIndBound idxs.length`
even syntactically across all branches! -/
def bfprtTreeFuel {n : ℕ} :
    ℕ → (idxs : List (Fin n)) → (k : ℕ) → k < idxs.length → CompTree n
  | 0, idxs, k, hk =>
      (sort5Tree idxs).map fun l => l.getD k (idxs[k]'hk)
  | fuel + 1, idxs, k, hk =>
      if h5 : idxs.length ≤ 5 then
        (sort5Tree idxs).map fun l => l.getD k (idxs[k]'hk)
      else
        (split5GroupsTree idxs).bind fun (gs, rem) =>
          if hsplit : rem.length < 5 ∧ 5 * gs.length + rem.length = idxs.length then
            (groupMediansTree gs rem).bind fun meds =>
              if hmlen : meds.length = (idxs.length + 4) / 5 then
                let mid := (meds.length - 1) / 2
                have hmid : mid < meds.length := by omega
                (bfprtTreeFuel fuel meds mid hmid).bind fun pivot =>
                (partitionFullGroupsTree pivot gs).bind fun (l1, e1, g1) =>
                (partition3Tree pivot rem).bind fun (l2, e2, g2) =>
                  let L := l1 ++ l2
                  let E := e1 ++ e2
                  let G := g1 ++ g2
                  let maxRec := min (idxs.length - 1) (idxs.length - 3 * ((meds.length - 1) / 2))
                  if hL : k < L.length ∧ L.length ≤ maxRec then
                    bfprtTreeFuel fuel L k hL.1
                  else if hLE : k < L.length + E.length then
                    .leaf pivot
                  else if hG : k - L.length - E.length < G.length ∧ G.length ≤ maxRec then
                    bfprtTreeFuel fuel G (k - L.length - E.length) hG.1
                  else
                    .leaf pivot
              else
                .leaf (idxs[k]'hk)
          else
            .leaf (idxs[k]'hk)

/-- Uniform worst-case comparison depth bound for `bfprtTreeFuel`:
`(bfprtTreeFuel fuel idxs k hk).depth ≤ bfprtIndBound idxs.length`. -/
theorem bfprtTreeFuel_depth_le {n : ℕ} :
    ∀ (fuel : ℕ) (idxs : List (Fin n)) (k : ℕ) (hk : k < idxs.length),
      (bfprtTreeFuel fuel idxs k hk).depth ≤ bfprtIndBound idxs.length
  | 0, idxs, k, hk => by
      simp only [bfprtTreeFuel, DecisionTree.map_depth]
      have h1 := (sort5Tree_depth_le idxs).2
      have h2 := (sort5Tree_depth_le idxs).1
      unfold bfprtIndBound
      split_ifs <;> omega
  | fuel + 1, idxs, k, hk => by
      by_cases h5 : idxs.length ≤ 5
      · simp only [bfprtTreeFuel, h5, ↓reduceDIte, DecisionTree.map_depth]
        have h := (sort5Tree_depth_le idxs).2
        unfold bfprtIndBound; simp [h5]; exact h
      · simp only [bfprtTreeFuel, h5, ↓reduceDIte]
        have hsp := (split5GroupsTree_spec idxs).1
        refine le_trans (DecisionTree.bind_depth_le (split5GroupsTree idxs) _
          (bfprtIndBound idxs.length - 6 * (idxs.length / 5)) fun ⟨gs, rem⟩ => ?_) ?_
        · dsimp only
          split_ifs with hsplit
          · have hgs_eq : gs.length = idxs.length / 5 := by omega
            have hrem_eq : rem.length = idxs.length % 5 := by omega
            have hgm_depth : (groupMediansTree gs rem).depth ≤ (6 * rem.length) / 5 :=
              groupMediansTree_depth_le gs rem
            have hbound_rem :
                6 * (idxs.length / 5) + (6 * rem.length) / 5 ≤ bfprtIndBound idxs.length := by
              unfold bfprtIndBound; simp [h5]; omega
            refine le_trans (DecisionTree.bind_depth_le (groupMediansTree gs rem) _
              (bfprtIndBound idxs.length - 6 * (idxs.length / 5) - (6 * rem.length) / 5)
              fun meds => ?_) (by omega)
            split_ifs with hmlen
            · set mid := (meds.length - 1) / 2
              have hmid : mid < meds.length := by omega
              have ihPiv := bfprtTreeFuel_depth_le fuel meds mid hmid
              set maxRec := min (idxs.length - 1) (idxs.length - 3 * ((meds.length - 1) / 2))
              have hmr1 : maxRec ≤ idxs.length - 1 := Nat.min_le_left _ _
              have hmr2 : maxRec ≤ idxs.length - 3 * ((meds.length - 1) / 2) := Nat.min_le_right _ _
              have hstep := bfprtIndBound_recurrence_step (n := idxs.length) (g := meds.length)
                (m_lin := 6 * (idxs.length / 5) + (6 * rem.length) / 5 +
                  3 * gs.length + rem.length)
                (k_eq := 0) (s := (meds.length - 1) / 2) (sub := maxRec)
                (by omega) hmlen (by omega) (Nat.zero_le _) le_rfl (by omega) (by omega)
              refine le_trans (DecisionTree.bind_depth_le (bfprtTreeFuel fuel meds mid hmid) _
                (3 * gs.length + (rem.length + bfprtIndBound maxRec)) fun pivot => ?_) (by omega)
              refine le_trans (DecisionTree.bind_depth_le (partitionFullGroupsTree pivot gs) _
                (rem.length + bfprtIndBound maxRec) fun ⟨l1, e1, g1⟩ => ?_)
                (Nat.add_le_add_right (partitionFullGroupsTree_depth_le pivot gs) _)
              refine le_trans (DecisionTree.bind_depth_le (partition3Tree pivot rem) _
                (bfprtIndBound maxRec) fun ⟨l2, e2, g2⟩ => ?_)
                (Nat.add_le_add_right (partition3Tree_depth_le pivot rem) _)
              dsimp only
              split_ifs with hL hLE hG
              · exact le_trans (bfprtTreeFuel_depth_le fuel (l1 ++ l2) k hL.1)
                  (bfprtIndBound_mono hL.2)
              · simp [DecisionTree.depth]
              · exact le_trans
                  (bfprtTreeFuel_depth_le fuel (g1 ++ g2) (k - (l1 ++ l2).length - (e1 ++ e2).length)
                    hG.1) (bfprtIndBound_mono hG.2)
              · simp [DecisionTree.depth]
            · simp [DecisionTree.depth]
          · simp [DecisionTree.depth]
        · have hge : 6 * (idxs.length / 5) ≤ bfprtIndBound idxs.length := by
            unfold bfprtIndBound; simp [h5]; omega
          omega

/-- Functional correctness of `bfprtTreeFuel` under `lexKey v` on every `Nodup` index list
`idxs` whenever `idxs.length ≤ fuel`. -/
theorem bfprtTreeFuel_eval {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    ∀ (fuel : ℕ) (idxs : List (Fin n)) (k : ℕ) (hk : k < idxs.length),
      idxs.Nodup → idxs.length ≤ fuel →
      lexKey v ((bfprtTreeFuel fuel idxs k hk).eval v) =
        (sortedList (idxs.map (lexKey v)))[k]'(by simp [hk])
  | 0, idxs, k, hk, _, hle => by omega
  | fuel + 1, idxs, k, hk, hnd, hle => by
      by_cases h5 : idxs.length ≤ 5
      · simp only [bfprtTreeFuel, h5, ↓reduceDIte, DecisionTree.map_eval]
        have hs := sort5Tree_spec v idxs h5
        set l := (sort5Tree idxs).eval v
        have hlen : l.length = idxs.length := hs.1.length_eq
        have hget : l.getD k (idxs[k]'hk) = l[k]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [hget]
        have hsort : l.map (lexKey v) = sortedList (idxs.map (lexKey v)) :=
          eq_sortedList_of_perm_pairwise (hs.1.map (lexKey v)) (List.pairwise_map.mpr hs.2)
        simp only [← hsort, List.getElem_map]
      · simp only [bfprtTreeFuel, h5, ↓reduceDIte, DecisionTree.bind_eval]
        have hsp_leaf := (split5GroupsTree_spec idxs).2 _ (DecisionTree.eval_mem_leaves v _)
        have hsp_val := split5GroupsTree_eval_valid v idxs
        set sp := (split5GroupsTree idxs).eval v
        set gs := sp.1
        set rem := sp.2
        have hsplit : rem.length < 5 ∧ 5 * gs.length + rem.length = idxs.length :=
          ⟨hsp_leaf.1, hsp_leaf.2.1⟩
        simp only [hsplit, and_self, ↓reduceDIte]
        have hflat_perm : gs.flatMap Part5.toList ++ rem ~ idxs := hsp_leaf.2.2
        have hflat_nd : (gs.flatMap Part5.toList ++ rem).Nodup := hflat_perm.nodup_iff.mpr hnd
        -- Evaluate groupMediansTree and prove meds.Nodup and meds.length = (idxs.length + 4) / 5
        set meds := (groupMediansTree gs rem).eval v
        have hgs_med_nd : (gs.map Part5.med).Nodup := by
          have hsub : List.Sublist (gs.map Part5.med) (gs.flatMap Part5.toList) := by
            clear * -
            induction gs with
            | nil => simp
            | cons g gs ih =>
                simp only [List.map_cons, List.flatMap_cons, Part5.toList]
                exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _
                  (List.Sublist.cons _ (List.Sublist.cons _ ih))))
          exact (List.nodup_append.mp hflat_nd).1.sublist hsub
        have hmeds_props : meds.length = (idxs.length + 4) / 5 ∧ meds.Nodup ∧
            (∀ m ∈ meds, m ∈ idxs) := by
          have haux : ∀ (rem' : List (Fin n)),
              rem'.length < 5 → 5 * gs.length + rem'.length = idxs.length →
              gs.flatMap Part5.toList ++ rem' ~ idxs →
              (gs.flatMap Part5.toList ++ rem').Nodup →
              ((groupMediansTree gs rem').eval v).length = (idxs.length + 4) / 5 ∧
              ((groupMediansTree gs rem').eval v).Nodup ∧
              (∀ m ∈ (groupMediansTree gs rem').eval v, m ∈ idxs) := by
            intro rem' hlt' hlen' hperm' hnd'
            cases rem' with
            | nil =>
                simp only [groupMediansTree, DecisionTree.eval, List.length_map,
                  List.length_nil] at hlen' ⊢
                refine ⟨by omega, hgs_med_nd, fun m hm => ?_⟩
                rw [List.mem_map] at hm
                rcases hm with ⟨g, hg, rfl⟩
                exact hperm'.subset (List.mem_append_left []
                  (List.mem_flatMap.mpr ⟨g, hg, by simp [Part5.toList]⟩))
            | cons r rs =>
                simp only [groupMediansTree, DecisionTree.map_eval, List.length_cons,
                  List.length_map] at hlt' hlen' ⊢
                have hm_mem_rem :
                    (median5Tree (r :: rs) (List.cons_ne_nil r rs)).eval v ∈ r :: rs :=
                  median5Tree_leaves_mem (r :: rs) (List.cons_ne_nil r rs) _
                    (DecisionTree.eval_mem_leaves v _)
                have hdisj := (List.nodup_append.mp hnd').2.2
                have hm_not_gs :
                    (median5Tree (r :: rs) (List.cons_ne_nil r rs)).eval v ∉
                      gs.map Part5.med := by
                  intro hmem
                  rw [List.mem_map] at hmem
                  rcases hmem with ⟨g, hg, heq⟩
                  have hin1 : (median5Tree (r :: rs) (List.cons_ne_nil r rs)).eval v ∈
                      gs.flatMap Part5.toList :=
                    List.mem_flatMap.mpr ⟨g, hg, by rw [← heq]; simp [Part5.toList]⟩
                  exact hdisj _ hin1 _ hm_mem_rem rfl
                refine ⟨by omega, List.nodup_cons.mpr ⟨hm_not_gs, hgs_med_nd⟩, fun m hm => ?_⟩
                simp only [List.mem_cons, List.mem_map] at hm
                rcases hm with rfl | ⟨g, hg, rfl⟩
                · exact hperm'.subset (List.mem_append_right _ hm_mem_rem)
                · exact hperm'.subset (List.mem_append_left (r :: rs)
                    (List.mem_flatMap.mpr ⟨g, hg, by simp [Part5.toList]⟩))
          exact haux rem hsplit.1 hsplit.2 hflat_perm hflat_nd
        have hmlen : meds.length = (idxs.length + 4) / 5 := hmeds_props.1
        have hmlen' : ((groupMediansTree gs rem).eval v).length = (idxs.length + 4) / 5 := hmlen
        simp only [DecisionTree.bind_eval]
        rw [dite_eq_left_of_eq_true (eq_true hmlen')]
        simp only [DecisionTree.bind_eval]
        set mid := (meds.length - 1) / 2
        have hmid : mid < meds.length := by omega
        have ihPiv := bfprtTreeFuel_eval v fuel meds mid hmid hmeds_props.2.1 (by omega)
        set pivot := (bfprtTreeFuel fuel meds mid hmid).eval v
        have hfg := partitionFullGroupsTree_eval v pivot gs (List.nodup_append.mp hflat_nd).1 hsp_val
        have hr3 := partition3Tree_eval v pivot rem
        set pfg := (partitionFullGroupsTree pivot gs).eval v
        set pr3 := (partition3Tree pivot rem).eval v
        set L := pfg.1 ++ pr3.1
        set E := pfg.2.1 ++ pr3.2.1
        set G := pfg.2.2 ++ pr3.2.2
        have hL_perm : L ~ idxs.filter (fun x => decide (lexKey v x < lexKey v pivot)) := by
          have h1 := hfg.1.append (show pr3.1 ~ rem.filter (fun x =>
            decide (lexKey v x < lexKey v pivot)) by rw [show pr3 = _ from hr3])
          rw [← List.filter_append] at h1
          exact h1.trans (hflat_perm.filter _)
        have hE_perm : E ~ idxs.filter (fun x => decide (x = pivot)) := by
          have h1 := hfg.2.1.append (show pr3.2.1 ~ rem.filter (fun x =>
            decide (x = pivot)) by rw [show pr3 = _ from hr3])
          rw [← List.filter_append] at h1
          exact h1.trans (hflat_perm.filter _)
        have hG_perm : G ~ idxs.filter (fun x => decide (lexKey v pivot < lexKey v x)) := by
          have h1 := hfg.2.2.append (show pr3.2.2 ~ rem.filter (fun x =>
            decide (lexKey v pivot < lexKey v x)) by rw [show pr3 = _ from hr3])
          rw [← List.filter_append] at h1
          exact h1.trans (hflat_perm.filter _)
        -- Map L, E, G through lexKey v to match sortedList_eq_partition_append
        have hE_key : E.map (lexKey v) ~
            (idxs.map (lexKey v)).filter (fun y => decide (y = lexKey v pivot)) := by
          have h1 := hE_perm.map (lexKey v)
          rw [List.filter_map]
          have hfeq : (fun y => decide (y = lexKey v pivot)) ∘ lexKey v =
              (fun x => decide (x = pivot)) := by
            funext x
            simp only [Function.comp]
            by_cases h : x = pivot
            · simp [h]
            · have : lexKey v x ≠ lexKey v pivot := fun heq => h (lexKey_injective v heq)
              simp [h, this]
          rw [hfeq]; exact h1
        have hL_key : L.map (lexKey v) ~
            (idxs.map (lexKey v)).filter (fun y => decide (y < lexKey v pivot)) := by
          rw [List.filter_map]; exact hL_perm.map (lexKey v)
        have hG_key : G.map (lexKey v) ~
            (idxs.map (lexKey v)).filter (fun y => decide (lexKey v pivot < y)) := by
          rw [List.filter_map]; exact hG_perm.map (lexKey v)
        have hsort_split : sortedList (idxs.map (lexKey v)) =
            sortedList (L.map (lexKey v)) ++ sortedList (E.map (lexKey v)) ++
            sortedList (G.map (lexKey v)) :=
          sortedList_eq_partition_append (lexKey v pivot) hL_key hE_key hG_key
        -- Prove L.length ≤ maxRec and G.length ≤ maxRec!
        set maxRec := min (idxs.length - 1) (idxs.length - 3 * ((meds.length - 1) / 2))
        have hmed_key_ne : meds.map (lexKey v) ≠ [] :=
          List.ne_nil_of_length_pos (by simp only [List.length_map]; omega)
        have hmc := median_le_ge_counts (meds.map (lexKey v)) hmed_key_ne
        dsimp only at hmc
        simp only [List.length_map] at hmc
        rw [← ihPiv] at hmc
        have hgs_disc :
            3 * (gs.filter (fun g => decide (lexKey v pivot ≤ lexKey v g.med))).length ≤
              ((idxs.map (lexKey v)).filter (fun y => decide (lexKey v pivot ≤ y))).length ∧
            3 * (gs.filter (fun g => decide (lexKey v g.med ≤ lexKey v pivot))).length ≤
              ((idxs.map (lexKey v)).filter (fun y => decide (y ≤ lexKey v pivot))).length := by
          let toK : Part5 (Fin n) → Part5 (α ×ₗ Fin n) := fun g =>
            ⟨lexKey v g.lo₁, lexKey v g.lo₂, lexKey v g.med, lexKey v g.hi₁, lexKey v g.hi₂⟩
          let gsK : List (Part5 (α ×ₗ Fin n)) := gs.map toK
          have hvalK : AllPart5Valid gsK := by
            intro gK hgK
            rw [List.mem_map] at hgK
            rcases hgK with ⟨g, hg, rfl⟩
            exact hsp_val g hg
          have hdK := fullGroups_discard_count (lexKey v pivot) gsK hvalK
          have hflatK : gsK.flatMap Part5.toList = (gs.flatMap Part5.toList).map (lexKey v) := by
            have haux : ∀ l : List (Part5 (Fin n)),
                (l.map toK).flatMap Part5.toList = (l.flatMap Part5.toList).map (lexKey v) := by
              intro l
              induction l with
              | nil => rfl
              | cons g l ih => simp [toK, Part5.toList, ih]
            exact haux gs
          have hgeK : (gsK.filter (fun g => decide (lexKey v pivot ≤ g.med))).length =
              (gs.filter (fun g => decide (lexKey v pivot ≤ lexKey v g.med))).length := by
            simp only [gsK, toK, List.filter_map, List.length_map]; rfl
          have hleK : (gsK.filter (fun g => decide (g.med ≤ lexKey v pivot))).length =
              (gs.filter (fun g => decide (lexKey v g.med ≤ lexKey v pivot))).length := by
            simp only [gsK, toK, List.filter_map, List.length_map]; rfl
          rw [hflatK, hgeK, hleK] at hdK
          have hpK := hflat_perm.map (lexKey v)
          rw [List.map_append] at hpK
          constructor
          · rw [← (hpK.filter _).length_eq, List.filter_append, List.length_append]
            exact le_trans hdK.1 (Nat.le_add_right _ _)
          · rw [← (hpK.filter _).length_eq, List.filter_append, List.length_append]
            exact le_trans hdK.2 (Nat.le_add_right _ _)
        have hmeds_gs_rel :
            ((meds.map (lexKey v)).filter (fun y => decide (lexKey v pivot ≤ y))).length ≤
              (gs.filter (fun g => decide (lexKey v pivot ≤ lexKey v g.med))).length + 1 ∧
            ((meds.map (lexKey v)).filter (fun y => decide (y ≤ lexKey v pivot))).length ≤
              (gs.filter (fun g => decide (lexKey v g.med ≤ lexKey v pivot))).length + 1 := by
          have hmap_f : ∀ (P : α ×ₗ Fin n → Bool),
              (((gs.map Part5.med).map (lexKey v)).filter P).length =
                (gs.filter (fun g => P (lexKey v g.med))).length := by
            intro P; rw [List.map_map, List.filter_map, List.length_map]; rfl
          have haux : ∀ (rem' : List (Fin n)),
              ((((groupMediansTree gs rem').eval v).map (lexKey v)).filter
                  (fun y => decide (lexKey v pivot ≤ y))).length ≤
                (gs.filter (fun g => decide (lexKey v pivot ≤ lexKey v g.med))).length + 1 ∧
              ((((groupMediansTree gs rem').eval v).map (lexKey v)).filter
                  (fun y => decide (y ≤ lexKey v pivot))).length ≤
                (gs.filter (fun g => decide (lexKey v g.med ≤ lexKey v pivot))).length + 1 := by
            intro rem'
            cases rem' with
            | nil =>
                simp only [groupMediansTree, DecisionTree.eval, hmap_f]
                exact ⟨Nat.le_succ _, Nat.le_succ _⟩
            | cons r rs =>
                simp only [groupMediansTree, DecisionTree.map_eval, List.map_cons, List.filter_cons]
                constructor
                · by_cases h : lexKey v pivot ≤
                      lexKey v ((median5Tree (r :: rs) (List.cons_ne_nil r rs)).eval v)
                  · simp only [h, decide_true, ↓reduceIte, List.length_cons, hmap_f]; exact le_rfl
                  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hmap_f]
                    exact Nat.le_succ _
                · by_cases h : lexKey v ((median5Tree (r :: rs) (List.cons_ne_nil r rs)).eval v) ≤
                      lexKey v pivot
                  · simp only [h, decide_true, ↓reduceIte, List.length_cons, hmap_f]; exact le_rfl
                  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hmap_f]
                    exact Nat.le_succ _
          exact haux rem
        have hpiv_mem_meds : pivot ∈ meds := by
          have : lexKey v pivot ∈ sortedList (meds.map (lexKey v)) := by
            rw [ihPiv]; exact List.getElem_mem _
          have h1 : lexKey v pivot ∈ meds.map (lexKey v) := (sortedList_perm _).subset this
          rw [List.mem_map] at h1
          rcases h1 with ⟨m, hm, hmeq⟩
          exact lexKey_injective v hmeq ▸ hm
        have hpiv_mem_idxs : pivot ∈ idxs := hmeds_props.2.2 pivot hpiv_mem_meds
        have hE_pos : 1 ≤ E.length := by
          rw [hE_perm.length_eq]
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hpiv_mem_idxs, by simp⟩)
        have htri := filter_trichotomy_length (lexKey v pivot) (idxs.map (lexKey v))
        have hcomp := filter_lt_add_ge (lexKey v pivot) (idxs.map (lexKey v))
        have hL_len : L.length =
            ((idxs.map (lexKey v)).filter (fun y => decide (y < lexKey v pivot))).length := by
          simpa [List.length_map] using hL_key.length_eq
        have hE_len : E.length =
            ((idxs.map (lexKey v)).filter (fun y => decide (y = lexKey v pivot))).length := by
          simpa [List.length_map] using hE_key.length_eq
        have hG_len : G.length =
            ((idxs.map (lexKey v)).filter (fun y => decide (lexKey v pivot < y))).length := by
          simpa [List.length_map] using hG_key.length_eq
        simp only [List.length_map] at htri hcomp
        have hL_le_max : L.length ≤ maxRec := by omega
        have hG_le_max : G.length ≤ maxRec := by omega
        have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr (hnd.filter _)
        have hG_nd : G.Nodup := hG_perm.nodup_iff.mpr (hnd.filter _)
        split_ifs with hL hLE hG
        · change k < L.length ∧ L.length ≤ maxRec at hL
          rw [bfprtTreeFuel_eval v fuel L k hL.1 hL_nd (by omega)]
          have hkL' : k < (sortedList (L.map (lexKey v))).length := by
            simp only [sortedList_length, List.length_map]; exact hL.1
          have hsort_assoc : sortedList (idxs.map (lexKey v)) =
              sortedList (L.map (lexKey v)) ++
                (sortedList (E.map (lexKey v)) ++ sortedList (G.map (lexKey v))) := by
            rw [hsort_split, List.append_assoc]
          have hget : (sortedList (idxs.map (lexKey v)))[k]'(by simp [hk]) =
              (sortedList (L.map (lexKey v)) ++
                (sortedList (E.map (lexKey v)) ++ sortedList (G.map (lexKey v))))[k]'(by
                rw [← hsort_assoc]; simp [hk]) := by
            congr 1
          rw [hget, List.getElem_append_left hkL']
        · change ¬ (k < L.length ∧ L.length ≤ maxRec) at hL
          change k < L.length + E.length at hLE
          simp only [DecisionTree.eval]
          have hget : (sortedList (idxs.map (lexKey v)))[k]'(by simp [hk]) =
              (sortedList (L.map (lexKey v)) ++ sortedList (E.map (lexKey v)) ++
                sortedList (G.map (lexKey v)))[k]'(by rw [← hsort_split]; simp [hk]) := by
            congr 1
          rw [hget]
          have hgeL : (sortedList (L.map (lexKey v))).length ≤ k := by simp; omega
          have hltLE : k < (sortedList (L.map (lexKey v)) ++
              sortedList (E.map (lexKey v))).length := by
            simp [List.length_append]; omega
          rw [List.getElem_append_left hltLE, List.getElem_append_right hgeL]
          have hmemE : (sortedList (E.map (lexKey v)))[k -
              (sortedList (L.map (lexKey v))).length]'(by simp; omega) ∈
              (idxs.map (lexKey v)).filter (fun y => decide (y = lexKey v pivot)) :=
            hE_key.subset ((sortedList_perm _).subset (List.getElem_mem _))
          exact (of_decide_eq_true (List.mem_filter.mp hmemE).2).symm
        · change ¬ (k < L.length ∧ L.length ≤ maxRec) at hL
          change ¬ (k < L.length + E.length) at hLE
          change k - L.length - E.length < G.length ∧ G.length ≤ maxRec at hG
          rw [bfprtTreeFuel_eval v fuel G (k - L.length - E.length) hG.1 hG_nd (by omega)]
          have hget : (sortedList (idxs.map (lexKey v)))[k]'(by simp [hk]) =
              (sortedList (L.map (lexKey v)) ++ sortedList (E.map (lexKey v)) ++
                sortedList (G.map (lexKey v)))[k]'(by rw [← hsort_split]; simp [hk]) := by
            congr 1
          rw [hget]
          have hgeLE : (sortedList (L.map (lexKey v)) ++
              sortedList (E.map (lexKey v))).length ≤ k := by
            simp [List.length_append]; omega
          rw [List.getElem_append_right hgeLE]
          congr 1
          simp [List.length_append]; omega
        · change ¬ (k < L.length ∧ L.length ≤ maxRec) at hL
          change ¬ (k < L.length + E.length) at hLE
          change ¬ (k - L.length - E.length < G.length ∧ G.length ≤ maxRec) at hG
          exfalso
          omega

/-- Explicit compiled BFPRT comparison decision tree selecting the `k`-th order statistic
among `n` elements (`k < n`). -/
def bfprtTree (n k : ℕ) (hk : k < n) : CompTree n :=
  bfprtTreeFuel n (List.finRange n) k (by simpa using hk)

/-- `bfprtTree n k hk` has worst-case comparison depth at most `22 * n`. -/
theorem bfprtTree_depth_le (n k : ℕ) (hk : k < n) :
    (bfprtTree n k hk).depth ≤ 22 * n := by
  have h : (bfprtTree n k hk).depth ≤ bfprtIndBound (List.finRange n).length :=
    bfprtTreeFuel_depth_le n (List.finRange n) k (by simpa using hk)
  have h' : (bfprtTree n k hk).depth ≤ bfprtIndBound n := by
    simpa [List.length_finRange] using h
  exact le_trans h' (bfprtIndBound_le n)

/-- **Compiled Decision-Tree Correctness (`bfprtTree_selectsKth`):**
For every `n ≥ 1` and `k < n`, `bfprtTree n k hk` selects the exact `k`-th order statistic
over EVERY `[LinearOrder α]` and EVERY vector `v : Fin n → α` (including vectors with duplicates). -/
theorem bfprtTree_selectsKth (n k : ℕ) (hk : k < n) :
    SelectsKth (bfprtTree n k hk) k hk := by
  intro α _ v
  have hev := bfprtTreeFuel_eval v n (List.finRange n) k (by simpa using hk)
    (List.nodup_finRange n) (by simp)
  have hmap := map_sortedList_lexKey v
  have hk' : k < (sortedList ((List.finRange n).map (lexKey v))).length := by simp [hk]
  have hval : v ((bfprtTree n k hk).eval v) =
      (ofLex (lexKey v ((bfprtTree n k hk).eval v))).1 := rfl
  rw [hval, bfprtTree, hev]
  have hget : ((sortedList ((List.finRange n).map (lexKey v))).map (fun p => (ofLex p).1))[k]'(by
      simp [hk]) =
      (ofLex ((sortedList ((List.finRange n).map (lexKey v)))[k]'hk')).1 := by
    rw [List.getElem_map]
  rw [← hget]
  congr 1

/-! ### Section 5: General Odd Group-Size Threshold (`r = 3` vs. `r ≥ 5`) -/

/-- Exact contraction criterion for odd group size `r = 2m + 1` in the BFPRT recurrence:
with `⌈n / r⌉` group medians and discard fraction `(m + 1) / (2r)` on each side, the two
recursive subproblem fractions sum to `1 / r + (3r - 1) / (4r) = (3r + 3) / (4r)`, which is
strictly less than `1` if and only if `r ≥ 5` (equivalently `m ≥ 2`).
In particular, `r = 3` (`m = 1`) yields `(3*3 + 3) / 12 = 1` (no linear contraction), while
`r = 5` (`m = 2`) is the smallest odd group size yielding strict contraction `18 / 20 = 9 / 10 < 1`. -/
theorem bfprt_odd_group_threshold (m : ℕ) :
    let r := 2 * m + 1
    (4 + (3 * r - 1) < 4 * r) ↔ 2 ≤ m := by
  dsimp only
  omega

/-- Abstract linear-recurrence contraction lemma: if `T(n) ≤ c * n + T(a) + T(b)` with
`a + b ≤ (9 * n) / 10` (for `n ≥ n₀`), then `T` is bounded by a linear function `C * n`
for `C = max (10 * c) M₀`. -/
theorem bfprt_abstract_linear_contraction (T : ℕ → ℕ) (c n₀ M₀ : ℕ)
    (hbase : ∀ n < n₀, T n ≤ M₀ * n)
    (hstep : ∀ n ≥ n₀, ∃ a b : ℕ, a < n ∧ b < n ∧ 10 * (a + b) ≤ 9 * n ∧
      T n ≤ c * n + T a + T b) :
    ∀ n : ℕ, T n ≤ max (10 * c) M₀ * n := by
  set C := max (10 * c) M₀
  have hCc : 10 * c ≤ C := le_max_left _ _
  have hCM : M₀ ≤ C := le_max_right _ _
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hlt : n < n₀
      · exact le_trans (hbase n hlt) (Nat.mul_le_mul_right n hCM)
      · rcases hstep n (not_lt.mp hlt) with ⟨a, b, ha, hb, hab, hT⟩
        have iha := ih a ha
        have ihb := ih b hb
        have hsum : 10 * (c * n + C * a + C * b) ≤ 10 * (C * n) := by
          calc 10 * (c * n + C * a + C * b)
              = (10 * c) * n + C * (10 * (a + b)) := by ring
            _ ≤ C * n + C * (9 * n) :=
                Nat.add_le_add (Nat.mul_le_mul_right n hCc) (Nat.mul_le_mul_left C hab)
            _ = 10 * (C * n) := by ring
        have h1 : T n ≤ c * n + C * a + C * b := by omega
        omega

end PNP.BFPRT73MedianOfMediansCore
