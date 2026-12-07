/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT79FundamentalCycleSepCore
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

/-!
# The Lipton–Tarjan Planar Separator Theorem

Main theorem suite for Richard J. Lipton and Robert Endre Tarjan, *A Separator Theorem for Planar
Graphs* (*SIAM J. Appl. Math.* **36**(2):177–189, April 1979, `doi:10.1137/0136016`), and its
algorithmic, structural, and sharpness consequences:

1. **Planar Triangulation Separator (`Section 1`):** `lt79_triangulation_separator` proves the
   sharp `2 √2 · √n` (`|C ∩ S|² ≤ 8 |S|`) separation theorem for any weighted planar triangulation
   and arbitrary vertex subset `S`, combining BFS level cutting with the fundamental-cycle
   separator on the middle strip.
2. **Flagship Theorems 1 & 2 (`Section 2`):** `IsPlanarGraph` (injective subgraph of a
   combinatorial triangulation, closed under subgraphs and induced subgraphs),
   `lt79_weighted_planar_separator` (and real form `lt79_weighted_planar_separator_real`), and
   `lt79_unweighted_planar_separator` (`3|A| ≤ 2n`, `3|B| ≤ 2n`, `|C|² ≤ 8n`).
3. **Recursive Separator Trees (`Section 3`):** `SepTree`, `exists_planar_sepTree`, and the
   geometric-series rank bound `balanced_branchRank_le_sqrt` (`branchRank ≤ 24 √n`,
   `branchRank² ≤ 576 n`).
4. **Subexponential `2^{O(√n)}` Exact Independent Set & `3`-Coloring (`Section 4`):**
   `solveIS`/`solveIS_spec`/`planarIS_subexp_time` and
   `solve3Color`/`solve3Color_iff`/`planar3Color_subexp_time`.
5. **`O(√n)` Pathwidth & Planar DAG Black-Pebbling Upper Bound (`Section 5`):**
   `IsPathDecomp`/`planar_pathwidth_sqrt_n` (`width ≤ 24 √n`) and
   `ValidPebble`/`sepTree_pebble_vertex`/`planar_pebbling_sqrt_n` (`O(√n)` pebbles for every
   bounded-indegree planar DAG, Lipton–Tarjan 1980 Theorem 1).
6. **Sharpness & Expander Contrast (`Section 6`):** `grid_separator_omega_sqrt_n`
   (`k ≤ 3 |C|` on the `k × k` grid), `complete_graph_separator_lb` (`n ≤ 3 |C|` on `K_n`), and
   `expander_no_sublinear_separator` (`p n ≤ 3 (p + q) |C|` on vertex expanders).
7. **Kernel-Verified Concrete Witnesses (`Section 7`):** Tetrahedron `K_4`, octahedron,
   icosahedron, and `3 × 3` grid separator witness (all verified in the Lean kernel by `decide`).
-/

namespace PNP.LT79

variable {V F D : Type} [Fintype V] [Fintype F] [Fintype D]

/-! ## Section 1: the separator theorem for planar triangulations -/

/-- Two level-defined vertex classes whose levels always differ by at least two form, together
with the remaining vertices, a vertex separation of any graph whose edges change the level by at
most one. -/
theorem isSeparation_of_levels {U : Type} [Fintype U] [DecidableEq U] (adj : U → U → Prop)
    (lvl : U → ℕ) (hadj : ∀ a b, adj a b → lvl b ≤ lvl a + 1 ∧ lvl a ≤ lvl b + 1)
    (pA pB : ℕ → Prop) [DecidablePred pA] [DecidablePred pB]
    (hAB : ∀ i j, pA i → pB j → i + 2 ≤ j ∨ j + 2 ≤ i) :
    IsSeparation adj (Finset.univ.filter (fun v => pA (lvl v)))
      (Finset.univ.filter (fun v => pB (lvl v)))
      (Finset.univ.filter (fun v => ¬ pA (lvl v) ∧ ¬ pB (lvl v))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    have := hAB _ _ hx hx'
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hx'.1 hx
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hx'.2 hx
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h1 := hAB _ _ ha hb
    have h2 := hadj a b hab
    omega

/-- Weight of a union of two exclusive filters. -/
theorem wt_filter_or {U : Type} [Fintype U] [DecidableEq U] (w : U → ℚ) (p q : U → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x → ¬ q x) :
    wt w (Finset.univ.filter (fun x => p x ∨ q x)) =
      wt w (Finset.univ.filter p) + wt w (Finset.univ.filter q) := by
  rw [Finset.filter_or]
  exact wt_union w (Finset.disjoint_filter.mpr (fun x _ hp => h x hp))

/-- A set living on two levels meets `S` in at most the two level sizes of `S`. -/
theorem card_cut_inter_le {U : Type} [DecidableEq U] (lvl : U → ℕ) (S : Finset U) (a b : ℕ)
    (C : Finset U) (hC : ∀ v ∈ C, lvl v = a ∨ lvl v = b) :
    (C ∩ S).card ≤ (S.filter (fun v => lvl v = a)).card + (S.filter (fun v => lvl v = b)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  rw [Finset.mem_inter] at hv
  rcases hC v hv.1 with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv.2, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv.2, h⟩)

/-- A root path of a spanning tree has at most one vertex per level, hence at most `b - a - 1`
vertices on the levels strictly between `a` and `b`. -/
theorem card_anc_strip_le [DecidableEq V] {M : PlanarMap V F D} (T : RootedSpanningTree M)
    (u : V) (a b : ℕ) :
    ((T.anc u).filter (fun v => a < T.depth v ∧ T.depth v < b)).card ≤ b - a - 1 := by
  rw [← Nat.card_Ioo a b]
  refine Finset.card_le_card_of_injOn T.depth ?_
    ((T.depth_injOn_anc u).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  intro x hx
  have := (Finset.mem_filter.mp hx).2
  simp only [Finset.coe_Ioo, Set.mem_Ioo]
  exact this

/-- **Lipton–Tarjan separator theorem for planar triangulations (Theorem 4 of the 1979 paper, with
the sharp constant `2 √2`).** Let `M` be a planar triangulation with nonnegative vertex weights of
total at most `1`, and let `S` be any set of vertices. Then the vertex set splits into `A`, `B`,
`C` with no edge between `A` and `B`, `w(A) ≤ 2/3`, `w(B) ≤ 2/3`, and
`|C ∩ S|² ≤ 8 |S|`, i.e. `|C ∩ S| ≤ 2 √2 · √|S|`. Taking `S` to be all vertices gives
`|C| ≤ 2 √2 · √n`; a general `S` makes the bound hereditary for subgraphs.

Proof. Layer the triangulation by a breadth-first spanning tree, pick the weighted median level
`l₁` and the thin cut levels `l₀ ≤ l₁ < l₂` of `lt79_bfs_level_cut_combined`. Removing the two cut
levels leaves three mutually non-adjacent strips. If the middle strip weighs at most `2/3`, the
strips can be grouped into `A` and `B`. Otherwise run the fundamental-cycle separator with the
weights zeroed outside the middle strip: the breadth-first tree paths meet the strip in at most
two vertices per level, so the part of the cycle inside the strip has at most `2 (l₂ - l₀ - 1)`
vertices. This replaces the vertex contraction used by Lipton and Tarjan. -/
theorem lt79_triangulation_separator [DecidableEq V] [DecidableEq F] [DecidableEq D]
    (M : PlanarTriangulation V F D) (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v ≤ 1)
    (S : Finset V) :
    ∃ A B C : Finset V, IsSeparation M.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
      (C ∩ S).card ^ 2 ≤ 8 * S.card := by
  have hV : 0 < Fintype.card V := lt_of_lt_of_le (by norm_num) M.three_le_card
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hV
  obtain ⟨T, -, hlip⟩ := M.toPlanarMap.exists_bfsTree r
  have hadj : ∀ a b, M.Adj a b → T.depth b ≤ T.depth a + 1 ∧ T.depth a ≤ T.depth b + 1 := by
    rintro a b ⟨d, rfl, rfl⟩
    refine ⟨hlip d, ?_⟩
    have := hlip (M.α d)
    rwa [M.toPlanarMap.tgt_α] at this
  obtain ⟨l₁, hlo, hhi⟩ := exists_weighted_median_level w hw T.depth
  have h0 : (S.filter (fun v => T.depth v = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [T.eq_root_of_depth_eq_zero (Finset.mem_filter.mp ha).2,
      T.eq_root_of_depth_eq_zero (Finset.mem_filter.mp hb).2]
  obtain ⟨l₀, l₂, h01, h12, hcut⟩ := lt79_bfs_level_cut_combined S T.depth h0 l₁
  have hfin : ∀ C : Finset V, (C ∩ S).card ≤ (S.filter (fun v => T.depth v = l₀)).card +
      (S.filter (fun v => T.depth v = l₂)).card + 2 * (l₂ - l₀ - 1) →
      (C ∩ S).card ^ 2 ≤ 8 * S.card := fun C h => le_trans (Nat.pow_le_pow_left h 2) hcut
  have htot : (0 : ℚ) ≤ ∑ v, w v := Finset.sum_nonneg (fun v _ => hw v)
  have hLo : wt w (Finset.univ.filter (fun v => T.depth v < l₀)) ≤ 1 / 2 :=
    le_trans (wt_mono hw (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega))
      (le_trans hlo (by linarith))
  have hHi : wt w (Finset.univ.filter (fun v => l₂ < T.depth v)) ≤ 1 / 2 :=
    le_trans (wt_mono hw (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega))
      (le_trans hhi (by linarith))
  have hLM : wt w (Finset.univ.filter
      (fun v => T.depth v < l₀ ∨ (l₀ < T.depth v ∧ T.depth v < l₂))) =
      wt w (Finset.univ.filter (fun v => T.depth v < l₀)) +
      wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) :=
    wt_filter_or w _ _ (fun x h => by omega)
  have hMH : wt w (Finset.univ.filter
      (fun v => (l₀ < T.depth v ∧ T.depth v < l₂) ∨ l₂ < T.depth v)) =
      wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) +
      wt w (Finset.univ.filter (fun v => l₂ < T.depth v)) :=
    wt_filter_or w _ _ (fun x h => by omega)
  have hLH : wt w (Finset.univ.filter (fun v => T.depth v < l₀ ∨ l₂ < T.depth v)) =
      wt w (Finset.univ.filter (fun v => T.depth v < l₀)) +
      wt w (Finset.univ.filter (fun v => l₂ < T.depth v)) :=
    wt_filter_or w _ _ (fun x h => by omega)
  have hLMH : wt w (Finset.univ.filter (fun v => T.depth v < l₀)) +
      wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) +
      wt w (Finset.univ.filter (fun v => l₂ < T.depth v)) ≤ 1 := by
    have h3 : wt w (Finset.univ.filter (fun v =>
        (T.depth v < l₀ ∨ (l₀ < T.depth v ∧ T.depth v < l₂)) ∨ l₂ < T.depth v)) =
        wt w (Finset.univ.filter (fun v => T.depth v < l₀ ∨ (l₀ < T.depth v ∧ T.depth v < l₂))) +
        wt w (Finset.univ.filter (fun v => l₂ < T.depth v)) :=
      wt_filter_or w _ _ (fun x h => by omega)
    have h4 := wt_mono hw (Finset.subset_univ (Finset.univ.filter (fun v =>
        (T.depth v < l₀ ∨ (l₀ < T.depth v ∧ T.depth v < l₂)) ∨ l₂ < T.depth v)))
    rw [h3, hLM] at h4
    exact le_trans h4 hsum
  have caseA : ∀ (pA pB : ℕ → Prop) [DecidablePred pA] [DecidablePred pB],
      (∀ i j, pA i → pB j → i + 2 ≤ j ∨ j + 2 ≤ i) →
      (∀ i, ¬ pA i → ¬ pB i → i = l₀ ∨ i = l₂) →
      wt w (Finset.univ.filter (fun v => pA (T.depth v))) ≤ 2 / 3 →
      wt w (Finset.univ.filter (fun v => pB (T.depth v))) ≤ 2 / 3 →
      ∃ A B C : Finset V, IsSeparation M.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
        (C ∩ S).card ^ 2 ≤ 8 * S.card := by
    intro pA pB _ _ hAB hC hA hB
    refine ⟨_, _, _, isSeparation_of_levels M.Adj T.depth hadj pA pB hAB, hA, hB, hfin _ ?_⟩
    refine le_trans (card_cut_inter_le T.depth S l₀ l₂ _ ?_) (Nat.le_add_right _ _)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hC _ hv.1 hv.2
  by_cases hmid : wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) ≤ 2 / 3
  · by_cases h1 : wt w (Finset.univ.filter (fun v => T.depth v < l₀)) +
        wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) ≤ 2 / 3
    · exact caseA (fun i => i < l₀ ∨ (l₀ < i ∧ i < l₂)) (fun j => l₂ < j)
        (fun i j hi hj => by omega) (fun i hi hj => by omega) (hLM.le.trans h1)
        (hHi.trans (by norm_num))
    · by_cases h2 : wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) +
          wt w (Finset.univ.filter (fun v => l₂ < T.depth v)) ≤ 2 / 3
      · exact caseA (fun i => i < l₀) (fun j => (l₀ < j ∧ j < l₂) ∨ l₂ < j)
          (fun i j hi hj => by omega) (fun i hi hj => by omega) (hLo.trans (by norm_num))
          (hMH.le.trans h2)
      · exact caseA (fun i => l₀ < i ∧ i < l₂) (fun j => j < l₀ ∨ l₂ < j)
          (fun i j hi hj => by omega) (fun i hi hj => by omega) hmid
          (hLH.le.trans (by linarith))
  · have hmid' : 2 / 3 < wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) :=
      lt_of_not_ge hmid
    have hwt' : ∀ X : Finset V,
        wt (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) X =
        wt w (X.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) := by
      intro X
      simp only [wt]
      rw [Finset.sum_filter]
    have hw'nn : ∀ v, (0 : ℚ) ≤ (if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) := by
      intro v
      split_ifs
      · exact hw v
      · exact le_refl _
    have hsum' : ∑ v, (if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) =
        wt w (Finset.univ.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) := hwt' Finset.univ
    have hsum'1 : ∑ v, (if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) ≤ 1 := by
      rw [hsum']
      exact le_trans (wt_mono hw (Finset.subset_univ _)) hsum
    obtain ⟨u, v, A', B', C', hsep, hA', hB', hC'⟩ := lt79_cycle_separator M T _ hw'nn hsum'1
    have key : ∀ A' B' C' : Finset V, IsSeparation M.Adj A' B' C' →
        wt (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) A' ≤ 2 / 3 →
        wt (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) B' ≤
          wt (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) A' →
        C' ⊆ T.anc u ∪ T.anc v →
        ∃ A B C : Finset V, IsSeparation M.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
          (C ∩ S).card ^ 2 ≤ 8 * S.card := by
      intro A' B' C' hsep hA' hBA hC'
      have hsepNew : IsSeparation M.Adj
          (A'.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂))
          (Finset.univ \ (A'.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂) ∪
            (Finset.univ.filter (fun v => T.depth v = l₀ ∨ T.depth v = l₂) ∪
              C'.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂))))
          (Finset.univ.filter (fun v => T.depth v = l₀ ∨ T.depth v = l₂) ∪
            C'.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hx hx'
          exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_union_left _ hx)
        · rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨hxA, hxm⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_union.mp hx' with h | h
          · have := (Finset.mem_filter.mp h).2
            omega
          · exact Finset.disjoint_left.mp hsep.disjAC hxA (Finset.mem_filter.mp h).1
        · rw [Finset.disjoint_left]
          intro x hx hx'
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hx')
        · ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
          tauto
        · intro a ha b hb hab
          obtain ⟨haA, ham⟩ := Finset.mem_filter.mp ha
          have hb' := (Finset.mem_sdiff.mp hb).2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
            not_and] at hb'
          obtain ⟨hbA, hbcut, hbC⟩ := hb'
          have hlev := hadj a b hab
          have hbm : l₀ < T.depth b ∧ T.depth b < l₂ := by omega
          rcases hsep.mem_cases b with h | h | h
          · exact hbA h hbm.1 hbm.2
          · exact hsep.noEdge a haA b h hab
          · exact hbC h hbm.1 hbm.2
      refine ⟨_, _, _, hsepNew, ?_, ?_, hfin _ ?_⟩
      · rw [← hwt']; exact hA'
      · have h1 := hsepNew.wt_add w
        have h2 := hsep.wt_add (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0)
        rw [hsum'] at h2
        have h3 : wt w (C'.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) ≤
            wt w (Finset.univ.filter (fun v => T.depth v = l₀ ∨ T.depth v = l₂) ∪
              C'.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) :=
          wt_mono hw Finset.subset_union_right
        have h4 := hwt' A'
        have h5 := hwt' C'
        have h6 : (0 : ℚ) ≤ wt (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) C' :=
          wt_nonneg hw'nn C'
        linarith
      · have hsub : (Finset.univ.filter (fun v => T.depth v = l₀ ∨ T.depth v = l₂) ∪
            C'.filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) ∩ S ⊆
            (Finset.univ.filter (fun v => T.depth v = l₀ ∨ T.depth v = l₂) ∩ S) ∪
            ((T.anc u).filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂) ∪
              (T.anc v).filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂)) := by
          intro x hx
          obtain ⟨hx1, hxS⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp hx1 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hxS⟩)
          · obtain ⟨hxC, hxm⟩ := Finset.mem_filter.mp h
            refine Finset.mem_union_right _ ?_
            rcases Finset.mem_union.mp (hC' hxC) with h' | h'
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h', hxm⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h', hxm⟩)
        have hc1 := card_cut_inter_le T.depth S l₀ l₂
          (Finset.univ.filter (fun v => T.depth v = l₀ ∨ T.depth v = l₂))
          (fun v hv => (Finset.mem_filter.mp hv).2)
        have hc2 := card_anc_strip_le T u l₀ l₂
        have hc3 := card_anc_strip_le T v l₀ l₂
        have hc4 := Finset.card_le_card hsub
        have hc5 := Finset.card_union_le
          (Finset.univ.filter (fun v => T.depth v = l₀ ∨ T.depth v = l₂) ∩ S)
          ((T.anc u).filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂) ∪
            (T.anc v).filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂))
        have hc6 := Finset.card_union_le
          ((T.anc u).filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂))
          ((T.anc v).filter (fun v => l₀ < T.depth v ∧ T.depth v < l₂))
        omega
    rcases le_total (wt (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) B')
        (wt (fun v => if l₀ < T.depth v ∧ T.depth v < l₂ then w v else 0) A') with h | h
    · exact key A' B' C' hsep hA' h hC'
    · exact key B' A' C' (hsep.symm (fun a b => M.toPlanarMap.adj_symm)) hB' h hC'


/-! ## Section 2: planar graphs and flagship Theorems 1 and 2 -/

/-- A finite simple graph `G` is **combinatorially planar** (`IsPlanarGraph G`) if it embeds
injectively as a subgraph into some combinatorial `PlanarTriangulation`. -/
def IsPlanarGraph {U : Type} [Fintype U] (G : SimpleGraph U) : Prop :=
  ∃ (V F D : Type) (_ : Fintype V) (_ : Fintype F) (_ : Fintype D)
    (M : PlanarTriangulation V F D) (ι : U → V),
    Function.Injective ι ∧ ∀ u v, G.Adj u v → M.Adj (ι u) (ι v)

/-- Subgraphs of a combinatorially planar graph are planar. -/
theorem IsPlanarGraph.mono {U : Type} [Fintype U] {G H : SimpleGraph U}
    (hG : IsPlanarGraph G) (hle : H ≤ G) : IsPlanarGraph H := by
  obtain ⟨V, F, D, hV, hF, hD, M, ι, hinj, hadj⟩ := hG
  exact ⟨V, F, D, hV, hF, hD, M, ι, hinj, fun u v h => hadj u v (hle h)⟩

/-- Induced subgraph of `G` on the finite vertex subset `S`. -/
def induceSubgraph {U : Type} (G : SimpleGraph U) (S : Finset U) : SimpleGraph S where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun u h => G.loopless.irrefl u.1 h⟩

/-- Induced subgraphs of a combinatorially planar graph are planar. -/
theorem IsPlanarGraph.induce {U : Type} [Fintype U] {G : SimpleGraph U}
    (hG : IsPlanarGraph G) (S : Finset U) : IsPlanarGraph (induceSubgraph G S) := by
  obtain ⟨V, F, D, hV, hF, hD, M, ι, hinj, hadj⟩ := hG
  refine ⟨V, F, D, hV, hF, hD, M, fun x => ι x.1, fun a b h => Subtype.ext (hinj h),
    fun a b h => hadj a.1 b.1 h⟩

/-- The underlying simple graph of a planar triangulation. -/
def PlanarTriangulation.toSimpleGraph (M : PlanarTriangulation V F D) : SimpleGraph V where
  Adj u v := M.Adj u v
  symm := ⟨fun _ _ h => M.toPlanarMap.adj_symm h⟩
  loopless := ⟨fun _ ⟨d, h1, h2⟩ => M.loopless d (h2.trans h1.symm)⟩

/-- Every planar triangulation's underlying simple graph satisfies `IsPlanarGraph`. -/
theorem PlanarTriangulation.isPlanarGraph (M : PlanarTriangulation V F D) :
    IsPlanarGraph M.toSimpleGraph :=
  ⟨V, F, D, inferInstance, inferInstance, inferInstance, M, id, Function.injective_id,
    fun _ _ h => h⟩

/-- **Flagship Theorem 1 (`lt79_weighted_planar_separator`, Lipton–Tarjan 1979 Theorem 4):**
Every vertex-weighted `n`-vertex combinatorially planar graph (nonnegative weights `w` with
`∑ v, w v ≤ 1`) admits a vertex separation `(A, B, C)` with ZERO edges between `A` and `B`,
`w(A) ≤ 2/3`, `w(B) ≤ 2/3`, and `|C|² ≤ 8 n` (i.e., `|C| ≤ 2 √2 · √n`). -/
theorem lt79_weighted_planar_separator {U : Type} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} (hG : IsPlanarGraph G) (w : U → ℚ)
    (hw : ∀ u, 0 ≤ w u) (hsum : ∑ u, w u ≤ 1) :
    ∃ A B C : Finset U, IsSeparation G.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
      C.card ^ 2 ≤ 8 * Fintype.card U := by
  classical
  obtain ⟨V, F, D, _, _, _, M, ι, hinj, hadj⟩ := hG
  let w' : V → ℚ := fun v => if h : ∃ u, ι u = v then w (Classical.choose h) else 0
  have hw'_at : ∀ u, w' (ι u) = w u := fun u => by
    have hex : ∃ u', ι u' = ι u := ⟨u, rfl⟩
    simp only [w', hex, ↓reduceDIte]
    rw [hinj (Classical.choose_spec hex)]
  have hw'_nn : ∀ v, 0 ≤ w' v := fun v => by
    simp only [w']
    split_ifs
    · exact hw _
    · exact le_refl _
  have hw'_pull : ∀ (X : Finset V),
      wt w (Finset.univ.filter (fun u => ι u ∈ X)) = wt w' X := by
    intro X
    simp only [wt]
    have h1 : ∑ v ∈ X, w' v = ∑ v ∈ X ∩ Finset.univ.image ι, w' v := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro v hv hnot
      simp only [Finset.mem_inter, hv, true_and, Finset.mem_image, Finset.mem_univ, true_and] at hnot
      simp only [w', hnot, ↓reduceDIte]
    rw [h1]
    refine Finset.sum_bij (fun u _ => ι u) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hu).2, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
    · intro a _ b _ h; exact hinj h
    · intro v hv
      obtain ⟨hvX, hvI⟩ := Finset.mem_inter.mp hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvI
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvX⟩, rfl⟩
    · intro u _; exact (hw'_at u).symm
  have hsum' : ∑ v : V, w' v ≤ 1 := by
    have h := hw'_pull Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true, wt] at h
    rw [← h]; exact hsum
  obtain ⟨A', B', C', hsep', hA', hB', hC'⟩ :=
    lt79_triangulation_separator M w' hw'_nn hsum' (Finset.univ.image ι)
  let A : Finset U := Finset.univ.filter (fun u => ι u ∈ A')
  let B : Finset U := Finset.univ.filter (fun u => ι u ∈ B')
  let C : Finset U := Finset.univ.filter (fun u => ι u ∈ C')
  have hsep : IsSeparation G.Adj A B C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro u ha hb
      exact Finset.disjoint_left.mp hsep'.disjAB
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · rw [Finset.disjoint_left]; intro u ha hc
      exact Finset.disjoint_left.mp hsep'.disjAC
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
    · rw [Finset.disjoint_left]; intro u hb hc
      exact Finset.disjoint_left.mp hsep'.disjBC
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    · ext u
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hsep'.mem_cases (ι u) with h | h | h <;> tauto
    · intro a ha b hb hab
      exact hsep'.noEdge (ι a) (Finset.mem_filter.mp ha).2
        (ι b) (Finset.mem_filter.mp hb).2 (hadj a b hab)
  have hCcard : C.card = (C' ∩ Finset.univ.image ι).card := by
    refine Finset.card_bij (fun u _ => ι u) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hu).2, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
    · intro a _ b _ h; exact hinj h
    · intro v hv
      obtain ⟨hvC, hvI⟩ := Finset.mem_inter.mp hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvI
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvC⟩, rfl⟩
  have hScard : (Finset.univ.image ι).card = Fintype.card U := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  refine ⟨A, B, C, hsep, ?_, ?_, ?_⟩
  · rw [hw'_pull]; exact hA'
  · rw [hw'_pull]; exact hB'
  · rw [hCcard, ← hScard]; exact hC'

/-- Real-valued corollary of Flagship Theorem 1: `|C| ≤ 2 √2 · √n`. -/
theorem lt79_weighted_planar_separator_real {U : Type} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} (hG : IsPlanarGraph G) (w : U → ℚ)
    (hw : ∀ u, 0 ≤ w u) (hsum : ∑ u, w u ≤ 1) :
    ∃ A B C : Finset U, IsSeparation G.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
      (C.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (Fintype.card U) := by
  obtain ⟨A, B, C, hsep, hA, hB, hC⟩ := lt79_weighted_planar_separator hG w hw hsum
  refine ⟨A, B, C, hsep, hA, hB, ?_⟩
  have hC' : ((C.card : ℝ)) ^ 2 ≤ 8 * (Fintype.card U : ℝ) := by exact_mod_cast hC
  have hrhs : (2 * Real.sqrt 2 * Real.sqrt (Fintype.card U)) ^ 2 = 8 * (Fintype.card U : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hnn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (Fintype.card U) := by positivity
  nlinarith [sq_nonneg ((C.card : ℝ) - 2 * Real.sqrt 2 * Real.sqrt (Fintype.card U))]

/-- **Flagship Theorem 2 (`lt79_unweighted_planar_separator`):**
Every unweighted `n`-vertex combinatorially planar graph admits a vertex separation `(A, B, C)`
with ZERO edges between `A` and `B`, `3 * |A| ≤ 2 n`, `3 * |B| ≤ 2 n`, and `|C|² ≤ 8 n`
(i.e., `|C| ≤ 2 √2 · √n`). -/
theorem lt79_unweighted_planar_separator {U : Type} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} (hG : IsPlanarGraph G) :
    ∃ A B C : Finset U, IsSeparation G.Adj A B C ∧
      3 * A.card ≤ 2 * Fintype.card U ∧ 3 * B.card ≤ 2 * Fintype.card U ∧
      C.card ^ 2 ≤ 8 * Fintype.card U := by
  by_cases hn : Fintype.card U = 0
  · have hemp : (Finset.univ : Finset U) = ∅ := Finset.card_eq_zero.mp (by simpa using hn)
    exact ⟨∅, ∅, ∅, ⟨by simp, by simp, by simp, by simp [hemp], by simp⟩,
      by simp, by simp, by simp⟩
  have hn_pos : (0 : ℚ) < (Fintype.card U : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let w : U → ℚ := fun _ => 1 / (Fintype.card U : ℚ)
  have hw : ∀ u, 0 ≤ w u := fun _ => by positivity
  have hsum : ∑ u : U, w u ≤ 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div_cancel hn_pos.ne']
  obtain ⟨A, B, C, hsep, hA, hB, hC⟩ := lt79_weighted_planar_separator hG w hw hsum
  have hwt : ∀ X : Finset U, wt w X = (X.card : ℚ) / (Fintype.card U : ℚ) := fun X => by
    simp [wt, w, div_eq_mul_inv]
  rw [hwt] at hA hB
  have hA' : (3 : ℚ) * (A.card : ℚ) ≤ 2 * (Fintype.card U : ℚ) := by
    have := (div_le_iff₀ hn_pos).mp hA
    linarith
  have hB' : (3 : ℚ) * (B.card : ℚ) ≤ 2 * (Fintype.card U : ℚ) := by
    have := (div_le_iff₀ hn_pos).mp hB
    linarith
  exact ⟨A, B, C, hsep, by exact_mod_cast hA', by exact_mod_cast hB', hC⟩

/-- Hereditary subset version of `lt79_unweighted_planar_separator`: any vertex subset `S` of a
planar graph splits into pairwise disjoint `A, B, C` covering `S` with no edges between `A` and
`B`, `3 |A| ≤ 2 |S|`, `3 |B| ≤ 2 |S|`, and `|C|² ≤ 8 |S|`. -/
theorem lt79_unweighted_planar_separator_subset {U : Type} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} (hG : IsPlanarGraph G) (S : Finset U) :
    ∃ A B C : Finset U,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = S ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      3 * A.card ≤ 2 * S.card ∧ 3 * B.card ≤ 2 * S.card ∧ C.card ^ 2 ≤ 8 * S.card := by
  obtain ⟨A', B', C', hsep, hA, hB, hC⟩ := lt79_unweighted_planar_separator (hG.induce S)
  let emb : S → U := Subtype.val
  have hemb : Function.Injective emb := Subtype.val_injective
  have hcardS : Fintype.card S = S.card := Fintype.card_coe S
  rw [hcardS] at hA hB hC
  refine ⟨A'.image emb, B'.image emb, C'.image emb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp hsep.disjAB ha (hemb hab ▸ hb)
  · refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp hsep.disjAC ha (hemb hac ▸ hc)
  · refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, hbc⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp hsep.disjBC hb (hemb hbc ▸ hc)
  · rw [← Finset.image_union, ← Finset.image_union, hsep.cover]
    ext x
    simp [emb]
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact hsep.noEdge a' ha' b' hb' hab
  · rwa [Finset.card_image_of_injective _ hemb]
  · rwa [Finset.card_image_of_injective _ hemb]
  · rwa [Finset.card_image_of_injective _ hemb]

/-! ## Section 3: recursive separator trees and `O(√n)` rank bounds -/

/-- A **recursive separator decomposition tree** for a vertex subset `S` of a simple graph `G`:
leaves hold at most one vertex, and internal nodes partition `S = A ∪ B ∪ C` with no edges between
`A` and `B` and recurse on `A` and `B`. -/
inductive SepTree {U : Type} [DecidableEq U] (G : SimpleGraph U) : Finset U → Type
  | leaf (S : Finset U) (h : S.card ≤ 1) : SepTree G S
  | branch (S A B C : Finset U)
      (disjAB : Disjoint A B) (disjAC : Disjoint A C) (disjBC : Disjoint B C)
      (cover : A ∪ B ∪ C = S) (noEdge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
      (left : SepTree G A) (right : SepTree G B) : SepTree G S

namespace SepTree

variable {U : Type} [DecidableEq U] {G : SimpleGraph U}

/-- A separator tree is **Lipton–Tarjan balanced** if every internal split has `2 ≤ |S|`,
`3|A| ≤ 2|S|`, `3|B| ≤ 2|S|`, and `|C|² ≤ 8|S|`. -/
def IsBalanced {S : Finset U} : SepTree G S → Prop
  | .leaf _ _ => True
  | .branch _ A B C _ _ _ _ _ L R =>
      2 ≤ S.card ∧ 3 * A.card ≤ 2 * S.card ∧ 3 * B.card ≤ 2 * S.card ∧
      C.card ^ 2 ≤ 8 * S.card ∧ L.IsBalanced ∧ R.IsBalanced

/-- Recursive branching exponent: `0` at leaves, `|C| + 1 + max(rank L, rank R)` at branches. -/
def branchRank : ∀ {S : Finset U}, SepTree G S → ℕ
  | _, .leaf _ _ => 0
  | _, .branch _ _ _ C _ _ _ _ _ L R => C.card + 1 + max L.branchRank R.branchRank

/-- Maximum sum of separator sizes along any root-to-leaf path (bounding bag size of the induced
path decomposition). -/
def sepSum : ∀ {S : Finset U}, SepTree G S → ℕ
  | _, .leaf S _ => S.card
  | _, .branch _ _ _ C _ _ _ _ _ L R => C.card + max L.sepSum R.sepSum

/-- Depth of the separator tree. -/
def depth : ∀ {S : Finset U}, SepTree G S → ℕ
  | _, .leaf _ _ => 0
  | _, .branch _ _ _ _ _ _ _ _ _ L R => 1 + max L.depth R.depth

/-- Tree depth is bounded by `branchRank`. -/
theorem depth_le_branchRank : ∀ {S : Finset U} (t : SepTree G S), t.depth ≤ t.branchRank
  | _, .leaf _ _ => le_refl _
  | _, .branch _ _ _ _ _ _ _ _ _ L R => by
    simp only [depth, branchRank]
    have hL := depth_le_branchRank L
    have hR := depth_le_branchRank R
    omega

/-- `sepSum` is bounded by `branchRank + 1`. -/
theorem sepSum_le_branchRank_add_one :
    ∀ {S : Finset U} (t : SepTree G S), t.sepSum ≤ t.branchRank + 1
  | _, .leaf _ h => by simpa [sepSum, branchRank] using h
  | _, .branch _ _ _ _ _ _ _ _ _ L R => by
    simp only [sepSum, branchRank]
    have hL := sepSum_le_branchRank_add_one L
    have hR := sepSum_le_branchRank_add_one R
    omega

/-- Key numerical step for the `2/3` geometric recursion: if `3 a ≤ 2 m`, then
`24 √a ≤ 20 √m`. -/
private theorem sqrt_two_thirds_step {a m : ℕ} (h : 3 * a ≤ 2 * m) :
    24 * Real.sqrt a ≤ 20 * Real.sqrt m := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq : 3 * (a : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
  have hsq : (24 * Real.sqrt a) ^ 2 ≤ (20 * Real.sqrt m) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hm]
    linarith
  have h1 : 0 ≤ 24 * Real.sqrt a := by positivity
  have h2 : 0 ≤ 20 * Real.sqrt m := by positivity
  nlinarith

/-- **Subexponential rank bound:** every balanced separator tree on `S` satisfies
`branchRank t ≤ 24 √|S|`. -/
theorem balanced_branchRank_le_sqrt :
    ∀ {S : Finset U} (t : SepTree G S), t.IsBalanced → (t.branchRank : ℝ) ≤ 24 * Real.sqrt S.card
  | S, .leaf _ _, _ => by simp only [branchRank, Nat.cast_zero]; positivity
  | S, .branch _ A B C _ _ _ _ _ L R, hbal => by
    obtain ⟨hS, hA, hB, hC, hL, hR⟩ := hbal
    simp only [branchRank, Nat.cast_add, Nat.cast_one]
    have hL' : (L.branchRank : ℝ) ≤ 20 * Real.sqrt S.card :=
      le_trans (balanced_branchRank_le_sqrt L hL) (sqrt_two_thirds_step hA)
    have hR' : (R.branchRank : ℝ) ≤ 20 * Real.sqrt S.card :=
      le_trans (balanced_branchRank_le_sqrt R hR) (sqrt_two_thirds_step hB)
    have hmax : ((max L.branchRank R.branchRank : ℕ) : ℝ) ≤ 20 * Real.sqrt S.card := by
      rw [Nat.cast_max]; exact max_le hL' hR'
    have h1 : (1 : ℝ) ≤ Real.sqrt S.card := by
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
      have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt S.card) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
      nlinarith [Real.sqrt_nonneg (S.card : ℝ)]
    have hC' : (C.card : ℝ) ≤ 3 * Real.sqrt S.card := by
      have hCq : ((C.card : ℝ)) ^ 2 ≤ 8 * (S.card : ℝ) := by exact_mod_cast hC
      have hsq : ((C.card : ℝ)) ^ 2 ≤ (3 * Real.sqrt S.card) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        linarith [Nat.cast_nonneg (α := ℝ) S.card]
      nlinarith [Real.sqrt_nonneg (S.card : ℝ), Nat.cast_nonneg (α := ℝ) C.card]
    linarith

/-- Integer-squared form of `balanced_branchRank_le_sqrt`: `(branchRank t)² ≤ 576 * |S|`. -/
theorem balanced_branchRank_sq_le {S : Finset U} (t : SepTree G S) (ht : t.IsBalanced) :
    t.branchRank ^ 2 ≤ 576 * S.card := by
  have h := balanced_branchRank_le_sqrt t ht
  have hsq : ((t.branchRank : ℝ)) ^ 2 ≤ (24 * Real.sqrt S.card) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hsq' : ((t.branchRank ^ 2 : ℕ) : ℝ) ≤ ((576 * S.card : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hsq'

end SepTree

/-- **Existence of balanced separator trees:** every combinatorially planar graph admits a
Lipton–Tarjan balanced recursive separator tree on any vertex subset `S`. -/
theorem exists_planar_sepTree {U : Type} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} (hG : IsPlanarGraph G) (S : Finset U) :
    ∃ t : SepTree G S, t.IsBalanced := by
  suffices ∀ n (S : Finset U), S.card ≤ n → ∃ t : SepTree G S, t.IsBalanced from
    this S.card S (le_refl _)
  intro n
  induction n with
  | zero =>
    intro S hS
    exact ⟨.leaf S (by omega), by simp [SepTree.IsBalanced]⟩
  | succ n ih =>
    intro S hS
    by_cases hle : S.card ≤ 1
    · exact ⟨.leaf S hle, by simp [SepTree.IsBalanced]⟩
    · obtain ⟨A, B, C, hAB, hAC, hBC, hcov, hno, hA, hB, hC⟩ :=
        lt79_unweighted_planar_separator_subset hG S
      obtain ⟨L, hL⟩ := ih A (by omega)
      obtain ⟨R, hR⟩ := ih B (by omega)
      exact ⟨.branch S A B C hAB hAC hBC hcov hno L R, ⟨by omega, hA, hB, hC, hL, hR⟩⟩

/-! ## Section 4: subexponential `2^{O(√n)}` exact Independent Set and `3`-Coloring -/

/-- A vertex subset `I` is an **independent set** in `G` if no two vertices of `I` are adjacent. -/
def IsIndSet {U : Type} (G : SimpleGraph U) (I : Finset U) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Computable test for `IsIndSet G I`. -/
def isIndSetBool {U : Type} (G : SimpleGraph U) [DecidableRel G.Adj] (I : Finset U) : Bool :=
  decide (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)

/-- `isIndSetBool G I = true` iff `I` is an independent set of `G`. -/
theorem isIndSetBool_eq_true {U : Type} (G : SimpleGraph U) [DecidableRel G.Adj] (I : Finset U) :
    isIndSetBool G I = true ↔ IsIndSet G I := by
  simp [isIndSetBool, IsIndSet]

/-- Pick the larger of two finite sets (tie-breaking on the left). -/
def bestFinset {U : Type} (a b : Finset U) : Finset U := if b.card ≤ a.card then a else b

/-- Exact divide-and-conquer maximum independent set solver on a `SepTree`, branching over all
independent subsets of the separator `C ∩ avail` and recursing independently on `A` and `B`. -/
noncomputable def solveIS {U : Type} [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj] :
    ∀ {S : Finset U}, SepTree G S → Finset U → Finset U
  | _, .leaf S _, avail => S ∩ avail
  | _, .branch _ _ _ C _ _ _ _ _ L R, avail =>
    let cands : List (Finset U) :=
      ((C ∩ avail).powerset.filter (fun X => isIndSetBool G X = true)).toList.map (fun X =>
        let avail' := avail.filter (fun v => ∀ x ∈ X, ¬ G.Adj v x)
        X ∪ solveIS L avail' ∪ solveIS R avail')
    cands.foldl bestFinset ∅

/-- Exact recursive branching work of `solveIS` (counting separator-subset branches). -/
def isWork {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U}, SepTree G S → ℕ
  | _, .leaf _ _ => 1
  | _, .branch _ _ _ C _ _ _ _ _ L R => 2 ^ C.card * (isWork L + isWork R)

/-- `isWork t ≤ 2 ^ t.branchRank` for every separator tree `t`. -/
theorem isWork_le_two_pow_branchRank {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U} (t : SepTree G S), isWork t ≤ 2 ^ t.branchRank
  | _, .leaf _ _ => by simp [isWork, SepTree.branchRank]
  | _, .branch _ _ _ C _ _ _ _ _ L R => by
    simp only [isWork, SepTree.branchRank]
    have hL := isWork_le_two_pow_branchRank L
    have hR := isWork_le_two_pow_branchRank R
    have h1 : isWork L + isWork R ≤ 2 ^ max L.branchRank R.branchRank +
        2 ^ max L.branchRank R.branchRank :=
      Nat.add_le_add
        (le_trans hL (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
        (le_trans hR (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
    have h2 : 2 ^ max L.branchRank R.branchRank + 2 ^ max L.branchRank R.branchRank =
        2 ^ (1 + max L.branchRank R.branchRank) := by
      rw [Nat.pow_add, pow_one]; ring
    calc 2 ^ C.card * (isWork L + isWork R)
        ≤ 2 ^ C.card * 2 ^ (1 + max L.branchRank R.branchRank) :=
          Nat.mul_le_mul_left _ (h2 ▸ h1)
      _ = 2 ^ (C.card + (1 + max L.branchRank R.branchRank)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (C.card + 1 + max L.branchRank R.branchRank) := by rw [add_assoc]

/-- Helper for `foldl bestFinset`: the result is either `acc` or an element of `xs`, and its
cardinality dominates `acc` and every element of `xs`. -/
private theorem foldl_bestFinset_spec {U : Type} (xs : List (Finset U)) (acc : Finset U) :
    (xs.foldl bestFinset acc = acc ∨ xs.foldl bestFinset acc ∈ xs) ∧
    acc.card ≤ (xs.foldl bestFinset acc).card ∧
    (∀ y ∈ xs, y.card ≤ (xs.foldl bestFinset acc).card) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hmem, hacc, hxs⟩ := ih (bestFinset acc x)
    have hbest_acc : acc.card ≤ (bestFinset acc x).card := by
      simp only [bestFinset]; split_ifs <;> omega
    have hbest_x : x.card ≤ (bestFinset acc x).card := by
      simp only [bestFinset]; split_ifs <;> omega
    refine ⟨?_, le_trans hbest_acc hacc, ?_⟩
    · rcases hmem with h | h
      · by_cases hle : x.card ≤ acc.card
        · have hb : bestFinset acc x = acc := by simp [bestFinset, hle]
          rw [hb] at h ⊢; exact Or.inl h
        · have hb : bestFinset acc x = x := by simp [bestFinset, hle]
          rw [hb] at h ⊢; exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_trans hbest_x hacc
      · exact hxs y hy'

/-- Soundness and optimality of `solveIS`: for any `t : SepTree G S` and any `avail`, `solveIS t
avail` is an independent subset of `S ∩ avail` of maximum possible cardinality. -/
theorem solveIS_spec {U : Type} [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj] :
    ∀ {S : Finset U} (t : SepTree G S) (avail : Finset U),
      solveIS t avail ⊆ S ∩ avail ∧ IsIndSet G (solveIS t avail) ∧
      (∀ I : Finset U, I ⊆ S ∩ avail → IsIndSet G I → I.card ≤ (solveIS t avail).card)
  | _, .leaf S hS, avail => by
    refine ⟨Finset.Subset.refl _, ?_, fun I hI _ => Finset.card_le_card hI⟩
    intro u hu v hv huv
    have hcard : (S ∩ avail).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_left) hS
    have heq : u = v := Finset.card_le_one.mp hcard u hu v hv
    exact G.loopless.irrefl u (heq ▸ huv)
  | _, .branch S A B C hAB hAC hBC hcov hno L R, avail => by
    dsimp only [solveIS]
    set cands : List (Finset U) :=
      ((C ∩ avail).powerset.filter (fun X => isIndSetBool G X = true)).toList.map (fun X =>
        let avail' := avail.filter (fun v => ∀ x ∈ X, ¬ G.Adj v x)
        X ∪ solveIS L avail' ∪ solveIS R avail')
    obtain ⟨hmem, _, hdom⟩ := foldl_bestFinset_spec cands ∅
    have hA_sub : A ⊆ S := by rw [← hcov]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hB_sub : B ⊆ S := by rw [← hcov]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hC_sub : C ⊆ S := by rw [← hcov]; exact Finset.subset_union_right
    have hcand_valid : ∀ Y ∈ cands, Y ⊆ S ∩ avail ∧ IsIndSet G Y := by
      intro Y hY
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
      rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hX
      obtain ⟨hXC, hXind⟩ := hX
      have hXind' : IsIndSet G X := (isIndSetBool_eq_true G X).mp hXind
      set avail' := avail.filter (fun v => ∀ x ∈ X, ¬ G.Adj v x)
      obtain ⟨hLsub, hLind, _⟩ := solveIS_spec L avail'
      obtain ⟨hRsub, hRind, _⟩ := solveIS_spec R avail'
      have hav' : avail' ⊆ avail := Finset.filter_subset _ _
      constructor
      · intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hvR
        · rcases Finset.mem_union.mp hv1 with hvX | hvL
          · have hvCa := hXC hvX
            exact Finset.mem_inter.mpr
              ⟨hC_sub (Finset.mem_inter.mp hvCa).1, (Finset.mem_inter.mp hvCa).2⟩
          · have hvAa := hLsub hvL
            exact Finset.mem_inter.mpr
              ⟨hA_sub (Finset.mem_inter.mp hvAa).1, hav' (Finset.mem_inter.mp hvAa).2⟩
        · have hvBa := hRsub hvR
          exact Finset.mem_inter.mpr
            ⟨hB_sub (Finset.mem_inter.mp hvBa).1, hav' (Finset.mem_inter.mp hvBa).2⟩
      · intro u hu v hv huv
        have hnoX : ∀ w ∈ solveIS L avail', ∀ x ∈ X, ¬ G.Adj w x := fun w hw =>
          (Finset.mem_filter.mp (Finset.mem_inter.mp (hLsub hw)).2).2
        have hnoXR : ∀ w ∈ solveIS R avail', ∀ x ∈ X, ¬ G.Adj w x := fun w hw =>
          (Finset.mem_filter.mp (Finset.mem_inter.mp (hRsub hw)).2).2
        rcases Finset.mem_union.mp hu with hu1 | huR <;>
          rcases Finset.mem_union.mp hv with hv1 | hvR
        · rcases Finset.mem_union.mp hu1 with huX | huL <;>
            rcases Finset.mem_union.mp hv1 with hvX | hvL
          · exact hXind' u huX v hvX huv
          · exact hnoX v hvL u huX (G.adj_symm huv)
          · exact hnoX u huL v hvX huv
          · exact hLind u huL v hvL huv
        · rcases Finset.mem_union.mp hu1 with huX | huL
          · exact hnoXR v hvR u huX (G.adj_symm huv)
          · exact hno u (Finset.mem_inter.mp (hLsub huL)).1
              v (Finset.mem_inter.mp (hRsub hvR)).1 huv
        · rcases Finset.mem_union.mp hv1 with hvX | hvL
          · exact hnoXR u huR v hvX huv
          · exact hno v (Finset.mem_inter.mp (hLsub hvL)).1
              u (Finset.mem_inter.mp (hRsub huR)).1 (G.adj_symm huv)
        · exact hRind u huR v hvR huv
    refine ⟨?_, ?_, ?_⟩
    · rcases hmem with h | h
      · rw [h]; exact Finset.empty_subset _
      · exact (hcand_valid _ h).1
    · rcases hmem with h | h
      · rw [h]; intro u hu; simp at hu
      · exact (hcand_valid _ h).2
    · intro I hI hIind
      let X := I ∩ C
      let IA := I ∩ A
      let IB := I ∩ B
      have hXC : X ⊆ C ∩ avail := fun x hx =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
          (Finset.mem_inter.mp (hI (Finset.mem_inter.mp hx).1)).2⟩
      have hXind : IsIndSet G X := fun u hu v hv =>
        hIind u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      set avail' := avail.filter (fun v => ∀ x ∈ X, ¬ G.Adj v x)
      have hIAsub : IA ⊆ A ∩ avail' := fun u hu => by
        obtain ⟨huI, huA⟩ := Finset.mem_inter.mp hu
        refine Finset.mem_inter.mpr ⟨huA, Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp (hI huI)).2, fun x hx =>
            hIind u huI x (Finset.mem_inter.mp hx).1⟩⟩
      have hIBsub : IB ⊆ B ∩ avail' := fun u hu => by
        obtain ⟨huI, huB⟩ := Finset.mem_inter.mp hu
        refine Finset.mem_inter.mpr ⟨huB, Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp (hI huI)).2, fun x hx =>
            hIind u huI x (Finset.mem_inter.mp hx).1⟩⟩
      have hIAind : IsIndSet G IA := fun u hu v hv =>
        hIind u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      have hIBind : IsIndSet G IB := fun u hu v hv =>
        hIind u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      obtain ⟨hLsub, _, hLopt⟩ := solveIS_spec L avail'
      obtain ⟨hRsub, _, hRopt⟩ := solveIS_spec R avail'
      have hXmem : X ∈ (C ∩ avail).powerset.filter (fun X => isIndSetBool G X = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXC, (isIndSetBool_eq_true G X).mpr hXind⟩
      have hYmem : X ∪ solveIS L avail' ∪ solveIS R avail' ∈ cands :=
        List.mem_map.mpr ⟨X, Finset.mem_toList.mpr hXmem, rfl⟩
      have hIeq : I = X ∪ IA ∪ IB := by
        ext u
        simp only [X, IA, IB, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hu
          have huS := (Finset.mem_inter.mp (hI hu)).1
          rw [← hcov] at huS
          simp only [Finset.mem_union] at huS
          tauto
        · tauto
      have hdisjXL : Disjoint X (solveIS L avail') :=
        hAC.symm.mono Finset.inter_subset_right (hLsub.trans Finset.inter_subset_left)
      have hdisjXR : Disjoint X (solveIS R avail') :=
        hBC.symm.mono Finset.inter_subset_right (hRsub.trans Finset.inter_subset_left)
      have hdisjLR : Disjoint (solveIS L avail') (solveIS R avail') :=
        hAB.mono (hLsub.trans Finset.inter_subset_left) (hRsub.trans Finset.inter_subset_left)
      have hYcard : (X ∪ solveIS L avail' ∪ solveIS R avail').card =
          X.card + (solveIS L avail').card + (solveIS R avail').card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjXR, hdisjLR⟩),
          Finset.card_union_of_disjoint hdisjXL]
      have hIcard : I.card ≤ X.card + IA.card + IB.card := by
        rw [hIeq]
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hoptL := hLopt IA hIAsub hIAind
      have hoptR := hRopt IB hIBsub hIBind
      have hbest := hdom _ hYmem
      omega

/-- **Subexponential `2^{O(√n)}` Exact Independent-Set Theorem (`planarIS_subexp_time`):**
Every `n`-vertex combinatorially planar graph admits a separator decomposition tree `t` on which
`solveIS t univ` computes a provably maximum independent set of `G` with branching work
`isWork t ≤ 2 ^ t.branchRank` where `t.branchRank² ≤ 576 * n` (`t.branchRank ≤ 24 √n`). -/
theorem planarIS_subexp_time {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hG : IsPlanarGraph G) :
    ∃ t : SepTree G Finset.univ,
      IsIndSet G (solveIS t Finset.univ) ∧
      (∀ I : Finset U, IsIndSet G I → I.card ≤ (solveIS t Finset.univ).card) ∧
      isWork t ≤ 2 ^ t.branchRank ∧
      t.branchRank ^ 2 ≤ 576 * Fintype.card U ∧
      (t.branchRank : ℝ) ≤ 24 * Real.sqrt (Fintype.card U) := by
  obtain ⟨t, ht⟩ := exists_planar_sepTree hG Finset.univ
  obtain ⟨_, hind, hopt⟩ := solveIS_spec t Finset.univ
  refine ⟨t, hind, fun I hI => hopt I (by simp) hI, isWork_le_two_pow_branchRank t, ?_, ?_⟩
  · simpa [Finset.card_univ] using t.balanced_branchRank_sq_le ht
  · simpa [Finset.card_univ] using t.balanced_branchRank_le_sqrt ht

/-- Proper `3`-colorability of a simple graph. -/
def Is3Colorable {U : Type} (G : SimpleGraph U) : Prop :=
  ∃ φ : U → Fin 3, ∀ u v, G.Adj u v → φ u ≠ φ v

/-- Exact divide-and-conquer `3`-coloring decider on a `SepTree`, given per-vertex allowed color
lists `allowed : U → Finset (Fin 3)`. -/
noncomputable def solve3Color {U : Type} [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj] :
    ∀ {S : Finset U}, SepTree G S → (U → Finset (Fin 3)) → Bool
  | _, .leaf S _, allowed => decide (∀ u ∈ S, (allowed u).Nonempty)
  | _, .branch _ _ _ C _ _ _ _ _ L R, allowed =>
    let allC : List (C → Fin 3) := (Finset.univ : Finset (C → Fin 3)).toList
    allC.any (fun f =>
      decide ((∀ c : C, f c ∈ allowed c.1) ∧
        (∀ c₁ c₂ : C, G.Adj c₁.1 c₂.1 → f c₁ ≠ f c₂)) &&
      let allowed' : U → Finset (Fin 3) := fun u =>
        (allowed u).filter (fun col => ∀ c : C, G.Adj u c.1 → f c ≠ col)
      solve3Color L allowed' && solve3Color R allowed')

/-- Exact recursive branching work of `solve3Color`. -/
def color3Work {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U}, SepTree G S → ℕ
  | _, .leaf _ _ => 1
  | _, .branch _ _ _ C _ _ _ _ _ L R => 3 ^ C.card * (color3Work L + color3Work R)

/-- `color3Work t ≤ 3 ^ t.branchRank` for every separator tree `t`. -/
theorem color3Work_le_three_pow_branchRank {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U} (t : SepTree G S), color3Work t ≤ 3 ^ t.branchRank
  | _, .leaf _ _ => by simp [color3Work, SepTree.branchRank]
  | _, .branch _ _ _ C _ _ _ _ _ L R => by
    simp only [color3Work, SepTree.branchRank]
    have hL := color3Work_le_three_pow_branchRank L
    have hR := color3Work_le_three_pow_branchRank R
    have h1 : color3Work L + color3Work R ≤ 3 * 3 ^ max L.branchRank R.branchRank := by
      have hL' := le_trans hL (Nat.pow_le_pow_right (n := 3) (by norm_num) (le_max_left L.branchRank R.branchRank))
      have hR' := le_trans hR (Nat.pow_le_pow_right (n := 3) (by norm_num) (le_max_right L.branchRank R.branchRank))
      omega
    calc 3 ^ C.card * (color3Work L + color3Work R)
        ≤ 3 ^ C.card * (3 * 3 ^ max L.branchRank R.branchRank) := Nat.mul_le_mul_left _ h1
      _ = 3 ^ (C.card + 1 + max L.branchRank R.branchRank) := by
          rw [Nat.pow_add, Nat.pow_add, pow_one]; ring

/-- Soundness and completeness of `solve3Color`: `solve3Color t allowed = true` iff `G` restricted
to `S` admits a proper `3`-coloring respecting `allowed`. -/
theorem solve3Color_iff {U : Type} [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj] :
    ∀ {S : Finset U} (t : SepTree G S) (allowed : U → Finset (Fin 3)),
      solve3Color t allowed = true ↔
        ∃ φ : U → Fin 3, (∀ u ∈ S, φ u ∈ allowed u) ∧
          (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → φ u ≠ φ v)
  | _, .leaf S hS, allowed => by
    simp only [solve3Color, decide_eq_true_eq]
    constructor
    · intro hall
      classical
      refine ⟨fun u => if h : u ∈ S then (hall u h).choose else 0, ?_, ?_⟩
      · intro u hu; simp only [hu, ↓reduceDIte]; exact (hall u hu).choose_spec
      · intro u hu v hv huv
        have heq : u = v := Finset.card_le_one.mp hS u hu v hv
        exact absurd (heq ▸ huv) (G.loopless.irrefl v)
    · rintro ⟨φ, hφ, _⟩ u hu
      exact ⟨φ u, hφ u hu⟩
  | _, .branch S A B C hAB hAC hBC hcov hno L R, allowed => by
    simp only [solve3Color, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq, solve3Color_iff]
    constructor
    · rintro ⟨f, ⟨hfA, hfP⟩, ⟨φL, hφLA, hφLP⟩, ⟨φR, hφRB, hφRP⟩⟩
      let φ : U → Fin 3 := fun u =>
        if h : u ∈ C then f ⟨u, h⟩ else if u ∈ A then φL u else φR u
      refine ⟨φ, ?_, ?_⟩
      · intro u hu
        rw [← hcov] at hu
        simp only [Finset.mem_union] at hu
        by_cases huC : u ∈ C
        · simp only [φ, huC, ↓reduceDIte]; exact hfA ⟨u, huC⟩
        · by_cases huA : u ∈ A
          · simp only [φ, huC, huA, ↓reduceDIte, ↓reduceIte]
            exact (Finset.mem_filter.mp (hφLA u huA)).1
          · have huB : u ∈ B := by tauto
            simp only [φ, huC, huA, ↓reduceDIte, ↓reduceIte]
            exact (Finset.mem_filter.mp (hφRB u huB)).1
      · intro u hu v hv huv
        rw [← hcov] at hu hv
        simp only [Finset.mem_union] at hu hv
        have hnCA : ∀ x ∈ C, x ∉ A := fun x hx hxA => Finset.disjoint_left.mp hAC hxA hx
        have hnCB : ∀ x ∈ C, x ∉ B := fun x hx hxB => Finset.disjoint_left.mp hBC hxB hx
        have hnAB : ∀ x ∈ A, x ∉ B := fun x hx hxB => Finset.disjoint_left.mp hAB hx hxB
        by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
        · simp only [φ, huC, hvC, ↓reduceDIte]; exact hfP ⟨u, huC⟩ ⟨v, hvC⟩ huv
        · by_cases hvA : v ∈ A
          · simp only [φ, huC, hvC, hvA, ↓reduceDIte, ↓reduceIte]
            exact (Finset.mem_filter.mp (hφLA v hvA)).2 ⟨u, huC⟩ (G.adj_symm huv)
          · have hvB : v ∈ B := by tauto
            simp only [φ, huC, hvC, hvA, ↓reduceDIte, ↓reduceIte]
            exact (Finset.mem_filter.mp (hφRB v hvB)).2 ⟨u, huC⟩ (G.adj_symm huv)
        · by_cases huA : u ∈ A
          · simp only [φ, huC, hvC, huA, ↓reduceDIte, ↓reduceIte]
            exact ((Finset.mem_filter.mp (hφLA u huA)).2 ⟨v, hvC⟩ huv).symm
          · have huB : u ∈ B := by tauto
            simp only [φ, huC, hvC, huA, ↓reduceDIte, ↓reduceIte]
            exact ((Finset.mem_filter.mp (hφRB u huB)).2 ⟨v, hvC⟩ huv).symm
        · by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
          · simp only [φ, huC, hvC, huA, hvA, ↓reduceDIte, ↓reduceIte]; exact hφLP u huA v hvA huv
          · have hvB : v ∈ B := by tauto
            exact absurd huv (hno u huA v hvB)
          · have huB : u ∈ B := by tauto
            exact absurd (G.adj_symm huv) (hno v hvA u huB)
          · have huB : u ∈ B := by tauto
            have hvB : v ∈ B := by tauto
            simp only [φ, huC, hvC, huA, hvA, ↓reduceDIte, ↓reduceIte]; exact hφRP u huB v hvB huv
    · rintro ⟨φ, hφA, hφP⟩
      have hA_sub : A ⊆ S := by rw [← hcov]; exact Finset.subset_union_left.trans Finset.subset_union_left
      have hB_sub : B ⊆ S := by rw [← hcov]; exact Finset.subset_union_right.trans Finset.subset_union_left
      have hC_sub : C ⊆ S := by rw [← hcov]; exact Finset.subset_union_right
      refine ⟨fun c => φ c.1, ⟨fun c => hφA c.1 (hC_sub c.2),
        fun c₁ c₂ h => hφP c₁.1 (hC_sub c₁.2) c₂.1 (hC_sub c₂.2) h⟩,
        ⟨φ, fun u hu => Finset.mem_filter.mpr ⟨hφA u (hA_sub hu),
          fun c huc => (hφP u (hA_sub hu) c.1 (hC_sub c.2) huc).symm⟩,
          fun u hu v hv => hφP u (hA_sub hu) v (hA_sub hv)⟩,
        ⟨φ, fun u hu => Finset.mem_filter.mpr ⟨hφA u (hB_sub hu),
          fun c huc => (hφP u (hB_sub hu) c.1 (hC_sub c.2) huc).symm⟩,
          fun u hu v hv => hφP u (hB_sub hu) v (hB_sub hv)⟩⟩

/-- **Subexponential `3^{O(√n)}` Exact `3`-Coloring Theorem (`planar3Color_subexp_time`):**
Every `n`-vertex combinatorially planar graph admits a separator decomposition tree `t` on which
`solve3Color t (fun _ => univ)` decides `Is3Colorable G` exactly in work `≤ 3 ^ t.branchRank`
where `t.branchRank² ≤ 576 * n` (`t.branchRank ≤ 24 √n`). -/
theorem planar3Color_subexp_time {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hG : IsPlanarGraph G) :
    ∃ t : SepTree G Finset.univ,
      (solve3Color t (fun _ => Finset.univ) = true ↔ Is3Colorable G) ∧
      color3Work t ≤ 3 ^ t.branchRank ∧
      t.branchRank ^ 2 ≤ 576 * Fintype.card U ∧
      (t.branchRank : ℝ) ≤ 24 * Real.sqrt (Fintype.card U) := by
  obtain ⟨t, ht⟩ := exists_planar_sepTree hG Finset.univ
  refine ⟨t, ?_, color3Work_le_three_pow_branchRank t, ?_, ?_⟩
  · rw [solve3Color_iff]
    simp [Is3Colorable]
  · simpa [Finset.card_univ] using t.balanced_branchRank_sq_le ht
  · simpa [Finset.card_univ] using t.balanced_branchRank_le_sqrt ht

/-! ## Section 5: `O(√n)` pathwidth / treewidth and planar DAG black pebbling -/

/-- A **path decomposition** of a simple graph `G` (a special case of tree decomposition whose
underlying tree is a path): a list of vertex bags covering all vertices and edges with the
running-intersection property. Its width is `max_B |B| - 1` (bounded here via `∀ B ∈ bags,
B.card ≤ w + 1`). -/
structure IsPathDecomp {U : Type} (G : SimpleGraph U) (bags : List (Finset U)) : Prop where
  -- Every vertex belongs to at least one bag.
  coverVert : ∀ v : U, ∃ B ∈ bags, v ∈ B
  -- Every edge has both endpoints inside a common bag.
  coverEdge : ∀ u v : U, G.Adj u v → ∃ B ∈ bags, u ∈ B ∧ v ∈ B
  -- Running-intersection property along the path of bags.
  runningInter : ∀ (i j k : ℕ) (hi : i < bags.length) (hj : j < bags.length) (hk : k < bags.length),
    i ≤ j → j ≤ k → ∀ v, v ∈ bags[i] → v ∈ bags[k] → v ∈ bags[j]

/-- Bags of the path decomposition induced by a `SepTree`. -/
def sepPathBags {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U}, SepTree G S → List (Finset U)
  | _, .leaf S _ => [S]
  | _, .branch _ _ _ C _ _ _ _ _ L R =>
    (sepPathBags L).map (· ∪ C) ++ (sepPathBags R).map (· ∪ C)

/-- The path decomposition produced from a `SepTree` is always nonempty. -/
theorem sepPathBags_ne_nil {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U} (t : SepTree G S), sepPathBags t ≠ []
  | _, .leaf _ _ => by simp [sepPathBags]
  | _, .branch _ _ _ _ _ _ _ _ _ L _ => by
    simp [sepPathBags, sepPathBags_ne_nil L]

/-- Every bag of `sepPathBags t` is a subset of `S`. -/
theorem sepPathBags_subset {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U} (t : SepTree G S), ∀ B ∈ sepPathBags t, B ⊆ S
  | _, .leaf _ _, B, hB => by simp only [sepPathBags, List.mem_singleton] at hB; rw [hB]
  | _, .branch S A B_ _ _ _ _ hcov _ L R, bag, hbag => by
    simp only [sepPathBags, List.mem_append, List.mem_map] at hbag
    rw [← hcov]
    rcases hbag with ⟨X, hX, rfl⟩ | ⟨X, hX, rfl⟩
    · exact Finset.union_subset
        ((sepPathBags_subset L X hX).trans (Finset.subset_union_left.trans Finset.subset_union_left))
        Finset.subset_union_right
    · exact Finset.union_subset
        ((sepPathBags_subset R X hX).trans (Finset.subset_union_right.trans Finset.subset_union_left))
        Finset.subset_union_right

/-- Every bag of `sepPathBags t` has size at most `t.sepSum`. -/
theorem sepPathBags_card_le {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U} (t : SepTree G S), ∀ B ∈ sepPathBags t, B.card ≤ t.sepSum
  | _, .leaf _ _, B, hB => by
    simp only [sepPathBags, List.mem_singleton] at hB; rw [hB]; exact le_refl _
  | _, .branch _ _ _ C _ _ _ _ _ L R, bag, hbag => by
    simp only [sepPathBags, List.mem_append, List.mem_map] at hbag
    simp only [SepTree.sepSum]
    rcases hbag with ⟨X, hX, rfl⟩ | ⟨X, hX, rfl⟩
    · have h1 := sepPathBags_card_le L X hX
      have h2 := Finset.card_union_le X C
      omega
    · have h1 := sepPathBags_card_le R X hX
      have h2 := Finset.card_union_le X C
      omega

/-- Vertex coverage, edge coverage, and running-intersection for `sepPathBags t`. -/
theorem sepPathBags_spec {U : Type} [DecidableEq U] {G : SimpleGraph U} :
    ∀ {S : Finset U} (t : SepTree G S),
      (∀ v ∈ S, ∃ B ∈ sepPathBags t, v ∈ B) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ B ∈ sepPathBags t, u ∈ B ∧ v ∈ B) ∧
      (∀ (i j k : ℕ) (hi : i < (sepPathBags t).length) (hj : j < (sepPathBags t).length)
        (hk : k < (sepPathBags t).length), i ≤ j → j ≤ k →
        ∀ v, v ∈ (sepPathBags t)[i] → v ∈ (sepPathBags t)[k] → v ∈ (sepPathBags t)[j])
  | _, .leaf S _ => by
    refine ⟨fun v hv => ⟨S, by simp [sepPathBags], hv⟩,
      fun u hu v hv _ => ⟨S, by simp [sepPathBags], hu, hv⟩, ?_⟩
    intro i j k hi hj hk hij hjk v hvi _
    simp only [sepPathBags, List.length_singleton] at hi hj hk
    have : i = j := by omega
    subst this; exact hvi
  | _, .branch S A B C hAB hAC hBC hcov hno L R => by
    obtain ⟨hLv, hLe, hLri⟩ := sepPathBags_spec L
    obtain ⟨hRv, hRe, hRri⟩ := sepPathBags_spec R
    have hLne := sepPathBags_ne_nil L
    have hA_bag : ∀ X ∈ sepPathBags L, X ⊆ A := sepPathBags_subset L
    have hB_bag : ∀ X ∈ sepPathBags R, X ⊆ B := sepPathBags_subset R
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [← hcov] at hv
      simp only [Finset.mem_union] at hv
      rcases hv with (hvA | hvB) | hvC
      · obtain ⟨X, hX, hvX⟩ := hLv v hvA
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inl ⟨X, hX, rfl⟩, Finset.mem_union_left _ hvX⟩
      · obtain ⟨X, hX, hvX⟩ := hRv v hvB
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inr ⟨X, hX, rfl⟩, Finset.mem_union_left _ hvX⟩
      · obtain ⟨X, hX⟩ := List.exists_mem_of_ne_nil _ hLne
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inl ⟨X, hX, rfl⟩, Finset.mem_union_right _ hvC⟩
    · intro u hu v hv huv
      rw [← hcov] at hu hv
      simp only [Finset.mem_union] at hu hv
      rcases hu with (huA | huB) | huC <;> rcases hv with (hvA | hvB) | hvC
      · obtain ⟨X, hX, huX, hvX⟩ := hLe u huA v hvA huv
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inl ⟨X, hX, rfl⟩,
          Finset.mem_union_left _ huX, Finset.mem_union_left _ hvX⟩
      · exact absurd huv (hno u huA v hvB)
      · obtain ⟨X, hX, huX⟩ := hLv u huA
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inl ⟨X, hX, rfl⟩,
          Finset.mem_union_left _ huX, Finset.mem_union_right _ hvC⟩
      · exact absurd (G.adj_symm huv) (hno v hvA u huB)
      · obtain ⟨X, hX, huX, hvX⟩ := hRe u huB v hvB huv
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inr ⟨X, hX, rfl⟩,
          Finset.mem_union_left _ huX, Finset.mem_union_left _ hvX⟩
      · obtain ⟨X, hX, huX⟩ := hRv u huB
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inr ⟨X, hX, rfl⟩,
          Finset.mem_union_left _ huX, Finset.mem_union_right _ hvC⟩
      · obtain ⟨X, hX, hvX⟩ := hLv v hvA
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inl ⟨X, hX, rfl⟩,
          Finset.mem_union_right _ huC, Finset.mem_union_left _ hvX⟩
      · obtain ⟨X, hX, hvX⟩ := hRv v hvB
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inr ⟨X, hX, rfl⟩,
          Finset.mem_union_right _ huC, Finset.mem_union_left _ hvX⟩
      · obtain ⟨X, hX⟩ := List.exists_mem_of_ne_nil _ hLne
        exact ⟨X ∪ C, by simp [sepPathBags]; exact Or.inl ⟨X, hX, rfl⟩,
          Finset.mem_union_right _ huC, Finset.mem_union_right _ hvC⟩
    · intro i j k hi hj hk hij hjk v hvi hvk
      set m := (sepPathBags L).length
      have hlen : (sepPathBags (.branch S A B C hAB hAC hBC hcov hno L R)).length =
          m + (sepPathBags R).length := by simp [sepPathBags, m]
      have get_lt : ∀ (idx : ℕ) (hidx : idx < (sepPathBags L).length),
          (sepPathBags (.branch S A B C hAB hAC hBC hcov hno L R))[idx]'(by omega) =
          (sepPathBags L)[idx] ∪ C := fun idx hidx => by
        simp [sepPathBags, List.getElem_append_left, hidx]
      have get_ge : ∀ (idx : ℕ) (hidx1 : m ≤ idx)
          (hidx2 : idx < (sepPathBags (.branch S A B C hAB hAC hBC hcov hno L R)).length),
          (sepPathBags (.branch S A B C hAB hAC hBC hcov hno L R))[idx]'hidx2 =
          (sepPathBags R)[idx - m]'(by rw [hlen] at hidx2; omega) ∪ C := fun idx hidx1 hidx2 => by
        simp only [sepPathBags]
        rw [List.getElem_append_right (by simpa [m] using hidx1), List.getElem_map]
        simp [m]
      by_cases hvC : v ∈ C
      · by_cases hjm : j < m
        · rw [get_lt j hjm]; exact Finset.mem_union_right _ hvC
        · rw [get_ge j (by omega) hj]; exact Finset.mem_union_right _ hvC
      · by_cases hkm : k < m
        · have him : i < m := by omega
          have hjm : j < m := by omega
          rw [get_lt i him] at hvi
          rw [get_lt k hkm] at hvk
          rw [get_lt j hjm]
          exact Finset.mem_union_left _
            (hLri i j k him hjm hkm hij hjk v
              (Finset.mem_union.mp hvi |>.resolve_right hvC)
              (Finset.mem_union.mp hvk |>.resolve_right hvC))
        · by_cases him : i < m
          · rw [get_lt i him] at hvi
            rw [get_ge k (by omega) hk] at hvk
            have hvA : v ∈ A := hA_bag _ (List.getElem_mem him)
              (Finset.mem_union.mp hvi |>.resolve_right hvC)
            have hvB : v ∈ B := hB_bag _ (List.getElem_mem (by omega))
              (Finset.mem_union.mp hvk |>.resolve_right hvC)
            exact absurd hvB (Finset.disjoint_left.mp hAB hvA)
          · have hjm : m ≤ j := by omega
            rw [get_ge i (by omega) hi] at hvi
            rw [get_ge k (by omega) hk] at hvk
            rw [get_ge j hjm hj]
            exact Finset.mem_union_left _
              (hRri (i - m) (j - m) (k - m) (by omega) (by omega) (by omega)
                (by omega) (by omega) v
                (Finset.mem_union.mp hvi |>.resolve_right hvC)
                (Finset.mem_union.mp hvk |>.resolve_right hvC))

/-- **`O(√n)` Pathwidth / Treewidth Upper Bound (`planar_pathwidth_sqrt_n`):**
Every `n`-vertex combinatorially planar graph admits a path decomposition (hence tree
decomposition) in which every bag has size at most `24 √n + 1` (equivalently `≤ w + 1` with
`w² ≤ 576 n`). -/
theorem planar_pathwidth_sqrt_n {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (hG : IsPlanarGraph G) :
    ∃ (bags : List (Finset U)) (w : ℕ),
      IsPathDecomp G bags ∧ (∀ B ∈ bags, B.card ≤ w + 1) ∧
      w ^ 2 ≤ 576 * Fintype.card U ∧ (w : ℝ) ≤ 24 * Real.sqrt (Fintype.card U) := by
  obtain ⟨t, ht⟩ := exists_planar_sepTree hG Finset.univ
  obtain ⟨hv, he, hri⟩ := sepPathBags_spec t
  refine ⟨sepPathBags t, t.branchRank,
    ⟨fun v => hv v (Finset.mem_univ v), fun u v h => he u (Finset.mem_univ u) v (Finset.mem_univ v) h,
      hri⟩,
    fun B hB => le_trans (sepPathBags_card_le t B hB) t.sepSum_le_branchRank_add_one,
    by simpa [Finset.card_univ] using t.balanced_branchRank_sq_le ht,
    by simpa [Finset.card_univ] using t.balanced_branchRank_le_sqrt ht⟩

/-- A single black-pebble move on vertex type `U`: either place a pebble on `v` (legal when all
DAG predecessors of `v` already hold pebbles) or remove a pebble from `v`. -/
inductive PebMove (U : Type) where
  | place (v : U)
  | remove (v : U)

/-- Execute a single black-pebble move on configuration `cfg`. -/
def execPebMove {U : Type} [DecidableEq U] (cfg : Finset U) : PebMove U → Finset U
  | .place v => insert v cfg
  | .remove v => cfg.erase v

/-- A sequence of black-pebble moves is valid from `cfg₀` to `cfg₁` in DAG `edge`, never removing
pebbles from `pinned`, and using at most `cap` pebbles at every intermediate configuration. -/
inductive ValidPebble {U : Type} [DecidableEq U] (edge : U → U → Prop) (pinned : Finset U)
    (cap : ℕ) : Finset U → Finset U → Prop
  | refl (cfg : Finset U) (hsub : pinned ⊆ cfg) (hcap : cfg.card ≤ cap) :
      ValidPebble edge pinned cap cfg cfg
  | step_place {cfg cfg' : Finset U} (v : U)
      (hpred : ∀ u, edge u v → u ∈ cfg)
      (hcap : cfg.card ≤ cap) (hsub : pinned ⊆ cfg)
      (hrest : ValidPebble edge pinned cap (insert v cfg) cfg') :
      ValidPebble edge pinned cap cfg cfg'
  | step_remove {cfg cfg' : Finset U} (v : U) (hnp : v ∉ pinned)
      (hcap : cfg.card ≤ cap) (hsub : pinned ⊆ cfg)
      (hrest : ValidPebble edge pinned cap (cfg.erase v) cfg') :
      ValidPebble edge pinned cap cfg cfg'

/-- Concatenation of valid black-pebble move sequences. -/
theorem ValidPebble.trans {U : Type} [DecidableEq U] {edge : U → U → Prop} {pinned : Finset U}
    {cap : ℕ} {a b c : Finset U}
    (h1 : ValidPebble edge pinned cap a b) (h2 : ValidPebble edge pinned cap b c) :
    ValidPebble edge pinned cap a c := by
  induction h1 with
  | refl _ _ _ => exact h2
  | step_place v hp hc hs _ ih => exact .step_place v hp hc hs (ih h2)
  | step_remove v hnp hc hs _ ih => exact .step_remove v hnp hc hs (ih h2)

/-- Monotonicity of valid black-pebble sequences in the pebble capacity. -/
theorem ValidPebble.mono_cap {U : Type} [DecidableEq U] {edge : U → U → Prop} {pinned : Finset U}
    {cap cap' : ℕ} (hle : cap ≤ cap') {a b : Finset U}
    (h : ValidPebble edge pinned cap a b) : ValidPebble edge pinned cap' a b := by
  induction h with
  | refl cfg hs hc => exact .refl cfg hs (le_trans hc hle)
  | step_place v hp hc hs _ ih => exact .step_place v hp (le_trans hc hle) hs ih
  | step_remove v hnp hc hs _ ih => exact .step_remove v hnp (le_trans hc hle) hs ih

/-- Antitonicity of valid black-pebble sequences in the pinned-pebble set. -/
theorem ValidPebble.mono_pinned {U : Type} [DecidableEq U] {edge : U → U → Prop}
    {p₁ p₂ : Finset U} (hsub : p₁ ⊆ p₂) {cap : ℕ} {a b : Finset U}
    (h : ValidPebble edge p₂ cap a b) : ValidPebble edge p₁ cap a b := by
  induction h with
  | refl cfg hs hc => exact .refl cfg (hsub.trans hs) hc
  | step_place v hp hc hs _ ih => exact .step_place v hp hc (hsub.trans hs) ih
  | step_remove v hnp hc hs _ ih =>
    exact .step_remove v (fun h => hnp (hsub h)) hc (hsub.trans hs) ih

/-- Removing any finite subset of non-pinned pebbles is valid without increasing peak space. -/
theorem validPebble_remove_subset {U : Type} [DecidableEq U] (edge : U → U → Prop)
    (pinned R cfg : Finset U) {cap : ℕ} (hsub : pinned ⊆ cfg) (hdisj : Disjoint R pinned)
    (hcap : cfg.card ≤ cap) :
    ValidPebble edge pinned cap cfg (cfg \ R) := by
  induction R using Finset.induction_on generalizing cfg with
  | empty => simpa using ValidPebble.refl cfg hsub hcap
  | @insert x R hx ih =>
    have hxnp : x ∉ pinned := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x R)
    have hdisj' : Disjoint R pinned :=
      Finset.disjoint_of_subset_left (Finset.subset_insert x R) hdisj
    have hsub' : pinned ⊆ cfg.erase x :=
      Finset.subset_erase.mpr ⟨hsub, hxnp⟩
    have hcap' : (cfg.erase x).card ≤ cap := le_trans (Finset.card_erase_le) hcap
    have h1 := ih (cfg.erase x) hsub' hdisj' hcap'
    have heq : cfg.erase x \ R = cfg \ insert x R := by
      ext y; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    rw [heq] at h1
    exact .step_remove x hxnp hcap hsub h1

/-- Undirected underlying graph of a directed edge relation (ignoring self-loops). -/
def underlyingGraph {U : Type} (edge : U → U → Prop) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (edge u v ∨ edge v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Recursive black-pebbling engine on a `SepTree` of a DAG with topological order `topo` and
maximum indegree `d` (Lipton–Tarjan 1980, Theorem 1). -/
theorem sepTree_pebble_vertex {U : Type} [Fintype U] [DecidableEq U]
    (edge : U → U → Prop) [DecidableRel edge] (topo : U → ℕ)
    (htopo : ∀ u v, edge u v → topo u < topo v) (d : ℕ)
    (hindeg : ∀ v, (Finset.univ.filter (fun u => edge u v)).card ≤ d) :
    ∀ {S : Finset U} (t : SepTree (underlyingGraph edge) S) (P : Finset U) (v : U),
      v ∈ S → (∀ x ∈ S, topo x ≤ topo v → ∀ u, edge u x → u ∈ S ∨ u ∈ P) →
      ValidPebble edge P (P.card + t.sepSum + d * t.depth + 1) P (insert v P)
  | _, .leaf S hS, P, v, hvS, hclosed => by
    have hpred : ∀ u, edge u v → u ∈ P := by
      intro u huv
      rcases hclosed v hvS (le_refl _) u huv with huS | huP
      · have heq : u = v := Finset.card_le_one.mp hS u huS v hvS
        have := htopo u v huv
        rw [heq] at this
        omega
      · exact huP
    have hcap1 : P.card ≤ P.card + S.card + d * 0 + 1 := by omega
    have hcap2 : (insert v P).card ≤ P.card + S.card + d * 0 + 1 := by
      have := Finset.card_insert_le v P; omega
    exact .step_place v hpred hcap1 (Finset.Subset.refl P)
      (.refl (insert v P) (Finset.subset_insert v P) hcap2)
  | _, .branch S A B C hAB hAC hBC hcov hno L R, P, v, hvS, hclosed => by
    set cap := P.card + (C.card + max L.sepSum R.sepSum) + d * (1 + max L.depth R.depth) + 1
    have hsubA : A ⊆ S := by rw [← hcov]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hsubB : B ⊆ S := by rw [← hcov]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hsubC : C ⊆ S := by rw [← hcov]; exact Finset.subset_union_right
    have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ edge a b ∧ ¬ edge b a := fun a ha b hb =>
      ⟨fun h => hno a ha b hb ⟨fun heq => Finset.disjoint_left.mp hAB ha (heq ▸ hb), Or.inl h⟩,
       fun h => hno a ha b hb ⟨fun heq => Finset.disjoint_left.mp hAB ha (heq ▸ hb), Or.inr h⟩⟩
    -- Helper: given a set `Q` with `P ⊆ Q`, `Q.card ≤ P.card + C.card`, and containing every
    -- `c ∈ C` with `topo c < topo w` (where `topo w ≤ topo v`), we can pebble `w` from `Q` to
    -- `insert w Q` within space `cap`.
    have pebble_one : ∀ (Q : Finset U) (w : U), P ⊆ Q → Q.card ≤ P.card + C.card →
        w ∈ S → topo w ≤ topo v → (∀ c ∈ C, topo c < topo w → c ∈ Q) →
        ValidPebble edge Q cap Q (insert w Q) := by
      intro Q w hPQ hQcard hwS hwv hCQ
      -- Helper to pebble any single element `z ∈ A ∪ B` with `topo z ≤ topo w` from any `Q' ⊇ Q`
      -- of size `≤ Q.card + d`
      have pebble_AB : ∀ (Q' : Finset U) (z : U), Q ⊆ Q' → Q'.card + 1 ≤ Q.card + d →
          (z ∈ A ∨ z ∈ B) → topo z < topo w →
          ValidPebble edge Q' cap Q' (insert z Q') := by
        intro Q' z hQQ' hQ'card hzAB hzw
        rcases hzAB with hzA | hzB
        · have hclL : ∀ x ∈ A, topo x ≤ topo z → ∀ u, edge u x → u ∈ A ∨ u ∈ Q' := by
            intro x hxA hxz u hux
            have hux_topo : topo u < topo w := lt_of_lt_of_le (htopo u x hux) (le_trans hxz (le_of_lt hzw))
            rcases hclosed x (hsubA hxA) (le_trans hxz (le_trans (le_of_lt hzw) hwv)) u hux with huS | huP
            · rw [← hcov] at huS
              simp only [Finset.mem_union] at huS
              rcases huS with (huA | huB) | huC
              · exact Or.inl huA
              · exact absurd hux (hnoAB x hxA u huB).2
              · exact Or.inr (hQQ' (hCQ u huC hux_topo))
            · exact Or.inr (hQQ' (hPQ huP))
          have hstep := sepTree_pebble_vertex edge topo htopo d hindeg L Q' z hzA hclL
          refine hstep.mono_cap ?_
          have h1 : L.sepSum ≤ max L.sepSum R.sepSum := le_max_left _ _
          have h2 : L.depth ≤ max L.depth R.depth := le_max_left _ _
          have h3 : d * L.depth ≤ d * max L.depth R.depth := Nat.mul_le_mul_left d h2
          have h4 : d * (1 + max L.depth R.depth) = d + d * max L.depth R.depth := by ring
          omega
        · have hclR : ∀ x ∈ B, topo x ≤ topo z → ∀ u, edge u x → u ∈ B ∨ u ∈ Q' := by
            intro x hxB hxz u hux
            have hux_topo : topo u < topo w := lt_of_lt_of_le (htopo u x hux) (le_trans hxz (le_of_lt hzw))
            rcases hclosed x (hsubB hxB) (le_trans hxz (le_trans (le_of_lt hzw) hwv)) u hux with huS | huP
            · rw [← hcov] at huS
              simp only [Finset.mem_union] at huS
              rcases huS with (huA | huB) | huC
              · exact absurd hux (hnoAB u huA x hxB).1
              · exact Or.inl huB
              · exact Or.inr (hQQ' (hCQ u huC hux_topo))
            · exact Or.inr (hQQ' (hPQ huP))
          have hstep := sepTree_pebble_vertex edge topo htopo d hindeg R Q' z hzB hclR
          refine hstep.mono_cap ?_
          have h1 : R.sepSum ≤ max L.sepSum R.sepSum := le_max_right _ _
          have h2 : R.depth ≤ max L.depth R.depth := le_max_right _ _
          have h3 : d * R.depth ≤ d * max L.depth R.depth := Nat.mul_le_mul_left d h2
          have h4 : d * (1 + max L.depth R.depth) = d + d * max L.depth R.depth := by ring
          omega
      -- Pebble all predecessors of `w` one by one into `Q ∪ preds`, place `w`, and clean up!
      let preds : Finset U := Finset.univ.filter (fun u => edge u w)
      have hpreds_card : preds.card ≤ d := hindeg w
      have hpeb_sub : ∀ (K : Finset U), K ⊆ preds →
          ValidPebble edge Q cap Q (Q ∪ K) := by
        intro K
        induction K using Finset.induction_on with
        | empty =>
          intro _
          simpa using ValidPebble.refl Q (Finset.Subset.refl Q) (by omega)
        | @insert u K hu ih =>
          intro hKsub
          have hK' : K ⊆ preds := (Finset.subset_insert u K).trans hKsub
          have h1 := ih hK'
          have huw : edge u w := (Finset.mem_filter.mp (hKsub (Finset.mem_insert_self u K))).2
          by_cases huQ : u ∈ Q ∪ K
          · have heq : Q ∪ insert u K = Q ∪ K := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert]
              constructor
              · rintro (h | rfl | h)
                · exact Or.inl h
                · exact Finset.mem_union.mp huQ
                · exact Or.inr h
              · tauto
            rw [heq]; exact h1
          · have hu_notQ : u ∉ Q := fun h => huQ (Finset.mem_union_left _ h)
            have hKlt : K.card + 1 ≤ d := by
              have hcard := Finset.card_le_card hKsub
              rw [Finset.card_insert_of_notMem hu] at hcard
              omega
            have hQKcard : (Q ∪ K).card + 1 ≤ Q.card + d := by
              have := Finset.card_union_le Q K; omega
            have hu_ab : u ∈ A ∨ u ∈ B := by
              rcases hclosed w hwS hwv u huw with huS | huP
              · rw [← hcov] at huS
                simp only [Finset.mem_union] at huS
                rcases huS with (huA | huB) | huC
                · exact Or.inl huA
                · exact Or.inr huB
                · exact absurd (hCQ u huC (htopo u w huw)) hu_notQ
              · exact absurd (hPQ huP) hu_notQ
            have h2 := (pebble_AB (Q ∪ K) u Finset.subset_union_left hQKcard hu_ab
              (htopo u w huw)).mono_pinned Finset.subset_union_left
            have heq : insert u (Q ∪ K) = Q ∪ insert u K := by
              ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
            rw [heq] at h2
            exact h1.trans h2
      have hstage1 : ValidPebble edge Q cap Q (Q ∪ preds) := hpeb_sub preds (Finset.Subset.refl _)
      have hcap_Qp : (Q ∪ preds).card ≤ cap := by
        have := Finset.card_union_le Q preds
        have h4 : d * (1 + max L.depth R.depth) = d + d * max L.depth R.depth := by ring
        omega
      have hcap_wQp : (insert w (Q ∪ preds)).card ≤ cap := by
        have h1 := Finset.card_insert_le w (Q ∪ preds)
        have h2 := Finset.card_union_le Q preds
        have h4 : d * (1 + max L.depth R.depth) = d + d * max L.depth R.depth := by ring
        omega
      have hplace : ValidPebble edge Q cap (Q ∪ preds) (insert w (Q ∪ preds)) :=
        .step_place w (fun u huw => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩))
          hcap_Qp Finset.subset_union_left
          (.refl _ (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hcap_wQp)
      have hclean : ValidPebble edge (insert w Q) cap (insert w (Q ∪ preds)) (insert w Q) := by
        have h1 := validPebble_remove_subset edge (insert w Q) (preds \ insert w Q)
          (insert w (Q ∪ preds))
          (Finset.insert_subset_insert w Finset.subset_union_left)
          Finset.sdiff_disjoint hcap_wQp
        have heq : insert w (Q ∪ preds) \ (preds \ insert w Q) = insert w Q := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]; tauto
        rwa [heq] at h1
      exact hstage1.trans (hplace.trans (hclean.mono_pinned (Finset.subset_insert w Q)))
    -- Now pebble every vertex in `C` with `topo c < topo v` in increasing order of `topo c`!
    let Cbelow : Finset U := C.filter (fun c => topo c < topo v)
    have hpeb_Cbelow : ∀ (T : Finset U), T ⊆ Cbelow →
        (∀ x ∈ T, ∀ c ∈ Cbelow, topo c < topo x → c ∈ T) →
        ValidPebble edge P cap P (P ∪ T) := by
      intro T
      induction hn : T.card generalizing T with
      | zero =>
        intro _ _
        have hT : T = ∅ := Finset.card_eq_zero.mp hn
        subst hT
        simpa using ValidPebble.refl P (Finset.Subset.refl P) (by omega)
      | succ k ih =>
        intro hTsub hTdown
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨m, hmT, hmmax⟩ := Finset.exists_max_image T topo hTne
        let T' := T.erase m
        have hT'card : T'.card = k := by rw [Finset.card_erase_of_mem hmT]; omega
        have hT'sub : T' ⊆ Cbelow := (Finset.erase_subset m T).trans hTsub
        have hT'down : ∀ x ∈ T', ∀ c ∈ Cbelow, topo c < topo x → c ∈ T' := by
          intro x hx c hc hcx
          have hxT : x ∈ T := Finset.mem_of_mem_erase hx
          have hcT : c ∈ T := hTdown x hxT c hc hcx
          refine Finset.mem_erase.mpr ⟨?_, hcT⟩
          intro hcm
          have := hmmax x hxT
          rw [hcm] at hcx
          omega
        have h1 := ih T' hT'card hT'sub hT'down
        have hPT'card : (P ∪ T').card ≤ P.card + C.card := by
          have hsubC' : T' ⊆ C := hT'sub.trans (Finset.filter_subset _ _)
          have := Finset.card_union_le P T'
          have := Finset.card_le_card hsubC'
          omega
        have hmC : m ∈ C := (Finset.mem_filter.mp (hTsub hmT)).1
        have hmv : topo m < topo v := (Finset.mem_filter.mp (hTsub hmT)).2
        have h2 := (pebble_one (P ∪ T') m Finset.subset_union_left hPT'card (hsubC hmC)
          (le_of_lt hmv) (fun c hc hcm =>
            Finset.mem_union_right _ (Finset.mem_erase.mpr
              ⟨fun h => by rw [h] at hcm; omega,
               hTdown m hmT c (Finset.mem_filter.mpr ⟨hc, lt_trans hcm hmv⟩) hcm⟩))).mono_pinned
          Finset.subset_union_left
        have heq : insert m (P ∪ T') = P ∪ T := by
          ext x
          simp only [T', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          by_cases hxm : x = m
          · subst hxm; simp [hmT]
          · simp [hxm]
        rw [heq] at h2
        exact h1.trans h2
    have hstageC : ValidPebble edge P cap P (P ∪ Cbelow) :=
      hpeb_Cbelow Cbelow (Finset.Subset.refl _) (fun _ _ _ hc _ => hc)
    have hPCcard : (P ∪ Cbelow).card ≤ P.card + C.card := by
      have h1 := Finset.card_union_le P Cbelow
      have h2 : Cbelow.card ≤ C.card := Finset.card_le_card (Finset.filter_subset _ C)
      omega
    have hpebv : ValidPebble edge (P ∪ Cbelow) cap (P ∪ Cbelow) (insert v (P ∪ Cbelow)) :=
      pebble_one (P ∪ Cbelow) v Finset.subset_union_left hPCcard hvS (le_refl _)
        (fun c hc hcv => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hcv⟩))
    have hcap_fin : (insert v (P ∪ Cbelow)).card ≤ cap := by
      have := Finset.card_insert_le v (P ∪ Cbelow)
      omega
    have hcleanC : ValidPebble edge (insert v P) cap (insert v (P ∪ Cbelow)) (insert v P) := by
      have h1 := validPebble_remove_subset edge (insert v P) (Cbelow \ insert v P)
        (insert v (P ∪ Cbelow))
        (Finset.insert_subset_insert v Finset.subset_union_left)
        Finset.sdiff_disjoint hcap_fin
      have heq : insert v (P ∪ Cbelow) \ (Cbelow \ insert v P) = insert v P := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]; tauto
      rwa [heq] at h1
    exact hstageC.trans ((hpebv.mono_pinned Finset.subset_union_left).trans
      (hcleanC.mono_pinned (Finset.subset_insert v P)))

/-- **`O(√n)` Black-Pebbling Upper Bound for Planar DAGs (`planar_pebbling_sqrt_n`,
Lipton–Tarjan 1980, Theorem 1):**
In any `n`-vertex planar DAG of maximum indegree `d`, any target vertex `v` can be black-pebbled
starting from the empty configuration `∅` using at most `24 * (d + 1) * √n + 2` pebbles (stated
explicitly with exact integer bound `s` where `s ≤ (d + 1) * r + 2` and `r² ≤ 576 n`, so `O(√n)`
for every constant indegree `d`). -/
theorem planar_pebbling_sqrt_n {U : Type} [Fintype U] [DecidableEq U]
    (edge : U → U → Prop) [DecidableRel edge] (topo : U → ℕ)
    (htopo : ∀ u v, edge u v → topo u < topo v) (d : ℕ)
    (hindeg : ∀ v, (Finset.univ.filter (fun u => edge u v)).card ≤ d)
    (hplanar : IsPlanarGraph (underlyingGraph edge)) (v : U) :
    ∃ r : ℕ, ValidPebble edge ∅ ((d + 1) * r + 2) ∅ {v} ∧
      r ^ 2 ≤ 576 * Fintype.card U ∧ (r : ℝ) ≤ 24 * Real.sqrt (Fintype.card U) := by
  obtain ⟨t, ht⟩ := exists_planar_sepTree hplanar Finset.univ
  have hpeb := sepTree_pebble_vertex edge topo htopo d hindeg t ∅ v (Finset.mem_univ v)
    (fun _ _ _ u _ => Or.inl (Finset.mem_univ u))
  have h1 := t.sepSum_le_branchRank_add_one
  have h2 := t.depth_le_branchRank
  have h3 : d * t.depth ≤ d * t.branchRank := Nat.mul_le_mul_left d h2
  have hcap : (∅ : Finset U).card + t.sepSum + d * t.depth + 1 ≤ (d + 1) * t.branchRank + 2 := by
    simp only [Finset.card_empty, zero_add]
    have : (d + 1) * t.branchRank = d * t.branchRank + t.branchRank := by ring
    omega
  refine ⟨t.branchRank, ?_,
    by simpa [Finset.card_univ] using t.balanced_branchRank_sq_le ht,
    by simpa [Finset.card_univ] using t.balanced_branchRank_le_sqrt ht⟩
  simpa using hpeb.mono_cap hcap

/-! ## Section 6: sharpness lower bound (`k × k` grid) and expander / `K_n` contrast -/

/-- The `k × k` two-dimensional planar grid graph on `Fin k × Fin k`. -/
def gridGraph (k : ℕ) : SimpleGraph (Fin k × Fin k) where
  Adj p q :=
    (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
    (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1))
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> tauto⟩
  loopless := ⟨fun p h => by rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

/-- Helper: in any separation of `gridGraph k`, a row with no vertices of `C` cannot contain both
a vertex of `A` and a vertex of `B`. -/
private theorem grid_row_pure {k : ℕ} {A B C : Finset (Fin k × Fin k)}
    (hsep : IsSeparation (gridGraph k).Adj A B C) (r : Fin k)
    (hC : ∀ c : Fin k, (r, c) ∉ C) :
    (∀ c : Fin k, (r, c) ∈ A) ∨ (∀ c : Fin k, (r, c) ∈ B) := by
  by_cases hk : k = 0
  · subst hk; exact Or.inl (fun c => c.elim0)
  have hpos : 0 < k := Nat.pos_of_ne_zero hk
  have hstep : ∀ (i : ℕ) (hi : i < k),
      ((r, ⟨0, hpos⟩) ∈ A → (r, ⟨i, hi⟩) ∈ A) ∧ ((r, ⟨0, hpos⟩) ∈ B → (r, ⟨i, hi⟩) ∈ B) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨id, id⟩
    | succ i ih =>
      intro hi
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      have hadj : (gridGraph k).Adj (r, ⟨i, by omega⟩) (r, ⟨i + 1, hi⟩) :=
        Or.inl ⟨rfl, Or.inl rfl⟩
      constructor
      · intro h0
        have hiA := ihA h0
        rcases hsep.mem_cases (r, ⟨i + 1, hi⟩) with h | h | h
        · exact h
        · exact absurd hadj (hsep.noEdge _ hiA _ h)
        · exact absurd h (hC _)
      · intro h0
        have hiB := ihB h0
        rcases hsep.mem_cases (r, ⟨i + 1, hi⟩) with h | h | h
        · exact absurd ((gridGraph k).adj_symm hadj) (hsep.noEdge _ h _ hiB)
        · exact h
        · exact absurd h (hC _)
  rcases hsep.mem_cases (r, ⟨0, hpos⟩) with hA | hB | h0C
  · exact Or.inl (fun ⟨i, hi⟩ => (hstep i hi).1 hA)
  · exact Or.inr (fun ⟨i, hi⟩ => (hstep i hi).2 hB)
  · exact absurd h0C (hC _)

/-- Helper: in any separation of `gridGraph k`, a column containing both a vertex of `A` and a
vertex of `B` must contain a vertex of `C`. -/
private theorem grid_col_hits_C {k : ℕ} {A B C : Finset (Fin k × Fin k)}
    (hsep : IsSeparation (gridGraph k).Adj A B C) (c : Fin k)
    (hA : ∃ r : Fin k, (r, c) ∈ A) (hB : ∃ r : Fin k, (r, c) ∈ B) :
    ∃ r : Fin k, (r, c) ∈ C := by
  by_contra hno
  push Not at hno
  obtain ⟨rA, hrA⟩ := hA
  obtain ⟨rB, hrB⟩ := hB
  have hpos : 0 < k := rA.isLt.trans_le' (Nat.zero_le _)
  have hstep : ∀ (i : ℕ) (hi : i < k),
      ((⟨0, hpos⟩, c) ∈ A → (⟨i, hi⟩, c) ∈ A) ∧ ((⟨0, hpos⟩, c) ∈ B → (⟨i, hi⟩, c) ∈ B) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨id, id⟩
    | succ i ih =>
      intro hi
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      have hadj : (gridGraph k).Adj (⟨i, by omega⟩, c) (⟨i + 1, hi⟩, c) :=
        Or.inr ⟨rfl, Or.inl rfl⟩
      constructor
      · intro h0
        have hiA := ihA h0
        rcases hsep.mem_cases (⟨i + 1, hi⟩, c) with h | h | h
        · exact h
        · exact absurd hadj (hsep.noEdge _ hiA _ h)
        · exact absurd h (hno _)
      · intro h0
        have hiB := ihB h0
        rcases hsep.mem_cases (⟨i + 1, hi⟩, c) with h | h | h
        · exact absurd ((gridGraph k).adj_symm hadj) (hsep.noEdge _ h _ hiB)
        · exact h
        · exact absurd h (hno _)
  rcases hsep.mem_cases (⟨0, hpos⟩, c) with h0A | h0B | h0C
  · exact Finset.disjoint_left.mp hsep.disjAB ((hstep rB.1 rB.2).1 h0A) hrB
  · exact Finset.disjoint_left.mp hsep.disjAB hrA ((hstep rA.1 rA.2).2 h0B)
  · exact hno _ h0C

/-- **Flagship Theorem 3A — Sharpness Lower Bound (`grid_separator_omega_sqrt_n`):**
In the `k × k` planar grid graph (`n = k²` vertices), EVERY balanced `(2/3, 2/3)` vertex
separator `C` satisfies `k ≤ 3 * |C|`, i.e., `|C| ≥ k / 3 = √n / 3`. Thus Lipton and Tarjan's
`O(√n)` upper bound is asymptotically sharp! -/
theorem grid_separator_omega_sqrt_n (k : ℕ) (A B C : Finset (Fin k × Fin k))
    (hsep : IsSeparation (gridGraph k).Adj A B C)
    (hA : 3 * A.card ≤ 2 * (k * k)) (hB : 3 * B.card ≤ 2 * (k * k)) :
    k ≤ 3 * C.card := by
  by_cases hk : k = 0
  · omega
  have hcard_tot : A.card + B.card + C.card = k * k := by
    have := hsep.card_add
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  by_cases hAB : (∃ r₁ : Fin k, ∀ c : Fin k, (r₁, c) ∈ A) ∧
      (∃ r₂ : Fin k, ∀ c : Fin k, (r₂, c) ∈ B)
  · obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := hAB
    have hsurj : Finset.univ ⊆ C.image Prod.snd := by
      intro c _
      obtain ⟨r, hr⟩ := grid_col_hits_C hsep c ⟨r₁, hr₁ c⟩ ⟨r₂, hr₂ c⟩
      exact Finset.mem_image.mpr ⟨(r, c), hr, rfl⟩
    have hle : k ≤ C.card := by
      have h1 := Finset.card_le_card hsurj
      have h2 := Finset.card_image_le (f := Prod.snd) (s := C)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    omega
  · have hside : (∀ r : Fin k, ¬ ∀ c : Fin k, (r, c) ∈ B) ∨
        (∀ r : Fin k, ¬ ∀ c : Fin k, (r, c) ∈ A) := by
      by_contra h
      push Not at h
      exact hAB ⟨h.2, h.1⟩
    have hbound : ∀ (X Y : Finset (Fin k × Fin k)),
        IsSeparation (gridGraph k).Adj X Y C →
        3 * X.card ≤ 2 * (k * k) → X.card + Y.card + C.card = k * k →
        (∀ r : Fin k, ¬ ∀ c : Fin k, (r, c) ∈ Y) → k ≤ 3 * C.card := by
      intro X Y hsep' hX' htot' hnoY
      let H : Finset (Fin k) := C.image Prod.fst
      have hsub : Y ∪ C ⊆ H ×ˢ (Finset.univ : Finset (Fin k)) := by
        intro p hp
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        rcases Finset.mem_union.mp hp with hpY | hpC
        · by_contra hnotH
          have hCfree : ∀ c : Fin k, (p.1, c) ∉ C := fun c hc =>
            hnotH (Finset.mem_image.mpr ⟨(p.1, c), hc, rfl⟩)
          rcases grid_row_pure hsep' p.1 hCfree with hallX | hallY
          · exact Finset.disjoint_left.mp hsep'.disjAB (hallX p.2) hpY
          · exact hnoY p.1 hallY
        · exact Finset.mem_image.mpr ⟨p, hpC, rfl⟩
      have hYC : Y.card + C.card ≤ C.card * k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hsep'.disjBC, Finset.card_product,
          Finset.card_univ, Fintype.card_fin] at h1
        have h2 : H.card ≤ C.card := Finset.card_image_le
        exact le_trans h1 (Nat.mul_le_mul_right k h2)
      have hmul : k * k ≤ 3 * C.card * k := by
        have : k * k ≤ 3 * (Y.card + C.card) := by omega
        linarith
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hk)
    rcases hside with hnoB | hnoA
    · exact hbound A B hsep hA hcard_tot hnoB
    · exact hbound B A (hsep.symm (fun _ _ h => (gridGraph k).adj_symm h)) hB (by omega) hnoA

/-- Alias of `grid_separator_omega_sqrt_n` highlighting asymptotic `Θ(√n)` sharpness. -/
theorem lt79_sqrt_n_sharpness_grid_lb (k : ℕ) (A B C : Finset (Fin k × Fin k))
    (hsep : IsSeparation (gridGraph k).Adj A B C)
    (hA : 3 * A.card ≤ 2 * (k * k)) (hB : 3 * B.card ≤ 2 * (k * k)) :
    k ≤ 3 * C.card ∧ Fintype.card (Fin k × Fin k) = k * k :=
  ⟨grid_separator_omega_sqrt_n k A B C hsep hA hB, by simp [Fintype.card_prod, Fintype.card_fin]⟩

/-- **Complete Graph `K_n` Linear Separator Lower Bound (`complete_graph_separator_lb`):**
Every `(2/3, 2/3)` vertex separator of the complete graph `⊤ : SimpleGraph (Fin n)` has size at
least `n / 3` (`n ≤ 3 * |C|`), contrasting starkly with planar `O(√n)` separators. -/
theorem complete_graph_separator_lb (n : ℕ) (A B C : Finset (Fin n))
    (hsep : IsSeparation (⊤ : SimpleGraph (Fin n)).Adj A B C)
    (hA : 3 * A.card ≤ 2 * n) (hB : 3 * B.card ≤ 2 * n) :
    n ≤ 3 * C.card := by
  have htot : A.card + B.card + C.card = n := by simpa [Fintype.card_fin] using hsep.card_add
  by_cases hAe : A = ∅
  · rw [hAe, Finset.card_empty] at htot; omega
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
    have hBe : B = ∅ := by
      by_contra hBne
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hsep.disjAB ha (h ▸ hb)
      exact hsep.noEdge a ha b hb hab
    rw [hBe, Finset.card_empty] at htot; omega

/-- External vertex boundary `N(S) \ S` of a vertex subset `S` in a simple graph `G`. -/
def extBoundary {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    [DecidableRel G.Adj] (S : Finset U) : Finset U :=
  Finset.univ.filter (fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v)

/-- **Expander Contrast (`expander_no_sublinear_separator`):**
In any `n`-vertex `(p, q)`-vertex expander (every set `S` of size `≤ n/2` has external vertex
boundary `|N(S) \ S| ≥ (p / q) |S|`), EVERY balanced `(2/3, 2/3)` vertex separator `C` has linear
size `p * n ≤ 3 * (p + q) * |C|`, ruling out `O(√n)` (and any `o(n)`) separators! -/
theorem expander_no_sublinear_separator {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (p q : ℕ)
    (hexp : ∀ S : Finset U, 2 * S.card ≤ Fintype.card U →
      p * S.card ≤ q * (extBoundary G S).card)
    (A B C : Finset U) (hsep : IsSeparation G.Adj A B C)
    (hA : 3 * A.card ≤ 2 * Fintype.card U) (hB : 3 * B.card ≤ 2 * Fintype.card U) :
    p * Fintype.card U ≤ 3 * (p + q) * C.card := by
  have htot := hsep.card_add
  have hside : ∀ (X Y : Finset U), IsSeparation G.Adj X Y C →
      X.card ≤ Y.card → 3 * Y.card ≤ 2 * Fintype.card U →
      p * Fintype.card U ≤ 3 * (p + q) * C.card := by
    intro X Y hsep' hXY hY'
    have htot' := hsep'.card_add
    have hhalf : 2 * X.card ≤ Fintype.card U := by omega
    have hbd_sub : extBoundary G X ⊆ C := by
      intro v hv
      obtain ⟨hvX, u, huX, huv⟩ := (Finset.mem_filter.mp hv).2
      rcases hsep'.mem_cases v with h | h | h
      · exact absurd h hvX
      · exact absurd huv (hsep'.noEdge u huX v h)
      · exact h
    have h1 : p * X.card ≤ q * C.card :=
      le_trans (hexp X hhalf) (Nat.mul_le_mul_left q (Finset.card_le_card hbd_sub))
    have h2 : Fintype.card U ≤ 3 * (X.card + C.card) := by omega
    have h3 : p * Fintype.card U ≤ 3 * p * X.card + 3 * p * C.card := by
      calc p * Fintype.card U ≤ p * (3 * (X.card + C.card)) := Nat.mul_le_mul_left p h2
        _ = 3 * p * X.card + 3 * p * C.card := by ring
    have h4 : 3 * p * X.card ≤ 3 * q * C.card := by
      calc 3 * p * X.card = 3 * (p * X.card) := by ring
        _ ≤ 3 * (q * C.card) := Nat.mul_le_mul_left 3 h1
        _ = 3 * q * C.card := by ring
    have h5 : 3 * q * C.card + 3 * p * C.card = 3 * (p + q) * C.card := by ring
    omega
  rcases le_total A.card B.card with h | h
  · exact hside A B hsep h hB
  · exact hside B A (hsep.symm (fun _ _ hab => G.adj_symm hab)) h hA


/-! ## Section 7: kernel-verified concrete witnesses (kernel-verified by `decide`) -/

/-- Corner vertex table for the tetrahedron (`K_4`) triangulation (`4` vertices, `6` edges, `4` faces). -/
def tetrahedronSrc : Fin 4 × Fin 3 → Fin 4
  | (⟨0, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩) => ⟨1, by decide⟩
  | (⟨0, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨1, _⟩, ⟨1, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
  | (⟨2, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨2, _⟩, ⟨1, _⟩) => ⟨3, by decide⟩
  | (⟨2, _⟩, ⟨2, _⟩) => ⟨1, by decide⟩
  | (⟨3, _⟩, ⟨0, _⟩) => ⟨1, by decide⟩
  | (⟨3, _⟩, ⟨1, _⟩) => ⟨3, by decide⟩
  | (⟨3, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩

/-- Edge involution `α` for the tetrahedron (`K_4`) triangulation. -/
def tetrahedronAlpha : Fin 4 × Fin 3 → Fin 4 × Fin 3
  | (⟨0, _⟩, ⟨0, _⟩) => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | (⟨0, _⟩, ⟨1, _⟩) => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | (⟨0, _⟩, ⟨2, _⟩) => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | (⟨1, _⟩, ⟨0, _⟩) => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | (⟨1, _⟩, ⟨1, _⟩) => (⟨3, by decide⟩, ⟨1, by decide⟩)
  | (⟨1, _⟩, ⟨2, _⟩) => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | (⟨2, _⟩, ⟨0, _⟩) => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | (⟨2, _⟩, ⟨1, _⟩) => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | (⟨2, _⟩, ⟨2, _⟩) => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | (⟨3, _⟩, ⟨0, _⟩) => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | (⟨3, _⟩, ⟨1, _⟩) => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | (⟨3, _⟩, ⟨2, _⟩) => (⟨0, by decide⟩, ⟨1, by decide⟩)

/-- Canonical base dart at each vertex of the tetrahedron (`K_4`). -/
def tetrahedronVRoot : Fin 4 → Fin 4 × Fin 3
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨3, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)

/-- Rotation step index from `tetrahedronVRoot` around each vertex of the tetrahedron (`K_4`). -/
def tetrahedronVStep : Fin 4 × Fin 3 → ℕ
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 0
  | (⟨0, _⟩, ⟨2, _⟩) => 0
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 2
  | (⟨1, _⟩, ⟨2, _⟩) => 0
  | (⟨2, _⟩, ⟨0, _⟩) => 2
  | (⟨2, _⟩, ⟨1, _⟩) => 2
  | (⟨2, _⟩, ⟨2, _⟩) => 1
  | (⟨3, _⟩, ⟨0, _⟩) => 2
  | (⟨3, _⟩, ⟨1, _⟩) => 1
  | (⟨3, _⟩, ⟨2, _⟩) => 1

/-- Dart BFS distance from `(0, 0)` witnessing connectivity of the tetrahedron (`K_4`). -/
def tetrahedronDist : Fin 4 × Fin 3 → ℕ
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 2
  | (⟨0, _⟩, ⟨2, _⟩) => 2
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 3
  | (⟨1, _⟩, ⟨2, _⟩) => 2
  | (⟨2, _⟩, ⟨0, _⟩) => 1
  | (⟨2, _⟩, ⟨1, _⟩) => 3
  | (⟨2, _⟩, ⟨2, _⟩) => 1
  | (⟨3, _⟩, ⟨0, _⟩) => 2
  | (⟨3, _⟩, ⟨1, _⟩) => 3
  | (⟨3, _⟩, ⟨2, _⟩) => 3

/-- **Kernel-verified tetrahedron (`K_4`) triangulation** (`|V| = 4`, `|E| = 6`, `|F| = 4`,
Euler characteristic `4 - 6 + 4 = 2`), verified with `decide` (kernel-verified by `decide`). -/
def tetrahedronTriangulation : PlanarTriangulation (Fin 4) (Fin 4) (Fin 4 × Fin 3) :=
  PlanarTriangulation.ofTriples tetrahedronSrc tetrahedronAlpha tetrahedronVRoot tetrahedronVStep (0, 0) tetrahedronDist
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Corner vertex table for the octahedron triangulation (`6` vertices, `12` edges, `8` faces). -/
def octahedronSrc : Fin 8 × Fin 3 → Fin 6
  | (⟨0, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩) => ⟨1, by decide⟩
  | (⟨0, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨1, _⟩, ⟨1, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
  | (⟨2, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨2, _⟩, ⟨1, _⟩) => ⟨3, by decide⟩
  | (⟨2, _⟩, ⟨2, _⟩) => ⟨4, by decide⟩
  | (⟨3, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨3, _⟩, ⟨1, _⟩) => ⟨4, by decide⟩
  | (⟨3, _⟩, ⟨2, _⟩) => ⟨1, by decide⟩
  | (⟨4, _⟩, ⟨0, _⟩) => ⟨5, by decide⟩
  | (⟨4, _⟩, ⟨1, _⟩) => ⟨2, by decide⟩
  | (⟨4, _⟩, ⟨2, _⟩) => ⟨1, by decide⟩
  | (⟨5, _⟩, ⟨0, _⟩) => ⟨5, by decide⟩
  | (⟨5, _⟩, ⟨1, _⟩) => ⟨3, by decide⟩
  | (⟨5, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩
  | (⟨6, _⟩, ⟨0, _⟩) => ⟨5, by decide⟩
  | (⟨6, _⟩, ⟨1, _⟩) => ⟨4, by decide⟩
  | (⟨6, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
  | (⟨7, _⟩, ⟨0, _⟩) => ⟨5, by decide⟩
  | (⟨7, _⟩, ⟨1, _⟩) => ⟨1, by decide⟩
  | (⟨7, _⟩, ⟨2, _⟩) => ⟨4, by decide⟩

/-- Edge involution `α` for the octahedron triangulation. -/
def octahedronAlpha : Fin 8 × Fin 3 → Fin 8 × Fin 3
  | (⟨0, _⟩, ⟨0, _⟩) => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | (⟨0, _⟩, ⟨1, _⟩) => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | (⟨0, _⟩, ⟨2, _⟩) => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | (⟨1, _⟩, ⟨0, _⟩) => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | (⟨1, _⟩, ⟨1, _⟩) => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | (⟨1, _⟩, ⟨2, _⟩) => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | (⟨2, _⟩, ⟨0, _⟩) => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | (⟨2, _⟩, ⟨1, _⟩) => (⟨6, by decide⟩, ⟨1, by decide⟩)
  | (⟨2, _⟩, ⟨2, _⟩) => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | (⟨3, _⟩, ⟨0, _⟩) => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | (⟨3, _⟩, ⟨1, _⟩) => (⟨7, by decide⟩, ⟨1, by decide⟩)
  | (⟨3, _⟩, ⟨2, _⟩) => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | (⟨4, _⟩, ⟨0, _⟩) => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | (⟨4, _⟩, ⟨1, _⟩) => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | (⟨4, _⟩, ⟨2, _⟩) => (⟨7, by decide⟩, ⟨0, by decide⟩)
  | (⟨5, _⟩, ⟨0, _⟩) => (⟨6, by decide⟩, ⟨2, by decide⟩)
  | (⟨5, _⟩, ⟨1, _⟩) => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | (⟨5, _⟩, ⟨2, _⟩) => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | (⟨6, _⟩, ⟨0, _⟩) => (⟨7, by decide⟩, ⟨2, by decide⟩)
  | (⟨6, _⟩, ⟨1, _⟩) => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | (⟨6, _⟩, ⟨2, _⟩) => (⟨5, by decide⟩, ⟨0, by decide⟩)
  | (⟨7, _⟩, ⟨0, _⟩) => (⟨4, by decide⟩, ⟨2, by decide⟩)
  | (⟨7, _⟩, ⟨1, _⟩) => (⟨3, by decide⟩, ⟨1, by decide⟩)
  | (⟨7, _⟩, ⟨2, _⟩) => (⟨6, by decide⟩, ⟨0, by decide⟩)

/-- Canonical base dart at each vertex of the octahedron. -/
def octahedronVRoot : Fin 6 → Fin 8 × Fin 3
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨3, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨4, _⟩ => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | ⟨5, _⟩ => (⟨4, by decide⟩, ⟨0, by decide⟩)

/-- Rotation step index from `octahedronVRoot` around each vertex of the octahedron. -/
def octahedronVStep : Fin 8 × Fin 3 → ℕ
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 0
  | (⟨0, _⟩, ⟨2, _⟩) => 0
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 3
  | (⟨1, _⟩, ⟨2, _⟩) => 0
  | (⟨2, _⟩, ⟨0, _⟩) => 2
  | (⟨2, _⟩, ⟨1, _⟩) => 3
  | (⟨2, _⟩, ⟨2, _⟩) => 0
  | (⟨3, _⟩, ⟨0, _⟩) => 3
  | (⟨3, _⟩, ⟨1, _⟩) => 3
  | (⟨3, _⟩, ⟨2, _⟩) => 1
  | (⟨4, _⟩, ⟨0, _⟩) => 0
  | (⟨4, _⟩, ⟨1, _⟩) => 1
  | (⟨4, _⟩, ⟨2, _⟩) => 3
  | (⟨5, _⟩, ⟨0, _⟩) => 3
  | (⟨5, _⟩, ⟨1, _⟩) => 1
  | (⟨5, _⟩, ⟨2, _⟩) => 2
  | (⟨6, _⟩, ⟨0, _⟩) => 2
  | (⟨6, _⟩, ⟨1, _⟩) => 1
  | (⟨6, _⟩, ⟨2, _⟩) => 2
  | (⟨7, _⟩, ⟨0, _⟩) => 1
  | (⟨7, _⟩, ⟨1, _⟩) => 2
  | (⟨7, _⟩, ⟨2, _⟩) => 2

/-- Dart BFS distance from `(0, 0)` witnessing connectivity of the octahedron. -/
def octahedronDist : Fin 8 × Fin 3 → ℕ
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 2
  | (⟨0, _⟩, ⟨2, _⟩) => 2
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 3
  | (⟨1, _⟩, ⟨2, _⟩) => 3
  | (⟨2, _⟩, ⟨0, _⟩) => 2
  | (⟨2, _⟩, ⟨1, _⟩) => 4
  | (⟨2, _⟩, ⟨2, _⟩) => 2
  | (⟨3, _⟩, ⟨0, _⟩) => 1
  | (⟨3, _⟩, ⟨1, _⟩) => 3
  | (⟨3, _⟩, ⟨2, _⟩) => 1
  | (⟨4, _⟩, ⟨0, _⟩) => 5
  | (⟨4, _⟩, ⟨1, _⟩) => 3
  | (⟨4, _⟩, ⟨2, _⟩) => 3
  | (⟨5, _⟩, ⟨0, _⟩) => 6
  | (⟨5, _⟩, ⟨1, _⟩) => 4
  | (⟨5, _⟩, ⟨2, _⟩) => 4
  | (⟨6, _⟩, ⟨0, _⟩) => 5
  | (⟨6, _⟩, ⟨1, _⟩) => 3
  | (⟨6, _⟩, ⟨2, _⟩) => 5
  | (⟨7, _⟩, ⟨0, _⟩) => 4
  | (⟨7, _⟩, ⟨1, _⟩) => 2
  | (⟨7, _⟩, ⟨2, _⟩) => 4

/-- **Kernel-verified octahedron triangulation** (`|V| = 6`, `|E| = 12`, `|F| = 8`,
Euler characteristic `6 - 12 + 8 = 2`), verified with `decide` (kernel-verified by `decide`). -/
def octahedronTriangulation : PlanarTriangulation (Fin 6) (Fin 8) (Fin 8 × Fin 3) :=
  PlanarTriangulation.ofTriples octahedronSrc octahedronAlpha octahedronVRoot octahedronVStep (0, 0) octahedronDist
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Corner vertex table for the icosahedron triangulation (`12` vertices, `30` edges, `20` faces). -/
def icosahedronSrc : Fin 20 × Fin 3 → Fin 12
  | (⟨0, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩) => ⟨1, by decide⟩
  | (⟨0, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨1, _⟩, ⟨1, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
  | (⟨2, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨2, _⟩, ⟨1, _⟩) => ⟨3, by decide⟩
  | (⟨2, _⟩, ⟨2, _⟩) => ⟨4, by decide⟩
  | (⟨3, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨3, _⟩, ⟨1, _⟩) => ⟨4, by decide⟩
  | (⟨3, _⟩, ⟨2, _⟩) => ⟨5, by decide⟩
  | (⟨4, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
  | (⟨4, _⟩, ⟨1, _⟩) => ⟨5, by decide⟩
  | (⟨4, _⟩, ⟨2, _⟩) => ⟨1, by decide⟩
  | (⟨5, _⟩, ⟨0, _⟩) => ⟨1, by decide⟩
  | (⟨5, _⟩, ⟨1, _⟩) => ⟨6, by decide⟩
  | (⟨5, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩
  | (⟨6, _⟩, ⟨0, _⟩) => ⟨2, by decide⟩
  | (⟨6, _⟩, ⟨1, _⟩) => ⟨7, by decide⟩
  | (⟨6, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
  | (⟨7, _⟩, ⟨0, _⟩) => ⟨3, by decide⟩
  | (⟨7, _⟩, ⟨1, _⟩) => ⟨8, by decide⟩
  | (⟨7, _⟩, ⟨2, _⟩) => ⟨4, by decide⟩
  | (⟨8, _⟩, ⟨0, _⟩) => ⟨4, by decide⟩
  | (⟨8, _⟩, ⟨1, _⟩) => ⟨9, by decide⟩
  | (⟨8, _⟩, ⟨2, _⟩) => ⟨5, by decide⟩
  | (⟨9, _⟩, ⟨0, _⟩) => ⟨5, by decide⟩
  | (⟨9, _⟩, ⟨1, _⟩) => ⟨10, by decide⟩
  | (⟨9, _⟩, ⟨2, _⟩) => ⟨1, by decide⟩
  | (⟨10, _⟩, ⟨0, _⟩) => ⟨6, by decide⟩
  | (⟨10, _⟩, ⟨1, _⟩) => ⟨7, by decide⟩
  | (⟨10, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩
  | (⟨11, _⟩, ⟨0, _⟩) => ⟨7, by decide⟩
  | (⟨11, _⟩, ⟨1, _⟩) => ⟨8, by decide⟩
  | (⟨11, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
  | (⟨12, _⟩, ⟨0, _⟩) => ⟨8, by decide⟩
  | (⟨12, _⟩, ⟨1, _⟩) => ⟨9, by decide⟩
  | (⟨12, _⟩, ⟨2, _⟩) => ⟨4, by decide⟩
  | (⟨13, _⟩, ⟨0, _⟩) => ⟨9, by decide⟩
  | (⟨13, _⟩, ⟨1, _⟩) => ⟨10, by decide⟩
  | (⟨13, _⟩, ⟨2, _⟩) => ⟨5, by decide⟩
  | (⟨14, _⟩, ⟨0, _⟩) => ⟨10, by decide⟩
  | (⟨14, _⟩, ⟨1, _⟩) => ⟨6, by decide⟩
  | (⟨14, _⟩, ⟨2, _⟩) => ⟨1, by decide⟩
  | (⟨15, _⟩, ⟨0, _⟩) => ⟨11, by decide⟩
  | (⟨15, _⟩, ⟨1, _⟩) => ⟨7, by decide⟩
  | (⟨15, _⟩, ⟨2, _⟩) => ⟨6, by decide⟩
  | (⟨16, _⟩, ⟨0, _⟩) => ⟨11, by decide⟩
  | (⟨16, _⟩, ⟨1, _⟩) => ⟨8, by decide⟩
  | (⟨16, _⟩, ⟨2, _⟩) => ⟨7, by decide⟩
  | (⟨17, _⟩, ⟨0, _⟩) => ⟨11, by decide⟩
  | (⟨17, _⟩, ⟨1, _⟩) => ⟨9, by decide⟩
  | (⟨17, _⟩, ⟨2, _⟩) => ⟨8, by decide⟩
  | (⟨18, _⟩, ⟨0, _⟩) => ⟨11, by decide⟩
  | (⟨18, _⟩, ⟨1, _⟩) => ⟨10, by decide⟩
  | (⟨18, _⟩, ⟨2, _⟩) => ⟨9, by decide⟩
  | (⟨19, _⟩, ⟨0, _⟩) => ⟨11, by decide⟩
  | (⟨19, _⟩, ⟨1, _⟩) => ⟨6, by decide⟩
  | (⟨19, _⟩, ⟨2, _⟩) => ⟨10, by decide⟩
  | (⟨_ + 20, h⟩, _) => absurd h (by omega)

/-- Edge involution `α` for the icosahedron triangulation. -/
def icosahedronAlpha : Fin 20 × Fin 3 → Fin 20 × Fin 3
  | (⟨0, _⟩, ⟨0, _⟩) => (⟨4, by decide⟩, ⟨2, by decide⟩)
  | (⟨0, _⟩, ⟨1, _⟩) => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | (⟨0, _⟩, ⟨2, _⟩) => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | (⟨1, _⟩, ⟨0, _⟩) => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | (⟨1, _⟩, ⟨1, _⟩) => (⟨6, by decide⟩, ⟨2, by decide⟩)
  | (⟨1, _⟩, ⟨2, _⟩) => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | (⟨2, _⟩, ⟨0, _⟩) => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | (⟨2, _⟩, ⟨1, _⟩) => (⟨7, by decide⟩, ⟨2, by decide⟩)
  | (⟨2, _⟩, ⟨2, _⟩) => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | (⟨3, _⟩, ⟨0, _⟩) => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | (⟨3, _⟩, ⟨1, _⟩) => (⟨8, by decide⟩, ⟨2, by decide⟩)
  | (⟨3, _⟩, ⟨2, _⟩) => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | (⟨4, _⟩, ⟨0, _⟩) => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | (⟨4, _⟩, ⟨1, _⟩) => (⟨9, by decide⟩, ⟨2, by decide⟩)
  | (⟨4, _⟩, ⟨2, _⟩) => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | (⟨5, _⟩, ⟨0, _⟩) => (⟨14, by decide⟩, ⟨1, by decide⟩)
  | (⟨5, _⟩, ⟨1, _⟩) => (⟨10, by decide⟩, ⟨2, by decide⟩)
  | (⟨5, _⟩, ⟨2, _⟩) => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | (⟨6, _⟩, ⟨0, _⟩) => (⟨10, by decide⟩, ⟨1, by decide⟩)
  | (⟨6, _⟩, ⟨1, _⟩) => (⟨11, by decide⟩, ⟨2, by decide⟩)
  | (⟨6, _⟩, ⟨2, _⟩) => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | (⟨7, _⟩, ⟨0, _⟩) => (⟨11, by decide⟩, ⟨1, by decide⟩)
  | (⟨7, _⟩, ⟨1, _⟩) => (⟨12, by decide⟩, ⟨2, by decide⟩)
  | (⟨7, _⟩, ⟨2, _⟩) => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | (⟨8, _⟩, ⟨0, _⟩) => (⟨12, by decide⟩, ⟨1, by decide⟩)
  | (⟨8, _⟩, ⟨1, _⟩) => (⟨13, by decide⟩, ⟨2, by decide⟩)
  | (⟨8, _⟩, ⟨2, _⟩) => (⟨3, by decide⟩, ⟨1, by decide⟩)
  | (⟨9, _⟩, ⟨0, _⟩) => (⟨13, by decide⟩, ⟨1, by decide⟩)
  | (⟨9, _⟩, ⟨1, _⟩) => (⟨14, by decide⟩, ⟨2, by decide⟩)
  | (⟨9, _⟩, ⟨2, _⟩) => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | (⟨10, _⟩, ⟨0, _⟩) => (⟨15, by decide⟩, ⟨1, by decide⟩)
  | (⟨10, _⟩, ⟨1, _⟩) => (⟨6, by decide⟩, ⟨0, by decide⟩)
  | (⟨10, _⟩, ⟨2, _⟩) => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | (⟨11, _⟩, ⟨0, _⟩) => (⟨16, by decide⟩, ⟨1, by decide⟩)
  | (⟨11, _⟩, ⟨1, _⟩) => (⟨7, by decide⟩, ⟨0, by decide⟩)
  | (⟨11, _⟩, ⟨2, _⟩) => (⟨6, by decide⟩, ⟨1, by decide⟩)
  | (⟨12, _⟩, ⟨0, _⟩) => (⟨17, by decide⟩, ⟨1, by decide⟩)
  | (⟨12, _⟩, ⟨1, _⟩) => (⟨8, by decide⟩, ⟨0, by decide⟩)
  | (⟨12, _⟩, ⟨2, _⟩) => (⟨7, by decide⟩, ⟨1, by decide⟩)
  | (⟨13, _⟩, ⟨0, _⟩) => (⟨18, by decide⟩, ⟨1, by decide⟩)
  | (⟨13, _⟩, ⟨1, _⟩) => (⟨9, by decide⟩, ⟨0, by decide⟩)
  | (⟨13, _⟩, ⟨2, _⟩) => (⟨8, by decide⟩, ⟨1, by decide⟩)
  | (⟨14, _⟩, ⟨0, _⟩) => (⟨19, by decide⟩, ⟨1, by decide⟩)
  | (⟨14, _⟩, ⟨1, _⟩) => (⟨5, by decide⟩, ⟨0, by decide⟩)
  | (⟨14, _⟩, ⟨2, _⟩) => (⟨9, by decide⟩, ⟨1, by decide⟩)
  | (⟨15, _⟩, ⟨0, _⟩) => (⟨16, by decide⟩, ⟨2, by decide⟩)
  | (⟨15, _⟩, ⟨1, _⟩) => (⟨10, by decide⟩, ⟨0, by decide⟩)
  | (⟨15, _⟩, ⟨2, _⟩) => (⟨19, by decide⟩, ⟨0, by decide⟩)
  | (⟨16, _⟩, ⟨0, _⟩) => (⟨17, by decide⟩, ⟨2, by decide⟩)
  | (⟨16, _⟩, ⟨1, _⟩) => (⟨11, by decide⟩, ⟨0, by decide⟩)
  | (⟨16, _⟩, ⟨2, _⟩) => (⟨15, by decide⟩, ⟨0, by decide⟩)
  | (⟨17, _⟩, ⟨0, _⟩) => (⟨18, by decide⟩, ⟨2, by decide⟩)
  | (⟨17, _⟩, ⟨1, _⟩) => (⟨12, by decide⟩, ⟨0, by decide⟩)
  | (⟨17, _⟩, ⟨2, _⟩) => (⟨16, by decide⟩, ⟨0, by decide⟩)
  | (⟨18, _⟩, ⟨0, _⟩) => (⟨19, by decide⟩, ⟨2, by decide⟩)
  | (⟨18, _⟩, ⟨1, _⟩) => (⟨13, by decide⟩, ⟨0, by decide⟩)
  | (⟨18, _⟩, ⟨2, _⟩) => (⟨17, by decide⟩, ⟨0, by decide⟩)
  | (⟨19, _⟩, ⟨0, _⟩) => (⟨15, by decide⟩, ⟨2, by decide⟩)
  | (⟨19, _⟩, ⟨1, _⟩) => (⟨14, by decide⟩, ⟨0, by decide⟩)
  | (⟨19, _⟩, ⟨2, _⟩) => (⟨18, by decide⟩, ⟨0, by decide⟩)
  | (⟨_ + 20, h⟩, _) => absurd h (by omega)

/-- Canonical base dart at each vertex of the icosahedron. -/
def icosahedronVRoot : Fin 12 → Fin 20 × Fin 3
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨3, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨4, _⟩ => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | ⟨5, _⟩ => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | ⟨6, _⟩ => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | ⟨7, _⟩ => (⟨6, by decide⟩, ⟨1, by decide⟩)
  | ⟨8, _⟩ => (⟨7, by decide⟩, ⟨1, by decide⟩)
  | ⟨9, _⟩ => (⟨8, by decide⟩, ⟨1, by decide⟩)
  | ⟨10, _⟩ => (⟨9, by decide⟩, ⟨1, by decide⟩)
  | ⟨11, _⟩ => (⟨15, by decide⟩, ⟨0, by decide⟩)

/-- Rotation step index from `icosahedronVRoot` around each vertex of the icosahedron. -/
def icosahedronVStep : Fin 20 × Fin 3 → ℕ
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 0
  | (⟨0, _⟩, ⟨2, _⟩) => 0
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 4
  | (⟨1, _⟩, ⟨2, _⟩) => 0
  | (⟨2, _⟩, ⟨0, _⟩) => 2
  | (⟨2, _⟩, ⟨1, _⟩) => 4
  | (⟨2, _⟩, ⟨2, _⟩) => 0
  | (⟨3, _⟩, ⟨0, _⟩) => 3
  | (⟨3, _⟩, ⟨1, _⟩) => 4
  | (⟨3, _⟩, ⟨2, _⟩) => 0
  | (⟨4, _⟩, ⟨0, _⟩) => 4
  | (⟨4, _⟩, ⟨1, _⟩) => 4
  | (⟨4, _⟩, ⟨2, _⟩) => 1
  | (⟨5, _⟩, ⟨0, _⟩) => 4
  | (⟨5, _⟩, ⟨1, _⟩) => 0
  | (⟨5, _⟩, ⟨2, _⟩) => 1
  | (⟨6, _⟩, ⟨0, _⟩) => 3
  | (⟨6, _⟩, ⟨1, _⟩) => 0
  | (⟨6, _⟩, ⟨2, _⟩) => 1
  | (⟨7, _⟩, ⟨0, _⟩) => 3
  | (⟨7, _⟩, ⟨1, _⟩) => 0
  | (⟨7, _⟩, ⟨2, _⟩) => 1
  | (⟨8, _⟩, ⟨0, _⟩) => 3
  | (⟨8, _⟩, ⟨1, _⟩) => 0
  | (⟨8, _⟩, ⟨2, _⟩) => 1
  | (⟨9, _⟩, ⟨0, _⟩) => 3
  | (⟨9, _⟩, ⟨1, _⟩) => 0
  | (⟨9, _⟩, ⟨2, _⟩) => 2
  | (⟨10, _⟩, ⟨0, _⟩) => 4
  | (⟨10, _⟩, ⟨1, _⟩) => 1
  | (⟨10, _⟩, ⟨2, _⟩) => 2
  | (⟨11, _⟩, ⟨0, _⟩) => 4
  | (⟨11, _⟩, ⟨1, _⟩) => 1
  | (⟨11, _⟩, ⟨2, _⟩) => 2
  | (⟨12, _⟩, ⟨0, _⟩) => 4
  | (⟨12, _⟩, ⟨1, _⟩) => 1
  | (⟨12, _⟩, ⟨2, _⟩) => 2
  | (⟨13, _⟩, ⟨0, _⟩) => 4
  | (⟨13, _⟩, ⟨1, _⟩) => 1
  | (⟨13, _⟩, ⟨2, _⟩) => 2
  | (⟨14, _⟩, ⟨0, _⟩) => 4
  | (⟨14, _⟩, ⟨1, _⟩) => 1
  | (⟨14, _⟩, ⟨2, _⟩) => 3
  | (⟨15, _⟩, ⟨0, _⟩) => 0
  | (⟨15, _⟩, ⟨1, _⟩) => 2
  | (⟨15, _⟩, ⟨2, _⟩) => 3
  | (⟨16, _⟩, ⟨0, _⟩) => 4
  | (⟨16, _⟩, ⟨1, _⟩) => 2
  | (⟨16, _⟩, ⟨2, _⟩) => 3
  | (⟨17, _⟩, ⟨0, _⟩) => 3
  | (⟨17, _⟩, ⟨1, _⟩) => 2
  | (⟨17, _⟩, ⟨2, _⟩) => 3
  | (⟨18, _⟩, ⟨0, _⟩) => 2
  | (⟨18, _⟩, ⟨1, _⟩) => 2
  | (⟨18, _⟩, ⟨2, _⟩) => 3
  | (⟨19, _⟩, ⟨0, _⟩) => 1
  | (⟨19, _⟩, ⟨1, _⟩) => 2
  | (⟨19, _⟩, ⟨2, _⟩) => 3
  | (⟨_ + 20, h⟩, _) => absurd h (by omega)

/-- Dart BFS distance from `(0, 0)` witnessing connectivity of the icosahedron. -/
def icosahedronDist : Fin 20 × Fin 3 → ℕ
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 2
  | (⟨0, _⟩, ⟨2, _⟩) => 2
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 3
  | (⟨1, _⟩, ⟨2, _⟩) => 3
  | (⟨2, _⟩, ⟨0, _⟩) => 2
  | (⟨2, _⟩, ⟨1, _⟩) => 4
  | (⟨2, _⟩, ⟨2, _⟩) => 3
  | (⟨3, _⟩, ⟨0, _⟩) => 2
  | (⟨3, _⟩, ⟨1, _⟩) => 4
  | (⟨3, _⟩, ⟨2, _⟩) => 2
  | (⟨4, _⟩, ⟨0, _⟩) => 1
  | (⟨4, _⟩, ⟨1, _⟩) => 3
  | (⟨4, _⟩, ⟨2, _⟩) => 1
  | (⟨5, _⟩, ⟨0, _⟩) => 3
  | (⟨5, _⟩, ⟨1, _⟩) => 5
  | (⟨5, _⟩, ⟨2, _⟩) => 3
  | (⟨6, _⟩, ⟨0, _⟩) => 4
  | (⟨6, _⟩, ⟨1, _⟩) => 6
  | (⟨6, _⟩, ⟨2, _⟩) => 4
  | (⟨7, _⟩, ⟨0, _⟩) => 5
  | (⟨7, _⟩, ⟨1, _⟩) => 6
  | (⟨7, _⟩, ⟨2, _⟩) => 4
  | (⟨8, _⟩, ⟨0, _⟩) => 5
  | (⟨8, _⟩, ⟨1, _⟩) => 5
  | (⟨8, _⟩, ⟨2, _⟩) => 3
  | (⟨9, _⟩, ⟨0, _⟩) => 4
  | (⟨9, _⟩, ⟨1, _⟩) => 4
  | (⟨9, _⟩, ⟨2, _⟩) => 2
  | (⟨10, _⟩, ⟨0, _⟩) => 6
  | (⟨10, _⟩, ⟨1, _⟩) => 5
  | (⟨10, _⟩, ⟨2, _⟩) => 4
  | (⟨11, _⟩, ⟨0, _⟩) => 7
  | (⟨11, _⟩, ⟨1, _⟩) => 6
  | (⟨11, _⟩, ⟨2, _⟩) => 5
  | (⟨12, _⟩, ⟨0, _⟩) => 7
  | (⟨12, _⟩, ⟨1, _⟩) => 6
  | (⟨12, _⟩, ⟨2, _⟩) => 5
  | (⟨13, _⟩, ⟨0, _⟩) => 6
  | (⟨13, _⟩, ⟨1, _⟩) => 5
  | (⟨13, _⟩, ⟨2, _⟩) => 4
  | (⟨14, _⟩, ⟨0, _⟩) => 5
  | (⟨14, _⟩, ⟨1, _⟩) => 4
  | (⟨14, _⟩, ⟨2, _⟩) => 3
  | (⟨15, _⟩, ⟨0, _⟩) => 8
  | (⟨15, _⟩, ⟨1, _⟩) => 6
  | (⟨15, _⟩, ⟨2, _⟩) => 6
  | (⟨16, _⟩, ⟨0, _⟩) => 9
  | (⟨16, _⟩, ⟨1, _⟩) => 7
  | (⟨16, _⟩, ⟨2, _⟩) => 7
  | (⟨17, _⟩, ⟨0, _⟩) => 8
  | (⟨17, _⟩, ⟨1, _⟩) => 7
  | (⟨17, _⟩, ⟨2, _⟩) => 8
  | (⟨18, _⟩, ⟨0, _⟩) => 7
  | (⟨18, _⟩, ⟨1, _⟩) => 6
  | (⟨18, _⟩, ⟨2, _⟩) => 7
  | (⟨19, _⟩, ⟨0, _⟩) => 7
  | (⟨19, _⟩, ⟨1, _⟩) => 5
  | (⟨19, _⟩, ⟨2, _⟩) => 6
  | (⟨_ + 20, h⟩, _) => absurd h (by omega)

/-- **Kernel-verified icosahedron triangulation** (`|V| = 12`, `|E| = 30`, `|F| = 20`,
Euler characteristic `12 - 30 + 20 = 2`), verified with `decide` (kernel-verified by `decide`). -/
def icosahedronTriangulation : PlanarTriangulation (Fin 12) (Fin 20) (Fin 20 × Fin 3) :=
  PlanarTriangulation.ofTriples icosahedronSrc icosahedronAlpha icosahedronVRoot icosahedronVStep (0, 0) icosahedronDist
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


/-- Summary counts for the tetrahedron `K_4` witness (`|V| = 4`, `|D| = 12` i.e. `6` edges,
`|F| = 4`, Euler `4 - 6 + 4 = 2`, and `IsPlanarGraph`). -/
theorem tetrahedron_witness_summary :
    Fintype.card (Fin 4) = 4 ∧ Fintype.card (Fin 4 × Fin 3) = 12 ∧
    Fintype.card (Fin 4) + 4 = 2 * Fintype.card (Fin 4) ∧
    IsPlanarGraph tetrahedronTriangulation.toSimpleGraph :=
  ⟨by decide, by decide, tetrahedronTriangulation.card_faces,
    tetrahedronTriangulation.isPlanarGraph⟩

/-- Summary counts for the octahedron witness (`|V| = 6`, `|D| = 24` i.e. `12` edges, `|F| = 8`,
Euler `6 - 12 + 8 = 2`, and `IsPlanarGraph`). -/
theorem octahedron_witness_summary :
    Fintype.card (Fin 6) = 6 ∧ Fintype.card (Fin 8 × Fin 3) = 24 ∧
    Fintype.card (Fin 8) = 8 ∧
    2 * Fintype.card (Fin 6) + 2 * Fintype.card (Fin 8) = Fintype.card (Fin 8 × Fin 3) + 4 ∧
    IsPlanarGraph octahedronTriangulation.toSimpleGraph :=
  ⟨by decide, by decide, by decide, octahedronTriangulation.euler,
    octahedronTriangulation.isPlanarGraph⟩

/-- Summary counts for the icosahedron witness (`|V| = 12`, `|D| = 60` i.e. `30` edges, `|F| = 20`,
Euler `12 - 30 + 20 = 2`, and `IsPlanarGraph`). -/
theorem icosahedron_witness_summary :
    Fintype.card (Fin 12) = 12 ∧ Fintype.card (Fin 20 × Fin 3) = 60 ∧
    Fintype.card (Fin 20) = 20 ∧
    2 * Fintype.card (Fin 12) + 2 * Fintype.card (Fin 20) = Fintype.card (Fin 20 × Fin 3) + 4 ∧
    IsPlanarGraph icosahedronTriangulation.toSimpleGraph :=
  ⟨by decide, by decide, by decide, icosahedronTriangulation.euler,
    icosahedronTriangulation.isPlanarGraph⟩

/-- Concrete balanced separator witness for the `3 × 3` grid (`n = 9`): the middle row
`C = {(1, 0), (1, 1), (1, 2)}` separates the top row `A` (`|A| = 3 ≤ 6`) from the bottom row `B`
(`|B| = 3 ≤ 6`) with `|C| = 3` (and `|C|² = 9 ≤ 72 = 8 * 9`), matching both the `O(√n)` upper
bound and the `Ω(√n)` grid lower bound `3 ≤ 3 * |C|`. -/
theorem grid3x3_separator_witness :
    ∃ A B C : Finset (Fin 3 × Fin 3),
      IsSeparation (gridGraph 3).Adj A B C ∧
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧
      3 * A.card ≤ 2 * 9 ∧ 3 * B.card ≤ 2 * 9 ∧ C.card ^ 2 ≤ 8 * 9 := by
  let A : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 = 0)
  let B : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 = 2)
  let C : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 = 1)
  have hsep : IsSeparation (gridGraph 3).Adj A B C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro p ha hb
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      rw [h1] at h2; exact absurd h2 (by decide)
    · rw [Finset.disjoint_left]; intro p ha hc
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hc).2
      rw [h1] at h2; exact absurd h2 (by decide)
    · rw [Finset.disjoint_left]; intro p hb hc
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := (Finset.mem_filter.mp hc).2
      rw [h1] at h2; exact absurd h2 (by decide)
    · ext ⟨r, c⟩
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases r <;> simp
    · intro a ha b hb hab
      have h1 : a.1 = 0 := (Finset.mem_filter.mp ha).2
      have h2 : b.1 = 2 := (Finset.mem_filter.mp hb).2
      rcases hab with ⟨hr, _⟩ | ⟨_, h | h⟩
      · rw [h1, h2] at hr; exact absurd hr (by decide)
      · rw [h1, h2] at h; simp at h
      · rw [h1, h2] at h; simp at h
  have hA : A.card = 3 := by decide
  have hB : B.card = 3 := by decide
  have hC : C.card = 3 := by decide
  exact ⟨A, B, C, hsep, hA, hB, hC, by omega, by omega, by rw [hC]; norm_num⟩

end PNP.LT79
