/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT79CombinatorialPlanarMapCore
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fundamental-Cycle Separators and Breadth-First Level Cuts (Lipton–Tarjan 1979)

Core separation engines for Richard J. Lipton and Robert Endre Tarjan, *A Separator Theorem for
Planar Graphs* (*SIAM J. Appl. Math.* **36**(2):177–189, April 1979, `doi:10.1137/0136016`):

1. **Dual-Tree Children Counting (`Section 1`):** Every face of a triangulation has at most three
   dual children in the cotree (`card_children_le`), and at most two if it is not the root face.
2. **Lipton–Tarjan Lemma 2 — Bounded-Radius Fundamental-Cycle Separator (`Section 2`):**
   - `lt79_cycle_separator`: walking to the deepest face of the dual spanning tree whose subtree
     weighs strictly more than `2/3` yields a fundamental-cycle separation `(A, B, C)` with
     `w(A) ≤ 2/3`, `w(B) ≤ 2/3`, and `C ⊆ T.anc u ∪ T.anc v`.
   - `lt79_radius_r_separator`: when the spanning tree `T` has radius at most `r`, the separator
     satisfies `|C| ≤ 2 r + 1`.
3. **BFS Level-Cutting Pigeonhole Lemma (`Section 3`):**
   - `exists_thin_level`, `lt79_bfs_level_cut`, `lt79_bfs_level_cut_combined`, and
     `lt79_bfs_level_cut_thin`: choosing cut levels `l₀ ≤ l₁ < l₂` around any level `l₁` yields
     `(|L(l₀)| + |L(l₂)| + 2 (l₂ - l₀ - 1))² ≤ 8 |S|`, in particular
     `|L(l₀)| + |L(l₂)| ≤ 2 √(2 |S|)` and strip depth `l₂ - l₀ - 1 ≤ √(2 |S|)`.
4. **Weighted and Unweighted Median Levels (`Section 4`):** `exists_weighted_median_level` and
   `exists_unweighted_median_level` select the median BFS level `l₁`.
-/

namespace PNP.LT79

variable {V F D : Type} [Fintype V] [Fintype F] [Fintype D]

/-! ## Section 1: weights of complements and children of a dual face -/

/-- The weight outside a set equals the total weight minus the weight of the set. -/
theorem sum_ite_notMem [DecidableEq V] (w : V → ℚ) (Y : Finset V) :
    ∑ x, (if x ∈ Y then 0 else w x) = (∑ x, w x) - wt w Y := by
  have h : ∀ x, (if x ∈ Y then 0 else w x) = w x - (if x ∈ Y then w x else 0) := by
    intro x; split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

namespace Cotree

variable {M : PlanarMap V F D} {T : RootedSpanningTree M} (K : Cotree T) [DecidableEq F]

/-- A face strictly below `f` in the dual tree lies below some dual child of `f`. -/
theorem exists_child_of_inSub {f g : F} (h : K.InSub f g) (hne : g ≠ f) :
    ∃ c, c ≠ K.rootFace ∧ K.par c = f ∧ K.InSub c g := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing g with
  | zero => exact absurd hk hne
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    by_cases hpg : K.par g = f
    · refine ⟨g, ?_, hpg, K.inSub_self g⟩
      rintro rfl
      rw [K.par_root] at hpg
      exact hne hpg
    · obtain ⟨c, hc, hcf, j, hj⟩ := ih hpg hk
      exact ⟨c, hc, hcf, j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

end Cotree

/-! ## Section 2: the fundamental-cycle separator (Lemma 2 of Lipton–Tarjan) -/

/-- **A face of a triangulation has at most three dual children**, and at most two if it is not
the root face (one of its three darts is then its own dual parent dart). -/
theorem card_children_le [DecidableEq V] [DecidableEq F] [DecidableEq D]
    (M : PlanarTriangulation V F D) {T : RootedSpanningTree M.toPlanarMap} (K : Cotree T) (f : F) :
    (Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f)).card +
      (if f = K.rootFace then 0 else 1) ≤ 3 := by
  have hinj : Set.InjOn (fun c => M.α (K.parentDart c))
      (Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f) : Finset F) := by
    intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have h' : K.parentDart c = K.parentDart c' := M.toPlanarMap.α_injective h
    rw [← K.face_parentDart c hc.1, h', K.face_parentDart c' hc'.1]
  have hface : ∀ c, c ≠ K.rootFace ∧ K.par c = f → M.face (M.α (K.parentDart c)) = f := by
    rintro c ⟨hc, hpar⟩
    rw [← K.par_of_ne hc, hpar]
  by_cases hf : f = K.rootFace
  · subst hf
    simp only [↓reduceIte, add_zero]
    rw [← M.card_face_fiber K.rootFace]
    refine Finset.card_le_card_of_injOn _ ?_ hinj
    intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    exact hface c hc
  · simp only [hf, ↓reduceIte]
    have hmem : K.parentDart f ∈ Finset.univ.filter (fun d => M.face d = f) := by
      simp [K.face_parentDart f hf]
    have hcard : ((Finset.univ.filter (fun d => M.face d = f)).erase (K.parentDart f)).card = 2 := by
      rw [Finset.card_erase_of_mem hmem, M.card_face_fiber f]
    have : (Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f)).card ≤ 2 := by
      rw [← hcard]
      refine Finset.card_le_card_of_injOn _ ?_ hinj
      intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_erase, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨hface c hc, ?_⟩
      have hfc : f ≠ c := by
        rintro rfl
        have h1 := K.depth_par f
        have h2 := K.depth_parent f hf
        rw [hc.2] at h1
        omega
      exact fun h => (K.parentDart_ne_of_ne hc.1 hf hfc).2 h.symm
    omega

/-- **Fundamental-cycle separator** (the engine of Lemma 2 of Lipton–Tarjan 1979). Let `M` be a
planar triangulation with any rooted spanning tree `T`, and let `w` be nonnegative vertex weights
of total at most `1`. Then there are vertices `u`, `v` and a vertex separation `(A, B, C)` with
no edge between `A` and `B`, `w(A) ≤ 2/3`, `w(B) ≤ 2/3`, and `C` contained in the union of the
two tree paths from `u` and from `v` to the root (which contains the fundamental cycle of a
non-tree edge `u v`).

The proof walks down the dual tree: start at the root face, and as long as the dual subtree below
the current face strictly contains more than `2/3` of the weight, move to a child. At the deepest
face `f` whose subtree is still heavier than `2/3`, one of the at most three children `c` works:
the subtree below `c` has inside weight at most `2/3` by the choice of `f`, and if the outside
weight exceeded `2/3` for every child, then, since every vertex strictly inside the subtree of
`f` touches the subtree of some child (a vertex of a triangulation never sees a single face), the
total weight would exceed `1`. -/
theorem lt79_cycle_separator [DecidableEq V] [DecidableEq F] [DecidableEq D]
    (M : PlanarTriangulation V F D) (T : RootedSpanningTree M.toPlanarMap)
    (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v ≤ 1) :
    ∃ (u v : V) (A B C : Finset V), IsSeparation M.Adj A B C ∧ wt w A ≤ 2 / 3 ∧
      wt w B ≤ 2 / 3 ∧ C ⊆ T.anc u ∪ T.anc v := by
  by_cases htot : ∑ v, w v ≤ 2 / 3
  · exact ⟨T.root, T.root, Finset.univ, ∅, ∅, ⟨by simp, by simp, by simp, by simp, by simp⟩,
      htot, by rw [wt, Finset.sum_empty]; norm_num, by simp⟩
  have htot' : 2 / 3 < ∑ v, w v := lt_of_not_ge htot
  obtain ⟨d₀, -⟩ := M.src_surj T.root
  obtain ⟨K, -⟩ := T.exists_cotree (M.face d₀)
  have hIroot : wt w (M.inner (K.InSub K.rootFace)) = ∑ v, w v := by
    have : M.inner (K.InSub K.rootFace) = Finset.univ := by
      ext x; simp [PlanarMap.mem_inner, K.inSub_root]
    rw [this]; rfl
  obtain ⟨f, hf, hfmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun f => 2 / 3 < wt w (M.inner (K.InSub f)))) K.depth
    ⟨K.rootFace, by simp [hIroot, htot']⟩
  have hfI : 2 / 3 < wt w (M.inner (K.InSub f)) := (Finset.mem_filter.mp hf).2
  have hchildI : ∀ c, c ≠ K.rootFace → K.par c = f → wt w (M.inner (K.InSub c)) ≤ 2 / 3 := by
    intro c hc hpar
    by_contra h
    have := hfmax c (by simpa using lt_of_not_ge h)
    have hd := K.depth_parent c hc
    rw [← K.par_of_ne hc, hpar] at hd
    omega
  have hclaim : ∃ c, (c ≠ K.rootFace ∧ K.par c = f) ∧ wt w (M.outer (K.InSub c)) ≤ 2 / 3 := by
    by_contra hcon
    have hO : ∀ c ∈ Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f),
        2 / 3 < wt w (M.outer (K.InSub c)) := by
      intro c hc
      by_contra h
      exact hcon ⟨c, (Finset.mem_filter.mp hc).2, le_of_not_gt h⟩
    have hcover : ∀ x, x ∉ M.inner (K.InSub f) ∨
        ∃ c ∈ Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f),
          x ∉ M.outer (K.InSub c) := by
      intro x
      by_cases hx : x ∈ M.inner (K.InSub f)
      · right
        obtain ⟨d, hdx, hdf⟩ := M.exists_dart_face_ne x f
        obtain ⟨c, hc, hcf, hcg⟩ :=
          K.exists_child_of_inSub (M.toPlanarMap.mem_inner.mp hx d hdx) hdf
        exact ⟨c, by simp [hc, hcf], fun hout => M.toPlanarMap.mem_outer.mp hout d hdx hcg⟩
      · exact Or.inl hx
    have hpt : ∀ x, w x ≤ (if x ∈ M.inner (K.InSub f) then 0 else w x) +
        ∑ c ∈ Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f),
          (if x ∈ M.outer (K.InSub c) then 0 else w x) := by
      intro x
      have hnn : ∀ c ∈ Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f),
          (0 : ℚ) ≤ (if x ∈ M.outer (K.InSub c) then 0 else w x) := by
        intro c _; split_ifs
        · exact le_refl _
        · exact hw x
      rcases hcover x with h | ⟨c, hc, h⟩
      · simp only [h, ↓reduceIte]
        linarith [Finset.sum_nonneg hnn]
      · have h1 := Finset.single_le_sum hnn hc
        simp only [h, ↓reduceIte] at h1
        have h2 : (0 : ℚ) ≤ (if x ∈ M.inner (K.InSub f) then 0 else w x) := by
          split_ifs
          · exact le_refl _
          · exact hw x
        linarith
    have hsumineq : ∑ x, w x ≤ ((∑ x, w x) - wt w (M.inner (K.InSub f))) +
        ∑ c ∈ Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f),
          ((∑ x, w x) - wt w (M.outer (K.InSub c))) := by
      have h1 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpt x)
      rw [Finset.sum_add_distrib, Finset.sum_comm, sum_ite_notMem] at h1
      simpa only [sum_ite_notMem] using h1
    have hcard := card_children_le M K f
    have hpos : 0 < (∑ x, w x) - 2 / 3 := by linarith
    by_cases hfr : f = K.rootFace
    · have hIf : wt w (M.inner (K.InSub f)) = ∑ v, w v := by rw [hfr]; exact hIroot
      rw [hIf, sub_self, zero_add] at hsumineq
      rcases Finset.eq_empty_or_nonempty
        (Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f)) with hemp | hne
      · rw [hemp, Finset.sum_empty] at hsumineq
        linarith
      · have h2 := Finset.sum_lt_sum_of_nonempty hne
          (fun c hc => show (∑ x, w x) - wt w (M.outer (K.InSub c)) < (∑ x, w x) - 2 / 3 by
            linarith [hO c hc])
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have h3 : ((Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f)).card : ℚ) ≤ 3 := by
          exact_mod_cast le_trans (Nat.le_add_right _ _) hcard
        have h4 := mul_le_mul_of_nonneg_right h3 hpos.le
        linarith
    · simp only [hfr, ↓reduceIte] at hcard
      have h2 := Finset.sum_le_sum
        (fun c hc => show (∑ x, w x) - wt w (M.outer (K.InSub c)) ≤ (∑ x, w x) - 2 / 3 by
          linarith [hO c hc])
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : ((Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f)).card : ℚ) ≤ 2 := by
        have : (Finset.univ.filter (fun c => c ≠ K.rootFace ∧ K.par c = f)).card ≤ 2 := by omega
        exact_mod_cast this
      have h4 := mul_le_mul_of_nonneg_right h3 hpos.le
      linarith
  obtain ⟨c, ⟨hcr, hcpar⟩, hO⟩ := hclaim
  refine ⟨M.src (K.parentDart c), M.tgt (K.parentDart c), M.inner (K.InSub c),
    M.outer (K.InSub c), M.frontier (K.InSub c), M.toPlanarMap.isSeparation_inner_outer _,
    hchildI c hcr hcpar, hO, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := M.toPlanarMap.mem_frontier hx
  exact K.boundary_subset_anc x h1 h2

/-- **Lipton–Tarjan Lemma 2 (bounded-radius separator).** Let `M` be a vertex-weighted planar
triangulation (nonnegative weights of total at most `1`) with a spanning tree `T` of radius at
most `r`. Then the vertices can be partitioned into `A`, `B`, `C` with no edge between `A` and
`B`, `w(A) ≤ 2/3`, `w(B) ≤ 2/3`, and `|C| ≤ 2 r + 1`. -/
theorem lt79_radius_r_separator [DecidableEq V] [DecidableEq F] [DecidableEq D]
    (M : PlanarTriangulation V F D) (T : RootedSpanningTree M.toPlanarMap) (r : ℕ)
    (hr : ∀ v, T.depth v ≤ r) (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v ≤ 1) :
    ∃ A B C : Finset V, IsSeparation M.Adj A B C ∧ wt w A ≤ 2 / 3 ∧ wt w B ≤ 2 / 3 ∧
      C.card ≤ 2 * r + 1 := by
  obtain ⟨u, v, A, B, C, hsep, hA, hB, hC⟩ := lt79_cycle_separator M T w hw hsum
  refine ⟨A, B, C, hsep, hA, hB, ?_⟩
  have h1 := Finset.card_le_card hC
  have h2 := Finset.card_union_add_card_inter (T.anc u) (T.anc v)
  have h3 : 0 < (T.anc u ∩ T.anc v).card :=
    Finset.card_pos.mpr ⟨T.root, Finset.mem_inter.mpr ⟨T.root_mem_anc u, T.root_mem_anc v⟩⟩
  have h4 := T.card_anc_le u
  have h5 := T.card_anc_le v
  have h6 := hr u
  have h7 := hr v
  omega

/-! ## Section 3: thin breadth-first levels (pigeonhole) -/

/-- The sum of the first `n` odd numbers is `n²`. -/
theorem sum_range_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Thin-level pigeonhole.** If every partial sum of the level sizes `g 0, g 1, …` is at most
`K`, then some level `j` satisfies `(g j + 2 j)² ≤ 4 K`, i.e. `g j + 2 j ≤ 2 √K`. Otherwise the
first `⌊√K⌋ + 1` levels would have sizes at least `2⌊√K⌋ + 1, 2⌊√K⌋ - 1, …, 1`, which already add
up to `(⌊√K⌋ + 1)² > K`. -/
theorem exists_thin_level (g : ℕ → ℕ) (K : ℕ) (hg : ∀ m, ∑ j ∈ Finset.range m, g j ≤ K) :
    ∃ j, (g j + 2 * j) ^ 2 ≤ 4 * K := by
  by_contra hcon
  have hcon' : ∀ j, 4 * K < (g j + 2 * j) ^ 2 := fun j => by
    by_contra h
    exact hcon ⟨j, le_of_not_gt h⟩
  have hm : K < (Nat.sqrt K + 1) * (Nat.sqrt K + 1) := Nat.lt_succ_sqrt K
  have hm' : Nat.sqrt K * Nat.sqrt K ≤ K := Nat.sqrt_le K
  have hlow : ∀ j ∈ Finset.range (Nat.sqrt K + 1), 2 * (Nat.sqrt K + 1 - 1 - j) + 1 ≤ g j := by
    intro j hj
    have hj' : j ≤ Nat.sqrt K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hlt
    have h1 : g j + 2 * j ≤ 2 * Nat.sqrt K := by omega
    have h2 : (g j + 2 * j) ^ 2 ≤ (2 * Nat.sqrt K) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 := hcon' j
    nlinarith
  have hsum := Finset.sum_le_sum hlow
  rw [Finset.sum_range_reflect (fun i => 2 * i + 1) (Nat.sqrt K + 1), sum_range_odd] at hsum
  have := hg (Nat.sqrt K + 1)
  omega

/-- `(a + b)² ≤ 2 a² + 2 b²` over the natural numbers. -/
theorem add_sq_le_two_sq (a b : ℕ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-- Level sizes along disjoint fibres never add up to more than the whole set. -/
theorem sum_card_fiber_le {U : Type} [DecidableEq U] (S : Finset U) (h : U → ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (S.filter (fun v => h v = j)).card ≤ S.card := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun j _ => Finset.filter_subset _ _))
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    exact hij ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hv').2)

/-- **Lipton–Tarjan breadth-first level cut.** Let `lvl` assign levels to the vertices of a finite
set `S` with at most one vertex on level `0`, and let `l₁` be any level (in the separator theorem,
the weighted median level). Then there are cut levels `l₀ ≤ l₁ < l₂` such that
`|L(l₀)| + 2 (l₁ - l₀) ≤ 2 √k` and `|L(l₂)| + 2 (l₂ - l₁ - 1) ≤ 2 √(n - k)`, where `k` is the
number of vertices on levels `≤ l₁` and `n = |S|`; the inequalities are stated in squared form. -/
theorem lt79_bfs_level_cut {U : Type} [DecidableEq U] (S : Finset U) (lvl : U → ℕ)
    (h0 : (S.filter (fun v => lvl v = 0)).card ≤ 1) (l₁ : ℕ) :
    ∃ l₀ l₂, l₀ ≤ l₁ ∧ l₁ < l₂ ∧
      ((S.filter (fun v => lvl v = l₀)).card + 2 * (l₁ - l₀)) ^ 2 ≤
        4 * (S.filter (fun v => lvl v ≤ l₁)).card ∧
      ((S.filter (fun v => lvl v = l₂)).card + 2 * (l₂ - l₁ - 1)) ^ 2 ≤
        4 * (S.filter (fun v => l₁ < lvl v)).card := by
  obtain ⟨j, hj⟩ := exists_thin_level
    (fun j => ((S.filter (fun v => lvl v ≤ l₁)).filter (fun v => l₁ - lvl v = j)).card)
    (S.filter (fun v => lvl v ≤ l₁)).card (sum_card_fiber_le _ _)
  obtain ⟨i, hi⟩ := exists_thin_level
    (fun j => ((S.filter (fun v => l₁ < lvl v)).filter (fun v => lvl v - l₁ - 1 = j)).card)
    (S.filter (fun v => l₁ < lvl v)).card (sum_card_fiber_le _ _)
  have hupper : (S.filter (fun v => l₁ < lvl v)).filter (fun v => lvl v - l₁ - 1 = i) =
      S.filter (fun v => lvl v = l₁ + 1 + i) := by
    ext v; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hv, h1⟩, h2⟩; exact ⟨hv, by omega⟩
    · rintro ⟨hv, h1⟩; exact ⟨⟨hv, by omega⟩, by omega⟩
  have hl₂ : ((S.filter (fun v => lvl v = l₁ + 1 + i)).card + 2 * (l₁ + 1 + i - l₁ - 1)) ^ 2 ≤
      4 * (S.filter (fun v => l₁ < lvl v)).card := by
    have : l₁ + 1 + i - l₁ - 1 = i := by omega
    rw [this, ← hupper]; exact hi
  by_cases hjl : j ≤ l₁
  · have hlower : (S.filter (fun v => lvl v ≤ l₁)).filter (fun v => l₁ - lvl v = j) =
        S.filter (fun v => lvl v = l₁ - j) := by
      ext v; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hv, h1⟩, h2⟩; exact ⟨hv, by omega⟩
      · rintro ⟨hv, h1⟩; exact ⟨⟨hv, by omega⟩, by omega⟩
    refine ⟨l₁ - j, l₁ + 1 + i, Nat.sub_le _ _, by omega, ?_, hl₂⟩
    have : l₁ - (l₁ - j) = j := by omega
    rw [this, ← hlower]; exact hj
  · refine ⟨0, l₁ + 1 + i, Nat.zero_le _, by omega, ?_, hl₂⟩
    have h1 : (2 * j) ^ 2 ≤ 4 * (S.filter (fun v => lvl v ≤ l₁)).card :=
      le_trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) 2) hj
    have h2 : l₁ + 1 ≤ j := by omega
    have h3 : ((S.filter (fun v => lvl v = 0)).card + 2 * (l₁ - 0)) ^ 2 ≤ (2 * j) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact le_trans h3 h1

/-- **Combined level cut:** with `l₀ ≤ l₁ < l₂` as in `lt79_bfs_level_cut`, the two cut levels
plus twice the depth of the strip strictly between them cost at most `2 √2 · √n`:
`(|L(l₀)| + |L(l₂)| + 2 (l₂ - l₀ - 1))² ≤ 8 n`. In particular `|L(l₀)| + |L(l₂)| ≤ 2 √(2 n)` and
the strip depth satisfies `l₂ - l₀ - 1 ≤ √(2 n)`. -/
theorem lt79_bfs_level_cut_combined {U : Type} [DecidableEq U] (S : Finset U) (lvl : U → ℕ)
    (h0 : (S.filter (fun v => lvl v = 0)).card ≤ 1) (l₁ : ℕ) :
    ∃ l₀ l₂, l₀ ≤ l₁ ∧ l₁ < l₂ ∧
      ((S.filter (fun v => lvl v = l₀)).card + (S.filter (fun v => lvl v = l₂)).card +
        2 * (l₂ - l₀ - 1)) ^ 2 ≤ 8 * S.card := by
  obtain ⟨l₀, l₂, h01, h12, ha, hb⟩ := lt79_bfs_level_cut S lvl h0 l₁
  refine ⟨l₀, l₂, h01, h12, ?_⟩
  have hsplit : (S.filter (fun v => lvl v ≤ l₁)).card + (S.filter (fun v => l₁ < lvl v)).card =
      S.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun v => lvl v ≤ l₁)
    simpa only [not_le] using this
  have heq : (S.filter (fun v => lvl v = l₀)).card + (S.filter (fun v => lvl v = l₂)).card +
      2 * (l₂ - l₀ - 1) = ((S.filter (fun v => lvl v = l₀)).card + 2 * (l₁ - l₀)) +
      ((S.filter (fun v => lvl v = l₂)).card + 2 * (l₂ - l₁ - 1)) := by omega
  rw [heq]
  exact le_trans (add_sq_le_two_sq _ _) (by omega)

/-- The two consequences of the combined level cut singled out by Lipton and Tarjan: the two cut
levels together hold at most `2 √(2 n)` vertices, and the strip between them has depth at most
`√(2 n)`. -/
theorem lt79_bfs_level_cut_thin {U : Type} [DecidableEq U] (S : Finset U) (lvl : U → ℕ)
    (h0 : (S.filter (fun v => lvl v = 0)).card ≤ 1) (l₁ : ℕ) :
    ∃ l₀ l₂, l₀ ≤ l₁ ∧ l₁ < l₂ ∧
      ((S.filter (fun v => lvl v = l₀)).card + (S.filter (fun v => lvl v = l₂)).card) ^ 2 ≤
        8 * S.card ∧ (l₂ - l₀ - 1) ^ 2 ≤ 2 * S.card := by
  obtain ⟨l₀, l₂, h01, h12, h⟩ := lt79_bfs_level_cut_combined S lvl h0 l₁
  refine ⟨l₀, l₂, h01, h12, le_trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2) h, ?_⟩
  have h1 : (2 * (l₂ - l₀ - 1)) ^ 2 ≤ 8 * S.card :=
    le_trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) 2) h
  nlinarith

/-! ## Section 4: weighted median levels -/

/-- **Weighted median level.** For nonnegative weights and any level function there is a level
`l₁` such that the levels strictly below `l₁` and the levels strictly above `l₁` each carry at
most half of the total weight. -/
theorem exists_weighted_median_level {U : Type} [Fintype U] [DecidableEq U] (w : U → ℚ)
    (hw : ∀ v, 0 ≤ w v) (lvl : U → ℕ) :
    ∃ l₁, wt w (Finset.univ.filter (fun v => lvl v < l₁)) ≤ (∑ v, w v) / 2 ∧
      wt w (Finset.univ.filter (fun v => l₁ < lvl v)) ≤ (∑ v, w v) / 2 := by
  classical
  have htot : (0 : ℚ) ≤ ∑ v, w v := Finset.sum_nonneg (fun v _ => hw v)
  have hex : ∃ l, (∑ v, w v) / 2 ≤ wt w (Finset.univ.filter (fun v => lvl v ≤ l)) := by
    refine ⟨Finset.univ.sup lvl, ?_⟩
    have : Finset.univ.filter (fun v => lvl v ≤ Finset.univ.sup lvl) = Finset.univ := by
      ext v; simp [Finset.le_sup (f := lvl) (Finset.mem_univ v)]
    rw [this]
    show (∑ v, w v) / 2 ≤ ∑ v, w v
    linarith
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      simp only [Nat.not_lt_zero, Finset.filter_false, wt, Finset.sum_empty]
      linarith
    · have hmin := Nat.find_min hex (Nat.sub_lt h Nat.one_pos)
      have : Finset.univ.filter (fun v => lvl v < Nat.find hex) =
          Finset.univ.filter (fun v => lvl v ≤ Nat.find hex - 1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [this]
      exact le_of_lt (lt_of_not_ge hmin)
  · have hspec := Nat.find_spec hex
    have hsplit : wt w (Finset.univ.filter (fun v => lvl v ≤ Nat.find hex)) +
        wt w (Finset.univ.filter (fun v => Nat.find hex < lvl v)) = ∑ v, w v := by
      rw [← wt_union w (Finset.disjoint_filter.mpr (fun v _ h => by omega))]
      have : Finset.univ.filter (fun v => lvl v ≤ Nat.find hex) ∪
          Finset.univ.filter (fun v => Nat.find hex < lvl v) = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [this]; rfl
    linarith

/-- **Unweighted median level:** for any level function on a finite type of size `n`, there is a
level `l₁` with `2 * |{v | lvl v ≤ l₁}| ≥ n` and `2 * |{v | lvl v < l₁}| ≤ n`. -/
theorem exists_unweighted_median_level {U : Type} [Fintype U] [DecidableEq U] (lvl : U → ℕ) :
    ∃ l₁, Fintype.card U ≤ 2 * (Finset.univ.filter (fun v => lvl v ≤ l₁)).card ∧
      2 * (Finset.univ.filter (fun v => lvl v < l₁)).card ≤ Fintype.card U := by
  obtain ⟨l₁, hlo, hhi⟩ := exists_weighted_median_level (fun _ : U => (1 : ℚ)) (fun _ => by norm_num) lvl
  have hsum : (∑ _ : U, (1 : ℚ)) = Fintype.card U := by simp
  have hwt : ∀ (S : Finset U), wt (fun _ : U => (1 : ℚ)) S = S.card := fun S => by simp [wt]
  rw [hwt, hsum] at hlo hhi
  have hsplit : (Finset.univ.filter (fun v => lvl v ≤ l₁)).card +
      (Finset.univ.filter (fun v => l₁ < lvl v)).card = Fintype.card U := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U)) (fun v => lvl v ≤ l₁)
    simpa only [not_le, Finset.card_univ] using this
  have h1 : 2 * ((Finset.univ.filter (fun v => lvl v < l₁)).card : ℚ) ≤ (Fintype.card U : ℚ) := by
    linarith
  have h2 : 2 * ((Finset.univ.filter (fun v => l₁ < lvl v)).card : ℚ) ≤ (Fintype.card U : ℚ) := by
    linarith
  exact ⟨l₁, by exact_mod_cast (show (Fintype.card U : ℚ) ≤
      2 * ((Finset.univ.filter (fun v => lvl v ≤ l₁)).card : ℚ) by
        have hsplitQ : ((Finset.univ.filter (fun v => lvl v ≤ l₁)).card : ℚ) +
            ((Finset.univ.filter (fun v => l₁ < lvl v)).card : ℚ) = (Fintype.card U : ℚ) := by
          exact_mod_cast hsplit
        linarith),
    by exact_mod_cast h1⟩

end PNP.LT79
