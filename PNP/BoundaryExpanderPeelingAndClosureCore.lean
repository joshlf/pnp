/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PNP.SparseExpanderClosureAndFilterCore

/-!
# Boundary Expander Peeling, Closure, & Existence Core

Formalizes the boundary-expander toolkit for supercritical Resolution clause-space/width
trade-offs from Berkholz & Nordström (*ICALP '16*, `doi:10.4230/LIPIcs.ICALP.2016.57`;
*SIAM J. Comput. '20*, `doi:10.1137/16M1109072`, `arXiv:1612.07162`), Sections 4.2 and A.1:

1. **Boundary Expanders, Kernels, & Induced Subgraphs (`Definition 4.2`, `Eq. 4.1`, `Eq. A.9`):**
   - `IsBoundaryExpander` (`|∂_G(U')| ≥ c |U'|` for `|U'| ≤ r`) and left-degree-bounded
     `IsBoundedBoundaryExpander` bridging directly to `IsBipartiteBoundaryExpander`.
   - Neighborhood-boundary inequality `eq_A9_two_mul_nhbd_le` (`Eq. A.9`).
   - Vertex kernel `ker G V'` (`Eq. 4.1`) and induced subgraph boundary expansion
     `IsInducedBoundaryExpander G V' r c` on `G \ γ(V')`.
2. **Constructive Boundary Peeling (`Lemma 4.3`):**
   - `peeling_lemma_induced` and `peeling_lemma`: ordered left/right matchings `(xs, ys)` where
     each `ys[i] ∈ G (xs[i]) \ (V' ∪ N_G({xs[0], ..., xs[i - 1]}))`.
3. **Boundary Expander Closure (`Lemma 4.4`):**
   - `closureSet` and `lemma_4_4_closure`: for any `V₀` with `|V₀| ≤ r / 2` in an
     `(r, 2)`-boundary expander (`1 ≤ r`), builds `V' ⊇ V₀` with `|ker G V'| ≤ |V₀|` such that
     `G \ ker G V' ∪ V'` is an `(r / 2, 1)`-boundary expander.
4. **Probabilistic Existence (`Lemma 4.5`):**
   - `exists_boundary_expander`: for `ε, δ > 0`, `d₀ ≥ 2` with `δ + 1 / d₀ < ε / 2`, there exists
     `n₀` such that for all `n ≥ n₀`, `d₀ ≤ d ≤ n^{1/2 - ε}`, `r ≤ n^{1/2}`, an
     `(⌊n^{δ d}⌋, n, d, r, 2)`-boundary expander exists.

## References
- C. Berkholz & J. Nordström (2016/2020), *Supercritical Space-Width Trade-offs for Resolution*,
  *ICALP '16* (`doi:10.4230/LIPIcs.ICALP.2016.57`), *SIAM J. Comput.* 49(1) (`arXiv:1612.07162`).
-/

set_option autoImplicit false

namespace PNP.BoundaryExpanderPeelingAndClosureCore

open Finset BigOperators
open PNP.SparseExpanderClosureAndFilterCore

/-! ## Section 1: Boundary Expanders, Kernels, & Induced Subgraphs (`Def 4.2`, `Eq. A.9`, `Eq. 4.1`) -/

/-- A bipartite graph `G : BipartiteGraph N n` is an `(r, c)`-boundary expander (without degree
bound) if every left vertex set `U'` of size at most `r` has boundary of size at least `c |U'|`. -/
def IsBoundaryExpander {N n : Nat} (G : BipartiteGraph N n) (r : Nat) (c : ℝ) : Prop :=
  ∀ U' : Finset (Fin N), U'.card ≤ r → c * (U'.card : ℝ) ≤ ((G.boundary U').card : ℝ)

/-- An `(r, d, c)`-boundary expander additionally bounds all left vertex degrees by `d`
(Definition 4.2). -/
def IsBoundedBoundaryExpander {N n : Nat} (G : BipartiteGraph N n) (r d : Nat) (c : ℝ) : Prop :=
  (∀ u : Fin N, (G u).card ≤ d) ∧ IsBoundaryExpander G r c

/-- `IsBoundedBoundaryExpander` is definitionally equivalent to `IsBipartiteBoundaryExpander`. -/
theorem isBoundedBoundaryExpander_iff_bipartite {N n r d : Nat} {G : BipartiteGraph N n} {c : ℝ} :
    IsBoundedBoundaryExpander G r d c ↔ IsBipartiteBoundaryExpander G r d c :=
  Iff.rfl

/-- Natural-number form of `(r, c)`-boundary expansion: `c * |U'| ≤ |∂_G(U')|` for `|U'| ≤ r`. -/
def IsNatBoundaryExpander {N n : Nat} (G : BipartiteGraph N n) (r c : Nat) : Prop :=
  ∀ U' : Finset (Fin N), U'.card ≤ r → c * U'.card ≤ (G.boundary U').card

/-- Exact correspondence between natural-number and real `(r, c)`-boundary expansion. -/
theorem isBoundaryExpander_coe_nat_iff {N n r c : Nat} {G : BipartiteGraph N n} :
    IsBoundaryExpander G r (c : ℝ) ↔ IsNatBoundaryExpander G r c := by
  constructor
  · intro h U' hU'
    exact_mod_cast h U' hU'
  · intro h U' hU'
    exact_mod_cast h U' hU'

/-- Left-vertex restriction of a bipartite graph `G : BipartiteGraph N' n` to `N ≤ N'`. -/
def takeLeft {N' N n : Nat} (G : BipartiteGraph N' n) (hN : N ≤ N') : BipartiteGraph N n :=
  fun u => G (Fin.castLE hN u)

/-- Left-vertex restriction preserves left degree bounds. -/
theorem takeLeft_deg_le {N' N n d : Nat} {G : BipartiteGraph N' n} (hN : N ≤ N')
    (hdeg : ∀ u : Fin N', (G u).card ≤ d) (u : Fin N) :
    ((takeLeft G hN) u).card ≤ d :=
  hdeg (Fin.castLE hN u)

/-- Mapping a subset `S ⊆ Fin N` along `Fin.castLE hN` preserves `G.boundary`. -/
theorem boundary_takeLeft {N' N n : Nat} (G : BipartiteGraph N' n) (hN : N ≤ N')
    (S : Finset (Fin N)) :
    (takeLeft G hN).boundary S = G.boundary (S.map (Fin.castLEEmb hN)) := by
  ext v
  simp only [mem_boundary_iff, takeLeft, Finset.filter_map]
  have hcard :
      ((S.map (Fin.castLEEmb hN)).filter fun u => v ∈ G u).card =
        (S.filter fun u => v ∈ G (Fin.castLE hN u)).card := by
    rw [Finset.filter_map]
    exact Finset.card_map (Fin.castLEEmb hN)
  change (S.filter fun i => v ∈ G (Fin.castLE hN i)).card = 1 ↔ _
  rw [← hcard, Finset.filter_map]

/-- Left-vertex restriction preserves `(r, d, c)`-boundary expansion. -/
theorem takeLeft_boundedBoundaryExpander {N' N n r d : Nat} {G : BipartiteGraph N' n} {c : ℝ}
    (hN : N ≤ N') (hexp : IsBoundedBoundaryExpander G r d c) :
    IsBoundedBoundaryExpander (takeLeft G hN) r d c := by
  refine ⟨takeLeft_deg_le hN hexp.1, fun S hS => ?_⟩
  rw [boundary_takeLeft]
  have hScard : (S.map (Fin.castLEEmb hN)).card = S.card := Finset.card_map _
  have hbd := hexp.2 (S.map (Fin.castLEEmb hN)) (by rwa [hScard])
  rwa [hScard] at hbd

/-- **Equation (A.9):** For any left set `U'` in a graph of max left degree `d`,
`2 * |N_G(U')| ≤ d * |U'| + |∂_G(U')|`. -/
theorem eq_A9_two_mul_nhbd_le {N n d : Nat} {G : BipartiteGraph N n}
    (hdeg : ∀ u : Fin N, (G u).card ≤ d) (U' : Finset (Fin N)) :
    2 * (G.nhbd U').card ≤ d * U'.card + (G.boundary U').card :=
  two_mul_nhbd_le_deg_add_boundary hdeg U'

/-- **Equation (4.1) (Vertex Kernel):** `ker G V'` is the set of left vertices whose entire
neighborhood is contained in `V'`. -/
def ker {N n : Nat} (G : BipartiteGraph N n) (V' : Finset (Fin n)) : Finset (Fin N) :=
  Finset.univ.filter fun u : Fin N => G u ⊆ V'

/-- Membership characterization for `ker G V'`. -/
theorem mem_ker_iff {N n : Nat} {G : BipartiteGraph N n} {V' : Finset (Fin n)} {u : Fin N} :
    u ∈ ker G V' ↔ G u ⊆ V' := by
  simp [ker]

/-- Any set `U' ⊆ ker G V'` has its entire neighborhood (and hence boundary) inside `V'`. -/
theorem nhbd_subset_of_subset_ker {N n : Nat} {G : BipartiteGraph N n} {V' : Finset (Fin n)}
    {U' : Finset (Fin N)} (hU' : U' ⊆ ker G V') :
    G.nhbd U' ⊆ V' := by
  intro v hv
  rcases mem_nhbd_iff.mp hv with ⟨u, hu, hvu⟩
  exact (mem_ker_iff.mp (hU' hu)) hvu

/-- Any set `U' ⊆ ker G V'` has its boundary inside `V'`. -/
theorem boundary_subset_of_subset_ker {N n : Nat} {G : BipartiteGraph N n} {V' : Finset (Fin n)}
    {U' : Finset (Fin N)} (hU' : U' ⊆ ker G V') :
    G.boundary U' ⊆ V' :=
  (boundary_subset_nhbd G U').trans (nhbd_subset_of_subset_ker hU')

/-- `ker G V'` is monotone in `V'`. -/
theorem ker_mono {N n : Nat} (G : BipartiteGraph N n) {V₁ V₂ : Finset (Fin n)} (h : V₁ ⊆ V₂) :
    ker G V₁ ⊆ ker G V₂ := by
  intro u hu
  exact mem_ker_iff.mpr ((mem_ker_iff.mp hu).trans h)

/-- Expansion of the induced subgraph `G \ (ker G V' ∪ V')`: every left set `U'` disjoint from
`ker G V'` of size at most `r` has at least `c * |U'|` boundary vertices outside `V'`. -/
def IsInducedBoundaryExpander {N n : Nat} (G : BipartiteGraph N n) (V' : Finset (Fin n))
    (r c : Nat) : Prop :=
  ∀ U' : Finset (Fin N), Disjoint U' (ker G V') → U'.card ≤ r →
    c * U'.card ≤ (G.boundary U' \ V').card

/-- The induced boundary expander on `V' = ∅` follows immediately from global `(r, c)`-boundary
expansion. -/
theorem induced_of_natBoundaryExpander_empty {N n r c : Nat} {G : BipartiteGraph N n}
    (hexp : IsNatBoundaryExpander G r c) :
    IsInducedBoundaryExpander G ∅ r c := by
  intro U' _ hUr
  rw [Finset.sdiff_empty]
  exact hexp U' hUr

/-- Under `1 ≤ r` and `(r, c)`-boundary expansion with `1 ≤ c`, `ker G ∅ = ∅`. -/
theorem ker_empty_of_natBoundaryExpander {N n r c : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hexp : IsNatBoundaryExpander G r c) :
    ker G ∅ = ∅ := by
  ext u
  simp only [Finset.notMem_empty, iff_false, mem_ker_iff, Finset.subset_empty]
  intro hGu
  have hbd := hexp {u} (by simpa using hr)
  rw [Finset.card_singleton, boundary_singleton, hGu, Finset.card_empty] at hbd
  omega

/-! ## Section 2: Constructive Boundary Peeling (`Lemma 4.3`) -/

/-- **Lemma 4.3 (Induced Peeling Lemma):** If `G \ (ker G V' ∪ V')` is an `(r, 1)`-induced
boundary expander, any left subset `U'` disjoint from `ker G V'` with `|U'| ≤ r` can be ordered
as `xs` paired with a list `ys` of distinct right vertices outside `V'` such that
`ys[i] ∈ G (xs[i]) \ N_G({xs[0], ..., xs[i - 1]})`. -/
theorem peeling_lemma_induced {N n r : Nat} {G : BipartiteGraph N n} {V' : Finset (Fin n)}
    (hexp : IsInducedBoundaryExpander G V' r 1)
    {U' : Finset (Fin N)} (hDisj : Disjoint U' (ker G V')) (hUr : U'.card ≤ r) :
    ∃ (xs : List (Fin N)) (ys : List (Fin n)),
      xs.Nodup ∧
      ys.Nodup ∧
      xs.length = ys.length ∧
      (∀ x : Fin N, x ∈ xs ↔ x ∈ U') ∧
      (∀ y : Fin n, y ∈ ys → y ∉ V') ∧
      (∀ (i : Nat) (hix : i < xs.length) (hiy : i < ys.length), ys[i] ∈ G xs[i]) ∧
      (∀ (i j : Nat), j < i → ∀ (hiy : i < ys.length) (hjx : j < xs.length),
        ys[i] ∉ G xs[j]) := by
  suffices hgen :
      ∀ k : Nat, ∀ W : Finset (Fin N), W.card = k → Disjoint W (ker G V') → W.card ≤ r →
        ∃ (xs : List (Fin N)) (ys : List (Fin n)),
          xs.Nodup ∧
          ys.Nodup ∧
          xs.length = ys.length ∧
          (∀ x : Fin N, x ∈ xs ↔ x ∈ W) ∧
          (∀ y : Fin n, y ∈ ys → y ∉ V') ∧
          (∀ (i : Nat) (hix : i < xs.length) (hiy : i < ys.length), ys[i] ∈ G xs[i]) ∧
          (∀ (i j : Nat), j < i → ∀ (hiy : i < ys.length) (hjx : j < xs.length),
            ys[i] ∉ G xs[j]) by
    exact hgen U'.card U' rfl hDisj hUr
  intro k
  induction k with
  | zero =>
    intro W hW _ _
    have hWe : W = ∅ := Finset.card_eq_zero.mp hW
    subst hWe
    refine ⟨[], [], List.nodup_nil, List.nodup_nil, rfl, ?_, ?_, ?_, ?_⟩
    · simp
    · intro y hy; simp at hy
    · intro i hix; simp at hix
    · intro i j hj hiy; simp at hiy
  | succ k ih =>
    intro W hW hWdisj hWr
    have hbd_pos : 0 < (G.boundary W \ V').card := by
      have h1 := hexp W hWdisj hWr
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hbd_pos
    rw [Finset.mem_sdiff, mem_boundary_iff] at hv
    rcases hv with ⟨hWbd, hv_not_V⟩
    have hfilt1 : 0 < (W.filter fun u => v ∈ G u).card := by omega
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hfilt1
    have huW : u ∈ W := (Finset.mem_filter.mp hu_mem).1
    have hvu : v ∈ G u := (Finset.mem_filter.mp hu_mem).2
    have hfilt_eq : (W.filter fun x => v ∈ G x) = {u} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hu_mem, fun x hx => ?_⟩
      exact Finset.card_le_one.mp (le_of_eq hWbd) x hx u hu_mem
    have hv_not_other : ∀ x ∈ W.erase u, v ∉ G x := by
      intro x hx hvx
      have hxW : x ∈ W := (Finset.mem_erase.mp hx).2
      have hne : x ≠ u := (Finset.mem_erase.mp hx).1
      have hx_in : x ∈ W.filter fun y => v ∈ G y := Finset.mem_filter.mpr ⟨hxW, hvx⟩
      rw [hfilt_eq, Finset.mem_singleton] at hx_in
      exact hne hx_in
    have hcard_erase : (W.erase u).card = k := by
      rw [Finset.card_erase_of_mem huW, hW]; simp
    have hdisj_erase : Disjoint (W.erase u) (ker G V') :=
      hWdisj.mono_left (Finset.erase_subset u W)
    have hle_erase : (W.erase u).card ≤ r := (Finset.card_erase_le).trans hWr
    obtain ⟨xs', ys', hxs_nodup, hys_nodup, hlen, hx_mem, hy_not_V, h_edge, h_prior⟩ :=
      ih (W.erase u) hcard_erase hdisj_erase hle_erase
    have hu_not_xs : u ∉ xs' := by
      intro hu_in
      have := (hx_mem u).mp hu_in
      exact (Finset.mem_erase.mp this).1 rfl
    have hv_not_ys : v ∉ ys' := by
      intro hv_in
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv_in
      have hjx : j < xs'.length := by omega
      have hj_mem : xs'[j] ∈ W.erase u := (hx_mem xs'[j]).mp (List.getElem_mem hjx)
      exact hv_not_other xs'[j] hj_mem (h_edge j hjx hj)
    refine ⟨xs' ++ [u], ys' ++ [v], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      simp [hxs_nodup]
      intro a ha heq
      exact hu_not_xs (heq ▸ ha)
    · rw [List.nodup_append]
      simp [hys_nodup]
      intro a ha heq
      exact hv_not_ys (heq ▸ ha)
    · simp [hlen]
    · intro x
      simp only [List.mem_append, List.mem_singleton, hx_mem]
      constructor
      · rintro (hx | rfl)
        · exact (Finset.mem_erase.mp hx).2
        · exact huW
      · intro hxW
        by_cases hxu : x = u
        · exact Or.inr hxu
        · exact Or.inl (Finset.mem_erase.mpr ⟨hxu, hxW⟩)
    · intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy' | rfl
      · exact hy_not_V y hy'
      · exact hv_not_V
    · intro i hix hiy
      simp only [List.length_append, List.length_singleton] at hix hiy
      by_cases hi_lt : i < xs'.length
      · have hiy' : i < ys'.length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_left hiy']
        exact h_edge i hi_lt hiy'
      · have hi_eq_x : i = xs'.length := by omega
        have hi_eq_y : i = ys'.length := by omega
        have hxs_last : (xs' ++ [u])[i] = u := by simp [hi_eq_x]
        have hys_last : (ys' ++ [v])[i] = v := by simp [hi_eq_y]
        rw [hxs_last, hys_last]
        exact hvu
    · intro i j hj hiy hjx
      simp only [List.length_append, List.length_singleton] at hiy hjx
      have hj_lt_x : j < xs'.length := by omega
      rw [List.getElem_append_left hj_lt_x]
      by_cases hi_lt : i < ys'.length
      · rw [List.getElem_append_left hi_lt]
        exact h_prior i j hj hi_lt hj_lt_x
      · have hi_eq : i = ys'.length := by omega
        simp only [hi_eq, List.getElem_append_right (le_refl ys'.length), Nat.sub_self,
          List.getElem_cons_zero]
        have hj_mem : xs'[j] ∈ W.erase u := (hx_mem xs'[j]).mp (List.getElem_mem hj_lt_x)
        exact hv_not_other xs'[j] hj_mem

/-- **Lemma 4.3 (Global Peeling Lemma):** If `G` is an `(r, c)`-boundary expander with `1 ≤ r`
and `1 ≤ c`, any subset `U'` of size at most `r` admits a peeling ordering `(xs, ys)` with
`ys[i] ∈ G (xs[i]) \ N_G({xs[0], ..., xs[i - 1]})`. -/
theorem peeling_lemma {N n r c : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hexp : IsNatBoundaryExpander G r c)
    {U' : Finset (Fin N)} (hUr : U'.card ≤ r) :
    ∃ (xs : List (Fin N)) (ys : List (Fin n)),
      xs.Nodup ∧
      ys.Nodup ∧
      xs.length = ys.length ∧
      (∀ x : Fin N, x ∈ xs ↔ x ∈ U') ∧
      (∀ (i : Nat) (hix : i < xs.length) (hiy : i < ys.length), ys[i] ∈ G xs[i]) ∧
      (∀ (i j : Nat), j < i → ∀ (hiy : i < ys.length) (hjx : j < xs.length),
        ys[i] ∉ G xs[j]) := by
  have hexp1 : IsNatBoundaryExpander G r 1 := by
    intro S hS
    have := hexp S hS
    nlinarith [hc]
  have hind := induced_of_natBoundaryExpander_empty hexp1
  obtain ⟨xs, ys, h1, h2, h3, h4, _, h6, h7⟩ :=
    peeling_lemma_induced hind (by
      rw [ker_empty_of_natBoundaryExpander hr (le_refl 1) hexp1]; exact Finset.disjoint_empty_right U')
      hUr
  exact ⟨xs, ys, h1, h2, h3, h4, h6, h7⟩

/-! ## Section 3: Boundary Expander Closure (`Lemma 4.4`) -/

/-- Auxiliary finite family of candidate left cores `C` satisfying `|C| ≤ r` and
`|∂_G(C) \ V₀| ≤ |C|` for constructing the closure of `V₀`. -/
private def closureCandidates {N n : Nat} (G : BipartiteGraph N n) (V₀ : Finset (Fin n))
    (r : Nat) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun C : Finset (Fin N) =>
    C.card ≤ r ∧ (G.boundary C \ V₀).card ≤ C.card

private theorem empty_mem_closureCandidates {N n : Nat} (G : BipartiteGraph N n)
    (V₀ : Finset (Fin n)) (r : Nat) :
    (∅ : Finset (Fin N)) ∈ closureCandidates G V₀ r := by
  simp [closureCandidates, boundary_empty]

private theorem closureCandidate_card_le {N n r : Nat} {G : BipartiteGraph N n}
    {V₀ : Finset (Fin n)} (hexp : IsNatBoundaryExpander G r 2)
    {D : Finset (Fin N)} (hD : D ∈ closureCandidates G V₀ r) :
    D.card ≤ V₀.card := by
  rw [closureCandidates, Finset.mem_filter] at hD
  rcases hD with ⟨_, hDr, hDbd⟩
  have h2 := hexp D hDr
  have hsplit : (G.boundary D).card ≤ V₀.card + (G.boundary D \ V₀).card := by
    calc (G.boundary D).card
        ≤ (V₀ ∪ (G.boundary D \ V₀)).card := Finset.card_le_card fun x hx => by
          by_cases hx0 : x ∈ V₀
          · exact Finset.mem_union_left _ hx0
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx0⟩)
      _ ≤ V₀.card + (G.boundary D \ V₀).card := Finset.card_union_le _ _
  omega

private theorem boundary_sdiff_subset_kernel_core {N n : Nat} {G : BipartiteGraph N n}
    {V₀ : Finset (Fin n)} {C U' : Finset (Fin N)}
    (hCU : C ⊆ U') (hUker : U' ⊆ ker G (V₀ ∪ G.nhbd C)) :
    G.boundary U' \ V₀ ⊆ G.boundary C \ V₀ := by
  intro v hv
  rcases Finset.mem_sdiff.mp hv with ⟨hvbd, hvV0⟩
  rw [mem_boundary_iff] at hvbd
  have hfilt_pos : 0 < (U'.filter fun u => v ∈ G u).card := by omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hfilt_pos
  have huU : u ∈ U' := (Finset.mem_filter.mp hu_mem).1
  have hvu : v ∈ G u := (Finset.mem_filter.mp hu_mem).2
  have hGu_sub : G u ⊆ V₀ ∪ G.nhbd C := mem_ker_iff.mp (hUker huU)
  have hv_nhbd : v ∈ G.nhbd C := by
    rcases Finset.mem_union.mp (hGu_sub hvu) with hv0 | hvn
    · exact False.elim (hvV0 hv0)
    · exact hvn
  rcases mem_nhbd_iff.mp hv_nhbd with ⟨w, hwC, hvw⟩
  have hwu : w = u :=
    Finset.card_le_one.mp (le_of_eq hvbd) w (Finset.mem_filter.mpr ⟨hCU hwC, hvw⟩) u hu_mem
  have huC : u ∈ C := hwu ▸ hwC
  refine Finset.mem_sdiff.mpr ⟨?_, hvV0⟩
  rw [mem_boundary_iff]
  have hCfilt : C.filter (fun x => v ∈ G x) = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨huC, hvu⟩, fun x hx => ?_⟩
    have hxU : x ∈ U' := hCU (Finset.mem_filter.mp hx).1
    exact Finset.card_le_one.mp (le_of_eq hvbd) x
      (Finset.mem_filter.mpr ⟨hxU, (Finset.mem_filter.mp hx).2⟩) u hu_mem
  rw [hCfilt]
  simp

private theorem boundary_union_sdiff_subset {N n : Nat} {G : BipartiteGraph N n}
    {V₀ : Finset (Fin n)} {C U' : Finset (Fin N)} (hDisj : Disjoint C U') :
    G.boundary (C ∪ U') \ V₀ ⊆
      (G.boundary C \ V₀) ∪ (G.boundary U' \ (V₀ ∪ G.nhbd C)) := by
  intro v hv
  rcases Finset.mem_sdiff.mp hv with ⟨hvbd, hvV0⟩
  rw [mem_boundary_iff] at hvbd
  have hpos : 0 < ((C ∪ U').filter fun u => v ∈ G u).card := by omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hpos
  have huCU : u ∈ C ∪ U' := (Finset.mem_filter.mp hu_mem).1
  have hvu : v ∈ G u := (Finset.mem_filter.mp hu_mem).2
  rcases Finset.mem_union.mp huCU with huC | huU
  · apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨?_, hvV0⟩
    rw [mem_boundary_iff]
    have hCeq : C.filter (fun x => v ∈ G x) = {u} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨huC, hvu⟩, fun x hx => ?_⟩
      exact Finset.card_le_one.mp (le_of_eq hvbd) x
        (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp hx).2⟩) u hu_mem
    rw [hCeq]
    simp
  · apply Finset.mem_union_right
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [mem_boundary_iff]
      have hUeq : U'.filter (fun x => v ∈ G x) = {u} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨huU, hvu⟩, fun x hx => ?_⟩
        exact Finset.card_le_one.mp (le_of_eq hvbd) x
          (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hx).1,
            (Finset.mem_filter.mp hx).2⟩) u hu_mem
      rw [hUeq]
      simp
    · intro hv_bad
      rcases Finset.mem_union.mp hv_bad with hv0 | hvC
      · exact hvV0 hv0
      · rcases mem_nhbd_iff.mp hvC with ⟨w, hwC, hvw⟩
        have hwu : w = u :=
          Finset.card_le_one.mp (le_of_eq hvbd) w
            (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hwC, hvw⟩) u hu_mem
        exact (Finset.disjoint_left.mp hDisj hwC) (hwu ▸ huU)

/-- **Lemma 4.4 (`lem:ClosedSet`):** Let `G` be an `(r, 2)`-boundary expander with `1 ≤ r`, and
let `V₀ ⊆ Fin n` satisfy `|V₀| ≤ r / 2`. Then there exists a closure `V' ⊇ V₀` such that
`|ker G V'| ≤ |V₀|` and the induced subgraph `G \ (ker G V' ∪ V')` is an `(r / 2, 1)`-boundary
expander. (The `1 ≤ r` guard rules out the degenerate `r = 0` isolated-vertex counterexample.) -/
theorem lemma_4_4_closure {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2)
    {V₀ : Finset (Fin n)} (hV₀ : V₀.card ≤ r / 2) :
    ∃ V' : Finset (Fin n),
      V₀ ⊆ V' ∧
      (ker G V').card ≤ V₀.card ∧
      IsInducedBoundaryExpander G V' (r / 2) 1 := by
  classical
  let fam := closureCandidates G V₀ r
  have hempty_mem : (∅ : Finset (Fin N)) ∈ fam := empty_mem_closureCandidates G V₀ r
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image fam Finset.card ⟨∅, hempty_mem⟩
  have hC_sub_V₀ : C.card ≤ V₀.card := closureCandidate_card_le hexp hCmem
  have hC_bd : (G.boundary C \ V₀).card ≤ C.card :=
    (Finset.mem_filter.mp hCmem).2.2
  let V' : Finset (Fin n) := V₀ ∪ G.nhbd C
  have hV₀_sub : V₀ ⊆ V' := Finset.subset_union_left
  have hC_sub_ker : C ⊆ ker G V' := by
    intro u huC
    exact mem_ker_iff.mpr fun v hv =>
      Finset.mem_union_right _ (mem_nhbd_iff.mpr ⟨u, huC, hv⟩)
  have hker_le_r : (ker G V').card ≤ r := by
    by_contra hgt
    have hlt : r < (ker G V').card := by omega
    have hCr : C.card ≤ r := by omega
    have hdiff_le : r - C.card ≤ (ker G V' \ C).card := by
      have hsum := Finset.card_sdiff_add_card_inter (ker G V') C
      have hinter : ker G V' ∩ C = C := Finset.inter_eq_right.mpr hC_sub_ker
      rw [hinter] at hsum
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
    let U' : Finset (Fin N) := C ∪ T
    have hDisjCT : Disjoint C T := disjoint_sdiff_self_right.mono_right hTsub
    have hCU' : C ⊆ U' := Finset.subset_union_left
    have hU'ker : U' ⊆ ker G V' := Finset.union_subset hC_sub_ker (hTsub.trans Finset.sdiff_subset)
    have hU'card : U'.card = r := by
      rw [Finset.card_union_of_disjoint hDisjCT, hTcard]
      omega
    have hbd_sub := boundary_sdiff_subset_kernel_core hCU' hU'ker
    have hbd_le : (G.boundary U' \ V₀).card ≤ C.card :=
      (Finset.card_le_card hbd_sub).trans hC_bd
    have h2r := hexp U' (le_of_eq hU'card)
    have hsplit : (G.boundary U').card ≤ V₀.card + (G.boundary U' \ V₀).card := by
      calc (G.boundary U').card
          ≤ (V₀ ∪ (G.boundary U' \ V₀)).card := Finset.card_le_card fun x hx => by
            by_cases hx0 : x ∈ V₀
            · exact Finset.mem_union_left _ hx0
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx0⟩)
        _ ≤ V₀.card + (G.boundary U' \ V₀).card := Finset.card_union_le _ _
    omega
  have hker_mem : ker G V' ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker_le_r, ?_⟩
    have hbd_sub := boundary_sdiff_subset_kernel_core hC_sub_ker (Subset.rfl : ker G V' ⊆ ker G V')
    have hbd_le : (G.boundary (ker G V') \ V₀).card ≤ C.card :=
      (Finset.card_le_card hbd_sub).trans hC_bd
    exact hbd_le.trans (Finset.card_le_card hC_sub_ker)
  have hker_eq_C : ker G V' = C :=
    (Finset.eq_of_subset_of_card_le hC_sub_ker (hCmax (ker G V') hker_mem)).symm
  refine ⟨V', hV₀_sub, ?_, ?_⟩
  · simpa [hker_eq_C] using hC_sub_V₀
  · intro U' hDisj hUr
    rw [one_mul]
    by_contra hlt
    have hU'pos : 0 < U'.card := by omega
    have hDisjC : Disjoint C U' := by
      rw [← hker_eq_C]
      exact hDisj.symm
    have hCU_card : (C ∪ U').card = C.card + U'.card := Finset.card_union_of_disjoint hDisjC
    have hCU_le_r : (C ∪ U').card ≤ r := by omega
    have hbd_CU : (G.boundary (C ∪ U') \ V₀).card ≤ (C ∪ U').card := by
      calc (G.boundary (C ∪ U') \ V₀).card
          ≤ ((G.boundary C \ V₀) ∪ (G.boundary U' \ V')).card :=
            Finset.card_le_card (boundary_union_sdiff_subset hDisjC)
        _ ≤ (G.boundary C \ V₀).card + (G.boundary U' \ V').card := Finset.card_union_le _ _
        _ ≤ C.card + U'.card := by omega
        _ = (C ∪ U').card := hCU_card.symm
    have hCU_mem : C ∪ U' ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCU_le_r, hbd_CU⟩
    have hmax := hCmax (C ∪ U') hCU_mem
    omega


/-! ## Section 4: Probabilistic Existence of Condensing Boundary Expanders (`Lemma 4.5`) -/

/-- Finite probability space of random `d`-tuples of right neighbors for each of `N` left
vertices (`n ^ (d * N)` equiprobable assignments). -/
abbrev TupleGraphSpace (N n d : Nat) : Type := Fin N → Fin d → Fin n

/-- Bipartite graph induced by assigning each left vertex `u` the image of its `d`-tuple. -/
def graphOfTuple {N n d : Nat} (f : TupleGraphSpace N n d) : BipartiteGraph N n :=
  fun u => Finset.univ.image (f u)

/-- Every left vertex of `graphOfTuple f` has degree at most `d`. -/
theorem graphOfTuple_deg_le {N n d : Nat} (f : TupleGraphSpace N n d) (u : Fin N) :
    ((graphOfTuple f) u).card ≤ d :=
  Finset.card_image_le.trans (by simp)

private theorem tupleGraphSpace_card (N n d : Nat) :
    Fintype.card (TupleGraphSpace N n d) = n ^ (d * N) := by
  simp only [TupleGraphSpace, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul]

private theorem card_tupleGraphSpace_maps_into {N n d : Nat}
    (S : Finset (Fin N)) (T : Finset (Fin n)) :
    ((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
        ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T).card =
      T.card ^ (d * S.card) * n ^ (d * (N - S.card)) := by
  classical
  let fiber : Fin N → Finset (Fin d → Fin n) := fun u =>
    Fintype.piFinset fun _ : Fin d => if u ∈ S then T else (Finset.univ : Finset (Fin n))
  have heq :
      ((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
          ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T) = Fintype.piFinset fiber := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber]
    constructor
    · intro h u j
      by_cases hu : u ∈ S
      · simp [hu, h u hu j]
      · simp [hu]
    · intro h u hu j
      simpa [hu] using h u j
  rw [heq, Fintype.card_piFinset]
  have hfiber_card : ∀ u : Fin N,
      (fiber u).card = if u ∈ S then T.card ^ d else n ^ d := by
    intro u
    dsimp [fiber]
    rw [Fintype.card_piFinset]
    by_cases hu : u ∈ S
    · simp [hu]
    · simp [hu, Finset.card_univ, Fintype.card_fin]
  simp_rw [hfiber_card]
  have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hprod :
      ∏ u : Fin N, (if u ∈ S then T.card ^ d else n ^ d) =
        (∏ _u ∈ S, T.card ^ d) * (∏ _u ∈ Finset.univ \ S, n ^ d) := by
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union disjoint_sdiff_self_right]
    congr 1
    · exact Finset.prod_congr rfl fun u hu => by simp [hu]
    · exact Finset.prod_congr rfl fun u hu => by simp [(Finset.mem_sdiff.mp hu).2]
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]

private theorem geom_sum_one_ninth_lt (r : Nat) :
    ∑ ℓ ∈ Finset.Icc 1 r, (1 / 9 : ℝ) ^ ℓ < 1 := by
  have hclosed : ∀ m : Nat,
      ∑ ℓ ∈ Finset.Icc 1 m, (1 / 9 : ℝ) ^ ℓ = 1 / 8 - (1 / 8 : ℝ) * (1 / 9 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      ring
  rw [hclosed r]
  have hpos : 0 < (1 / 8 : ℝ) * (1 / 9 : ℝ) ^ r := by positivity
  linarith

private theorem lemma_4_5_term_bound {n d r N ℓ : Nat} {ε δ : ℝ} {d₀ : Nat}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hd₀2 : 2 ≤ d₀)
    (hgap : δ + 1 / (d₀ : ℝ) < ε / 2) (hd : d₀ ≤ d)
    (hdr : (d : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε))
    (hrr : (r : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (hn_exp : Real.exp (2 * (1 + Real.log 3) / (ε / 2 - 1 / (d₀ : ℝ) - δ)) ≤ (n : ℝ))
    (hn9 : 9 ≤ n) (hN_le : (N : ℝ) ≤ (n : ℝ) ^ (δ * (d : ℝ)))
    (hℓ1 : 1 ≤ ℓ) (hℓr : ℓ ≤ r) :
    let k := ((d + 2) * ℓ) / 2
    1 ≤ k ∧ k ≤ d * ℓ ∧ k ≤ n ∧
    (Nat.choose N ℓ : ℝ) * ((Nat.choose n k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (d * ℓ)) ≤
      (1 / 9 : ℝ) ^ ℓ := by
  intro k
  have hd2 : 2 ≤ d := le_trans hd₀2 hd
  have hk1 : 1 ≤ k := by
    dsimp [k]
    have hmul : 4 ≤ (d + 2) * ℓ := by nlinarith
    omega
  have hk_le_dl : k ≤ d * ℓ := by
    dsimp [k]
    have hmul : (d + 2) * ℓ ≤ 2 * (d * ℓ) := by nlinarith
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdr_prod : (d : ℝ) * (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - ε) := by
    calc (d : ℝ) * (r : ℝ)
        ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hdr hrr (Nat.cast_nonneg r) (by positivity)
      _ = (n : ℝ) ^ (((1 / 2 : ℝ) - ε) + 1 / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((1 : ℝ) - ε) := by ring_nf
  have hk_le_dl_r : (k : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) := by exact_mod_cast hk_le_dl
  have hℓr_r : (ℓ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hℓr
  have hk_le_rpow : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - ε) := by
    calc (k : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) := hk_le_dl_r
      _ ≤ (d : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hℓr_r (Nat.cast_nonneg d)
      _ ≤ (n : ℝ) ^ ((1 : ℝ) - ε) := hdr_prod
  have hkn : k ≤ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hrp1 : (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    rw [Real.rpow_one] at hrp1
    exact Nat.cast_le.mp (hk_le_rpow.trans hrp1)
  refine ⟨hk1, hk_le_dl, hkn, ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_choose :
      (Nat.choose N ℓ : ℝ) ≤ Real.exp (δ * (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ)) := by
    have hnat : Nat.choose N ℓ ≤ N ^ ℓ := by
      calc Nat.choose N ℓ ≤ Nat.choose N ℓ * Nat.factorial ℓ :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos ℓ)
        _ = Nat.descFactorial N ℓ := by
            rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose N ℓ).symm
        _ ≤ N ^ ℓ := Nat.descFactorial_le_pow N ℓ
    have hNpow : (Nat.choose N ℓ : ℝ) ≤ ((n : ℝ) ^ (δ * (d : ℝ))) ^ ℓ := by
      calc (Nat.choose N ℓ : ℝ) ≤ (N : ℝ) ^ ℓ := by exact_mod_cast hnat
        _ ≤ ((n : ℝ) ^ (δ * (d : ℝ))) ^ ℓ := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le ℓ
    have hexp_eq : ((n : ℝ) ^ (δ * (d : ℝ))) ^ ℓ =
        Real.exp (δ * (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_nat_mul]
      congr 1
      ring
    exact hNpow.trans (le_of_eq hexp_eq)
  have hch_cancel :
      (Nat.choose n k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (d * ℓ) ≤
        Real.exp (k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (d * ℓ - k) := by
    have h1 := choose_le_exp_pow (n := n) hk1
    have hmul :
        (Nat.choose n k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (d * ℓ) ≤
          (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (n : ℝ)) ^ (d * ℓ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    refine hmul.trans (le_of_eq ?_)
    have hsplit : d * ℓ = k + (d * ℓ - k) := (Nat.add_sub_of_le hk_le_dl).symm
    conv_lhs => rw [hsplit, pow_add]
    have hcancel : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (n : ℝ)) ^ k =
        (Real.exp 1) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
    have hexpk : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [← mul_assoc, hcancel, hexpk]
  have hk_div_le : (k : ℝ) / (n : ℝ) ≤ Real.exp (-ε * Real.log (n : ℝ)) := by
    have hdiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - ε) / (n : ℝ) :=
      div_le_div_of_nonneg_right hk_le_rpow (le_of_lt hn_pos)
    have hsub : (n : ℝ) ^ ((1 : ℝ) - ε) / (n : ℝ) = Real.exp (-ε * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      conv_lhs => rhs; rw [← Real.exp_log hn_pos]
      rw [← Real.exp_sub]
      congr 1
      ring
    exact hdiv.trans (le_of_eq hsub)
  have hpow_kn :
      ((k : ℝ) / (n : ℝ)) ^ (d * ℓ - k) ≤
        Real.exp (-ε * ((d * ℓ - k : Nat) : ℝ) * Real.log (n : ℝ)) := by
    calc ((k : ℝ) / (n : ℝ)) ^ (d * ℓ - k)
        ≤ (Real.exp (-ε * Real.log (n : ℝ))) ^ (d * ℓ - k) :=
          pow_le_pow_left₀ (by positivity) hk_div_le _
      _ = Real.exp (-ε * ((d * ℓ - k : Nat) : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hexpk_le : Real.exp (k : ℝ) ≤ Real.exp ((d : ℝ) * (ℓ : ℝ)) :=
    Real.exp_le_exp.mpr hk_le_dl_r
  have hk_half : (k : ℝ) ≤ ((d : ℝ) / 2 + 1) * (ℓ : ℝ) := by
    have hnat2 : 2 * k ≤ (d + 2) * ℓ := by
      dsimp [k]
      omega
    have hr2 : (2 : ℝ) * (k : ℝ) ≤ ((d : ℝ) + 2) * (ℓ : ℝ) := by exact_mod_cast hnat2
    linarith
  have hdiff_ge : ((d : ℝ) / 2 - 1) * (ℓ : ℝ) ≤ ((d * ℓ - k : Nat) : ℝ) := by
    rw [Nat.cast_sub hk_le_dl, Nat.cast_mul]
    linarith
  let lam : ℝ := ε / 2 - 1 / (d₀ : ℝ) - δ
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hlog_ge : 2 * (1 + Real.log 3) / lam ≤ Real.log (n : ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log hn_pos]
    exact hn_exp
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hinv_log_le : 1 / Real.log (n : ℝ) ≤ lam / 2 := by
    have h2 : 2 / lam ≤ Real.log (n : ℝ) := by
      calc 2 / lam = (2 * 1) / lam := by ring
        _ ≤ (2 * (1 + Real.log 3)) / lam :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hlam_pos)
        _ ≤ Real.log (n : ℝ) := hlog_ge
    have hmul : 1 ≤ (lam / 2) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ lam / 2)
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      have heq : lam / 2 * (2 / lam) = 1 := by field_simp [hlam_ne]
      linarith
    exact (div_le_iff₀ hlog_pos).mpr (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0_le : (d₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hε_d : ε / (d : ℝ) ≤ 1 / (d₀ : ℝ) := by
    calc ε / (d : ℝ) ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
      _ ≤ 1 / (d₀ : ℝ) := one_div_le_one_div_of_le hd0_pos hd0_le
  have hexp_total :
      δ * (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) + (d : ℝ) * (ℓ : ℝ) +
          (-ε * ((d * ℓ - k : Nat) : ℝ) * Real.log (n : ℝ)) ≤
        -((d : ℝ) * (ℓ : ℝ) * Real.log 3) := by
    have h1 :
        -ε * ((d * ℓ - k : Nat) : ℝ) * Real.log (n : ℝ) ≤
          -ε * (((d : ℝ) / 2 - 1) * (ℓ : ℝ)) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdiff_ge (mul_nonneg (le_of_lt hε0) (le_of_lt hlog_pos))
      linarith
    have hfactor :
        δ * (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) + (d : ℝ) * (ℓ : ℝ) -
            ε * (((d : ℝ) / 2 - 1) * (ℓ : ℝ)) * Real.log (n : ℝ) =
          (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) *
            (δ + 1 / Real.log (n : ℝ) - ε / 2 + ε / (d : ℝ)) := by
      field_simp [ne_of_gt hlog_pos, ne_of_gt hd_pos]
      ring
    have hcoeff : δ + 1 / Real.log (n : ℝ) - ε / 2 + ε / (d : ℝ) ≤ -lam / 2 := by
      dsimp [lam] at *
      linarith [hinv_log_le, hε_d]
    have hdl_log_nn : 0 ≤ (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hcoeff hdl_log_nn
    have hlam_log : Real.log 3 ≤ (lam / 2) * Real.log (n : ℝ) := by
      have h1L : (1 + Real.log 3 : ℝ) ≤ (lam / 2) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ lam / 2)
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        have heq : (lam / 2) * (2 * (1 + Real.log 3) / lam) = 1 + Real.log 3 := by
          field_simp [hlam_ne]
        linarith
      linarith
    have h3 : (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) * (-lam / 2) =
        -((d : ℝ) * (ℓ : ℝ) * ((lam / 2) * Real.log (n : ℝ))) := by ring
    have h4 : (d : ℝ) * (ℓ : ℝ) * Real.log 3 ≤
        (d : ℝ) * (ℓ : ℝ) * ((lam / 2) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlam_log (by positivity)
    linarith
  have h13_eq : Real.exp (-((d : ℝ) * (ℓ : ℝ) * Real.log 3)) = (1 / 3 : ℝ) ^ (d * ℓ) := by
    have hneg : -((d : ℝ) * (ℓ : ℝ) * Real.log 3) = ((d * ℓ : Nat) : ℝ) * (-Real.log 3) := by
      push_cast; ring
    rw [hneg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    congr 1
    norm_num
  have h13_le_19 : (1 / 3 : ℝ) ^ (d * ℓ) ≤ (1 / 9 : ℝ) ^ ℓ := by
    have h2l_le : 2 * ℓ ≤ d * ℓ := Nat.mul_le_mul_right ℓ hd2
    have hpow_le : (1 / 3 : ℝ) ^ (d * ℓ) ≤ (1 / 3 : ℝ) ^ (2 * ℓ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2l_le
    have heq9 : (1 / 3 : ℝ) ^ (2 * ℓ) = (1 / 9 : ℝ) ^ ℓ := by
      rw [pow_mul]
      norm_num
    exact hpow_le.trans (le_of_eq heq9)
  calc (Nat.choose N ℓ : ℝ) * ((Nat.choose n k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (d * ℓ))
      ≤ Real.exp (δ * (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ)) *
          (Real.exp ((d : ℝ) * (ℓ : ℝ)) *
            Real.exp (-ε * ((d * ℓ - k : Nat) : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul hN_choose (hch_cancel.trans (mul_le_mul hexpk_le hpow_kn
          (by positivity) (by positivity))) (by positivity) (by positivity)
    _ = Real.exp (δ * (d : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) + (d : ℝ) * (ℓ : ℝ) +
          (-ε * ((d * ℓ - k : Nat) : ℝ) * Real.log (n : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add, add_assoc]
    _ ≤ Real.exp (-((d : ℝ) * (ℓ : ℝ) * Real.log 3)) := Real.exp_le_exp.mpr hexp_total
    _ = (1 / 3 : ℝ) ^ (d * ℓ) := h13_eq
    _ ≤ (1 / 9 : ℝ) ^ ℓ := h13_le_19

/-- **Lemma 4.5 (`lem:newexpanderexist`):** Fix `ε, δ > 0` and `d₀ ≥ 2` with
`δ + 1 / d₀ < ε / 2`. Then there exists `n₀ ≥ 1` such that for all `n ≥ n₀`, `d`, `r`
satisfying `d₀ ≤ d ≤ n^{1/2 - ε}` and `r ≤ n^{1/2}`, there exists an
`(⌊n^{δ d}⌋, n, d, r, 2)`-boundary expander. -/
theorem lemma_4_5_exists_boundary_expander {ε δ : ℝ} {d₀ : Nat}
    (hε0 : 0 < ε) (_hδ0 : 0 < δ) (hd₀2 : 2 ≤ d₀) (hgap : δ + 1 / (d₀ : ℝ) < ε / 2) :
    ∃ n₀ : Nat, 1 ≤ n₀ ∧ ∀ n d r : Nat, n₀ ≤ n → d₀ ≤ d →
      (d : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      (r : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
      ∃ G : BipartiteGraph (Nat.floor ((n : ℝ) ^ (δ * (d : ℝ)))) n,
        IsBoundedBoundaryExpander G r d 2 := by
  let lam : ℝ := ε / 2 - 1 / (d₀ : ℝ) - δ
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  let n₀ : Nat := Nat.ceil (Real.exp (2 * (1 + Real.log 3) / lam)) + 9
  refine ⟨n₀, by omega, fun n d r hn_ge hd_ge hdr hrr => ?_⟩
  set N : Nat := Nat.floor ((n : ℝ) ^ (δ * (d : ℝ)))
  have hn9 : 9 ≤ n := by omega
  have hd2 : 2 ≤ d := le_trans hd₀2 hd_ge
  have hn_exp : Real.exp (2 * (1 + Real.log 3) / lam) ≤ (n : ℝ) := by
    have hc : Real.exp (2 * (1 + Real.log 3) / lam) ≤
        (Nat.ceil (Real.exp (2 * (1 + Real.log 3) / lam)) : ℝ) :=
      Nat.le_ceil _
    have hle : Nat.ceil (Real.exp (2 * (1 + Real.log 3) / lam)) ≤ n := by omega
    exact hc.trans (Nat.cast_le.mpr hle)
  have hεhalf : ε ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hrp : (n : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  by_cases hN0 : N = 0
  · refine ⟨fun u => Fin.elim0 (hN0 ▸ u), fun u => Fin.elim0 (hN0 ▸ u), fun S _ => ?_⟩
    have hSe : S = ∅ := by
      ext u
      exact Fin.elim0 (hN0 ▸ u)
    subst hSe
    simp
  by_cases hr0 : r = 0
  · refine ⟨fun _ => ∅, fun _ => by simp, fun S hSr => ?_⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    simp
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ (δ * (d : ℝ)) := Nat.floor_le (by positivity)
  have htot_pos : (0 : ℝ) < ((Fintype.card (TupleGraphSpace N n d) : Nat) : ℝ) := by
    rw [tupleGraphSpace_card]
    have : 0 < n ^ (d * N) := pow_pos (by omega) _
    exact_mod_cast this
  classical
  let bad : Finset (TupleGraphSpace N n d) :=
    Finset.univ.filter fun f => ¬ IsBoundedBoundaryExpander (graphOfTuple f) r d 2
  have hterm_frac : ∀ ℓ ∈ Finset.Icc 1 r, ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
      (((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
          ((graphOfTuple f).boundary S).card < 2 * ℓ).card : ℝ) /
        ((n : ℝ) ^ (d * N)) ≤
        (Nat.choose n (((d + 2) * ℓ) / 2) : ℝ) *
          ((((d + 2) * ℓ) / 2 : Nat) / (n : ℝ)) ^ (d * ℓ) := by
    intro ℓ hℓ S hS
    have hℓIcc := Finset.mem_Icc.mp hℓ
    have hScard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
    have htb := lemma_4_5_term_bound hε0 hεhalf hd₀2 hgap hd_ge hdr hrr hn_exp hn9 hN_le
      hℓIcc.1 hℓIcc.2
    set k := ((d + 2) * ℓ) / 2
    have hkn : k ≤ n := htb.2.2.1
    have hk_dl : k ≤ d * ℓ := htb.2.1
    have hsub_bad :
        ((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
            ((graphOfTuple f).boundary S).card < 2 * ℓ) ⊆
          ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun T =>
            (Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
              ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T := by
      intro f hf
      have hf_bd : ((graphOfTuple f).boundary S).card < 2 * ℓ := (Finset.mem_filter.mp hf).2
      have hA9 := eq_A9_two_mul_nhbd_le (graphOfTuple_deg_le f) S
      rw [hScard] at hA9
      have hN_le_k : ((graphOfTuple f).nhbd S).card ≤ k := by
        have hmul_eq : d * ℓ + 2 * ℓ = (d + 2) * ℓ := by ring
        dsimp [k]
        omega
      have hk_univ : k ≤ Fintype.card (Fin n) := by simpa using hkn
      obtain ⟨T, hNT, hTcard⟩ := Finset.exists_superset_card_eq hN_le_k hk_univ
      refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu j => ?_⟩⟩
      exact hNT (mem_nhbd_iff.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hcard_union :
        ((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
            ((graphOfTuple f).boundary S).card < 2 * ℓ).card ≤
          Nat.choose n k * (k ^ (d * ℓ) * n ^ (d * (N - ℓ))) := by
      calc _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun T =>
                (Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                  ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T).card := Finset.card_le_card hsub_bad
        _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T).card := Finset.card_biUnion_le
        _ = ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (k ^ (d * ℓ) * n ^ (d * (N - ℓ))) := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [card_tupleGraphSpace_maps_into S T, (Finset.mem_powersetCard.mp hT).2, hScard]
        _ = Nat.choose n k * (k ^ (d * ℓ) * n ^ (d * (N - ℓ))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
    have hcard_r :
        (((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
            ((graphOfTuple f).boundary S).card < 2 * ℓ).card : ℝ) ≤
          (Nat.choose n k : ℝ) * ((k : ℝ) ^ (d * ℓ) * (n : ℝ) ^ (d * (N - ℓ))) := by
      exact_mod_cast hcard_union
    have hℓN : ℓ ≤ N := by
      have : S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      simpa [hScard] using this
    have hn_r_pos : (0 : ℝ) < (n : ℝ) ^ (d * N) := by positivity
    rw [div_le_iff₀ hn_r_pos]
    refine hcard_r.trans (le_of_eq ?_)
    have hsplit_pow : (n : ℝ) ^ (d * N) = (n : ℝ) ^ (d * ℓ) * (n : ℝ) ^ (d * (N - ℓ)) := by
      rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hℓN]
    rw [hsplit_pow, div_pow]
    have hn_dl_ne : (n : ℝ) ^ (d * ℓ) ≠ 0 := by positivity
    field_simp [hn_dl_ne]
  have hbad_sub :
      bad ⊆
        (Finset.Icc 1 r).biUnion fun ℓ =>
          ((Finset.univ : Finset (Fin N)).powersetCard ℓ).biUnion fun S =>
            (Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
              ((graphOfTuple f).boundary S).card < 2 * ℓ := by
    intro f hf
    have hnot : ¬ IsBoundedBoundaryExpander (graphOfTuple f) r d 2 := (Finset.mem_filter.mp hf).2
    have hfail : ∃ S : Finset (Fin N), S.card ≤ r ∧
        ((graphOfTuple f).boundary S).card < 2 * S.card := by
      by_contra hall
      push Not at hall
      refine hnot ⟨graphOfTuple_deg_le f, fun S hSr => ?_⟩
      exact_mod_cast hall S hSr
    obtain ⟨S, hSr, hSlt⟩ := hfail
    have hS1 : 1 ≤ S.card := by
      by_contra h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe
      simp at hSlt
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSr⟩,
      Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSlt⟩⟩⟩
  have hbad_lt : (bad.card : ℝ) / ((n : ℝ) ^ (d * N)) < 1 := by
    have h1 :
        (bad.card : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc 1 r,
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
              (((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                ((graphOfTuple f).boundary S).card < 2 * ℓ).card : ℝ) := by
      have hnat :
          bad.card ≤
            ∑ ℓ ∈ Finset.Icc 1 r,
              ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
                ((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                  ((graphOfTuple f).boundary S).card < 2 * ℓ).card := by
        calc bad.card
            ≤ ((Finset.Icc 1 r).biUnion fun ℓ =>
                  ((Finset.univ : Finset (Fin N)).powersetCard ℓ).biUnion fun S =>
                    (Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                      ((graphOfTuple f).boundary S).card < 2 * ℓ).card :=
              Finset.card_le_card hbad_sub
          _ ≤ ∑ ℓ ∈ Finset.Icc 1 r,
                (((Finset.univ : Finset (Fin N)).powersetCard ℓ).biUnion fun S =>
                  (Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                    ((graphOfTuple f).boundary S).card < 2 * ℓ).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun ℓ _ => Finset.card_biUnion_le
      exact_mod_cast hnat
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (d * N) := by positivity
    calc (bad.card : ℝ) / ((n : ℝ) ^ (d * N))
        ≤ (∑ ℓ ∈ Finset.Icc 1 r,
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
              (((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                ((graphOfTuple f).boundary S).card < 2 * ℓ).card : ℝ)) /
            ((n : ℝ) ^ (d * N)) := div_le_div_of_nonneg_right h1 (le_of_lt hn_pow_pos)
      _ = ∑ ℓ ∈ Finset.Icc 1 r,
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
              (((Finset.univ : Finset (TupleGraphSpace N n d)).filter fun f =>
                ((graphOfTuple f).boundary S).card < 2 * ℓ).card : ℝ) /
              ((n : ℝ) ^ (d * N)) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun ℓ _ => Finset.sum_div ..
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 r,
            ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
              (Nat.choose n (((d + 2) * ℓ) / 2) : ℝ) *
                ((((d + 2) * ℓ) / 2 : Nat) / (n : ℝ)) ^ (d * ℓ) :=
          Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun S hS => hterm_frac ℓ hℓ S hS
      _ = ∑ ℓ ∈ Finset.Icc 1 r,
            (Nat.choose N ℓ : ℝ) *
              ((Nat.choose n (((d + 2) * ℓ) / 2) : ℝ) *
                ((((d + 2) * ℓ) / 2 : Nat) / (n : ℝ)) ^ (d * ℓ)) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 r, (1 / 9 : ℝ) ^ ℓ := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓIcc := Finset.mem_Icc.mp hℓ
          exact (lemma_4_5_term_bound hε0 hεhalf hd₀2 hgap hd_ge hdr hrr hn_exp hn9 hN_le
            hℓIcc.1 hℓIcc.2).2.2.2
      _ < 1 := geom_sum_one_ninth_lt r
  have hcard_lt : bad.card < Fintype.card (TupleGraphSpace N n d) := by
    have hr_lt : (bad.card : ℝ) < ((Fintype.card (TupleGraphSpace N n d) : Nat) : ℝ) := by
      rw [tupleGraphSpace_card]
      push_cast
      exact (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) ^ (d * N))).mp hbad_lt
    exact Nat.cast_lt.mp hr_lt
  have hnonempty : ((Finset.univ : Finset (TupleGraphSpace N n d)) \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (TupleGraphSpace N n d)) ⊆ bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨f, hf⟩ := hnonempty
  have hf_good : IsBoundedBoundaryExpander (graphOfTuple f) r d 2 := by
    by_contra hnot
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  exact ⟨graphOfTuple f, hf_good⟩

end PNP.BoundaryExpanderPeelingAndClosureCore
