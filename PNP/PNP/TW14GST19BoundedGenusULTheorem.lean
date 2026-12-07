/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BTV09DiscreteGreenPlanarULCore
import PNP.DKLM10PlanarUniformSPLAndMatchingCore
import PNP.AV18KasteleynPlanarNCMatchingCore

/-!
# Minor-Free Triconnected Decompositions & Bounded/`O(log n)`-Genus `UL ∩ coUL` (`TW '09/'14`, `DKTV '12`, `GST '19`)

This module extends planar reachability isolation (`PNP.BTV09DiscreteGreenPlanarULCore`) and
uniform planar bipartite matching (`PNP.DKLM10PlanarUniformSPLAndMatchingCore`) beyond genus zero
along two complementary topological fronts while keeping `NL = UL` and `L = NL` explicitly open:

1. **Triconnected / Two-Separator Decompositions for `K_{3,3}`-Free & `K_5`-Free Graphs (`TW '09`,
   `doi:10.1007/978-3-642-03409-1_29`; `TW '14`, `doi:10.4086/cjtcs.2014.002`):**
   - Derives Euler edge bounds (`D + 12 ≤ 6 * V`, `D + 8 ≤ 4 * V`) from `LT79.PlanarMap.euler` and
     verifies the Euler obstructions for `K_5` and `K_{3,3}`.
   - Formalizes directed positive-weight graphs (`DirWGraph`), `≤ 2`-separator component splits
     (`TwoSepSplit`), and explicit walk compression/expansion (`expandGadgetWalk`, `compressWalk`),
     proving that replacing a `≤ 2`-separated subcomponent with constant-size optimal-weight
     gadget arcs preserves reachability (`tw14_gadget_reach_equiv`) and composes unique
     minimum-weight paths (`tw14_unique_min_composition`).
   - Packages `TW14MinorFreeULInterface` for uniform `K_{3,3}`-free and `K_5`-free reachability in
     `InUL ∩ InCoUL`, mirroring `AV18.EV19OneCrossingMinorFreeInterface`.

2. **Bounded- & `O(log n)`-Genus Surface Maps, Homology Twists, & `2g ≤ c log₂ n` Budget
   (`DKTV '12`, `doi:10.1016/j.jcss.2011.11.002`; `GST '19`, `doi:10.4230/LIPIcs.STACS.2019.34`):**
   - Defines combinatorial orientable surface maps `SurfaceMap V F D g` with generalized Euler
     invariant `2 * |V| + 2 * |F| = |D| + 4 - 4 * g` and edge bound `D + 12 ≤ 6 * |V| + 12 * g`.
   - Defines `2g`-cut homology cocycle systems (`CutSystem`), binary handle-crossing signatures
     (`handleSignature : Fin (2 * g) → Bool`), and radix-weighted homology-twisted 1-forms
     (`twistedForm`), proving **all simple cycles** of every length satisfy nonzero circulation
     (`gst19_twisted_circ_nonzero`) via an exact geometric-series bound.
   - Proves the mandatory **`2g ≤ c log₂ n`** bit-budget boundary (`gst19_signature_poly_bound` vs
     `gst19_superlog_genus_exceeds_poly`), isolating why superlogarithmic genus escapes `O(log n)`
     space, and keeps general `NL = UL` (`OpenGeneralNLvsUL`) and `L = NL` (`OpenGeneralNLvsL`)
     explicitly open.

3. **Choice-Free Kernel `decide` Witnesses:**
   - `k33_k5_nonplanar_euler_decide`: `10 > 3 * 5 - 6` (`K_5`) and `9 > 2 * 6 - 4` (`K_{3,3}`).
   - `gst19_torus4x4_twist_breaks_tie_decide`: concrete `Z_4 × Z_4` genus-1 torus wrap-around
     witness (`2 * 16 + 2 * 16 = 64 + 4 - 4 * 1`), untwisted tie `200 = 200` broken cleanly to
     `200 ≠ 183`, minimum positive twisted weight `21 > 0`, exact curls (`-1` on 15 faces, `+15` on
     `(3, 3)`, total `0`), and nonzero circulation across all simple 4-cycles.
-/

set_option autoImplicit false

namespace PNP.TW14GST19BoundedGenusULTheorem

open scoped BigOperators
open PNP.VLVNLSecondOrder
open PNP.CaiSivakumarSparse
open PNP.LT79
open PNP.BTV09DiscreteGreenPlanarULCore
open PNP.DKLM10PlanarUniformSPLAndMatchingCore
open PNP.RothvossMatchingPolytopeEFLBCore
open PNP.ST17LaminarBlossomIsolationCore
open PNP.AV18KasteleynPlanarNCMatchingCore

/-! ## Section 1: Euler Sparsity & `TW '09/'14` Two-Separator Gadget Reduction -/

section EulerAndTwoSeparator

/-- Planar Euler dart upper bound: if every face of `M : PlanarMap V F D` has at least `3` darts
(`3 * |F| ≤ |D|`), then `|D| + 12 ≤ 6 * |V|` (equivalently `|E| ≤ 3 * |V| - 6`). -/
theorem planarMap_euler_dart_bound {V F D : Type} [Fintype V] [Fintype F] [Fintype D]
    (M : PlanarMap V F D) (hface : 3 * Fintype.card F ≤ Fintype.card D) :
    Fintype.card D + 12 ≤ 6 * Fintype.card V := by
  have he := M.euler
  omega

/-- Bipartite planar Euler dart upper bound: if every face of `M : PlanarMap V F D` has at least `4`
darts (`4 * |F| ≤ |D|`), then `|D| + 8 ≤ 4 * |V|` (equivalently `|E| ≤ 2 * |V| - 4`). -/
theorem planarMap_bipartite_euler_dart_bound {V F D : Type} [Fintype V] [Fintype F] [Fintype D]
    (M : PlanarMap V F D) (hface : 4 * Fintype.card F ≤ Fintype.card D) :
    Fintype.card D + 8 ≤ 4 * Fintype.card V := by
  have he := M.euler
  omega

/-- Component kind in a `TW '14` triconnected / minor-free decomposition: either planar or a
constant-size nonplanar piece (such as `K_5` for `K_{3,3}`-free graphs or `V_8` for `K_5`-free
graphs) of order at most `bound`. -/
inductive ComponentKind : Type where
  -- Planar triconnected or series-parallel piece handled directly via discrete Green's theorem.
  | planar : ComponentKind
  -- Bounded-order nonplanar piece (e.g., `K_5` with `5` vertices or `V_8` with `8` vertices).
  | boundedNonPlanar (bound : Nat) : ComponentKind
  deriving DecidableEq

/-- Directed graph with strictly positive `Nat` edge weights on vertex type `V`. -/
structure DirWGraph (V : Type) where
  -- Optional positive integer weight on directed edge `(u, v)`.
  weight : V → V → Option Nat
  -- Every present directed edge carries strictly positive weight (`≥ 1`).
  pos_weight : ∀ u v w, weight u v = some w → 0 < w

/-- Valid directed walk predicate in a weighted digraph `G`. -/
def IsWWalk {V : Type} (G : DirWGraph V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => (G.weight u v).isSome ∧ IsWWalk G (v :: rest)

/-- Total edge weight of a vertex sequence in `G`. -/
def walkW {V : Type} (G : DirWGraph V) : List V → Nat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => (G.weight u v).getD 0 + walkW G (v :: rest)

/-- Concatenation along a shared junction vertex `x` preserves `IsWWalk` iff both halves are valid
walks. -/
theorem isWWalk_append {V : Type} (G : DirWGraph V) (p₁ : List V) (x : V) (p₂ : List V) :
    IsWWalk G (p₁ ++ x :: p₂) ↔ IsWWalk G (p₁ ++ [x]) ∧ IsWWalk G (x :: p₂) := by
  induction p₁ with
  | nil => simp [IsWWalk]
  | cons a as ih =>
      cases as with
      | nil =>
          simp [IsWWalk]
      | cons b bs =>
          have ih' := ih
          simp only [List.cons_append, IsWWalk] at ih' ⊢
          tauto

/-- Total walk weight is additive across concatenation at a shared junction vertex `x`. -/
theorem walkW_append {V : Type} (G : DirWGraph V) (p₁ : List V) (x : V) (p₂ : List V) :
    walkW G (p₁ ++ x :: p₂) = walkW G (p₁ ++ [x]) + walkW G (x :: p₂) := by
  induction p₁ with
  | nil => simp [walkW]
  | cons a as ih =>
      cases as with
      | nil => simp [walkW]
      | cons b bs =>
          simp only [List.cons_append, walkW] at ih ⊢
          omega

/-- Minimum-weight `s`-to-`t` walk predicate in a weighted digraph `G`. -/
def IsMinWWalk {V : Type} (G : DirWGraph V) (s t : V) (p : List V) : Prop :=
  IsWWalk G p ∧ p.head? = some s ∧ p.getLast? = some t ∧
    ∀ q, IsWWalk G q → q.head? = some s → q.getLast? = some t → walkW G p ≤ walkW G q

/-- Uniqueness of minimum-weight `s`-to-`t` walks in `G`. -/
def UniqueMinWWalk {V : Type} (G : DirWGraph V) (s t : V) : Prop :=
  ∃ p, IsMinWWalk G s t p ∧ ∀ q, IsMinWWalk G s t q → q = p

/-- Every valid walk of at least `2` vertices has strictly positive total weight. -/
theorem walkW_pos_of_len_ge_two {V : Type} (G : DirWGraph V) {u v : V} {rest : List V}
    (hw : IsWWalk G (u :: v :: rest)) : 0 < walkW G (u :: v :: rest) := by
  simp only [IsWWalk] at hw
  cases hwt : G.weight u v with
  | none => rw [hwt] at hw; simp at hw
  | some w =>
      have hpos := G.pos_weight u v w hwt
      simp only [walkW, hwt, Option.getD_some]
      omega

/-- A `≤ 2`-separator split of a directed weighted graph `G` into an outer skeleton `outer` on
`inOuter = true` and an inner subcomponent `inner` attached only at separating vertices `{u₀, v₀}`
(where `u₀ ≠ v₀`). Outer and inner edges never coincide (`(u₀, v₀)` and `(v₀, u₀)` belong solely to
the inner piece / gadget). -/
structure TwoSepSplit (V : Type) where
  -- Outer shell membership indicator (`true` for skeleton vertices, including `u₀` and `v₀`).
  inOuter : V → Bool
  -- First separator vertex.
  u₀ : V
  -- Second separator vertex.
  v₀ : V
  -- The two separator vertices are distinct.
  sep_ne : u₀ ≠ v₀
  -- `u₀` lies in the outer shell.
  u₀_inOuter : inOuter u₀ = true
  -- `v₀` lies in the outer shell.
  v₀_inOuter : inOuter v₀ = true
  -- Directed positive weights of edges in the outer skeleton.
  outer : DirWGraph V
  -- Directed positive weights of edges in the inner subcomponent.
  inner : DirWGraph V
  -- Every outer edge joins two outer vertices.
  outer_domain : ∀ a b w, outer.weight a b = some w → inOuter a = true ∧ inOuter b = true
  -- Outer edges do not short-circuit directly between `u₀` and `v₀`.
  outer_no_sep :
    outer.weight u₀ v₀ = none ∧ outer.weight v₀ u₀ = none
  -- Inner edges lie in the subcomponent `{v | ¬inOuter v} ∪ {u₀, v₀}`.
  inner_domain : ∀ a b w, inner.weight a b = some w →
    (inOuter a = false ∨ a = u₀ ∨ a = v₀) ∧ (inOuter b = false ∨ b = u₀ ∨ b = v₀)
  -- Any outer vertex incident to an inner edge must lie in `{u₀, v₀}`.
  inner_outer_boundary : ∀ a b w, inner.weight a b = some w →
    (inOuter a = true → a = u₀ ∨ a = v₀) ∧ (inOuter b = true → b = u₀ ∨ b = v₀)

/-- Full combined weighted digraph `S.full` formed by combining `outer` and `inner` edges. -/
def TwoSepSplit.full {V : Type} (S : TwoSepSplit V) : DirWGraph V where
  weight a b := match S.outer.weight a b with
    | some w => some w
    | none => S.inner.weight a b
  pos_weight := by
    intro a b w hw
    cases ho : S.outer.weight a b with
    | some w₁ =>
        rw [ho] at hw
        cases hw
        exact S.outer.pos_weight a b w ho
    | none =>
        rw [ho] at hw
        exact S.inner.pos_weight a b w hw

/-- Positive gadget transfer weights across separating pair `(u₀, v₀)` representing optimal
internal reachability inside `S.inner`. -/
structure TwoSepGadgetWeights {V : Type} (S : TwoSepSplit V) where
  -- Optional weight of gadget arc `u₀ → v₀`.
  w_uv : Option Nat
  -- Optional weight of gadget arc `v₀ → u₀`.
  w_vu : Option Nat
  -- Positivity of `w_uv`.
  w_uv_pos : ∀ w, w_uv = some w → 0 < w
  -- Positivity of `w_vu`.
  w_vu_pos : ∀ w, w_vu = some w → 0 < w
  -- Witness walk inside `S.inner` realizing `w_uv`.
  path_uv : ∀ w, w_uv = some w →
    ∃ p, IsWWalk S.inner p ∧ p.head? = some S.u₀ ∧ p.getLast? = some S.v₀ ∧ walkW S.inner p = w
  -- Witness walk inside `S.inner` realizing `w_vu`.
  path_vu : ∀ w, w_vu = some w →
    ∃ p, IsWWalk S.inner p ∧ p.head? = some S.v₀ ∧ p.getLast? = some S.u₀ ∧ walkW S.inner p = w
  -- Optimality: every internal walk from `u₀` to `v₀` has weight at least `w_uv`.
  uv_optimal : ∀ p, IsWWalk S.inner p → p.head? = some S.u₀ → p.getLast? = some S.v₀ →
    ∃ w, w_uv = some w ∧ w ≤ walkW S.inner p
  -- Optimality: every internal walk from `v₀` to `u₀` has weight at least `w_vu`.
  vu_optimal : ∀ p, IsWWalk S.inner p → p.head? = some S.v₀ → p.getLast? = some S.u₀ →
    ∃ w, w_vu = some w ∧ w ≤ walkW S.inner p

/-- Reduced skeleton graph `S.reduced G` obtained by replacing `S.inner` with direct gadget arcs
across `(u₀, v₀)` and `(v₀, u₀)`. -/
def TwoSepSplit.reduced {V : Type} (S : TwoSepSplit V) [DecidableEq V]
    (GW : TwoSepGadgetWeights S) : DirWGraph V where
  weight a b :=
    if a = S.u₀ ∧ b = S.v₀ then GW.w_uv
    else if a = S.v₀ ∧ b = S.u₀ then GW.w_vu
    else S.outer.weight a b
  pos_weight := by
    intro a b w hw
    split_ifs at hw with h1 h2
    · exact GW.w_uv_pos w hw
    · exact GW.w_vu_pos w hw
    · exact S.outer.pos_weight a b w hw

private theorem isWWalk_inner_to_full {V : Type} (S : TwoSepSplit V) {p : List V}
    (hp : IsWWalk S.inner p) : IsWWalk S.full p := by
  induction p with
  | nil => exact hp
  | cons a as ih =>
      cases as with
      | nil => exact True.intro
      | cons b bs =>
          simp only [IsWWalk] at hp ⊢
          refine ⟨?_, ih hp.2⟩
          cases hi : S.inner.weight a b with
          | none => rw [hi] at hp; simp at hp
          | some w =>
              have : (S.full.weight a b).isSome := by
                dsimp only [TwoSepSplit.full]
                cases S.outer.weight a b <;> simp [hi]
              exact this

private theorem walkW_inner_to_full_if_outer_none {V : Type} (S : TwoSepSplit V) {p : List V}
    (hp : IsWWalk S.inner p)
    (h_edge_eq : ∀ a b, (S.inner.weight a b).isSome → S.outer.weight a b = none) :
    walkW S.full p = walkW S.inner p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
          simp only [IsWWalk] at hp
          simp only [walkW]
          have hnone := h_edge_eq a b hp.1
          have hwt : S.full.weight a b = S.inner.weight a b := by
            dsimp only [TwoSepSplit.full]; rw [hnone]
          rw [hwt, ih hp.2]

/-- Disjointness assumption ensuring inner and outer edges never share endpoints `(a, b)`
(always achievable by routing `S.inner` through internal vertices or subdividing separator chords). -/
def TwoSepSplit.DisjointEdges {V : Type} (S : TwoSepSplit V) : Prop :=
  ∀ a b, (S.inner.weight a b).isSome → S.outer.weight a b = none

private lemma getLast?_append_nonempty {α : Type} (p : List α) {q : List α} (hq : q ≠ []) :
    (p ++ q).getLast? = q.getLast? := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      rw [List.cons_append]
      have hne : as ++ q ≠ [] := List.append_ne_nil_of_right_ne_nil as hq
      cases hasq : as ++ q with
      | nil => exact False.elim (hne hasq)
      | cons z zs =>
          rw [← hasq]
          simpa [hasq] using ih

/-- Expand any valid walk `q` in the reduced skeleton `S.reduced GW` to a valid walk in `S.full`
preserving endpoints and exact total weight. -/
theorem tw14_expand_reduced_walk {V : Type} [DecidableEq V] (S : TwoSepSplit V)
    (hdisj : S.DisjointEdges) (GW : TwoSepGadgetWeights S) {s t : V} {q : List V}
    (hq : IsWWalk (S.reduced GW) q) (hs : q.head? = some s) (ht : q.getLast? = some t) :
    ∃ p, IsWWalk S.full p ∧ p.head? = some s ∧ p.getLast? = some t ∧
      walkW S.full p = walkW (S.reduced GW) q := by
  induction q generalizing s with
  | nil => exact False.elim hq
  | cons a as ih =>
      cases as with
      | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hs
          simp only [List.getLast?_singleton, Option.some.injEq] at ht
          refine ⟨[a], True.intro, by simp [hs], by simp [ht], rfl⟩
      | cons b bs =>
          simp only [List.head?_cons, Option.some.injEq] at hs
          simp only [IsWWalk] at hq
          have hlast_b : (b :: bs).getLast? = some t := by
            simpa [List.getLast?_cons_cons] using ht
          obtain ⟨ptail, hptail_w, hptail_hd, hptail_last, hptail_wt⟩ :=
            ih hq.2 rfl hlast_b
          rcases ptail with _ | ⟨b', ptail_rest⟩
          · exact False.elim hptail_w
          · simp only [List.head?_cons, Option.some.injEq] at hptail_hd
            have hptail_w' : IsWWalk S.full (b :: ptail_rest) := hptail_hd ▸ hptail_w
            have hptail_last' : (b :: ptail_rest).getLast? = some t := hptail_hd ▸ hptail_last
            have hptail_wt' : walkW S.full (b :: ptail_rest) = walkW (S.reduced GW) (b :: bs) :=
              hptail_hd ▸ hptail_wt
            have hstep := hq.1
            dsimp only [TwoSepSplit.reduced] at hstep
            by_cases h1 : a = S.u₀ ∧ b = S.v₀
            · cases hw_uv : GW.w_uv with
              | none =>
                  exfalso
                  split_ifs at hstep
                  rw [hw_uv] at hstep; simp at hstep
              | some w =>
                  obtain ⟨puv, hpuv_w, hpuv_hd, hpuv_last, hpuv_wt⟩ := GW.path_uv w hw_uv
                  rcases hpuv_last_eq : puv with _ | ⟨x, xs⟩
                  · rw [hpuv_last_eq] at hpuv_w; exact False.elim hpuv_w
                  · obtain ⟨pref, hpref⟩ : ∃ pref, puv = pref ++ [S.v₀] := by
                      have hne : puv ≠ [] := by rw [hpuv_last_eq]; simp
                      refine ⟨puv.dropLast, ?_⟩
                      have hl : puv.getLast? = some S.v₀ := hpuv_last
                      rw [List.getLast?_eq_some_getLast hne] at hl
                      have hlast_val : puv.getLast hne = S.v₀ := Option.some.inj hl
                      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast_val]
                    have hpuv_full_w : IsWWalk S.full (pref ++ [S.v₀]) := by
                      rw [← hpref]; exact isWWalk_inner_to_full S hpuv_w
                    have hpuv_full_wt : walkW S.full (pref ++ [S.v₀]) = w := by
                      rw [← hpref, walkW_inner_to_full_if_outer_none S hpuv_w hdisj, hpuv_wt]
                    rw [← h1.2] at hpuv_full_w
                    refine ⟨pref ++ b :: ptail_rest, ?_, ?_, ?_, ?_⟩
                    · rw [isWWalk_append]
                      exact ⟨hpuv_full_w, hptail_w'⟩
                    · rw [hpref] at hpuv_hd
                      cases pref with
                      | nil =>
                          simp only [List.nil_append, List.head?_singleton,
                            Option.some.injEq] at hpuv_hd
                          exact absurd hpuv_hd.symm S.sep_ne
                      | cons c cs =>
                          simp only [List.cons_append, List.head?_cons,
                            Option.some.injEq] at hpuv_hd ⊢
                          rw [← hs, h1.1, hpuv_hd]
                    · rw [getLast?_append_nonempty pref (by simp)]
                      exact hptail_last'
                    · rw [walkW_append]
                      rw [← h1.2] at hpuv_full_wt
                      rw [hpuv_full_wt, hptail_wt']
                      dsimp only [walkW, TwoSepSplit.reduced]
                      split_ifs
                      simp only [hw_uv, Option.getD_some]
            · by_cases h2 : a = S.v₀ ∧ b = S.u₀
              · cases hw_vu : GW.w_vu with
                | none =>
                    exfalso
                    split_ifs at hstep
                    rw [hw_vu] at hstep; simp at hstep
                | some w =>
                    obtain ⟨pvu, hpvu_w, hpvu_hd, hpvu_last, hpvu_wt⟩ := GW.path_vu w hw_vu
                    have hne : pvu ≠ [] := by
                      intro hnil; subst hnil; exact False.elim hpvu_w
                    obtain ⟨pref, hpref⟩ : ∃ pref, pvu = pref ++ [S.u₀] := by
                      refine ⟨pvu.dropLast, ?_⟩
                      have hl := hpvu_last
                      rw [List.getLast?_eq_some_getLast hne] at hl
                      have hlast_val := Option.some.inj hl
                      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast_val]
                    have hpvu_full_w : IsWWalk S.full (pref ++ [S.u₀]) := by
                      rw [← hpref]; exact isWWalk_inner_to_full S hpvu_w
                    have hpvu_full_wt : walkW S.full (pref ++ [S.u₀]) = w := by
                      rw [← hpref, walkW_inner_to_full_if_outer_none S hpvu_w hdisj, hpvu_wt]
                    rw [← h2.2] at hpvu_full_w
                    refine ⟨pref ++ b :: ptail_rest, ?_, ?_, ?_, ?_⟩
                    · rw [isWWalk_append]; exact ⟨hpvu_full_w, hptail_w'⟩
                    · rw [hpref] at hpvu_hd
                      cases pref with
                      | nil =>
                          simp only [List.nil_append, List.head?_singleton,
                            Option.some.injEq] at hpvu_hd
                          exact absurd hpvu_hd S.sep_ne
                      | cons c cs =>
                          simp only [List.cons_append, List.head?_cons,
                            Option.some.injEq] at hpvu_hd ⊢
                          rw [← hs, h2.1, hpvu_hd]
                    · rw [getLast?_append_nonempty pref (by simp)]
                      exact hptail_last'
                    · rw [walkW_append]
                      rw [← h2.2] at hpvu_full_wt
                      rw [hpvu_full_wt, hptail_wt']
                      dsimp only [walkW, TwoSepSplit.reduced]
                      split_ifs
                      simp only [hw_vu, Option.getD_some]
              · split_ifs at hstep
                have hfull_step : (S.full.weight a b).isSome := by
                  dsimp only [TwoSepSplit.full]
                  cases ho : S.outer.weight a b with
                  | none => rw [ho] at hstep; simp at hstep
                  | some w => simp
                refine ⟨a :: b :: ptail_rest, ⟨hfull_step, hptail_w'⟩, by simp [hs], ?_, ?_⟩
                · simpa [List.getLast?_cons_cons] using hptail_last'
                · simp only [walkW]
                  cases ho : S.outer.weight a b with
                  | none => rw [ho] at hstep; simp at hstep
                  | some w =>
                      have hfw : S.full.weight a b = some w := by
                        dsimp only [TwoSepSplit.full]; rw [ho]
                      have hrw : (S.reduced GW).weight a b = some w := by
                        dsimp only [TwoSepSplit.reduced]
                        split_ifs
                        exact ho
                      rw [hfw, hrw, Option.getD_some, hptail_wt']

private theorem split_first_outer {V : Type} (S : TwoSepSplit V) :
    ∀ (xs : List V) {t : V},
      IsWWalk S.full xs → xs.getLast? = some t → S.inOuter t = true →
      ∃ (mid : List V) (y : V) (suf : List V),
        xs = mid ++ y :: suf ∧ S.inOuter y = true ∧
        ∀ v ∈ mid, S.inOuter v = false := by
  intro xs t hwalk hlast ht
  induction xs with
  | nil => exact False.elim hwalk
  | cons x xs' ih =>
      by_cases hx : S.inOuter x = true
      · exact ⟨[], x, xs', rfl, hx, fun v hv => by simp at hv⟩
      · have hx_f : S.inOuter x = false := Bool.eq_false_iff.mpr hx
        cases xs' with
        | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast; rw [ht] at hx_f; exact False.elim (Bool.noConfusion hx_f)
        | cons x2 xs2 =>
            simp only [IsWWalk] at hwalk
            have hlast' : (x2 :: xs2).getLast? = some t := by
              simpa [List.getLast?_cons_cons] using hlast
            obtain ⟨mid, y, suf, hsplit, hy, hmid⟩ := ih hwalk.2 hlast'
            refine ⟨x :: mid, y, suf, by rw [hsplit]; rfl, hy, ?_⟩
            intro v hv
            simp only [List.mem_cons] at hv
            rcases hv with rfl | hvm
            · exact hx_f
            · exact hmid v hvm

/-- Every valid walk `p` in `S.full` between outer vertices `s, t` compresses to a valid walk `q`
in the reduced skeleton `S.reduced GW` of total weight `≤ walkW S.full p`. -/
theorem tw14_compress_full_walk {V : Type} [DecidableEq V] (S : TwoSepSplit V)
    (GW : TwoSepGadgetWeights S) {s t : V} {p : List V}
    (hp : IsWWalk S.full p) (hs : p.head? = some s) (ht : p.getLast? = some t)
    (hs_out : S.inOuter s = true) (ht_out : S.inOuter t = true) :
    ∃ q, IsWWalk (S.reduced GW) q ∧ q.head? = some s ∧ q.getLast? = some t ∧
      walkW (S.reduced GW) q ≤ walkW S.full p := by
  -- Strong induction on `p.length`.
  suffices h : ∀ (n : Nat) (p : List V) (s : V),
      p.length ≤ n → IsWWalk S.full p → p.head? = some s → p.getLast? = some t →
      S.inOuter s = true →
      ∃ q, IsWWalk (S.reduced GW) q ∧ q.head? = some s ∧ q.getLast? = some t ∧
        walkW (S.reduced GW) q ≤ walkW S.full p from
    h p.length p s (Nat.le_refl _) hp hs ht hs_out
  intro n
  induction n with
  | zero =>
      intro p s hlen hp _ _ _
      cases p with
      | nil => exact False.elim hp
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro p s hlen hp hs ht hs_out
      cases p with
      | nil => exact False.elim hp
      | cons a as =>
          simp only [List.head?_cons, Option.some.injEq] at hs
          subst hs
          cases as with
          | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at ht
              exact ⟨[a], True.intro, rfl, by simp [ht], Nat.le_refl _⟩
          | cons b bs =>
              simp only [IsWWalk] at hp
              have hlen_tail : (b :: bs).length ≤ n := by simp at hlen ⊢; omega
              have hlast_tail : (b :: bs).getLast? = some t := by
                simpa [List.getLast?_cons_cons] using ht
              -- Case split: is `(a, b)` an outer edge or strictly inner edge?
              cases ho : S.outer.weight a b with
              | some w =>
                  have hdom := S.outer_domain a b w ho
                  obtain ⟨q, hqw, hqhd, hqlast, hqwt⟩ :=
                    ih (b :: bs) b hlen_tail hp.2 rfl hlast_tail hdom.2
                  rcases q with _ | ⟨q0, qs⟩
                  · exact False.elim hqw
                  · simp only [List.head?_cons, Option.some.injEq] at hqhd
                    subst hqhd
                    have hne1 : ¬(a = S.u₀ ∧ q0 = S.v₀) := by
                      intro ⟨ha, hq⟩; subst ha; subst hq; rw [S.outer_no_sep.1] at ho; cases ho
                    have hne2 : ¬(a = S.v₀ ∧ q0 = S.u₀) := by
                      intro ⟨ha, hq⟩; subst ha; subst hq; rw [S.outer_no_sep.2] at ho; cases ho
                    have hred_wt : (S.reduced GW).weight a q0 = some w := by
                      dsimp only [TwoSepSplit.reduced]; split_ifs; exact ho
                    have hfull_wt : S.full.weight a q0 = some w := by
                      dsimp only [TwoSepSplit.full]; rw [ho]
                    refine ⟨a :: q0 :: qs, ⟨by simp [hred_wt], hqw⟩, rfl, ?_, ?_⟩
                    · simpa [List.getLast?_cons_cons] using hqlast
                    · simp only [walkW, hred_wt, hfull_wt, Option.getD_some]; omega
              | none =>
                  have hin_ab : (S.inner.weight a b).isSome := by
                    have := hp.1
                    dsimp only [TwoSepSplit.full] at this
                    rw [ho] at this
                    exact this
                  cases hw_ab : S.inner.weight a b with
                  | none => rw [hw_ab] at hin_ab; simp at hin_ab
                  | some wab =>
                      have ha_sep := (S.inner_outer_boundary a b wab hw_ab).1 hs_out
                      obtain ⟨mid, y, suf, hsplit, hy_out, hmid_false⟩ :=
                        split_first_outer S (b :: bs) hp.2 hlast_tail ht_out
                      have hwalk_all : IsWWalk S.full (a :: (mid ++ y :: suf)) := by
                        rw [← hsplit]; exact ⟨hp.1, hp.2⟩
                      -- Prove `a :: mid ++ [y]` is a valid inner walk with `walkW` accounting.
                      have h_inner_walk :
                          ∀ (u : V) (m : List V) (suf' : List V),
                            IsWWalk S.full (u :: (m ++ y :: suf')) →
                            (S.inOuter u = true → u = S.u₀ ∨ u = S.v₀) →
                            (m = [] → S.outer.weight u y = none) →
                            (∀ v ∈ m, S.inOuter v = false) →
                            IsWWalk S.inner (u :: (m ++ [y])) ∧
                            walkW S.inner (u :: (m ++ [y])) + walkW S.full (y :: suf') =
                              walkW S.full (u :: (m ++ y :: suf')) ∧
                            IsWWalk S.full (y :: suf') := by
                        intro u m
                        induction m generalizing u with
                        | nil =>
                            intro suf' hw _ hm0 _
                            simp only [List.nil_append, IsWWalk, walkW] at hw ⊢
                            have hno := hm0 rfl
                            have hfw : S.full.weight u y = S.inner.weight u y := by
                              dsimp only [TwoSepSplit.full]; rw [hno]
                            rw [hfw] at hw ⊢
                            exact ⟨⟨hw.1, True.intro⟩, by omega, hw.2⟩
                        | cons z zs ihm =>
                            intro suf' hw _ _ hmem
                            simp only [List.cons_append, IsWWalk, walkW] at hw ⊢
                            have hz_false : S.inOuter z = false := hmem z (by simp)
                            have ho_uz : S.outer.weight u z = none := by
                              cases hou : S.outer.weight u z with
                              | none => rfl
                              | some wuz =>
                                  exfalso
                                  have hdom := S.outer_domain u z wuz hou
                                  rw [hz_false] at hdom; exact Bool.noConfusion hdom.2
                            have hfw_uz : S.full.weight u z = S.inner.weight u z := by
                              dsimp only [TwoSepSplit.full]; rw [ho_uz]
                            have hzs_false : ∀ v ∈ zs, S.inOuter v = false :=
                              fun v hv => hmem v (by simp [hv])
                            have hnext_no : zs = [] → S.outer.weight z y = none := by
                              intro _
                              cases hozy : S.outer.weight z y with
                              | none => rfl
                              | some wzy =>
                                  exfalso
                                  have hdom := S.outer_domain z y wzy hozy
                                  rw [hz_false] at hdom; exact Bool.noConfusion hdom.1
                            obtain ⟨hw_tail, hsum_tail, hysuf⟩ :=
                              ihm z suf' hw.2 (fun hzt => by rw [hz_false] at hzt; cases hzt)
                                hnext_no hzs_false
                            rw [hfw_uz] at hw ⊢
                            exact ⟨⟨hw.1, hw_tail⟩, by omega, hysuf⟩
                      have h_a_mid0 : mid = [] → S.outer.weight a y = none := by
                        intro hm0
                        have hsplit0 : b :: bs = y :: suf := by simpa [hm0] using hsplit
                        have hby : b = y := (List.cons.inj hsplit0).1
                        rwa [← hby]
                      obtain ⟨hin_seg, hsum_seg, hw_ysuf⟩ :=
                        h_inner_walk a mid suf hwalk_all (fun _ => ha_sep) h_a_mid0 hmid_false
                      have hy_sep : y = S.u₀ ∨ y = S.v₀ := by
                        -- The last edge of `a :: (mid ++ [y])` is an inner edge targeting `y`.
                        clear hsum_seg hw_ysuf h_inner_walk
                        cases hm_eq : mid with
                        | nil =>
                            rw [hm_eq] at hin_seg
                            dsimp only [List.nil_append, IsWWalk] at hin_seg
                            cases hwy : S.inner.weight a y with
                            | none => rw [hwy] at hin_seg; simp at hin_seg
                            | some wy => exact (S.inner_outer_boundary a y wy hwy).2 hy_out
                        | cons z zs =>
                            rw [hm_eq] at hin_seg
                            have hlast2 : ∃ prev wpy, S.inner.weight prev y = some wpy := by
                              have : ∀ (hd : V) (tl : List V), IsWWalk S.inner (hd :: (tl ++ [y])) →
                                  ∃ prev wpy, S.inner.weight prev y = some wpy := by
                                intro hd tl
                                induction tl generalizing hd with
                                | nil =>
                                    intro h1
                                    dsimp only [List.nil_append, IsWWalk] at h1
                                    cases hwy : S.inner.weight hd y with
                                    | none => rw [hwy] at h1; simp at h1
                                    | some wy => exact ⟨hd, wy, hwy⟩
                                | cons t0 ts ih_tl =>
                                    intro h1
                                    simp only [List.cons_append, IsWWalk] at h1
                                    exact ih_tl t0 h1.2
                              exact this z zs (by simpa [List.cons_append] using hin_seg.2)
                            obtain ⟨prev, wpy, hwy⟩ := hlast2
                            exact (S.inner_outer_boundary prev y wpy hwy).2 hy_out
                      have hlen_ysuf : (y :: suf).length ≤ n := by
                        have hlsplit : (b :: bs).length = mid.length + (y :: suf).length := by
                          rw [hsplit, List.length_append]
                        omega
                      have hlast_ysuf : (y :: suf).getLast? = some t := by
                        rw [← hlast_tail, hsplit, getLast?_append_nonempty mid (by simp)]
                      obtain ⟨qsuf, hqsuf_w, hqsuf_hd, hqsuf_last, hqsuf_wt⟩ :=
                        ih (y :: suf) y hlen_ysuf hw_ysuf rfl hlast_ysuf hy_out
                      have hfull_eq : walkW S.full (a :: (b :: bs)) =
                          walkW S.inner (a :: (mid ++ [y])) + walkW S.full (y :: suf) := by
                        rw [hsplit]; exact hsum_seg.symm
                      by_cases hay : a = y
                      · subst hay
                        refine ⟨qsuf, hqsuf_w, hqsuf_hd, hqsuf_last, ?_⟩
                        omega
                      · have hp_hd : (a :: (mid ++ [y])).head? = some a := rfl
                        have hp_last : (a :: (mid ++ [y])).getLast? = some y := by
                          change ((a :: mid) ++ [y]).getLast? = some y
                          rw [getLast?_append_nonempty (a :: mid) (by simp)]
                          rfl
                        rcases qsuf with _ | ⟨q0, qrest⟩
                        · exact False.elim hqsuf_w
                        · simp only [List.head?_cons, Option.some.injEq] at hqsuf_hd
                          have hqy : q0 = y := hqsuf_hd
                          rcases ha_sep with ha_u | ha_v <;> rcases hy_sep with hy_u | hy_v
                          · exact absurd (ha_u.trans hy_u.symm) hay
                          · have hp_hd' : (a :: (mid ++ [y])).head? = some S.u₀ := by
                              rw [hp_hd, ha_u]
                            have hp_last' : (a :: (mid ++ [y])).getLast? = some S.v₀ := by
                              rw [hp_last, hy_v]
                            obtain ⟨w, hwuv, hwle⟩ := GW.uv_optimal (a :: (mid ++ [y])) hin_seg hp_hd' hp_last'
                            have hred_uv : (S.reduced GW).weight a q0 = some w := by
                              dsimp only [TwoSepSplit.reduced]
                              have hcond : a = S.u₀ ∧ q0 = S.v₀ := ⟨ha_u, hqy.trans hy_v⟩
                              split_ifs
                              exact hwuv
                            refine ⟨a :: q0 :: qrest, ⟨by simp [hred_uv], hqsuf_w⟩, rfl, ?_, ?_⟩
                            · simpa [List.getLast?_cons_cons] using hqsuf_last
                            · have hred_w : walkW (S.reduced GW) (a :: q0 :: qrest) =
                                  w + walkW (S.reduced GW) (q0 :: qrest) := by
                                change ((S.reduced GW).weight a q0).getD 0 +
                                    walkW (S.reduced GW) (q0 :: qrest) = _
                                rw [hred_uv]; rfl
                              rw [hred_w]; omega
                          · have hp_hd' : (a :: (mid ++ [y])).head? = some S.v₀ := by
                              rw [hp_hd, ha_v]
                            have hp_last' : (a :: (mid ++ [y])).getLast? = some S.u₀ := by
                              rw [hp_last, hy_u]
                            obtain ⟨w, hwvu, hwle⟩ := GW.vu_optimal (a :: (mid ++ [y])) hin_seg hp_hd' hp_last'
                            have hne1 : ¬(a = S.u₀ ∧ q0 = S.v₀) := fun h => S.sep_ne (h.1.symm.trans ha_v)
                            have hred_vu : (S.reduced GW).weight a q0 = some w := by
                              dsimp only [TwoSepSplit.reduced]
                              have hcond : a = S.v₀ ∧ q0 = S.u₀ := ⟨ha_v, hqy.trans hy_u⟩
                              split_ifs
                              exact hwvu
                            refine ⟨a :: q0 :: qrest, ⟨by simp [hred_vu], hqsuf_w⟩, rfl, ?_, ?_⟩
                            · simpa [List.getLast?_cons_cons] using hqsuf_last
                            · have hred_w : walkW (S.reduced GW) (a :: q0 :: qrest) =
                                  w + walkW (S.reduced GW) (q0 :: qrest) := by
                                change ((S.reduced GW).weight a q0).getD 0 +
                                    walkW (S.reduced GW) (q0 :: qrest) = _
                                rw [hred_vu]; rfl
                              rw [hred_w]; omega
                          · exact absurd (ha_v.trans hy_v.symm) hay

/-- Exact `TW '14` reachability equivalence across a `≤ 2`-separator: an outer `s`-to-`t` walk
exists in `S.full` iff one exists in the reduced gadget skeleton `S.reduced GW`. -/
theorem tw14_gadget_reach_equiv {V : Type} [DecidableEq V] (S : TwoSepSplit V)
    (hdisj : S.DisjointEdges) (GW : TwoSepGadgetWeights S) {s t : V}
    (hs_out : S.inOuter s = true) (ht_out : S.inOuter t = true) :
    (∃ p, IsWWalk S.full p ∧ p.head? = some s ∧ p.getLast? = some t) ↔
      (∃ q, IsWWalk (S.reduced GW) q ∧ q.head? = some s ∧ q.getLast? = some t) := by
  constructor
  · rintro ⟨p, hp, hhd, hlast⟩
    obtain ⟨q, hqw, hqhd, hqlast, _⟩ := tw14_compress_full_walk S GW hp hhd hlast hs_out ht_out
    exact ⟨q, hqw, hqhd, hqlast⟩
  · rintro ⟨q, hqw, hqhd, hqlast⟩
    obtain ⟨p, hpw, hphd, hplast, _⟩ := tw14_expand_reduced_walk S hdisj GW hqw hqhd hqlast
    exact ⟨p, hpw, hphd, hplast⟩

/-- Minimum-weight path equivalence across a `≤ 2`-separator: the minimum `s-t` weight in `S.full`
equals that in `S.reduced GW`, and whenever `S.reduced GW` possesses a unique minimum-weight walk `q`,
any optimal walk in `S.full` must realize that exact weight. -/
theorem tw14_unique_min_composition {V : Type} [DecidableEq V] (S : TwoSepSplit V)
    (hdisj : S.DisjointEdges) (GW : TwoSepGadgetWeights S) {s t : V}
    (hs_out : S.inOuter s = true) (ht_out : S.inOuter t = true)
    (huniq_red : UniqueMinWWalk (S.reduced GW) s t) :
    ∃ p_opt, IsMinWWalk S.full s t p_opt ∧
      ∀ q, IsMinWWalk (S.reduced GW) s t q → walkW S.full p_opt = walkW (S.reduced GW) q := by
  obtain ⟨q_min, hq_min, _⟩ := huniq_red
  obtain ⟨p_opt, hp_w, hp_hd, hp_last, hp_wt⟩ :=
    tw14_expand_reduced_walk S hdisj GW hq_min.1 hq_min.2.1 hq_min.2.2.1
  refine ⟨p_opt, ⟨hp_w, hp_hd, hp_last, ?_⟩, ?_⟩
  · intro p' hp' hhd' hlast'
    obtain ⟨q', hq'w, hq'hd, hq'last, hq'wt⟩ :=
      tw14_compress_full_walk S GW hp' hhd' hlast' hs_out ht_out
    have hle := hq_min.2.2.2 q' hq'w hq'hd hq'last
    omega
  · intro q hq
    have hq1 := hq.2.2.2 q_min hq_min.1 hq_min.2.1 hq_min.2.2.1
    have hq2 := hq_min.2.2.2 q hq.1 hq.2.1 hq.2.2.1
    omega

/-- **Scoped Thierauf–Wagner (`TW '09` `doi:10.1007/978-3-642-03409-1_29`, `TW '14`
`doi:10.4086/cjtcs.2014.002`) Minor-Free Uniform `UL ∩ coUL` Interface:**
Mirrors `EV19OneCrossingMinorFreeInterface` from `AV18` into logspace unambiguous classes:
logspace triconnected decomposition into planar and bounded-order (`K_5`/`V_8`) components plus
gadget replacement places `K_{3,3}`-free and `K_5`-free directed reachability uniformly in
`InUL ∩ InCoUL ⊆ InNL`. -/
structure TW14MinorFreeULInterface where
  -- Encoded `K_{3,3}`-free directed reachability language.
  k33FreeReach : List Bool → Bool
  -- Encoded `K_5`-free directed reachability language.
  k5FreeReach : List Bool → Bool
  -- `K_{3,3}`-free reachability lies uniformly in `UL ∩ coUL`.
  k33Free_in_ul_inter_coul : InUL k33FreeReach ∧ InCoUL k33FreeReach
  -- `K_5`-free reachability lies uniformly in `UL ∩ coUL`.
  k5Free_in_ul_inter_coul : InUL k5FreeReach ∧ InCoUL k5FreeReach
  -- Companion one-crossing-minor-free `NC` perfect matching witness from `EV '19`.
  ev19Companion : ∀ isOCF : ∀ n : Nat, K2nGraph n → Bool,
    EV19OneCrossingMinorFreeInterface isOCF →
    ∃ k : Nat, InBoolNC k edgeCount2 (fun n G => isOCF n G && generalPMDecideBool n G)

end EulerAndTwoSeparator

/-! ## Section 2: `DKTV '12` / `GST '19` Bounded- & `O(log n)`-Genus Surfaces & `2g ≤ c log₂ n` -/

section BoundedGenusAndHomology

/-- A **combinatorial orientable surface map** of genus `g : Nat` (`DKTV '12`,
`doi:10.1016/j.jcss.2011.11.002`), generalizing `LT79.PlanarMap` (`g = 0`) with Euler relation
`2 * |V| + 2 * |F| = |D| + 4 - 4 * g`. -/
structure SurfaceMap (V F D : Type) [Fintype V] [Fintype F] [Fintype D] (g : Nat) where
  -- Edge involution pairing the two darts of each edge.
  α : D → D
  -- Vertex rotation `σ`: next dart around the same source vertex.
  next : D → D
  -- Inverse vertex rotation `σ⁻¹`.
  prev : D → D
  -- Source vertex of a dart.
  src : D → V
  -- Face lying to the side of a dart.
  face : D → F
  -- `α` is an involution.
  α_invol : ∀ d, α (α d) = d
  -- `α` has no fixed points.
  α_ne : ∀ d, α d ≠ d
  -- `prev` is left inverse to `next`.
  prev_next : ∀ d, prev (next d) = d
  -- `prev` is right inverse to `next`.
  next_prev : ∀ d, next (prev d) = d
  -- `next` fixes source vertex.
  src_next : ∀ d, src (next d) = src d
  -- `φ d = prev (α d)` fixes face.
  face_phi : ∀ d, face (prev (α d)) = face d
  -- Every vertex carries at least one dart.
  src_surj : ∀ v, ∃ d, src d = v
  -- Every face carries at least one dart.
  face_surj : ∀ f, ∃ d, face d = f
  -- Vertices are exact `next`-orbits.
  vertex_orbit : ∀ d d', src d = src d' → ∃ k : Nat, next^[k] d = d'
  -- Faces are exact `φ`-orbits.
  face_orbit : ∀ d d', face d = face d' → ∃ k : Nat, (fun x => prev (α x))^[k] d = d'
  -- Connectedness under `α`, `next`, `prev`.
  connected : ∀ P : D → Prop, (∃ d, P d) → (∀ d, P d → P (α d)) →
    (∀ d, P d → P (next d)) → (∀ d, P d → P (prev d)) → ∀ d, P d
  -- Generalized Euler characteristic `2 |V| - |D| + 2 |F| = 4 - 4 g` written without truncation.
  euler_genus : 2 * Fintype.card V + 2 * Fintype.card F + 4 * g = Fintype.card D + 4

namespace SurfaceMap

variable {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {g : Nat} (M : SurfaceMap V F D g)

/-- Target vertex of a dart on `M`. -/
def tgt (d : D) : V := M.src (M.α d)

/-- Face-boundary step `φ = σ⁻¹ ∘ α`. -/
def phi (d : D) : D := M.prev (M.α d)

include M in
/-- Genus-`g` Euler dart upper bound: if every face has at least `3` darts (`3 * |F| ≤ |D|`),
then `|D| + 12 ≤ 6 * |V| + 12 * g`. -/
theorem euler_dart_bound (hface : 3 * Fintype.card F ≤ Fintype.card D) :
    Fintype.card D + 12 ≤ 6 * Fintype.card V + 12 * g := by
  have he := M.euler_genus
  omega

/-- Embed any planar map `PlanarMap V F D` as a genus-`0` `SurfaceMap V F D 0`. -/
def ofPlanarMap (P : PlanarMap V F D) : SurfaceMap V F D 0 where
  α := P.α
  next := P.next
  prev := P.prev
  src := P.src
  face := P.face
  α_invol := P.α_invol
  α_ne := P.α_ne
  prev_next := P.prev_next
  next_prev := P.next_prev
  src_next := P.src_next
  face_phi := P.face_phi
  src_surj := P.src_surj
  face_surj := P.face_surj
  vertex_orbit := P.vertex_orbit
  face_orbit := P.face_orbit
  connected := P.connected
  euler_genus := by simpa using P.euler

/-- Forgetful projection from a genus-`0` `SurfaceMap V F D 0` back to `PlanarMap V F D`. -/
def toPlanarMap (S : SurfaceMap V F D 0) : PlanarMap V F D where
  α := S.α
  next := S.next
  prev := S.prev
  src := S.src
  face := S.face
  α_invol := S.α_invol
  α_ne := S.α_ne
  prev_next := S.prev_next
  next_prev := S.next_prev
  src_next := S.src_next
  face_phi := S.face_phi
  src_surj := S.src_surj
  face_surj := S.face_surj
  vertex_orbit := S.vertex_orbit
  face_orbit := S.face_orbit
  connected := S.connected
  euler := by simpa using S.euler_genus

/-- Antisymmetric integer 1-form condition on a surface map. -/
def IsAntisymForm (ω : D → Int) : Prop :=
  ∀ d, ω (M.α d) = -ω d

end SurfaceMap

/-- Signed circulation of `ω` around a dart list `C` on surface map `M`. -/
def SurfaceMap.cycleCirc {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {g : Nat}
    (_M : SurfaceMap V F D g) (ω : D → Int) (C : List D) : Int :=
  (C.map ω).sum

/-- Fundamental-polygon / handle homology cut system on a genus-`g` surface map: `2 * g`
antisymmetric `{ -1, 0, 1 }`-valued intersection cocycles measuring signed crossings across a
canonical handle basis (`DKTV '12`, `GST '19`). -/
structure CutSystem {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {g : Nat}
    (M : SurfaceMap V F D g) where
  -- Signed algebraic intersection cocycles for each of the `2 * g` fundamental cut loops.
  cuts : Fin (2 * g) → D → Int
  -- Each cut cocycle is antisymmetric under dart reversal.
  cuts_antisym : ∀ j d, cuts j (M.α d) = -cuts j d
  -- Each edge crosses each cut loop at most once (`|cuts j d| ≤ 1`).
  cuts_bounded : ∀ j d, |cuts j d| ≤ 1

/-- Homology coordinate `h_j(C) = ∑_{d ∈ C} cuts j d` of a cycle `C`. -/
def homCoord {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {g : Nat}
    {M : SurfaceMap V F D g} (CS : CutSystem M) (C : List D) (j : Fin (2 * g)) : Int :=
  (C.map (CS.cuts j)).sum

/-- Modulo-2 handle-crossing signature `σ(C) ∈ Bool^{2g}` used by `GST '19` (`doi:10.4230/LIPIcs.STACS.2019.34`)
to encode handle crossings within an `O(log n)`-bit space budget when `2g ≤ c log₂ n`. -/
def handleSignature {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {g : Nat}
    {M : SurfaceMap V F D g} (CS : CutSystem M) (C : List D) (j : Fin (2 * g)) : Bool :=
  homCoord CS C j % 2 != 0

/-- Radix-twisted homology 1-form `ω₀(d) + ∑_{j < 2g} (M₀ · B^j) · cuts j d`. -/
def twistedForm {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {g : Nat}
    {M : SurfaceMap V F D g} (CS : CutSystem M) (ω₀ : D → Int)
    (M₀ B : Int) (d : D) : Int :=
  ω₀ d + ∑ j : Fin (2 * g), (M₀ * B ^ j.1) * CS.cuts j d

/-- `twistedForm` preserves antisymmetry whenever `ω₀` is antisymmetric. -/
theorem twistedForm_antisym {V F D : Type} [Fintype V] [Fintype F] [Fintype D] {g : Nat}
    {M : SurfaceMap V F D g} (CS : CutSystem M) (ω₀ : D → Int) (hω₀ : M.IsAntisymForm ω₀)
    (M₀ B : Int) : M.IsAntisymForm (twistedForm CS ω₀ M₀ B) := by
  intro d
  dsimp only [twistedForm]
  rw [hω₀ d]
  have hsum : (∑ j : Fin (2 * g), (M₀ * B ^ j.1) * CS.cuts j (M.α d)) =
      -(∑ j : Fin (2 * g), (M₀ * B ^ j.1) * CS.cuts j d) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CS.cuts_antisym j d]
    ring
  rw [hsum]; ring

/-- Linearity of circulation: `cycleCirc (twistedForm CS ω₀ M₀ B) C` decomposes into the planar
disk circulation `cycleCirc ω₀ C` plus the radix-weighted sum of homology coordinates. -/
theorem gst19_twisted_circulation_decomposition {V F D : Type} [Fintype V] [Fintype F]
    [Fintype D] {g : Nat} {M : SurfaceMap V F D g} (CS : CutSystem M) (ω₀ : D → Int)
    (M₀ B : Int) (C : List D) :
    M.cycleCirc (twistedForm CS ω₀ M₀ B) C =
      M.cycleCirc ω₀ C + ∑ j : Fin (2 * g), (M₀ * B ^ j.1) * homCoord CS C j := by
  dsimp only [SurfaceMap.cycleCirc, twistedForm, homCoord]
  induction C with
  | nil => simp
  | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have hd : (∑ j : Fin (2 * g), (M₀ * B ^ j.1) * (CS.cuts j d + (ds.map (CS.cuts j)).sum)) =
          (∑ j : Fin (2 * g), (M₀ * B ^ j.1) * CS.cuts j d) +
          (∑ j : Fin (2 * g), (M₀ * B ^ j.1) * (ds.map (CS.cuts j)).sum) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp only [twistedForm]
      rw [hd, ih]
      ring

private theorem homCoord_abs_le_length {V F D : Type} [Fintype V] [Fintype F] [Fintype D]
    {g : Nat} {M : SurfaceMap V F D g} (CS : CutSystem M) (C : List D) (j : Fin (2 * g)) :
    |homCoord CS C j| ≤ (C.map fun _ => (1 : Int)).sum := by
  dsimp only [homCoord]
  induction C with
  | nil => simp
  | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons]
      have htri := abs_add_le (CS.cuts j d) ((ds.map (CS.cuts j)).sum)
      have h1 := CS.cuts_bounded j d
      linarith

private theorem map_one_sum_eq_length {α : Type} (L : List α) :
    (L.map fun _ => (1 : Int)).sum = (L.length : Int) := by
  induction L with
  | nil => simp
  | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

private theorem geom_sum_mul_sub_one (B : Int) (k : Nat) :
    (B - 1) * (∑ i ∈ Finset.range k, B ^ i) = B ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

private theorem int_abs_add_ne_zero {x y : Int} (h : |x| < |y|) : x + y ≠ 0 := by
  intro heq
  have hx : x = -y := eq_neg_of_add_eq_zero_left heq
  rw [hx, abs_neg] at h
  exact lt_irrefl _ h

/-- **`GST '19` / `DKTV '12` Full-Length Nonzero Homology-Twisted Circulation Theorem:**
Suppose every homologically trivial cycle (`∀ j, homCoord CS C j = 0`) has nonzero disk circulation
under `ω₀`, and `|M.cycleCirc ω₀ C| ≤ baseMax`. Then for any radix `M₀ > baseMax` and
`B ≥ C.length + 1`, the homology-twisted form satisfies `M.cycleCirc (twistedForm CS ω₀ M₀ B) C ≠ 0`
regardless of winding number or cycle length. -/
theorem gst19_nonzero_circ_with_homology_separation {V F D : Type} [Fintype V] [Fintype F]
    [Fintype D] {g : Nat} {M : SurfaceMap V F D g} (CS : CutSystem M) (ω₀ : D → Int)
    (C : List D) (baseMax M₀ B : Int)
    (hM₀ : baseMax + 1 ≤ M₀)
    (hB : (C.length : Int) + 1 ≤ B)
    (h_disk_nonzero : (∀ j : Fin (2 * g), homCoord CS C j = 0) → M.cycleCirc ω₀ C ≠ 0)
    (h_base_bound : |M.cycleCirc ω₀ C| ≤ baseMax) :
    M.cycleCirc (twistedForm CS ω₀ M₀ B) C ≠ 0 := by
  have hbase_nonneg : 0 ≤ baseMax := le_trans (abs_nonneg _) h_base_bound
  rw [gst19_twisted_circulation_decomposition]
  by_cases hall : ∀ j : Fin (2 * g), homCoord CS C j = 0
  · have hsum0 : ∑ j : Fin (2 * g), (M₀ * B ^ j.1) * homCoord CS C j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hall j, mul_zero]
    rw [hsum0, add_zero]
    exact h_disk_nonzero hall
  · push Not at hall
    let S : Finset (Fin (2 * g)) := Finset.univ.filter fun j => homCoord CS C j ≠ 0
    have hS_ne : S.Nonempty := by
      obtain ⟨j₀, hj₀⟩ := hall
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    let k : Fin (2 * g) := S.max' hS_ne
    have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
    have hk_ne : homCoord CS C k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hgt_zero : ∀ j : Fin (2 * g), k < j → homCoord CS C j = 0 := by
      intro j hkj
      by_contra hne
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hle := Finset.le_max' S j hjS
      exact Nat.not_lt.mpr hle hkj
    have hB_ge_one : 1 ≤ B := by linarith [Int.natCast_nonneg C.length]
    have hM₀_pos : 0 < M₀ := by linarith
    have hBk_pos : 0 < B ^ k.1 := pow_pos (by linarith) k.1
    -- Split off the dominant `k` term; all terms `j > k` vanish.
    have hsum_split :
        (∑ j : Fin (2 * g), (M₀ * B ^ j.1) * homCoord CS C j) =
          (∑ j ∈ Finset.univ.erase k, (M₀ * B ^ j.1) * homCoord CS C j) +
            (M₀ * B ^ k.1) * homCoord CS C k := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
    rw [hsum_split, ← add_assoc]
    -- Bound the tail sum over `j ∈ Finset.univ.erase k` via `Finset.range k.1`.
    have hhom_le : ∀ j : Fin (2 * g), |homCoord CS C j| ≤ B - 1 := by
      intro j
      have h1 := homCoord_abs_le_length CS C j
      rw [map_one_sum_eq_length] at h1
      omega
    have htail_eq :
        (∑ j ∈ Finset.univ.erase k, (M₀ * B ^ j.1) * homCoord CS C j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * g) => j.1 < k.1),
            (M₀ * B ^ j.1) * homCoord CS C j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k)
        (fun j : Fin (2 * g) => j.1 < k.1)]
      have hzero_hi :
          (∑ j ∈ (Finset.univ.erase k).filter (fun j : Fin (2 * g) => ¬(j.1 < k.1)),
            (M₀ * B ^ j.1) * homCoord CS C j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 := Finset.mem_filter.mp hj
        have hne_k : j ≠ k := (Finset.mem_erase.mp hj1.1).1
        have hlt : k < j := Fin.lt_def.mpr (by
          have : k.1 ≠ j.1 := fun h => hne_k (Fin.ext h.symm)
          omega)
        rw [hgt_zero j hlt, mul_zero]
      rw [hzero_hi, add_zero]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · intro hj; exact hj.2
      · intro hj; exact ⟨fun heq => by subst heq; exact Nat.lt_irrefl _ hj, hj⟩
    have htail_abs :
        |∑ j ∈ Finset.univ.erase k, (M₀ * B ^ j.1) * homCoord CS C j| ≤
          M₀ * (B ^ k.1 - 1) := by
      rw [htail_eq]
      calc
        |∑ j ∈ Finset.univ.filter (fun j : Fin (2 * g) => j.1 < k.1),
            (M₀ * B ^ j.1) * homCoord CS C j|
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * g) => j.1 < k.1),
                |(M₀ * B ^ j.1) * homCoord CS C j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * g) => j.1 < k.1),
              (M₀ * B ^ j.1) * (B - 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hpow_nonneg : 0 ≤ M₀ * B ^ j.1 :=
              mul_nonneg (le_of_lt hM₀_pos) (pow_nonneg (by linarith) _)
            rw [abs_of_nonneg hpow_nonneg]
            exact mul_le_mul_of_nonneg_left (hhom_le j) hpow_nonneg
        _ ≤ ∑ i ∈ Finset.range k.1, (M₀ * B ^ i) * (B - 1) := by
            -- Embed `Fin (2*g)` with `j.1 < k.1` into `Finset.range k.1` via `Fin.val`.
            have himg :
                (Finset.univ.filter (fun j : Fin (2 * g) => j.1 < k.1)).image Fin.val ⊆
                  Finset.range k.1 := by
              intro i hi
              rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            calc
              (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * g) => j.1 < k.1),
                  (M₀ * B ^ j.1) * (B - 1))
                  = ∑ i ∈ (Finset.univ.filter (fun j : Fin (2 * g) => j.1 < k.1)).image Fin.val,
                      (M₀ * B ^ i) * (B - 1) := by
                    symm
                    refine Finset.sum_image fun a _ b _ hab => Fin.ext hab
              _ ≤ ∑ i ∈ Finset.range k.1, (M₀ * B ^ i) * (B - 1) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg himg fun i _ _ => ?_
                    exact mul_nonneg (mul_nonneg (le_of_lt hM₀_pos) (pow_nonneg (by linarith) _))
                      (by linarith)
        _ = M₀ * ((B - 1) * ∑ i ∈ Finset.range k.1, B ^ i) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = M₀ * (B ^ k.1 - 1) := by rw [geom_sum_mul_sub_one B k.1]
    have hrest_abs :
        |M.cycleCirc ω₀ C + ∑ j ∈ Finset.univ.erase k, (M₀ * B ^ j.1) * homCoord CS C j| <
          |(M₀ * B ^ k.1) * homCoord CS C k| := by
      have hcoef : 1 ≤ |homCoord CS C k| := by
        rcases le_or_gt 0 (homCoord CS C k) with hge | hlt
        · rw [abs_of_nonneg hge]; omega
        · rw [abs_of_neg hlt]; omega
      have hmain_ge : M₀ * B ^ k.1 ≤ |(M₀ * B ^ k.1) * homCoord CS C k| := by
        rw [abs_mul, abs_of_pos (mul_pos hM₀_pos hBk_pos)]
        exact le_mul_of_one_le_right (mul_nonneg (le_of_lt hM₀_pos) (le_of_lt hBk_pos)) hcoef
      have htri := abs_add_le (M.cycleCirc ω₀ C)
        (∑ j ∈ Finset.univ.erase k, (M₀ * B ^ j.1) * homCoord CS C j)
      have hl : M₀ * B ^ k.1 - 1 ≥ baseMax + M₀ * (B ^ k.1 - 1) := by nlinarith
      omega
    exact int_abs_add_ne_zero hrest_abs

/-- Integer floor base-2 logarithm (`log2Floor 0 = 0`, `log2Floor n = ⌊log₂ n⌋` for `n ≥ 1`). -/
def log2Floor (n : Nat) : Nat :=
  if h : 1 < n then 1 + log2Floor (n / 2) else 0
termination_by n

/-- Lower-bound property: `2 ^ log2Floor n ≤ n` for all `n ≥ 1`. -/
theorem two_pow_log2Floor_le {n : Nat} (hn : 1 ≤ n) : 2 ^ log2Floor n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      unfold log2Floor
      split_ifs with hlt
      · have hhalf_ge : 1 ≤ n / 2 := by omega
        have hih := ih (n / 2) (by omega) hhalf_ge
        rw [Nat.pow_add, Nat.pow_one]
        omega
      · simp; omega

/-- Strict upper-bound property: `n < 2 ^ (log2Floor n + 1)` for every `n : Nat`. -/
theorem lt_two_pow_log2Floor_succ (n : Nat) : n < 2 ^ (log2Floor n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      unfold log2Floor
      split_ifs with hlt
      · have hih := ih (n / 2) (by omega)
        have : log2Floor (n / 2) + 1 ≤ 1 + log2Floor (n / 2) := by omega
        calc
          n ≤ 2 * (n / 2) + 1 := by omega
          _ < 2 * 2 ^ (log2Floor (n / 2) + 1) := by omega
          _ = 2 ^ (1 + log2Floor (n / 2) + 1) := by
              rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; ring
      · simp; omega

/-- **Mandatory `GST '19` `2g ≤ c log₂ n` Polynomial Signature Budget Theorem:**
Under the logarithmic genus guard `2 * g ≤ c * log2Floor n` (with `1 ≤ n`), the total number
of `F_2^{2g}` handle-crossing signatures (`2 ^ (2 * g)`) is polynomially bounded by `n ^ c`. -/
theorem gst19_signature_poly_bound_of_log_genus {g c n : Nat} (hn : 1 ≤ n)
    (hg : 2 * g ≤ c * log2Floor n) :
    2 ^ (2 * g) ≤ n ^ c := by
  calc
    2 ^ (2 * g) ≤ 2 ^ (c * log2Floor n) := Nat.pow_le_pow_right (by omega) hg
    _ = (2 ^ log2Floor n) ^ c := by rw [Nat.pow_mul']
    _ ≤ n ^ c := Nat.pow_le_pow_left (two_pow_log2Floor_le hn) c

/-- **Bit-Budget Variant (`O(log n)` Bit-Length Weights):**
Any weight magnitude requiring `totalBits ≤ c * log2Floor n` bits stays polynomially bounded by
`n ^ c`. -/
theorem gst19_weight_poly_bound_of_log_bits {totalBits c n : Nat} (hn : 1 ≤ n)
    (hbits : totalBits ≤ c * log2Floor n) :
    2 ^ totalBits ≤ n ^ c := by
  calc
    2 ^ totalBits ≤ 2 ^ (c * log2Floor n) := Nat.pow_le_pow_right (by omega) hbits
    _ = (2 ^ log2Floor n) ^ c := by rw [Nat.pow_mul']
    _ ≤ n ^ c := Nat.pow_le_pow_left (two_pow_log2Floor_le hn) c

/-- **Superlogarithmic Genus Failure Guard (`GST '19` Scope Boundary):**
Whenever `c * (log2Floor n + 1) < 2 * g` (e.g., `g = ω(log n)`), the `2 ^ (2 * g)` handle-signature
space strictly exceeds the polynomial bound `n ^ c`, preventing `O(log n)`-space signature tracking
or logarithmic-bit homology isolation. -/
theorem gst19_superlog_genus_exceeds_poly {g c n : Nat}
    (hg : c * (log2Floor n + 1) < 2 * g) :
    n ^ c < 2 ^ (2 * g) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul] at hg
    simp only [Nat.pow_zero]
    exact Nat.one_lt_two_pow (by omega)
  · calc
      n ^ c < (2 ^ (log2Floor n + 1)) ^ c :=
          Nat.pow_lt_pow_left (lt_two_pow_log2Floor_succ n) hc
      _ = 2 ^ (c * (log2Floor n + 1)) := by rw [← Nat.pow_mul']
      _ < 2 ^ (2 * g) := Nat.pow_lt_pow_right (by omega) hg

/-- Explicitly open `L = NL` separation predicate. -/
def OpenGeneralNLvsL : Prop :=
  ∀ L : List Bool → Bool, InNL L → InL L

/-- **Scoped Gupta–Sharma–Tewari (`GST '19`, `doi:10.4230/LIPIcs.STACS.2019.34`) & `DKTV '12`
(`doi:10.1016/j.jcss.2011.11.002`) Bounded- & `O(log n)`-Genus `UL ∩ coUL` Interface:**
Packages uniform logspace unambiguous reachability across constant-genus (`g = O(1)`) and
logarithmic-genus (`2 * g ≤ c * log2Floor n`) surface-embedded graphs, while keeping general
`NL = UL` (`OpenGeneralNLvsUL`) and `L = NL` (`OpenGeneralNLvsL`) strictly open. -/
structure GST19BoundedGenusULInterface where
  -- Constant bound `c` for the logarithmic genus regime `2 * g ≤ c * log2Floor n`.
  genusConst : Nat
  -- Surface-embedded directed reachability restricted to genus `2 * g ≤ genusConst * log₂ n`.
  boundedLogGenusReach : List Bool → Bool
  -- Every instance satisfies the `2 * g ≤ genusConst * log₂ n` handle-signature guard.
  handle_budget_ok : ∀ n g : Nat, 1 ≤ n → 2 * g ≤ genusConst * log2Floor n →
    2 ^ (2 * g) ≤ n ^ genusConst
  -- Logarithmic-genus directed reachability lies uniformly in `UL ∩ coUL`.
  logGenusReach_in_ul_inter_coul :
    InUL boundedLogGenusReach ∧ InCoUL boundedLogGenusReach
  -- Inclusion into `InNL` via `BTV09.inUL_subset_inNL`.
  logGenusReach_in_nl : InNL boundedLogGenusReach
  -- General `NL = UL` remains explicitly open and unassumed.
  open_nl_eq_ul : Prop := OpenGeneralNLvsUL
  -- General `L = NL` remains explicitly open and unassumed.
  open_l_eq_nl : Prop := OpenGeneralNLvsL

end BoundedGenusAndHomology

/-! ## Section 3: Choice-Free Kernel `decide` Witnesses -/

section TorusAndEulerWitnesses

/-- Choice-free verification of the Euler non-planarity obstructions for `K_5` (`10 > 3 * 5 - 6`)
and `K_{3,3}` (`9 > 2 * 6 - 4`). -/
theorem k33_k5_nonplanar_euler_decide :
    (3 * 5 - 6 < 10) ∧ (2 * 6 - 4 < 9) := by
  decide

/-- Vertex set `Z_4 × Z_4` of the `4 × 4` torus grid (`16` vertices). -/
abbrev Torus4V : Type := Fin 4 × Fin 4

/-- Face set `Z_4 × Z_4` of the `4 × 4` torus grid (`16` square faces). -/
abbrev Torus4F : Type := Fin 4 × Fin 4

/-- Dart set `Z_4 × Z_4 × Fin 4` (`64` darts: directions `0=E, 1=N, 2=W, 3=S`). -/
abbrev Torus4D : Type := Fin 4 × Fin 4 × Fin 4

/-- Torus dart source vertex `(x, y)`. -/
def t4Src (d : Torus4D) : Torus4V := (d.1, d.2.1)

/-- Torus edge reversal `α`: steps in direction `dir` mod `4` and flips direction `(dir + 2) % 4`. -/
def t4Alpha (d : Torus4D) : Torus4D :=
  match d.2.2 with
  | ⟨0, _⟩ => (d.1 + 1, d.2.1, ⟨2, by omega⟩)
  | ⟨1, _⟩ => (d.1, d.2.1 + 1, ⟨3, by omega⟩)
  | ⟨2, _⟩ => (d.1 + 3, d.2.1, ⟨0, by omega⟩)
  | ⟨3, _⟩ => (d.1, d.2.1 + 3, ⟨1, by omega⟩)

/-- Torus target vertex `t4Src (t4Alpha d)`. -/
def t4Tgt (d : Torus4D) : Torus4V := t4Src (t4Alpha d)

/-- Counter-clockwise vertex rotation `next` (`dir ↦ (dir + 1) % 4`). -/
def t4Next (d : Torus4D) : Torus4D :=
  (d.1, d.2.1, ⟨(d.2.2.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩)

/-- Clockwise vertex rotation `prev` (`dir ↦ (dir + 3) % 4`). -/
def t4Prev (d : Torus4D) : Torus4D :=
  (d.1, d.2.1, ⟨(d.2.2.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩)

/-- Face boundary step `φ d = t4Prev (t4Alpha d)`. -/
def t4Phi (d : Torus4D) : Torus4D := t4Prev (t4Alpha d)

/-- Left-hand face coordinate `(fx, fy) ∈ Z_4 × Z_4` of dart `(x, y, dir)`. -/
def t4Face (d : Torus4D) : Torus4F :=
  match d.2.2 with
  | ⟨0, _⟩ => (d.1, d.2.1)
  | ⟨1, _⟩ => (d.1 + 3, d.2.1)
  | ⟨2, _⟩ => (d.1 + 3, d.2.1 + 3)
  | ⟨3, _⟩ => (d.1, d.2.1 + 3)

/-- Homology-twisted antisymmetric 1-form `ω(x, y, dir)` on the `4 × 4` torus with interior face
curl `-1`, punctured face `(3, 3)` curl `+15`, horizontal cut weight `tx` at `x = 3`, and vertical
cut weight `ty` at `y = 3` (verified sign orientation `s_n = -1, s_e = 1`). -/
def t4Om (tx ty : Int) (d : Torus4D) : Int :=
  let x : Int := (d.1.1 : Int)
  let y : Int := (d.2.1.1 : Int)
  match d.2.2 with
  | ⟨0, _⟩ => y + (if d.1 == ⟨3, by omega⟩ then tx else 0)
  | ⟨1, _⟩ => if d.2.1 == ⟨3, by omega⟩ then (-4 * x + ty) else 0
  | ⟨2, _⟩ =>
      let px := d.1 + 3
      (0 : Int) - (y + (if px == ⟨3, by omega⟩ then tx else 0))
  | ⟨3, _⟩ =>
      let py := d.2.1 + 3
      (0 : Int) - (if py == ⟨3, by omega⟩ then (-4 * x + ty) else 0)

/-- Positive edge weight `base + t4Om tx ty d` on `Z_4 × Z_4`. -/
def t4Weight (base tx ty : Int) (d : Torus4D) : Int :=
  base + t4Om tx ty d

/-- Face curl around unit square `(fx, fy)` traversing E, N, W, S along `t4Phi`. -/
def t4FaceCurl (tx ty : Int) (f : Torus4F) : Int :=
  let d0 : Torus4D := (f.1, f.2, ⟨0, by omega⟩)
  let d1 := t4Phi d0
  let d2 := t4Phi d1
  let d3 := t4Phi d2
  t4Om tx ty d0 + t4Om tx ty d1 + t4Om tx ty d2 + t4Om tx ty d3

/-- Weight of a path encoded by start vertex `v` and list of `Fin 4` directions. -/
def t4DirPathWeight (base tx ty : Int) (v : Torus4V) : List (Fin 4) → Int
  | [] => 0
  | dir :: rest =>
      let d : Torus4D := (v.1, v.2, dir)
      t4Weight base tx ty d + t4DirPathWeight base tx ty (t4Tgt d) rest

/-- Endpoint of a direction walk starting at `v`. -/
def t4DirPathEnd (v : Torus4V) : List (Fin 4) → Torus4V
  | [] => v
  | dir :: rest => t4DirPathEnd (t4Tgt (v.1, v.2, dir)) rest

/-- Exhaustive Boolean check that every simple closed 4-cycle `(v0, d0, d1, d2, d3)` on `Z_4 × Z_4`
has nonzero `t4Om tx ty` circulation. -/
def t4AllSimple4CyclesNonzero (tx ty : Int) : Bool :=
  (List.finRange 4).all fun x0 =>
    (List.finRange 4).all fun y0 =>
      (List.finRange 4).all fun d0 =>
        let p0 : Torus4D := (x0, y0, d0)
        let v1 := t4Tgt p0
        (List.finRange 4).all fun d1 =>
          let p1 : Torus4D := (v1.1, v1.2, d1)
          let v2 := t4Tgt p1
          (List.finRange 4).all fun d2 =>
            let p2 : Torus4D := (v2.1, v2.2, d2)
            let v3 := t4Tgt p2
            (List.finRange 4).all fun d3 =>
              let p3 : Torus4D := (v3.1, v3.2, d3)
              let v4 := t4Tgt p3
              let v0 : Torus4V := (x0, y0)
              if v4 == v0 && v1 != v0 && v2 != v0 && v2 != v1 &&
                 v3 != v0 && v3 != v1 && v3 != v2 then
                t4Om tx ty p0 + t4Om tx ty p1 + t4Om tx ty p2 + t4Om tx ty p3 != 0
              else true

/-- Exhaustive Boolean verification of `Z_4 × Z_4` genus-1 rotation-system and form invariants:
`α` involution/non-fixedness, `prev`/`next` inverse laws, `src_next`, `face_phi`, and
antisymmetry of `t4Om 17 (-67)`. -/
def t4RotationAndFormChecks : Bool :=
  (List.finRange 4).all fun x =>
    (List.finRange 4).all fun y =>
      (List.finRange 4).all fun dir =>
        let d : Torus4D := (x, y, dir)
        t4Alpha (t4Alpha d) == d &&
        t4Alpha d != d &&
        t4Prev (t4Next d) == d &&
        t4Next (t4Prev d) == d &&
        t4Src (t4Next d) == t4Src d &&
        t4Face (t4Phi d) == t4Face d &&
        t4Om 17 (-67) (t4Alpha d) == -t4Om 17 (-67) d

/-- **Choice-Free Kernel `decide` Witness on the `Z_4 × Z_4` Genus-1 Torus (`GST '19` / `DKTV '12`):**
Verifies all finite invariants of the `4 × 4` torus (`16` vertices, `16` faces, `64` darts, `g = 1`)
without axioms or `Classical.choice`:
1. Euler genus-1 identity `2 * 16 + 2 * 16 + 4 * 1 = 64 + 4` (`68 = 68`).
2. Every dart satisfies rotation-system axioms and antisymmetry (`t4RotationAndFormChecks = true`).
3. With `base = 100`, `tx = 17`, `ty = -67`, all `64` directed edge weights are `≥ 21 > 0`.
4. **Untwisted wrap tie (`tx = 0, ty = 0`)**: eastward path `(0,0) → E → (1,0) → E → (2,0)` and
   westward wrap-around `(0,0) → W → (3,0) → W → (2,0)` tie identically at `200 = 200`.
5. **Homology-twisted separation (`tx = 17, ty = -67`)**: the tie breaks cleanly to `200 ≠ 183`.
6. Face curls evaluate to `-1` on all `15` faces `(fx, fy) ≠ (3, 3)`, `+15` on `(3, 3)`, and sum
   to `0` across the closed torus.
7. Every simple 4-cycle on `Z_4 × Z_4` has nonzero twisted circulation
   (`t4AllSimple4CyclesNonzero 17 (-67) = true`). -/
theorem gst19_torus4x4_twist_breaks_tie_decide :
    (2 * 16 + 2 * 16 + 4 * 1 = 64 + 4) ∧
    (t4RotationAndFormChecks = true) ∧
    ((List.finRange 4).all fun x => (List.finRange 4).all fun y =>
      (List.finRange 4).all fun dir => t4Weight 100 17 (-67) (x, y, dir) >= 21) ∧
    (let s0 : Torus4V := (0, 0)
     let pathE : List (Fin 4) := [⟨0, by omega⟩, ⟨0, by omega⟩]
     let pathW : List (Fin 4) := [⟨2, by omega⟩, ⟨2, by omega⟩]
     t4DirPathEnd s0 pathE = (2, 0) ∧
     t4DirPathEnd s0 pathW = (2, 0) ∧
     t4DirPathWeight 100 0 0 s0 pathE = 200 ∧
     t4DirPathWeight 100 0 0 s0 pathW = 200 ∧
     t4DirPathWeight 100 17 (-67) s0 pathE = 200 ∧
     t4DirPathWeight 100 17 (-67) s0 pathW = 183) ∧
    ((List.finRange 4).all fun fx => (List.finRange 4).all fun fy =>
      let c := t4FaceCurl 17 (-67) (fx, fy)
      if fx == ⟨3, by omega⟩ && fy == ⟨3, by omega⟩ then c == 15 else c == -1) ∧
    ((List.finRange 4).foldl (fun acc fx =>
        acc + (List.finRange 4).foldl (fun acc2 fy => acc2 + t4FaceCurl 17 (-67) (fx, fy)) 0) 0 = 0) ∧
    (t4AllSimple4CyclesNonzero 17 (-67) = true) := by
  decide

end TorusAndEulerWitnesses

end PNP.TW14GST19BoundedGenusULTheorem
