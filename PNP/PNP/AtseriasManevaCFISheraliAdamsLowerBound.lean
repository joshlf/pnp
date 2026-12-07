/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasManevaSAToCountingLogicSandwich
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Cai–Fürer–Immerman Graphs & Unconditional `Ω(n)` Sherali–Adams Lower Bounds for Graph Isomorphism

This module constructs explicit families of **unlabeled**, non-isomorphic simple Cai–Fürer–Immerman
(`CFI`) graph pairs `(G₀, G₁)` over 3-regularized `explicitMGTGraph n` expanders, and applies the
Atserias–Maneva Sandwich Theorem (`PNP.AtseriasManevaSAToCountingLogicSandwich`) to derive
unconditional linear `Ω(N)` lower bounds for Sherali–Adams, `k`-variable Counting Logic `C^k`,
and `k`-dimensional oblivious Weisfeiler–Leman (`k-OWL`) on Graph Isomorphism:

1. **Expander Giant-Component Extraction (`Section 1`):**
   - For any `(n / 2, C_exp)`-vertex expander `G : SimpleGraphSpec n` and any deleted vertex set
     `S : Finset (Fin n)` satisfying `4 * C_exp * S.card + 4 ≤ n`, proves via greedy component
     accumulation that `G \ S` contains a connected component of size `> n / 2`
     (`expander_giant_component`), and that any two nested giant components (`S₁ ⊆ S₂`) intersect
     (`giant_component_intersect`).

2. **3-Regularization `cubicGraph` of Bounded-Degree Graphs (`Section 2`):**
   - Replaces each vertex `u` of degree `d(u) ≥ 2` in `G` with a `(d(u) + 4)`-cycle augmented by
     two length-2 chords on its four tail vertices, yielding a simple 3-regular graph
     `cubicGraph G : SimpleGraphSpec (cubicNumV G)` (`cubicGraph_three_regular`) with
     `cubicNumV G ≤ (Δ + 4) * n` (for `explicitMGTGraph n`, `cubicNumV ≤ 26 * n`) that lifts
     avoiding reachability from `G` (`cubicGraph_lift_reach`).

3. **Unlabeled 3-Regular Cai–Fürer–Immerman Graphs & Global Parity Non-Isomorphism (`Section 3`):**
   - Given any 3-regular simple graph `B : SimpleGraphSpec M` (`E` edges, `2 * E = 3 * M`) and
     vertex charge `f : Fin M → Bool`, builds `cfiGraph B hreg f : SimpleGraphSpec (4 * M + 2 * E)`
     with `4` parity-constrained vertices per base vertex (degree `3`) and `2` adjacent twin
     vertices per base edge (degree `5`).
   - Proves `cfiGraph_not_iso_of_parity_ne`: whenever `f₀` and `f₁` have opposite total `𝔽₂`
     charge parity, `IsEmpty (GraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁))` — even against
     arbitrary unlabeled graph isomorphisms permuting base vertices!

4. **Robber-Escape Bijective `k`-Pebble Strategy on CFI Graphs (`Section 4`):**
   - Formalizes `HasGiantEscape B v₀ k` and constructs gadget-wise edge-flipping bijections
     yielding an explicit `BijPebbleStrategy` (`cfiGraph_bijPebble_win_of_giantEscape`) on
     `(cfiGraph B hreg allFalse, cfiGraph B hreg (delta v₀))`.

5. **Unconditional Linear `Ω(N)` Sherali–Adams, `C^{Ω(N)}`, & `Ω(N)-WL` Lower Bounds (`Section 5`):**
   - Instantiates on `cubicGraph (explicitMGTGraph n)` for every `n ≥ 256` (`N ≤ 182 * n`,
     `k = n / 256 ≥ 1`, `N ≤ 46592 * (k + 1)`), proving `atserias_maneva_cfi_linear_sa_lower_bound`:
     `G₀ ≇ G₁`, `DuplicatorWinsBijPebble G₀ G₁ k`, `CountingLogicEquiv G₀ G₁ k`,
     `KWLIndistinguishable G₀ G₁ k`, `Nonempty (SALevelSolution G₀ G₁ k)`,
     `Nonempty (SALinearIsoSolution G₀ G₁ (k - 1))`, and
     `∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree`.

## References

- Jin-Yi Cai, Martin Fürer, and Neil Immerman (1992), *An optimal lower bound on the number of
  variables for graph identification*, Combinatorica 12(4):389–410.
- Albert Atserias and Elitza Maneva (2013), *Sherali–Adams relaxations and indistinguishability
  in counting logics*, SIAM J. Comput. 42(1):112–137.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasManevaCFISheraliAdamsLowerBound

open Classical
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.SheraliAdamsCore

/-! ## Section 1: Expander Giant-Component Extraction -/

/-- Connected component of vertex `u` in `G \ S` (vertices reachable from `u` while avoiding `S`). -/
noncomputable def compOf {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => GraphReachIn G (fun w => decide (w ∉ S)) u v

/-- Any vertex `v ∈ compOf G S u` satisfies `v ∉ S`. -/
theorem not_mem_of_mem_compOf {n : Nat} {G : SimpleGraphSpec n} {S : Finset (Fin n)}
    {u v : Fin n} (hv : v ∈ compOf G S u) : v ∉ S := by
  have hr : GraphReachIn G (fun w => decide (w ∉ S)) u v := (Finset.mem_filter.mp hv).2
  clear hv
  induction hr with
  | refl hu => exact of_decide_eq_true hu
  | step _ _ _ ih => exact ih

/-- If `u ∉ S`, then `u ∈ compOf G S u`. -/
theorem mem_compOf_self {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n))
    {u : Fin n} (hu : u ∉ S) : u ∈ compOf G S u :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ u, GraphReachIn.refl (decide_eq_true hu)⟩

/-- If `v ∈ compOf G S u`, then `compOf G S v = compOf G S u`. -/
theorem compOf_eq_of_mem {n : Nat} {G : SimpleGraphSpec n} {S : Finset (Fin n)}
    {u v : Fin n} (hv : v ∈ compOf G S u) : compOf G S v = compOf G S u := by
  have huv : GraphReachIn G (fun w => decide (w ∉ S)) u v := (Finset.mem_filter.mp hv).2
  ext w
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hvw => huv.trans hvw, fun huw => huv.symm.trans huw⟩

/-- Two components `compOf G S u` and `compOf G S v` are either equal or disjoint. -/
theorem compOf_disjoint_of_not_mem {n : Nat} {G : SimpleGraphSpec n} {S : Finset (Fin n)}
    {u v : Fin n} (h : v ∉ compOf G S u) : Disjoint (compOf G S u) (compOf G S v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have h1 : GraphReachIn G (fun x => decide (x ∉ S)) u w := (Finset.mem_filter.mp hwu).2
  have h2 : GraphReachIn G (fun x => decide (x ∉ S)) v w := (Finset.mem_filter.mp hwv).2
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1.trans h2.symm⟩)

/-- A component-closed subset `U ⊆ V \ S` has all of its exterior neighbors inside `S`. -/
theorem extNbrs_subset_of_compClosed {n : Nat} {G : SimpleGraphSpec n} {S U : Finset (Fin n)}
    (_hdisj : Disjoint U S)
    (hclosed : ∀ u ∈ U, ∀ v : Fin n, G.adj u v = true → v ∉ S → v ∈ U) :
    (extNbrs G U.toList).length ≤ S.card := by
  have hsub : ∀ w ∈ extNbrs G U.toList, w ∈ S.toList := by
    intro w hw
    obtain ⟨hw_nin, u, hu, hadj⟩ := (mem_extNbrs_iff G U.toList w).mp hw
    have huU : u ∈ U := Finset.mem_toList.mp hu
    have hwU : w ∉ U := fun h => hw_nin (Finset.mem_toList.mpr h)
    by_contra hwS
    have hwS' : w ∉ S := fun h => hwS (Finset.mem_toList.mpr h)
    exact hwU (hclosed u huU w hadj hwS')
  have hnd : (extNbrs G U.toList).Nodup := (List.nodup_finRange n).filter _
  have hle := mgt_nodup_length_le_of_subset _ _ hnd hsub
  simpa only [Finset.length_toList] using hle

/-- **Expander Giant-Component Extraction (`expander_giant_component`):**
If `G : SimpleGraphSpec n` is an `(n / 2, C_exp)`-vertex expander and `S : Finset (Fin n)`
satisfies `4 * C_exp * S.card + 4 ≤ n` (with `1 ≤ C_exp`), then `G \ S` has a connected
component `compOf G S u` of cardinality strictly greater than `n / 2`. -/
theorem expander_giant_component {n C_exp : Nat} {G : SimpleGraphSpec n}
    (hexp : IsGraphVertexExpander G C_exp) (hC : 1 ≤ C_exp)
    (S : Finset (Fin n)) (hS : 4 * C_exp * S.card + 4 ≤ n) :
    ∃ u : Fin n, u ∉ S ∧ n / 2 < (compOf G S u).card := by
  by_contra hall
  push Not at hall
  have hle_half : ∀ u : Fin n, u ∉ S → (compOf G S u).card ≤ n / 2 := hall
  have hex_mid : ∃ U : Finset (Fin n),
      Disjoint U S ∧
      (∀ u ∈ U, ∀ v : Fin n, G.adj u v = true → v ∉ S → v ∈ U) ∧
      n / 4 ≤ U.card ∧ U.card ≤ n / 2 := by
    by_cases hbig : ∃ u : Fin n, u ∉ S ∧ n / 4 ≤ (compOf G S u).card
    · obtain ⟨u, hu, hcard⟩ := hbig
      refine ⟨compOf G S u, ?_, ?_, hcard, hle_half u hu⟩
      · rw [Finset.disjoint_left]; intro w hw; exact not_mem_of_mem_compOf hw
      · intro w hw v hadj hvS
        have hrw : GraphReachIn G (fun x => decide (x ∉ S)) u w := (Finset.mem_filter.mp hw).2
        have hwS : w ∉ S := not_mem_of_mem_compOf hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          hrw.trans (GraphReachIn.step (decide_eq_true hwS) hadj
            (GraphReachIn.refl (decide_eq_true hvS)))⟩
    · push Not at hbig
      -- Greedily accumulate components of size `< n / 4` until crossing `n / 4`.
      have hgreed : ∀ (m : Nat) (U : Finset (Fin n)),
          Disjoint U S →
          (∀ u ∈ U, ∀ v : Fin n, G.adj u v = true → v ∉ S → v ∈ U) →
          U.card < n / 4 →
          (Finset.univ \ (U ∪ S)).card = m →
          ∃ W : Finset (Fin n),
            Disjoint W S ∧
            (∀ u ∈ W, ∀ v : Fin n, G.adj u v = true → v ∉ S → v ∈ W) ∧
            n / 4 ≤ W.card ∧ W.card ≤ n / 2 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
            intro U hdisj hcl hlt hm
            have hrem_pos : 0 < (Finset.univ \ (U ∪ S)).card := by
              have hcard_us : (U ∪ S).card ≤ U.card + S.card := Finset.card_union_le U S
              have hsub : U ∪ S ⊆ Finset.univ := Finset.subset_univ _
              have hdiff := Finset.card_sdiff_of_subset hsub
              simp only [Finset.card_univ, Fintype.card_fin] at hdiff
              have hS_le : S.card ≤ n / 4 := by
                have h1 : 4 * S.card ≤ 4 * C_exp * S.card := by
                  have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right S.card hC)
                  simpa only [Nat.one_mul, Nat.mul_assoc] using this
                omega
              omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hrem_pos
            have hx_nin : x ∉ U ∪ S := (Finset.mem_sdiff.mp hx).2
            have hxU : x ∉ U := fun h => hx_nin (Finset.mem_union_left S h)
            have hxS : x ∉ S := fun h => hx_nin (Finset.mem_union_right U h)
            let C := compOf G S x
            have hC_disj_S : Disjoint C S := by
              rw [Finset.disjoint_left]; intro w hw; exact not_mem_of_mem_compOf hw
            have hC_disj_U : Disjoint U C := by
              rw [Finset.disjoint_left]
              intro w hwU hwC
              have hrx : GraphReachIn G (fun y => decide (y ∉ S)) w x :=
                ((Finset.mem_filter.mp hwC).2).symm
              have hwx : ∀ a b, GraphReachIn G (fun y => decide (y ∉ S)) a b → a ∈ U → b ∈ U := by
                intro a b hr
                induction hr with
                | refl _ => intro ha; exact ha
                | @step a' b' c' _ hadj hrest ihs =>
                    intro ha'
                    have hbS : b' ∉ S := by
                      cases hrest with
                      | refl hb => exact of_decide_eq_true hb
                      | step hb _ _ => exact of_decide_eq_true hb
                    exact ihs (hcl a' ha' b' hadj hbS)
              exact hxU (hwx w x hrx hwU)
            let U' := U ∪ C
            have hU'_disj : Disjoint U' S := Finset.disjoint_union_left.mpr ⟨hdisj, hC_disj_S⟩
            have hU'_cl : ∀ u ∈ U', ∀ v : Fin n, G.adj u v = true → v ∉ S → v ∈ U' := by
              intro u hu v hadj hvS
              rcases Finset.mem_union.mp hu with huU | huC
              · exact Finset.mem_union_left C (hcl u huU v hadj hvS)
              · refine Finset.mem_union_right U (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
                have hrx := (Finset.mem_filter.mp huC).2
                have huS := not_mem_of_mem_compOf huC
                exact hrx.trans (GraphReachIn.step (decide_eq_true huS) hadj
                  (GraphReachIn.refl (decide_eq_true hvS)))
            have hC_lt : C.card < n / 4 := hbig x hxS
            have hU'_card : U'.card = U.card + C.card := Finset.card_union_of_disjoint hC_disj_U
            by_cases hge : n / 4 ≤ U'.card
            · exact ⟨U', hU'_disj, hU'_cl, hge, by omega⟩
            · push Not at hge
              have hstrict : (Finset.univ \ (U' ∪ S)).card < m := by
                rw [← hm]
                refine Finset.card_lt_card ?_
                rw [Finset.ssubset_iff_of_subset]
                · refine ⟨x, hx, ?_⟩
                  intro hx'
                  have hx_in : x ∈ U' ∪ S := Finset.mem_union_left S
                    (Finset.mem_union_right U (mem_compOf_self G S hxS))
                  exact (Finset.mem_sdiff.mp hx').2 hx_in
                · intro y hy
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hy' => ?_⟩
                  have hy2 := (Finset.mem_sdiff.mp hy).2
                  rcases Finset.mem_union.mp hy' with hyU | hyS
                  · exact hy2 (Finset.mem_union_left S (Finset.mem_union_left C hyU))
                  · exact hy2 (Finset.mem_union_right U' hyS)
              exact ih _ hstrict U' hU'_disj hU'_cl hge rfl
      exact hgreed (Finset.univ \ (∅ ∪ S)).card ∅ (Finset.disjoint_empty_left S)
        (fun _ h => False.elim (Finset.notMem_empty _ h)) (by simp; omega) rfl
  obtain ⟨U, hdisj, hcl, hge, hle⟩ := hex_mid
  have h1 : 1 ≤ U.toList.length := by rw [Finset.length_toList]; omega
  have h2 : U.toList.length ≤ n / 2 := by rw [Finset.length_toList]; exact hle
  have hexpU := hexp U.toList (Finset.nodup_toList U) h1 h2
  have hext := extNbrs_subset_of_compClosed hdisj hcl
  have hmul : C_exp * (extNbrs G U.toList).length ≤ C_exp * S.card :=
    Nat.mul_le_mul_left C_exp hext
  have h4 : 4 * (C_exp * S.card) = 4 * C_exp * S.card := by ring
  rw [Finset.length_toList] at hexpU
  omega

/-- **Nested Giant-Component Intersection (`giant_component_intersect`):**
If `S₁ ⊆ S₂` both satisfy `4 * C_exp * S.card + 4 ≤ n` and `r₁ ∉ S₁` lies in the giant component
of `G \ S₁`, then there exists `r₂ ∉ S₂` in the giant component of `G \ S₂` that is reachable from
`r₁` inside `G \ S₁`. -/
theorem giant_component_intersect {n C_exp : Nat} {G : SimpleGraphSpec n}
    (hexp : IsGraphVertexExpander G C_exp) (hC : 1 ≤ C_exp)
    {S₁ S₂ : Finset (Fin n)} (_hsub : S₁ ⊆ S₂) (hS₂ : 4 * C_exp * S₂.card + 4 ≤ n)
    {r₁ : Fin n} (hr₁ : n / 2 < (compOf G S₁ r₁).card) :
    ∃ r₂ : Fin n, r₂ ∉ S₂ ∧ n / 2 < (compOf G S₂ r₂).card ∧
      GraphReachIn G (fun w => decide (w ∉ S₁)) r₁ r₂ := by
  obtain ⟨u₂, _, hu₂_big⟩ := expander_giant_component hexp hC S₂ hS₂
  have hinter : (compOf G S₁ r₁ ∩ compOf G S₂ u₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (compOf G S₁ r₁) (compOf G S₂ u₂) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hu_le : (compOf G S₁ r₁ ∪ compOf G S₂ u₂).card ≤ n := by
      have h := Finset.card_le_univ (compOf G S₁ r₁ ∪ compOf G S₂ u₂)
      simpa only [Fintype.card_fin] using h
    rw [Finset.card_union_of_disjoint hdisj] at hu_le
    omega
  obtain ⟨r₂, hr₂⟩ := hinter
  obtain ⟨hr₂_1, hr₂_2⟩ := Finset.mem_inter.mp hr₂
  refine ⟨r₂, not_mem_of_mem_compOf hr₂_2, ?_, (Finset.mem_filter.mp hr₂_1).2⟩
  rw [compOf_eq_of_mem hr₂_2]
  exact hu₂_big

/-! ## Section 2: 3-Regularization `cubicGraph` of Bounded-Degree Expanders -/

/-- Every vertex of `explicitMGTGraph n` (`n ≥ 4`) has degree at least `2` (via the `n`-cycle). -/
theorem explicitMGTGraph_min_deg_ge_2 (n : Nat) (hn : 4 ≤ n) (u : Fin n) :
    2 ≤ (nbrs (explicitMGTGraph n) u).length := by
  let v₁ : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let v₂ : Fin n := ⟨(u.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hv₁_ne : u ≠ v₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [v₁] at hv
    have hu := u.isLt
    by_cases hlast : u.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : u.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hv₂_ne : u ≠ v₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [v₂] at hv
    have hu := u.isLt
    by_cases h0 : u.val = 0
    · rw [h0] at hv; simp only [Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hlt : u.val + n - 1 = (u.val - 1) + n := by omega
      rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hv₁₂_ne : v₁ ≠ v₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [v₁, v₂] at hv
    have hu := u.isLt
    by_cases h0 : u.val = 0
    · rw [h0] at hv; simp only [Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have h2 : (u.val + n - 1) % n = u.val - 1 := by
        have hlt : u.val + n - 1 = (u.val - 1) + n := by omega
        rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hv
      by_cases hlast : u.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : u.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
  have hv₁_mem : v₁ ∈ nbrs (explicitMGTGraph n) u := by
    rw [mem_nbrs_iff]
    dsimp only [explicitMGTGraph, cycleAdj]
    simp only [decide_eq_true hv₁_ne, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl rfl)
  have hv₂_mem : v₂ ∈ nbrs (explicitMGTGraph n) u := by
    rw [mem_nbrs_iff]
    dsimp only [explicitMGTGraph, cycleAdj]
    simp only [decide_eq_true hv₂_ne, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    refine Or.inl (Or.inr ?_)
    dsimp only [v₂]
    have hu := u.isLt
    by_cases h0 : u.val = 0
    · have hnm : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      have hn1 : n - 1 + 1 = n := by omega
      rw [h0, Nat.zero_add, hnm, hn1, Nat.mod_self]
    · have h2 : (u.val + n - 1) % n = u.val - 1 := by
        have hlt : u.val + n - 1 = (u.val - 1) + n := by omega
        rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have : u.val - 1 + 1 = u.val := by omega
      rw [this, Nat.mod_eq_of_lt hu]
  have hnd : ([v₁, v₂] : List (Fin n)).Nodup := by
    simp [hv₁₂_ne]
  have hsub : ∀ x ∈ ([v₁, v₂] : List (Fin n)), x ∈ nbrs (explicitMGTGraph n) u := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h2
    · exact hv₁_mem
    · obtain rfl := List.mem_singleton.mp h2; exact hv₂_mem
  exact mgt_nodup_length_le_of_subset [v₁, v₂] _ hnd hsub

/-- Vertex type of the 3-regularized graph of `G`: each base vertex `u : Fin n` expands into a
cycle of length `deg_G(u) + 4`. -/
abbrev CubicVert {n : Nat} (G : SimpleGraphSpec n) : Type :=
  (u : Fin n) × Fin ((nbrs G u).length + 4)

/-- Duplicate-free list of all vertices of `CubicVert G`. -/
def allCubicVerts {n : Nat} (G : SimpleGraphSpec n) : List (CubicVert G) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange ((nbrs G u).length + 4)).map fun i => ⟨u, i⟩

/-- Total number of vertices in `cubicGraph G`. -/
def cubicNumV {n : Nat} (G : SimpleGraphSpec n) : Nat :=
  (allCubicVerts G).length

/-- Every `p : CubicVert G` belongs to `allCubicVerts G`. -/
theorem mem_allCubicVerts {n : Nat} (G : SimpleGraphSpec n) (p : CubicVert G) :
    p ∈ allCubicVerts G :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1,
    List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

/-- `allCubicVerts G` is duplicate-free. -/
theorem nodup_allCubicVerts {n : Nat} (G : SimpleGraphSpec n) : (allCubicVerts G).Nodup := by
  dsimp only [allCubicVerts]
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_finRange _).map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange n).imp fun {u₁ u₂} hne x h1 h2 => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
  exact hne (Sigma.mk.inj heq).1.symm

/-- Upper bound `cubicNumV G ≤ (Δ + 4) * n` whenever `HasMaxDeg G Δ`. -/
theorem cubicNumV_le {n Δ : Nat} {G : SimpleGraphSpec n} (hdeg : HasMaxDeg G Δ) :
    cubicNumV G ≤ (Δ + 4) * n := by
  have hgen : ∀ (us : List (Fin n)),
      (us.flatMap fun u => (List.finRange ((nbrs G u).length + 4)).map
        fun i => (⟨u, i⟩ : CubicVert G)).length ≤ (Δ + 4) * us.length := by
    intro us
    induction us with
    | nil => simp
    | cons u rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
          List.length_cons]
        have hd := hdeg u
        calc (nbrs G u).length + 4 + (rest.flatMap _).length
            ≤ (Δ + 4) + (Δ + 4) * rest.length := by omega
          _ = (Δ + 4) * (rest.length + 1) := by ring
  have h := hgen (List.finRange n)
  simpa only [cubicNumV, allCubicVerts, List.length_finRange] using h

/-- Decode a flat index `w : Fin (cubicNumV G)` into `CubicVert G`. -/
def cubicDecode {n : Nat} (G : SimpleGraphSpec n) (w : Fin (cubicNumV G)) : CubicVert G :=
  (allCubicVerts G).get w

/-- Encode `p : CubicVert G` into `Fin (cubicNumV G)`. -/
def cubicEncode {n : Nat} (G : SimpleGraphSpec n) (p : CubicVert G) : Fin (cubicNumV G) :=
  ⟨(allCubicVerts G).idxOf p, List.idxOf_lt_length_of_mem (mem_allCubicVerts G p)⟩

/-- `cubicDecode` is left-inverse to `cubicEncode`. -/
@[simp] theorem cubicDecode_cubicEncode {n : Nat} (G : SimpleGraphSpec n) (p : CubicVert G) :
    cubicDecode G (cubicEncode G p) = p := by
  dsimp only [cubicDecode, cubicEncode]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_allCubicVerts G p))

/-- `cubicEncode` is left-inverse to `cubicDecode`. -/
@[simp] theorem cubicEncode_cubicDecode {n : Nat} (G : SimpleGraphSpec n) (w : Fin (cubicNumV G)) :
    cubicEncode G (cubicDecode G w) = w := by
  apply Fin.ext
  dsimp only [cubicEncode, cubicDecode]
  exact List.Nodup.idxOf_getElem (nodup_allCubicVerts G) w.val w.isLt

/-- Symmetric adjacency relation on `CubicVert G`: `(d + 4)`-cycles with two tail chords plus
original edges of `G` wired to port indices `0 .. d - 1`. -/
def cubicAdjRaw {n : Nat} (G : SimpleGraphSpec n) (p q : CubicVert G) : Bool :=
  if _h : p.1 = q.1 then
    let d := (nbrs G p.1).length
    let L := d + 4
    let i := p.2.val
    let j := q.2.val
    decide ((i + 1) % L = j) || decide ((j + 1) % L = i) ||
    (decide (i = d) && decide (j = d + 2)) || (decide (i = d + 2) && decide (j = d)) ||
    (decide (i = d + 1) && decide (j = d + 3)) || (decide (i = d + 3) && decide (j = d + 1))
  else
    G.adj p.1 q.1 &&
    (if hp : p.2.val < (nbrs G p.1).length then
      decide ((nbrs G p.1).get ⟨p.2.val, hp⟩ = q.1)
    else false) &&
    (if hq : q.2.val < (nbrs G q.1).length then
      decide ((nbrs G q.1).get ⟨q.2.val, hq⟩ = p.1)
    else false)

private theorem bool_symm6 (a b c d e f : Bool) :
    (((((a || b) || c) || d) || e) || f) = (((((b || a) || d) || c) || f) || e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- Symmetry of `cubicAdjRaw`. -/
theorem cubicAdjRaw_symm {n : Nat} (G : SimpleGraphSpec n) (p q : CubicVert G) :
    cubicAdjRaw G p q = cubicAdjRaw G q p := by
  rcases p with ⟨u₁, i₁⟩
  rcases q with ⟨u₂, i₂⟩
  dsimp only [cubicAdjRaw]
  by_cases h : u₁ = u₂
  · subst h
    simp only [↓reduceDIte]
    rw [bool_symm6]
    simp only [Bool.and_comm]
  · have h' : u₂ ≠ u₁ := Ne.symm h
    simp only [h, h', ↓reduceDIte, G.symm u₁ u₂]
    cases G.adj u₂ u₁ <;> simp [Bool.and_comm]

/-- Irreflexivity of `cubicAdjRaw`. -/
theorem cubicAdjRaw_irrefl {n : Nat} (G : SimpleGraphSpec n) (p : CubicVert G) :
    cubicAdjRaw G p p = false := by
  dsimp only [cubicAdjRaw]
  simp only [↓reduceDIte]
  have h1 : (p.2.val + 1) % ((nbrs G p.1).length + 4) ≠ p.2.val := by
    have hp := p.2.isLt
    by_cases hlt : p.2.val + 1 < (nbrs G p.1).length + 4
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : p.2.val + 1 = (nbrs G p.1).length + 4 := by omega
      rw [this, Nat.mod_self]; omega
  simp only [decide_eq_false h1, Bool.or_false, Bool.false_or]
  by_cases hc0 : p.2.val = (nbrs G p.1).length
  · have h2 : p.2.val ≠ (nbrs G p.1).length + 2 := by omega
    have h1' : p.2.val ≠ (nbrs G p.1).length + 1 := by omega
    have h3 : p.2.val ≠ (nbrs G p.1).length + 3 := by omega
    simp [hc0, h2, h1', h3]
  · by_cases hc1 : p.2.val = (nbrs G p.1).length + 1
    · have h2 : p.2.val ≠ (nbrs G p.1).length + 2 := by omega
      have h3 : p.2.val ≠ (nbrs G p.1).length + 3 := by omega
      simp [hc0, hc1, h2, h3]
    · by_cases hc2 : p.2.val = (nbrs G p.1).length + 2
      · have h3 : p.2.val ≠ (nbrs G p.1).length + 3 := by omega
        simp [hc0, hc1, hc2, h3]
      · simp [hc0, hc1, hc2]

/-- The 3-regularized simple graph `cubicGraph G : SimpleGraphSpec (cubicNumV G)`. -/
def cubicGraph {n : Nat} (G : SimpleGraphSpec n) : SimpleGraphSpec (cubicNumV G) where
  adj := fun w₁ w₂ => cubicAdjRaw G (cubicDecode G w₁) (cubicDecode G w₂)
  symm := fun _ _ => cubicAdjRaw_symm G _ _
  irrefl := fun _ => cubicAdjRaw_irrefl G _

/-- Explicit 3-element neighbor list of `p : CubicVert G` inside `CubicVert G`. -/
def cubicNbrsList {n : Nat} (G : SimpleGraphSpec n) (p : CubicVert G) : List (CubicVert G) :=
  let u := p.1
  let d := (nbrs G u).length
  let L := d + 4
  let next : CubicVert G := ⟨u, ⟨(p.2.val + 1) % L, Nat.mod_lt _ (by omega)⟩⟩
  let prev : CubicVert G := ⟨u, ⟨(p.2.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩⟩
  let third : CubicVert G :=
    if hp : p.2.val < d then
      let v := (nbrs G u).get ⟨p.2.val, hp⟩
      have hv_adj : G.adj u v = true := (mem_nbrs_iff G u v).mp (List.get_mem (nbrs G u) ⟨p.2.val, hp⟩)
      have hu_in : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr ((G.symm u v).symm ▸ hv_adj)
      ⟨v, ⟨(nbrs G v).idxOf u, Nat.lt_trans (List.idxOf_lt_length_of_mem hu_in) (by omega)⟩⟩
    else if p.2.val = d then ⟨u, ⟨d + 2, by omega⟩⟩
    else if p.2.val = d + 1 then ⟨u, ⟨d + 3, by omega⟩⟩
    else if p.2.val = d + 2 then ⟨u, ⟨d, by omega⟩⟩
    else ⟨u, ⟨d + 1, by omega⟩⟩
  [next, prev, third]

/-- Every vertex of `cubicGraph G` has degree **exact 3** whenever every vertex of `G` has
degree `≥ 2`. -/
theorem cubicGraph_three_regular {n : Nat} {G : SimpleGraphSpec n}
    (hmin : ∀ u : Fin n, 2 ≤ (nbrs G u).length) (w : Fin (cubicNumV G)) :
    (nbrs (cubicGraph G) w).length = 3 := by
  generalize hp_eq : cubicDecode G w = p
  rcases p with ⟨u, pi⟩
  let d := (nbrs G u).length
  let L := d + 4
  have hL : 6 ≤ L := by have := hmin u; dsimp only [L, d]; omega
  let next : CubicVert G := ⟨u, ⟨(pi.val + 1) % L, Nat.mod_lt _ (by omega)⟩⟩
  let prev : CubicVert G := ⟨u, ⟨(pi.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩⟩
  let third : CubicVert G :=
    if hp : pi.val < d then
      let v := (nbrs G u).get ⟨pi.val, hp⟩
      have hv_adj : G.adj u v = true := (mem_nbrs_iff G u v).mp (List.get_mem (nbrs G u) ⟨pi.val, hp⟩)
      have hu_in : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr ((G.symm u v).symm ▸ hv_adj)
      ⟨v, ⟨(nbrs G v).idxOf u, Nat.lt_trans (List.idxOf_lt_length_of_mem hu_in) (by omega)⟩⟩
    else if pi.val = d then ⟨u, ⟨d + 2, by omega⟩⟩
    else if pi.val = d + 1 then ⟨u, ⟨d + 3, by omega⟩⟩
    else if pi.val = d + 2 then ⟨u, ⟨d, by omega⟩⟩
    else ⟨u, ⟨d + 1, by omega⟩⟩
  have hnext_val : next.2.val = if pi.val + 1 < L then pi.val + 1 else 0 := by
    dsimp only [next]
    have hp : pi.val < L := pi.isLt
    by_cases h : pi.val + 1 < L
    · rw [ite_eq_left_iff.mpr (fun hc => False.elim (hc h)), Nat.mod_eq_of_lt h]
    · have hEq : pi.val + 1 = L := by omega
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (h hc)), hEq, Nat.mod_self]
  have hprev_val : prev.2.val = if pi.val = 0 then L - 1 else pi.val - 1 := by
    dsimp only [prev]
    have hp : pi.val < L := pi.isLt
    by_cases h0 : pi.val = 0
    · rw [ite_eq_left_iff.mpr (fun hc => False.elim (hc h0)), h0, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right_iff.mpr (fun hc => False.elim (h0 hc))]
      have h1 : pi.val + L - 1 = (pi.val - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmem_iff : ∀ q : CubicVert G, cubicAdjRaw G ⟨u, pi⟩ q = true ↔
      q = next ∨ q = prev ∨ q = third := by
    intro q
    constructor
    · intro hadj
      dsimp only [cubicAdjRaw] at hadj
      by_cases huq : u = q.1
      · simp only [huq, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
        cases q with
        | mk u' qi =>
            dsimp only at huq hadj ⊢
            subst huq
            have hq_ext : ∀ (k : Nat) (hk : k < L), qi.val = k →
                (⟨u, qi⟩ : CubicVert G) = ⟨u, ⟨k, hk⟩⟩ := by
              intro k hk hval; congr 1; exact Fin.ext hval
            rcases hadj with ((((h1 | h2) | ⟨h3a, h3b⟩) | ⟨h4a, h4b⟩) | ⟨h5a, h5b⟩) | ⟨h6a, h6b⟩
            · exact Or.inl (hq_ext _ _ h1.symm)
            · refine Or.inr (Or.inl (hq_ext _ _ ?_))
              change qi.val = prev.2.val
              rw [hprev_val]
              have hqlt : qi.val < L := qi.isLt
              by_cases hq_last : qi.val + 1 < L
              · rw [Nat.mod_eq_of_lt hq_last] at h2
                split_ifs <;> omega
              · have hq_eq : qi.val + 1 = L := by omega
                rw [hq_eq, Nat.mod_self] at h2
                split_ifs <;> omega
            · refine Or.inr (Or.inr ?_)
              have hth : third = ⟨u, ⟨d + 2, by omega⟩⟩ := by
                dsimp only [third, d]; split_ifs <;> first | rfl | omega
              rw [hth]; exact hq_ext _ _ h3b
            · refine Or.inr (Or.inr ?_)
              have hth : third = ⟨u, ⟨d, by omega⟩⟩ := by
                dsimp only [third, d]; split_ifs <;> first | rfl | omega
              rw [hth]; exact hq_ext _ _ h4b
            · refine Or.inr (Or.inr ?_)
              have hth : third = ⟨u, ⟨d + 3, by omega⟩⟩ := by
                dsimp only [third, d]; split_ifs <;> first | rfl | omega
              rw [hth]; exact hq_ext _ _ h5b
            · refine Or.inr (Or.inr ?_)
              have hth : third = ⟨u, ⟨d + 1, by omega⟩⟩ := by
                dsimp only [third, d]; split_ifs <;> first | rfl | omega
              rw [hth]; exact hq_ext _ _ h6b
      · simp only [huq, ↓reduceDIte, Bool.and_eq_true] at hadj
        obtain ⟨⟨hg, hp_cond⟩, hq_cond⟩ := hadj
        by_cases hp : pi.val < (nbrs G u).length
        · simp only [hp, ↓reduceDIte, decide_eq_true_eq] at hp_cond
          by_cases hq : q.2.val < (nbrs G q.1).length
          · simp only [hq, ↓reduceDIte, decide_eq_true_eq] at hq_cond
            refine Or.inr (Or.inr ?_)
            dsimp only [third, d]
            simp only [hp, ↓reduceDIte]
            cases q with
            | mk v j =>
                dsimp only at hp_cond hq_cond hq ⊢
                subst hp_cond
                congr 1
                apply Fin.ext
                dsimp only
                have hnd := nodup_nbrs G ((nbrs G u).get ⟨pi.val, hp⟩)
                have hidx := List.Nodup.idxOf_getElem hnd j.val hq
                rw [List.get_eq_getElem] at hq_cond
                rw [hq_cond] at hidx
                exact hidx.symm
          · simp only [hq, ↓reduceDIte, Bool.false_eq_true] at hq_cond
        · simp only [hp, ↓reduceDIte, Bool.false_eq_true] at hp_cond
    · rintro (rfl | rfl | rfl)
      · dsimp only [cubicAdjRaw, next]
        simp only [↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
      · dsimp only [cubicAdjRaw, prev]
        simp only [↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq]
        refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
        have hp := pi.isLt
        by_cases h0 : pi.val = 0
        · have hLm : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
          have hL1 : L - 1 + 1 = L := by omega
          rw [h0, Nat.zero_add, hLm, hL1, Nat.mod_self]
        · have h1 : (pi.val + L - 1) % L = pi.val - 1 := by
            have : pi.val + L - 1 = (pi.val - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : pi.val - 1 + 1 = pi.val := by omega
          rw [this, Nat.mod_eq_of_lt hp]
      · dsimp only [third]
        by_cases hp : pi.val < (nbrs G u).length
        · have hp' : pi.val < d := hp
          simp only [hp', ↓reduceDIte]
          let v := (nbrs G u).get ⟨pi.val, hp⟩
          have hv_adj : G.adj u v = true := (mem_nbrs_iff G u v).mp (List.get_mem (nbrs G u) ⟨pi.val, hp⟩)
          have huv_ne : u ≠ v := fun heq => by rw [heq, G.irrefl v] at hv_adj; cases hv_adj
          have hu_in : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr ((G.symm u v).symm ▸ hv_adj)
          have hidx_lt : (nbrs G v).idxOf u < (nbrs G v).length := List.idxOf_lt_length_of_mem hu_in
          change cubicAdjRaw G ⟨u, pi⟩ ⟨v, ⟨(nbrs G v).idxOf u, _⟩⟩ = true
          dsimp only [cubicAdjRaw]
          simp only [huv_ne, ↓reduceDIte, hv_adj, hp, hidx_lt, Bool.true_and, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨rfl, List.getElem_idxOf hidx_lt⟩
        · have hp' : ¬ pi.val < d := hp
          simp only [hp', ↓reduceDIte]
          have hplt : pi.val < d + 4 := pi.isLt
          split_ifs with h0 h1 h2
          · dsimp only [cubicAdjRaw]
            simp only [↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0, rfl⟩)))
          · dsimp only [cubicAdjRaw]
            simp only [↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inr ⟨h1, rfl⟩)
          · dsimp only [cubicAdjRaw]
            simp only [↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inl (Or.inr ⟨h2, rfl⟩))
          · have h3 : pi.val = (nbrs G u).length + 3 := by dsimp only [d] at *; omega
            dsimp only [cubicAdjRaw]
            simp only [↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨h3, rfl⟩
  have hne_np : next ≠ prev := by
    intro h
    have hv := congrArg (fun x : CubicVert G => x.2.val) h
    rw [hnext_val, hprev_val] at hv
    have hp := pi.isLt
    split_ifs at hv <;> omega
  have hne_nt : next ≠ third := by
    intro h
    dsimp only [third] at h
    by_cases hp : pi.val < d
    · simp only [hp, ↓reduceDIte] at h
      have hu_eq : u = (nbrs G u).get ⟨pi.val, hp⟩ := (Sigma.mk.inj h).1
      have hadj : G.adj u u = true := by
        have := (mem_nbrs_iff G u ((nbrs G u).get ⟨pi.val, hp⟩)).mp (List.get_mem (nbrs G u) ⟨pi.val, hp⟩)
        rwa [← hu_eq] at this
      rw [G.irrefl u] at hadj; cases hadj
    · simp only [hp, ↓reduceDIte] at h
      have hplt : pi.val < d + 4 := pi.isLt
      split_ifs at h <;>
      · have hv := congrArg (fun x : CubicVert G => x.2.val) h
        rw [hnext_val] at hv
        dsimp only [L, d] at hv hplt hp ⊢
        split_ifs at hv <;> omega
  have hne_pt : prev ≠ third := by
    intro h
    dsimp only [third] at h
    by_cases hp : pi.val < d
    · simp only [hp, ↓reduceDIte] at h
      have hu_eq : u = (nbrs G u).get ⟨pi.val, hp⟩ := (Sigma.mk.inj h).1
      have hadj : G.adj u u = true := by
        have := (mem_nbrs_iff G u ((nbrs G u).get ⟨pi.val, hp⟩)).mp (List.get_mem (nbrs G u) ⟨pi.val, hp⟩)
        rwa [← hu_eq] at this
      rw [G.irrefl u] at hadj; cases hadj
    · simp only [hp, ↓reduceDIte] at h
      have hplt : pi.val < d + 4 := pi.isLt
      split_ifs at h <;>
      · have hv := congrArg (fun x : CubicVert G => x.2.val) h
        rw [hprev_val] at hv
        dsimp only [L, d] at hv hplt hp ⊢
        split_ifs at hv <;> omega
  let L3 : List (Fin (cubicNumV G)) := [cubicEncode G next, cubicEncode G prev, cubicEncode G third]
  have hnd3 : L3.Nodup := by
    have hinj : ∀ a b, cubicEncode G a = cubicEncode G b → a = b := fun a b he => by
      have := congrArg (cubicDecode G) he; simpa only [cubicDecode_cubicEncode] using this
    simp only [L3, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => hne_np (hinj _ _ h), fun h => hne_nt (hinj _ _ h)⟩,
      fun h => hne_pt (hinj _ _ h)⟩
  have hsub1 : ∀ x ∈ L3, x ∈ nbrs (cubicGraph G) w := by
    intro x hx
    rw [mem_nbrs_iff]
    dsimp only [cubicGraph]
    rw [hp_eq, hmem_iff]
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [cubicDecode_cubicEncode]; exact Or.inl rfl
    · rw [cubicDecode_cubicEncode]; exact Or.inr (Or.inl rfl)
    · rw [cubicDecode_cubicEncode]; exact Or.inr (Or.inr rfl)
  have hsub2 : ∀ x ∈ nbrs (cubicGraph G) w, x ∈ L3 := by
    intro x hx
    have hadj := (mem_nbrs_iff (cubicGraph G) w x).mp hx
    dsimp only [cubicGraph] at hadj
    rw [hp_eq] at hadj
    rcases (hmem_iff (cubicDecode G x)).mp hadj with h1 | h2 | h3
    · have : x = cubicEncode G next := by rw [← h1, cubicEncode_cubicDecode]
      rw [this]; exact List.mem_cons_self
    · have : x = cubicEncode G prev := by rw [← h2, cubicEncode_cubicDecode]
      rw [this]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · have : x = cubicEncode G third := by rw [← h3, cubicEncode_cubicDecode]
      rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hle1 := mgt_nodup_length_le_of_subset L3 (nbrs (cubicGraph G) w) hnd3 hsub1
  have hle2 := mgt_nodup_length_le_of_subset (nbrs (cubicGraph G) w) L3 (nodup_nbrs _ _) hsub2
  exact Nat.le_antisymm hle2 hle1

/-- Base vertex projection of a vertex `w : Fin (cubicNumV G)` in `cubicGraph G`. -/
def cubicBase {n : Nat} (G : SimpleGraphSpec n) (w : Fin (cubicNumV G)) : Fin n :=
  (cubicDecode G w).1

/-- `cubicBase G (cubicEncode G p) = p.1`. -/
@[simp] theorem cubicBase_cubicEncode {n : Nat} (G : SimpleGraphSpec n) (p : CubicVert G) :
    cubicBase G (cubicEncode G p) = p.1 := by
  dsimp only [cubicBase]; rw [cubicDecode_cubicEncode]

/-- Within a single base vertex `u ∉ S_base`, any two cycle positions in `u`'s gadget are
connected inside `cubicGraph G` avoiding all vertices projecting into `S_base`. -/
theorem cubicGraph_reach_same_base {n : Nat} (G : SimpleGraphSpec n)
    (S_base : Finset (Fin n)) {u : Fin n} (hu : u ∉ S_base)
    (i j : Fin ((nbrs G u).length + 4)) :
    GraphReachIn (cubicGraph G) (fun w => decide (cubicBase G w ∉ S_base))
      (cubicEncode G ⟨u, i⟩) (cubicEncode G ⟨u, j⟩) := by
  let L := (nbrs G u).length + 4
  have hstep_from_0 : ∀ k : Nat, ∀ hk : k < L,
      GraphReachIn (cubicGraph G) (fun w => decide (cubicBase G w ∉ S_base))
        (cubicEncode G ⟨u, ⟨0, by omega⟩⟩) (cubicEncode G ⟨u, ⟨k, hk⟩⟩) := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine GraphReachIn.refl (decide_eq_true ?_)
        rw [cubicBase_cubicEncode]; exact hu
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep : GraphReachIn (cubicGraph G) (fun w => decide (cubicBase G w ∉ S_base))
            (cubicEncode G ⟨u, ⟨k, by omega⟩⟩) (cubicEncode G ⟨u, ⟨k + 1, hk⟩⟩) := by
          refine GraphReachIn.step (decide_eq_true ?_) ?_ (GraphReachIn.refl (decide_eq_true ?_))
          · rw [cubicBase_cubicEncode]; exact hu
          · dsimp only [cubicGraph]
            rw [cubicDecode_cubicEncode, cubicDecode_cubicEncode]
            dsimp only [cubicAdjRaw]
            simp only [↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Nat.mod_eq_of_lt hk)))))
          · rw [cubicBase_cubicEncode]; exact hu
        exact hprev.trans hstep
  exact (hstep_from_0 i.val i.isLt).symm.trans (hstep_from_0 j.val j.isLt)

/-- Lift avoiding reachability from `G \ S_base` to `cubicGraph G \ cubicBase⁻¹(S_base)`. -/
theorem cubicGraph_lift_reach {n : Nat} (G : SimpleGraphSpec n) (S_base : Finset (Fin n))
    {u₁ u₂ : Fin n} (hreach : GraphReachIn G (fun u => decide (u ∉ S_base)) u₁ u₂)
    (i₁ : Fin ((nbrs G u₁).length + 4)) (i₂ : Fin ((nbrs G u₂).length + 4)) :
    GraphReachIn (cubicGraph G) (fun w => decide (cubicBase G w ∉ S_base))
      (cubicEncode G ⟨u₁, i₁⟩) (cubicEncode G ⟨u₂, i₂⟩) := by
  induction hreach with
  | refl hu =>
      exact cubicGraph_reach_same_base G S_base (of_decide_eq_true hu) i₁ i₂
  | @step u v w hu hadj hrest ih =>
      have hu_nin : u ∉ S_base := of_decide_eq_true hu
      have hv_nin : v ∉ S_base := by
        cases hrest with
        | refl hv => exact of_decide_eq_true hv
        | step hv _ _ => exact of_decide_eq_true hv
      have hv_in : v ∈ nbrs G u := (mem_nbrs_iff G u v).mpr hadj
      have hu_in : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr ((G.symm u v).symm ▸ hadj)
      let p_u : Fin ((nbrs G u).length + 4) :=
        ⟨(nbrs G u).idxOf v, Nat.lt_trans (List.idxOf_lt_length_of_mem hv_in) (by omega)⟩
      let p_v : Fin ((nbrs G v).length + 4) :=
        ⟨(nbrs G v).idxOf u, Nat.lt_trans (List.idxOf_lt_length_of_mem hu_in) (by omega)⟩
      have h1 := cubicGraph_reach_same_base G S_base hu_nin i₁ p_u
      have huv_ne : u ≠ v := fun heq => by rw [heq, G.irrefl v] at hadj; cases hadj
      have hedge : (cubicGraph G).adj (cubicEncode G ⟨u, p_u⟩) (cubicEncode G ⟨v, p_v⟩) = true := by
        dsimp only [cubicGraph]
        rw [cubicDecode_cubicEncode, cubicDecode_cubicEncode]
        dsimp only [cubicAdjRaw]
        have hlt_u : p_u.val < (nbrs G u).length := List.idxOf_lt_length_of_mem hv_in
        have hlt_v : p_v.val < (nbrs G v).length := List.idxOf_lt_length_of_mem hu_in
        simp only [huv_ne, ↓reduceDIte, hadj, hlt_u, hlt_v, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨List.getElem_idxOf hlt_u, List.getElem_idxOf hlt_v⟩
      have hstep_uv : GraphReachIn (cubicGraph G) (fun x => decide (cubicBase G x ∉ S_base))
          (cubicEncode G ⟨u, p_u⟩) (cubicEncode G ⟨v, p_v⟩) :=
        GraphReachIn.step
          (decide_eq_true (by rw [cubicBase_cubicEncode]; exact hu_nin))
          hedge
          (GraphReachIn.refl (decide_eq_true (by rw [cubicBase_cubicEncode]; exact hv_nin)))
      exact (h1.trans hstep_uv).trans (ih p_v i₂)

/-! ## Section 3: Unlabeled 3-Regular Cai–Fürer–Immerman Graphs & Parity Non-Isomorphism -/

/-- Canonical duplicate-free list of undirected edges `(u, v)` (`u < v ∧ B.adj u v`) of `B`. -/
def baseEdges {M : Nat} (B : SimpleGraphSpec M) : List (Fin M × Fin M) :=
  (List.finRange M).flatMap fun u =>
    ((List.finRange M).filter fun v => decide (u.val < v.val) && B.adj u v).map fun v => (u, v)

/-- Number of undirected edges of `B`. -/
def baseNumE {M : Nat} (B : SimpleGraphSpec M) : Nat := (baseEdges B).length

/-- Membership characterization for `baseEdges B`. -/
theorem mem_baseEdges_iff {M : Nat} (B : SimpleGraphSpec M) (u v : Fin M) :
    (u, v) ∈ baseEdges B ↔ u.val < v.val ∧ B.adj u v = true := by
  dsimp only [baseEdges]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u', _, hmap⟩
    obtain ⟨v', hv', heq⟩ := List.mem_map.mp hmap
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hf := (List.mem_filter.mp hv').2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf
  · rintro ⟨hlt, hadj⟩
    refine ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_filter.mpr
      ⟨List.mem_finRange v, by simp [hlt, hadj]⟩, rfl⟩⟩

/-- `baseEdges B` is duplicate-free. -/
theorem nodup_baseEdges {M : Nat} (B : SimpleGraphSpec M) : (baseEdges B).Nodup := by
  dsimp only [baseEdges]
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ((List.nodup_finRange M).filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange M).imp fun {u₁ u₂} hne x h1 h2 => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
  exact hne (Prod.mk.inj heq).1.symm

/-- Endpoint pair `(u, v)` (`u < v`) of edge `e : Fin (baseNumE B)`. -/
def edgeEndpoints {M : Nat} (B : SimpleGraphSpec M) (e : Fin (baseNumE B)) : Fin M × Fin M :=
  (baseEdges B).get e

/-- `edgeEndpoints B e` always satisfies `u.val < v.val ∧ B.adj u v = true`. -/
theorem edgeEndpoints_valid {M : Nat} (B : SimpleGraphSpec M) (e : Fin (baseNumE B)) :
    (edgeEndpoints B e).1.val < (edgeEndpoints B e).2.val ∧
      B.adj (edgeEndpoints B e).1 (edgeEndpoints B e).2 = true :=
  (mem_baseEdges_iff B _ _).mp (List.get_mem (baseEdges B) e)

/-- `edgeEndpoints B` is injective. -/
theorem edgeEndpoints_inj {M : Nat} (B : SimpleGraphSpec M) {e₁ e₂ : Fin (baseNumE B)}
    (h : edgeEndpoints B e₁ = edgeEndpoints B e₂) : e₁ = e₂ :=
  (List.Nodup.get_inj_iff (nodup_baseEdges B)).mp h

/-- Canonical edge index `Fin (baseNumE B)` for an adjacent pair `u, v` in `B`. -/
def edgeOfAdj {M : Nat} (B : SimpleGraphSpec M) {u v : Fin M} (hadj : B.adj u v = true) :
    Fin (baseNumE B) :=
  if h : u.val < v.val then
    ⟨(baseEdges B).idxOf (u, v),
      List.idxOf_lt_length_of_mem ((mem_baseEdges_iff B u v).mpr ⟨h, hadj⟩)⟩
  else
    have hlt : v.val < u.val := by
      have hne : u ≠ v := fun he => by rw [he, B.irrefl v] at hadj; cases hadj
      have hnv : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
      omega
    ⟨(baseEdges B).idxOf (v, u),
      List.idxOf_lt_length_of_mem ((mem_baseEdges_iff B v u).mpr ⟨hlt, (B.symm u v).symm ▸ hadj⟩)⟩

/-- Endpoints of `edgeOfAdj B hadj` are `{u, v}` (ordered by `.val`). -/
theorem edgeEndpoints_edgeOfAdj {M : Nat} (B : SimpleGraphSpec M) {u v : Fin M}
    (hadj : B.adj u v = true) :
    edgeEndpoints B (edgeOfAdj B hadj) = if u.val < v.val then (u, v) else (v, u) := by
  dsimp only [edgeEndpoints, edgeOfAdj]
  by_cases h : u.val < v.val
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_baseEdges_iff B u v).mpr ⟨h, hadj⟩))
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    have hlt : v.val < u.val := by
      have hne : u ≠ v := fun he => by rw [he, B.irrefl v] at hadj; cases hadj
      have hnv : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
      omega
    exact List.getElem_idxOf
      (List.idxOf_lt_length_of_mem ((mem_baseEdges_iff B v u).mpr ⟨hlt, (B.symm u v).symm ▸ hadj⟩))

/-- Handshaking bound for a 3-regular graph: `2 * baseNumE B ≤ 3 * M` (in fact `= 3 * M`). -/
theorem two_mul_baseNumE_eq {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) :
    2 * baseNumE B = 3 * M := by
  let dirEdges : List (Fin M × Fin M) :=
    (List.finRange M).flatMap fun u => (nbrs B u).map fun v => (u, v)
  have hdir_len : dirEdges.length = 3 * M := by
    have hgen : ∀ (us : List (Fin M)),
        (us.flatMap fun u => (nbrs B u).map fun v => (u, v)).length = 3 * us.length := by
      intro us
      induction us with
      | nil => simp
      | cons u rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, hreg u, ih,
            List.length_cons]
          ring
    have h := hgen (List.finRange M)
    simpa only [dirEdges, List.length_finRange] using h
  have hdir_nd : dirEdges.Nodup := by
    dsimp only [dirEdges]
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (nodup_nbrs B u).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_finRange M).imp fun {u₁ u₂} hne x h1 h2 => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
    exact hne (Prod.mk.inj heq).1.symm
  let both := baseEdges B ++ (baseEdges B).map Prod.swap
  have hboth_nd : both.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_baseEdges B, (nodup_baseEdges B).map Prod.swap_injective, ?_⟩
    intro p hp1 q hp2 heq
    subst heq
    obtain ⟨p', hp', hsw⟩ := List.mem_map.mp hp2
    have h1 := (mem_baseEdges_iff B p.1 p.2).mp hp1
    have h2 := (mem_baseEdges_iff B p'.1 p'.2).mp hp'
    rw [← hsw] at h1
    dsimp only [Prod.swap] at h1
    omega
  have hsub1 : ∀ p ∈ dirEdges, p ∈ both := by
    intro p hp
    obtain ⟨u, _, hmap⟩ := List.mem_flatMap.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmap
    have hadj := (mem_nbrs_iff B u v).mp hv
    have hne : u ≠ v := fun he => by rw [he, B.irrefl v] at hadj; cases hadj
    by_cases hlt : u.val < v.val
    · exact List.mem_append_left _ ((mem_baseEdges_iff B u v).mpr ⟨hlt, hadj⟩)
    · have hgt : v.val < u.val := by
        have hnv : u.val ≠ v.val := fun hv => hne (Fin.ext hv); omega
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(v, u), (mem_baseEdges_iff B v u).mpr ⟨hgt, (B.symm u v).symm ▸ hadj⟩, rfl⟩)
  have hsub2 : ∀ p ∈ both, p ∈ dirEdges := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · have ha := (mem_baseEdges_iff B p.1 p.2).mp h1
      exact List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1,
        List.mem_map.mpr ⟨p.2, (mem_nbrs_iff B p.1 p.2).mpr ha.2, rfl⟩⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
      have ha := (mem_baseEdges_iff B q.1 q.2).mp hq
      exact List.mem_flatMap.mpr ⟨q.2, List.mem_finRange q.2,
        List.mem_map.mpr ⟨q.1, (mem_nbrs_iff B q.2 q.1).mpr ((B.symm q.1 q.2).symm ▸ ha.2), rfl⟩⟩
  have hle1 := mgt_nodup_length_le_of_subset dirEdges both hdir_nd hsub1
  have hle2 := mgt_nodup_length_le_of_subset both dirEdges hboth_nd hsub2
  have hlen_both : both.length = 2 * baseNumE B := by
    dsimp only [both, baseNumE]; simp only [List.length_append, List.length_map]; omega
  omega

/-- Total number of vertices of `cfiGraph B f`: `4 * M + 2 * baseNumE B` (`= 7 * M`). -/
def cfiNumV {M : Nat} (B : SimpleGraphSpec M) : Nat := 4 * M + 2 * baseNumE B

/-- Encode a vertex-gadget vertex `(v, code)` (`v : Fin M`, `code : Fin 4`) into `Fin (cfiNumV B)`. -/
def cfiVtx {M : Nat} (B : SimpleGraphSpec M) (v : Fin M) (code : Fin 4) : Fin (cfiNumV B) :=
  ⟨4 * v.val + code.val, by dsimp only [cfiNumV]; omega⟩

/-- Encode an edge-gadget vertex `(e, bit)` (`e : Fin (baseNumE B)`, `bit : Bool`) into
`Fin (cfiNumV B)`. -/
def cfiEdge {M : Nat} (B : SimpleGraphSpec M) (e : Fin (baseNumE B)) (bit : Bool) :
    Fin (cfiNumV B) :=
  ⟨4 * M + 2 * e.val + (if bit then 1 else 0), by
    dsimp only [cfiNumV]; cases bit <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩

/-- The `t`-th incident-edge bit (`t : Fin 3`) of gadget vertex `code : Fin 4` at base vertex `v`
under charge `f : Fin M → Bool` (so `b₀ ⊕ b₁ ⊕ b₂ = f v`). -/
def cfiBit {M : Nat} (f : Fin M → Bool) (v : Fin M) (code : Fin 4) (t : Fin 3) : Bool :=
  let b0 := decide (code.val % 2 = 1)
  let b1 := decide (code.val / 2 = 1)
  match t.val with
  | 0 => b0
  | 1 => b1
  | _ => xor (xor b0 b1) (f v)

/-- XOR of the 3 bits of `cfiBit f v code` always equals `f v`. -/
theorem cfiBit_xor_eq {M : Nat} (f : Fin M → Bool) (v : Fin M) (code : Fin 4) :
    xor (xor (cfiBit f v code ⟨0, by decide⟩) (cfiBit f v code ⟨1, by decide⟩))
      (cfiBit f v code ⟨2, by decide⟩) = f v := by
  dsimp only [cfiBit]
  cases f v <;> fin_cases code <;> decide

/-- Unique `code : Fin 4` determined by a bit triple `(b0, b1, b2)` satisfying `b0 ⊕ b1 ⊕ b2 = f v`. -/
def cfiCodeOfBits (b0 b1 : Bool) : Fin 4 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0), by cases b0 <;> cases b1 <;> decide⟩

/-- `cfiBit` recovers `(b0, b1, b2)` from `cfiCodeOfBits b0 b1` when `b0 ⊕ b1 ⊕ b2 = f v`. -/
theorem cfiBit_cfiCodeOfBits {M : Nat} (f : Fin M → Bool) (v : Fin M) (b0 b1 b2 : Bool)
    (hpar : xor (xor b0 b1) b2 = f v) :
    cfiBit f v (cfiCodeOfBits b0 b1) ⟨0, by decide⟩ = b0 ∧
    cfiBit f v (cfiCodeOfBits b0 b1) ⟨1, by decide⟩ = b1 ∧
    cfiBit f v (cfiCodeOfBits b0 b1) ⟨2, by decide⟩ = b2 := by
  dsimp only [cfiBit, cfiCodeOfBits]
  rw [← hpar]
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- `cfiCodeOfBits` is left-inverse to `(cfiBit · · 0, cfiBit · · 1)`. -/
theorem cfiCodeOfBits_cfiBit {M : Nat} (f : Fin M → Bool) (v : Fin M) (code : Fin 4) :
    cfiCodeOfBits (cfiBit f v code ⟨0, by decide⟩) (cfiBit f v code ⟨1, by decide⟩) = code := by
  have h0 : cfiBit f v code ⟨0, by decide⟩ = decide (code.val % 2 = 1) := rfl
  have h1 : cfiBit f v code ⟨1, by decide⟩ = decide (code.val / 2 = 1) := rfl
  rw [h0, h1]
  fin_cases code <;> decide

/-- The `t`-th incident edge (`t : Fin 3`) of base vertex `v : Fin M` in a 3-regular graph `B`. -/
def incEdge3 {M : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (v : Fin M) (t : Fin 3) : Fin (baseNumE B) :=
  let u := (nbrs B v).get ⟨t.val, by rw [hreg v]; exact t.isLt⟩
  edgeOfAdj B ((mem_nbrs_iff B v u).mp (List.get_mem (nbrs B v) ⟨t.val, by rw [hreg v]; exact t.isLt⟩))

/-- Position `t : Fin 3` of edge `e` in `v`'s incident-edge list (`none` if `e` is not incident to `v`). -/
def incEdgeIdx {M : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (v : Fin M) (e : Fin (baseNumE B)) : Option (Fin 3) :=
  let ep := edgeEndpoints B e
  if h1 : ep.1 = v then
    have hmem : ep.2 ∈ nbrs B v := by
      have hv := (edgeEndpoints_valid B e).2
      rw [h1] at hv
      exact (mem_nbrs_iff B v ep.2).mpr hv
    some ⟨(nbrs B v).idxOf ep.2, by rw [← hreg v]; exact List.idxOf_lt_length_of_mem hmem⟩
  else if h2 : ep.2 = v then
    have hmem : ep.1 ∈ nbrs B v := by
      have hv := (edgeEndpoints_valid B e).2
      rw [h2] at hv
      exact (mem_nbrs_iff B v ep.1).mpr ((B.symm ep.1 v).symm ▸ hv)
    some ⟨(nbrs B v).idxOf ep.1, by rw [← hreg v]; exact List.idxOf_lt_length_of_mem hmem⟩
  else none

/-- `incEdgeIdx B hreg v (incEdge3 B hreg v t) = some t`. -/
theorem incEdgeIdx_incEdge3 {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (v : Fin M) (t : Fin 3) :
    incEdgeIdx B hreg v (incEdge3 B hreg v t) = some t := by
  dsimp only [incEdgeIdx, incEdge3]
  let u := (nbrs B v).get ⟨t.val, by rw [hreg v]; exact t.isLt⟩
  have hadj : B.adj v u = true :=
    (mem_nbrs_iff B v u).mp (List.get_mem (nbrs B v) ⟨t.val, by rw [hreg v]; exact t.isLt⟩)
  have hep := edgeEndpoints_edgeOfAdj B hadj
  have hnd := nodup_nbrs B v
  have hidx : (nbrs B v).idxOf u = t.val := List.Nodup.idxOf_getElem hnd t.val (by rw [hreg v]; exact t.isLt)
  by_cases hlt : v.val < u.val
  · simp only [hep, hlt, ↓reduceIte, ↓reduceDIte]
    congr 1; exact Fin.ext hidx
  · have hne : u ≠ v := fun he => by rw [he, B.irrefl v] at hadj; cases hadj
    simp only [hep, hlt, ↓reduceIte, hne, ↓reduceDIte]
    congr 1; exact Fin.ext hidx

/-- If `incEdgeIdx B hreg v e = some t`, then `incEdge3 B hreg v t = e`. -/
theorem incEdge3_of_incEdgeIdx {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) {v : Fin M} {e : Fin (baseNumE B)} {t : Fin 3}
    (h : incEdgeIdx B hreg v e = some t) : incEdge3 B hreg v t = e := by
  dsimp only [incEdgeIdx] at h
  have hval := edgeEndpoints_valid B e
  by_cases h1 : (edgeEndpoints B e).1 = v
  · simp only [h1, ↓reduceDIte, Option.some.injEq] at h
    subst h
    apply edgeEndpoints_inj B
    dsimp only [incEdge3]
    have hmem : (edgeEndpoints B e).2 ∈ nbrs B v := (mem_nbrs_iff B v (edgeEndpoints B e).2).mpr (h1 ▸ hval.2)
    have hget : (nbrs B v).get ⟨(nbrs B v).idxOf (edgeEndpoints B e).2, List.idxOf_lt_length_of_mem hmem⟩ =
        (edgeEndpoints B e).2 :=
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
    have hlt : v.val < (edgeEndpoints B e).2.val := h1 ▸ hval.1
    rw [edgeEndpoints_edgeOfAdj B]
    simp only [hget, hlt, ↓reduceIte]
    exact Prod.ext h1.symm rfl
  · by_cases h2 : (edgeEndpoints B e).2 = v
    · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at h
      subst h
      apply edgeEndpoints_inj B
      dsimp only [incEdge3]
      have hadj_v : B.adj v (edgeEndpoints B e).1 = true := by
        rw [← h2, B.symm]; exact hval.2
      have hmem : (edgeEndpoints B e).1 ∈ nbrs B v :=
        (mem_nbrs_iff B v (edgeEndpoints B e).1).mpr hadj_v
      have hget : (nbrs B v).get ⟨(nbrs B v).idxOf (edgeEndpoints B e).1, List.idxOf_lt_length_of_mem hmem⟩ =
          (edgeEndpoints B e).1 :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
      have hlt : ¬ (v.val < (edgeEndpoints B e).1.val) := by have := hval.1; rw [h2] at this; omega
      rw [edgeEndpoints_edgeOfAdj B]
      simp only [hget, hlt, ↓reduceIte]
      exact Prod.ext rfl h2.symm
    · simp only [h1, h2, ↓reduceDIte, reduceCtorEq] at h

/-- `incEdgeIdx B hreg v e` is `some` iff `v` is one of the two endpoints of `e`. -/
theorem incEdgeIdx_isSome_iff {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (v : Fin M) (e : Fin (baseNumE B)) :
    (incEdgeIdx B hreg v e).isSome = true ↔
      (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v := by
  dsimp only [incEdgeIdx]
  by_cases h1 : (edgeEndpoints B e).1 = v
  · simp [h1]
  · by_cases h2 : (edgeEndpoints B e).2 = v
    · simp [h1, h2]
    · simp [h1, h2]

/-- Adjacency between vertex-gadget vertex `(v, code)` and edge-gadget vertex `(e, b)`. -/
def cfiVtxEdgeAdj {M : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (f : Fin M → Bool) (v : Fin M) (code : Fin 4) (e : Fin (baseNumE B)) (b : Bool) : Bool :=
  match incEdgeIdx B hreg v e with
  | none => false
  | some t => decide (cfiBit f v code t = b)

/-- Unlabeled 3-regular Cai–Fürer–Immerman simple graph `cfiGraph B hreg f` on `4 * M + 2 * E`
vertices (`= 7 * M`). -/
def cfiGraph {M : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (f : Fin M → Bool) : SimpleGraphSpec (cfiNumV B) where
  adj := fun x y =>
    if hx : x.val < 4 * M then
      if hy : y.val < 4 * M then false
      else
        let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
        let code : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
        let e : Fin (baseNumE B) := ⟨(y.val - 4 * M) / 2, by
          have := y.isLt; dsimp only [cfiNumV] at this; omega⟩
        let b : Bool := decide ((y.val - 4 * M) % 2 = 1)
        cfiVtxEdgeAdj B hreg f v code e b
    else
      if hy : y.val < 4 * M then
        let v : Fin M := ⟨y.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
        let code : Fin 4 := ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩
        let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
          have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
        let b : Bool := decide ((x.val - 4 * M) % 2 = 1)
        cfiVtxEdgeAdj B hreg f v code e b
      else
        decide ((x.val - 4 * M) / 2 = (y.val - 4 * M) / 2) &&
          decide ((x.val - 4 * M) % 2 ≠ (y.val - 4 * M) % 2)
  symm := fun x y => by
    by_cases hx : x.val < 4 * M <;> by_cases hy : y.val < 4 * M
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
      by_cases h1 : (x.val - 4 * M) / 2 = (y.val - 4 * M) / 2
      · by_cases h2 : (x.val - 4 * M) % 2 ≠ (y.val - 4 * M) % 2
        · rw [decide_eq_true h1, decide_eq_true h1.symm, decide_eq_true h2,
            decide_eq_true (Ne.symm h2)]
        · rw [decide_eq_true h1, decide_eq_true h1.symm, decide_eq_false h2,
            decide_eq_false (fun hc => h2 (Ne.symm hc))]
      · have h1' : (y.val - 4 * M) / 2 ≠ (x.val - 4 * M) / 2 := fun hc => h1 hc.symm
        rw [decide_eq_false h1, decide_eq_false h1', Bool.false_and, Bool.false_and]
  irrefl := fun x => by
    by_cases hx : x.val < 4 * M
    · simp only [hx, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte, decide_true, ne_eq, not_true_eq_false, decide_false,
        Bool.and_false]

/-- Decoding `cfiVtx`: every `x` with `x.val < 4 * M` equals `cfiVtx B v code`. -/
theorem cfiVtx_decode {M : Nat} (B : SimpleGraphSpec M) (x : Fin (cfiNumV B)) (hx : x.val < 4 * M) :
    x = cfiVtx B ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
      ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext; dsimp only [cfiVtx]; omega

/-- Decoding `cfiEdge`: every `x` with `¬ x.val < 4 * M` equals `cfiEdge B e b`. -/
theorem cfiEdge_decode {M : Nat} (B : SimpleGraphSpec M) (x : Fin (cfiNumV B))
    (hx : ¬ x.val < 4 * M) :
    x = cfiEdge B ⟨(x.val - 4 * M) / 2, by have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
      (decide ((x.val - 4 * M) % 2 = 1)) := by
  apply Fin.ext; dsimp only [cfiEdge]
  by_cases hm : (x.val - 4 * M) % 2 = 1 <;> simp [hm] <;> omega

/-- Adjacency of `cfiGraph` on two vertex-gadget vertices is always `false`. -/
@[simp] theorem cfiGraph_adj_vtx_vtx {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f : Fin M → Bool)
    (v₁ v₂ : Fin M) (c₁ c₂ : Fin 4) :
    (cfiGraph B hreg f).adj (cfiVtx B v₁ c₁) (cfiVtx B v₂ c₂) = false := by
  dsimp only [cfiGraph, cfiVtx]
  have h1 : 4 * v₁.val + c₁.val < 4 * M := by omega
  have h2 : 4 * v₂.val + c₂.val < 4 * M := by omega
  simp only [h1, h2, ↓reduceDIte]

/-- Adjacency of `cfiGraph` between `cfiVtx B v c` and `cfiEdge B e b`. -/
@[simp] theorem cfiGraph_adj_vtx_edge {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f : Fin M → Bool)
    (v : Fin M) (c : Fin 4) (e : Fin (baseNumE B)) (b : Bool) :
    (cfiGraph B hreg f).adj (cfiVtx B v c) (cfiEdge B e b) = cfiVtxEdgeAdj B hreg f v c e b := by
  dsimp only [cfiGraph, cfiVtx, cfiEdge]
  have h1 : 4 * v.val + c.val < 4 * M := by omega
  have h2 : ¬ (4 * M + 2 * e.val + (if b then 1 else 0) < 4 * M) := by omega
  simp only [h1, h2, ↓reduceDIte]
  have hv : (⟨(4 * v.val + c.val) / 4, by omega⟩ : Fin M) = v := Fin.ext (by dsimp only; omega)
  have hc : (⟨(4 * v.val + c.val) % 4, by omega⟩ : Fin 4) = c := Fin.ext (by dsimp only; omega)
  have he : (⟨(4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) / 2, by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩ : Fin (baseNumE B)) = e :=
    Fin.ext (by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hm : (4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) % 2 = if b then 1 else 0 := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hb : decide ((4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) % 2 = 1) = b := by
    rw [hm]; cases b <;> decide
  congr 1

/-- Adjacency of `cfiGraph` between two edge-gadget vertices `cfiEdge B e₁ b₁` and `cfiEdge B e₂ b₂`. -/
@[simp] theorem cfiGraph_adj_edge_edge {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f : Fin M → Bool)
    (e₁ e₂ : Fin (baseNumE B)) (b₁ b₂ : Bool) :
    (cfiGraph B hreg f).adj (cfiEdge B e₁ b₁) (cfiEdge B e₂ b₂) =
      (decide (e₁ = e₂) && decide (b₁ ≠ b₂)) := by
  dsimp only [cfiGraph, cfiEdge]
  have h1 : ¬ (4 * M + 2 * e₁.val + (if b₁ then 1 else 0) < 4 * M) := by omega
  have h2 : ¬ (4 * M + 2 * e₂.val + (if b₂ then 1 else 0) < 4 * M) := by omega
  simp only [h1, h2, ↓reduceDIte]
  have he1 : (4 * M + 2 * e₁.val + (if b₁ then 1 else 0) - 4 * M) / 2 = e₁.val := by
    cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have he2 : (4 * M + 2 * e₂.val + (if b₂ then 1 else 0) - 4 * M) / 2 = e₂.val := by
    cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hm1 : (4 * M + 2 * e₁.val + (if b₁ then 1 else 0) - 4 * M) % 2 = if b₁ then 1 else 0 := by
    cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hm2 : (4 * M + 2 * e₂.val + (if b₂ then 1 else 0) - 4 * M) % 2 = if b₂ then 1 else 0 := by
    cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  rw [he1, he2, hm1, hm2]
  by_cases h : e₁ = e₂
  · subst h
    simp only [decide_true, Bool.true_and]
    cases b₁ <;> cases b₂ <;> decide
  · have hne : e₁.val ≠ e₂.val := fun hv => h (Fin.ext hv)
    rw [decide_eq_false hne, decide_eq_false h, Bool.false_and, Bool.false_and]

/-- Every vertex-gadget vertex `cfiVtx B v code` has exact degree `3` in `cfiGraph B hreg f`. -/
theorem cfiGraph_deg_vtx {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f : Fin M → Bool) (v : Fin M) (code : Fin 4) :
    (nbrs (cfiGraph B hreg f) (cfiVtx B v code)).length = 3 := by
  let N3 : List (Fin (cfiNumV B)) := (List.finRange 3).map fun t =>
    cfiEdge B (incEdge3 B hreg v t) (cfiBit f v code t)
  have hnd : N3.Nodup := by
    refine (List.nodup_finRange 3).map fun t₁ t₂ heq => ?_
    have hv := congrArg Fin.val heq
    dsimp only [cfiEdge] at hv
    have he_eq : incEdge3 B hreg v t₁ = incEdge3 B hreg v t₂ := Fin.ext (by
      generalize hb1 : cfiBit f v code t₁ = b1 at hv
      generalize hb2 : cfiBit f v code t₂ = b2 at hv
      cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> omega)
    have h1 := incEdgeIdx_incEdge3 B hreg v t₁
    have h2 := incEdgeIdx_incEdge3 B hreg v t₂
    rw [he_eq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hsub1 : ∀ y ∈ N3, y ∈ nbrs (cfiGraph B hreg f) (cfiVtx B v code) := by
    intro y hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
    rw [mem_nbrs_iff, cfiGraph_adj_vtx_edge]
    dsimp only [cfiVtxEdgeAdj]
    rw [incEdgeIdx_incEdge3 B hreg v t]
    dsimp only
    exact decide_eq_true rfl
  have hsub2 : ∀ y ∈ nbrs (cfiGraph B hreg f) (cfiVtx B v code), y ∈ N3 := by
    intro y hy
    have hadj := (mem_nbrs_iff _ _ _).mp hy
    by_cases hyl : y.val < 4 * M
    · rw [cfiVtx_decode B y hyl, cfiGraph_adj_vtx_vtx] at hadj; cases hadj
    · rw [cfiEdge_decode B y hyl, cfiGraph_adj_vtx_edge] at hadj
      dsimp only [cfiVtxEdgeAdj] at hadj
      cases hi : incEdgeIdx B hreg v _ with
      | none => rw [hi] at hadj; cases hadj
      | some t =>
          rw [hi] at hadj
          have hb := of_decide_eq_true hadj
          have he := incEdge3_of_incEdgeIdx B hreg hi
          refine List.mem_map.mpr ⟨t, List.mem_finRange t, ?_⟩
          rw [cfiEdge_decode B y hyl, he, hb]
  have hle1 := mgt_nodup_length_le_of_subset N3 _ hnd hsub1
  have hle2 := mgt_nodup_length_le_of_subset _ N3 (nodup_nbrs _ _) hsub2
  simp only [N3, List.length_map, List.length_finRange] at hle1 hle2
  omega

/-- For any `v, t, b`, exactly `2` of the `4` codes in `Fin 4` satisfy `cfiBit f v code t = b`. -/
theorem cfiBit_count_two {M : Nat} (f : Fin M → Bool) (v : Fin M) (t : Fin 3) (b : Bool) :
    ((List.finRange 4).filter fun c => decide (cfiBit f v c t = b)).length = 2 := by
  have h : ∀ (fv : Bool) (t : Fin 3) (b : Bool),
      ((List.finRange 4).filter fun c =>
        decide ((match t.val with
          | 0 => decide (c.val % 2 = 1)
          | 1 => decide (c.val / 2 = 1)
          | _ => xor (xor (decide (c.val % 2 = 1)) (decide (c.val / 2 = 1))) fv) = b)).length = 2 := by
    decide
  exact h (f v) t b

/-- Every edge-gadget vertex `cfiEdge B e b` has exact degree `5` in `cfiGraph B hreg f`. -/
theorem cfiGraph_deg_edge {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f : Fin M → Bool)
    (e : Fin (baseNumE B)) (b : Bool) :
    (nbrs (cfiGraph B hreg f) (cfiEdge B e b)).length = 5 := by
  let ep := edgeEndpoints B e
  have hval := edgeEndpoints_valid B e
  have hne : ep.1 ≠ ep.2 := fun h => by
    have hlt : ep.1.val < ep.2.val := hval.1
    rw [h] at hlt; omega
  have hi1 : (incEdgeIdx B hreg ep.1 e).isSome = true :=
    (incEdgeIdx_isSome_iff B hreg ep.1 e).mpr (Or.inl rfl)
  have hi2 : (incEdgeIdx B hreg ep.2 e).isSome = true :=
    (incEdgeIdx_isSome_iff B hreg ep.2 e).mpr (Or.inr rfl)
  obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp hi1
  obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp hi2
  let L1 : List (Fin (cfiNumV B)) :=
    ((List.finRange 4).filter fun c => decide (cfiBit f ep.1 c t₁ = b)).map (cfiVtx B ep.1)
  let L2 : List (Fin (cfiNumV B)) :=
    ((List.finRange 4).filter fun c => decide (cfiBit f ep.2 c t₂ = b)).map (cfiVtx B ep.2)
  let N5 : List (Fin (cfiNumV B)) := cfiEdge B e (!b) :: (L1 ++ L2)
  have hvtx_inj : ∀ v₁ v₂ c₁ c₂, cfiVtx B v₁ c₁ = cfiVtx B v₂ c₂ → v₁ = v₂ ∧ c₁ = c₂ := by
    intro v₁ v₂ c₁ c₂ h
    have hv := congrArg Fin.val h; dsimp only [cfiVtx] at hv
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hnd1 : L1.Nodup := ((List.nodup_finRange 4).filter _).map fun _ _ h => (hvtx_inj _ _ _ _ h).2
  have hnd2 : L2.Nodup := ((List.nodup_finRange 4).filter _).map fun _ _ h => (hvtx_inj _ _ _ _ h).2
  have hnd12 : (L1 ++ L2).Nodup := by
    refine List.nodup_append.mpr ⟨hnd1, hnd2, fun x hx1 y hx2 heq => ?_⟩
    subst heq
    obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨c₂, _, he⟩ := List.mem_map.mp hx2
    exact hne (hvtx_inj _ _ _ _ he).1.symm
  have hnd : N5.Nodup := by
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, hnd12⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨c, _, he⟩ := List.mem_map.mp h1
      have hv := congrArg Fin.val he; dsimp only [cfiVtx, cfiEdge] at hv; omega
    · obtain ⟨c, _, he⟩ := List.mem_map.mp h2
      have hv := congrArg Fin.val he; dsimp only [cfiVtx, cfiEdge] at hv; omega
  have hsub1 : ∀ y ∈ N5, y ∈ nbrs (cfiGraph B hreg f) (cfiEdge B e b) := by
    intro y hy
    rw [mem_nbrs_iff]
    rcases List.mem_cons.mp hy with rfl | hrest
    · rw [cfiGraph_adj_edge_edge]; simp only [decide_true, Bool.true_and]; cases b <;> decide
    · rcases List.mem_append.mp hrest with h1 | h2
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h1
        rw [(cfiGraph B hreg f).symm, cfiGraph_adj_vtx_edge]
        dsimp only [cfiVtxEdgeAdj]
        rw [ht₁]; exact (List.mem_filter.mp hc).2
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
        rw [(cfiGraph B hreg f).symm, cfiGraph_adj_vtx_edge]
        dsimp only [cfiVtxEdgeAdj]
        rw [ht₂]; exact (List.mem_filter.mp hc).2
  have hsub2 : ∀ y ∈ nbrs (cfiGraph B hreg f) (cfiEdge B e b), y ∈ N5 := by
    intro y hy
    have hadj := (mem_nbrs_iff _ _ _).mp hy
    by_cases hyl : y.val < 4 * M
    · have hyd : y = cfiVtx B ⟨y.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
          ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩ := cfiVtx_decode B y hyl
      generalize hv_def : (⟨y.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) = v at hyd
      generalize hc_def : (⟨y.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c at hyd
      rw [hyd, (cfiGraph B hreg f).symm, cfiGraph_adj_vtx_edge] at hadj
      dsimp only [cfiVtxEdgeAdj] at hadj
      cases hi : incEdgeIdx B hreg v e with
      | none => rw [hi] at hadj; cases hadj
      | some t =>
          rw [hi] at hadj
          have hvs : (incEdgeIdx B hreg v e).isSome = true := by rw [hi]; rfl
          rcases (incEdgeIdx_isSome_iff B hreg v e).mp hvs with hv1 | hv2
          · have hv_eq : v = ep.1 := hv1.symm
            subst hv_eq
            have ht_eq : t = t₁ := Option.some.inj (hi.symm.trans ht₁)
            subst ht_eq
            refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
            rw [hyd]
            exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, hadj⟩, rfl⟩
          · have hv_eq : v = ep.2 := hv2.symm
            subst hv_eq
            have ht_eq : t = t₂ := Option.some.inj (hi.symm.trans ht₂)
            subst ht_eq
            refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
            rw [hyd]
            exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, hadj⟩, rfl⟩
    · rw [cfiEdge_decode B y hyl, cfiGraph_adj_edge_edge] at hadj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
      obtain ⟨he_eq, hb_ne⟩ := hadj
      refine List.mem_cons.mpr (Or.inl ?_)
      rw [cfiEdge_decode B y hyl, ← he_eq]
      congr 1
      generalize hyb : decide ((y.val - 4 * M) % 2 = 1) = yb at hb_ne ⊢
      cases b <;> cases yb <;> first | rfl | exact False.elim (hb_ne rfl)
  have hle1 := mgt_nodup_length_le_of_subset N5 _ hnd hsub1
  have hle2 := mgt_nodup_length_le_of_subset _ N5 (nodup_nbrs _ _) hsub2
  have hlen5 : N5.length = 5 := by
    dsimp only [N5, L1, L2]
    simp only [List.length_cons, List.length_append, List.length_map, cfiBit_count_two]
  omega

/-- XOR fold over a list of elements with Boolean weights. -/
def xorList {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun x acc => xor (f x) acc) false

private theorem xorList_nil {α : Type} (f : α → Bool) : xorList [] f = false := rfl

private theorem xorList_cons {α : Type} (a : α) (xs : List α) (f : α → Bool) :
    xorList (a :: xs) f = xor (f a) (xorList xs f) := rfl

private theorem xorList_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : xorList l f = xorList l g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
      rw [xorList_cons, xorList_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem xorList_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorList l (fun x => xor (f x) (g x)) = xor (xorList l f) (xorList l g) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
      rw [xorList_cons, xorList_cons, xorList_cons, ih]
      cases f a <;> cases g a <;> cases xorList xs f <;> cases xorList xs g <;> rfl

private theorem xorList_append {α : Type} (l₁ l₂ : List α) (f : α → Bool) :
    xorList (l₁ ++ l₂) f = xor (xorList l₁ f) (xorList l₂ f) := by
  induction l₁ with
  | nil => simp [xorList_nil]
  | cons a xs ih =>
      rw [List.cons_append, xorList_cons, xorList_cons, ih]
      cases f a <;> cases xorList xs f <;> cases xorList l₂ f <;> rfl

private theorem xorList_perm_bij {M : Nat} (σ : FinBij M) (f : Fin M → Bool) :
    xorList (List.finRange M) (fun v => f (σ.toFun v)) = xorList (List.finRange M) f := by
  have hgen : ∀ (l₁ l₂ : List (Fin M)), l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → xorList l₁ f = xorList l₂ f := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hiff
        cases l₂ with
        | nil => rfl
        | cons y _ => exact False.elim (by have := (hiff y).mpr List.mem_cons_self; cases this)
    | cons x xs ih =>
        intro l₂ hnd1 hnd2 hiff
        obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd1
        have hx2 : x ∈ l₂ := (hiff x).mp List.mem_cons_self
        obtain ⟨l₂a, l₂b, rfl⟩ := List.append_of_mem hx2
        have h1 := List.nodup_append.mp hnd2
        have h2 := List.nodup_cons.mp h1.2.1
        have hnd2' : (l₂a ++ l₂b).Nodup :=
          List.nodup_append.mpr ⟨h1.1, h2.2, fun a ha b hb => h1.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
        have hiff' : ∀ z, z ∈ xs ↔ z ∈ l₂a ++ l₂b := by
          intro z
          constructor
          · intro hz
            have hne : z ≠ x := fun he => hx_nin (he ▸ hz)
            rcases List.mem_append.mp ((hiff z).mp (List.mem_cons_of_mem _ hz)) with ha | hb
            · exact List.mem_append_left _ ha
            · rcases List.mem_cons.mp hb with rfl | hb'
              · exact False.elim (hne rfl)
              · exact List.mem_append_right _ hb'
          · intro hz
            have hne : z ≠ x := fun he => by
              subst he
              rcases List.mem_append.mp hz with ha | hb
              · exact h1.2.2 z ha z List.mem_cons_self rfl
              · exact h2.1 hb
            have hm : z ∈ l₂a ++ x :: l₂b := by
              rcases List.mem_append.mp hz with ha | hb
              · exact List.mem_append_left _ ha
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
            exact (List.mem_cons.mp ((hiff z).mpr hm)).resolve_left hne
        have hrec := ih (l₂a ++ l₂b) hxs_nd hnd2' hiff'
        rw [xorList_append] at hrec
        rw [xorList_cons, xorList_append, xorList_cons, hrec]
        cases f x <;> cases xorList l₂a f <;> cases xorList l₂b f <;> rfl
  have hmap : xorList ((List.finRange M).map σ.toFun) f =
      xorList (List.finRange M) (fun v => f (σ.toFun v)) := by
    have hm : ∀ (l : List (Fin M)), xorList (l.map σ.toFun) f = xorList l (fun v => f (σ.toFun v)) := by
      intro l; induction l with | nil => rfl | cons a xs ih => rw [List.map_cons, xorList_cons, xorList_cons, ih]
    exact hm _
  rw [← hmap]
  refine hgen ((List.finRange M).map σ.toFun) (List.finRange M)
    ((List.nodup_finRange M).map fun _ _ h => σ.injective h)
    (List.nodup_finRange M) fun v =>
      ⟨fun _ => List.mem_finRange v, fun _ =>
        List.mem_map.mpr ⟨σ.invFun v, List.mem_finRange _, σ.right_inv v⟩⟩

/-- Boundary parity of an edge-flipping subset `x : Fin (baseNumE B) → Bool` at base vertex `v`:
XOR of `x e` over the `3` edges incident to `v`. -/
def edgeBoundary {M : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (x : Fin (baseNumE B) → Bool) (v : Fin M) : Bool :=
  xor (xor (x (incEdge3 B hreg v ⟨0, by decide⟩)) (x (incEdge3 B hreg v ⟨1, by decide⟩)))
    (x (incEdge3 B hreg v ⟨2, by decide⟩))

/-- The total XOR of `edgeBoundary B hreg x` over all base vertices `v : Fin M` is always `false`
(every edge contributes `x e` at both of its endpoints). -/
theorem xorList_edgeBoundary_false {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (x : Fin (baseNumE B) → Bool) :
    xorList (List.finRange M) (edgeBoundary B hreg x) = false := by
  have h_eq_filt : ∀ v : Fin M, edgeBoundary B hreg x v =
      xorList (List.finRange (baseNumE B)) (fun e =>
        if (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v then x e else false) := by
    intro v
    have hsplit : ∀ (es : List (Fin (baseNumE B))),
        xorList es (fun e => if (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v then x e else false) =
        xorList (es.filter (fun e => decide ((edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v))) x := by
      intro es
      induction es with
      | nil => rfl
      | cons e rest ih =>
          rw [List.filter_cons, xorList_cons]
          by_cases h : (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v
          · rw [ite_eq_left_iff.mpr (fun hc => False.elim (hc h)), decide_eq_true h]
            simp only [↓reduceIte]
            rw [xorList_cons, ih]
          · rw [ite_eq_right_iff.mpr (fun hc => False.elim (h hc)), decide_eq_false h]
            simp only [↓reduceIte, Bool.false_eq_true]
            rw [Bool.false_xor, ih]
    rw [hsplit (List.finRange (baseNumE B))]
    let e0 := incEdge3 B hreg v ⟨0, by decide⟩
    let e1 := incEdge3 B hreg v ⟨1, by decide⟩
    let e2 := incEdge3 B hreg v ⟨2, by decide⟩
    have hne01 : e0 ≠ e1 := fun h => by
      dsimp only [e0, e1] at h
      have h1 := incEdgeIdx_incEdge3 B hreg v ⟨0, by decide⟩
      have h2 := incEdgeIdx_incEdge3 B hreg v ⟨1, by decide⟩
      rw [h] at h1; cases Option.some.inj (h1.symm.trans h2)
    have hne02 : e0 ≠ e2 := fun h => by
      dsimp only [e0, e2] at h
      have h1 := incEdgeIdx_incEdge3 B hreg v ⟨0, by decide⟩
      have h2 := incEdgeIdx_incEdge3 B hreg v ⟨2, by decide⟩
      rw [h] at h1; cases Option.some.inj (h1.symm.trans h2)
    have hne12 : e1 ≠ e2 := fun h => by
      dsimp only [e1, e2] at h
      have h1 := incEdgeIdx_incEdge3 B hreg v ⟨1, by decide⟩
      have h2 := incEdgeIdx_incEdge3 B hreg v ⟨2, by decide⟩
      rw [h] at h1; cases Option.some.inj (h1.symm.trans h2)
    have hperm : ∀ (l₁ l₂ : List (Fin (baseNumE B))), l₁.Nodup → l₂.Nodup →
        (∀ e, e ∈ l₁ ↔ e ∈ l₂) → xorList l₁ x = xorList l₂ x := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ _ _ hiff
          cases l₂ with
          | nil => rfl
          | cons y _ => exact False.elim (by have := (hiff y).mpr List.mem_cons_self; cases this)
      | cons a xs ih =>
          intro l₂ hnd1 hnd2 hiff
          obtain ⟨ha_nin, hxs_nd⟩ := List.nodup_cons.mp hnd1
          have ha2 : a ∈ l₂ := (hiff a).mp List.mem_cons_self
          obtain ⟨l₂a, l₂b, rfl⟩ := List.append_of_mem ha2
          have h1 := List.nodup_append.mp hnd2
          have h2 := List.nodup_cons.mp h1.2.1
          have hnd2' : (l₂a ++ l₂b).Nodup :=
            List.nodup_append.mpr ⟨h1.1, h2.2, fun u hu w hw =>
              h1.2.2 u hu w (List.mem_cons_of_mem _ hw)⟩
          have hiff' : ∀ z, z ∈ xs ↔ z ∈ l₂a ++ l₂b := by
            intro z; constructor
            · intro hz
              have hne : z ≠ a := fun he => ha_nin (he ▸ hz)
              rcases List.mem_append.mp ((hiff z).mp (List.mem_cons_of_mem _ hz)) with hA | hB
              · exact List.mem_append_left _ hA
              · rcases List.mem_cons.mp hB with rfl | hB'
                · exact False.elim (hne rfl)
                · exact List.mem_append_right _ hB'
            · intro hz
              have hne : z ≠ a := fun he => by
                subst he
                rcases List.mem_append.mp hz with hA | hB
                · exact h1.2.2 z hA z List.mem_cons_self rfl
                · exact h2.1 hB
              have hm : z ∈ l₂a ++ a :: l₂b := by
                rcases List.mem_append.mp hz with hA | hB
                · exact List.mem_append_left _ hA
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)
              exact (List.mem_cons.mp ((hiff z).mpr hm)).resolve_left hne
          have hrec := ih (l₂a ++ l₂b) hxs_nd hnd2' hiff'
          rw [xorList_append] at hrec
          rw [xorList_cons, xorList_append, xorList_cons, hrec]
          cases x a <;> cases xorList l₂a x <;> cases xorList l₂b x <;> rfl
    have hnd3 : ([e0, e1, e2] : List (Fin (baseNumE B))).Nodup := by
      simp [hne01, hne02, hne12]
    have hiff : ∀ e, e ∈ [e0, e1, e2] ↔
        e ∈ (List.finRange (baseNumE B)).filter
          (fun e => decide ((edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v)) := by
      intro e
      rw [List.mem_filter]
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and,
        decide_eq_true_eq]
      rw [← incEdgeIdx_isSome_iff B hreg v e]
      constructor
      · rintro (rfl | rfl | rfl)
        · rw [incEdgeIdx_incEdge3]; rfl
        · rw [incEdgeIdx_incEdge3]; rfl
        · rw [incEdgeIdx_incEdge3]; rfl
      · intro hs
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
        have he := incEdge3_of_incEdgeIdx B hreg ht
        fin_cases t
        · exact Or.inl he.symm
        · exact Or.inr (Or.inl he.symm)
        · exact Or.inr (Or.inr he.symm)
    have hpeq := hperm [e0, e1, e2] _ hnd3 ((List.nodup_finRange _).filter _) hiff
    rw [← hpeq]
    dsimp only [edgeBoundary, xorList, List.foldr_cons, List.foldr_nil, e0, e1, e2]
    cases x (incEdge3 B hreg v ⟨0, by decide⟩) <;>
    cases x (incEdge3 B hreg v ⟨1, by decide⟩) <;>
    cases x (incEdge3 B hreg v ⟨2, by decide⟩) <;> rfl
  rw [xorList_congr fun v _ => h_eq_filt v]
  -- Swap the two `xorList` sums: for each edge `e`, exactly 2 vertices match `e.1` or `e.2`.
  have hcomm : ∀ (vs : List (Fin M)) (es : List (Fin (baseNumE B))) (g : Fin M → Fin (baseNumE B) → Bool),
      xorList vs (fun v => xorList es (fun e => g v e)) =
      xorList es (fun e => xorList vs (fun v => g v e)) := by
    intro vs
    induction vs with
    | nil =>
        intro es g
        have hz : ∀ l : List (Fin (baseNumE B)), xorList l (fun _ => false) = false := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [xorList, ih]
        exact (hz es).symm
    | cons v vs' ih =>
        intro es g
        rw [xorList_cons, ih es g, ← xorList_xor]
        rfl
  rw [hcomm]
  have hedge_zero : ∀ e ∈ List.finRange (baseNumE B),
      xorList (List.finRange M) (fun v =>
        if (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v then x e else false) = false := by
    intro e _
    have hval := edgeEndpoints_valid B e
    have hne : (edgeEndpoints B e).1 ≠ (edgeEndpoints B e).2 := fun h => by
      have := hval.1; rw [h] at this; omega
    have hsplit : ∀ (vs : List (Fin M)), vs.Nodup →
        (edgeEndpoints B e).1 ∈ vs → (edgeEndpoints B e).2 ∈ vs →
        xorList vs (fun v =>
          if (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v then x e else false) = false := by
      intro vs hnd h1 h2
      obtain ⟨va, vb, rfl⟩ := List.append_of_mem h1
      have hna := List.nodup_append.mp hnd
      have hnc := List.nodup_cons.mp hna.2.1
      rw [xorList_append, xorList_cons]
      simp only [true_or, ↓reduceIte]
      have h2_in : (edgeEndpoints B e).2 ∈ va ++ vb := by
        rcases List.mem_append.mp h2 with hA | hB
        · exact List.mem_append_left _ hA
        · rcases List.mem_cons.mp hB with hE | hB'
          · exact False.elim (hne hE.symm)
          · exact List.mem_append_right _ hB'
      have hone : ∀ (l : List (Fin M)), l.Nodup → (edgeEndpoints B e).1 ∉ l →
          (edgeEndpoints B e).2 ∈ l →
          xorList l (fun v =>
            if (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v then x e else false) = x e := by
        intro l
        induction l with
        | nil => intro _ _ hm; cases hm
        | cons w ws ihw =>
            intro hl_nd h1n h2m
            obtain ⟨hw_nin, hws_nd⟩ := List.nodup_cons.mp hl_nd
            have h1w : (edgeEndpoints B e).1 ≠ w := fun he => h1n (he ▸ List.mem_cons_self)
            rw [xorList_cons]
            rcases List.mem_cons.mp h2m with rfl | h2r
            · simp only [h1w, or_true, ↓reduceIte]
              have hz : ∀ ls : List (Fin M), (edgeEndpoints B e).1 ∉ ls → (edgeEndpoints B e).2 ∉ ls →
                  xorList ls (fun v =>
                    if (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v then x e else false) = false := by
                intro ls
                induction ls with
                | nil => intro _ _; rfl
                | cons z zs ihz =>
                    intro h1z h2z
                    have hz1 : (edgeEndpoints B e).1 ≠ z := fun h => h1z (h ▸ List.mem_cons_self)
                    have hz2 : (edgeEndpoints B e).2 ≠ z := fun h => h2z (h ▸ List.mem_cons_self)
                    rw [xorList_cons]
                    simp only [hz1, hz2, or_self, ↓reduceIte, Bool.false_xor]
                    exact ihz (fun h => h1z (List.mem_cons_of_mem _ h))
                      (fun h => h2z (List.mem_cons_of_mem _ h))
              rw [hz ws (fun h => h1n (List.mem_cons_of_mem _ h)) hw_nin, Bool.xor_false]
            · have h2w : (edgeEndpoints B e).2 ≠ w := fun he => hw_nin (he ▸ h2r)
              simp only [h1w, h2w, or_self, ↓reduceIte, Bool.false_xor]
              exact ihw hws_nd (fun h => h1n (List.mem_cons_of_mem _ h)) h2r
      have hnd_ab : (va ++ vb).Nodup :=
        List.nodup_append.mpr ⟨hna.1, hnc.2, fun u hu w hw => hna.2.2 u hu w (List.mem_cons_of_mem _ hw)⟩
      have h1_nin : (edgeEndpoints B e).1 ∉ va ++ vb := by
        intro hm
        rcases List.mem_append.mp hm with hA | hB
        · exact hna.2.2 _ hA _ List.mem_cons_self rfl
        · exact hnc.1 hB
      have hab := hone (va ++ vb) hnd_ab h1_nin h2_in
      rw [xorList_append] at hab
      let pred : Fin M → Bool := fun v =>
        if (edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v then x e else false
      have hab' : xor (xorList va pred) (xorList vb pred) = x e := hab
      change xor (xorList va pred) (xor (x e) (xorList vb pred)) = false
      generalize hxv : x e = xv at hab' ⊢
      generalize hva : xorList va pred = av at hab' ⊢
      generalize hvb : xorList vb pred = bv at hab' ⊢
      cases xv <;> cases av <;> cases bv <;> simp_all
    exact hsplit (List.finRange M) (List.nodup_finRange M) (List.mem_finRange _) (List.mem_finRange _)
  rw [xorList_congr hedge_zero]
  have hz : ∀ l : List (Fin (baseNumE B)), xorList l (fun _ => false) = false := by
    intro l; induction l with | nil => rfl | cons _ _ ih => rw [xorList_cons, Bool.false_xor, ih]
  exact hz _

/-- Graph isomorphisms preserve vertex degrees (`(nbrs G u).length = (nbrs H (e u)).length`). -/
theorem graphIso_deg_eq {n : Nat} {G H : SimpleGraphSpec n} (e : GraphIso G H) (u : Fin n) :
    (nbrs G u).length = (nbrs H (e.bij.toFun u)).length :=
  e.bij.filter_length_eq (fun v => G.adj u v) (fun w => H.adj (e.bij.toFun u) w)
    fun v => e.map_adj u v

/-- **Unlabeled CFI Global Parity Non-Isomorphism (`cfiGraph_not_iso_of_parity_ne`):**
For any 3-regular simple graph `B : SimpleGraphSpec M` and charge vectors `f₀, f₁ : Fin M → Bool`
with `xorList (List.finRange M) f₀ ≠ xorList (List.finRange M) f₁`, the unlabeled simple graphs
`cfiGraph B hreg f₀` and `cfiGraph B hreg f₁` are NOT isomorphic. -/
theorem cfiGraph_not_iso_of_parity_ne {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (f₀ f₁ : Fin M → Bool)
    (hpar : xorList (List.finRange M) f₀ ≠ xorList (List.finRange M) f₁) :
    IsEmpty (GraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁)) := by
  refine ⟨fun φ => ?_⟩
  -- Step 1: Degree separation `3 ≠ 5` partitions `cfiVtx` from `cfiEdge`.
  have hmap_vtx : ∀ v code, (φ.bij.toFun (cfiVtx B v code)).val < 4 * M := by
    intro v code
    by_contra hge
    have hdeg := graphIso_deg_eq φ (cfiVtx B v code)
    rw [cfiGraph_deg_vtx, cfiEdge_decode B _ hge, cfiGraph_deg_edge] at hdeg
    omega
  have hmap_edge : ∀ e b, ¬ (φ.bij.toFun (cfiEdge B e b)).val < 4 * M := by
    intro e b hlt
    have hdeg := graphIso_deg_eq φ (cfiEdge B e b)
    rw [cfiGraph_deg_edge, cfiVtx_decode B _ hlt, cfiGraph_deg_vtx] at hdeg
    omega
  -- Step 2: Twin-edge matching induces edge bijection `σ_E` and flip-bit `x : Fin E → Bool`.
  let σE : Fin (baseNumE B) → Fin (baseNumE B) := fun e =>
    ⟨((φ.bij.toFun (cfiEdge B e false)).val - 4 * M) / 2, by
      have h1 := (φ.bij.toFun (cfiEdge B e false)).isLt
      have h2 := hmap_edge e false
      dsimp only [cfiNumV] at h1; omega⟩
  let x : Fin (baseNumE B) → Bool := fun e =>
    decide (((φ.bij.toFun (cfiEdge B e false)).val - 4 * M) % 2 = 1)
  have hφ_edge : ∀ e b, φ.bij.toFun (cfiEdge B e b) = cfiEdge B (σE e) (xor b (x e)) := by
    intro e b
    cases b with
    | false =>
        simp only [Bool.false_xor]
        exact cfiEdge_decode B (φ.bij.toFun (cfiEdge B e false)) (hmap_edge e false)
    | true =>
        have hadj : (cfiGraph B hreg f₀).adj (cfiEdge B e false) (cfiEdge B e true) = true := by
          rw [cfiGraph_adj_edge_edge]; simp only [decide_true, Bool.true_and]; decide
        rw [φ.map_adj] at hadj
        have h0 := cfiEdge_decode B (φ.bij.toFun (cfiEdge B e false)) (hmap_edge e false)
        have h1 := cfiEdge_decode B (φ.bij.toFun (cfiEdge B e true)) (hmap_edge e true)
        rw [h0, h1, cfiGraph_adj_edge_edge] at hadj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
        obtain ⟨he_eq, hb_ne⟩ := hadj
        rw [h1, ← he_eq]
        congr 1
        generalize hx : x e = xe
        generalize hy : decide (((φ.bij.toFun (cfiEdge B e true)).val - 4 * M) % 2 = 1) = ye
        have hne' : xe ≠ ye := by rw [← hx, ← hy]; exact hb_ne
        cases xe <;> cases ye <;> first | rfl | exact False.elim (hne' rfl)
  have hσE_inj : Function.Injective σE := by
    intro e₁ e₂ heq
    have h1 := hφ_edge e₁ false
    have h2 := hφ_edge e₂ (xor (x e₁) (x e₂))
    rw [heq] at h1
    have hxor : xor (xor (x e₁) (x e₂)) (x e₂) = xor false (x e₁) := by
      cases x e₁ <;> cases x e₂ <;> decide
    rw [hxor, ← h1] at h2
    have he := φ.bij.injective h2
    have hv := congrArg Fin.val he; dsimp only [cfiEdge] at hv
    apply Fin.ext
    generalize hbv : xor (x e₁) (x e₂) = bv at hv
    cases bv <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> omega
  -- Step 3: Base-vertex map `σV` from `φ(cfiVtx B v 0)`, proved bijective via simple-graph 3-edge uniqueness.
  let σV : Fin M → Fin M := fun v =>
    ⟨(φ.bij.toFun (cfiVtx B v ⟨0, by decide⟩)).val / 4,
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := hmap_vtx v ⟨0, by decide⟩; omega)⟩
  let codeImg : Fin M → Fin 4 := fun v =>
    ⟨(φ.bij.toFun (cfiVtx B v ⟨0, by decide⟩)).val % 4, Nat.mod_lt _ (by decide)⟩
  have hφ_vtx0 : ∀ v, φ.bij.toFun (cfiVtx B v ⟨0, by decide⟩) = cfiVtx B (σV v) (codeImg v) :=
    fun v => cfiVtx_decode B _ (hmap_vtx v ⟨0, by decide⟩)
  have hinc_map : ∀ v (t : Fin 3),
      ∃ t' : Fin 3, incEdgeIdx B hreg (σV v) (σE (incEdge3 B hreg v t)) = some t' ∧
        cfiBit f₁ (σV v) (codeImg v) t' = xor (cfiBit f₀ v ⟨0, by decide⟩ t) (x (incEdge3 B hreg v t)) := by
    intro v t
    have hadj : (cfiGraph B hreg f₀).adj (cfiVtx B v ⟨0, by decide⟩)
        (cfiEdge B (incEdge3 B hreg v t) (cfiBit f₀ v ⟨0, by decide⟩ t)) = true := by
      rw [cfiGraph_adj_vtx_edge]; dsimp only [cfiVtxEdgeAdj]
      rw [incEdgeIdx_incEdge3 B hreg v t]; dsimp only; exact decide_eq_true rfl
    rw [φ.map_adj, hφ_vtx0 v, hφ_edge, cfiGraph_adj_vtx_edge] at hadj
    dsimp only [cfiVtxEdgeAdj] at hadj
    cases hi : incEdgeIdx B hreg (σV v) (σE (incEdge3 B hreg v t)) with
    | none => rw [hi] at hadj; cases hadj
    | some t' =>
        rw [hi] at hadj
        exact ⟨t', rfl, of_decide_eq_true hadj⟩
  have hσV_inj : Function.Injective σV := by
    intro v₁ v₂ heq
    by_contra hne
    -- `v₁ ≠ v₂` share at most 1 edge in simple graph `B`, yet all 3 edges of `v₁` and `v₂` map into `inc(σV v₁)`.
    have hdisj_or_one : ∀ t₁ t₂ : Fin 3,
        incEdge3 B hreg v₁ t₁ = incEdge3 B hreg v₂ t₂ →
        (edgeEndpoints B (incEdge3 B hreg v₁ t₁) = (v₁, v₂) ∨
         edgeEndpoints B (incEdge3 B hreg v₁ t₁) = (v₂, v₁)) := by
      intro t₁ t₂ hte
      have hs1 := (incEdgeIdx_isSome_iff B hreg v₁ (incEdge3 B hreg v₁ t₁)).mp
        (by rw [incEdgeIdx_incEdge3]; rfl)
      have hs2 := (incEdgeIdx_isSome_iff B hreg v₂ (incEdge3 B hreg v₁ t₁)).mp
        (by rw [hte, incEdgeIdx_incEdge3]; rfl)
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
      · exact False.elim (hne (h1.symm.trans h2))
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h2 h1)
      · exact False.elim (hne (h1.symm.trans h2))
    -- Because `σE` is injective and maps all 3 edges of `v₁` and all 3 edges of `v₂` into the 3 edges of `σV v₁`,
    -- every edge of `v₁` must equal some edge of `v₂`, so `v₁` and `v₂` share all 3 distinct edges — impossible!
    have hall_hit : ∀ t₁ : Fin 3, ∃ t₂ : Fin 3, incEdge3 B hreg v₁ t₁ = incEdge3 B hreg v₂ t₂ := by
      intro t₁
      obtain ⟨s₁, hs₁, _⟩ := hinc_map v₁ t₁
      have h_im_in : ∀ t : Fin 3, ∃ s : Fin 3, σE (incEdge3 B hreg v₂ t) = incEdge3 B hreg (σV v₁) s := by
        intro t
        obtain ⟨s, hs, _⟩ := hinc_map v₂ t
        rw [← heq] at hs
        exact ⟨s, (incEdge3_of_incEdgeIdx B hreg hs).symm⟩
      let g : Fin 3 → Fin 3 := fun t => Classical.choose (h_im_in t)
      have hg_spec : ∀ t : Fin 3, σE (incEdge3 B hreg v₂ t) = incEdge3 B hreg (σV v₁) (g t) :=
        fun t => Classical.choose_spec (h_im_in t)
      have hg_inj : Function.Injective g := by
        intro a b hab
        have h1 := hg_spec a; rw [hab, ← hg_spec b] at h1
        have h2 := hσE_inj h1
        have hi1 := incEdgeIdx_incEdge3 B hreg v₂ a
        have hi2 := incEdgeIdx_incEdge3 B hreg v₂ b
        rw [h2] at hi1
        exact Option.some.inj (hi1.symm.trans hi2)
      have hg_surj : Function.Surjective g := (Finite.injective_iff_bijective.mp hg_inj).2
      obtain ⟨t₂, ht₂⟩ := hg_surj s₁
      have h1 : σE (incEdge3 B hreg v₁ t₁) = incEdge3 B hreg (σV v₁) s₁ :=
        (incEdge3_of_incEdgeIdx B hreg hs₁).symm
      have h2 := hg_spec t₂
      rw [ht₂] at h2
      exact ⟨t₂, hσE_inj (h1.trans h2.symm)⟩
    obtain ⟨t₂0, h0⟩ := hall_hit ⟨0, by decide⟩
    obtain ⟨t₂1, h1⟩ := hall_hit ⟨1, by decide⟩
    obtain ⟨t₂2, h2⟩ := hall_hit ⟨2, by decide⟩
    have h01_ne : incEdge3 B hreg v₁ ⟨0, by decide⟩ ≠ incEdge3 B hreg v₁ ⟨1, by decide⟩ := fun h => by
      have hi1 := incEdgeIdx_incEdge3 B hreg v₁ ⟨0, by decide⟩
      have hi2 := incEdgeIdx_incEdge3 B hreg v₁ ⟨1, by decide⟩
      rw [h] at hi1; cases Option.some.inj (hi1.symm.trans hi2)
    have h02_ne : incEdge3 B hreg v₁ ⟨0, by decide⟩ ≠ incEdge3 B hreg v₁ ⟨2, by decide⟩ := fun h => by
      have hi1 := incEdgeIdx_incEdge3 B hreg v₁ ⟨0, by decide⟩
      have hi2 := incEdgeIdx_incEdge3 B hreg v₁ ⟨2, by decide⟩
      rw [h] at hi1; cases Option.some.inj (hi1.symm.trans hi2)
    have h12_ne : incEdge3 B hreg v₁ ⟨1, by decide⟩ ≠ incEdge3 B hreg v₁ ⟨2, by decide⟩ := fun h => by
      have hi1 := incEdgeIdx_incEdge3 B hreg v₁ ⟨1, by decide⟩
      have hi2 := incEdgeIdx_incEdge3 B hreg v₁ ⟨2, by decide⟩
      rw [h] at hi1; cases Option.some.inj (hi1.symm.trans hi2)
    rcases hdisj_or_one _ _ h0 with e0a | e0b <;>
    rcases hdisj_or_one _ _ h1 with e1a | e1b <;>
    rcases hdisj_or_one _ _ h2 with e2a | e2b
    · exact h01_ne (edgeEndpoints_inj B (e0a.trans e1a.symm))
    · exact h01_ne (edgeEndpoints_inj B (e0a.trans e1a.symm))
    · exact h02_ne (edgeEndpoints_inj B (e0a.trans e2a.symm))
    · exact h12_ne (edgeEndpoints_inj B (e1b.trans e2b.symm))
    · exact h12_ne (edgeEndpoints_inj B (e1a.trans e2a.symm))
    · exact h02_ne (edgeEndpoints_inj B (e0b.trans e2b.symm))
    · exact h01_ne (edgeEndpoints_inj B (e0b.trans e1b.symm))
    · exact h01_ne (edgeEndpoints_inj B (e0b.trans e1b.symm))
  -- Step 4: Vertex parity equation `f₁ (σV v) = f₀ v ⊕ edgeBoundary B hreg x v`.
  have hv_par : ∀ v : Fin M, f₁ (σV v) = xor (f₀ v) (edgeBoundary B hreg x v) := by
    intro v
    let perm3 : Fin 3 → Fin 3 := fun t => Classical.choose (hinc_map v t)
    have hperm_spec : ∀ t : Fin 3,
        incEdgeIdx B hreg (σV v) (σE (incEdge3 B hreg v t)) = some (perm3 t) ∧
        cfiBit f₁ (σV v) (codeImg v) (perm3 t) =
          xor (cfiBit f₀ v ⟨0, by decide⟩ t) (x (incEdge3 B hreg v t)) :=
      fun t => Classical.choose_spec (hinc_map v t)
    have hperm_inj : Function.Injective perm3 := by
      intro t₁ t₂ heq
      have h1 := (hperm_spec t₁).1
      have h2 := (hperm_spec t₂).1
      rw [heq] at h1
      have he := (incEdge3_of_incEdgeIdx B hreg h1).symm.trans (incEdge3_of_incEdgeIdx B hreg h2)
      have he' := hσE_inj he
      have hi1 := incEdgeIdx_incEdge3 B hreg v t₁
      have hi2 := incEdgeIdx_incEdge3 B hreg v t₂
      rw [he'] at hi1
      exact Option.some.inj (hi1.symm.trans hi2)
    have hxor3 : ∀ (g : Fin 3 → Bool) (p : Fin 3 → Fin 3), Function.Injective p →
        xor (xor (g (p ⟨0, by decide⟩)) (g (p ⟨1, by decide⟩))) (g (p ⟨2, by decide⟩)) =
        xor (xor (g ⟨0, by decide⟩) (g ⟨1, by decide⟩)) (g ⟨2, by decide⟩) := by
      intro g p hp
      have h01 : p ⟨0, by decide⟩ ≠ p ⟨1, by decide⟩ := fun h => by cases hp h
      have h02 : p ⟨0, by decide⟩ ≠ p ⟨2, by decide⟩ := fun h => by cases hp h
      have h12 : p ⟨1, by decide⟩ ≠ p ⟨2, by decide⟩ := fun h => by cases hp h
      generalize hp0 : p ⟨0, by decide⟩ = a0 at h01 h02
      generalize hp1 : p ⟨1, by decide⟩ = a1 at h01 h12
      generalize hp2 : p ⟨2, by decide⟩ = a2 at h02 h12
      fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
        (try contradiction) <;>
        cases g ⟨0, by decide⟩ <;> cases g ⟨1, by decide⟩ <;> cases g ⟨2, by decide⟩ <;> rfl
    have hL := cfiBit_xor_eq f₁ (σV v) (codeImg v)
    rw [← hxor3 (cfiBit f₁ (σV v) (codeImg v)) perm3 hperm_inj] at hL
    rw [(hperm_spec ⟨0, by decide⟩).2, (hperm_spec ⟨1, by decide⟩).2, (hperm_spec ⟨2, by decide⟩).2] at hL
    have hR := cfiBit_xor_eq f₀ v ⟨0, by decide⟩
    rw [← hL, ← hR]
    dsimp only [edgeBoundary]
    cases cfiBit f₀ v ⟨0, by decide⟩ ⟨0, by decide⟩ <;>
    cases cfiBit f₀ v ⟨0, by decide⟩ ⟨1, by decide⟩ <;>
    cases cfiBit f₀ v ⟨0, by decide⟩ ⟨2, by decide⟩ <;>
    cases x (incEdge3 B hreg v ⟨0, by decide⟩) <;>
    cases x (incEdge3 B hreg v ⟨1, by decide⟩) <;>
    cases x (incEdge3 B hreg v ⟨2, by decide⟩) <;> rfl
  -- Step 5: Global XOR over `Fin M` yields `xorList f₁ = xorList f₀`, contradicting `hpar`.
  let σVbij : FinBij M := finBijOfInjective σV hσV_inj
  have hglobal : xorList (List.finRange M) f₁ = xorList (List.finRange M) f₀ := by
    rw [← xorList_perm_bij σVbij f₁]
    have hcongr : xorList (List.finRange M) (fun v => f₁ (σVbij.toFun v)) =
        xorList (List.finRange M) (fun v => xor (f₀ v) (edgeBoundary B hreg x v)) :=
      xorList_congr fun v _ => hv_par v
    rw [hcongr, xorList_xor, xorList_edgeBoundary_false B hreg x, Bool.xor_false]
  exact hpar hglobal.symm

/-! ## Section 4: Robber-Escape Bijective `k`-Pebble Strategy on CFI Graphs -/

/-- All-false charge vector on `Fin M`. -/
def allFalseCharge (M : Nat) : Fin M → Bool := fun _ => false

/-- Single-vertex odd charge vector `deltaCharge v₀`: `true` at `v₀`, `false` elsewhere. -/
def deltaCharge {M : Nat} (v₀ : Fin M) : Fin M → Bool := fun v => decide (v = v₀)

/-- `xorList (List.finRange M) (allFalseCharge M) = false`. -/
theorem xorList_allFalseCharge (M : Nat) :
    xorList (List.finRange M) (allFalseCharge M) = false := by
  have hz : ∀ l : List (Fin M), xorList l (fun _ => false) = false := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [xorList, ih]
  exact hz _

/-- `xorList (List.finRange M) (deltaCharge v₀) = true`. -/
theorem xorList_deltaCharge {M : Nat} (v₀ : Fin M) :
    xorList (List.finRange M) (deltaCharge v₀) = true := by
  have hgen : ∀ l : List (Fin M), l.Nodup → v₀ ∈ l → xorList l (deltaCharge v₀) = true := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons u rest ih =>
        intro hnd hmem
        obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        rw [xorList_cons]
        rcases List.mem_cons.mp hmem with rfl | hr
        · dsimp only [deltaCharge]
          simp only [decide_true]
          have hz : ∀ ls : List (Fin M), v₀ ∉ ls → xorList ls (deltaCharge v₀) = false := by
            intro ls
            induction ls with
            | nil => intro _; rfl
            | cons w ws ihw =>
                intro hnin
                have hne : w ≠ v₀ := fun h => hnin (h ▸ List.mem_cons_self)
                rw [xorList_cons]
                dsimp only [deltaCharge]
                simp only [decide_eq_false hne, Bool.false_xor]
                exact ihw (fun h => hnin (List.mem_cons_of_mem _ h))
          rw [hz rest hu_nin]; rfl
        · have hne : u ≠ v₀ := fun h => hu_nin (h ▸ hr)
          dsimp only [deltaCharge]
          simp only [decide_eq_false hne, Bool.false_xor]
          exact ih hrest_nd hr
  exact hgen (List.finRange M) (List.nodup_finRange M) (List.mem_finRange v₀)

/-- Robber-Escape structure on a 3-regular base graph `B : SimpleGraphSpec M` up to `k` pebbles:
for every forbidden set `S` of size `≤ 2 * k`, there is an escape predicate `InGiant S r`
satisfying `r ∉ S`, `InGiant ∅ v₀`, and nested reachability from `r₁ ∈ InGiant S₁` to some
`r₂ ∈ InGiant S₂` inside `B \ S₁` whenever `S₁ ⊆ S₂` and `S₂.card ≤ 2 * k`. -/
structure HasGiantEscape {M : Nat} (B : SimpleGraphSpec M) (v₀ : Fin M) (k : Nat) where
  InGiant : Finset (Fin M) → Fin M → Prop
  start_giant : InGiant ∅ v₀
  not_mem_forbidden : ∀ S r, InGiant S r → r ∉ S
  antitone : ∀ S₁ S₂ r, S₁ ⊆ S₂ → InGiant S₂ r → InGiant S₁ r
  escape : ∀ S₁ S₂ r₁, S₁ ⊆ S₂ → S₂.card ≤ 2 * k → InGiant S₁ r₁ →
    ∃ r₂ : Fin M, InGiant S₂ r₂ ∧ GraphReachIn B (fun w => decide (w ∉ S₁)) r₁ r₂

/-- Any avoiding reachability `GraphReachIn B (· ∉ S) r₁ r₂` yields an edge-indicator
`P : Fin (baseNumE B) → Bool` supported strictly on edges with both endpoints outside `S`
whose boundary satisfies `edgeBoundary B hreg P v = xor (decide (v = r₁)) (decide (v = r₂))`. -/
theorem path_edge_indicator {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (S : Finset (Fin M))
    {r₁ r₂ : Fin M} (hreach : GraphReachIn B (fun w => decide (w ∉ S)) r₁ r₂) :
    ∃ P : Fin (baseNumE B) → Bool,
      (∀ e : Fin (baseNumE B), P e = true →
        (edgeEndpoints B e).1 ∉ S ∧ (edgeEndpoints B e).2 ∉ S) ∧
      (∀ v : Fin M, edgeBoundary B hreg P v = xor (decide (v = r₁)) (decide (v = r₂))) := by
  induction hreach with
  | refl _ =>
      refine ⟨fun _ => false, (fun _ h => by cases h), fun v => ?_⟩
      dsimp only [edgeBoundary]; cases decide (v = _) <;> decide
  | @step u v w hu hadj hrest ih =>
      obtain ⟨P, hsupp, hbd⟩ := ih
      have hu_nin : u ∉ S := of_decide_eq_true hu
      have hv_nin : v ∉ S := by
        cases hrest with
        | refl hv => exact of_decide_eq_true hv
        | step hv _ _ => exact of_decide_eq_true hv
      let e₀ := edgeOfAdj B hadj
      let P' : Fin (baseNumE B) → Bool := fun e => xor (P e) (decide (e = e₀))
      refine ⟨P', ?_, ?_⟩
      · intro e he
        dsimp only [P'] at he
        by_cases he0 : e = e₀
        · subst he0
          have hep := edgeEndpoints_edgeOfAdj B hadj
          rw [hep]
          split_ifs
          · exact ⟨hu_nin, hv_nin⟩
          · exact ⟨hv_nin, hu_nin⟩
        · simp only [decide_eq_false he0, Bool.xor_false] at he
          exact hsupp e he
      · intro z
        have hbd_xor : edgeBoundary B hreg P' z =
            xor (edgeBoundary B hreg P z) (edgeBoundary B hreg (fun e => decide (e = e₀)) z) := by
          dsimp only [edgeBoundary, P']
          cases P (incEdge3 B hreg z ⟨0, by decide⟩) <;>
          cases P (incEdge3 B hreg z ⟨1, by decide⟩) <;>
          cases P (incEdge3 B hreg z ⟨2, by decide⟩) <;>
          cases decide (incEdge3 B hreg z ⟨0, by decide⟩ = e₀) <;>
          cases decide (incEdge3 B hreg z ⟨1, by decide⟩ = e₀) <;>
          cases decide (incEdge3 B hreg z ⟨2, by decide⟩ = e₀) <;> rfl
        have hbd_e0 : edgeBoundary B hreg (fun e => decide (e = e₀)) z =
            xor (decide (z = u)) (decide (z = v)) := by
          have huv_ne : u ≠ v := fun he => by rw [he, B.irrefl v] at hadj; cases hadj
          have hinc_iff : ∀ t : Fin 3, incEdge3 B hreg z t = e₀ ↔ incEdgeIdx B hreg z e₀ = some t :=
            fun t => ⟨fun h => by rw [← h, incEdgeIdx_incEdge3], incEdge3_of_incEdgeIdx B hreg⟩
          have hep := edgeEndpoints_edgeOfAdj B hadj
          cases hi : incEdgeIdx B hreg z e₀ with
          | none =>
              have h0 : incEdge3 B hreg z ⟨0, by decide⟩ ≠ e₀ := fun h => by
                have := (hinc_iff _).mp h; rw [hi] at this; cases this
              have h1 : incEdge3 B hreg z ⟨1, by decide⟩ ≠ e₀ := fun h => by
                have := (hinc_iff _).mp h; rw [hi] at this; cases this
              have h2 : incEdge3 B hreg z ⟨2, by decide⟩ ≠ e₀ := fun h => by
                have := (hinc_iff _).mp h; rw [hi] at this; cases this
              have hns : (incEdgeIdx B hreg z e₀).isSome = false := by rw [hi]; rfl
              have hnuv : ¬ ((edgeEndpoints B e₀).1 = z ∨ (edgeEndpoints B e₀).2 = z) := fun h => by
                have := (incEdgeIdx_isSome_iff B hreg z e₀).mpr h; rw [hns] at this; cases this
              rw [hep] at hnuv
              have hzu : z ≠ u := fun h => hnuv (by subst h; split_ifs <;> simp)
              have hzv : z ≠ v := fun h => hnuv (by subst h; split_ifs <;> simp)
              dsimp only [edgeBoundary]
              rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false h2,
                decide_eq_false hzu, decide_eq_false hzv]; rfl
          | some t₀ =>
              have hvs : (incEdgeIdx B hreg z e₀).isSome = true := by rw [hi]; rfl
              have huv_mem := (incEdgeIdx_isSome_iff B hreg z e₀).mp hvs
              rw [hep] at huv_mem
              have hzor : z = u ∨ z = v := by
                by_cases hlt : u.val < v.val
                · simp only [hlt, ↓reduceIte] at huv_mem
                  rcases huv_mem with h | h
                  · exact Or.inl h.symm
                  · exact Or.inr h.symm
                · simp only [hlt, ↓reduceIte] at huv_mem
                  rcases huv_mem with h | h
                  · exact Or.inr h.symm
                  · exact Or.inl h.symm
              have h0 : decide (incEdge3 B hreg z ⟨0, by decide⟩ = e₀) = decide (t₀ = ⟨0, by decide⟩) :=
                decide_eq_decide.mpr (by rw [hinc_iff, hi]; simp [eq_comm])
              have h1 : decide (incEdge3 B hreg z ⟨1, by decide⟩ = e₀) = decide (t₀ = ⟨1, by decide⟩) :=
                decide_eq_decide.mpr (by rw [hinc_iff, hi]; simp [eq_comm])
              have h2 : decide (incEdge3 B hreg z ⟨2, by decide⟩ = e₀) = decide (t₀ = ⟨2, by decide⟩) :=
                decide_eq_decide.mpr (by rw [hinc_iff, hi]; simp [eq_comm])
              dsimp only [edgeBoundary]
              rw [h0, h1, h2]
              have hlhs : xor (xor (decide (t₀ = ⟨0, by decide⟩)) (decide (t₀ = ⟨1, by decide⟩)))
                  (decide (t₀ = ⟨2, by decide⟩)) = true := by fin_cases t₀ <;> decide
              rw [hlhs]
              rcases hzor with rfl | rfl
              · simp [huv_ne]
              · simp [Ne.symm huv_ne]
        rw [hbd_xor, hbd z, hbd_e0]
        cases decide (z = u) <;> cases decide (z = v) <;> cases decide (z = w) <;> rfl

/-- Local vertex-gadget flip bijection on `Fin 4` induced by edge-indicator `F` at `v` (flips bits
`0` and `1` by `F (incEdge3 v 0)` and `F (incEdge3 v 1)`). -/
def flipCode {M : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (F : Fin (baseNumE B) → Bool) (v : Fin M) (code : Fin 4) : Fin 4 :=
  cfiCodeOfBits
    (xor (cfiBit (allFalseCharge M) v code ⟨0, by decide⟩) (F (incEdge3 B hreg v ⟨0, by decide⟩)))
    (xor (cfiBit (allFalseCharge M) v code ⟨1, by decide⟩) (F (incEdge3 B hreg v ⟨1, by decide⟩)))

/-- `flipCode` is an involution on `Fin 4`. -/
theorem flipCode_invol {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (F : Fin (baseNumE B) → Bool)
    (v : Fin M) (code : Fin 4) :
    flipCode B hreg F v (flipCode B hreg F v code) = code := by
  have hb0 : ∀ c : Fin 4, cfiBit (allFalseCharge M) v c ⟨0, by decide⟩ = decide (c.val % 2 = 1) :=
    fun _ => rfl
  have hb1 : ∀ c : Fin 4, cfiBit (allFalseCharge M) v c ⟨1, by decide⟩ = decide (c.val / 2 = 1) :=
    fun _ => rfl
  dsimp only [flipCode]
  rw [hb0, hb1, hb0, hb1]
  generalize ha : F (incEdge3 B hreg v ⟨0, by decide⟩) = a
  generalize hb : F (incEdge3 B hreg v ⟨1, by decide⟩) = b
  cases a <;> cases b <;> fin_cases code <;> decide

/-- When `edgeBoundary B hreg F v = deltaCharge v₀ v`, `flipCode` flips all 3 bits of `cfiBit`. -/
theorem cfiBit_flipCode {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (v₀ : Fin M)
    (F : Fin (baseNumE B) → Bool) (v : Fin M)
    (hbd : edgeBoundary B hreg F v = deltaCharge v₀ v) (code : Fin 4) (t : Fin 3) :
    cfiBit (deltaCharge v₀) v (flipCode B hreg F v code) t =
      xor (cfiBit (allFalseCharge M) v code t) (F (incEdge3 B hreg v t)) := by
  have hpar : xor
      (xor (xor (cfiBit (allFalseCharge M) v code ⟨0, by decide⟩) (F (incEdge3 B hreg v ⟨0, by decide⟩)))
           (xor (cfiBit (allFalseCharge M) v code ⟨1, by decide⟩) (F (incEdge3 B hreg v ⟨1, by decide⟩))))
      (xor (cfiBit (allFalseCharge M) v code ⟨2, by decide⟩) (F (incEdge3 B hreg v ⟨2, by decide⟩))) =
      deltaCharge v₀ v := by
    have hc := cfiBit_xor_eq (allFalseCharge M) v code
    dsimp only [allFalseCharge] at hc
    rw [← hbd]
    dsimp only [edgeBoundary]
    generalize hb0 : cfiBit (allFalseCharge M) v code ⟨0, by decide⟩ = b0 at hc ⊢
    generalize hb1 : cfiBit (allFalseCharge M) v code ⟨1, by decide⟩ = b1 at hc ⊢
    generalize hb2 : cfiBit (allFalseCharge M) v code ⟨2, by decide⟩ = b2 at hc ⊢
    generalize hf0 : F (incEdge3 B hreg v ⟨0, by decide⟩) = f0
    generalize hf1 : F (incEdge3 B hreg v ⟨1, by decide⟩) = f1
    generalize hf2 : F (incEdge3 B hreg v ⟨2, by decide⟩) = f2
    cases b0 <;> cases b1 <;> cases b2 <;> cases f0 <;> cases f1 <;> cases f2 <;>
      first | rfl | cases hc
  have h3 := cfiBit_cfiCodeOfBits (deltaCharge v₀) v _ _ _ hpar
  fin_cases t
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2

/-- Global vertex-and-edge flip map `edgeFlipFun B hreg F` on `Fin (cfiNumV B)`. -/
def edgeFlipFun {M : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (F : Fin (baseNumE B) → Bool) (x : Fin (cfiNumV B)) : Fin (cfiNumV B) :=
  if hx : x.val < 4 * M then
    let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
    let c : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
    cfiVtx B v (flipCode B hreg F v c)
  else
    let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
      have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
    let b : Bool := decide ((x.val - 4 * M) % 2 = 1)
    cfiEdge B e (xor b (F e))

/-- `edgeFlipFun` on `cfiVtx B v c`. -/
@[simp] theorem edgeFlipFun_vtx {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (F : Fin (baseNumE B) → Bool)
    (v : Fin M) (c : Fin 4) :
    edgeFlipFun B hreg F (cfiVtx B v c) = cfiVtx B v (flipCode B hreg F v c) := by
  apply Fin.ext
  dsimp only [edgeFlipFun, cfiVtx]
  have h : 4 * v.val + c.val < 4 * M := by omega
  simp only [h, ↓reduceDIte]
  have hv : (⟨(4 * v.val + c.val) / 4,
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) = v :=
    Fin.ext (by dsimp only; omega)
  have hc : (⟨(4 * v.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c :=
    Fin.ext (by dsimp only; omega)
  have hdiv : (4 * v.val + c.val) / 4 = v.val := by omega
  rw [hv, hc, hdiv]

/-- `edgeFlipFun` on `cfiEdge B e b`. -/
@[simp] theorem edgeFlipFun_edge {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (F : Fin (baseNumE B) → Bool)
    (e : Fin (baseNumE B)) (b : Bool) :
    edgeFlipFun B hreg F (cfiEdge B e b) = cfiEdge B e (xor b (F e)) := by
  apply Fin.ext
  dsimp only [edgeFlipFun, cfiEdge]
  have h : ¬ (4 * M + 2 * e.val + (if b then 1 else 0) < 4 * M) := by omega
  simp only [h, ↓reduceDIte]
  have hm : (4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) % 2 = if b then 1 else 0 := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hdiv : (4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) / 2 = e.val := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  simp only [hdiv, Fin.eta, hm]
  cases b <;> rfl

/-- `edgeFlipFun` is an involution on `Fin (cfiNumV B)`. -/
theorem edgeFlipFun_invol {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (F : Fin (baseNumE B) → Bool)
    (x : Fin (cfiNumV B)) :
    edgeFlipFun B hreg F (edgeFlipFun B hreg F x) = x := by
  by_cases hx : x.val < 4 * M
  · rw [cfiVtx_decode B x hx, edgeFlipFun_vtx, edgeFlipFun_vtx, flipCode_invol]
  · rw [cfiEdge_decode B x hx, edgeFlipFun_edge, edgeFlipFun_edge]
    congr 1; cases decide ((x.val - 4 * M) % 2 = 1) <;> cases F _ <;> decide

/-- Base-vertex projection set of a CFI vertex `x : Fin (cfiNumV B)` (`≤ 2` base vertices):
`{v}` for `cfiVtx B v c` and `{ep.1, ep.2}` for `cfiEdge B e b`. -/
def cfiProj {M : Nat} (B : SimpleGraphSpec M) (x : Fin (cfiNumV B)) : Finset (Fin M) :=
  if hx : x.val < 4 * M then
    {⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩}
  else
    let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
      have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
    {(edgeEndpoints B e).1, (edgeEndpoints B e).2}

/-- `(cfiProj B x).card ≤ 2` for every CFI vertex `x`. -/
theorem cfiProj_card_le_two {M : Nat} (B : SimpleGraphSpec M) (x : Fin (cfiNumV B)) :
    (cfiProj B x).card ≤ 2 := by
  dsimp only [cfiProj]
  split_ifs
  · simp
  · exact Finset.card_le_two

/-- `cfiProj B (cfiVtx B v c) = {v}`. -/
@[simp] theorem cfiProj_vtx {M : Nat} (B : SimpleGraphSpec M) (v : Fin M) (c : Fin 4) :
    cfiProj B (cfiVtx B v c) = {v} := by
  dsimp only [cfiProj, cfiVtx]
  have h : 4 * v.val + c.val < 4 * M := by omega
  simp only [h, ↓reduceDIte]
  congr 1; exact Fin.ext (by dsimp only; omega)

/-- `cfiProj B (cfiEdge B e b) = {(edgeEndpoints B e).1, (edgeEndpoints B e).2}`. -/
@[simp] theorem cfiProj_edge {M : Nat} (B : SimpleGraphSpec M) (e : Fin (baseNumE B)) (b : Bool) :
    cfiProj B (cfiEdge B e b) = {(edgeEndpoints B e).1, (edgeEndpoints B e).2} := by
  dsimp only [cfiProj, cfiEdge]
  have h : ¬ (4 * M + 2 * e.val + (if b then 1 else 0) < 4 * M) := by omega
  simp only [h, ↓reduceDIte]
  have he : (⟨(4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) / 2, by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩ : Fin (baseNumE B)) = e :=
    Fin.ext (by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  rw [he]

/-- Base vertices occupied by a pebble configuration `cfg` on `cfiGraph B`. -/
def cfiOcc {M k : Nat} (B : SimpleGraphSpec M) (cfg : PebbleConfig (cfiNumV B) k) :
    Finset (Fin M) :=
  Finset.univ.biUnion fun i : Fin k =>
    match cfg i with
    | none => ∅
    | some p => cfiProj B p.1

/-- `(cfiOcc B cfg).card ≤ 2 * k`. -/
theorem cfiOcc_card_le {M k : Nat} (B : SimpleGraphSpec M) (cfg : PebbleConfig (cfiNumV B) k) :
    (cfiOcc B cfg).card ≤ 2 * k := by
  dsimp only [cfiOcc]
  have h1 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
    (t := fun i => match cfg i with | none => ∅ | some p => cfiProj B p.1)
  have h2 : (∑ i : Fin k, (match cfg i with | none => ∅ | some p => cfiProj B p.1).card) ≤
      ∑ _i : Fin k, 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    cases cfg i with
    | none => simp
    | some p => exact cfiProj_card_le_two B p.1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have : k * 2 = 2 * k := Nat.mul_comm k 2
  omega

/-- `edgeFlipFun B hreg F` preserves ALL adjacencies between vertices `x, y` whose projections
avoid the robber vertex `r` whenever `∂F = delta v₀ ⊕ delta r`. -/
theorem edgeFlipFun_preserves_adj {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (v₀ r : Fin M)
    (F : Fin (baseNumE B) → Bool)
    (hbd : ∀ v : Fin M, edgeBoundary B hreg F v = xor (deltaCharge v₀ v) (deltaCharge r v))
    {x y : Fin (cfiNumV B)} (hx : r ∉ cfiProj B x) (hy : r ∉ cfiProj B y) :
    (cfiGraph B hreg (allFalseCharge M)).adj x y =
      (cfiGraph B hreg (deltaCharge v₀)).adj (edgeFlipFun B hreg F x) (edgeFlipFun B hreg F y) := by
  have hve : ∀ (v : Fin M) (c : Fin 4) (e : Fin (baseNumE B)) (b : Bool), v ≠ r →
      (cfiGraph B hreg (allFalseCharge M)).adj (cfiVtx B v c) (cfiEdge B e b) =
      (cfiGraph B hreg (deltaCharge v₀)).adj
        (edgeFlipFun B hreg F (cfiVtx B v c)) (edgeFlipFun B hreg F (cfiEdge B e b)) := by
    intro v c e b hvr
    rw [edgeFlipFun_vtx, edgeFlipFun_edge, cfiGraph_adj_vtx_edge, cfiGraph_adj_vtx_edge]
    dsimp only [cfiVtxEdgeAdj]
    cases hi : incEdgeIdx B hreg v e with
    | none => rfl
    | some t =>
        dsimp only
        have hbd_v : edgeBoundary B hreg F v = deltaCharge v₀ v := by
          have := hbd v
          dsimp only [deltaCharge] at this ⊢
          simpa only [decide_eq_false hvr, Bool.xor_false] using this
        rw [cfiBit_flipCode B hreg v₀ F v hbd_v c t, incEdge3_of_incEdgeIdx B hreg hi]
        cases cfiBit (allFalseCharge M) v c t <;> cases b <;> cases F e <;> decide
  by_cases hxl : x.val < 4 * M <;> by_cases hyl : y.val < 4 * M
  · rw [cfiVtx_decode B x hxl, cfiVtx_decode B y hyl, edgeFlipFun_vtx, edgeFlipFun_vtx,
      cfiGraph_adj_vtx_vtx, cfiGraph_adj_vtx_vtx]
  · rw [cfiVtx_decode B x hxl] at hx ⊢
    rw [cfiEdge_decode B y hyl]
    have hvr : (⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) ≠ r := by
      rw [cfiProj_vtx] at hx; exact fun h => hx (Finset.mem_singleton.mpr h.symm)
    exact hve _ _ _ _ hvr
  · rw [cfiVtx_decode B y hyl] at hy ⊢
    rw [cfiEdge_decode B x hxl]
    have hvr : (⟨y.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) ≠ r := by
      rw [cfiProj_vtx] at hy; exact fun h => hy (Finset.mem_singleton.mpr h.symm)
    rw [(cfiGraph B hreg (allFalseCharge M)).symm, (cfiGraph B hreg (deltaCharge v₀)).symm]
    exact hve _ _ _ _ hvr
  · rw [cfiEdge_decode B x hxl, cfiEdge_decode B y hyl, edgeFlipFun_edge, edgeFlipFun_edge,
      cfiGraph_adj_edge_edge, cfiGraph_adj_edge_edge]
    by_cases he : (⟨(x.val - 4 * M) / 2, by have := x.isLt; dsimp only [cfiNumV] at this; omega⟩ :
        Fin (baseNumE B)) = ⟨(y.val - 4 * M) / 2, by have := y.isLt; dsimp only [cfiNumV] at this; omega⟩
    · rw [he]
      simp only [decide_true, Bool.true_and]
      cases decide ((x.val - 4 * M) % 2 = 1) <;> cases decide ((y.val - 4 * M) % 2 = 1) <;>
        cases F _ <;> decide
    · simp [he]

/-- **Robber-Escape Bijective `k`-Pebble Strategy on CFI Graphs
(`cfiGraph_bijPebble_win_of_giantEscape`):**
Whenever `B : SimpleGraphSpec M` is 3-regular and satisfies `HasGiantEscape B v₀ k`, Duplicator
wins Hella's Bijective `k`-Pebble Game on `(cfiGraph B hreg (allFalseCharge M),
cfiGraph B hreg (deltaCharge v₀))`. -/
theorem cfiGraph_bijPebble_win_of_giantEscape {M k : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (v₀ : Fin M)
    (hes : HasGiantEscape B v₀ k) :
    DuplicatorWinsBijPebble (cfiGraph B hreg (allFalseCharge M))
      (cfiGraph B hreg (deltaCharge v₀)) k := by
  refine ⟨{
    Win := fun cfg =>
      ∃ (r : Fin M) (F : Fin (baseNumE B) → Bool),
        hes.InGiant (cfiOcc B cfg) r ∧
        (∀ v : Fin M, edgeBoundary B hreg F v = xor (deltaCharge v₀ v) (deltaCharge r v)) ∧
        (∀ j : Fin k, ∀ x y : Fin (cfiNumV B), cfg j = some (x, y) → y = edgeFlipFun B hreg F x)
    start_win := by
      refine ⟨v₀, fun _ => false, ?_, ?_, fun _ _ _ h => by cases h⟩
      · have hemp : cfiOcc B (emptyConfig (cfiNumV B) k) = ∅ := by
          ext v; simp [cfiOcc, emptyConfig]
        rw [hemp]; exact hes.start_giant
      · intro v
        dsimp only [edgeBoundary, deltaCharge]
        cases decide (v = v₀) <;> decide
    win_partialIso := fun cfg ⟨r, F, hr_g, hbd, hmap⟩ => by
      rw [isPartialIso_eq_true_iff]
      intro i j u₁ v₁ u₂ v₂ hi hj
      have hv1 := hmap i u₁ v₁ hi
      have hv2 := hmap j u₂ v₂ hj
      subst hv1; subst hv2
      have hr_nin : r ∉ cfiOcc B cfg := hes.not_mem_forbidden _ _ hr_g
      have hr1 : r ∉ cfiProj B u₁ := fun hm =>
        hr_nin (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hi]; exact hm⟩)
      have hr2 : r ∉ cfiProj B u₂ := fun hm =>
        hr_nin (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by rw [hj]; exact hm⟩)
      refine ⟨⟨fun h => congrArg (edgeFlipFun B hreg F) h, fun h => ?_⟩,
        edgeFlipFun_preserves_adj B hreg v₀ r F hbd hr1 hr2⟩
      have := congrArg (edgeFlipFun B hreg F) h
      rwa [edgeFlipFun_invol, edgeFlipFun_invol] at this
    win_step := fun cfg ⟨r, F, hr_g, hbd, hmap⟩ i => by
      let cfg' := setPebble cfg i none
      let S' := cfiOcc B cfg'
      have hS'_sub : S' ⊆ cfiOcc B cfg := by
        intro v hv
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
        dsimp only [cfg', setPebble] at hj
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte] at hj; exact False.elim (Finset.notMem_empty _ hj)
        · simp only [hji, ↓reduceIte] at hj
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
      have hS'_card : S'.card ≤ 2 * (k - 1) := by
        have hsub : S' ⊆ (Finset.univ.erase i).biUnion fun j : Fin k =>
            match cfg j with | none => ∅ | some p => cfiProj B p.1 := by
          intro v hv
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
          dsimp only [cfg', setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte] at hj; exact False.elim (Finset.notMem_empty _ hj)
          · simp only [hji, ↓reduceIte] at hj
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_biUnion_le (s := Finset.univ.erase i)
          (t := fun j : Fin k => match cfg j with | none => ∅ | some p => cfiProj B p.1)
        have h3 : (∑ j ∈ Finset.univ.erase i,
            (match cfg j with | none => ∅ | some p => cfiProj B p.1).card) ≤
            ∑ _j ∈ Finset.univ.erase i, 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          cases cfg j with
          | none => simp
          | some p => exact cfiProj_card_le_two B p.1
        simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at h3
        have : (k - 1) * 2 = 2 * (k - 1) := Nat.mul_comm _ _
        omega
      have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      have hr_S' : hes.InGiant S' r := hes.antitone S' (cfiOcc B cfg) r hS'_sub hr_g
      have hflip_agree : ∀ (P : Fin (baseNumE B) → Bool) (x : Fin (cfiNumV B)),
          (∀ e, P e = true → (edgeEndpoints B e).1 ∉ S' ∧ (edgeEndpoints B e).2 ∉ S') →
          cfiProj B x ⊆ S' →
          edgeFlipFun B hreg (fun e => xor (F e) (P e)) x = edgeFlipFun B hreg F x := by
        intro P x hPsupp hxS
        by_cases hxl : x.val < 4 * M
        · let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
          let c : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
          have hxd : x = cfiVtx B v c := cfiVtx_decode B x hxl
          rw [hxd] at hxS ⊢
          rw [edgeFlipFun_vtx, edgeFlipFun_vtx]
          rw [cfiProj_vtx] at hxS
          have hvS : v ∈ S' := hxS (Finset.mem_singleton_self _)
          have hP_false : ∀ t : Fin 3, P (incEdge3 B hreg v t) = false := by
            intro t
            cases hp : P (incEdge3 B hreg v t) with
            | false => rfl
            | true =>
                obtain ⟨h1, h2⟩ := hPsupp _ hp
                have his := (incEdgeIdx_isSome_iff B hreg v (incEdge3 B hreg v t)).mp
                  (by rw [incEdgeIdx_incEdge3]; rfl)
                rcases his with h1' | h2'
                · exact False.elim (h1 (h1'.symm ▸ hvS))
                · exact False.elim (h2 (h2'.symm ▸ hvS))
          dsimp only [flipCode]
          rw [hP_false ⟨0, by decide⟩, hP_false ⟨1, by decide⟩, Bool.xor_false, Bool.xor_false]
        · let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
            have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
          let b : Bool := decide ((x.val - 4 * M) % 2 = 1)
          have hxd : x = cfiEdge B e b := cfiEdge_decode B x hxl
          rw [hxd] at hxS ⊢
          rw [edgeFlipFun_edge, edgeFlipFun_edge]
          rw [cfiProj_edge] at hxS
          have h1S : (edgeEndpoints B e).1 ∈ S' := hxS (Finset.mem_insert_self _ _)
          have hP_false : P e = false := by
            cases hp : P e with
            | false => rfl
            | true => exact False.elim ((hPsupp _ hp).1 h1S)
          rw [hP_false, Bool.xor_false]
      have hbd_xor : ∀ (P : Fin (baseNumE B) → Bool) (r' : Fin M),
          (∀ v : Fin M, edgeBoundary B hreg P v = xor (decide (v = r)) (decide (v = r'))) →
          ∀ v : Fin M, edgeBoundary B hreg (fun e => xor (F e) (P e)) v =
            xor (deltaCharge v₀ v) (deltaCharge r' v) := by
        intro P r' hPbd v
        have hsplit : edgeBoundary B hreg (fun e => xor (F e) (P e)) v =
            xor (edgeBoundary B hreg F v) (edgeBoundary B hreg P v) := by
          dsimp only [edgeBoundary]
          cases F (incEdge3 B hreg v ⟨0, by decide⟩) <;>
          cases F (incEdge3 B hreg v ⟨1, by decide⟩) <;>
          cases F (incEdge3 B hreg v ⟨2, by decide⟩) <;>
          cases P (incEdge3 B hreg v ⟨0, by decide⟩) <;>
          cases P (incEdge3 B hreg v ⟨1, by decide⟩) <;>
          cases P (incEdge3 B hreg v ⟨2, by decide⟩) <;> rfl
        rw [hsplit, hbd v, hPbd v]
        dsimp only [deltaCharge]
        cases decide (v = v₀) <;> cases decide (v = r) <;> cases decide (v = r') <;> rfl
      have hv_ex : ∀ v : Fin M, ∃ r' : Fin M, ∃ P : Fin (baseNumE B) → Bool,
          hes.InGiant (S' ∪ {v}) r' ∧
          (∀ e, P e = true → (edgeEndpoints B e).1 ∉ S' ∧ (edgeEndpoints B e).2 ∉ S') ∧
          (∀ w, edgeBoundary B hreg P w = xor (decide (w = r)) (decide (w = r'))) := by
        intro v
        have hcard : (S' ∪ {v}).card ≤ 2 * k := by
          have := Finset.card_union_le S' {v}; simp only [Finset.card_singleton] at this; omega
        obtain ⟨r', hr', hreach⟩ := hes.escape S' (S' ∪ {v}) r Finset.subset_union_left hcard hr_S'
        obtain ⟨P, hPs, hPbd⟩ := path_edge_indicator B hreg S' hreach
        exact ⟨r', P, hr', hPs, hPbd⟩
      have he_ex : ∀ e : Fin (baseNumE B), ∃ r' : Fin M, ∃ P : Fin (baseNumE B) → Bool,
          hes.InGiant (S' ∪ {(edgeEndpoints B e).1, (edgeEndpoints B e).2}) r' ∧
          (∀ e', P e' = true → (edgeEndpoints B e').1 ∉ S' ∧ (edgeEndpoints B e').2 ∉ S') ∧
          (∀ w, edgeBoundary B hreg P w = xor (decide (w = r)) (decide (w = r'))) := by
        intro e
        have hcard : (S' ∪ {(edgeEndpoints B e).1, (edgeEndpoints B e).2}).card ≤ 2 * k := by
          have h1 := Finset.card_union_le S' {(edgeEndpoints B e).1, (edgeEndpoints B e).2}
          have h2 : ({(edgeEndpoints B e).1, (edgeEndpoints B e).2} : Finset (Fin M)).card ≤ 2 :=
            Finset.card_le_two
          omega
        obtain ⟨r', hr', hreach⟩ := hes.escape S' _ r Finset.subset_union_left hcard hr_S'
        obtain ⟨P, hPs, hPbd⟩ := path_edge_indicator B hreg S' hreach
        exact ⟨r', P, hr', hPs, hPbd⟩
      let rV : Fin M → Fin M := fun v => Classical.choose (hv_ex v)
      let pV : Fin M → (Fin (baseNumE B) → Bool) := fun v => Classical.choose (Classical.choose_spec (hv_ex v))
      have hpV_spec : ∀ v, hes.InGiant (S' ∪ {v}) (rV v) ∧
          (∀ e, pV v e = true → (edgeEndpoints B e).1 ∉ S' ∧ (edgeEndpoints B e).2 ∉ S') ∧
          (∀ w, edgeBoundary B hreg (pV v) w = xor (decide (w = r)) (decide (w = rV v))) :=
        fun v => Classical.choose_spec (Classical.choose_spec (hv_ex v))
      let rE : Fin (baseNumE B) → Fin M := fun e => Classical.choose (he_ex e)
      let pE : Fin (baseNumE B) → (Fin (baseNumE B) → Bool) :=
        fun e => Classical.choose (Classical.choose_spec (he_ex e))
      have hpE_spec : ∀ e, hes.InGiant (S' ∪ {(edgeEndpoints B e).1, (edgeEndpoints B e).2}) (rE e) ∧
          (∀ e', pE e e' = true → (edgeEndpoints B e').1 ∉ S' ∧ (edgeEndpoints B e').2 ∉ S') ∧
          (∀ w, edgeBoundary B hreg (pE e) w = xor (decide (w = r)) (decide (w = rE e))) :=
        fun e => Classical.choose_spec (Classical.choose_spec (he_ex e))
      let fFun : Fin (cfiNumV B) → Fin (cfiNumV B) := fun x =>
        if hx : x.val < 4 * M then
          let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
          let c : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
          cfiVtx B v (flipCode B hreg (fun e => xor (F e) (pV v e)) v c)
        else
          let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
            have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
          let b : Bool := decide ((x.val - 4 * M) % 2 = 1)
          cfiEdge B e (xor b (xor (F e) (pE e e)))
      have hfFun_vtx : ∀ v c, fFun (cfiVtx B v c) =
          edgeFlipFun B hreg (fun e => xor (F e) (pV v e)) (cfiVtx B v c) := by
        intro v c
        rw [edgeFlipFun_vtx]
        apply Fin.ext
        dsimp only [fFun, cfiVtx]
        have h : 4 * v.val + c.val < 4 * M := by omega
        simp only [h, ↓reduceDIte]
        have hv : (⟨(4 * v.val + c.val) / 4,
            (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) = v :=
          Fin.ext (by dsimp only; omega)
        have hc : (⟨(4 * v.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c :=
          Fin.ext (by dsimp only; omega)
        have hdiv : (4 * v.val + c.val) / 4 = v.val := by omega
        rw [hv, hc, hdiv]
      have hfFun_edge : ∀ e b, fFun (cfiEdge B e b) =
          edgeFlipFun B hreg (fun e' => xor (F e') (pE e e')) (cfiEdge B e b) := by
        intro e b
        rw [edgeFlipFun_edge]
        apply Fin.ext
        dsimp only [fFun, cfiEdge]
        have h : ¬ (4 * M + 2 * e.val + (if b then 1 else 0) < 4 * M) := by omega
        simp only [h, ↓reduceDIte]
        have hm : (4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) % 2 = if b then 1 else 0 := by
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hdiv : (4 * M + 2 * e.val + (if b then 1 else 0) - 4 * M) / 2 = e.val := by
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        simp only [hdiv, Fin.eta, hm]
        cases b <;> rfl
      have hfFun_invol : ∀ x : Fin (cfiNumV B), fFun (fFun x) = x := by
        intro x
        by_cases hx : x.val < 4 * M
        · rw [cfiVtx_decode B x hx, hfFun_vtx, edgeFlipFun_vtx, hfFun_vtx, edgeFlipFun_vtx,
            flipCode_invol]
        · rw [cfiEdge_decode B x hx, hfFun_edge, edgeFlipFun_edge, hfFun_edge, edgeFlipFun_edge]
          congr 1; cases decide ((x.val - 4 * M) % 2 = 1) <;> cases xor (F _) (pE _ _) <;> decide
      let fBij : FinBij (cfiNumV B) := ⟨fFun, fFun, hfFun_invol, hfFun_invol⟩
      refine ⟨fBij, fun x => ?_⟩
      have hocc_eq : cfiOcc B (setPebble cfg i (some (x, fBij.toFun x))) = S' ∪ cfiProj B x := by
        ext w
        simp only [cfiOcc, S', cfg', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          dsimp only [setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte] at hj; exact Or.inr hj
          · simp only [hji, ↓reduceIte] at hj
            exact Or.inl ⟨j, by dsimp only [setPebble]; simp only [hji, ↓reduceIte]; exact hj⟩
        · rintro (⟨j, hj⟩ | hx_w)
          · dsimp only [setPebble] at hj
            by_cases hji : j = i
            · simp only [hji, ↓reduceIte] at hj; exact False.elim (Finset.notMem_empty _ hj)
            · simp only [hji, ↓reduceIte] at hj
              exact ⟨j, by dsimp only [setPebble]; simp only [hji, ↓reduceIte]; exact hj⟩
          · exact ⟨i, by dsimp only [setPebble]; simp only [↓reduceIte]; exact hx_w⟩
      by_cases hx : x.val < 4 * M
      · let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
        let c : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
        have hxd : x = cfiVtx B v c := cfiVtx_decode B x hx
        refine ⟨rV v, fun e => xor (F e) (pV v e), ?_, hbd_xor (pV v) (rV v) (hpV_spec v).2.2, ?_⟩
        · rw [hocc_eq, hxd, cfiProj_vtx]; exact (hpV_spec v).1
        · intro j u' y' hj
          dsimp only [setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            dsimp only [fBij]
            rw [hxd, hfFun_vtx]
          · simp only [hji, ↓reduceIte] at hj
            have hproj_sub : cfiProj B u' ⊆ S' := fun w hw =>
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by
                dsimp only [cfg', setPebble]; simp only [hji, ↓reduceIte, hj]; exact hw⟩
            rw [hflip_agree (pV v) u' (hpV_spec v).2.1 hproj_sub]
            exact hmap j u' y' hj
      · let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
          have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
        let b : Bool := decide ((x.val - 4 * M) % 2 = 1)
        have hxd : x = cfiEdge B e b := cfiEdge_decode B x hx
        refine ⟨rE e, fun e' => xor (F e') (pE e e'), ?_, hbd_xor (pE e) (rE e) (hpE_spec e).2.2, ?_⟩
        · rw [hocc_eq, hxd, cfiProj_edge]; exact (hpE_spec e).1
        · intro j u' y' hj
          dsimp only [setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            dsimp only [fBij]
            rw [hxd, hfFun_edge]
          · simp only [hji, ↓reduceIte] at hj
            have hproj_sub : cfiProj B u' ⊆ S' := fun w hw =>
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by
                dsimp only [cfg', setPebble]; simp only [hji, ↓reduceIte, hj]; exact hw⟩
            rw [hflip_agree (pE e) u' (hpE_spec e).2.1 hproj_sub]
            exact hmap j u' y' hj
  }⟩

/-! ## Section 5: Explicit Unconditional `Ω(N)` Sherali–Adams, `C^{Ω(N)}`, & `Ω(N)-WL` Lower Bounds -/

/-- Explicit base 3-regular expander graph `explicitCubicExpander n` obtained by 3-regularizing
`explicitMGTGraph n`. -/
def explicitCubicExpander (n : Nat) : SimpleGraphSpec (cubicNumV (explicitMGTGraph n)) :=
  cubicGraph (explicitMGTGraph n)

/-- Canonical base vertex `0` inside `explicitCubicExpander n` (valid for `n ≥ 1`). -/
def explicitCubicOrigin (n : Nat) (hn : 1 ≤ n) : Fin (cubicNumV (explicitMGTGraph n)) :=
  cubicEncode (explicitMGTGraph n) ⟨⟨0, hn⟩, ⟨0, by omega⟩⟩

/-- Even-parity unlabeled CFI graph `cfiExpanderGraph0 n` (`allFalseCharge`) over
`explicitCubicExpander n`. -/
def cfiExpanderGraph0 (n : Nat) (hn : 64 ≤ n) :
    SimpleGraphSpec (cfiNumV (explicitCubicExpander n)) :=
  cfiGraph (explicitCubicExpander n)
    (cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega)))
    (allFalseCharge (cubicNumV (explicitMGTGraph n)))

/-- Odd-parity unlabeled CFI graph `cfiExpanderGraph1 n` (`deltaCharge` at origin) over
`explicitCubicExpander n`. -/
def cfiExpanderGraph1 (n : Nat) (hn : 64 ≤ n) :
    SimpleGraphSpec (cfiNumV (explicitCubicExpander n)) :=
  cfiGraph (explicitCubicExpander n)
    (cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega)))
    (deltaCharge (explicitCubicOrigin n (by omega)))

/-- Linear vertex-count upper bound: `cfiNumV (explicitCubicExpander n) ≤ 182 * n` for `n ≥ 64`. -/
theorem cfiExpander_numV_le (n : Nat) (hn : 64 ≤ n) :
    cfiNumV (explicitCubicExpander n) ≤ 182 * n := by
  have hM : cubicNumV (explicitMGTGraph n) ≤ 26 * n :=
    cubicNumV_le (explicitMGTGraph_deg_le_22 n hn)
  have hE := two_mul_baseNumE_eq (explicitCubicExpander n)
    (cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega)))
  dsimp only [cfiNumV, explicitCubicExpander] at hE ⊢
  omega

/-- Positivity of `cfiNumV (explicitCubicExpander n)` for `n ≥ 64`. -/
theorem cfiExpander_numV_pos (n : Nat) (hn : 64 ≤ n) :
    0 < cfiNumV (explicitCubicExpander n) := by
  have h0 : (⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : CubicVert (explicitMGTGraph n)) ∈
      allCubicVerts (explicitMGTGraph n) := mem_allCubicVerts _ _
  have hM : 0 < cubicNumV (explicitMGTGraph n) := List.length_pos_of_mem h0
  dsimp only [cfiNumV, explicitCubicExpander]; omega

/-- `explicitCubicExpander n` satisfies `HasGiantEscape` up to `k = n / 256` pebbles for every
`n ≥ 256`. -/
noncomputable def explicitCubicExpander_hasGiantEscape (n : Nat) (hn : 256 ≤ n) :
    HasGiantEscape (explicitCubicExpander n) (explicitCubicOrigin n (by omega)) (n / 256) := by
  let G := explicitMGTGraph n
  let projS : Finset (Fin (cubicNumV G)) → Finset (Fin n) := fun S => S.image (cubicBase G)
  have hproj_card : ∀ S, (projS S).card ≤ S.card := fun S => Finset.card_image_le
  have hproj_mono : ∀ {S₁ S₂}, S₁ ⊆ S₂ → projS S₁ ⊆ projS S₂ := fun h => Finset.image_subset_image h
  have hreach_mono : ∀ {A₁ A₂ : Finset (Fin n)}, A₁ ⊆ A₂ →
      ∀ u v, GraphReachIn G (fun w => decide (w ∉ A₂)) u v →
        GraphReachIn G (fun w => decide (w ∉ A₁)) u v := by
    intro A₁ A₂ hsub u v hr
    induction hr with
    | refl hu => exact GraphReachIn.refl (decide_eq_true (fun h => of_decide_eq_true hu (hsub h)))
    | step hu hadj _ ih =>
        exact GraphReachIn.step (decide_eq_true (fun h => of_decide_eq_true hu (hsub h))) hadj ih
  exact {
    InGiant := fun S r =>
      cubicBase G r ∉ projS S ∧ n / 2 < (compOf G (projS S) (cubicBase G r)).card
    start_giant := by
      have hemp : projS ∅ = ∅ := Finset.image_empty _
      rw [hemp]
      refine ⟨Finset.notMem_empty _, ?_⟩
      have hconn := explicitMGTGraph_connected n (by omega)
      have hall : compOf G ∅ (cubicBase G (explicitCubicOrigin n (by omega))) = Finset.univ := by
        ext v
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          not_false_eq_true, decide_true, iff_true]
        exact hconn _ v
      rw [hall, Finset.card_univ, Fintype.card_fin]
      omega
    not_mem_forbidden := fun S r ⟨hr_nin, _⟩ hrS =>
      hr_nin (Finset.mem_image_of_mem (cubicBase G) hrS)
    antitone := fun S₁ S₂ r hsub ⟨hr_nin, hbig⟩ => by
      refine ⟨fun hm => hr_nin (hproj_mono hsub hm), ?_⟩
      have hcomp_sub : compOf G (projS S₂) (cubicBase G r) ⊆ compOf G (projS S₁) (cubicBase G r) := by
        intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          hreach_mono (hproj_mono hsub) _ _ (Finset.mem_filter.mp hv).2⟩
      exact lt_of_lt_of_le hbig (Finset.card_le_card hcomp_sub)
    escape := fun S₁ S₂ r₁ hsub hS₂ ⟨_, hbig⟩ => by
      have hcard2 : 4 * 31 * (projS S₂).card + 4 ≤ n := by
        have h1 := hproj_card S₂
        omega
      obtain ⟨u₂, hu₂_nin, hu₂_big, hreach⟩ := giant_component_intersect
        (explicitMGTGraph_vertexExpander n (by omega)) (by omega)
        (hproj_mono hsub) hcard2 hbig
      let r₂ : Fin (cubicNumV G) := cubicEncode G ⟨u₂, ⟨0, by omega⟩⟩
      have hr₂_base : cubicBase G r₂ = u₂ := by
        dsimp only [cubicBase, r₂]; rw [cubicDecode_cubicEncode]
      refine ⟨r₂, ⟨by rwa [hr₂_base], by rwa [hr₂_base]⟩, ?_⟩
      have hl := cubicGraph_lift_reach G (projS S₁) hreach (cubicDecode G r₁).2 ⟨0, by omega⟩
      have hr₁_eq : cubicEncode G ⟨cubicBase G r₁, (cubicDecode G r₁).2⟩ = r₁ := by
        dsimp only [cubicBase]; exact cubicEncode_cubicDecode G r₁
      rw [hr₁_eq] at hl
      have hweaken : ∀ a b,
          GraphReachIn (cubicGraph G) (fun w => decide (cubicBase G w ∉ projS S₁)) a b →
          GraphReachIn (cubicGraph G) (fun w => decide (w ∉ S₁)) a b := by
        intro a b hr
        induction hr with
        | refl ha =>
            exact GraphReachIn.refl (decide_eq_true fun h =>
              of_decide_eq_true ha (Finset.mem_image_of_mem (cubicBase G) h))
        | step ha hadj _ ih =>
            exact GraphReachIn.step (decide_eq_true fun h =>
              of_decide_eq_true ha (Finset.mem_image_of_mem (cubicBase G) h)) hadj ih
      exact hweaken r₁ r₂ hl
  }

/-- **Atserias–Maneva (2013) Unconditional Linear `Ω(N)` Sherali–Adams Lower Bound for Graph
Isomorphism (`atserias_maneva_cfi_linear_sa_lower_bound`):**
For every `n ≥ 256`, the explicit unlabeled simple CFI graph pair
`(G₀, G₁) = (cfiExpanderGraph0 n, cfiExpanderGraph1 n)` on `N = cfiNumV (explicitCubicExpander n)`
vertices (`0 < N ≤ 182 * n`, with `k = n / 256 ≥ 1`, hence `N ≤ 46592 * (k + 1)`) satisfies:
1. `IsEmpty (GraphIso G₀ G₁)` (`G₀ ≇ G₁` — strictly non-isomorphic unlabeled simple graphs),
2. `DuplicatorWinsBijPebble G₀ G₁ k` (Duplicator wins Hella's Bijective `k`-Pebble Game),
3. `CountingLogicEquiv G₀ G₁ k` (`C^k`-indistinguishable),
4. `KWLIndistinguishable G₀ G₁ k` (`k-OWL`-indistinguishable),
5. `Nonempty (SALevelSolution G₀ G₁ k)` (level-`k` Sherali–Adams LP relaxation is feasible),
6. `Nonempty (SALinearIsoSolution G₀ G₁ (k - 1))` (Atserias–Maneva linear `AX = XB` relaxation
   at level `k - 1` is feasible), and
7. `∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree` (every propositional Sherali–Adams
   refutation of `graphIsoCNF G₀ G₁` requires linear degree `≥ k = n / 256 = Ω(N)`). -/
theorem atserias_maneva_cfi_linear_sa_lower_bound (n : Nat) (hn : 256 ≤ n) :
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    let k := n / 256
    0 < cfiNumV (explicitCubicExpander n) ∧
    cfiNumV (explicitCubicExpander n) ≤ 182 * n ∧
    cfiNumV (explicitCubicExpander n) ≤ 46592 * (k + 1) ∧
    IsEmpty (GraphIso G₀ G₁) ∧
    DuplicatorWinsBijPebble G₀ G₁ k ∧
    CountingLogicEquiv G₀ G₁ k ∧
    KWLIndistinguishable G₀ G₁ k ∧
    Nonempty (SALevelSolution G₀ G₁ k) ∧
    Nonempty (SALinearIsoSolution G₀ G₁ (k - 1)) ∧
    (∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree) := by
  intro G₀ G₁ k
  have hpos := cfiExpander_numV_pos n (by omega)
  have hle := cfiExpander_numV_le n (by omega)
  have hlin : cfiNumV (explicitCubicExpander n) ≤ 46592 * (k + 1) := by
    dsimp only [k]; omega
  have hne_iso : IsEmpty (GraphIso G₀ G₁) := by
    dsimp only [G₀, G₁, cfiExpanderGraph0, cfiExpanderGraph1]
    refine cfiGraph_not_iso_of_parity_ne (explicitCubicExpander n)
      (cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega)))
      (allFalseCharge _) (deltaCharge (explicitCubicOrigin n (by omega))) ?_
    rw [xorList_allFalseCharge, xorList_deltaCharge]
    decide
  have hwin : DuplicatorWinsBijPebble G₀ G₁ k := by
    dsimp only [G₀, G₁, k, cfiExpanderGraph0, cfiExpanderGraph1]
    exact cfiGraph_bijPebble_win_of_giantEscape (explicitCubicExpander n)
      (cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega)))
      (explicitCubicOrigin n (by omega))
      (explicitCubicExpander_hasGiantEscape n hn)
  have hs := atserias_maneva_sandwich_theorem G₀ G₁ k
  have hsa : Nonempty (SALevelSolution G₀ G₁ k) := hs.1.mpr hwin
  have hck : CountingLogicEquiv G₀ G₁ k := hs.2.1.mp hsa
  have hkwl : KWLIndistinguishable G₀ G₁ k := hs.2.2.1.mp hsa
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hlin_sa : Nonempty (SALinearIsoSolution G₀ G₁ (k - 1)) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    have hck' : CountingLogicEquiv G₀ G₁ ((k - 1) + 1) := by rwa [hk_eq]
    exact countingLogicEquiv_implies_saLinearIso hck'
  have hsa_lb : ∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree :=
    bijPebble_blocks_saProof hpos hk_pos hwin
  exact ⟨hpos, hle, hlin, hne_iso, hwin, hck, hkwl, hsa, hlin_sa, hsa_lb⟩

end PNP.AtseriasManevaCFISheraliAdamsLowerBound

