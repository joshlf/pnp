/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GK12DigraphIntervalCore
import PNP.GK12CernyFamilyCollapseCore

/-!
# Interval-Quotient Černý Conjecture Theorem and Corollaries (Grech–Kisielewicz 2013)

Main theorems and corollaries of Mariusz Grech and Andrzej Kisielewicz, *"The Černý conjecture
for automata respecting intervals of a directed graph"*, *Discrete Mathematics & Theoretical
Computer Science (DMTCS)* 15(3):61–72, 2013 (`https://doi.org/10.46298/dmtcs.619`,
`https://doi.org/10.48550/arXiv.1207.2556`):

1. **Claims 1–3 and Flagship Theorem 3.2 (`Section 1`):** proves that for any strongly connected
   finite automaton `A` respecting the intervals of an `scc-dense` digraph `D`, if the
   weak-component quotient `A / ∼_wc` satisfies Černý's conjecture, then `A` itself satisfies the
   exact tight Černý bound `|w| ≤ (|Q| - 1)²` (`gk12_interval_digraph_cerny_quotient`).
   Incorporates the repaired `k = n` branch (`u = []`), exact `D.reverse` duality for `p = m₁`,
   explicit disjointness `Xᵢ ∩ Min = ∅`, pure-`ℤ` Claim 3 arithmetic, and the unified `n ≥ 1`
   maximal-interval Černý-family bound.
2. **Corollaries 4.1 and 4.2 (`Section 2`):** derives the exact Černý bound for weakly connected
   `scc-dense` digraphs (`corollary4_1_weakly_connected_sccDense`) and Eppstein's (1990)
   orientable/circular automata (`corollary4_1_eppstein_cycle`); refutes the published
   unique-return-path characterization on the 3-vertex bidirectional path `0 ↔ 1 ↔ 2`
   (`corollary4_2_unique_return_path_refutation`); repairs Corollary 4.2 for weakly connected
   disjoint-simple-cycle digraphs (`corollary4_2_disjoint_cycle_digraph`); and exhibits a concrete
   4-state two-cycle witness (`twoCycleExample_satisfies_cor4_2`).
3. **Weakly Monotonic Automata and Corollary 4.3 (`Section 3`):** refutes the published
   transitive-closure misprint on `0 ≤ 1` (`weakly_monotonic_transGen_refutation`), proves exact
   equivalence between Volkov's `Relation.EqvGen` chain definition and the recursive quotient
   definition (`weaklyMonotonicChain_iff_rec`), proves Corollary 4.3 for the generalized `I_ℓ(C)`
   hierarchy (`ℓ ≥ 0`, with explicit `scc-dense` guard and `ℓ ≥ 1` step), and embeds all strongly
   connected weakly monotonic, generalized monotonic, and monotonic automata into `I_ℓ(Trivial)`.
-/

set_option autoImplicit false

namespace PNP.GK12IntervalQuotientCernyTheorem

open PNP.GK12DigraphIntervalCore
open PNP.GK12DigraphIntervalCore.DetAuto
open PNP.GK12DigraphIntervalCore.Digraph
open PNP.GK12CernyFamilyCollapseCore

/-! ## Section 1: Claims 1–3 and Flagship Theorem 3.2 -/

section Theorem32

variable {Q α : Type*}

/-- Canonical projection from strongly connected components `Q / ∼_sc` to weakly connected
components `Q / ∼_wc`. -/
def scToWc (D : Digraph Q) : Quotient D.scSetoid → Quotient D.wcSetoid :=
  Quotient.lift (Quotient.mk D.wcSetoid) (fun _ _ h => Quotient.sound (wcEquiv_of_scEquiv h))

/-- `scToWc` commutes with quotient projections. -/
@[simp] theorem scToWc_mk (D : Digraph Q) (x : Q) :
    scToWc D (Quotient.mk D.scSetoid x) = Quotient.mk D.wcSetoid x := rfl

/-- `scToWc` is surjective. -/
theorem scToWc_surjective (D : Digraph Q) : Function.Surjective (scToWc D) := by
  intro b
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  exact ⟨Quotient.mk D.scSetoid x, rfl⟩

/-- `scToWc` respects the `scLE` partial order: comparable sc-components lie in the same
wc-component. -/
theorem scToWc_eq_of_scLE {D : Digraph Q} {c₁ c₂ : Quotient D.scSetoid} (h : D.scLE c₁ c₂) :
    scToWc D c₁ = scToWc D c₂ :=
  Quotient.inductionOn₂ c₁ c₂ (fun _ _ hr => Quotient.sound (wcEquiv_of_reaches hr)) h

/-- The finite set of sc-components lying inside a given wc-component `b`. -/
noncomputable def sccsOfWc (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) : Finset (Quotient D.scSetoid) := by
  classical
  exact Finset.univ.filter (fun c => scToWc D c = b)

/-- Membership in `sccsOfWc`. -/
@[simp] theorem mem_sccsOfWc (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) (c : Quotient D.scSetoid) :
    c ∈ sccsOfWc D b ↔ scToWc D c = b := by
  classical
  simp [sccsOfWc]

/-- Every wc-component contains at least one sc-component. -/
theorem sccsOfWc_nonempty (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) : (sccsOfWc D b).Nonempty := by
  obtain ⟨c, hc⟩ := scToWc_surjective D b
  exact ⟨c, (mem_sccsOfWc D b c).mpr hc⟩

/-- Distinct wc-components have disjoint sets of sc-components. -/
theorem disjoint_sccsOfWc (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    {b₁ b₂ : Quotient D.wcSetoid} (hne : b₁ ≠ b₂) :
    Disjoint (sccsOfWc D b₁) (sccsOfWc D b₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_sccsOfWc] at hc₁ hc₂
  exact hne (hc₁.symm.trans hc₂)

/-- An sc-component `c` is maximal in `D / ∼_sc`. -/
def IsMaxScc (D : Digraph Q) (c : Quotient D.scSetoid) : Prop :=
  ∀ c' : Quotient D.scSetoid, D.scLE c c' → c' = c

/-- An sc-component `c` is minimal in `D / ∼_sc`. -/
def IsMinScc (D : Digraph Q) (c : Quotient D.scSetoid) : Prop :=
  ∀ c' : Quotient D.scSetoid, D.scLE c' c → c' = c

/-- Set of maximal sc-components in wc-component `b`. -/
noncomputable def maxSccsOfWc (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) : Finset (Quotient D.scSetoid) := by
  classical
  exact (sccsOfWc D b).filter (fun c => IsMaxScc D c)

/-- Set of minimal sc-components in wc-component `b`. -/
noncomputable def minSccsOfWc (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) : Finset (Quotient D.scSetoid) := by
  classical
  exact (sccsOfWc D b).filter (fun c => IsMinScc D c)

/-- Set of all minimal sc-components across all of `D`. -/
noncomputable def allMinSccs (D : Digraph Q) [Fintype (Quotient D.scSetoid)] :
    Finset (Quotient D.scSetoid) := by
  classical
  exact Finset.univ.filter (fun c => IsMinScc D c)

/-- In a finite digraph, every sc-component `c` lies below some maximal sc-component `c_max`
in the same wc-component. -/
theorem exists_maxScc_above (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (c : Quotient D.scSetoid) :
    ∃ cmax ∈ maxSccsOfWc D (scToWc D c), D.scLE c cmax := by
  classical
  let above : Finset (Quotient D.scSetoid) := Finset.univ.filter (fun u => D.scLE c u)
  have hne : above.Nonempty := ⟨c, by simp [above, D.scLE_refl]⟩
  let downCount : Quotient D.scSetoid → ℕ := fun u =>
    (Finset.univ.filter (fun v => D.scLE v u)).card
  obtain ⟨cmax, hcmax_mem, hmax⟩ := Finset.exists_max_image above downCount hne
  have hle : D.scLE c cmax := (Finset.mem_filter.mp hcmax_mem).2
  have hismax : IsMaxScc D cmax := by
    intro d hd
    by_contra hne_d
    have hd_above : d ∈ above :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, D.scLE_trans hle hd⟩
    have hsub : Finset.univ.filter (fun v => D.scLE v cmax) ⊂
        Finset.univ.filter (fun v => D.scLE v d) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        D.scLE_trans (Finset.mem_filter.mp hv).2 hd⟩, ?_⟩
      intro heq
      have hdin : d ∈ Finset.univ.filter (fun v => D.scLE v d) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d, D.scLE_refl d⟩
      rw [← heq] at hdin
      exact hne_d (D.scLE_antisymm (Finset.mem_filter.mp hdin).2 hd)
    have hlt : downCount cmax < downCount d := Finset.card_lt_card hsub
    exact absurd (hmax d hd_above) (not_le_of_gt hlt)
  refine ⟨cmax, ?_, hle⟩
  simp only [maxSccsOfWc, Finset.mem_filter, mem_sccsOfWc]
  exact ⟨(scToWc_eq_of_scLE hle).symm, hismax⟩

/-- In a finite digraph, every sc-component `c` lies above some minimal sc-component `c_min`
in the same wc-component. -/
theorem exists_minScc_below (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (c : Quotient D.scSetoid) :
    ∃ cmin ∈ minSccsOfWc D (scToWc D c), D.scLE cmin c := by
  classical
  let below : Finset (Quotient D.scSetoid) := Finset.univ.filter (fun u => D.scLE u c)
  have hne : below.Nonempty := ⟨c, by simp [below, D.scLE_refl]⟩
  let upCount : Quotient D.scSetoid → ℕ := fun u =>
    (Finset.univ.filter (fun v => D.scLE u v)).card
  obtain ⟨cmin, hcmin_mem, hmax⟩ := Finset.exists_max_image below upCount hne
  have hle : D.scLE cmin c := (Finset.mem_filter.mp hcmin_mem).2
  have hismin : IsMinScc D cmin := by
    intro d hd
    by_contra hne_d
    have hd_below : d ∈ below :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, D.scLE_trans hd hle⟩
    have hsub : Finset.univ.filter (fun v => D.scLE cmin v) ⊂
        Finset.univ.filter (fun v => D.scLE d v) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        D.scLE_trans hd (Finset.mem_filter.mp hv).2⟩, ?_⟩
      intro heq
      have hdin : d ∈ Finset.univ.filter (fun v => D.scLE d v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d, D.scLE_refl d⟩
      rw [← heq] at hdin
      exact hne_d (D.scLE_antisymm hd (Finset.mem_filter.mp hdin).2)
    have hlt : upCount cmin < upCount d := Finset.card_lt_card hsub
    exact absurd (hmax d hd_below) (not_le_of_gt hlt)
  refine ⟨cmin, ?_, hle⟩
  simp only [minSccsOfWc, Finset.mem_filter, mem_sccsOfWc]
  exact ⟨scToWc_eq_of_scLE hle, hismin⟩

/-- Every wc-component has at least one maximal sc-component. -/
theorem maxSccsOfWc_nonempty (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) : (maxSccsOfWc D b).Nonempty := by
  obtain ⟨c, hc⟩ := sccsOfWc_nonempty D b
  rw [mem_sccsOfWc] at hc
  obtain ⟨cmax, hcmax, _⟩ := exists_maxScc_above D c
  rw [hc] at hcmax
  exact ⟨cmax, hcmax⟩

/-- Every wc-component has at least one minimal sc-component. -/
theorem minSccsOfWc_nonempty (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) : (minSccsOfWc D b).Nonempty := by
  obtain ⟨c, hc⟩ := sccsOfWc_nonempty D b
  rw [mem_sccsOfWc] at hc
  obtain ⟨cmin, hcmin, _⟩ := exists_minScc_below D c
  rw [hc] at hcmin
  exact ⟨cmin, hcmin⟩

private theorem exists_boundary_edge_of_wcEquiv {D : Digraph Q} {c : Quotient D.scSetoid}
    {x y : Q} (hwc : D.wcEquiv x y)
    (hdiff : Quotient.mk D.scSetoid x = c ↔ Quotient.mk D.scSetoid y ≠ c) :
    ∃ a b : Q, Quotient.mk D.scSetoid a = c ∧ Quotient.mk D.scSetoid b ≠ c ∧
      (D.edge a b ∨ D.edge b a) := by
  induction hwc with
  | rel u v huv =>
    by_cases hu : Quotient.mk D.scSetoid u = c
    · exact ⟨u, v, hu, hdiff.mp hu, Or.inl huv⟩
    · have hv : Quotient.mk D.scSetoid v = c := by
        by_contra hvn
        exact hu (hdiff.mpr hvn)
      exact ⟨v, u, hv, hu, Or.inr huv⟩
  | refl u =>
    by_cases hu : Quotient.mk D.scSetoid u = c
    · exact False.elim (hdiff.mp hu hu)
    · exact False.elim (hu (hdiff.mpr hu))
  | symm u v _ ih =>
    exact ih (by tauto)
  | trans u w v _ _ ih₁ ih₂ =>
    by_cases h1 : Quotient.mk D.scSetoid u = c ↔ Quotient.mk D.scSetoid w ≠ c
    · exact ih₁ h1
    · exact ih₂ (by tauto)

/-- In any wc-component containing at least two sc-components, no sc-component can be both
maximal and minimal (`maxSccsOfWc D b` and `minSccsOfWc D b` are disjoint). -/
theorem disjoint_maxSccs_minSccs (D : Digraph Q) [Fintype (Quotient D.scSetoid)]
    (b : Quotient D.wcSetoid) (hge2 : 2 ≤ (sccsOfWc D b).card) :
    Disjoint (maxSccsOfWc D b) (minSccsOfWc D b) := by
  classical
  rw [Finset.disjoint_left]
  intro c hcmax hcmin
  simp only [maxSccsOfWc, minSccsOfWc, Finset.mem_filter, mem_sccsOfWc] at hcmax hcmin
  have hother : ∃ c' ∈ sccsOfWc D b, c' ≠ c := by
    have hpos : 0 < ((sccsOfWc D b).erase c).card := by
      rw [Finset.card_erase_of_mem ((mem_sccsOfWc D b c).mpr hcmax.1)]
      omega
    obtain ⟨c', hc'⟩ := Finset.card_pos.mp hpos
    exact ⟨c', (Finset.mem_erase.mp hc').2, (Finset.mem_erase.mp hc').1⟩
  obtain ⟨c', hc'mem, hc'ne⟩ := hother
  obtain ⟨x, hx⟩ := Quotient.exists_rep c
  obtain ⟨y, hy⟩ := Quotient.exists_rep c'
  have hwc : D.wcEquiv x y := by
    have hxb : Quotient.mk D.wcSetoid x = b := by
      rw [← scToWc_mk, hx]; exact hcmax.1
    have hyb : Quotient.mk D.wcSetoid y = b := by
      rw [← scToWc_mk, hy]; exact (mem_sccsOfWc D b c').mp hc'mem
    exact Quotient.exact (hxb.trans hyb.symm)
  obtain ⟨u, v, hu, hv, hedge⟩ := exists_boundary_edge_of_wcEquiv (c := c) hwc (by
    rw [hx, hy]; exact ⟨fun _ => hc'ne, fun _ => rfl⟩)
  rcases hedge with huv | hvu
  · have hle : D.scLE c (Quotient.mk D.scSetoid v) := by
      rw [← hu]; exact D.reaches_of_edge huv
    exact hv (hcmax.2 _ hle)
  · have hle : D.scLE (Quotient.mk D.scSetoid v) c := by
      rw [← hu]; exact D.reaches_of_edge hvu
    exact hv (hcmin.2 _ hle)

/-- If every wc-component has at least two sc-components, then
`∑_b (|maxSccsOfWc D b| + |minSccsOfWc D b|) ≤ |Q / ∼_sc|`. -/
theorem sum_max_add_min_le_card_scc (D : Digraph Q)
    [Fintype (Quotient D.scSetoid)] [Fintype (Quotient D.wcSetoid)]
    (hge2 : ∀ b : Quotient D.wcSetoid, 2 ≤ (sccsOfWc D b).card) :
    ∑ b : Quotient D.wcSetoid, ((maxSccsOfWc D b).card + (minSccsOfWc D b).card) ≤
      Fintype.card (Quotient D.scSetoid) := by
  classical
  have hstep : ∀ b : Quotient D.wcSetoid,
      (maxSccsOfWc D b).card + (minSccsOfWc D b).card ≤ (sccsOfWc D b).card := by
    intro b
    have hdisj := disjoint_maxSccs_minSccs D b (hge2 b)
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
  have hpart : ∑ b : Quotient D.wcSetoid, (sccsOfWc D b).card =
      Fintype.card (Quotient D.scSetoid) := by
    have hunion : (Finset.univ : Finset (Quotient D.wcSetoid)).biUnion (sccsOfWc D) =
        Finset.univ := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sccsOfWc, iff_true]
      exact ⟨scToWc D c, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Quotient D.wcSetoid)))
        (sccsOfWc D) := fun _ _ _ _ hne => disjoint_sccsOfWc D hne
    have hcard := Finset.card_biUnion hdisj
    rw [hunion, Finset.card_univ] at hcard
    exact hcard.symm
  calc ∑ b : Quotient D.wcSetoid, ((maxSccsOfWc D b).card + (minSccsOfWc D b).card)
      ≤ ∑ b : Quotient D.wcSetoid, (sccsOfWc D b).card := Finset.sum_le_sum (fun b _ => hstep b)
    _ = Fintype.card (Quotient D.scSetoid) := hpart

/-- The cardinalities of minimal sc-components across all wc-components sum to `|allMinSccs D|`. -/
theorem sum_minSccsOfWc_eq_allMinSccs (D : Digraph Q)
    [Fintype (Quotient D.scSetoid)] [Fintype (Quotient D.wcSetoid)] :
    ∑ b : Quotient D.wcSetoid, (minSccsOfWc D b).card = (allMinSccs D).card := by
  classical
  have hunion : (Finset.univ : Finset (Quotient D.wcSetoid)).biUnion (minSccsOfWc D) =
      allMinSccs D := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, minSccsOfWc, allMinSccs,
      Finset.mem_filter, mem_sccsOfWc]
    constructor
    · rintro ⟨_, _, hmin⟩; exact hmin
    · intro hmin; exact ⟨scToWc D c, rfl, hmin⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Quotient D.wcSetoid)))
      (minSccsOfWc D) := by
    intro b₁ _ b₂ _ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (disjoint_sccsOfWc D hne)
  have hcard := Finset.card_biUnion hdisj
  rw [hunion] at hcard
  exact hcard.symm

/-- **Inductive Active-SCC Collapse (Claims 1–2 Core):** in the strongly connected quotient
`A_sc = A / ∼_sc` of size `n` with `m = |allMinSccs D| ≥ 1`, any finite set `S` of sc-components
disjoint from `allMinSccs D` admits a word `w_S` of length at most
`∑_{s=1}^{|S|} (n - m + 1 - s)` such that every `c ∈ S` visits `allMinSccs D` along some prefix
of `w_S`. -/
theorem claim1_collapse_active_sccs [Fintype Q]
    (A : DetAuto Q α) (D : Digraph Q)
    [Fintype (Quotient D.scSetoid)]
    (hSC : A.StronglyConnected) (hResp : RespectsIntervals A D)
    (hMinNe : (allMinSccs D).Nonempty) :
    ∀ (S : Finset (Quotient D.scSetoid)),
      Disjoint S (allMinSccs D) →
      ∃ w : List α,
        w.length ≤ ∑ s ∈ Finset.Icc 1 S.card,
          (Fintype.card (Quotient D.scSetoid) - (allMinSccs D).card + 1 - s) ∧
        ∀ c ∈ S, ∃ pref suf : List α, w = pref ++ suf ∧
          (A.quotient D.scSetoid (scCongruence_of_respectsIntervals hResp)).run c pref ∈
            allMinSccs D := by
  classical
  let hsc := scCongruence_of_respectsIntervals hResp
  let Asc := A.quotient D.scSetoid hsc
  have hSCsc : Asc.StronglyConnected := A.stronglyConnected_quotient D.scSetoid hsc hSC
  set n := Fintype.card (Quotient D.scSetoid)
  set m := (allMinSccs D).card
  intro S
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hdisj
    by_cases hk0 : k = 0
    · subst hk0
      have hSe : S = ∅ := Finset.card_eq_zero.mp hk
      subst hSe
      exact ⟨[], by simp, fun _ hc => absurd hc (Finset.notMem_empty _)⟩
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hreach : ∃ c ∈ S, ∃ v : List α, Asc.run c v ∈ allMinSccs D := by
        obtain ⟨c, hc⟩ := hSne
        obtain ⟨t, ht⟩ := hMinNe
        obtain ⟨v, hv⟩ := hSCsc c t
        exact ⟨c, hc, v, hv ▸ ht⟩
      obtain ⟨c₀, hc₀S, v₁, hv₁Min, hv₁len⟩ :=
        Asc.exists_word_subset_to_subset_len_le hdisj hreach
      let S' : Finset (Quotient D.scSetoid) :=
        (S.image (fun c => Asc.run c v₁)).filter (fun c => c ∉ allMinSccs D)
      have hS'disj : Disjoint S' (allMinSccs D) := by
        rw [Finset.disjoint_left]
        intro c hc
        exact (Finset.mem_filter.mp hc).2
      have hS'sub : S' ⊆ (S.erase c₀).image (fun c => Asc.run c v₁) := by
        intro y hy
        simp only [S', Finset.mem_filter, Finset.mem_image] at hy
        obtain ⟨⟨c, hcS, rfl⟩, hnotMin⟩ := hy
        have hcne : c ≠ c₀ := fun heq => hnotMin (heq ▸ hv₁Min)
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hcne, hcS⟩)
      have hS'lt : S'.card < k := by
        calc S'.card ≤ ((S.erase c₀).image (fun c => Asc.run c v₁)).card :=
              Finset.card_le_card hS'sub
          _ ≤ (S.erase c₀).card := Finset.card_image_le
          _ = S.card - 1 := Finset.card_erase_of_mem hc₀S
          _ < k := by omega
      obtain ⟨w', hw'len, hw'hit⟩ := ih S'.card hS'lt S' rfl hS'disj
      refine ⟨v₁ ++ w', ?_, ?_⟩
      · have hIcc_split : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext s
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hk_notin : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
        have hIcc_sub : Finset.Icc 1 S'.card ⊆ Finset.Icc 1 (k - 1) := by
          intro s hs
          simp only [Finset.mem_Icc] at hs ⊢
          omega
        have hsum_le : ∑ s ∈ Finset.Icc 1 S'.card, (n - m + 1 - s) ≤
            ∑ s ∈ Finset.Icc 1 (k - 1), (n - m + 1 - s) :=
          Finset.sum_le_sum_of_subset hIcc_sub
        have hv₁_le : v₁.length ≤ n - m + 1 - k := by omega
        rw [List.length_append, hIcc_split, Finset.sum_insert hk_notin]
        omega
      · intro c hcS
        by_cases hhit : Asc.run c v₁ ∈ allMinSccs D
        · exact ⟨v₁, w', rfl, hhit⟩
        · have hc' : Asc.run c v₁ ∈ S' :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hcS, hhit⟩
          obtain ⟨pref', suf', hEq, hMin⟩ := hw'hit _ hc'
          refine ⟨v₁ ++ pref', suf', ?_, ?_⟩
          · rw [hEq, List.append_assoc]
          · rw [Asc.run_append]
            exact hMin

/-- **Claim 2 (Grech–Kisielewicz):** if every maximal sc-component in a wc-component `b₁` visits
`allMinSccs D` along some prefix of `w_S`, then `w_S` maps the entire wc-component `b₁` into a
single sc-component of `D`. -/
theorem claim2_wc_component_collapses_to_scc [Fintype Q]
    (A : DetAuto Q α) (D : Digraph Q)
    [Fintype (Quotient D.scSetoid)]
    (hResp : RespectsIntervals A D)
    (b₁ : Quotient D.wcSetoid) (wS : List α)
    (hhit : ∀ c ∈ maxSccsOfWc D b₁, ∃ pref suf : List α, wS = pref ++ suf ∧
      (A.quotient D.scSetoid (scCongruence_of_respectsIntervals hResp)).run c pref ∈
        allMinSccs D) :
    ∀ x y : Q, Quotient.mk D.wcSetoid x = b₁ → Quotient.mk D.wcSetoid y = b₁ →
      D.scEquiv (A.run x wS) (A.run y wS) := by
  classical
  let hsc := scCongruence_of_respectsIntervals hResp
  let Asc := A.quotient D.scSetoid hsc
  have hord_word : ∀ (u : List α) (c₁ c₂ : Quotient D.scSetoid),
      D.scLE c₁ c₂ → D.scLE (Asc.run c₁ u) (Asc.run c₂ u) := by
    intro u c₁ c₂ hle
    refine Quotient.inductionOn₂ c₁ c₂ (fun a b hab => ?_) hle
    simp only [Asc, DetAuto.quotient_run, scLE_mk]
    exact (D.interval_nonempty_iff _ _).mp
      ((lemma2_1_respectsIntervals_word hResp u).1 a b ((D.interval_nonempty_iff a b).mpr hab))
  have hedge_eq : ∀ u v : Q, D.edge u v → Quotient.mk D.wcSetoid u = b₁ →
      Asc.run (Quotient.mk D.scSetoid u) wS = Asc.run (Quotient.mk D.scSetoid v) wS := by
    intro u v huv hub₁
    obtain ⟨cmax, hcmax_mem, hle_v⟩ := exists_maxScc_above D (Quotient.mk D.scSetoid v)
    have hvb₁ : scToWc D (Quotient.mk D.scSetoid v) = b₁ := by
      have hwc : D.wcEquiv u v := Relation.EqvGen.rel u v huv
      simpa [scToWc_mk] using (Quotient.sound hwc.symm).trans hub₁
    rw [hvb₁] at hcmax_mem
    obtain ⟨pref, suf, rfl, hMin⟩ := hhit cmax hcmax_mem
    have hisMin : IsMinScc D (Asc.run cmax pref) := (Finset.mem_filter.mp hMin).2
    have hle_u_v : D.scLE (Quotient.mk D.scSetoid u) (Quotient.mk D.scSetoid v) :=
      D.reaches_of_edge huv
    have hle_u : D.scLE (Quotient.mk D.scSetoid u) cmax := D.scLE_trans hle_u_v hle_v
    have heq_u : Asc.run (Quotient.mk D.scSetoid u) pref = Asc.run cmax pref :=
      hisMin _ (hord_word pref _ _ hle_u)
    have heq_v : Asc.run (Quotient.mk D.scSetoid v) pref = Asc.run cmax pref :=
      hisMin _ (hord_word pref _ _ hle_v)
    rw [Asc.run_append, Asc.run_append, heq_u, heq_v]
  intro x y hxb₁ hyb₁
  have hwc : D.wcEquiv x y := Quotient.exact (hxb₁.trans hyb₁.symm)
  have hmain : ∀ a b : Q, D.wcEquiv a b → Quotient.mk D.wcSetoid a = b₁ →
      Asc.run (Quotient.mk D.scSetoid a) wS = Asc.run (Quotient.mk D.scSetoid b) wS := by
    intro a b hab
    induction hab with
    | rel u v huv => exact hedge_eq u v huv
    | refl _ => intro _; rfl
    | symm u v huv ih =>
      intro hvb
      have hub : Quotient.mk D.wcSetoid u = b₁ := (Quotient.sound huv).trans hvb
      exact (ih hub).symm
    | trans u w v huw hwv ih₁ ih₂ =>
      intro hub
      have hwb : Quotient.mk D.wcSetoid w = b₁ := (Quotient.sound huw.symm).trans hub
      exact (ih₁ hub).trans (ih₂ hwb)
  have heq := hmain x y hwc hxb₁
  simp only [Asc, DetAuto.quotient_run] at heq
  exact Quotient.exact heq

/-- Helper for Claim 1 (the `p = M₁` orientation): when every wc-component has at least two
sc-components and `b₁` realizes the minimum `p = |maxSccsOfWc D b₁|` across all maximal and
minimal counts, returns a word `v` of length at most `(n - 1)²` sending `Q` into a single
sc-component. -/
private theorem claim1_max_case [Fintype Q] [Nonempty Q]
    (A : DetAuto Q α) (D : Digraph Q)
    [Fintype (Quotient D.scSetoid)] [Fintype (Quotient D.wcSetoid)]
    (hSC : A.StronglyConnected) (hResp : RespectsIntervals A D)
    {w : List α} (hw : (A.quotient D.wcSetoid (wcCongruence_of_respectsIntervals hResp)).IsSyncWord w)
    (hwlen : w.length ≤ (Fintype.card (Quotient D.wcSetoid) - 1) ^ 2)
    (hge2 : ∀ b : Quotient D.wcSetoid, 2 ≤ (sccsOfWc D b).card)
    (b₁ : Quotient D.wcSetoid)
    (hp_min : ∀ b : Quotient D.wcSetoid,
      (maxSccsOfWc D b₁).card ≤ (maxSccsOfWc D b).card ∧
      (maxSccsOfWc D b₁).card ≤ (minSccsOfWc D b).card) :
    ∃ v : List α, v.length ≤ (Fintype.card (Quotient D.scSetoid) - 1) ^ 2 ∧
      ∃ c : Quotient D.scSetoid, ∀ q : Q, A.run q v ∈ sccFinset D c := by
  classical
  let hwc := wcCongruence_of_respectsIntervals hResp
  let Awc := A.quotient D.wcSetoid hwc
  set n := Fintype.card (Quotient D.scSetoid)
  set k := Fintype.card (Quotient D.wcSetoid)
  set p := (maxSccsOfWc D b₁).card
  set m := (allMinSccs D).card
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have hSCwc : Awc.StronglyConnected := A.stronglyConnected_quotient D.wcSetoid hwc hSC
  let B := Awc.run (Quotient.mk D.wcSetoid q₀) w
  obtain ⟨u, hu, hulen⟩ := Awc.exists_word_run_eq_len_le (hSCwc B b₁)
  have hdisj : Disjoint (maxSccsOfWc D b₁) (allMinSccs D) := by
    rw [Finset.disjoint_left]
    intro c hcmax hcmin
    have hdisj_b₁ := disjoint_maxSccs_minSccs D b₁ (hge2 b₁)
    have hc_in_min : c ∈ minSccsOfWc D b₁ := by
      simp only [minSccsOfWc, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hcmax).1, (Finset.mem_filter.mp hcmin).2⟩
    exact Finset.disjoint_left.mp hdisj_b₁ hcmax hc_in_min
  have hMinNe : (allMinSccs D).Nonempty := by
    obtain ⟨c, hc⟩ := minSccsOfWc_nonempty D b₁
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩⟩
  obtain ⟨wS, hwSlen, hwShit⟩ :=
    claim1_collapse_active_sccs A D hSC hResp hMinNe (maxSccsOfWc D b₁) hdisj
  refine ⟨w ++ u ++ wS, ?_, ?_⟩
  · have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨b₁⟩
    have hp1 : 1 ≤ p := Finset.one_le_card.mpr (maxSccsOfWc_nonempty D b₁)
    have hkm : k * p ≤ m := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Quotient D.wcSetoid)))
        (f := fun _ => p) (g := fun b => (minSccsOfWc D b).card) (fun b _ => (hp_min b).2)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
      rw [sum_minSccsOfWc_eq_allMinSccs] at hsum
      exact hsum
    have hmp : m + p ≤ n := by
      have hcard_union : (maxSccsOfWc D b₁ ∪ allMinSccs D).card ≤ n :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj] at hcard_union
      omega
    have h2kp : 2 * k * p ≤ n := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Quotient D.wcSetoid)))
        (f := fun _ => 2 * p) (g := fun b => (maxSccsOfWc D b).card + (minSccsOfWc D b).card)
        (fun b _ => by have := hp_min b; omega)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
      have hle := sum_max_add_min_le_card_scc D hge2
      have hcomm : k * (2 * p) = 2 * k * p := by ring
      have hsum' : k * (2 * p) ≤ n := hsum.trans hle
      omega
    have hwSlen' : wS.length ≤ ∑ s ∈ Finset.Icc 1 p, (n - m + 1 - s) := hwSlen
    have hL : (w ++ u ++ wS).length ≤
        (k - 1) ^ 2 + (k - 1) + ∑ s ∈ Finset.Icc 1 p, (n - m + 1 - s) := by
      simp only [List.length_append]
      omega
    exact claim3_word_length_bound_nat hk1 hp1 hkm hmp h2kp hL
  · have hwu_in_b₁ : ∀ q : Q, Quotient.mk D.wcSetoid (A.run q (w ++ u)) = b₁ := by
      intro q
      rw [← DetAuto.quotient_run A D.wcSetoid hwc, DetAuto.run_append,
        hw (Quotient.mk D.wcSetoid q) (Quotient.mk D.wcSetoid q₀)]
      exact hu
    let c₀ := Quotient.mk D.scSetoid (A.run q₀ (w ++ u ++ wS))
    refine ⟨c₀, fun q => ?_⟩
    rw [mem_sccFinset]
    have hsc_eq := claim2_wc_component_collapses_to_scc A D hResp b₁ wS hwShit
      (A.run q (w ++ u)) (A.run q₀ (w ++ u)) (hwu_in_b₁ q) (hwu_in_b₁ q₀)
    change Quotient.mk D.scSetoid (A.run q ((w ++ u) ++ wS)) =
      Quotient.mk D.scSetoid (A.run q₀ ((w ++ u) ++ wS))
    rw [DetAuto.run_append A q (w ++ u) wS, DetAuto.run_append A q₀ (w ++ u) wS]
    exact Quotient.sound hsc_eq

/-- **Claim 1 (Grech–Kisielewicz, Repaired for `k = n` and Dual `p = m₁`):** if `A` is a finite
strongly connected automaton respecting the intervals of `D` and `w` resets `A / ∼_wc` in length
at most `(|Q / ∼_wc| - 1)²`, then there exists `v` of length at most `(|Q / ∼_sc| - 1)²` sending
all states of `A` into a single sc-component of `D`. -/
theorem claim1_single_scc_word [Fintype Q] [Nonempty Q]
    (A : DetAuto Q α) (D : Digraph Q)
    [Fintype (Quotient D.scSetoid)] [Fintype (Quotient D.wcSetoid)]
    (hSC : A.StronglyConnected) (hResp : RespectsIntervals A D)
    {w : List α} (hw : (A.quotient D.wcSetoid (wcCongruence_of_respectsIntervals hResp)).IsSyncWord w)
    (hwlen : w.length ≤ (Fintype.card (Quotient D.wcSetoid) - 1) ^ 2) :
    ∃ v : List α, v.length ≤ (Fintype.card (Quotient D.scSetoid) - 1) ^ 2 ∧
      ∃ c : Quotient D.scSetoid, ∀ q : Q, A.run q v ∈ sccFinset D c := by
  classical
  let hwc := wcCongruence_of_respectsIntervals hResp
  let Awc := A.quotient D.wcSetoid hwc
  set n := Fintype.card (Quotient D.scSetoid)
  set k := Fintype.card (Quotient D.wcSetoid)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have hkn : k ≤ n := Fintype.card_le_of_surjective (scToWc D) (scToWc_surjective D)
  -- Repaired `k = n` branch: every wc-component is already a single sc-component, so `v = w` (`u = []`).
  by_cases hkn_eq : k = n
  · have hinj : Function.Injective (scToWc D) := by
      have himg : (Finset.univ : Finset (Quotient D.scSetoid)).image (scToWc D) = Finset.univ := by
        ext b
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact scToWc_surjective D b
      have hceq : ((Finset.univ : Finset (Quotient D.scSetoid)).image (scToWc D)).card =
          (Finset.univ : Finset (Quotient D.scSetoid)).card := by
        rw [himg, Finset.card_univ, Finset.card_univ]
        exact hkn_eq
      have hinjOn := Finset.injOn_of_card_image_eq hceq
      exact fun x y hxy => hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
    refine ⟨w, hwlen.trans (by rw [hkn_eq]), Quotient.mk D.scSetoid (A.run q₀ w), fun q => ?_⟩
    rw [mem_sccFinset]
    apply hinj
    rw [scToWc_mk, scToWc_mk, ← DetAuto.quotient_run A D.wcSetoid hwc,
      ← DetAuto.quotient_run A D.wcSetoid hwc]
    exact hw (Quotient.mk D.wcSetoid q) (Quotient.mk D.wcSetoid q₀)
  · have hklt : k < n := by omega
    by_cases hsingle_wc : ∃ b₁ : Quotient D.wcSetoid, (sccsOfWc D b₁).card ≤ 1
    · obtain ⟨b₁, hb₁card⟩ := hsingle_wc
      have hSCwc : Awc.StronglyConnected := A.stronglyConnected_quotient D.wcSetoid hwc hSC
      let B := Awc.run (Quotient.mk D.wcSetoid q₀) w
      obtain ⟨u, hu, hulen⟩ := Awc.exists_word_run_eq_len_le (hSCwc B b₁)
      refine ⟨w ++ u, ?_, Quotient.mk D.scSetoid (A.run q₀ (w ++ u)), fun q => ?_⟩
      · rw [List.length_append]
        have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨b₁⟩
        have hn1 : 1 ≤ n := by omega
        have hsq : (k - 1) ^ 2 + (k - 1) ≤ (n - 1) ^ 2 := by
          zify [hk1, hn1] at hklt ⊢
          nlinarith
        omega
      · rw [mem_sccFinset]
        have hq_in : Quotient.mk D.scSetoid (A.run q (w ++ u)) ∈ sccsOfWc D b₁ := by
          rw [mem_sccsOfWc, scToWc_mk, ← DetAuto.quotient_run A D.wcSetoid hwc,
            DetAuto.run_append, hw (Quotient.mk D.wcSetoid q) (Quotient.mk D.wcSetoid q₀)]
          exact hu
        have hq₀_in : Quotient.mk D.scSetoid (A.run q₀ (w ++ u)) ∈ sccsOfWc D b₁ := by
          rw [mem_sccsOfWc, scToWc_mk, ← DetAuto.quotient_run A D.wcSetoid hwc,
            DetAuto.run_append]
          exact hu
        exact Finset.card_le_one.mp hb₁card _ hq_in _ hq₀_in
    · push Not at hsingle_wc
      have hge2 : ∀ b : Quotient D.wcSetoid, 2 ≤ (sccsOfWc D b).card := fun b => hsingle_wc b
      have hne_wc : (Finset.univ : Finset (Quotient D.wcSetoid)).Nonempty :=
        ⟨Quotient.mk D.wcSetoid q₀, Finset.mem_univ _⟩
      let f : Quotient D.wcSetoid → ℕ :=
        fun b => min (maxSccsOfWc D b).card (minSccsOfWc D b).card
      obtain ⟨b₁, _, hb₁_min⟩ := Finset.exists_min_image Finset.univ f hne_wc
      by_cases hMle : (maxSccsOfWc D b₁).card ≤ (minSccsOfWc D b₁).card
      · have hp_min : ∀ b : Quotient D.wcSetoid,
            (maxSccsOfWc D b₁).card ≤ (maxSccsOfWc D b).card ∧
            (maxSccsOfWc D b₁).card ≤ (minSccsOfWc D b).card := by
          intro b
          have hfb := hb₁_min b (Finset.mem_univ b)
          dsimp only [f] at hfb
          rw [min_eq_left hMle] at hfb
          exact le_min_iff.mp hfb
        exact claim1_max_case A D hSC hResp hw hwlen hge2 b₁ hp_min
      · -- Dual case `p = m₁ < M₁`: transfer cleanly to `D.reverse` (`Dᵒᵖ`)!
        have hmle : (minSccsOfWc D b₁).card ≤ (maxSccsOfWc D b₁).card := by omega
        have hResp_rev : RespectsIntervals A D.reverse :=
          (respectsIntervals_reverse_iff A D).mpr hResp
        let eSc : Quotient D.scSetoid ≃ Quotient D.reverse.scSetoid :=
          { toFun := Quotient.lift (Quotient.mk D.reverse.scSetoid)
              (fun _ _ h => Quotient.sound ((D.scEquiv_reverse _ _).mpr h))
            invFun := Quotient.lift (Quotient.mk D.scSetoid)
              (fun _ _ h => Quotient.sound ((D.scEquiv_reverse _ _).mp h))
            left_inv := fun c => Quotient.inductionOn c (fun _ => rfl)
            right_inv := fun c => Quotient.inductionOn c (fun _ => rfl) }
        let eWc : Quotient D.wcSetoid ≃ Quotient D.reverse.wcSetoid :=
          { toFun := Quotient.lift (Quotient.mk D.reverse.wcSetoid)
              (fun _ _ h => Quotient.sound ((D.wcEquiv_reverse _ _).mpr h))
            invFun := Quotient.lift (Quotient.mk D.wcSetoid)
              (fun _ _ h => Quotient.sound ((D.wcEquiv_reverse _ _).mp h))
            left_inv := fun b => Quotient.inductionOn b (fun _ => rfl)
            right_inv := fun b => Quotient.inductionOn b (fun _ => rfl) }
        have hscLE_rev : ∀ c₁ c₂ : Quotient D.scSetoid,
            D.reverse.scLE (eSc c₁) (eSc c₂) ↔ D.scLE c₂ c₁ := by
          intro c₁ c₂
          refine Quotient.inductionOn₂ c₁ c₂ (fun x y => ?_)
          exact D.reaches_reverse_iff y x
        have hscToWc_rev : ∀ c : Quotient D.scSetoid,
            scToWc D.reverse (eSc c) = eWc (scToWc D c) := by
          intro c
          exact Quotient.inductionOn c (fun _ => rfl)
        let _ : Fintype (Quotient D.reverse.scSetoid) := Fintype.ofEquiv _ eSc
        let _ : Fintype (Quotient D.reverse.wcSetoid) := Fintype.ofEquiv _ eWc
        have hcard_sc : Fintype.card (Quotient D.reverse.scSetoid) = n :=
          (Fintype.card_congr eSc).symm
        have hcard_wc : Fintype.card (Quotient D.reverse.wcSetoid) = k :=
          (Fintype.card_congr eWc).symm
        have hsccs_rev : ∀ b : Quotient D.wcSetoid,
            sccsOfWc D.reverse (eWc b) = (sccsOfWc D b).map eSc.toEmbedding := by
          intro b
          ext c
          simp only [mem_sccsOfWc, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro hc
            refine ⟨eSc.symm c, ?_, eSc.apply_symm_apply c⟩
            apply eWc.injective
            rw [← hscToWc_rev, eSc.apply_symm_apply]
            exact hc
          · rintro ⟨c₀, hc₀, rfl⟩
            rw [hscToWc_rev, hc₀]
        have hmax_rev : ∀ b : Quotient D.wcSetoid,
            maxSccsOfWc D.reverse (eWc b) = (minSccsOfWc D b).map eSc.toEmbedding := by
          intro b
          ext c
          simp only [maxSccsOfWc, minSccsOfWc, Finset.mem_filter, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨hc_in, hc_max⟩
            rw [hsccs_rev, Finset.mem_map] at hc_in
            obtain ⟨c₀, hc₀, rfl⟩ := hc_in
            refine ⟨c₀, ⟨hc₀, fun d hd => ?_⟩, rfl⟩
            have hrev_le : D.reverse.scLE (eSc c₀) (eSc d) := (hscLE_rev c₀ d).mpr hd
            exact eSc.injective (hc_max (eSc d) hrev_le)
          · rintro ⟨c₀, ⟨hc₀, hc₀_min⟩, rfl⟩
            refine ⟨by rw [hsccs_rev]; exact Finset.mem_map.mpr ⟨c₀, hc₀, rfl⟩, fun d hd => ?_⟩
            have hle' : D.scLE (eSc.symm d) c₀ := by
              rw [← hscLE_rev, eSc.apply_symm_apply]; exact hd
            have heq := hc₀_min (eSc.symm d) hle'
            rw [← heq, eSc.apply_symm_apply]
        have hmin_rev : ∀ b : Quotient D.wcSetoid,
            minSccsOfWc D.reverse (eWc b) = (maxSccsOfWc D b).map eSc.toEmbedding := by
          intro b
          ext c
          simp only [maxSccsOfWc, minSccsOfWc, Finset.mem_filter, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨hc_in, hc_min⟩
            rw [hsccs_rev, Finset.mem_map] at hc_in
            obtain ⟨c₀, hc₀, rfl⟩ := hc_in
            refine ⟨c₀, ⟨hc₀, fun d hd => ?_⟩, rfl⟩
            have hrev_le : D.reverse.scLE (eSc d) (eSc c₀) := (hscLE_rev d c₀).mpr hd
            exact eSc.injective (hc_min (eSc d) hrev_le)
          · rintro ⟨c₀, ⟨hc₀, hc₀_max⟩, rfl⟩
            refine ⟨by rw [hsccs_rev]; exact Finset.mem_map.mpr ⟨c₀, hc₀, rfl⟩, fun d hd => ?_⟩
            have hle' : D.scLE c₀ (eSc.symm d) := by
              rw [← hscLE_rev, eSc.apply_symm_apply]; exact hd
            have heq := hc₀_max (eSc.symm d) hle'
            rw [← heq, eSc.apply_symm_apply]
        have hw_rev : (A.quotient D.reverse.wcSetoid
            (wcCongruence_of_respectsIntervals hResp_rev)).IsSyncWord w := by
          intro x y
          refine Quotient.inductionOn₂ x y (fun a b => ?_)
          rw [DetAuto.quotient_run, DetAuto.quotient_run]
          have heq := hw (Quotient.mk D.wcSetoid a) (Quotient.mk D.wcSetoid b)
          rw [DetAuto.quotient_run, DetAuto.quotient_run] at heq
          exact Quotient.sound ((D.wcEquiv_reverse _ _).mpr (Quotient.exact heq))
        have hge2_rev : ∀ b' : Quotient D.reverse.wcSetoid, 2 ≤ (sccsOfWc D.reverse b').card := by
          intro b'
          rw [← eWc.apply_symm_apply b', hsccs_rev, Finset.card_map]
          exact hge2 (eWc.symm b')
        have hp_min_rev : ∀ b' : Quotient D.reverse.wcSetoid,
            (maxSccsOfWc D.reverse (eWc b₁)).card ≤ (maxSccsOfWc D.reverse b').card ∧
            (maxSccsOfWc D.reverse (eWc b₁)).card ≤ (minSccsOfWc D.reverse b').card := by
          intro b'
          rw [← eWc.apply_symm_apply b', hmax_rev, hmax_rev, hmin_rev,
            Finset.card_map, Finset.card_map, Finset.card_map]
          have hfb := hb₁_min (eWc.symm b') (Finset.mem_univ _)
          dsimp only [f] at hfb
          rw [min_eq_right hmle] at hfb
          exact (le_min_iff.mp hfb).symm
        obtain ⟨v, hvlen, c_rev, hcv⟩ :=
          claim1_max_case A D.reverse hSC hResp_rev hw_rev (by rw [hcard_wc]; exact hwlen)
            hge2_rev (eWc b₁) hp_min_rev
        refine ⟨v, by rw [hcard_sc] at hvlen; exact hvlen, eSc.symm c_rev, fun q => ?_⟩
        rw [mem_sccFinset]
        have hmem := (mem_sccFinset D.reverse c_rev (A.run q v)).mp (hcv q)
        apply eSc.injective
        rw [eSc.apply_symm_apply]
        exact hmem

/-- **Flagship Theorem 3.2 (Grech–Kisielewicz, Unified for All `n ≥ 1`):** let `A` be a finite
strongly connected automaton respecting the intervals of an `scc-dense` directed graph `D` on `Q`,
and let `∼_wc` be the congruence induced by the weakly connected components of `D`. If the
quotient automaton `A / ∼_wc` satisfies the Černý conjecture, then `A` itself satisfies the exact
tight Černý conjecture (`∃ w, IsSyncWord A w ∧ w.length ≤ (|Q| - 1)²`). -/
theorem gk12_interval_digraph_cerny_quotient [Fintype Q]
    (A : DetAuto Q α) (D : Digraph Q)
    [Fintype (Quotient D.wcSetoid)]
    (hSC : A.StronglyConnected) (hDense : D.IsSccDense) (hResp : RespectsIntervals A D)
    (hQuot : (A.quotient D.wcSetoid (wcCongruence_of_respectsIntervals hResp)).SatisfiesCernyConjecture) :
    A.SatisfiesCernyConjecture := by
  classical
  intro hSync
  by_cases hNle1 : Fintype.card Q ≤ 1
  · have : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hNle1
    exact A.satisfiesCernyConjecture_of_subsingleton hSync
  · have hNpos : 0 < Fintype.card Q := by omega
    have : Nonempty Q := Fintype.card_pos_iff.mp hNpos
    let hwc := wcCongruence_of_respectsIntervals hResp
    let hsc := scCongruence_of_respectsIntervals hResp
    -- Case 0: some wc-component is a singleton vertex -> Proposition 1.1.
    by_cases hsingle_wc : ∃ q₀ : Q, ∀ y : Q, D.wcEquiv q₀ y → y = q₀
    · exact A.prop1_1_singleton_congruence hSC D.wcSetoid hwc hsingle_wc hQuot hSync
    · obtain ⟨w, hw, hwlen⟩ := hQuot (A.isSynchronizable_quotient D.wcSetoid hwc hSync)
      obtain ⟨v, hvlen, c, hcv⟩ := claim1_single_scc_word A D hSC hResp hw hwlen
      set N := Fintype.card Q
      set n := Fintype.card (Quotient D.scSetoid)
      have hnN : n ≤ N := Fintype.card_le_of_surjective (Quotient.mk D.scSetoid) Quotient.exists_rep
      -- Case 1: `n = N`, so every sc-component is a singleton and `v` already synchronizes `A`.
      by_cases hnEq : n = N
      · have hinj : Function.Injective (Quotient.mk D.scSetoid) := by
          have himg : (Finset.univ : Finset Q).image (Quotient.mk D.scSetoid) = Finset.univ := by
            ext u
            simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
            exact Quotient.exists_rep u
          have hceq : ((Finset.univ : Finset Q).image (Quotient.mk D.scSetoid)).card =
              (Finset.univ : Finset Q).card := by
            rw [himg, Finset.card_univ, Finset.card_univ]
            exact hnEq
          have hinjOn := Finset.injOn_of_card_image_eq hceq
          exact fun x y hxy => hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
        refine ⟨v, ?_, hvlen.trans (by rw [hnEq])⟩
        intro s t
        apply hinj
        rw [(mem_sccFinset D c _).mp (hcv s), (mem_sccFinset D c _).mp (hcv t)]
      · have hnlt : n < N := by omega
        -- Case 2: some sc-component is a singleton `{q₀}` -> drive `c` into `{q₀}` in `≤ n - 1`.
        by_cases hsingle_sc : ∃ c₀ : Quotient D.scSetoid, (sccFinset D c₀).card ≤ 1
        · obtain ⟨c₀, hc₀card⟩ := hsingle_sc
          let Asc := A.quotient D.scSetoid hsc
          have hSCsc : Asc.StronglyConnected := A.stronglyConnected_quotient D.scSetoid hsc hSC
          obtain ⟨v₀, hv₀, hv₀len⟩ := Asc.exists_word_run_eq_len_le (hSCsc c c₀)
          refine ⟨v ++ v₀, ?_, ?_⟩
          · intro s t
            have hmem : ∀ q : Q, A.run q (v ++ v₀) ∈ sccFinset D c₀ := by
              intro q
              rw [mem_sccFinset, DetAuto.run_append, ← DetAuto.quotient_run A D.scSetoid hsc,
                (mem_sccFinset D c _).mp (hcv q)]
              exact hv₀
            exact Finset.card_le_one.mp hc₀card _ (hmem s) _ (hmem t)
          · rw [List.length_append]
            have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨c⟩
            have hN1 : 1 ≤ N := by omega
            have hsq : (n - 1) ^ 2 + (n - 1) ≤ (N - 1) ^ 2 := by
              zify [hn1, hN1] at hnlt ⊢
              nlinarith
            omega
        · -- Case 3: every sc-component has size `≥ 2` -> unified `n ≥ 1` Černý family bound!
          push Not at hsingle_sc
          have hge2 : ∀ u : Quotient D.scSetoid, 2 ≤ (sccFinset D u).card := fun u => hsingle_sc u
          have hCgt1 : 1 < (sccFinset D c).card := by have := hge2 c; omega
          have hCF : IsCernyFamily A (sccFinset D c) (sccIntervals D) :=
            sccIntervals_isCernyFamily hDense hResp c
          obtain ⟨v', hv'len, hv'col⟩ := lemma3_1_cerny_family_collapse hSync hCgt1 hCF
          have hFcard : (sccIntervals D).card ≤ (N - 1) ^ 2 - (n - 1) ^ 2 :=
            card_sccIntervals_le_unified hDense hge2
          refine ⟨v ++ v', ?_, ?_⟩
          · intro s t
            have hcol_set : A.Collapses (sccFinset D c : Set Q) v' :=
              (A.collapses_iff_card_img_eq_one (sccFinset_nonempty D c) v').mpr hv'col
            rw [DetAuto.run_append, DetAuto.run_append]
            exact hcol_set _ (hcv s) _ (hcv t)
          · rw [List.length_append]
            have hsq_le : (n - 1) ^ 2 ≤ (N - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega

end Theorem32

/-! ## Section 2: Corollaries 4.1 and 4.2 (Orientable, Unique-Return Refutation, Disjoint Cycles) -/

section Corollaries41And42

variable {Q α : Type*}

/-- **Corollary 4.1 (Grech–Kisielewicz):** if a finite strongly connected automaton `A` respects
the intervals of a weakly connected `scc-dense` directed graph `D`, then `A` satisfies the exact
tight Černý conjecture. -/
theorem corollary4_1_weakly_connected_sccDense [Fintype Q]
    (A : DetAuto Q α) (D : Digraph Q)
    (hSC : A.StronglyConnected) (hWC : ∀ x y : Q, D.wcEquiv x y)
    (hDense : D.IsSccDense) (hResp : RespectsIntervals A D) :
    A.SatisfiesCernyConjecture := by
  classical
  have : Subsingleton (Quotient D.wcSetoid) :=
    ⟨fun a b => Quotient.inductionOn₂ a b (fun x y => Quotient.sound (hWC x y))⟩
  exact gk12_interval_digraph_cerny_quotient A D hSC hDense hResp
    (DetAuto.satisfiesCernyConjecture_of_subsingleton _)

/-- Forward walk of `k` edges starting at `a` on `cycleDigraph n`:
`[a, (a+1) % n, ..., (a+k) % n]`. -/
def cycleWalk (n : ℕ) (hn : 1 ≤ n) (a : Fin n) : ℕ → List (Fin n)
  | 0 => [a]
  | k + 1 => a :: cycleWalk n hn ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ k

/-- `cycleWalk` is always a valid directed path in `cycleDigraph n`. -/
theorem cycleWalk_isPath {n : ℕ} (hn : 1 ≤ n) (a : Fin n) (k : ℕ) :
    (cycleDigraph n hn).IsPath (cycleWalk n hn a k) := by
  induction k generalizing a with
  | zero => exact IsPath.single a
  | succ k ih =>
    cases k with
    | zero =>
      exact IsPath.cons (by simp [cycleDigraph]) (IsPath.single _)
    | succ k' =>
      exact IsPath.cons (by simp [cycleDigraph]) (ih _)

/-- Head of `cycleWalk n hn a k` is `some a`. -/
theorem cycleWalk_head? {n : ℕ} (hn : 1 ≤ n) (a : Fin n) (k : ℕ) :
    (cycleWalk n hn a k).head? = some a := by
  cases k <;> rfl

/-- Last vertex of `cycleWalk n hn a k` is `some ((a + k) % n)`. -/
theorem cycleWalk_getLast? {n : ℕ} (hn : 1 ≤ n) (a : Fin n) (k : ℕ) :
    (cycleWalk n hn a k).getLast? = some ⟨(a.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing a with
  | zero =>
    simp [cycleWalk, Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    have hne : cycleWalk n hn ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ k ≠ [] :=
      isPath_ne_nil (cycleWalk_isPath hn _ k)
    simp only [cycleWalk]
    rw [List.getLast?_cons_of_ne_nil hne, ih]
    congr 1
    apply Fin.ext
    have h1 : a.val + 1 + k = a.val + (k + 1) := by omega
    simp only [Nat.mod_add_mod, h1]

/-- Exact vertex membership characterization of `cycleWalk n hn a k`. -/
theorem mem_cycleWalk_iff {n : ℕ} (hn : 1 ≤ n) (a z : Fin n) (k : ℕ) :
    z ∈ cycleWalk n hn a k ↔ ∃ j ≤ k, z.val = (a.val + j) % n := by
  induction k generalizing a with
  | zero =>
    simp only [cycleWalk, List.mem_singleton, Nat.le_zero, exists_eq_left, Nat.add_zero,
      Nat.mod_eq_of_lt a.isLt, Fin.ext_iff]
  | succ k ih =>
    simp only [cycleWalk, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, hzv⟩)
      · exact ⟨0, Nat.zero_le _, by simp [Nat.mod_eq_of_lt z.isLt]⟩
      · refine ⟨j + 1, by omega, ?_⟩
        have h1 : a.val + 1 + j = a.val + (j + 1) := by omega
        simpa only [Nat.mod_add_mod, h1] using hzv
    · rintro ⟨j, hj, hzv⟩
      cases j with
      | zero =>
        left
        apply Fin.ext
        simpa [Nat.mod_eq_of_lt a.isLt] using hzv
      | succ j' =>
        right
        refine ⟨j', by omega, ?_⟩
        have h1 : a.val + 1 + j' = a.val + (j' + 1) := by omega
        simpa only [Nat.mod_add_mod, h1] using hzv

/-- Exact characterization of `internalVerts (cycleWalk n hn a k)` for `1 ≤ k < n`. -/
theorem mem_internalVerts_cycleWalk_iff {n : ℕ} (hn : 1 ≤ n) (a z : Fin n) (k : ℕ) :
    z ∈ internalVerts (cycleWalk n hn a k) ↔ ∃ j, 1 ≤ j ∧ j < k ∧ z.val = (a.val + j) % n := by
  cases k with
  | zero => simp [cycleWalk]
  | succ k' =>
    cases k' with
    | zero => simp [cycleWalk]
    | succ k'' =>
      have hdrop : ∀ (b : Fin n) (m : ℕ),
          (cycleWalk n hn b (m + 1)).dropLast = cycleWalk n hn b m := by
        intro b m
        induction m generalizing b with
        | zero => rfl
        | succ m ih =>
          have hne : cycleWalk n hn ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (m + 1) ≠ [] :=
            isPath_ne_nil (cycleWalk_isPath hn _ _)
          show (b :: cycleWalk n hn ⟨(b.val + 1) % n, _⟩ (m + 1)).dropLast =
            b :: cycleWalk n hn ⟨(b.val + 1) % n, _⟩ m
          rw [List.dropLast_cons_of_ne_nil hne, ih]
      have hEq_int : internalVerts (cycleWalk n hn a (k'' + 2)) =
          cycleWalk n hn ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ k'' := by
        unfold internalVerts
        show (cycleWalk n hn ⟨(a.val + 1) % n, _⟩ (k'' + 1)).dropLast = _
        exact hdrop _ k''
      rw [hEq_int, mem_cycleWalk_iff]
      constructor
      · rintro ⟨j, hj, hzv⟩
        refine ⟨j + 1, by omega, by omega, ?_⟩
        have h1 : a.val + 1 + j = a.val + (j + 1) := by omega
        simpa only [Nat.mod_add_mod, h1] using hzv
      · rintro ⟨j, hj1, hjlt, hzv⟩
        refine ⟨j - 1, by omega, ?_⟩
        have h1 : a.val + 1 + (j - 1) = a.val + j := by omega
        simpa only [Nat.mod_add_mod, h1] using hzv

private theorem cycle_mod_inj {n a i j : ℕ} (ha : a < n) (hi : i < n) (hj : j < n)
    (heq : (a + i) % n = (a + j) % n) : i = j := by
  have hmod_lt : ∀ u : ℕ, u < n → (a + u) % n = if a + u < n then a + u else a + u - n := by
    intro u hu
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod_lt i hi, hmod_lt j hj] at heq
  split_ifs at heq <;> omega

/-- Every simple directed cycle `cycleDigraph n` (`n ≥ 1`) is `scc-dense`. -/
theorem cycleDigraph_isSccDense {n : ℕ} (hn : 1 ≤ n) : (cycleDigraph n hn).IsSccDense := by
  intro x y z _ _
  by_cases hxy : x = y
  · subst hxy
    exact Or.inl (((cycleDigraph n hn).mem_interval_self_iff x z).mpr (cycleDigraph_scEquiv hn x z))
  · let dxy := (y.val + n - x.val) % n
    let dxz := (z.val + n - x.val) % n
    have hdxy_lt : dxy < n := Nat.mod_lt _ (by omega)
    have hdxz_lt : dxz < n := Nat.mod_lt _ (by omega)
    have hmod_add : ∀ a b : Fin n, (a.val + (b.val + n - a.val) % n) % n = b.val := by
      intro a b
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : a.val + (b.val + n - a.val) = b.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hdist_pos : ∀ a b : Fin n, a ≠ b → 0 < (b.val + n - a.val) % n := by
      intro a b hab
      by_contra h0
      have hz0 : (b.val + n - a.val) % n = 0 := by omega
      have h1 := hmod_add a b
      rw [hz0, Nat.add_zero, Nat.mod_eq_of_lt a.isLt] at h1
      exact hab (Fin.ext h1)
    have hdxy_pos : 0 < dxy := hdist_pos x y hxy
    have hwalk_sing : ∀ (a b : Fin n), a ≠ b →
        (cycleDigraph n hn).IsSingularPath a b (cycleWalk n hn a ((b.val + n - a.val) % n)) := by
      intro a b hab
      set d := (b.val + n - a.val) % n
      have hd_lt : d < n := Nat.mod_lt _ (by omega)
      have hmod_b : (a.val + d) % n = b.val := hmod_add a b
      refine ⟨cycleWalk_isPath hn a d, cycleWalk_head? hn a d, ?_, ?_, ?_⟩
      · rw [cycleWalk_getLast?]; exact congrArg some (Fin.ext hmod_b)
      · rw [mem_internalVerts_cycleWalk_iff]
        rintro ⟨j, hj1, hjlt, haj⟩
        have hEq : (a.val + j) % n = (a.val + 0) % n := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]; exact haj.symm
        have hj0 := cycle_mod_inj a.isLt (by omega) (by omega) hEq
        omega
      · rw [mem_internalVerts_cycleWalk_iff]
        rintro ⟨j, hj1, hjlt, hbj⟩
        have hEq : (a.val + j) % n = (a.val + d) % n := hbj.symm.trans hmod_b.symm
        have hjd := cycle_mod_inj a.isLt (by omega) hd_lt hEq
        omega
    have hmod_z : (x.val + dxz) % n = z.val := hmod_add x z
    by_cases hle : dxz ≤ dxy
    · left
      refine ⟨cycleWalk n hn x dxy, hwalk_sing x y hxy, ?_⟩
      exact (mem_cycleWalk_iff hn x z dxy).mpr ⟨dxz, hle, hmod_z.symm⟩
    · right
      set dyx := (x.val + n - y.val) % n
      have hdyx_pos : 0 < dyx := hdist_pos y x (Ne.symm hxy)
      have hdyx_lt : dyx < n := Nat.mod_lt _ (by omega)
      have hsum_d : dxy + dyx = n := by
        have hmod0 : (dxy + dyx) % n = 0 := by
          dsimp only [dxy, dyx]
          rw [← Nat.add_mod]
          have h2 : (y.val + n - x.val) + (x.val + n - y.val) = 2 * n := by omega
          rw [h2, Nat.mul_mod_left]
        have hlt2n : dxy + dyx < 2 * n := by omega
        by_cases hlt : dxy + dyx < n
        · rw [Nat.mod_eq_of_lt hlt] at hmod0; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod0; omega
      refine ⟨cycleWalk n hn y dyx, hwalk_sing y x (Ne.symm hxy), ?_⟩
      refine (mem_cycleWalk_iff hn y z dyx).mpr ⟨dxz - dxy, by omega, ?_⟩
      have hmod_y : (x.val + dxy) % n = y.val := hmod_add x y
      rw [← hmod_y, Nat.mod_add_mod, Nat.add_assoc]
      have hEq : dxy + (dxz - dxy) = dxz := by omega
      rw [hEq, hmod_z]

/-- **Eppstein (1990) Orientable / Circular Automata (from Corollary 4.1):** every finite strongly
connected automaton on `Fin n` respecting intervals of the simple directed cycle `cycleDigraph n`
satisfies the exact tight Černý conjecture. -/
theorem corollary4_1_eppstein_cycle {n : ℕ} (hn : 1 ≤ n) (A : DetAuto (Fin n) α)
    (hSC : A.StronglyConnected) (hResp : RespectsIntervals A (cycleDigraph n hn)) :
    A.SatisfiesCernyConjecture :=
  corollary4_1_weakly_connected_sccDense A (cycleDigraph n hn) hSC
    (fun x y => wcEquiv_of_scEquiv (cycleDigraph_scEquiv hn x y))
    (cycleDigraph_isSccDense hn) hResp

/-! ### Corollary 4.2 Refutation (Bidirectional 3-Path) and Disjoint-Simple-Cycle Repair -/

/-- The 3-vertex bidirectional path `0 ↔ 1 ↔ 2` refuting the published unique-return-path
characterization in Section 4 (Corollary 4.2). -/
def bidiPath3 : Digraph (Fin 3) where
  edge x y :=
    (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
    (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1)

private theorem bidiPath3_unique_01 (p : List (Fin 3))
    (hp : bidiPath3.IsSingularPath ⟨0, by omega⟩ ⟨1, by omega⟩ p) :
    p = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
  obtain ⟨hpath, hh, hl, h0not, h1not⟩ := hp
  cases hpath with
  | single x =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (hh.symm.trans hl) (by decide)
  | @cons x y rest hxy hrest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    rcases hh with rfl
    have hy1 : y = ⟨1, by omega⟩ := by
      fin_cases y <;> simp [bidiPath3] at hxy ⊢
    rcases hy1 with rfl
    cases rest with
    | nil => rfl
    | cons z r =>
      exfalso
      apply h1not
      simp [internalVerts, List.dropLast_cons_of_ne_nil]

private theorem bidiPath3_unique_10 (p : List (Fin 3))
    (hp : bidiPath3.IsSingularPath ⟨1, by omega⟩ ⟨0, by omega⟩ p) :
    p = [⟨1, by omega⟩, ⟨0, by omega⟩] := by
  obtain ⟨hpath, hh, hl, h1not, h0not⟩ := hp
  cases hpath with
  | single x =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (hh.symm.trans hl) (by decide)
  | @cons x y rest hxy hrest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    rcases hh with rfl
    have hy02 : y = ⟨0, by omega⟩ ∨ y = ⟨2, by omega⟩ := by
      fin_cases y <;> simp [bidiPath3] at hxy ⊢
    rcases hy02 with rfl | rfl
    · cases rest with
      | nil => rfl
      | cons z r =>
        exfalso
        apply h0not
        simp [internalVerts, List.dropLast_cons_of_ne_nil]
    · exfalso
      cases hrest with
      | single _ => simp [List.getLast?_cons_cons] at hl
      | @cons _ z r h2z hrest2 =>
        have hz1 : z = ⟨1, by omega⟩ := by
          fin_cases z <;> simp [bidiPath3] at h2z ⊢
        rcases hz1 with rfl
        cases r with
        | nil => simp [List.getLast?_cons_cons] at hl
        | cons w r' =>
          apply h1not
          simp [internalVerts, List.dropLast_cons_of_ne_nil]

private theorem bidiPath3_unique_12 (p : List (Fin 3))
    (hp : bidiPath3.IsSingularPath ⟨1, by omega⟩ ⟨2, by omega⟩ p) :
    p = [⟨1, by omega⟩, ⟨2, by omega⟩] := by
  obtain ⟨hpath, hh, hl, h1not, h2not⟩ := hp
  cases hpath with
  | single x =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (hh.symm.trans hl) (by decide)
  | @cons x y rest hxy hrest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    rcases hh with rfl
    have hy02 : y = ⟨0, by omega⟩ ∨ y = ⟨2, by omega⟩ := by
      fin_cases y <;> simp [bidiPath3] at hxy ⊢
    rcases hy02 with rfl | rfl
    · exfalso
      cases hrest with
      | single _ => simp [List.getLast?_cons_cons] at hl
      | @cons _ z r h0z hrest2 =>
        have hz1 : z = ⟨1, by omega⟩ := by
          fin_cases z <;> simp [bidiPath3] at h0z ⊢
        rcases hz1 with rfl
        cases r with
        | nil => simp [List.getLast?_cons_cons] at hl
        | cons w r' =>
          apply h1not
          simp [internalVerts, List.dropLast_cons_of_ne_nil]
    · cases rest with
      | nil => rfl
      | cons z r =>
        exfalso
        apply h2not
        simp [internalVerts, List.dropLast_cons_of_ne_nil]

private theorem bidiPath3_unique_21 (p : List (Fin 3))
    (hp : bidiPath3.IsSingularPath ⟨2, by omega⟩ ⟨1, by omega⟩ p) :
    p = [⟨2, by omega⟩, ⟨1, by omega⟩] := by
  obtain ⟨hpath, hh, hl, h2not, h1not⟩ := hp
  cases hpath with
  | single x =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (hh.symm.trans hl) (by decide)
  | @cons x y rest hxy hrest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    rcases hh with rfl
    have hy1 : y = ⟨1, by omega⟩ := by
      fin_cases y <;> simp [bidiPath3] at hxy ⊢
    rcases hy1 with rfl
    cases rest with
    | nil => rfl
    | cons z r =>
      exfalso
      apply h1not
      simp [internalVerts, List.dropLast_cons_of_ne_nil]

private theorem bidiPath3_unique_02 (p : List (Fin 3))
    (hp : bidiPath3.IsSingularPath ⟨0, by omega⟩ ⟨2, by omega⟩ p) :
    p = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by
  obtain ⟨hpath, hh, hl, h0not, h2not⟩ := hp
  cases hpath with
  | single x =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (hh.symm.trans hl) (by decide)
  | @cons x y rest hxy hrest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    rcases hh with rfl
    have hy1 : y = ⟨1, by omega⟩ := by fin_cases y <;> simp [bidiPath3] at hxy ⊢
    rcases hy1 with rfl
    cases hrest with
    | single _ => simp [List.getLast?_cons_cons] at hl
    | @cons _ z r h1z hrest2 =>
      have hz02 : z = ⟨0, by omega⟩ ∨ z = ⟨2, by omega⟩ := by
        fin_cases z <;> simp [bidiPath3] at h1z ⊢
      rcases hz02 with rfl | rfl
      · exfalso
        cases r with
        | nil => simp [List.getLast?_cons_cons] at hl
        | cons w r' =>
          apply h0not
          simp [internalVerts, List.dropLast_cons_of_ne_nil]
      · cases r with
        | nil => rfl
        | cons w r' =>
          exfalso
          apply h2not
          simp [internalVerts, List.dropLast_cons_of_ne_nil]

private theorem bidiPath3_unique_20 (p : List (Fin 3))
    (hp : bidiPath3.IsSingularPath ⟨2, by omega⟩ ⟨0, by omega⟩ p) :
    p = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := by
  obtain ⟨hpath, hh, hl, h2not, h0not⟩ := hp
  cases hpath with
  | single x =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (hh.symm.trans hl) (by decide)
  | @cons x y rest hxy hrest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    rcases hh with rfl
    have hy1 : y = ⟨1, by omega⟩ := by fin_cases y <;> simp [bidiPath3] at hxy ⊢
    rcases hy1 with rfl
    cases hrest with
    | single _ => simp [List.getLast?_cons_cons] at hl
    | @cons _ z r h1z hrest2 =>
      have hz02 : z = ⟨0, by omega⟩ ∨ z = ⟨2, by omega⟩ := by
        fin_cases z <;> simp [bidiPath3] at h1z ⊢
      rcases hz02 with rfl | rfl
      · cases r with
        | nil => rfl
        | cons w r' =>
          exfalso
          apply h0not
          simp [internalVerts, List.dropLast_cons_of_ne_nil]
      · exfalso
        cases r with
        | nil => simp [List.getLast?_cons_cons] at hl
        | cons w r' =>
          apply h2not
          simp [internalVerts, List.dropLast_cons_of_ne_nil]

/-- **Refutation of the Published Unique-Return-Path Claim (Section 4):** `bidiPath3` (`0 ↔ 1 ↔ 2`)
has a unique singular path (and unique singular return path) between every ordered pair `x ≠ y`,
yet cycles `(0, 1, 0)` and `(1, 2, 1)` share vertex `1`, vertex `1` is a check-point for `(0, 2)`,
and `bidiPath3` is NOT `scc-dense`. -/
theorem corollary4_2_unique_return_path_refutation :
    (∀ x y : Fin 3, x ≠ y → ∃! p : List (Fin 3), bidiPath3.IsSingularPath x y p) ∧
    (bidiPath3.edge ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ bidiPath3.edge ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
     bidiPath3.edge ⟨1, by omega⟩ ⟨2, by omega⟩ ∧ bidiPath3.edge ⟨2, by omega⟩ ⟨1, by omega⟩) ∧
    bidiPath3.IsCheckPoint ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
    ¬ bidiPath3.IsSccDense := by
  have h01 : bidiPath3.edge ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [bidiPath3]
  have h10 : bidiPath3.edge ⟨1, by omega⟩ ⟨0, by omega⟩ := by simp [bidiPath3]
  have h12 : bidiPath3.edge ⟨1, by omega⟩ ⟨2, by omega⟩ := by simp [bidiPath3]
  have h21 : bidiPath3.edge ⟨2, by omega⟩ ⟨1, by omega⟩ := by simp [bidiPath3]
  have huniq : ∀ x y : Fin 3, x ≠ y → ∃! p : List (Fin 3), bidiPath3.IsSingularPath x y p := by
    intro x y hne
    fin_cases x <;> fin_cases y
    · exact absurd rfl hne
    · exact ⟨[⟨0, by omega⟩, ⟨1, by omega⟩],
        ⟨IsPath.cons h01 (IsPath.single _), rfl, rfl, by simp, by simp⟩, bidiPath3_unique_01⟩
    · exact ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩],
        ⟨IsPath.cons h01 (IsPath.cons h12 (IsPath.single _)), rfl, rfl,
          by simp [internalVerts], by simp [internalVerts]⟩, bidiPath3_unique_02⟩
    · exact ⟨[⟨1, by omega⟩, ⟨0, by omega⟩],
        ⟨IsPath.cons h10 (IsPath.single _), rfl, rfl, by simp, by simp⟩, bidiPath3_unique_10⟩
    · exact absurd rfl hne
    · exact ⟨[⟨1, by omega⟩, ⟨2, by omega⟩],
        ⟨IsPath.cons h12 (IsPath.single _), rfl, rfl, by simp, by simp⟩, bidiPath3_unique_12⟩
    · exact ⟨[⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩],
        ⟨IsPath.cons h21 (IsPath.cons h10 (IsPath.single _)), rfl, rfl,
          by simp [internalVerts], by simp [internalVerts]⟩, bidiPath3_unique_20⟩
    · exact ⟨[⟨2, by omega⟩, ⟨1, by omega⟩],
        ⟨IsPath.cons h21 (IsPath.single _), rfl, rfl, by simp, by simp⟩, bidiPath3_unique_21⟩
    · exact absurd rfl hne
  have hsc01 : bidiPath3.scEquiv ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    ⟨bidiPath3.reaches_of_edge h01, bidiPath3.reaches_of_edge h10⟩
  have hsc12 : bidiPath3.scEquiv ⟨1, by omega⟩ ⟨2, by omega⟩ :=
    ⟨bidiPath3.reaches_of_edge h12, bidiPath3.reaches_of_edge h21⟩
  have hsc02 : bidiPath3.scEquiv ⟨0, by omega⟩ ⟨2, by omega⟩ :=
    bidiPath3.scEquiv_equivalence.trans hsc01 hsc12
  have hcp : bidiPath3.IsCheckPoint ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    refine ⟨hsc02, hsc01, by decide, by decide, ?_, ?_⟩
    · rintro ⟨p, hp, hh, hl, h1not⟩
      obtain ⟨q, hq, hqsub⟩ := exists_singular_subpath hp hh hl
      rw [bidiPath3_unique_02 q hq] at hqsub
      exact h1not (hqsub ⟨1, by omega⟩ (by simp))
    · rintro ⟨p, hp, hh, hl, h1not⟩
      obtain ⟨q, hq, hqsub⟩ := exists_singular_subpath hp hh hl
      rw [bidiPath3_unique_20 q hq] at hqsub
      exact h1not (hqsub ⟨1, by omega⟩ (by simp))
  have hnotDense : ¬ bidiPath3.IsSccDense := fun hd =>
    (bidiPath3.lemma2_3_sccDense_iff_no_checkPoint.mp hd) _ _ _ hcp
  exact ⟨huniq, ⟨h01, h10, h12, h21⟩, hcp, hnotDense⟩

/-- **Disjoint-Simple-Cycle Digraphs (Repaired Corollary 4.2 Class):** a digraph `D` whose every
nontrivial sc-component has out-degree at most `1` (ignoring self-loops), i.e., every nontrivial
sc-component is a simple directed cycle and distinct cycles are vertex-disjoint with acyclic
inter-cycle edges inducing a partial order on cycles. -/
def IsDisjointCycleDigraph (D : Digraph Q) : Prop :=
  ∀ u v₁ v₂ : Q, D.scEquiv u v₁ → D.scEquiv u v₂ →
    u ≠ v₁ → u ≠ v₂ → D.edge u v₁ → D.edge u v₂ → v₁ = v₂

/-- Every `cycleDigraph n` (`n ≥ 1`) is a disjoint-simple-cycle digraph. -/
theorem cycleDigraph_isDisjointCycleDigraph {n : ℕ} (hn : 1 ≤ n) :
    IsDisjointCycleDigraph (cycleDigraph n hn) := by
  intro u v₁ v₂ _ _ _ _ h1 h2
  exact Fin.ext (h1.trans h2.symm)

private theorem path_in_scc_of_endpoints {D : Digraph Q} {x y : Q} {p : List Q}
    (hxy : D.scEquiv x y) (hp : D.IsPath p) (hh : p.head? = some x) (hl : p.getLast? = some y)
    {v : Q} (hv : v ∈ p) : D.scEquiv x v := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hh₁, hl₁, hh₂, hl₂, _, _⟩ := isPath_split_first hp hv
  have hxv : D.Reaches x v := ⟨p₁, hp₁, hh₁.trans hh, hl₁⟩
  have hvy : D.Reaches v y := ⟨p₂, hp₂, hh₂, hl₂.trans hl⟩
  exact ⟨hxv, D.reaches_trans hvy hxy.2⟩

/-- Every disjoint-simple-cycle digraph is `scc-dense`. -/
theorem isSccDense_of_isDisjointCycleDigraph {D : Digraph Q} (hDC : IsDisjointCycleDigraph D) :
    D.IsSccDense := by
  classical
  intro x y z hxy hxz
  by_cases hxy_eq : x = y
  · subst hxy_eq
    exact Or.inl ((D.mem_interval_self_iff x z).mpr hxz)
  by_cases hzx : z = x
  · subst hzx
    exact Or.inl ((D.left_mem_interval_iff z y).mpr hxy.1)
  by_cases hzy : z = y
  · subst hzy
    exact Or.inl ((D.right_mem_interval_iff x z).mpr hxy.1)
  -- Every vertex `u` in `x`'s sc-component has a unique non-self out-neighbor `next u` in the component.
  have hex_next : ∀ u : Q, D.scEquiv x u → ∃ v : Q, D.scEquiv x v ∧ u ≠ v ∧ D.edge u v := by
    intro u hu
    have hother : ∃ w : Q, D.scEquiv x w ∧ u ≠ w := by
      by_cases hux : u = x
      · exact ⟨y, hxy, hux ▸ hxy_eq⟩
      · exact ⟨x, D.scEquiv_equivalence.refl x, hux⟩
    obtain ⟨w, hw, huw⟩ := hother
    have hreach : D.Reaches u w := D.reaches_trans hu.2 hw.1
    obtain ⟨p, hp, hh, hl⟩ := hreach
    obtain ⟨q, ⟨hq, hhq, hlq, hunot, _⟩, _⟩ := exists_singular_subpath hp hh hl
    cases hq with
    | single a =>
      simp only [List.head?_cons, Option.some.injEq] at hhq
      simp only [List.getLast?_singleton, Option.some.injEq] at hlq
      exact absurd (hhq.symm.trans hlq) huw
    | @cons a b r hab hr =>
      simp only [List.head?_cons, Option.some.injEq] at hhq
      rcases hhq with rfl
      have hsc_b : D.scEquiv x b := by
        have haw_sc : D.scEquiv a w := D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hu) hw
        exact D.scEquiv_equivalence.trans hu
          (path_in_scc_of_endpoints haw_sc (IsPath.cons hab hr) rfl hlq (by simp))
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        cases r with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlq
          exact huw hlq
        | cons c s =>
          exact hunot (by simp [internalVerts, List.dropLast_cons_of_ne_nil])
      exact ⟨b, hsc_b, hab_ne, hab⟩
  let next : Q → Q := fun u =>
    if h : D.scEquiv x u then Classical.choose (hex_next u h) else u
  have hnext_spec : ∀ u : Q, D.scEquiv x u →
      D.scEquiv x (next u) ∧ u ≠ next u ∧ D.edge u (next u) := by
    intro u hu
    dsimp only [next]
    split_ifs
    exact Classical.choose_spec (hex_next u hu)
  have hnext_uniq : ∀ u v : Q, D.scEquiv x u → D.scEquiv x v → u ≠ v → D.edge u v →
      v = next u := by
    intro u v hu hv huv hedge
    have hns := hnext_spec u hu
    exact hDC u v (next u)
      (D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hu) hv)
      (D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hu) hns.1)
      huv hns.2.1 hedge hns.2.2
  have hiter_sc : ∀ (u : Q), D.scEquiv x u → ∀ k : ℕ, D.scEquiv x (next^[k] u) := by
    intro u hu k
    induction k with
    | zero => exact hu
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hnext_spec _ ih).1
  -- Every reachability in `x`'s sc-component is realized by iterating `next`.
  have hreach_iter : ∀ (u v : Q), D.scEquiv x u → D.scEquiv x v → u ≠ v →
      ∃ k : ℕ, 0 < k ∧ next^[k] u = v := by
    intro u v hu hv huv
    obtain ⟨p, hp, hh, hl⟩ := D.reaches_trans hu.2 hv.1
    have hall : ∀ w ∈ p, D.scEquiv x w := fun w hw =>
      D.scEquiv_equivalence.trans hu
        (path_in_scc_of_endpoints
          (D.scEquiv_equivalence.trans (D.scEquiv_equivalence.symm hu) hv) hp hh hl hw)
    have hwalk : ∀ (p : List Q) (a b : Q), D.IsPath p → p.head? = some a → p.getLast? = some b →
        (∀ w ∈ p, D.scEquiv x w) → ∃ k : ℕ, next^[k] a = b := by
      intro p
      induction p with
      | nil => intro _ _ hp; exact absurd rfl (isPath_ne_nil hp)
      | cons a r ih =>
        intro a' b hp hh hl hall'
        simp only [List.head?_cons, Option.some.injEq] at hh
        rcases hh with rfl
        cases r with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          exact ⟨0, hl⟩
        | cons c s =>
          cases hp with
          | cons hac hrest =>
            have hl' : (c :: s).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
            obtain ⟨k, hk⟩ := ih c b hrest rfl hl' (fun w hw => hall' w (List.mem_cons_of_mem a hw))
            by_cases hca : a = c
            · subst hca; exact ⟨k, hk⟩
            · have hcnext : c = next a := hnext_uniq a c (hall' a (by simp))
                (hall' c (by simp)) hca hac
              exact ⟨k + 1, by rw [Function.iterate_succ_apply, ← hcnext, hk]⟩
    obtain ⟨k, hk⟩ := hwalk p u v hp hh hl hall
    refine ⟨k, ?_, hk⟩
    cases k with
    | zero => exact absurd hk huv
    | succ _ => omega
  -- Construct an explicit `next`-walk list with exact vertex and internal-vertex characterization.
  let mkWalk : Q → ℕ → List Q := fun a k =>
    (List.range (k + 1)).map (fun j => next^[j] a)
  have hmkWalk_sing : ∀ (u v : Q) (k : ℕ), D.scEquiv x u → 0 < k → next^[k] u = v →
      (∀ j, 0 < j → j < k → next^[j] u ≠ u ∧ next^[j] u ≠ v) →
      D.IsSingularPath u v (mkWalk u k) := by
    intro u v k hu hkpos hkv hmin
    have hpath : ∀ (a : Q) (m : ℕ), D.scEquiv x a → D.IsPath (mkWalk a m) := by
      intro a m
      induction m generalizing a with
      | zero => intro _; exact IsPath.single a
      | succ m ih =>
        intro ha
        have hcons : mkWalk a (m + 1) = a :: mkWalk (next a) m := by
          simp only [mkWalk, List.range_succ_eq_map, List.map_cons, List.map_map,
            Function.iterate_zero_apply]
          congr 1
        rw [hcons]
        have hih := ih (next a) (hnext_spec a ha).1
        cases hm_eq : mkWalk (next a) m with
        | nil => simp [mkWalk] at hm_eq
        | cons b s =>
          have hb : b = next a := by
            have := congrArg List.head? hm_eq
            simp [mkWalk, List.range_succ_eq_map] at this
            exact this.symm
          subst hb
          rw [hm_eq] at hih
          exact IsPath.cons (hnext_spec a ha).2.2 hih
    have hhead : (mkWalk u k).head? = some u := by
      simp [mkWalk, List.range_succ_eq_map]
    have hlast : (mkWalk u k).getLast? = some v := by
      simp only [mkWalk, List.range_succ, List.map_append, List.map_singleton,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, hkv]
    have hint_eq : internalVerts (mkWalk u k) =
        ((List.range (k - 1)).map (fun j => next^[j + 1] u)) := by
      unfold internalVerts
      cases k with
      | zero => omega
      | succ k' =>
        have htail : (mkWalk u (k' + 1)).tail =
            (List.range (k' + 1)).map (fun j => next^[j + 1] u) := by
          simp only [mkWalk, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
          rfl
        rw [htail, Nat.add_sub_cancel, List.range_succ, List.map_append, List.map_singleton,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.append_nil]
    refine ⟨hpath u k hu, hhead, hlast, ?_, ?_⟩
    · rw [hint_eq, List.mem_map]
      rintro ⟨j, hj, hju⟩
      rw [List.mem_range] at hj
      exact (hmin (j + 1) (by omega) (by omega)).1 hju
    · rw [hint_eq, List.mem_map]
      rintro ⟨j, hj, hjv⟩
      rw [List.mem_range] at hj
      exact (hmin (j + 1) (by omega) (by omega)).2 hjv
  -- Take minimal positive exponents `a` (`next^[a] x = y`), `b` (`next^[b] x = z`), `c` (`next^[c] y = x`).
  have hexA : ∃ k : ℕ, 0 < k ∧ next^[k] x = y :=
    hreach_iter x y (D.scEquiv_equivalence.refl x) hxy hxy_eq
  have hexB : ∃ k : ℕ, 0 < k ∧ next^[k] x = z :=
    hreach_iter x z (D.scEquiv_equivalence.refl x) hxz (Ne.symm hzx)
  have hexC : ∃ k : ℕ, 0 < k ∧ next^[k] y = x :=
    hreach_iter y x hxy (D.scEquiv_equivalence.refl x) (Ne.symm hxy_eq)
  set a := Nat.find hexA
  set b := Nat.find hexB
  set c := Nat.find hexC
  obtain ⟨hapos, hax⟩ := Nat.find_spec hexA
  obtain ⟨hbpos, hbx⟩ := Nat.find_spec hexB
  obtain ⟨hcpos, hcy⟩ := Nat.find_spec hexC
  have hax' : next^[a] x = y := hax
  have hbx' : next^[b] x = z := hbx
  have hab_ne : a ≠ b := fun h => hzy (hbx'.symm.trans (h ▸ hax'))
  have hmin_a : ∀ j, 0 < j → j < a → next^[j] x ≠ x ∧ next^[j] x ≠ y := by
    intro j hj1 hjlt
    refine ⟨fun hjx => ?_, fun hjy => Nat.find_min hexA hjlt ⟨hj1, hjy⟩⟩
    have hshort : next^[a - j] x = y := by
      have h1 : next^[a - j] (next^[j] x) = next^[a] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hjlt)]
      rw [hjx] at h1
      exact h1.trans hax
    exact Nat.find_min hexA (by omega : a - j < a) ⟨by omega, hshort⟩
  have hmin_c : ∀ j, 0 < j → j < c → next^[j] y ≠ y ∧ next^[j] y ≠ x := by
    intro j hj1 hjlt
    refine ⟨fun hjy => ?_, fun hjx => Nat.find_min hexC hjlt ⟨hj1, hjx⟩⟩
    have hshort : next^[c - j] y = x := by
      have h1 : next^[c - j] (next^[j] y) = next^[c] y := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hjlt)]
      rw [hjy] at h1
      exact h1.trans hcy
    exact Nat.find_min hexC (by omega : c - j < c) ⟨by omega, hshort⟩
  rcases lt_or_gt_of_ne hab_ne with halt | hblt
  · -- `a < b`: `z = next^[b - a] y` with `0 < b - a < c`, so `z ∈ [y, x]`.
    have hba_lt_c : b - a < c := by
      by_contra hge
      have hle : c ≤ b - a := by omega
      have hloop : next^[a + c] x = x := by
        rw [Nat.add_comm, Function.iterate_add_apply, hax, hcy]
      have hrem : next^[b - (a + c)] x = z := by
        have h1 : next^[b - (a + c)] (next^[a + c] x) = next^[b] x := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
        rw [hloop] at h1
        exact h1.trans hbx
      by_cases h0 : b = a + c
      · rw [h0, Nat.sub_self, Function.iterate_zero_apply] at hrem
        exact hzx hrem.symm
      · exact Nat.find_min hexB (by omega : b - (a + c) < b) ⟨by omega, hrem⟩
    right
    refine ⟨mkWalk y c, hmkWalk_sing y x c hxy hcpos hcy hmin_c, ?_⟩
    simp only [mkWalk, List.mem_map, List.mem_range]
    refine ⟨b - a, by omega, ?_⟩
    rw [← hax, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt halt), hbx]
  · -- `b < a`: `z = next^[b] x` lies on `mkWalk x a`, so `z ∈ [x, y]`.
    left
    refine ⟨mkWalk x a, hmkWalk_sing x y a (D.scEquiv_equivalence.refl x) hapos hax hmin_a, ?_⟩
    simp only [mkWalk, List.mem_map, List.mem_range]
    exact ⟨b, by omega, hbx⟩

/-- **Repaired Corollary 4.2 (Grech–Kisielewicz):** let `D` be a weakly connected
disjoint-simple-cycle digraph on finite `Q`. If a strongly connected automaton `A` preserves the
partial order on sc-components induced by `D` and the orientation of each cycle (equivalently,
respects the intervals of `D`), then `A` satisfies the exact tight Černý conjecture. -/
theorem corollary4_2_disjoint_cycle_digraph [Fintype Q]
    (A : DetAuto Q α) (D : Digraph Q)
    (hSC : A.StronglyConnected) (hWC : ∀ x y : Q, D.wcEquiv x y)
    (hDC : IsDisjointCycleDigraph D) (hResp : RespectsIntervals A D) :
    A.SatisfiesCernyConjecture :=
  corollary4_1_weakly_connected_sccDense A D hSC hWC
    (isSccDense_of_isDisjointCycleDigraph hDC) hResp

/-- Concrete 4-state disjoint-two-cycle digraph: two disjoint 2-cycles `{0 ↔ 1}` and `{2 ↔ 3}`
with an acyclic inter-cycle edge `0 → 2`. -/
def twoCycleDigraph : Digraph (Fin 4) where
  edge x y :=
    (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
    (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2) ∨
    (x.val = 0 ∧ y.val = 2)

/-- Concrete 4-state strongly connected synchronizing automaton respecting `twoCycleDigraph`:
letter `0` swaps states within both 2-cycles (`0 ↔ 1`, `2 ↔ 3`); letter `1` collapses `{0, 1, 2}`
to `2` while fixing `3`; letter `2` maps the upper cycle onto the lower cycle (`2 ↦ 0, 3 ↦ 1`)
while fixing `0` and `1`. -/
def twoCycleAuto : DetAuto (Fin 4) (Fin 3) where
  step q a :=
    match a with
    | ⟨0, _⟩ =>
      match q with
      | ⟨0, _⟩ => ⟨1, by omega⟩
      | ⟨1, _⟩ => ⟨0, by omega⟩
      | ⟨2, _⟩ => ⟨3, by omega⟩
      | ⟨3, _⟩ => ⟨2, by omega⟩
    | ⟨1, _⟩ =>
      match q with
      | ⟨0, _⟩ => ⟨2, by omega⟩
      | ⟨1, _⟩ => ⟨2, by omega⟩
      | ⟨2, _⟩ => ⟨2, by omega⟩
      | ⟨3, _⟩ => ⟨3, by omega⟩
    | ⟨2, _⟩ =>
      match q with
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨1, by omega⟩
      | ⟨2, _⟩ => ⟨0, by omega⟩
      | ⟨3, _⟩ => ⟨1, by omega⟩

/-- Non-vacuity witness for repaired Corollary 4.2: `twoCycleDigraph` is a weakly connected
disjoint-simple-cycle digraph (with two distinct 2-cycles), and `twoCycleAuto` is a strongly
connected synchronizing automaton respecting its intervals and satisfying Corollary 4.2's
`(4 - 1)² = 9` reset bound. -/
theorem twoCycleExample_satisfies_cor4_2 :
    (∀ x y : Fin 4, twoCycleDigraph.wcEquiv x y) ∧
    IsDisjointCycleDigraph twoCycleDigraph ∧
    twoCycleAuto.StronglyConnected ∧
    RespectsIntervals twoCycleAuto twoCycleDigraph ∧
    twoCycleAuto.SatisfiesCernyConjecture := by
  have h01 : twoCycleDigraph.edge ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [twoCycleDigraph]
  have h10 : twoCycleDigraph.edge ⟨1, by omega⟩ ⟨0, by omega⟩ := by simp [twoCycleDigraph]
  have h23 : twoCycleDigraph.edge ⟨2, by omega⟩ ⟨3, by omega⟩ := by simp [twoCycleDigraph]
  have h32 : twoCycleDigraph.edge ⟨3, by omega⟩ ⟨2, by omega⟩ := by simp [twoCycleDigraph]
  have h02 : twoCycleDigraph.edge ⟨0, by omega⟩ ⟨2, by omega⟩ := by simp [twoCycleDigraph]
  have hno_20 : ∀ x y : Fin 4, twoCycleDigraph.Reaches x y → 2 ≤ x.val → 2 ≤ y.val := by
    intro x y ⟨p, hp, hh, hl⟩ hx
    induction hp generalizing x y with
    | single a =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hh; subst hl; exact hx
    | @cons a b r hab hrest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hb : 2 ≤ b.val := by
        fin_cases a <;> fin_cases b <;> simp [twoCycleDigraph] at hab hx ⊢
      have hl' : (b :: r).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
      exact ih b y rfl hl' hb
  have hreach_iff : ∀ x y : Fin 4, twoCycleDigraph.Reaches x y ↔ (2 ≤ x.val → 2 ≤ y.val) := by
    intro x y
    constructor
    · exact hno_20 x y
    · intro h
      have r01 := twoCycleDigraph.reaches_of_edge h01
      have r10 := twoCycleDigraph.reaches_of_edge h10
      have r23 := twoCycleDigraph.reaches_of_edge h23
      have r32 := twoCycleDigraph.reaches_of_edge h32
      have r02 := twoCycleDigraph.reaches_of_edge h02
      fin_cases x <;> fin_cases y
      · exact twoCycleDigraph.reaches_refl _
      · exact r01
      · exact r02
      · exact twoCycleDigraph.reaches_trans r02 r23
      · exact r10
      · exact twoCycleDigraph.reaches_refl _
      · exact twoCycleDigraph.reaches_trans r10 r02
      · exact twoCycleDigraph.reaches_trans (twoCycleDigraph.reaches_trans r10 r02) r23
      · exfalso; exact absurd (h (by decide)) (by decide)
      · exfalso; exact absurd (h (by decide)) (by decide)
      · exact twoCycleDigraph.reaches_refl _
      · exact r23
      · exfalso; exact absurd (h (by decide)) (by decide)
      · exfalso; exact absurd (h (by decide)) (by decide)
      · exact r32
      · exact twoCycleDigraph.reaches_refl _
  have hsc_iff : ∀ x y : Fin 4, twoCycleDigraph.scEquiv x y ↔ (2 ≤ x.val ↔ 2 ≤ y.val) := by
    intro x y
    simp only [scEquiv, hreach_iff]
    tauto
  have hwc : ∀ x y : Fin 4, twoCycleDigraph.wcEquiv x y := by
    have w01 := Relation.EqvGen.rel _ _ h01
    have w02 := Relation.EqvGen.rel _ _ h02
    have w23 := Relation.EqvGen.rel _ _ h23
    have w_to_0 : ∀ x : Fin 4, twoCycleDigraph.wcEquiv x ⟨0, by omega⟩ := by
      intro x
      fin_cases x
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ w01
      · exact Relation.EqvGen.symm _ _ w02
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ w23)
          (Relation.EqvGen.symm _ _ w02)
    intro x y
    exact Relation.EqvGen.trans _ _ _ (w_to_0 x) (Relation.EqvGen.symm _ _ (w_to_0 y))
  have hDC : IsDisjointCycleDigraph twoCycleDigraph := by
    intro u v₁ v₂ h1 h2 hne1 hne2 he1 he2
    rw [hsc_iff] at h1 h2
    fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;>
      simp [twoCycleDigraph] at h1 h2 hne1 hne2 he1 he2 ⊢
  have hSC : twoCycleAuto.StronglyConnected := by
    intro x y
    fin_cases x <;> fin_cases y
    · exact ⟨[], rfl⟩
    · exact ⟨[⟨0, by omega⟩], rfl⟩
    · exact ⟨[⟨1, by omega⟩], rfl⟩
    · exact ⟨[⟨1, by omega⟩, ⟨0, by omega⟩], rfl⟩
    · exact ⟨[⟨0, by omega⟩], rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[⟨1, by omega⟩], rfl⟩
    · exact ⟨[⟨1, by omega⟩, ⟨0, by omega⟩], rfl⟩
    · exact ⟨[⟨2, by omega⟩], rfl⟩
    · exact ⟨[⟨2, by omega⟩, ⟨0, by omega⟩], rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[⟨0, by omega⟩], rfl⟩
    · exact ⟨[⟨0, by omega⟩, ⟨2, by omega⟩], rfl⟩
    · exact ⟨[⟨2, by omega⟩], rfl⟩
    · exact ⟨[⟨0, by omega⟩], rfl⟩
    · exact ⟨[], rfl⟩
  have hResp : RespectsIntervals twoCycleAuto twoCycleDigraph := by
    rw [lemma2_2_respectsIntervals_iff]
    have hpres : ∀ (a : Fin 3) (x y : Fin 4), twoCycleDigraph.Reaches x y →
        twoCycleDigraph.Reaches (twoCycleAuto.step x a) (twoCycleAuto.step y a) := by
      intro a x y h
      rw [hreach_iff] at h ⊢
      fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [twoCycleAuto] at h ⊢
    have hsc_cong : twoCycleAuto.IsCongruence twoCycleDigraph.scSetoid :=
      fun _ _ _ h => ⟨hpres _ _ _ h.1, hpres _ _ _ h.2⟩
    refine ⟨⟨hsc_cong, fun a c₁ c₂ => Quotient.inductionOn₂ c₁ c₂ (fun x y h => hpres a x y h)⟩, ?_⟩
    intro a x y hxy
    have hmem_sc : ∀ z, z ∈ twoCycleDigraph.interval x y → twoCycleDigraph.scEquiv x z := by
      intro z hz
      have hr := reaches_of_mem_interval hz
      exact ⟨hr.1, twoCycleDigraph.reaches_trans hr.2 hxy.2⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      have hxz := hmem_sc z hz
      have hsc_a : twoCycleDigraph.scEquiv (twoCycleAuto.step x a) (twoCycleAuto.step y a) :=
        hsc_cong x y a hxy
      have hsc_za : twoCycleDigraph.scEquiv (twoCycleAuto.step x a) (twoCycleAuto.step z a) :=
        hsc_cong x z a hxz
      -- Every sc-component of `twoCycleDigraph` has size 2, so any `z'` in the same sc-component
      -- lies in `[x', y']` (either `x' = y'` where `[x', x']` is the whole component, or `x' ≠ y'`
      -- where `{x', y'}` is already the whole component!).
      by_cases hEq : twoCycleAuto.step x a = twoCycleAuto.step y a
      · rw [hEq]
        exact (twoCycleDigraph.mem_interval_self_iff _ _).mpr (hEq ▸ hsc_za)
      · have hzx_or_zy : twoCycleAuto.step z a = twoCycleAuto.step x a ∨
            twoCycleAuto.step z a = twoCycleAuto.step y a := by
          rw [hsc_iff] at hsc_a hsc_za
          revert hEq hsc_a hsc_za
          generalize twoCycleAuto.step x a = u
          generalize twoCycleAuto.step y a = v
          generalize twoCycleAuto.step z a = w
          fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
        rcases hzx_or_zy with heq | heq
        · rw [heq]; exact (twoCycleDigraph.left_mem_interval_iff _ _).mpr hsc_a.1
        · rw [heq]; exact (twoCycleDigraph.right_mem_interval_iff _ _).mpr hsc_a.1
    · intro hne hmerge
      left
      intro z₁ hz₁ z₂ hz₂
      have h1 : z₁ = x ∨ z₁ = y := by
        have hsc1 := hmem_sc z₁ hz₁
        rw [hsc_iff] at hxy hsc1
        fin_cases x <;> fin_cases y <;> fin_cases z₁ <;> simp at hne hxy hsc1 ⊢
      have h2 : z₂ = x ∨ z₂ = y := by
        have hsc2 := hmem_sc z₂ hz₂
        rw [hsc_iff] at hxy hsc2
        fin_cases x <;> fin_cases y <;> fin_cases z₂ <;> simp at hne hxy hsc2 ⊢
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · exact hmerge
      · exact hmerge.symm
      · rfl
  exact ⟨hwc, hDC, hSC, hResp,
    corollary4_2_disjoint_cycle_digraph twoCycleAuto twoCycleDigraph hSC hwc hDC hResp⟩

end Corollaries41And42

/-! ## Section 3: Weakly Monotonic Automata (`Relation.EqvGen`) and Corollary 4.3 (`I_ℓ(C)`) -/

section Corollary43AndWeaklyMonotonic

variable {α : Type*}

/-- The 2-state total order `0 ≤ 1` refuting the transitive-closure misprint in Section 4. -/
def chain2 : Fin 2 → Fin 2 → Prop := fun a b => a ≤ b

/-- **Refutation of the Transitive-Closure Misprint (Section 4):** on the 2-state chain `0 ≤ 1`,
the transitive closure `Relation.TransGen chain2` is neither symmetric nor universal (`(1, 0)` is
absent), whereas the equivalence closure `Relation.EqvGen chain2` is universal and defines the
weakly connected component congruence required by Volkov's weakly monotonic automata. -/
theorem weakly_monotonic_transGen_refutation :
    Relation.TransGen chain2 ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    ¬ Relation.TransGen chain2 ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
    (∀ x y : Fin 2, Relation.EqvGen chain2 x y) := by
  refine ⟨Relation.TransGen.single (show (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩ by decide), ?_, ?_⟩
  · intro h
    have hle : ∀ a b : Fin 2, Relation.TransGen chain2 a b → a ≤ b := by
      intro a b hab
      induction hab with
      | single h0 => exact h0
      | tail _ hstep ih => exact le_trans ih hstep
    have h10 := hle _ _ h
    exact absurd h10 (by decide)
  · intro x y
    fin_cases x <;> fin_cases y
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (show (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩ by decide)
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (show (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩ by decide))
    · exact Relation.EqvGen.refl _

/-- A binary relation `ρ` on `Q` is stable under `A` if every letter preserves `ρ`. -/
def IsStable {Q : Type*} (A : DetAuto Q α) (ρ : Q → Q → Prop) : Prop :=
  ∀ x y : Q, ∀ a : α, ρ x y → ρ (A.step x a) (A.step y a)

/-- Reflexive, transitive, antisymmetric partial-order predicate on `Q`. -/
def IsPartialOrderRel {Q : Type*} (τ : Q → Q → Prop) : Prop :=
  (∀ x : Q, τ x x) ∧ (∀ x y z : Q, τ x y → τ y z → τ x z) ∧ (∀ x y : Q, τ x y → τ y x → x = y)

/-- Setoid generated by the equivalence closure `Relation.EqvGen τ` of a binary relation `τ`. -/
def eqvGenSetoid {Q : Type*} (τ : Q → Q → Prop) : Setoid Q :=
  ⟨Relation.EqvGen τ, Relation.EqvGen.is_equivalence τ⟩

/-- If `τ` is stable under `A`, then `Relation.EqvGen τ` is a congruence on `A`. -/
theorem eqvGen_isCongruence {Q : Type*} {A : DetAuto Q α} {τ : Q → Q → Prop}
    (hstab : IsStable A τ) : A.IsCongruence (eqvGenSetoid τ) := by
  intro x y a hxy
  induction hxy with
  | rel u v huv => exact Relation.EqvGen.rel _ _ (hstab u v a huv)
  | refl u => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Volkov's Chain Definition of Weakly Monotonic Automata of Level `≤ ℓ` (with `Relation.EqvGen`):**
there exists a chain `ρ₀, ρ₁, ..., ρ_ℓ` of stable binary relations such that `ρ₀ = Eq`,
`Relation.EqvGen ρ_ℓ` is universal, and for each `i < ℓ`, `πᵢ = Relation.EqvGen ρᵢ ⊆ ρ_{i+1}`
and `ρ_{i+1}` induces a partial order modulo `πᵢ` (reflexive, transitive, and antisymmetric up to
`πᵢ`). -/
def WeaklyMonotonicChain {Q : Type*} (ℓ : ℕ) (A : DetAuto Q α) : Prop :=
  ∃ ρ : Fin (ℓ + 1) → Q → Q → Prop,
    (∀ i, IsStable A (ρ i)) ∧
    (∀ x y, ρ 0 x y ↔ x = y) ∧
    (∀ x y, Relation.EqvGen (ρ ⟨ℓ, by omega⟩) x y) ∧
    (∀ i : Fin ℓ,
      (∀ x y, Relation.EqvGen (ρ i.castSucc) x y → ρ i.succ x y) ∧
      (∀ x y z, ρ i.succ x y → ρ i.succ y z → ρ i.succ x z) ∧
      (∀ x y, ρ i.succ x y → ρ i.succ y x → Relation.EqvGen (ρ i.castSucc) x y))

/-- **Recursive Definition of Weakly Monotonic Automata of Level `≤ ℓ` (Grech–Kisielewicz Section 4):**
level `0` consists of trivial (`Subsingleton`) automata, and level `ℓ + 1` consists of automata `A`
admitting a stable partial order `τ` such that `A / EqvGen τ` is weakly monotonic of level `≤ ℓ`. -/
inductive WeaklyMonotonicRec : ℕ → ∀ {Q : Type}, DetAuto Q α → Prop
  | zero {Q : Type} [Subsingleton Q] (A : DetAuto Q α) : WeaklyMonotonicRec 0 A
  | succ {ℓ : ℕ} {Q : Type} (A : DetAuto Q α) (τ : Q → Q → Prop)
      (hpo : IsPartialOrderRel τ) (hstab : IsStable A τ)
      (hrec : WeaklyMonotonicRec ℓ (A.quotient (eqvGenSetoid τ) (eqvGen_isCongruence hstab))) :
      WeaklyMonotonicRec (ℓ + 1) A

private theorem eqvGen_pullback_iff {Q : Type*} (s : Setoid Q) (R : Quotient s → Quotient s → Prop)
    (hrefl : ∀ c : Quotient s, R c c) (x y : Q) :
    Relation.EqvGen (fun u v => R (Quotient.mk s u) (Quotient.mk s v)) x y ↔
      Relation.EqvGen R (Quotient.mk s x) (Quotient.mk s y) := by
  constructor
  · intro h
    induction h with
    | rel u v huv => exact Relation.EqvGen.rel _ _ huv
    | refl u => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    have hgen : ∀ c₁ c₂ : Quotient s, Relation.EqvGen R c₁ c₂ →
        ∀ a b : Q, Quotient.mk s a = c₁ → Quotient.mk s b = c₂ →
          Relation.EqvGen (fun u v => R (Quotient.mk s u) (Quotient.mk s v)) a b := by
      intro c₁ c₂ hc
      induction hc with
      | rel u v huv =>
        intro a b ha hb
        exact Relation.EqvGen.rel a b (by rw [ha, hb]; exact huv)
      | refl u =>
        intro a b ha hb
        exact Relation.EqvGen.rel a b (by rw [ha, hb]; exact hrefl u)
      | symm u v _ ih =>
        intro a b ha hb
        exact Relation.EqvGen.symm _ _ (ih b a hb ha)
      | trans u w v _ _ ih₁ ih₂ =>
        intro a b ha hb
        obtain ⟨z, hz⟩ := Quotient.exists_rep w
        exact Relation.EqvGen.trans a z b (ih₁ a z ha hz) (ih₂ z b hz hb)
    exact hgen _ _ h x y rfl rfl

/-- **Exact Equivalence of Chain and Recursive Weakly Monotonic Definitions (Section 4):**
for every level `ℓ : ℕ`, an automaton `A` admits a Volkov `Relation.EqvGen` chain of length `ℓ`
iff it belongs to the recursive quotient class `WeaklyMonotonicRec ℓ`. -/
theorem weaklyMonotonicChain_iff_rec :
    ∀ (ℓ : ℕ) {Q : Type} (A : DetAuto Q α),
      WeaklyMonotonicChain ℓ A ↔ WeaklyMonotonicRec ℓ A := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro Q A
    constructor
    · rintro ⟨ρ, _, h0, huniv, _⟩
      have : Subsingleton Q := ⟨fun x y => by
        have heq : Relation.EqvGen (ρ 0) x y := huniv x y
        induction heq with
        | rel u v huv => exact (h0 u v).mp huv
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂⟩
      exact WeaklyMonotonicRec.zero A
    · intro hrec
      cases hrec with
      | zero =>
        refine ⟨fun _ x y => x = y, ?_, fun _ _ => Iff.rfl, ?_, fun i => Fin.elim0 i⟩
        · intro _ x y a h; rw [h]
        · intro x y; rw [Subsingleton.elim x y]; exact Relation.EqvGen.refl y
  | succ ℓ ih =>
    intro Q A
    constructor
    · rintro ⟨ρ, hstab, h0, huniv, hstep⟩
      let τ : Q → Q → Prop := ρ ⟨1, by omega⟩
      have hpo : IsPartialOrderRel τ := by
        have hs0 := hstep ⟨0, by omega⟩
        refine ⟨fun x => hs0.1 x x (Relation.EqvGen.refl x), hs0.2.1, fun x y hxy hyx => ?_⟩
        have heq : Relation.EqvGen (ρ 0) x y := hs0.2.2 x y hxy hyx
        clear hxy hyx
        induction heq with
        | rel u v huv => exact (h0 u v).mp huv
        | refl _ => rfl
        | symm _ _ _ ih' => exact ih'.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have hstabτ : IsStable A τ := hstab ⟨1, by omega⟩
      refine WeaklyMonotonicRec.succ A τ hpo hstabτ ?_
      rw [← ih]
      -- Show `Relation.EqvGen τ ⊆ ρ j` for all `j ≥ 2` by induction on `j`.
      have hmono2 : ∀ (j : ℕ) (hj : j ≤ ℓ + 1), 2 ≤ j →
          ∀ x y : Q, Relation.EqvGen τ x y → ρ ⟨j, by omega⟩ x y := by
        intro j
        induction j with
        | zero => intro _ h2; omega
        | succ k ihk =>
          intro hk h2 x y hxy
          by_cases hk1 : k = 1
          · subst hk1
            exact (hstep ⟨1, by omega⟩).1 x y hxy
          · have hprev : ρ ⟨k, by omega⟩ x y := ihk (by omega) (by omega) x y hxy
            exact (hstep ⟨k, by omega⟩).1 x y (Relation.EqvGen.rel x y hprev)
      -- Define quotient chain `ρ'` on `Q / EqvGen τ`: `ρ' 0 = Eq`, `ρ' (j+1) = ρ (j+2) / EqvGen τ`.
      let ρ' : Fin (ℓ + 1) → Quotient (eqvGenSetoid τ) → Quotient (eqvGenSetoid τ) → Prop :=
        fun j c₁ c₂ =>
          if hj0 : j.val = 0 then c₁ = c₂
          else Quotient.lift₂ (fun x y => ρ ⟨j.val + 1, by omega⟩ x y) (by
            intro a₁ b₁ a₂ b₂ ha hb
            have hge2 : 2 ≤ j.val + 1 := by omega
            have htr := (hstep ⟨j.val, by omega⟩).2.1
            have hrel_a1 : ρ ⟨j.val + 1, by omega⟩ a₂ a₁ :=
              hmono2 (j.val + 1) (by omega) hge2 a₂ a₁ (Relation.EqvGen.symm _ _ ha)
            have hrel_a2 : ρ ⟨j.val + 1, by omega⟩ a₁ a₂ :=
              hmono2 (j.val + 1) (by omega) hge2 a₁ a₂ ha
            have hrel_b1 : ρ ⟨j.val + 1, by omega⟩ b₁ b₂ :=
              hmono2 (j.val + 1) (by omega) hge2 b₁ b₂ hb
            have hrel_b2 : ρ ⟨j.val + 1, by omega⟩ b₂ b₁ :=
              hmono2 (j.val + 1) (by omega) hge2 b₂ b₁ (Relation.EqvGen.symm _ _ hb)
            exact propext ⟨fun h => htr _ _ _ hrel_a1 (htr _ _ _ h hrel_b1),
              fun h => htr _ _ _ hrel_a2 (htr _ _ _ h hrel_b2)⟩) c₁ c₂
      have hρ'_pull : ∀ (j : Fin (ℓ + 1)) (x y : Q),
          Relation.EqvGen (ρ' j) (Quotient.mk (eqvGenSetoid τ) x) (Quotient.mk (eqvGenSetoid τ) y) ↔
            Relation.EqvGen (ρ ⟨j.val + 1, by omega⟩) x y := by
        intro j x y
        by_cases hj0 : j.val = 0
        · have hEq_j : ρ' j = Eq := by
            funext c₁ c₂; dsimp only [ρ']; exact propext (by split_ifs; exact Iff.rfl)
          rw [hEq_j]
          have hEq_eqv : ∀ a b : Quotient (eqvGenSetoid τ), Relation.EqvGen Eq a b ↔ a = b := by
            intro a b
            constructor
            · intro h; induction h with
              | rel _ _ h => exact h | refl _ => rfl | symm _ _ _ ih' => exact ih'.symm
              | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
            · intro h; rw [h]; exact Relation.EqvGen.refl _
          rw [hEq_eqv, Quotient.eq]
          have hj1 : (⟨j.val + 1, by omega⟩ : Fin (ℓ + 2)) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hj1]
          rfl
        · have hρ'_ne : ∀ u v : Q, ρ' j (Quotient.mk (eqvGenSetoid τ) u)
              (Quotient.mk (eqvGenSetoid τ) v) ↔ ρ ⟨j.val + 1, by omega⟩ u v := by
            intro u v; dsimp only [ρ']; split_ifs
            exact Iff.rfl
          have hrefl : ∀ c : Quotient (eqvGenSetoid τ), ρ' j c c := by
            intro c
            refine Quotient.inductionOn c (fun a => ?_)
            rw [hρ'_ne]
            exact hmono2 (j.val + 1) (by omega) (by omega) a a (Relation.EqvGen.refl a)
          have hfn : (fun u v => ρ' j (Quotient.mk (eqvGenSetoid τ) u)
              (Quotient.mk (eqvGenSetoid τ) v)) = ρ ⟨j.val + 1, by omega⟩ := by
            funext u v; exact propext (hρ'_ne u v)
          rw [← eqvGen_pullback_iff (eqvGenSetoid τ) (ρ' j) hrefl x y, hfn]
      refine ⟨ρ', ?_, ?_, ?_, ?_⟩
      · intro j c₁ c₂ a h
        refine Quotient.inductionOn₂ c₁ c₂ (fun x y hxy => ?_) h
        dsimp only [ρ'] at hxy ⊢
        split_ifs at hxy ⊢ with hj0
        · exact congrArg (fun c => (A.quotient (eqvGenSetoid τ) (eqvGen_isCongruence hstabτ)).step c a) hxy
        · exact hstab ⟨j.val + 1, by omega⟩ x y a hxy
      · intro c₁ c₂
        dsimp only [ρ']
        split_ifs with h
        · exact Iff.rfl
        · exact absurd rfl h
      · intro c₁ c₂
        refine Quotient.inductionOn₂ c₁ c₂ (fun x y => ?_)
        rw [hρ'_pull ⟨ℓ, by omega⟩ x y]
        exact huniv x y
      · intro i
        have hs := hstep ⟨i.val + 1, by omega⟩
        have hisucc_ne : i.succ.val ≠ 0 := by simp
        refine ⟨?_, ?_, ?_⟩
        · intro c₁ c₂ h
          refine Quotient.inductionOn₂ c₁ c₂ (fun x y hxy => ?_) h
          rw [hρ'_pull i.castSucc x y] at hxy
          dsimp only [ρ']
          split_ifs with h0
          · exact absurd h0 hisucc_ne
          · exact hs.1 x y hxy
        · intro c₁ c₂ c₃ h1 h2
          refine Quotient.inductionOn₃ c₁ c₂ c₃ (fun x y z hxy hyz => ?_) h1 h2
          dsimp only [ρ'] at hxy hyz ⊢
          split_ifs at hxy hyz ⊢ with h0
          · exact absurd h0 hisucc_ne
          · exact hs.2.1 x y z hxy hyz
        · intro c₁ c₂ h1 h2
          refine Quotient.inductionOn₂ c₁ c₂ (fun x y hxy hyx => ?_) h1 h2
          dsimp only [ρ'] at hxy hyx
          split_ifs at hxy hyx with h0
          · exact absurd h0 hisucc_ne
          · rw [hρ'_pull i.castSucc x y]
            exact hs.2.2 x y hxy hyx
    · intro hrec
      cases hrec with
      | succ _ τ hpo hstabτ hrec' =>
        obtain ⟨ρ', hstab', h0', huniv', hstep'⟩ := (ih _).mpr hrec'
        let ρ : Fin (ℓ + 2) → Q → Q → Prop := fun j x y =>
          if hj0 : j.val = 0 then x = y
          else if hj1 : j.val = 1 then τ x y
          else ρ' ⟨j.val - 1, by omega⟩ (Quotient.mk (eqvGenSetoid τ) x)
            (Quotient.mk (eqvGenSetoid τ) y)
        have hρ'_refl : ∀ (k : Fin (ℓ + 1)) (c : Quotient (eqvGenSetoid τ)), ρ' k c c := by
          intro k c
          cases hk : k.val with
          | zero =>
            have hk0 : k = 0 := Fin.ext hk
            rw [hk0]; exact (h0' c c).mpr rfl
          | succ k' =>
            have hksucc : k = (⟨k', by omega⟩ : Fin ℓ).succ := Fin.ext (by simp [hk])
            rw [hksucc]
            exact (hstep' ⟨k', by omega⟩).1 c c (Relation.EqvGen.refl c)
        have hρ_eqv : ∀ (k : ℕ) (hk : k ≤ ℓ) (x y : Q),
            Relation.EqvGen (ρ ⟨k + 1, by omega⟩) x y ↔
              Relation.EqvGen (ρ' ⟨k, by omega⟩) (Quotient.mk (eqvGenSetoid τ) x)
                (Quotient.mk (eqvGenSetoid τ) y) := by
          intro k hk x y
          cases k with
          | zero =>
            have hfn : ρ ⟨1, by omega⟩ = τ := by funext u v; simp [ρ]
            have hEq_0 : ρ' ⟨0, by omega⟩ = Eq := by
              funext c₁ c₂; exact propext (h0' c₁ c₂)
            rw [hfn, hEq_0]
            have hEq_eqv : ∀ a b : Quotient (eqvGenSetoid τ), Relation.EqvGen Eq a b ↔ a = b := by
              intro a b
              constructor
              · intro h; induction h with
                | rel _ _ h => exact h | refl _ => rfl | symm _ _ _ ih' => exact ih'.symm
                | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
              · intro h; rw [h]; exact Relation.EqvGen.refl _
            rw [hEq_eqv, Quotient.eq]
            rfl
          | succ k' =>
            have hfn : ρ ⟨k' + 2, by omega⟩ =
                (fun u v => ρ' ⟨k' + 1, by omega⟩ (Quotient.mk (eqvGenSetoid τ) u)
                  (Quotient.mk (eqvGenSetoid τ) v)) := by
              funext u v; simp [ρ]
            rw [hfn]
            exact eqvGen_pullback_iff (eqvGenSetoid τ) (ρ' ⟨k' + 1, by omega⟩)
              (hρ'_refl ⟨k' + 1, by omega⟩) x y
        refine ⟨ρ, ?_, ?_, ?_, ?_⟩
        · intro j x y a hxy
          dsimp only [ρ] at hxy ⊢
          split_ifs at hxy ⊢ with hj0 hj1
          · rw [hxy]
          · exact hstabτ x y a hxy
          · exact hstab' ⟨j.val - 1, by omega⟩ _ _ a hxy
        · intro x y; simp [ρ]
        · intro x y
          rw [hρ_eqv ℓ le_rfl x y]
          exact huniv' _ _
        · intro i
          by_cases hi0 : i.val = 0
          · have hic : i.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
            have his : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
            rw [hic, his]
            have h0eq : ρ ⟨0, by omega⟩ = Eq := by funext u v; simp [ρ]
            have h1eq : ρ ⟨1, by omega⟩ = τ := by funext u v; simp [ρ]
            rw [h0eq, h1eq]
            refine ⟨?_, hpo.2.1, ?_⟩
            · intro x y h
              have heq : x = y := by
                induction h with
                | rel _ _ h => exact h | refl _ => rfl | symm _ _ _ ih' => exact ih'.symm
                | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
              rw [heq]; exact hpo.1 y
            · intro x y h1 h2
              rw [hpo.2.2 x y h1 h2]; exact Relation.EqvGen.refl y
          · have hi' : i.val - 1 < ℓ := by omega
            have hs := hstep' ⟨i.val - 1, hi'⟩
            have hsucc_eq : ρ i.succ = (fun u v =>
                ρ' (⟨i.val - 1, hi'⟩ : Fin ℓ).succ (Quotient.mk (eqvGenSetoid τ) u)
                  (Quotient.mk (eqvGenSetoid τ) v)) := by
              funext u v
              have h1 : i.succ.val ≠ 0 := by simp [Fin.val_succ]
              have h2 : i.succ.val ≠ 1 := by simp only [Fin.val_succ]; omega
              dsimp only [ρ]
              rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
              have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (ℓ + 1)) =
                  (⟨i.val - 1, hi'⟩ : Fin ℓ).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
              rw [hidx]
            have hcast_eq : i.castSucc = ⟨(i.val - 1) + 1, by omega⟩ :=
              Fin.ext (by simp only [Fin.val_castSucc]; omega)
            refine ⟨?_, ?_, ?_⟩
            · intro x y h
              rw [hcast_eq, hρ_eqv (i.val - 1) (by omega) x y] at h
              rw [hsucc_eq]
              exact hs.1 _ _ h
            · intro x y z h1 h2
              rw [hsucc_eq] at h1 h2 ⊢
              exact hs.2.1 _ _ _ h1 h2
            · intro x y h1 h2
              rw [hsucc_eq] at h1 h2
              rw [hcast_eq, hρ_eqv (i.val - 1) (by omega) x y]
              exact hs.2.2 _ _ h1 h2

/-- **Generalized Interval-Quotient Hierarchy `I_ℓ(C)` (Grech–Kisielewicz Section 4, Repaired
for all `ℓ ≥ 1` with explicit `scc-dense` guard):**
- `I_0(C)` consists of strongly connected automata in `C`;
- `I_{ℓ + 1}(C)` (`ℓ ≥ 0`) consists of strongly connected automata `A` respecting the intervals of
  some `scc-dense` digraph `D` whose weak-component quotient `A / ∼_wc` belongs to `I_ℓ(C)`. -/
def InIntervalClass
    (C : ∀ {Q : Type}, DetAuto Q α → Prop) :
    ℕ → ∀ {Q : Type}, DetAuto Q α → Prop
  | 0, _, A => A.StronglyConnected ∧ C A
  | ℓ + 1, Q, A =>
      A.StronglyConnected ∧
      ∃ (D : Digraph Q) (_hDense : D.IsSccDense) (hResp : RespectsIntervals A D),
        InIntervalClass C ℓ (A.quotient D.wcSetoid (wcCongruence_of_respectsIntervals hResp))

/-- **Corollary 4.3 (Grech–Kisielewicz):** if every automaton in `C` satisfies the Černý
conjecture, then every automaton in `I_ℓ(C)` (`ℓ ≥ 0`) satisfies the exact tight Černý
conjecture. -/
theorem corollary4_3_interval_hierarchy
    {C : ∀ {Q : Type}, DetAuto Q α → Prop}
    (hC : ∀ {Q : Type} [Fintype Q] {A : DetAuto Q α}, C A → A.SatisfiesCernyConjecture) :
    ∀ {ℓ : ℕ} {Q : Type} [Fintype Q] {A : DetAuto Q α},
      InIntervalClass C ℓ A → A.SatisfiesCernyConjecture := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro Q _ A hmem
    exact hC hmem.2
  | succ ℓ ih =>
    intro Q _ A hmem
    rcases hmem with ⟨hSC, D, hDense, hResp, hQuot⟩
    classical
    have hQ_cerny :
        (A.quotient D.wcSetoid (wcCongruence_of_respectsIntervals hResp)).SatisfiesCernyConjecture :=
      ih hQuot
    exact gk12_interval_digraph_cerny_quotient A D hSC hDense hResp hQ_cerny

/-- Trivial (at-most-one-state) automaton base class `C₀`. -/
def IsTrivialAuto {Q : Type} (_A : DetAuto Q α) : Prop :=
  Subsingleton Q

/-- Every strongly connected weakly monotonic automaton of level `≤ ℓ` belongs to `I_ℓ(C₀)`
(where `C₀` is the class of trivial 1-state automata). -/
theorem weaklyMonotonicRec_mem_intervalClass :
    ∀ {ℓ : ℕ} {Q : Type} {A : DetAuto Q α},
      A.StronglyConnected → WeaklyMonotonicRec ℓ A →
      InIntervalClass (IsTrivialAuto (α := α)) ℓ A := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro Q A hSC hwm
    cases hwm with
    | zero => exact ⟨hSC, ‹Subsingleton Q›⟩
  | succ ℓ ih =>
    intro Q A hSC hwm
    cases hwm with
    | succ _ τ hpo hstab hrec =>
      let D : Digraph Q := ⟨τ⟩
      have hreach_iff : ∀ x y : Q, D.Reaches x y ↔ τ x y := by
        intro x y
        constructor
        · rintro ⟨p, hp, hh, hl⟩
          induction hp generalizing x y with
          | single a =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            subst hh; subst hl; exact hpo.1 a
          | @cons a b r hab hrest ih' =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst hh
            have hl' : (b :: r).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
            exact hpo.2.1 a b y hab (ih' b y rfl hl')
        · exact D.reaches_of_edge
      have hAcyc : ∀ x y : Q, D.scEquiv x y → x = y := fun x y h =>
        hpo.2.2 x y ((hreach_iff x y).mp h.1) ((hreach_iff y x).mp h.2)
      have hDense : D.IsSccDense := by
        intro x y z hxy hxz
        have h1 : x = y := hAcyc x y hxy
        have h2 : x = z := hAcyc x z hxz
        subst h1; subst h2
        exact Or.inl ((D.left_mem_interval_iff x x).mpr (D.reaches_refl x))
      have hResp : RespectsIntervals A D := by
        rw [respectsIntervals_acyclic_iff A D hAcyc]
        intro a x y h
        exact (hreach_iff _ _).mpr (hstab x y a ((hreach_iff x y).mp h))
      have hSCq : (A.quotient D.wcSetoid (wcCongruence_of_respectsIntervals hResp)).StronglyConnected :=
        A.stronglyConnected_quotient D.wcSetoid _ hSC
      exact ⟨hSC, D, hDense, hResp, ih hSCq hrec⟩

/-- **Weakly Monotonic Automata Satisfy Černý's Conjecture (via Corollary 4.3):** every strongly
connected weakly monotonic automaton of arbitrary level `ℓ` (under either the `Relation.EqvGen`
chain definition or the recursive definition) satisfies the exact tight Černý bound `(N - 1)²`. -/
theorem corollary4_3_weakly_monotonic_cerny {Q : Type} [Fintype Q]
    {ℓ : ℕ} (A : DetAuto Q α) (hSC : A.StronglyConnected) (hwm : WeaklyMonotonicChain ℓ A) :
    A.SatisfiesCernyConjecture := by
  have hrec : WeaklyMonotonicRec ℓ A := (weaklyMonotonicChain_iff_rec ℓ A).mp hwm
  have hmem := weaklyMonotonicRec_mem_intervalClass hSC hrec
  exact corollary4_3_interval_hierarchy
    (fun {Q'} _ _ htriv => by
      have : Subsingleton Q' := htriv
      exact DetAuto.satisfiesCernyConjecture_of_subsingleton _)
    hmem

/-- **Monotonic Automata Specialization (Ananichev–Volkov 2003, `ℓ = 1` Linear Order):** every
strongly connected automaton preserving a linear order on its finite state set satisfies the exact
tight Černý bound `(N - 1)²`. -/
theorem corollary4_3_monotonic_linear_order_cerny {Q : Type} [Fintype Q] [LinearOrder Q]
    (A : DetAuto Q α) (hSC : A.StronglyConnected)
    (hmono : ∀ x y : Q, ∀ a : α, x ≤ y → A.step x a ≤ A.step y a) :
    A.SatisfiesCernyConjecture := by
  have hrec : WeaklyMonotonicRec 1 A := by
    have hpo : IsPartialOrderRel (· ≤ · : Q → Q → Prop) :=
      ⟨le_refl, fun _ _ _ => le_trans, fun _ _ => le_antisymm⟩
    have hstab : IsStable A (· ≤ ·) := hmono
    refine WeaklyMonotonicRec.succ A (· ≤ ·) hpo hstab ?_
    have : Subsingleton (Quotient (eqvGenSetoid (· ≤ · : Q → Q → Prop))) := by
      refine ⟨fun c₁ c₂ => Quotient.inductionOn₂ c₁ c₂ (fun x y => Quotient.sound ?_)⟩
      rcases le_total x y with hxy | hyx
      · exact Relation.EqvGen.rel x y hxy
      · exact Relation.EqvGen.symm y x (Relation.EqvGen.rel y x hyx)
    exact WeaklyMonotonicRec.zero _
  exact corollary4_3_weakly_monotonic_cerny A hSC ((weaklyMonotonicChain_iff_rec 1 A).mpr hrec)

end Corollary43AndWeaklyMonotonic

end PNP.GK12IntervalQuotientCernyTheorem
