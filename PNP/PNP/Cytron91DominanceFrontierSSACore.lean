/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cytron91DominatorTreeCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange

/-!
# Dominance Frontiers, Local/Up Decomposition, `J⁺(S) = DF⁺(S)`, and Control Dependence

This module formalizes the central graph-theoretic theorems of Ron Cytron, Jeanne Ferrante,
Barry K. Rosen, Mark N. Wegman, and F. Kenneth Zadeck, *"Efficiently computing static single
assignment form and the control dependence graph"*, *ACM Transactions on Programming Languages
and Systems* **13**(4):451–490 (October 1991), `doi:10.1145/115372.115320`.

## Main Definitions

- `DF G u`, `DF_local G u`, and `DF_up G z`: the dominance frontier of a node `u`, its local
  component `{ y ∈ succ(u) | idom(y) ≠ u }`, and its up-propagated component
  `{ y ∈ DF(z) | idom(y) ≠ idom(z) }`.
- `DFSet G S`, `DFIter G S k`, and `DFPlus G S`: single-step and iterated dominance frontier
  `DF⁺(S)` computed as a finite monotone fixpoint in `|V|` iterations.
- `IsJoin G S z` and `JPlus G S z`: Cytron et al.'s convergence/join set `J(S)` (nodes reached
  by two non-empty paths from distinct nodes in `S` sharing no vertex prior to `z`) and its
  iterated least fixpoint `J⁺(S)`.
- `IsReverseCFG G exit Grev`, `revCFGOfList`, `revCFGFin`, `revCFG`, `PostDom`, `SPostDom`,
  `RDF`, and `ControlDep`: reverse control flow graphs, post-dominance, reverse dominance
  frontiers, and the Control Dependence Graph (`CDG`).

## Main Theorems

- `df_eq_dfLocal_union_dfUp` (**Cytron et al. Local + Up Characterization**): for every
  reachable vertex `u`, `DF G u = DF_local G u ∪ (G.domChildren u).biUnion (DF_up G)`.
- `dfPlus_fixed` and `dfPlus_least`: `DFPlus G S` is the least fixed point of
  `T ↦ DFSet G (S ∪ T)`.
- `jPlus_iff_mem_dfPlus` (**Cytron et al. Theorem 1: `J⁺(S) = DF⁺(S)`**): whenever `G.entry` has
  no incoming edges, `G.entry ∈ S`, and every node in `S` is reachable, `JPlus G S z ↔ z ∈ DFPlus G S`.
- `not_mem_union_dfPlus_of_edge_sdom_dom` (**Dom-Chain No-Redefinition Lemma**): if `p → b`,
  `b ∉ DFPlus G S`, and `domParent G b = some d`, then no vertex `w` with `SDom d w` and
  `Dom w p` belongs to `S ∪ DFPlus G S` (the core invariant for SSA semantic equivalence).
- `controlDep_iff_mem_rdf` (**Cytron et al. Control Dependence Theorem**): `y` is control-dependent
  on `x` if and only if `x ∈ RDF G exit y`, together with the Ferrante–Ottenstein–Warren
  two-branch witness (`controlDep_implies_two_branches`).

## Prior Art & Attribution

The local/up decomposition of dominance frontiers, the exact equality `J⁺(S) = DF⁺(S)` (Theorem 1),
and the reduction of control dependence to reverse dominance frontiers are due to Cytron et al.
(1991, `doi:10.1145/115372.115320`), building on Ferrante, Ottenstein, and Warren (1987, *"The
program dependence graph and its use in optimization"*, TOPLAS 9(3):319–349). Prior mechanized
formalizations include CompCertSSA (Barthe, Demange, and Pichardie 2014), Vellvm (Zhao et al.
2012), and Isabelle/HOL SSA verification (Ullrich and Lohner 2016).
-/

set_option autoImplicit false

namespace PNP.Cytron91DominanceFrontierSSACore

open PNP.Cytron91DominatorTreeCore
open PNP.Cytron91DominatorTreeCore.CFG

/-! ## Section 1: Dominance Frontier and Local + Up Characterization -/

section DominanceFrontier

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Dominance Frontier (`DF G u`):** the finite set of vertices `y` that have a reachable
predecessor `p` dominated by `u`, while `u` does not strictly dominate `y`. -/
def DF (G : CFG V) (u : V) : Finset V :=
  Finset.univ.filter (fun y =>
    (∃ p, G.Reachable p ∧ G.Edge p y ∧ G.Dom u p) ∧ ¬ G.SDom u y)

/-- Membership characterization of `DF G u`. -/
@[simp] theorem mem_df_iff (G : CFG V) (u y : V) :
    y ∈ DF G u ↔ (∃ p, G.Reachable p ∧ G.Edge p y ∧ G.Dom u p) ∧ ¬ G.SDom u y := by
  simp [DF]

/-- Every vertex in `DF G u` is reachable in `G`. -/
theorem reachable_of_mem_df {G : CFG V} {u y : V} (hy : y ∈ DF G u) : G.Reachable y := by
  obtain ⟨⟨p, hp, he, _⟩, _⟩ := (mem_df_iff G u y).mp hy
  exact reachable_of_edge hp he

/-- If `DF G u` is nonempty, then `u` is reachable in `G`. -/
theorem reachable_of_mem_df_left {G : CFG V} {u y : V} (hy : y ∈ DF G u) : G.Reachable u := by
  obtain ⟨⟨p, hp, _, hdom⟩, _⟩ := (mem_df_iff G u y).mp hy
  exact reachable_of_dom hp hdom

/-- **Local Dominance Frontier (`DF_local G u`):** successors `y` of a reachable vertex `u`
whose immediate dominator is not `u`. -/
def DF_local (G : CFG V) (u : V) : Finset V :=
  Finset.univ.filter (fun y => G.Reachable u ∧ G.Edge u y ∧ G.domParent y ≠ some u)

/-- Membership characterization of `DF_local G u`. -/
@[simp] theorem mem_dfLocal_iff (G : CFG V) (u y : V) :
    y ∈ DF_local G u ↔ G.Reachable u ∧ G.Edge u y ∧ G.domParent y ≠ some u := by
  simp [DF_local]

/-- **Up Dominance Frontier (`DF_up G z`):** vertices `y ∈ DF G z` whose immediate dominator
differs from the immediate dominator of `z` (`domParent y ≠ domParent z`). -/
def DF_up (G : CFG V) (z : V) : Finset V :=
  (DF G z).filter (fun y => G.domParent y ≠ G.domParent z)

/-- Membership characterization of `DF_up G z`. -/
@[simp] theorem mem_dfUp_iff (G : CFG V) (z y : V) :
    y ∈ DF_up G z ↔ y ∈ DF G z ∧ G.domParent y ≠ G.domParent z := by
  simp [DF_up]

/-- For a reachable vertex `u` with edge `u → y`, `u` strictly dominates `y` if and only if
`u` is the immediate dominator of `y` (`G.domParent y = some u`). -/
theorem sdom_iff_domParent_eq_of_edge {G : CFG V} {u y : V}
    (hu : G.Reachable u) (he : G.Edge u y) :
    G.SDom u y ↔ G.domParent y = some u := by
  have hy : G.Reachable y := reachable_of_edge hu he
  constructor
  · intro huy
    have hne : y ≠ G.entry := by
      rintro rfl
      exact not_sdom_entry G u huy
    obtain ⟨w, hpar, hid⟩ := domParent_isSome_of_reachable_ne_entry G hy hne
    have huw : G.Dom u w := hid.2 u huy
    have hwu : G.Dom w u := dom_of_edge_sdom he hid.1
    have heq : u = w := dom_antisymm (reachable_of_dom hy hid.1.1) huw hwu
    subst heq
    exact hpar
  · intro hpar
    exact ((domParent_eq_some_iff G u y).mp hpar).2.1

/-- For a dominator-tree child `z ∈ G.domChildren u` and `y ∈ DF G z`, `u` strictly dominates `y`
if and only if `G.domParent y = some u`. -/
theorem sdom_iff_domParent_eq_of_domChild_df {G : CFG V} {u z y : V}
    (hz : z ∈ G.domChildren u) (hy : y ∈ DF G z) :
    G.SDom u y ↔ G.domParent y = some u := by
  have ⟨hz_r, hid_uz⟩ := (domTreeEdge_iff G u z).mp ((mem_domChildren_iff G u z).mp hz)
  obtain ⟨⟨p, hp_r, hep, hzp⟩, hns_zy⟩ := (mem_df_iff G z y).mp hy
  have hy_r : G.Reachable y := reachable_of_edge hp_r hep
  constructor
  · intro huy
    have hne : y ≠ G.entry := by
      rintro rfl
      exact not_sdom_entry G u huy
    obtain ⟨w, hpar, hid_wy⟩ := domParent_isSome_of_reachable_ne_entry G hy_r hne
    have huw : G.Dom u w := hid_wy.2 u huy
    have hwp : G.Dom w p := dom_of_edge_sdom hep hid_wy.1
    have hns_zw : ¬ G.Dom z w := by
      intro hzw
      exact hns_zy (sdom_of_dom_of_sdom hy_r hzw hid_wy.1)
    have hwz : G.Dom w z := by
      rcases dom_total_of_dom hp_r hwp hzp with h1 | h2
      · exact h1
      · exact absurd h2 hns_zw
    have hw_ne_z : w ≠ z := by
      rintro rfl
      exact hns_zw (G.dom_refl w)
    have hwu : G.Dom w u := hid_uz.2 w ⟨hwz, hw_ne_z⟩
    have heq : u = w := dom_antisymm (reachable_of_dom hy_r hid_wy.1.1) huw hwu
    subst heq
    exact hpar
  · intro hpar
    exact ((domParent_eq_some_iff G u y).mp hpar).2.1

/-- **Cytron–Ferrante–Rosen–Wegman–Zadeck Local + Up Characterization (`df_eq_dfLocal_union_dfUp`):**
for every reachable vertex `u`, `DF(u) = DF_local(u) ∪ ⋃_{c ∈ children(u)} DF_up(c)`. -/
theorem df_eq_dfLocal_union_dfUp (G : CFG V) {u : V} (hu : G.Reachable u) :
    DF G u = DF_local G u ∪ (G.domChildren u).biUnion (DF_up G) := by
  ext y
  rw [mem_df_iff]
  simp only [Finset.mem_union, mem_dfLocal_iff, Finset.mem_biUnion,
    mem_domChildren_iff, mem_dfUp_iff]
  constructor
  · rintro ⟨⟨p, hp_r, hep, hup⟩, hns_uy⟩
    rcases (dom_iff_eq_or_exists_domChild_dom G hp_r).mp hup with rfl | ⟨c, hc, hcp⟩
    · left
      refine ⟨hu, hep, ?_⟩
      intro hpar
      exact hns_uy ((sdom_iff_domParent_eq_of_edge hu hep).mpr hpar)
    · right
      have hce : G.DomTreeEdge u c := (mem_domChildren_iff G u c).mp hc
      have ⟨_, hid_uc⟩ := (domTreeEdge_iff G u c).mp hce
      have hy_r : G.Reachable y := reachable_of_edge hp_r hep
      have hns_cy : ¬ G.SDom c y := by
        intro hcy
        exact hns_uy (sdom_trans hy_r hid_uc.1 hcy)
      have hy_dfc : y ∈ DF G c := (mem_df_iff G c y).mpr ⟨⟨p, hp_r, hep, hcp⟩, hns_cy⟩
      refine ⟨c, hce, hy_dfc, ?_⟩
      rw [hce]
      intro hpar
      exact hns_uy ((sdom_iff_domParent_eq_of_domChild_df hc hy_dfc).mpr hpar)
  · rintro (⟨_, heu, hpar⟩ | ⟨c, hce, hy_dfc, hpar⟩)
    · refine ⟨⟨u, hu, heu, G.dom_refl u⟩, ?_⟩
      intro huy
      exact hpar ((sdom_iff_domParent_eq_of_edge hu heu).mp huy)
    · have hc : c ∈ G.domChildren u := (mem_domChildren_iff G u c).mpr hce
      have ⟨_, hid_uc⟩ := (domTreeEdge_iff G u c).mp hce
      obtain ⟨⟨p, hp_r, hep, hcp⟩, _⟩ := (mem_df_iff G c y).mp hy_dfc
      refine ⟨⟨p, hp_r, hep, dom_trans hid_uc.1.1 hcp⟩, ?_⟩
      intro huy
      rw [hce] at hpar
      exact hpar ((sdom_iff_domParent_eq_of_domChild_df hc hy_dfc).mp huy)

/-- If `G.entry` has no incoming edges, then `DF G G.entry = ∅`. -/
theorem df_entry_eq_empty (G : CFG V) (hEntryNoPred : ∀ u, ¬ G.Edge u G.entry) :
    DF G G.entry = ∅ := by
  ext y
  simp only [mem_df_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  rintro ⟨p, _, hep, _⟩
  refine ⟨G.dom_entry y, ?_⟩
  rintro rfl
  exact hEntryNoPred p hep

/-- If `G.entry` has no incoming edges, then `G.entry ∉ DF G u` for every vertex `u`. -/
theorem entry_not_mem_df (G : CFG V) (hEntryNoPred : ∀ u, ¬ G.Edge u G.entry) (u : V) :
    G.entry ∉ DF G u := by
  rw [mem_df_iff]
  rintro ⟨⟨p, _, hep, _⟩, _⟩
  exact hEntryNoPred p hep

end DominanceFrontier

/-! ## Section 2: Iterated Dominance Frontier `DF⁺(S)` and Fixpoint Theory -/

section IteratedDF

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Single-step dominance frontier of a finite vertex set `S`: `DFSet G S = ⋃_{u ∈ S} DF(u)`. -/
def DFSet (G : CFG V) (S : Finset V) : Finset V :=
  S.biUnion (DF G)

/-- Membership characterization of `DFSet G S`. -/
@[simp] theorem mem_dfSet_iff (G : CFG V) (S : Finset V) (y : V) :
    y ∈ DFSet G S ↔ ∃ u ∈ S, y ∈ DF G u := by
  simp [DFSet]

/-- Monotonicity of `DFSet G` with respect to set inclusion. -/
theorem dfSet_mono (G : CFG V) {S T : Finset V} (h : S ⊆ T) : DFSet G S ⊆ DFSet G T := by
  intro y hy
  obtain ⟨u, hu, hyu⟩ := (mem_dfSet_iff G S y).mp hy
  exact (mem_dfSet_iff G T y).mpr ⟨u, h hu, hyu⟩

/-- `DFSet G` distributes over finite union. -/
theorem dfSet_union (G : CFG V) (S T : Finset V) :
    DFSet G (S ∪ T) = DFSet G S ∪ DFSet G T := by
  ext y
  simp only [mem_dfSet_iff, Finset.mem_union]
  constructor
  · rintro ⟨u, hu | hu, hyu⟩
    · exact Or.inl ⟨u, hu, hyu⟩
    · exact Or.inr ⟨u, hu, hyu⟩
  · rintro (⟨u, hu, hyu⟩ | ⟨u, hu, hyu⟩)
    · exact ⟨u, Or.inl hu, hyu⟩
    · exact ⟨u, Or.inr hu, hyu⟩

/-- The `k`-th approximation `DF_{k+1}(S)` to the iterated dominance frontier:
`DFIter G S 0 = DFSet G S`, `DFIter G S (k + 1) = DFSet G (S ∪ DFIter G S k)`. -/
def DFIter (G : CFG V) (S : Finset V) : Nat → Finset V
  | 0 => DFSet G S
  | k + 1 => DFSet G (S ∪ DFIter G S k)

/-- **Iterated Dominance Frontier (`DFPlus G S`, i.e. `DF⁺(S)`):** computed directly by
iterating `DFIter` for `Fintype.card V` steps. -/
def DFPlus (G : CFG V) (S : Finset V) : Finset V :=
  DFIter G S (Fintype.card V)

/-- `DFIter` is ascending in step index: `DFIter G S k ⊆ DFIter G S (k + 1)`. -/
theorem dfIter_subset_succ (G : CFG V) (S : Finset V) :
    ∀ k, DFIter G S k ⊆ DFIter G S (k + 1)
  | 0 => dfSet_mono G Finset.subset_union_left
  | k + 1 => dfSet_mono G (Finset.union_subset_union_right (dfIter_subset_succ G S k))

/-- `DFIter` is monotone across arbitrary step indices `k ≤ m`. -/
theorem dfIter_mono_step (G : CFG V) (S : Finset V) {k m : Nat} (h : k ≤ m) :
    DFIter G S k ⊆ DFIter G S m := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (dfIter_subset_succ G S _)

/-- Once `DFIter` stabilizes at step `k`, it remains fixed for all later steps `k + d`. -/
private theorem dfIter_eq_of_eq_succ (G : CFG V) (S : Finset V) {k : Nat}
    (heq : DFIter G S k = DFIter G S (k + 1)) :
    ∀ d, DFIter G S (k + d) = DFIter G S k
  | 0 => rfl
  | d + 1 => by
      have ih := dfIter_eq_of_eq_succ G S heq d
      calc DFIter G S (k + (d + 1))
          = DFSet G (S ∪ DFIter G S (k + d)) := rfl
        _ = DFSet G (S ∪ DFIter G S k) := by rw [ih]
        _ = DFIter G S (k + 1) := rfl
        _ = DFIter G S k := heq.symm

/-- Every monotone ascending chain of `Finset V` stabilizes within `Fintype.card V` steps. -/
private theorem ascending_chain_stabilizes (f : Nat → Finset V)
    (hmono : ∀ k, f k ⊆ f (k + 1)) :
    ∃ k ≤ Fintype.card V, f k = f (k + 1) := by
  by_contra hnot
  have hne : ∀ k ≤ Fintype.card V, f k ≠ f (k + 1) := fun k hk heq => hnot ⟨k, hk, heq⟩
  have hcard : ∀ n ≤ Fintype.card V + 1, n ≤ (f n).card := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih =>
        have hm : m ≤ Fintype.card V := by omega
        have hlt : (f m).card < (f (m + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono m, hne m hm⟩)
        have := ih (by omega)
        omega
  have h1 := hcard (Fintype.card V + 1) (Nat.le_refl _)
  have h2 : (f (Fintype.card V + 1)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- **Fixed-Point Property of `DFPlus`:** `DFSet G (S ∪ DFPlus G S) = DFPlus G S`. -/
theorem dfPlus_fixed (G : CFG V) (S : Finset V) :
    DFSet G (S ∪ DFPlus G S) = DFPlus G S := by
  obtain ⟨k, hk, heq⟩ := ascending_chain_stabilizes (DFIter G S) (dfIter_subset_succ G S)
  have h1 : DFIter G S (Fintype.card V) = DFIter G S k := by
    have := dfIter_eq_of_eq_succ G S heq (Fintype.card V - k)
    rwa [Nat.add_sub_of_le hk] at this
  have h2 : DFIter G S (Fintype.card V + 1) = DFIter G S k := by
    have := dfIter_eq_of_eq_succ G S heq (Fintype.card V + 1 - k)
    rwa [Nat.add_sub_of_le (by omega)] at this
  change DFIter G S (Fintype.card V + 1) = DFIter G S (Fintype.card V)
  rw [h1, h2]

/-- Single-step `DFSet G S` is contained in `DFPlus G S`. -/
theorem dfSet_subset_dfPlus (G : CFG V) (S : Finset V) :
    DFSet G S ⊆ DFPlus G S :=
  dfIter_mono_step G S (Nat.zero_le (Fintype.card V))

/-- Closure of `DFPlus G S` under `DF` starting from `S ∪ DFPlus G S`. -/
theorem mem_dfPlus_of_mem_df {G : CFG V} {S : Finset V} {u y : V}
    (hu : u ∈ S ∪ DFPlus G S) (hy : y ∈ DF G u) : y ∈ DFPlus G S := by
  rw [← dfPlus_fixed G S]
  exact (mem_dfSet_iff G (S ∪ DFPlus G S) y).mpr ⟨u, hu, hy⟩

/-- **Least Fixed-Point Property of `DFPlus`:** any set `T` satisfying `DFSet G (S ∪ T) ⊆ T`
contains `DFPlus G S`. -/
theorem dfPlus_least (G : CFG V) {S T : Finset V} (hclosed : DFSet G (S ∪ T) ⊆ T) :
    DFPlus G S ⊆ T := by
  suffices ∀ k, DFIter G S k ⊆ T from this (Fintype.card V)
  intro k
  induction k with
  | zero =>
      exact Finset.Subset.trans (dfSet_mono G Finset.subset_union_left) hclosed
  | succ m ih =>
      exact Finset.Subset.trans (dfSet_mono G (Finset.union_subset_union_right ih)) hclosed

/-- Monotonicity of `DFPlus G` with respect to `S`. -/
theorem dfPlus_mono (G : CFG V) {S T : Finset V} (h : S ⊆ T) :
    DFPlus G S ⊆ DFPlus G T := by
  apply dfPlus_least G
  calc DFSet G (S ∪ DFPlus G T)
      ⊆ DFSet G (T ∪ DFPlus G T) := dfSet_mono G (Finset.union_subset_union_left h)
    _ = DFPlus G T := dfPlus_fixed G T

/-- Every vertex in `DFPlus G S` is reachable in `G`. -/
theorem reachable_of_mem_dfPlus {G : CFG V} {S : Finset V} {y : V}
    (hy : y ∈ DFPlus G S) : G.Reachable y := by
  rw [← dfPlus_fixed G S] at hy
  obtain ⟨u, _, hyu⟩ := (mem_dfSet_iff G _ y).mp hy
  exact reachable_of_mem_df hyu

/-- If `G.entry` has no incoming edges, then `G.entry ∉ DFPlus G S`. -/
theorem entry_not_mem_dfPlus (G : CFG V) (hEntryNoPred : ∀ u, ¬ G.Edge u G.entry) (S : Finset V) :
    G.entry ∉ DFPlus G S := by
  rw [← dfPlus_fixed G S, mem_dfSet_iff]
  rintro ⟨u, _, hu⟩
  exact entry_not_mem_df G hEntryNoPred u hu

/-- **Dom-Chain No-Redefinition Lemma:** if `p` is reachable, `p → b` is an edge, `b ∉ DFPlus G S`,
and `G.domParent b = some d`, then no vertex `w` with `SDom d w` and `Dom w p` can belong to
`S ∪ DFPlus G S`. This is the exact graph-theoretic invariant guaranteeing SSA value preservation
across CFG edges lacking a `φ`-node. -/
theorem not_mem_union_dfPlus_of_edge_sdom_dom {G : CFG V} {S : Finset V} {p b d w : V}
    (hp : G.Reachable p) (heb : G.Edge p b) (hb_not : b ∉ DFPlus G S)
    (hpar : G.domParent b = some d) (hdw : G.SDom d w) (hwp : G.Dom w p) :
    w ∉ S ∪ DFPlus G S := by
  intro hw_mem
  have ⟨hb_r, hid_db⟩ := (domParent_eq_some_iff G d b).mp hpar
  have hns_wb : ¬ G.SDom w b := by
    intro hwb
    have hwd : G.Dom w d := hid_db.2 w hwb
    have hw_r : G.Reachable w := reachable_of_dom hp hwp
    exact hdw.2 (dom_antisymm hw_r hdw.1 hwd)
  have hb_df : b ∈ DF G w := (mem_df_iff G w b).mpr ⟨⟨p, hp, heb, hwp⟩, hns_wb⟩
  exact hb_not (mem_dfPlus_of_mem_df hw_mem hb_df)

end IteratedDF

/-! ## Section 3: Join Set `J⁺(S)` and Cytron et al. Theorem 1 (`J⁺(S) = DF⁺(S)`) -/

section JoinSetTheorem

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Single-Step Convergence / Join Predicate (`IsJoin G P z`):** vertex `z` is a join point of
set `P` if there exist two distinct reachable vertices `x ≠ y` satisfying `P` and two non-empty
paths `p : x →⁺ z` and `q : y →⁺ z` whose prefixes `p.dropLast` and `q.dropLast` are disjoint
(they share no vertex before arriving at `z`). -/
def IsJoin (G : CFG V) (P : V → Prop) (z : V) : Prop :=
  ∃ x y, P x ∧ P y ∧ x ≠ y ∧ G.Reachable x ∧ G.Reachable y ∧
    ∃ p q, G.PathPos x z p ∧ G.PathPos y z q ∧
      ∀ w, w ∈ p.dropLast → w ∈ q.dropLast → False

omit [Fintype V] [DecidableEq V] in
/-- Monotonicity of `IsJoin G` in the predicate `P`. -/
theorem isJoin_mono {G : CFG V} {P Q : V → Prop} (h : ∀ u, P u → Q u) {z : V}
    (hz : IsJoin G P z) : IsJoin G Q z := by
  obtain ⟨x, y, hx, hy, hxy, hxr, hyr, p, q, hp, hq, hdisj⟩ := hz
  exact ⟨x, y, h x hx, h y hy, hxy, hxr, hyr, p, q, hp, hq, hdisj⟩

/-- **Iterated Join Set (`JPlus G S z`, i.e. `J⁺(S)`):** the Knaster–Tarski least fixed point of
`T ↦ { z | IsJoin G (fun u => u ∈ S ∨ T u) z }`. -/
def JPlus (G : CFG V) (S : Finset V) (z : V) : Prop :=
  ∀ T : V → Prop, (∀ w, IsJoin G (fun u => u ∈ S ∨ T u) w → T w) → T z

omit [Fintype V] [DecidableEq V] in
/-- Least fixed-point induction principle for `JPlus G S`: if `T` is closed under
`IsJoin G (fun u => u ∈ S ∨ T u)`, then `JPlus G S z → T z`. -/
theorem jPlus_least {G : CFG V} {S : Finset V} {T : V → Prop}
    (hclosed : ∀ z, IsJoin G (fun u => u ∈ S ∨ T u) z → T z) :
    ∀ {z}, JPlus G S z → T z :=
  fun hz => hz T hclosed

omit [Fintype V] [DecidableEq V] in
/-- Closure rule for `JPlus G S`: any join of vertices in `S ∪ J⁺(S)` belongs to `J⁺(S)`. -/
theorem jPlus_step {G : CFG V} {S : Finset V} {z : V}
    (h : IsJoin G (fun u => u ∈ S ∨ JPlus G S u) z) : JPlus G S z := by
  intro T hclosed
  apply hclosed z
  exact isJoin_mono (fun u hu => hu.imp id (fun hj => hj T hclosed)) h

omit [Fintype V] [DecidableEq V] in
/-- **Fixed-Point Characterization of `JPlus`:** `JPlus G S z ↔ IsJoin G (S ∪ J⁺(S)) z`. -/
theorem jPlus_fixed {G : CFG V} {S : Finset V} (z : V) :
    JPlus G S z ↔ IsJoin G (fun u => u ∈ S ∨ JPlus G S u) z := by
  refine ⟨?_, jPlus_step⟩
  apply jPlus_least (T := fun w => IsJoin G (fun u => u ∈ S ∨ JPlus G S u) w)
  intro w hw
  exact isJoin_mono (fun u hu => hu.imp id jPlus_step) hw

omit [Fintype V] [DecidableEq V] in
/-- Every vertex in `JPlus G S` is reachable in `G`. -/
theorem reachable_of_jPlus {G : CFG V} {S : Finset V} {z : V} (hz : JPlus G S z) :
    G.Reachable z := by
  obtain ⟨x, _, _, _, _, hx_r, _, p, _, hp, _, _⟩ := (jPlus_fixed z).mp hz
  exact reachable_of_path hx_r hp.1

/-- Direction 1 helper: every vertex `z ∈ DF G u` for reachable `u ∈ S ∪ J⁺(S)` lies in
`JPlus G S` (assuming `G.entry` has no incoming edges and `G.entry ∈ S`). -/
private theorem jPlus_of_df {G : CFG V} {S : Finset V}
    (hEntryNoPred : ∀ u, ¬ G.Edge u G.entry) (hEntryMem : G.entry ∈ S)
    {u z : V} (hu_mem : u ∈ S ∨ JPlus G S u) (hz : z ∈ DF G u) :
    JPlus G S z := by
  obtain ⟨⟨p, hp_r, hep, hup⟩, hns_uz⟩ := (mem_df_iff G u z).mp hz
  have hz_ne_entry : z ≠ G.entry := by
    rintro rfl
    exact hEntryNoPred p hep
  have hu_ne_entry : u ≠ G.entry := by
    rintro rfl
    exact hns_uz ⟨G.dom_entry z, Ne.symm hz_ne_entry⟩
  have hu_r : G.Reachable u := reachable_of_dom hp_r hup
  -- Build α : PathPos G.entry z with u ∉ α.dropLast.
  have hα : ∃ α, G.PathPos G.entry z α ∧ u ∉ α.dropLast := by
    by_cases huz : u = z
    · subst huz
      obtain ⟨r, hr⟩ := hu_r
      obtain ⟨α, _, hαp, _, _, hu_not, _, _⟩ := hr.split_first hr.last_mem
      exact ⟨α, hαp.toPathPos_of_ne (Ne.symm hu_ne_entry), hu_not⟩
    · have hndom : ¬ G.Dom u z := fun hd => hns_uz ⟨hd, huz⟩
      have havoid : G.ReachableAvoiding u z := by
        by_contra h
        exact hndom (dom_iff_not_reachableAvoiding.mpr h)
      obtain ⟨α, hαp, hu_not⟩ := havoid
      exact ⟨α, hαp.toPathPos_of_ne (Ne.symm hz_ne_entry),
        fun h => hu_not (mem_of_mem_dropLast h)⟩
  obtain ⟨α, hα_pos, hu_not_α⟩ := hα
  -- Build β : PathPos u z via last-occurrence split of a path entry →* p, followed by p → z.
  obtain ⟨r, hr⟩ := hp_r
  obtain ⟨_, β₀, _, hβ₀, _, hu_not_tail, _, _⟩ := hr.split_last (hup r hr)
  have hβ_path : G.Path u z (β₀ ++ [z]) := hβ₀.snoc hep
  have hβ_pos : G.PathPos u z (β₀ ++ [z]) := ⟨hβ_path, by
    have := hβ₀.length_pos; simp; omega⟩
  have hβ_dl : (β₀ ++ [z]).dropLast = β₀ := List.dropLast_concat
  -- Prove α.dropLast and β.dropLast are disjoint using Dom u p.
  have hdisj : ∀ w, w ∈ α.dropLast → w ∈ (β₀ ++ [z]).dropLast → False := by
    intro w hwα hwβ
    rw [hβ_dl] at hwβ
    have hwu : w ≠ u := fun heq => hu_not_α (heq ▸ hwα)
    obtain ⟨α_last, hα_dl_path, _, _⟩ := hα_pos.split_snoc
    obtain ⟨α₁, _, hα₁, _, _, _, hsub_α₁, _⟩ := hα_dl_path.split_first hwα
    have hu_not_α₁ : u ∉ α₁ := fun h => hu_not_α (hsub_α₁ u h)
    have hβ₂_ex : ∃ β₂, G.Path w p β₂ ∧ u ∉ β₂ := by
      cases hβ₀ with
      | nil _ =>
          simp only [List.mem_singleton] at hwβ
          exact absurd hwβ hwu
      | @cons _ next _ tail _ htail =>
          have hw_tail : w ∈ tail := by
            rcases List.mem_cons.mp hwβ with rfl | h'
            · exact absurd rfl hwu
            · exact h'
          obtain ⟨_, β₂, _, hβ₂, _, _, _, hsub_β₂⟩ := htail.split_first hw_tail
          exact ⟨β₂, hβ₂, fun h => hu_not_tail (hsub_β₂ u h)⟩
    obtain ⟨β₂, hβ₂, hu_not_β₂⟩ := hβ₂_ex
    have hu_in : u ∈ α₁.dropLast ++ β₂ := hup _ (hα₁.append hβ₂)
    rcases mem_append_dropLast hu_in with h1 | h2
    · exact hu_not_α₁ h1
    · exact hu_not_β₂ h2
  exact jPlus_step ⟨G.entry, u, Or.inl hEntryMem, hu_mem, Ne.symm hu_ne_entry,
    G.reachable_entry, hu_r, α, β₀ ++ [z], hα_pos, hβ_pos, hdisj⟩

/-- **Direction 1 (`DF⁺(S) ⊆ J⁺(S)`):** if `G.entry` has no incoming edges and `G.entry ∈ S`,
then every vertex in `DFPlus G S` belongs to `JPlus G S`. -/
theorem jPlus_of_mem_dfPlus {G : CFG V} {S : Finset V}
    (hEntryNoPred : ∀ u, ¬ G.Edge u G.entry) (hEntryMem : G.entry ∈ S) :
    ∀ {z}, z ∈ DFPlus G S → JPlus G S z := by
  classical
  let JFin : Finset V := Finset.univ.filter (fun z => JPlus G S z)
  have hsub : DFPlus G S ⊆ JFin := by
    apply dfPlus_least G
    intro z hz
    obtain ⟨u, hu, hzu⟩ := (mem_dfSet_iff G (S ∪ JFin) z).mp hz
    have hu' : u ∈ S ∨ JPlus G S u := by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_filter.mp h2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, jPlus_of_df hEntryNoPred hEntryMem hu' hzu⟩
  intro z hz
  exact (Finset.mem_filter.mp (hsub hz)).2

omit [Fintype V] [DecidableEq V] in
/-- Helper for Direction 2: if `d = idom(z)` does not appear in `p.dropLast` for a non-empty path
`p : x →⁺ z`, then `d` dominates every vertex in `p.dropLast`. -/
private theorem dom_all_dropLast_of_idom_not_mem {G : CFG V} {x z d : V} {p : List V}
    (hp : G.PathPos x z p) (hd : G.IDom d z) (hd_not : d ∉ p.dropLast) :
    ∀ v, v ∈ p.dropLast → G.Dom d v := by
  obtain ⟨w, hpw, hew, _⟩ := hp.split_snoc
  have hdw : G.Dom d w := dom_of_edge_sdom hew hd.1
  have hgen : ∀ {u w' : V} {r : List V}, G.Path u w' r →
      G.Dom d w' → d ∉ r → ∀ v, v ∈ r → G.Dom d v := by
    intro u w' r hr
    induction hr with
    | nil u =>
        intro hdu _ v hv
        simp only [List.mem_singleton] at hv
        exact hv ▸ hdu
    | @cons a b c t he ht ih =>
        intro hdc hdnot v hv
        have hd_not_t : d ∉ t := fun h => hdnot (List.mem_cons_of_mem _ h)
        have hdb : G.Dom d b := ih hdc hd_not_t b ht.head_mem
        have hd_ne_b : d ≠ b := fun h => hd_not_t (h ▸ ht.head_mem)
        have hda : G.Dom d a := dom_of_edge_sdom he ⟨hdb, hd_ne_b⟩
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact hda
        · exact ih hdc hd_not_t v hvt
  exact hgen hpw hdw hd_not

/-- Helper for Direction 2: given a path `p : x →⁺ z` starting at a reachable vertex
`x ∈ S ∪ DFPlus G S` such that no vertex in `p.dropLast` strictly dominates `z`, we have
`z ∈ DFPlus G S`. -/
private theorem mem_dfPlus_of_pathPos_no_sdom {G : CFG V} {S : Finset V} {z : V} :
    ∀ n, ∀ {x : V} {p : List V}, p.length ≤ n →
      G.Reachable x → x ∈ S ∪ DFPlus G S → G.PathPos x z p →
      (∀ v, v ∈ p.dropLast → ¬ G.SDom v z) →
      z ∈ DFPlus G S := by
  intro n
  induction n with
  | zero =>
      intro x p hl _ _ hp _
      have := hp.2
      omega
  | succ k ih =>
      intro x p hl hx_r hx_mem hp hnosdom
      -- Find either that `x` dominates every vertex of `p.dropLast`, or a first edge `a → b`
      -- along `p.dropLast` where `Dom x a` and `¬ Dom x b`.
      have hwalk : ∀ {a : V} {q : List V}, G.Path a z q → 2 ≤ q.length →
          G.Reachable a → G.Dom x a →
          (∀ v, v ∈ q.dropLast → ¬ G.SDom v z) →
          q.length ≤ k + 1 →
          (∃ w, G.Reachable w ∧ G.Edge w z ∧ G.Dom x w) ∨
          (∃ m q₂, m ∈ DF G x ∧ G.Reachable m ∧ G.PathPos m z q₂ ∧
            q₂.length < q.length ∧ (∀ v, v ∈ q₂.dropLast → v ∈ q.dropLast)) := by
        clear ih hp hnosdom hl hx_r hx_mem
        intro a q hq
        induction hq with
        | nil _ =>
            intro h2; simp at h2
        | @cons a b c r he hr ihq =>
            intro h2 ha_r hxa hnos hql
            cases hr with
            | nil _ =>
                left
                exact ⟨a, ha_r, he, hxa⟩
            | cons he' hr' =>
                rename_i w₀ r₀
                have hb_r : G.Reachable b := reachable_of_edge ha_r he
                by_cases hxb : G.Dom x b
                · have hlen_sub : 2 ≤ (b :: r₀).length := by
                    have := hr'.length_pos; simp only [List.length_cons]; omega
                  have hnos_sub : ∀ v, v ∈ (b :: r₀).dropLast → ¬ G.SDom v c := by
                    intro v hv
                    apply hnos v
                    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r₀)]
                    exact List.mem_cons_of_mem _ hv
                  rcases ihq hlen_sub hb_r hxb hnos_sub
                      (by simp only [List.length_cons] at hql ⊢; omega) with
                    hfound | ⟨m, q₂, hm, hmr, hq₂, hlt, hsub⟩
                  · exact Or.inl hfound
                  · right
                    refine ⟨m, q₂, hm, hmr, hq₂,
                      by simp only [List.length_cons] at hlt ⊢; omega, fun v hv => ?_⟩
                    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r₀)]
                    exact List.mem_cons_of_mem _ (hsub v hv)
                · right
                  have hb_df : b ∈ DF G x :=
                    (mem_df_iff G x b).mpr ⟨⟨a, ha_r, he, hxa⟩, fun hs => hxb hs.1⟩
                  have hq₂ : G.PathPos b c (b :: r₀) :=
                    ⟨Path.cons he' hr', by have := hr'.length_pos; simp only [List.length_cons]; omega⟩
                  refine ⟨b, b :: r₀, hb_df, hb_r, hq₂, by simp, fun v hv => ?_⟩
                  rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r₀)]
                  exact List.mem_cons_of_mem _ hv
      rcases hwalk hp.1 hp.2 hx_r (G.dom_refl x) hnosdom hl with
        ⟨w, hw_r, hew, hxw⟩ | ⟨m, q₂, hm_df, hm_r, hq₂, hlt, hsub⟩
      · have hns_xz : ¬ G.SDom x z := hnosdom x hp.head_mem_dropLast
        have hz_df : z ∈ DF G x := (mem_df_iff G x z).mpr ⟨⟨w, hw_r, hew, hxw⟩, hns_xz⟩
        exact mem_dfPlus_of_mem_df hx_mem hz_df
      · have hm_mem : m ∈ S ∪ DFPlus G S :=
          Finset.mem_union_right S (mem_dfPlus_of_mem_df hx_mem hm_df)
        exact ih (by omega) hm_r hm_mem hq₂ (fun v hv => hnosdom v (hsub v hv))

/-- **Direction 2 (`J⁺(S) ⊆ DF⁺(S)`):** if `G.entry` has no incoming edges, then every vertex in
`JPlus G S` belongs to `DFPlus G S`. -/
theorem mem_dfPlus_of_jPlus {G : CFG V} {S : Finset V}
    (hEntryNoPred : ∀ u, ¬ G.Edge u G.entry) :
    ∀ {z}, JPlus G S z → z ∈ DFPlus G S := by
  apply jPlus_least
  intro z hjoin
  obtain ⟨x, y, hx, hy, _, hx_r, hy_r, p, q, hp, hq, hdisj⟩ := hjoin
  obtain ⟨w, _, hew, _⟩ := hp.split_snoc
  have hz_r : G.Reachable z := reachable_of_path hx_r hp.1
  have hz_ne_entry : z ≠ G.entry := by
    rintro rfl
    exact hEntryNoPred w hew
  obtain ⟨d, _, hid_dz⟩ := domParent_isSome_of_reachable_ne_entry G hz_r hz_ne_entry
  have hnot_both : d ∉ p.dropLast ∨ d ∉ q.dropLast := by
    by_cases hdp : d ∈ p.dropLast
    · exact Or.inr (fun hdq => hdisj d hdp hdq)
    · exact Or.inl hdp
  rcases hnot_both with hdp | hdq
  · have hdom_all := dom_all_dropLast_of_idom_not_mem hp hid_dz hdp
    have hnosdom : ∀ v, v ∈ p.dropLast → ¬ G.SDom v z := by
      intro v hv hvz
      have hdv : G.Dom d v := hdom_all v hv
      have hvd : G.Dom v d := hid_dz.2 v hvz
      have hv_r : G.Reachable v := reachable_of_dom hz_r hvz.1
      exact hdp (dom_antisymm hv_r hdv hvd ▸ hv)
    have hx_u : x ∈ S ∪ DFPlus G S := Finset.mem_union.mpr hx
    exact mem_dfPlus_of_pathPos_no_sdom p.length (Nat.le_refl _) hx_r hx_u hp hnosdom
  · have hdom_all := dom_all_dropLast_of_idom_not_mem hq hid_dz hdq
    have hnosdom : ∀ v, v ∈ q.dropLast → ¬ G.SDom v z := by
      intro v hv hvz
      have hdv : G.Dom d v := hdom_all v hv
      have hvd : G.Dom v d := hid_dz.2 v hvz
      have hv_r : G.Reachable v := reachable_of_dom hz_r hvz.1
      exact hdq (dom_antisymm hv_r hdv hvd ▸ hv)
    have hy_u : y ∈ S ∪ DFPlus G S := Finset.mem_union.mpr hy
    exact mem_dfPlus_of_pathPos_no_sdom q.length (Nat.le_refl _) hy_r hy_u hq hnosdom

/-- **Cytron et al. (1991) Theorem 1 (`J⁺(S) = DF⁺(S)`):** whenever `G.entry` has no incoming
edges and `G.entry ∈ S`, the iterated join set `JPlus G S` equals the iterated dominance frontier
`DFPlus G S` exactly. -/
theorem jPlus_iff_mem_dfPlus {G : CFG V} {S : Finset V}
    (hEntryNoPred : ∀ u, ¬ G.Edge u G.entry) (hEntryMem : G.entry ∈ S) (z : V) :
    JPlus G S z ↔ z ∈ DFPlus G S :=
  ⟨mem_dfPlus_of_jPlus hEntryNoPred, jPlus_of_mem_dfPlus hEntryNoPred hEntryMem⟩

end JoinSetTheorem

/-! ## Section 4: Reverse CFG, Post-Dominance, and Control Dependence Graph (`CDG`) -/

section ControlDependence

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Predicate asserting that `Grev` is the exact reverse CFG of `G` rooted at `exit`:
its entry is `exit`, and `Grev.Edge u v ↔ G.Edge v u`. -/
structure IsReverseCFG (G : CFG V) (exit : V) (Grev : CFG V) : Prop where
  -- Entry of the reverse CFG is `exit`.
  entry_eq : Grev.entry = exit
  -- Every directed edge of `Grev` is the exact reverse of a directed edge of `G`.
  edge_iff : ∀ u v, Grev.Edge u v ↔ G.Edge v u

/-- Computable reverse CFG construction given an explicit list `verts` enumerating all vertices. -/
def revCFGOfList (G : CFG V) (exit : V) (verts : List V) : CFG V where
  entry := exit
  succ := fun u => verts.filter (fun p => decide (G.Edge p u))

omit [Fintype V] in
/-- Whenever `verts` contains every vertex of `V`, `revCFGOfList G exit verts` is an exact
reverse CFG of `G` rooted at `exit`. -/
theorem isReverseCFG_revCFGOfList (G : CFG V) (exit : V) (verts : List V)
    (hfull : ∀ v : V, v ∈ verts) :
    IsReverseCFG G exit (revCFGOfList G exit verts) where
  entry_eq := rfl
  edge_iff := fun u v => by
    simp only [revCFGOfList, CFG.Edge, List.mem_filter, hfull v, true_and]
    exact decide_eq_true_iff

/-- Fully computable reverse CFG specialized to `Fin n` using `List.finRange n`. -/
def revCFGFin {n : Nat} (G : CFG (Fin n)) (exit : Fin n) : CFG (Fin n) :=
  revCFGOfList G exit (List.finRange n)

/-- `revCFGFin G exit` is an exact reverse CFG of `G` rooted at `exit`. -/
theorem isReverseCFG_revCFGFin {n : Nat} (G : CFG (Fin n)) (exit : Fin n) :
    IsReverseCFG G exit (revCFGFin G exit) :=
  isReverseCFG_revCFGOfList G exit (List.finRange n) (fun v => List.mem_finRange v)

/-- Canonical reverse CFG on any `[Fintype V]` (using `Finset.univ.toList`). -/
noncomputable def revCFG (G : CFG V) (exit : V) : CFG V :=
  revCFGOfList G exit Finset.univ.toList

/-- `revCFG G exit` is an exact reverse CFG of `G` rooted at `exit`. -/
theorem isReverseCFG_revCFG (G : CFG V) (exit : V) :
    IsReverseCFG G exit (revCFG G exit) :=
  isReverseCFG_revCFGOfList G exit Finset.univ.toList (fun v => Finset.mem_toList.mpr (Finset.mem_univ v))

omit [Fintype V] [DecidableEq V] in
/-- Reversing a path in `G` yields a path in any reverse CFG `Grev` with the reversed vertex list. -/
theorem path_reverse_of_isReverseCFG {G Grev : CFG V} {exit : V}
    (hrev : IsReverseCFG G exit Grev) {u v : V} {p : List V} (hp : G.Path u v p) :
    Grev.Path v u p.reverse := by
  induction hp with
  | nil u => exact Path.nil u
  | @cons a b c r he hr ih =>
      rw [List.reverse_cons]
      exact ih.snoc ((hrev.edge_iff b a).mpr he)

omit [Fintype V] [DecidableEq V] in
/-- Reversing a path in `Grev` yields a forward path in `G` with the reversed vertex list. -/
theorem path_forward_of_isReverseCFG {G Grev : CFG V} {exit : V}
    (hrev : IsReverseCFG G exit Grev) {u v : V} {p : List V} (hp : Grev.Path u v p) :
    G.Path v u p.reverse := by
  induction hp with
  | nil u => exact Path.nil u
  | @cons a b c r he hr ih =>
      rw [List.reverse_cons]
      exact ih.snoc ((hrev.edge_iff a b).mp he)

/-- Post-reachability (`PostReachable G exit v`): there is a forward path from `v` to `exit` in `G`. -/
def PostReachable (G : CFG V) (exit v : V) : Prop :=
  G.ReachableFrom v exit

/-- **Post-Dominance (`PostDom G exit u v`):** every forward path from `v` to `exit` in `G`
passes through `u`. -/
def PostDom (G : CFG V) (exit u v : V) : Prop :=
  ∀ p, G.Path v exit p → u ∈ p

/-- **Strict Post-Dominance (`SPostDom G exit u v`):** `u` post-dominates `v` and `u ≠ v`. -/
def SPostDom (G : CFG V) (exit u v : V) : Prop :=
  PostDom G exit u v ∧ u ≠ v

omit [Fintype V] [DecidableEq V] in
/-- Post-reachability in `G` coincides with reachability in any reverse CFG `Grev`. -/
theorem postReachable_iff_rev_reachable {G Grev : CFG V} {exit : V}
    (hrev : IsReverseCFG G exit Grev) (v : V) :
    PostReachable G exit v ↔ Grev.Reachable v := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.reverse, ?_⟩
    rw [hrev.entry_eq]
    exact path_reverse_of_isReverseCFG hrev hp
  · rintro ⟨p, hp⟩
    rw [hrev.entry_eq] at hp
    exact ⟨p.reverse, path_forward_of_isReverseCFG hrev hp⟩

omit [Fintype V] [DecidableEq V] in
/-- Post-dominance in `G` coincides with dominance in any reverse CFG `Grev`. -/
theorem postDom_iff_rev_dom {G Grev : CFG V} {exit : V}
    (hrev : IsReverseCFG G exit Grev) (u v : V) :
    PostDom G exit u v ↔ Grev.Dom u v := by
  constructor
  · intro hpd p hp
    rw [hrev.entry_eq] at hp
    have hmem : u ∈ p.reverse := hpd p.reverse (path_forward_of_isReverseCFG hrev hp)
    exact List.mem_reverse.mp hmem
  · intro hdom p hp
    have hp' : Grev.Path Grev.entry v p.reverse := by
      rw [hrev.entry_eq]; exact path_reverse_of_isReverseCFG hrev hp
    exact List.mem_reverse.mp (hdom p.reverse hp')

omit [Fintype V] [DecidableEq V] in
/-- Strict post-dominance in `G` coincides with strict dominance in any reverse CFG `Grev`. -/
theorem spostDom_iff_rev_sdom {G Grev : CFG V} {exit : V}
    (hrev : IsReverseCFG G exit Grev) (u v : V) :
    SPostDom G exit u v ↔ Grev.SDom u v := by
  unfold SPostDom SDom
  rw [postDom_iff_rev_dom hrev]

/-- **Control Dependence (`ControlDep G exit x y`):** node `y` is control-dependent on node `x`
(Cytron et al. 1991 Section 6 / Ferrante–Ottenstein–Warren 1987) iff `x` has a post-reachable
successor `w` post-dominated by `y`, while `y` does not strictly post-dominate `x`. -/
def ControlDep (G : CFG V) (exit x y : V) : Prop :=
  (∃ w, G.Edge x w ∧ PostReachable G exit w ∧ PostDom G exit y w) ∧ ¬ SPostDom G exit y x

/-- Reverse Dominance Frontier computed with respect to an explicit reverse CFG `Grev`. -/
def RDFOf (Grev : CFG V) (y : V) : Finset V :=
  DF Grev y

/-- Canonical **Reverse Dominance Frontier (`RDF G exit y`):** dominance frontier of `y` in
`revCFG G exit`. -/
noncomputable def RDF (G : CFG V) (exit y : V) : Finset V :=
  RDFOf (revCFG G exit) y

/-- Computable **Reverse Dominance Frontier on `Fin n` (`RDFFin G exit y`)**. -/
def RDFFin {n : Nat} (G : CFG (Fin n)) (exit y : Fin n) : Finset (Fin n) :=
  RDFOf (revCFGFin G exit) y

/-- **Cytron et al. Control Dependence Theorem (generic reverse CFG form):** for any reverse CFG
`Grev` of `G` rooted at `exit`, `y` is control-dependent on `x` if and only if
`x ∈ RDFOf Grev y`. -/
theorem controlDep_iff_mem_rdfOf {G Grev : CFG V} {exit : V}
    (hrev : IsReverseCFG G exit Grev) (x y : V) :
    ControlDep G exit x y ↔ x ∈ RDFOf Grev y := by
  unfold ControlDep RDFOf
  rw [mem_df_iff, spostDom_iff_rev_sdom hrev]
  constructor
  · rintro ⟨⟨w, he, hpr, hpd⟩, hns⟩
    refine ⟨⟨w, (postReachable_iff_rev_reachable hrev w).mp hpr,
      (hrev.edge_iff w x).mpr he, (postDom_iff_rev_dom hrev y w).mp hpd⟩, hns⟩
  · rintro ⟨⟨w, hwr, he, hdom⟩, hns⟩
    refine ⟨⟨w, (hrev.edge_iff w x).mp he,
      (postReachable_iff_rev_reachable hrev w).mpr hwr,
      (postDom_iff_rev_dom hrev y w).mpr hdom⟩, hns⟩

/-- **Cytron et al. Control Dependence Theorem (`controlDep_iff_mem_rdf`):** `y` is
control-dependent on `x` if and only if `x ∈ RDF G exit y`. -/
theorem controlDep_iff_mem_rdf (G : CFG V) (exit x y : V) :
    ControlDep G exit x y ↔ x ∈ RDF G exit y :=
  controlDep_iff_mem_rdfOf (isReverseCFG_revCFG G exit) x y

/-- Computable `Fin n` Control Dependence Theorem: `ControlDep G exit x y ↔ x ∈ RDFFin G exit y`. -/
theorem controlDep_iff_mem_rdfFin {n : Nat} (G : CFG (Fin n)) (exit x y : Fin n) :
    ControlDep G exit x y ↔ x ∈ RDFFin G exit y :=
  controlDep_iff_mem_rdfOf (isReverseCFG_revCFGFin G exit) x y

/-- **Control Dependence Graph (`CDG`)** represented as a finite directed graph whose edges
`x →_CDG y` record that `y` is control-dependent on `x`. -/
def cdgPredOf (Grev : CFG V) (y : V) : Finset V :=
  RDFOf Grev y

/-- Successors of `x` in the Control Dependence Graph (`{ y | y is control-dependent on x }`),
computed with respect to a reverse CFG `Grev`. -/
def cdgSuccOf (Grev : CFG V) (x : V) : Finset V :=
  Finset.univ.filter (fun y => x ∈ RDFOf Grev y)

/-- Membership in `cdgSuccOf Grev x` is equivalent to `ControlDep G exit x y`. -/
theorem mem_cdgSuccOf_iff {G Grev : CFG V} {exit : V}
    (hrev : IsReverseCFG G exit Grev) (x y : V) :
    y ∈ cdgSuccOf Grev x ↔ ControlDep G exit x y := by
  simp [cdgSuccOf, controlDep_iff_mem_rdfOf hrev]

omit [Fintype V] [DecidableEq V] in
/-- **Ferrante–Ottenstein–Warren Two-Branch Witness (`controlDep_implies_two_branches`):** if
`exit` has no outgoing edges and `y` is control-dependent on `x` with `x ≠ y`, then `x` has a
post-reachable successor `w₁` forced to visit `y` on every path to `exit` AND a distinct
successor `w₂ ≠ w₁` from which `exit` is reachable along a path avoiding `y` (so `x` must be a
genuine conditional branch). -/
theorem controlDep_implies_two_branches {G : CFG V} {exit x y : V}
    (hExitNoSucc : ∀ v, ¬ G.Edge exit v)
    (hcd : ControlDep G exit x y) (hne : x ≠ y) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Edge x w₁ ∧ G.Edge x w₂ ∧
      PostDom G exit y w₁ ∧ (∃ p, G.Path w₂ exit p ∧ y ∉ p) := by
  obtain ⟨⟨w₁, he₁, _, hpd₁⟩, hns⟩ := hcd
  have hnpd : ¬ PostDom G exit y x := fun h => hns ⟨h, Ne.symm hne⟩
  have hex : ∃ p, G.Path x exit p ∧ y ∉ p := by
    by_contra h
    apply hnpd
    intro p hp
    by_contra hy
    exact h ⟨p, hp, hy⟩
  obtain ⟨p, hp, hy_not_p⟩ := hex
  cases hp with
  | nil _ =>
      exact absurd he₁ (hExitNoSucc w₁)
  | @cons _ w₂ _ r he₂ hr =>
      have hy_not_r : y ∉ r := fun h => hy_not_p (List.mem_cons_of_mem _ h)
      have hw_ne : w₁ ≠ w₂ := by
        rintro rfl
        exact hy_not_r (hpd₁ r hr)
      exact ⟨w₁, w₂, hw_ne, he₁, he₂, hpd₁, ⟨r, hr, hy_not_r⟩⟩

end ControlDependence

end PNP.Cytron91DominanceFrontierSSACore
