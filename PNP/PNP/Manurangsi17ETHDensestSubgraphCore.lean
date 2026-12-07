/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.BirthdayRepetitionDenseCSPSoSGapCore
import PNP.BH92IndSetApproximationTheorem
import PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore

/-!
# Manurangsi (2017): Almost-Polynomial Ratio `ETH`-Hardness of Densest `k`-Subgraph

Formalization of the Densest `k`-Subgraph (`DkS`) combinatorial foundation, the label-extended
CSP-to-`DkS` tuple-graph reduction, the `ETH`-conditional `n^{1 / (log log n)^c}` and
`GapETH`-conditional `n^{o(1)}` inapproximability lower bounds of:

- Pasin Manurangsi (*STOC 2017*, `doi:10.1145/3055399.3055412`),

contrasted against:

1. Boppana–Halldórsson (`1992`, `doi:10.1007/bf01994876`) worst-case `O(n / log² n)`
   independent-set / clique approximations and Erdős (`1947`) Ramsey ceilings in
   `PNP.BH92IndSetApproximationTheorem`, and
2. Average-case Planted Clique `o(√n)` Sum-of-Squares lower bounds and `TreeResProof` contrasts in
   `PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore`.

## Main Components

1. **Exact Densest `k`-Subgraph (`DkS`) Formulation (`Section 1`):**
   - `dksEdgeCount G S` (induced edge count over ordered vertex pairs), exact upper bound
     `dksEdgeCount_le_choose_two`, and exact clique equivalence
     `dksEdgeCount_eq_choose_iff_isClique`.
   - `dksMaxEdges G k` and `dksMaxEdges_eq_clique_iff`: `dksMaxEdges G k = Nat.choose k 2 ↔
     HasClique G k` for all `2 ≤ k ≤ N`, plus concrete `decide` witnesses on `K_4`, `K_4 - e`,
     and `C_5`.
2. **Label-Extended Tuple Graph Reduction & Completeness (`Section 2`):**
   - `manurangsiLabelGraph` and computable `manurangsiTupleGraph I tuples` over `t`-tuple partial
     assignments of a `DenseCSP k n q` instance.
   - `manurangsiTupleGraph_complete`: every satisfiable `DenseCSP` yields a clique of size
     `tuples.length` (`1`-density subgraph) in `manurangsiTupleGraph I tuples`.
3. **`ETH` (`n^{1 / (log log n)^c}`) & `GapETH` (`n^{o(1)}`) Lower Bounds (`Section 3`):**
   - `dksGapPromise ρ`, concrete ratio `manurangsiETHRatio c N`, `manurangsi17_eth_dks_hardness`,
     and strengthened `GapETH` hardness `manurangsi17_gapeth_dks_hardness` bridged to `ETH` via
     `gapETH_implies_eth`.
4. **`BH92` Ramsey & `BHKKMP` Planted Clique `SoS` Contrasts & Scope Guard (`Section 4`):**
   - Equivalence between `SimpleGraphSpec N` and `BHGraph N` (`dksMaxEdges_bhGraph_eq_clique`),
     `dks_vs_bh92_ramsey_contrast`, `dks_vs_bhkkmp_planted_clique_contrast`, and
     `dks_planted_clique_sos_scope_guard`.

## Prior-Art Credit

Complements `https://github.com/cslib-community/cslib-frontier` (`GapETH.lean`) without duplicating
its fine-grained SAT formulations, and builds on `PNP.IPZSERFReductionsAndETHSETH`,
`PNP.BirthdayRepetitionDenseCSPSoSGapCore`, `PNP.BH92IndSetApproximationTheorem`, and
`PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore`.
-/

set_option autoImplicit false

namespace PNP.Manurangsi17ETHDensestSubgraphCore

open Finset

/-! ## Section 1: Exact Densest `k`-Subgraph (`DkS`) Definitions & Clique Characterization -/

section DkSDefinitions

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IPZSERFReductionsAndETHSETH (HasClique)

/-- Ordered vertex pairs `(u, v)` in `S ×ˢ S` with `u.1 < v.1`. -/
def dksOrderedPairs {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (S ×ˢ S).filter fun p => p.1.1 < p.2.1

/-- Number of undirected edges induced by `S ⊆ Fin N` in `G`. -/
def dksEdgeCount {N : ℕ} (G : SimpleGraphSpec N) (S : Finset (Fin N)) : ℕ :=
  ((dksOrderedPairs S).filter fun p => G.adj p.1 p.2 = true).card

/-- Number of unordered vertex pairs in `S` equals `Nat.choose S.card 2`. -/
theorem card_dksOrderedPairs_eq_choose_two {N : ℕ} (S : Finset (Fin N)) :
    (dksOrderedPairs S).card = Nat.choose S.card 2 := by
  have hbij : (dksOrderedPairs S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro p hp
      rw [dksOrderedPairs, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hu, hv⟩, hlt⟩
      have hne : p.1 ≠ p.2 := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rw [Finset.mem_singleton.mp hx']; exact hv
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [dksOrderedPairs, Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.1.1 < p₁.2.1 := hp₁.2
      have h2 : p₂.1.1 < p₂.2.1 := hp₂.2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin N)) := by
        rw [heq]; exact Finset.mem_insert_self _ _
      have hm4 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin N)) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
      have hfst : p₁.1 = p₂.1 := by
        rcases hm1 with ha | ha <;> rcases hm3 with hc | hc
        · exact ha
        · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hc; omega
        · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hc; omega
        · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hc; omega
      have hsnd : p₁.2 = p₂.2 := by
        rcases hm2 with hb | hb
        · exfalso; rw [hb, ← hfst] at h1; omega
        · exact hb
      exact Prod.ext hfst hsnd
    · intro P hP
      obtain ⟨hPS, hP2⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP2
      have huS : u ∈ S := hPS (Finset.mem_insert_self _ _)
      have hvS : v ∈ S := hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · refine ⟨(u, v), ?_, rfl⟩
        rw [dksOrderedPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨huS, hvS⟩, hlt⟩
      · exact absurd (Fin.ext heq) huv
      · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩
        rw [dksOrderedPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hvS, huS⟩, hgt⟩
  rw [hbij, Finset.card_powersetCard]

/-- Every vertex subset `S` induces at most `Nat.choose S.card 2` edges. -/
theorem dksEdgeCount_le_choose_two {N : ℕ} (G : SimpleGraphSpec N) (S : Finset (Fin N)) :
    dksEdgeCount G S ≤ Nat.choose S.card 2 := by
  rw [← card_dksOrderedPairs_eq_choose_two S]
  exact Finset.card_filter_le _ _

/-- Subset `S` induces all `Nat.choose S.card 2` edges iff its vertices form a clique in `G`. -/
theorem dksEdgeCount_eq_choose_iff_isClique {N : ℕ} (G : SimpleGraphSpec N) (S : Finset (Fin N)) :
    dksEdgeCount G S = Nat.choose S.card 2 ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true := by
  rw [← card_dksOrderedPairs_eq_choose_two S]
  constructor
  · intro heq u hu v hv huv
    have hfull : (dksOrderedPairs S).filter (fun p => G.adj p.1 p.2 = true) = dksOrderedPairs S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq heq.symm)
    rcases lt_trichotomy u.1 v.1 with hlt | hveq | hgt
    · have hp : (u, v) ∈ dksOrderedPairs S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hlt⟩
      rw [← hfull] at hp
      exact (Finset.mem_filter.mp hp).2
    · exact absurd (Fin.ext hveq) huv
    · have hp : (v, u) ∈ dksOrderedPairs S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hgt⟩
      rw [← hfull] at hp
      rw [G.symm]
      exact (Finset.mem_filter.mp hp).2
  · intro hcl
    unfold dksEdgeCount
    rw [Finset.filter_true_of_mem]
    intro p hp
    rw [dksOrderedPairs, Finset.mem_filter, Finset.mem_product] at hp
    exact hcl p.1 hp.1.1 p.2 hp.1.2 (Fin.ne_of_val_ne (Nat.ne_of_lt hp.2))

/-- Maximum number of edges induced by any `k`-vertex subgraph of `G`. -/
def dksMaxEdges {N : ℕ} (G : SimpleGraphSpec N) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin N)).powersetCard k).sup (dksEdgeCount G)

/-- For every `G` and `k`, `dksMaxEdges G k ≤ Nat.choose k 2`. -/
theorem dksMaxEdges_le_choose_two {N : ℕ} (G : SimpleGraphSpec N) (k : ℕ) :
    dksMaxEdges G k ≤ Nat.choose k 2 := by
  refine Finset.sup_le fun S hS => ?_
  have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [← hSk]
  exact dksEdgeCount_le_choose_two G S

/-- **Exact `DkS`-to-Clique Equivalence (`dksMaxEdges_eq_clique_iff`):**
For `2 ≤ k`, `G` achieves maximum `k`-subgraph edge count `Nat.choose k 2` iff `G` contains a
`k`-clique. -/
theorem dksMaxEdges_eq_clique_iff {N k : ℕ} (G : SimpleGraphSpec N) (hk : 2 ≤ k) :
    dksMaxEdges G k = Nat.choose k 2 ↔ HasClique G k := by
  have hpos : 0 < Nat.choose k 2 := Nat.choose_pos hk
  constructor
  · intro heq
    have hne : ((Finset.univ : Finset (Fin N)).powersetCard k).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [dksMaxEdges, hemp, Finset.sup_empty, Nat.bot_eq_zero] at heq
      omega
    obtain ⟨S, hS, hS_eq⟩ := Finset.exists_mem_eq_sup _ hne (dksEdgeCount G)
    change dksMaxEdges G k = dksEdgeCount G S at hS_eq
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hcl_eq : dksEdgeCount G S = Nat.choose S.card 2 := by rw [hSk, ← hS_eq, heq]
    exact ⟨S, hSk, (dksEdgeCount_eq_choose_iff_isClique G S).mp hcl_eq⟩
  · rintro ⟨S, hSk, hcl⟩
    have hS : S ∈ (Finset.univ : Finset (Fin N)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩
    have hle := dksMaxEdges_le_choose_two G k
    have hge : Nat.choose k 2 ≤ dksMaxEdges G k := by
      have hcnt : dksEdgeCount G S = Nat.choose k 2 := by
        rw [← hSk]
        exact (dksEdgeCount_eq_choose_iff_isClique G S).mpr hcl
      rw [← hcnt]
      exact Finset.le_sup (f := dksEdgeCount G) hS
    omega

/-- Edge density of a `k`-vertex subset `S` relative to `K_k`. -/
def dksDensity {N : ℕ} (G : SimpleGraphSpec N) (S : Finset (Fin N)) : ℚ :=
  (dksEdgeCount G S : ℚ) / (Nat.choose S.card 2 : ℚ)

/-- Concrete `decide`-verified `DkS` edge-count separation on `K_4`, `K_4 - e`, and `C_5`:
`K_4` reaches `6 = C(4, 2)` edges, `K_4 - e` has `5 < 6`, and `C_5` has at most `2 < 3 = C(3, 2)`
edges on any 3 vertices and `3 < 6` edges on any 4 vertices. -/
theorem dks_concrete_small_graphs_decide :
    let k4 : SimpleGraphSpec 4 :=
      { adj := fun u v => decide (u ≠ v)
        symm := fun u v => by simp only [ne_comm]
        irrefl := fun u => by simp }
    let k4MinusEdge : SimpleGraphSpec 4 :=
      { adj := fun u v => decide (u ≠ v) && !((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
        symm := fun u v => by fin_cases u <;> fin_cases v <;> decide
        irrefl := fun u => by simp }
    let c5 : SimpleGraphSpec 5 :=
      { adj := fun u v => decide ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1)
        symm := fun u v => by simp only [or_comm]
        irrefl := fun u => by fin_cases u <;> decide }
    dksMaxEdges k4 4 = 6 ∧
    dksMaxEdges k4MinusEdge 4 = 5 ∧
    dksMaxEdges c5 3 = 2 ∧
    dksMaxEdges c5 4 = 3 := by
  decide

end DkSDefinitions

/-! ## Section 2: Label-Extended Tuple-CSP Graph Construction (`manurangsiTupleGraph`) -/

section LabelTupleGraph

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IPZSERFReductionsAndETHSETH (HasClique)
open PNP.BirthdayRepetitionDenseCSPSoSGapCore (DenseCSP)

/-- Generic symmetric label-pair graph over `U` variable-tuple blocks and alphabet `Fin A`: two
vertices `(u, a)` and `(v, b)` (`u ≠ v`) are adjacent iff `compat u a v b = true`. -/
noncomputable def manurangsiLabelGraph {U A : ℕ}
    (compat : Fin U → Fin A → Fin U → Fin A → Bool)
    (hsym : ∀ u₁ a₁ u₂ a₂, compat u₁ a₁ u₂ a₂ = compat u₂ a₂ u₁ a₁) :
    SimpleGraphSpec (U * A) where
  adj x y :=
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    decide (px.1 ≠ py.1) && compat px.1 px.2 py.1 py.2
  symm x y := by
    dsimp only
    rw [hsym]
    simp only [ne_comm]
  irrefl x := by simp

/-- Perfect completeness of `manurangsiLabelGraph`: any label assignment `σ : Fin U → Fin A`
making every distinct block pair compatible induces an exact `U`-clique and `Nat.choose U 2`
maximum edges when `2 ≤ U`. -/
theorem manurangsiLabelGraph_complete {U A : ℕ}
    (compat : Fin U → Fin A → Fin U → Fin A → Bool)
    (hsym : ∀ u₁ a₁ u₂ a₂, compat u₁ a₁ u₂ a₂ = compat u₂ a₂ u₁ a₁)
    (σ : Fin U → Fin A) (hcomp : ∀ u v, u ≠ v → compat u (σ u) v (σ v) = true) :
    HasClique (manurangsiLabelGraph compat hsym) U ∧
      (2 ≤ U → dksMaxEdges (manurangsiLabelGraph compat hsym) U = Nat.choose U 2) := by
  let f : Fin U → Fin (U * A) := fun u => finProdFinEquiv (u, σ u)
  have hfinj : Function.Injective f := by
    intro u₁ u₂ heq
    have h := congrArg (fun x => (finProdFinEquiv.symm x).1) heq
    simpa [f] using h
  have hcl : HasClique (manurangsiLabelGraph compat hsym) U := by
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    · intro x hx y hy hxy
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
      have huv : u ≠ v := fun h => hxy (congrArg f h)
      simp only [manurangsiLabelGraph, f, finProdFinEquiv.symm_apply_apply, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨huv, hcomp u v huv⟩
  exact ⟨hcl, fun hU => (dksMaxEdges_eq_clique_iff _ hU).mpr hcl⟩

/-- Check whether local `Fin t → Fin q` assignments `α₁, α₂` agree on every shared variable
between tuples `τ₁, τ₂ : Fin t → Fin n`. -/
def tupleOverlapAgree {n q t : ℕ} (τ₁ τ₂ : Fin t → Fin n)
    (α₁ α₂ : Fin t → Fin q) : Bool :=
  (List.finRange t).all fun p =>
    (List.finRange t).all fun r =>
      if τ₁ p == τ₂ r then α₁ p == α₂ r else true

/-- Symmetry of `tupleOverlapAgree`. -/
theorem tupleOverlapAgree_symm {n q t : ℕ} (τ₁ τ₂ : Fin t → Fin n)
    (α₁ α₂ : Fin t → Fin q) :
    tupleOverlapAgree τ₁ τ₂ α₁ α₂ = tupleOverlapAgree τ₂ τ₁ α₂ α₁ := by
  have hiff : tupleOverlapAgree τ₁ τ₂ α₁ α₂ = true ↔ tupleOverlapAgree τ₂ τ₁ α₂ α₁ = true := by
    unfold tupleOverlapAgree
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left]
    have hdir : ∀ {τ₁' τ₂' : Fin t → Fin n} {α₁' α₂' : Fin t → Fin q},
        (∀ p r, (if (τ₁' p == τ₂' r) = true then α₁' p == α₂' r else true) = true) →
        ∀ r p, (if (τ₂' r == τ₁' p) = true then α₂' r == α₁' p else true) = true := by
      intro τ₁' τ₂' α₁' α₂' h r p
      split_ifs with heq
      · have hp := h p r
        have heq' : τ₁' p = τ₂' r := (beq_iff_eq.mp heq).symm
        split_ifs at hp with hp'
        · exact beq_iff_eq.mpr (beq_iff_eq.mp hp).symm
        · exact absurd (beq_iff_eq.mpr heq') hp'
      · rfl
    exact ⟨fun h => hdir h, fun h => hdir h⟩
  exact Bool.eq_iff_iff.mpr hiff

private lemma find?_some_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {a : α}, xs.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
      rw [List.find?_cons] at h
      cases hpx : p x
      · simp only [hpx] at h
        exact find?_some_true p xs h
      · simp only [hpx, Option.some.injEq] at h
        rw [← h, hpx]

/-- Symmetric merged lookup: finds the value assigned to `v` in `τ₁` first if present, else `τ₂`,
independent of tuple order whenever `tupleOverlapAgree τ₁ τ₂ α₁ α₂ = true`. -/
def mergedTupleLookup {n q t : ℕ} (τ₁ τ₂ : Fin t → Fin n) (α₁ α₂ : Fin t → Fin q)
    (v : Fin n) : Option (Fin q) :=
  match (List.finRange t).find? fun p => τ₁ p == v with
  | some p => some (α₁ p)
  | none => ((List.finRange t).find? fun r => τ₂ r == v).map α₂

/-- Correctness of `mergedTupleLookup` for a global assignment `α*`. -/
theorem mergedTupleLookup_of_global {n q t : ℕ} {τ₁ τ₂ : Fin t → Fin n}
    (αg : Fin n → Fin q) (v : Fin n) :
    ∀ x ∈ mergedTupleLookup τ₁ τ₂ (fun p => αg (τ₁ p)) (fun r => αg (τ₂ r)) v, x = αg v := by
  intro x hx
  unfold mergedTupleLookup at hx
  cases hf1 : (List.finRange t).find? fun p => τ₁ p == v with
  | some p =>
      rw [hf1] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      have hpred := find?_some_true (fun p => τ₁ p == v) _ hf1
      simp only [beq_iff_eq] at hpred
      rw [← hx, hpred]
  | none =>
      rw [hf1] at hx
      simp only [Option.mem_def, Option.map_eq_some_iff] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hpred := find?_some_true (fun r => τ₂ r == v) _ hr
      simp only [beq_iff_eq] at hpred
      rw [hpred]

/-- When `tupleOverlapAgree τ₁ τ₂ α₁ α₂ = true`, `mergedTupleLookup` is symmetric in `((τ₁,α₁),(τ₂,α₂))`. -/
theorem mergedTupleLookup_symm {n q t : ℕ} {τ₁ τ₂ : Fin t → Fin n}
    {α₁ α₂ : Fin t → Fin q} (h : tupleOverlapAgree τ₁ τ₂ α₁ α₂ = true) (v : Fin n) :
    mergedTupleLookup τ₁ τ₂ α₁ α₂ v = mergedTupleLookup τ₂ τ₁ α₂ α₁ v := by
  have hag : ∀ p r, τ₁ p = τ₂ r → α₁ p = α₂ r := by
    intro p r heq
    unfold tupleOverlapAgree at h
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at h
    have hp := h p r
    split_ifs at hp with hp'
    · exact beq_iff_eq.mp hp
    · exact absurd (beq_iff_eq.mpr heq) hp'
  unfold mergedTupleLookup
  cases hf1 : (List.finRange t).find? fun p => τ₁ p == v <;>
    cases hf2 : (List.finRange t).find? fun r => τ₂ r == v
  · rfl
  · rename_i r; rfl
  · rename_i p; rfl
  · rename_i p r
    have hp := beq_iff_eq.mp (find?_some_true (fun p => τ₁ p == v) _ hf1)
    have hr := beq_iff_eq.mp (find?_some_true (fun r => τ₂ r == v) _ hf2)
    simp only [Option.some.injEq]
    exact hag p r (hp.trans hr.symm)

/-- Whether every constraint of `I` whose variables all land in `τ₁ ∪ τ₂` is satisfied under the
merged assignment. -/
def mergedConsCheck {k n q t : ℕ} (I : DenseCSP k n q)
    (τ₁ τ₂ : Fin t → Fin n) (α₁ α₂ : Fin t → Fin q) : Bool :=
  let lk := mergedTupleLookup τ₁ τ₂ α₁ α₂
  I.cons.all fun c =>
    if _hall : (List.finRange k).all fun i => (lk (c.1 i)).isSome then
      c.2 fun i => (lk (c.1 i)).getD ⟨0, by have := I.hq; omega⟩
    else true

/-- Symmetric pair compatibility between tuple-label pairs `((τ₁, α₁), (τ₂, α₂))` relative to
`I : DenseCSP k n q`. -/
def tuplePairCompat {k n q t : ℕ} (I : DenseCSP k n q)
    (τ₁ τ₂ : Fin t → Fin n) (α₁ α₂ : Fin t → Fin q) : Bool :=
  tupleOverlapAgree τ₁ τ₂ α₁ α₂ && mergedConsCheck I τ₁ τ₂ α₁ α₂

/-- `tuplePairCompat` is symmetric in `((τ₁, α₁), (τ₂, α₂))`. -/
theorem tuplePairCompat_symm {k n q t : ℕ} (I : DenseCSP k n q)
    (τ₁ τ₂ : Fin t → Fin n) (α₁ α₂ : Fin t → Fin q) :
    tuplePairCompat I τ₁ τ₂ α₁ α₂ = tuplePairCompat I τ₂ τ₁ α₂ α₁ := by
  by_cases hov : tupleOverlapAgree τ₁ τ₂ α₁ α₂ = true
  · have hov' : tupleOverlapAgree τ₂ τ₁ α₂ α₁ = true := by
      rw [← tupleOverlapAgree_symm τ₁ τ₂ α₁ α₂]; exact hov
    simp only [tuplePairCompat, hov, hov', Bool.true_and, mergedConsCheck]
    have hlk : mergedTupleLookup τ₁ τ₂ α₁ α₂ = mergedTupleLookup τ₂ τ₁ α₂ α₁ := by
      funext v; exact mergedTupleLookup_symm hov v
    rw [hlk]
  · have hovf : tupleOverlapAgree τ₁ τ₂ α₁ α₂ = false := Bool.eq_false_iff.mpr hov
    have hovf' : tupleOverlapAgree τ₂ τ₁ α₂ α₁ = false := by
      rw [← tupleOverlapAgree_symm τ₁ τ₂ α₁ α₂]; exact hovf
    simp [tuplePairCompat, hovf, hovf']

private noncomputable def tupleGraphCompat {k n q t : ℕ} (I : DenseCSP k n q)
    (tuples : List (Fin t → Fin n)) :
    Fin tuples.length → Fin (Fintype.card (Fin t → Fin q)) →
      Fin tuples.length → Fin (Fintype.card (Fin t → Fin q)) → Bool :=
  let eqA := (Fintype.equivFin (Fin t → Fin q)).symm
  fun u₁ a₁ u₂ a₂ => tuplePairCompat I tuples[u₁.1] tuples[u₂.1] (eqA a₁) (eqA a₂)

private theorem tupleGraphCompat_symm {k n q t : ℕ} (I : DenseCSP k n q)
    (tuples : List (Fin t → Fin n)) :
    ∀ u₁ a₁ u₂ a₂,
      tupleGraphCompat I tuples u₁ a₁ u₂ a₂ = tupleGraphCompat I tuples u₂ a₂ u₁ a₁ := by
  intro u₁ a₁ u₂ a₂
  exact tuplePairCompat_symm I tuples[u₁.1] tuples[u₂.1] _ _

/-- **Manurangsi (`2017`) Tuple-Graph Reduction (`manurangsiTupleGraph`):**
Given `I : DenseCSP k n q` and a list `tuples` of `t`-variable sub-blocks, constructs the
label-extended graph on `tuples.length * Fintype.card (Fin t → Fin q)` vertices. -/
noncomputable def manurangsiTupleGraph {k n q t : ℕ} (I : DenseCSP k n q)
    (tuples : List (Fin t → Fin n)) :
    SimpleGraphSpec (tuples.length * Fintype.card (Fin t → Fin q)) :=
  manurangsiLabelGraph (tupleGraphCompat I tuples) (tupleGraphCompat_symm I tuples)

/-- **Exact Perfect Completeness of `manurangsiTupleGraph` (`manurangsiTupleGraph_complete`):**
Whenever `I.IsSatisfiable` and `2 ≤ tuples.length`, `manurangsiTupleGraph I tuples` contains a
clique of size `tuples.length` and achieves maximum density `dksMaxEdges = Nat.choose tuples.length 2`. -/
theorem manurangsiTupleGraph_complete {k n q t : ℕ} (I : DenseCSP k n q)
    (tuples : List (Fin t → Fin n)) (hsat : I.IsSatisfiable) (htu : 2 ≤ tuples.length) :
    HasClique (manurangsiTupleGraph I tuples) tuples.length ∧
      dksMaxEdges (manurangsiTupleGraph I tuples) tuples.length = Nat.choose tuples.length 2 := by
  obtain ⟨αg, hαg⟩ := hsat
  let eqA := Fintype.equivFin (Fin t → Fin q)
  have hcomp : ∀ u v : Fin tuples.length, u ≠ v →
      tupleGraphCompat I tuples u (eqA (fun p => αg (tuples[u.1] p)))
        v (eqA (fun r => αg (tuples[v.1] r))) = true := by
    intro u v _
    dsimp only [tupleGraphCompat, eqA]
    simp only [Equiv.symm_apply_apply, tuplePairCompat, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · unfold tupleOverlapAgree
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left]
      intro p r
      split_ifs with heq
      · simp only [beq_iff_eq] at heq ⊢
        rw [heq]
      · rfl
    · unfold mergedConsCheck
      rw [List.all_eq_true]
      intro c hc
      split_ifs with hall
      · have heval : (fun i : Fin k =>
            (mergedTupleLookup tuples[u.1] tuples[v.1] (fun p => αg (tuples[u.1] p))
              (fun r => αg (tuples[v.1] r)) (c.1 i)).getD ⟨0, by have := I.hq; omega⟩) =
            fun i => αg (c.1 i) := by
          funext i
          rw [List.all_eq_true] at hall
          have his := hall i (List.mem_finRange i)
          rcases Option.isSome_iff_exists.mp his with ⟨val, hval⟩
          have hveq := mergedTupleLookup_of_global αg (c.1 i) val hval
          rw [hval, Option.getD_some, hveq]
        rw [heval]
        exact hαg c hc
      · rfl
  have hres := manurangsiLabelGraph_complete (tupleGraphCompat I tuples)
    (tupleGraphCompat_symm I tuples) (fun u => eqA (fun p => αg (tuples[u.1] p))) hcomp
  exact ⟨hres.1, hres.2 htu⟩

/-- Concrete `decide` verification of a `2`-block `2`-label label-extended graph: selecting one
consistent label per block creates a `2`-clique (`dksMaxEdges = 1`), whereas conflicting pairs have
no edges. -/
theorem manurangsi_label_gadget_decide :
    let compat : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Bool := fun u₁ a₁ u₂ a₂ =>
      u₁ != u₂ && a₁ == a₂
    let G : SimpleGraphSpec 4 :=
      { adj := fun x y =>
          have hx : x.1 < 4 := x.isLt
          have hy : y.1 < 4 := y.isLt
          decide (x.1 / 2 ≠ y.1 / 2) &&
            compat ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
                   ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩
                   ⟨y.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
                   ⟨y.1 % 2, Nat.mod_lt _ (by decide)⟩
        symm := fun x y => by fin_cases x <;> fin_cases y <;> decide
        irrefl := fun x => by fin_cases x <;> decide }
    dksMaxEdges G 2 = 1 ∧ dksEdgeCount G {0, 2} = 1 ∧ dksEdgeCount G {0, 3} = 0 := by
  decide

end LabelTupleGraph

/-! ## Section 3: Manurangsi `'17` `ETH` (`n^{1 / (log log n)^c}`) & `GapETH` (`n^{o(1)}`) Lower Bounds -/

section ETHAndGapETHHardness

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH
open PNP.BirthdayRepetitionDenseCSPSoSGapCore
  (PromiseProblem SeparatesPromise gap3SATPromise GapETH gapETH_implies_eth)

/-- Promise problem for `ρ(N)`-approximating Densest `k`-Subgraph (`1 < ρ N`):
`Yes`: `G` contains a `k`-clique (`dksMaxEdges G k = Nat.choose k 2`);
`No`: every `k`-subgraph induces at most `Nat.choose k 2 / ρ N` edges. -/
def dksGapPromise (ρ : ℕ → ℝ) : PromiseProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N × ℕ
  param x := x.1
  size x := x.1 * x.1
  Yes x := 2 ≤ x.2.2 ∧ x.2.2 ≤ x.1 ∧ dksMaxEdges x.2.1 x.2.2 = Nat.choose x.2.2 2
  No x := 2 ≤ x.2.2 ∧ x.2.2 ≤ x.1 ∧ 1 < ρ x.1 ∧
    (dksMaxEdges x.2.1 x.2.2 : ℝ) ≤ (Nat.choose x.2.2 2 : ℝ) / ρ x.1
  disjoint x := by
    rintro ⟨⟨hk2, _, heq⟩, ⟨_, _, hρ, hle⟩⟩
    have hch_pos : (0 : ℝ) < (Nat.choose x.2.2 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hk2
    rw [heq] at hle
    have hdiv : (Nat.choose x.2.2 2 : ℝ) / ρ x.1 < (Nat.choose x.2.2 2 : ℝ) :=
      div_lt_self hch_pos hρ
    linarith

/-- Manurangsi (`2017`) `ETH` almost-polynomial approximation ratio `N^{1 / (log log (N + 16))^c}`
for fixed exponent `c ≥ 1`. -/
noncomputable def manurangsiETHRatio (c N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 / (Real.log (Real.log ((N : ℝ) + 16))) ^ c)

/-- Stronger `GapETH` subpolynomial approximation ratio `N^{1 / r}` (`r ≥ 1`). -/
noncomputable def manurangsiSubpolyRatio (r N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 / (r : ℝ))

/-- Positivity of the shifted double logarithm on `N : ℕ`: `1 < log (N + 16)` and
`0 < log (log (N + 16))` for all `N`. -/
theorem log_log_add_16_pos (N : ℕ) : 0 < Real.log (Real.log ((N : ℝ) + 16)) := by
  have hexp : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp (Real.exp 1) < Real.exp (11 / 4) := Real.exp_lt_exp.mpr hexp
  have hexp11 : Real.exp (11 / 4) ^ 4 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h16_pow : Real.exp (Real.exp 1) ^ 4 < (16 : ℝ) ^ 4 := by
    have hpow4 : Real.exp (Real.exp 1) ^ 4 < Real.exp (11 / 4) ^ 4 :=
      pow_lt_pow_left₀ he2 (Real.exp_pos _).le (by norm_num)
    have h11 : Real.exp 1 ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 11 < (16 : ℝ) ^ 4 := by norm_num
    linarith [hexp11]
  have h16 : Real.exp (Real.exp 1) < 16 :=
    lt_of_pow_lt_pow_left₀ 4 (by norm_num) h16_pow
  have hn16 : Real.exp (Real.exp 1) < (N : ℝ) + 16 := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hlog1 : Real.exp 1 < Real.log ((N : ℝ) + 16) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hn16
  have h1_lt_e : (1 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  exact Real.log_pos (lt_trans h1_lt_e hlog1)

/-- For every `c : ℕ` and `N ≥ 2`, `1 < manurangsiETHRatio c N`, so `dksGapPromise` has a genuine
strict approximation factor exceeding `1`. -/
theorem one_lt_manurangsiETHRatio {c N : ℕ} (hN : 2 ≤ N) :
    1 < manurangsiETHRatio c N := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hll : 0 < Real.log (Real.log ((N : ℝ) + 16)) := log_log_add_16_pos N
  have hexp : 0 < 1 / (Real.log (Real.log ((N : ℝ) + 16))) ^ c :=
    one_div_pos.mpr (pow_pos hll c)
  exact Real.one_lt_rpow hN1 hexp

/-- For every `r ≥ 1` and `N ≥ 2`, `1 < manurangsiSubpolyRatio r N`. -/
theorem one_lt_manurangsiSubpolyRatio {r N : ℕ} (hr : 1 ≤ r) (hN : 2 ≤ N) :
    1 < manurangsiSubpolyRatio r N := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hexp : 0 < 1 / (r : ℝ) := one_div_pos.mpr (by exact_mod_cast hr)
  exact Real.one_lt_rpow hN1 hexp

-- Monotonicity of `ExpBound` when tightening the inverse-exponent denominator (`b₁ ≤ b₂`).
private theorem expBound_mono_denom {A : ParamProblem} {b₁ b₂ : ℕ} (hb1 : 1 ≤ b₁)
    (hle : b₁ ≤ b₂) {T : A.Inst → ℕ} (h : ExpBound A 1 b₂ T) : ExpBound A 1 b₁ T := by
  obtain ⟨K, c, hKc⟩ := h
  refine ⟨K, c, fun x => ?_⟩
  rcases Nat.eq_zero_or_pos (T x) with h0 | hpos
  · rw [h0, zero_pow (by omega)]; exact Nat.zero_le _
  · exact (Nat.pow_le_pow_right hpos hle).trans (hKc x)

/-- **Manurangsi (`2017`) `ETH` Hardness of `DkS` (`manurangsi17_eth_dks_hardness`):**
Given a family of tuple-graph reductions from `3-SAT` to `dksGapPromise ρ` whose output count is
subexponential `2^{n / d}` and whose output graph sizes satisfy `N ^ (g d) ≤ B_d * 2 ^ n * poly(size)`
with unbounded exponent divisor `g d → ∞` (which Manurangsi '17 achieves up to ratio
`ρ(N) = N^{1 / (log log N)^c}` via PCPs and Birthday-type variable-tuple subsampling), under
`ETH M`, no polynomial-time algorithm `B` in `M` can separate `dksGapPromise ρ`. -/
theorem manurangsi17_eth_dks_hardness {M : TimeModel} (hETH : ETH M) (ρ : ℕ → ℝ)
    (R_red : ℕ → (kSAT 3).Inst → List (dksGapPromise ρ).Inst)
    (U_time : ℕ → (kSAT 3).Inst → ℕ)
    (g : ℕ → ℕ)
    (hComp : ∀ d, 1 ≤ d → M.Computes (R_red d) (U_time d))
    (hU_exp : ∀ d, 1 ≤ d → ExpBound (kSAT 3) 1 d (U_time d))
    (hYes : ∀ d, 1 ≤ d → ∀ x, (kSAT 3).Yes x → ∃ y ∈ R_red d x, (dksGapPromise ρ).Yes y)
    (hNo : ∀ d, 1 ≤ d → ∀ x, ¬ (kSAT 3).Yes x → ∀ y ∈ R_red d x, (dksGapPromise ρ).No y)
    (hLen : ∀ d, 1 ≤ d → ∃ K, ∀ x, (R_red d x).length ^ d ≤ K * 2 ^ (kSAT 3).param x)
    (hN_bound : ∀ d, 1 ≤ d → ∃ S e : ℕ, ∀ x, ∀ y ∈ R_red d x,
      (y.1 + 1) ^ (g d) ≤ S * 2 ^ (kSAT 3).param x * ((kSAT 3).size x + 1) ^ e)
    (hg_unbounded : ∀ T : ℕ, ∃ d, 1 ≤ d ∧ T ≤ d ∧ T ≤ g d)
    (B : ParamProblem) (hSep : SeparatesPromise (dksGapPromise ρ) B) :
    ¬ InP M B := by
  obtain ⟨hInst, _, hSize, hBYes, hBNo⟩ := hSep
  rcases B with ⟨BI, Bp, Bs, BY⟩
  dsimp only at hInst hSize hBYes hBNo
  subst hInst
  simp only [cast_eq] at hSize hBYes hBNo
  intro hInP
  obtain ⟨T_dks, K_d, c_d, hTd, hDec⟩ := hInP
  refine hETH ?_
  intro b hb
  obtain ⟨d, hd1, hbd, hbg⟩ := hg_unbounded (2 * b * max (2 * c_d) 1)
  have h2b_le_d : 2 * b ≤ d :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < max (2 * c_d) 1)) hbd
  have hU_2b : ExpBound (kSAT 3) 1 (2 * b) (U_time d) :=
    expBound_mono_denom (by omega) h2b_le_d (hU_exp d hd1)
  obtain ⟨K_L, hL_d⟩ := hLen d hd1
  have hL_2b : ∀ x, (R_red d x).length ^ (2 * b) ≤ K_L * 2 ^ (kSAT 3).param x := by
    intro x
    rcases Nat.eq_zero_or_pos (R_red d x).length with h0 | hpos
    · rw [h0, zero_pow (by omega)]; exact Nat.zero_le _
    · exact (Nat.pow_le_pow_right hpos h2b_le_d).trans (hL_d x)
  obtain ⟨S, e, hNd⟩ := hN_bound d hd1
  have hgd_ge : (2 * b) * (2 * c_d) ≤ g d :=
    le_trans (Nat.mul_le_mul_left _ (le_max_left _ _)) hbg
  have hV_bound : ∃ K₄ c₄ : ℕ, ∀ x, ∀ y ∈ R_red d x,
      T_dks y ^ (2 * b) ≤ K₄ * 2 ^ (kSAT 3).param x * ((kSAT 3).size x + 1) ^ c₄ := by
    refine ⟨K_d ^ (2 * b) * S, e, fun x y hy => ?_⟩
    have h1 : T_dks y ≤ K_d * (y.1 * y.1 + 1) ^ c_d := by
      have hsz_y : Bs y = y.1 * y.1 := (hSize y).symm
      rw [← hsz_y]
      exact hTd y
    have hpow2 : (y.1 * y.1 + 1) ^ (2 * b * c_d) ≤ (y.1 + 1) ^ (g d) := by
      have hy2 : y.1 * y.1 + 1 ≤ (y.1 + 1) ^ 2 := by nlinarith
      calc (y.1 * y.1 + 1) ^ (2 * b * c_d)
          ≤ ((y.1 + 1) ^ 2) ^ (2 * b * c_d) := Nat.pow_le_pow_left hy2 _
        _ = (y.1 + 1) ^ (2 * (2 * b * c_d)) := by rw [← pow_mul]
        _ ≤ (y.1 + 1) ^ (g d) := Nat.pow_le_pow_right (by omega) (by linarith)
    calc T_dks y ^ (2 * b)
        ≤ (K_d * (y.1 * y.1 + 1) ^ c_d) ^ (2 * b) := Nat.pow_le_pow_left h1 _
      _ = K_d ^ (2 * b) * (y.1 * y.1 + 1) ^ (2 * b * c_d) := by
          rw [mul_pow, ← pow_mul, mul_comm c_d (2 * b)]
      _ ≤ K_d ^ (2 * b) * (y.1 + 1) ^ (g d) := Nat.mul_le_mul_left _ hpow2
      _ ≤ K_d ^ (2 * b) * (S * 2 ^ (kSAT 3).param x * ((kSAT 3).size x + 1) ^ e) :=
          Nat.mul_le_mul_left _ (hNd x y hy)
      _ = (K_d ^ (2 * b) * S) * 2 ^ (kSAT 3).param x * ((kSAT 3).size x + 1) ^ e := by ring
  obtain ⟨K₄, c₄, hV⟩ := hV_bound
  have hYesIff : ∀ x, (kSAT 3).Yes x ↔ ∃ y ∈ R_red d x, BY y := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, hyYes⟩ := hYes d hd1 x hx
      exact ⟨y, hy, hBYes y hyYes⟩
    · rintro ⟨y, hy, hyB⟩
      by_contra hno
      exact hBNo y (hNo d hd1 x hno y hy) hyB
  exact ⟨_, expBound_oracle (A := kSAT 3)
    (B := { Inst := (dksGapPromise ρ).Inst, param := Bp, size := Bs, Yes := BY })
    (R_red d) (U_time d) T_dks hb hU_2b hL_2b hV,
    M.oracle (A := kSAT 3)
      (B := { Inst := (dksGapPromise ρ).Inst, param := Bp, size := Bs, Yes := BY })
      (hComp d hd1) hYesIff hDec⟩

/-- **Manurangsi (`2017`) `GapETH` Subpolynomial `n^{o(1)}` `DkS` Hardness
(`manurangsi17_gapeth_dks_hardness`):**
Under `GapETH M cGap`, a single Birthday variable-tuple subsampling reduction producing graphs
of subexponential size `N ≤ 2^{o(n)}` (without requiring a polylog PCP blowup) rules out any
polynomial-time `n^{o(1)}`-approximation (such as `manurangsiSubpolyRatio r`) for `DkS`, while
unconditionally implying `ETH M` via `gapETH_implies_eth`. -/
theorem manurangsi17_gapeth_dks_hardness {M : TimeModel} {cGap : ℚ}
    (hGap : GapETH M cGap) (ρ : ℕ → ℝ)
    (R_red : (kSAT 3).Inst → List (dksGapPromise ρ).Inst)
    (U_time : (kSAT 3).Inst → ℕ)
    (hComp : M.Computes R_red U_time)
    (hU_exp : ∀ d, 1 ≤ d → ExpBound (kSAT 3) 1 d U_time)
    (hYes : ∀ x, (gap3SATPromise cGap hGap.1).Yes x → ∃ y ∈ R_red x, (dksGapPromise ρ).Yes y)
    (hNo : ∀ x, (gap3SATPromise cGap hGap.1).No x → ∀ y ∈ R_red x, (dksGapPromise ρ).No y)
    (hLen : ∀ d, 1 ≤ d → ∃ K, ∀ x, (R_red x).length ^ d ≤ K * 2 ^ (kSAT 3).param x)
    (hN_bound : ∀ d, 1 ≤ d → ∃ S e : ℕ, ∀ x, ∀ y ∈ R_red x,
      (y.1 + 1) ^ d ≤ S * 2 ^ (kSAT 3).param x * ((kSAT 3).size x + 1) ^ e)
    (B : ParamProblem) (hSep : SeparatesPromise (dksGapPromise ρ) B) :
    ETH M ∧ ¬ InP M B := by
  refine ⟨gapETH_implies_eth hGap, ?_⟩
  obtain ⟨hc0, _, hnoGap⟩ := hGap
  obtain ⟨hInst, _, hSize, hBYes, hBNo⟩ := hSep
  rcases B with ⟨BI, Bp, Bs, BY⟩
  dsimp only at hInst hSize hBYes hBNo
  subst hInst
  simp only [cast_eq] at hSize hBYes hBNo
  intro hInP
  obtain ⟨T_dks, K_d, c_d, hTd, hDec⟩ := hInP
  let B_sat : ParamProblem :=
    { Inst := (kSAT 3).Inst
      param := (kSAT 3).param
      size := (kSAT 3).size
      Yes := fun x => ∃ y ∈ R_red x, BY y }
  have hSepSat : SeparatesPromise (gap3SATPromise cGap hc0) B_sat := by
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hyYes⟩ := hYes x hx
      exact ⟨y, hy, hBYes y hyYes⟩
    · intro x hx
      rintro ⟨y, hy, hyB⟩
      exact hBNo y (hNo x hx y hy) hyB
  refine hnoGap B_sat hSepSat ?_
  intro b hb
  have hd_pos : 1 ≤ 2 * b * max (2 * c_d) 1 := by
    have : 1 ≤ max (2 * c_d) 1 := le_max_right _ _
    nlinarith
  obtain ⟨S, e, hNd⟩ := hN_bound (2 * b * max (2 * c_d) 1) hd_pos
  obtain ⟨K_L, hL_2b⟩ := hLen (2 * b) (by omega)
  have hV_bound : ∃ K₄ c₄ : ℕ, ∀ x, ∀ y ∈ R_red x,
      T_dks y ^ (2 * b) ≤ K₄ * 2 ^ B_sat.param x * (B_sat.size x + 1) ^ c₄ := by
    refine ⟨K_d ^ (2 * b) * S, e, fun x y hy => ?_⟩
    have h1 : T_dks y ≤ K_d * (y.1 * y.1 + 1) ^ c_d := by
      have hsz_y : Bs y = y.1 * y.1 := (hSize y).symm
      rw [← hsz_y]
      exact hTd y
    have hgd : 2 * (2 * b * c_d) ≤ 2 * b * max (2 * c_d) 1 := by
      have hm : 2 * c_d ≤ max (2 * c_d) 1 := le_max_left _ _
      nlinarith
    have hpow2 : (y.1 * y.1 + 1) ^ (2 * b * c_d) ≤ (y.1 + 1) ^ (2 * b * max (2 * c_d) 1) := by
      have hy2 : y.1 * y.1 + 1 ≤ (y.1 + 1) ^ 2 := by nlinarith
      calc (y.1 * y.1 + 1) ^ (2 * b * c_d)
          ≤ ((y.1 + 1) ^ 2) ^ (2 * b * c_d) := Nat.pow_le_pow_left hy2 _
        _ = (y.1 + 1) ^ (2 * (2 * b * c_d)) := by rw [← pow_mul]
        _ ≤ (y.1 + 1) ^ (2 * b * max (2 * c_d) 1) := Nat.pow_le_pow_right (by omega) hgd
    calc T_dks y ^ (2 * b)
        ≤ (K_d * (y.1 * y.1 + 1) ^ c_d) ^ (2 * b) := Nat.pow_le_pow_left h1 _
      _ = K_d ^ (2 * b) * (y.1 * y.1 + 1) ^ (2 * b * c_d) := by
          rw [mul_pow, ← pow_mul, mul_comm c_d (2 * b)]
      _ ≤ K_d ^ (2 * b) * (y.1 + 1) ^ (2 * b * max (2 * c_d) 1) := Nat.mul_le_mul_left _ hpow2
      _ ≤ K_d ^ (2 * b) * (S * 2 ^ B_sat.param x * (B_sat.size x + 1) ^ e) :=
          Nat.mul_le_mul_left _ (hNd x y hy)
      _ = (K_d ^ (2 * b) * S) * 2 ^ B_sat.param x * (B_sat.size x + 1) ^ e := by ring
  obtain ⟨K₄, c₄, hV⟩ := hV_bound
  exact ⟨_, expBound_oracle (A := B_sat)
    (B := { Inst := (dksGapPromise ρ).Inst, param := Bp, size := Bs, Yes := BY })
    R_red U_time T_dks hb (hU_exp (2 * b) (by omega)) hL_2b hV,
    M.oracle (A := B_sat)
      (B := { Inst := (dksGapPromise ρ).Inst, param := Bp, size := Bs, Yes := BY })
      hComp (fun _ => Iff.rfl) hDec⟩

end ETHAndGapETHHardness

/-! ## Section 4: Contrast with `BH92` Ramsey Approximations & `BHKKMP` Planted Clique `SoS` -/

section ContrastsAndScopeGuard

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IPZSERFReductionsAndETHSETH (HasClique)
open PNP.BH92RamseySubgraphCore
open PNP.BH92CliqueRemovalApproxCore
open PNP.BH92IndSetApproximationTheorem
open PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.PigeonholeTreeResolution (TreeResProof)

/-- Convert a `SimpleGraphSpec N` to a `BHGraph N`. -/
def simpleGraphToBHGraph {N : ℕ} (G : SimpleGraphSpec N) : BHGraph N where
  adj := G.adj
  symm := G.symm
  irrefl := G.irrefl

/-- Convert a `BHGraph N` to a `SimpleGraphSpec N`. -/
def bhGraphToSimpleGraph {N : ℕ} (G : BHGraph N) : SimpleGraphSpec N where
  adj := G.adj
  symm := G.symm
  irrefl := G.irrefl

/-- **Exact `DkS`-to-`BHGraph.cliqueNumber` Bridge (`dksMaxEdges_eq_choose_iff_le_cliqueNumber`):**
For `2 ≤ k`, `dksMaxEdges G k = Nat.choose k 2` iff `k ≤ cliqueNumber (simpleGraphToBHGraph G)`. -/
theorem dksMaxEdges_eq_choose_iff_le_cliqueNumber {N k : ℕ} (G : SimpleGraphSpec N) (hk : 2 ≤ k) :
    dksMaxEdges G k = Nat.choose k 2 ↔ k ≤ cliqueNumber (simpleGraphToBHGraph G) := by
  rw [dksMaxEdges_eq_clique_iff G hk]
  constructor
  · rintro ⟨S, hSk, hS⟩
    rw [← hSk]
    exact card_le_cliqueNumber (G := simpleGraphToBHGraph G) hS
  · intro hkle
    obtain ⟨C, hCcard, hC⟩ := exists_clique_card_eq_cliqueNumber (simpleGraphToBHGraph G)
    obtain ⟨S, hsub, hSk⟩ := Finset.exists_subset_card_eq (hkle.trans_eq hCcard.symm)
    exact ⟨S, hSk, isClique_subset hsub hC⟩

/-- **Worst-Case `DkS` Hardness vs. Boppana–Halldórsson (`1992`) & Erdős (`1947`) Ramsey Bounds
(`dks_vs_bh92_ramsey_contrast`):**
Unites:
1. Boppana–Halldórsson's deterministic `O(n^3)`-query `cliqueApprox` (`ω(G) / |C| ≤ 80 n / (log₂ n)^2`)
   and `cliqueRemoval` (`α(G) / |I| ≤ 80 n / (log₂ n)^2`), which sit dramatically above the
   `n^{1/(log log n)^c}` / `n^{o(1)}` Densest `k`-Subgraph thresholds of Section 3;
2. Erdős's (`1947`) algorithmic Ramsey ceiling `ω(G), α(G) < 2 log₂ N` across `N = 2^m`-vertex
   graphs and exact sharpness on `C_5`;
3. Concrete separation `greedyMinDeg_fooled_by_clique_plus_sparse` showing Turán greedy trapped at
   size `2` while `cliqueRemoval` recovers `k = α(G)`. -/
theorem dks_vs_bh92_ramsey_contrast :
    (∀ {n : ℕ}, 2 ≤ n → ∀ G : BHGraph n,
      IsIndepSet G (cliqueRemoval G) ∧
      ((indepNumber G : ℝ) / ((cliqueRemoval G).card : ℝ)) ≤
        80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 ∧
      IsClique G (cliqueApprox G) ∧
      ((cliqueNumber G : ℝ) / ((cliqueApprox G).card : ℝ)) ≤
        80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
    (∀ {m : ℕ}, 2 ≤ m →
      let N := 2 ^ m
      ∃ G : BHGraph N,
        cliqueNumber G < 2 * m ∧ indepNumber G < 2 * m ∧
        ∀ C I : Finset (Fin N), IsClique G C → IsIndepSet G I →
          (max C.card I.card : ℝ) < 2 * Real.logb 2 (N : ℝ) ∧
          (C.card : ℝ) + (I.card : ℝ) < 4 * Real.logb 2 (N : ℝ)) ∧
    (cliqueNumber cycle5Graph + indepNumber cycle5Graph = 4 ∧
      (∀ {k : ℕ}, 2 ≤ k →
        indepNumber (greedyFoolGraph k) = k ∧
        (turanGreedyIndepSet (greedyFoolGraph k)).card = 2 ∧
        (cliqueRemoval (greedyFoolGraph k)).card = k)) := by
  refine ⟨fun hn G => ?_, fun hm => erdos_ramsey_algorithmic_ceiling hm,
    ⟨erdos_ramsey_upper_ceiling_c5.1, fun hk => greedyMinDeg_fooled_by_clique_plus_sparse hk⟩⟩
  have hi := bh92_clique_removal_indset_approx hn G
  have hc := bh92_clique_approx_via_complement hn G
  exact ⟨hi.1, hi.2.2.2.2.2, hc.1, hc.2.2.2.2⟩

/-- **Worst-Case `DkS` Hardness vs. Average-Case `BHKKMP` Planted Clique `SoS` Lower Bounds
(`dks_vs_bhkkmp_planted_clique_contrast`):**
Unites:
1. Conditional `SoS` degree `> DOf n` and exponential monomial-size lower bounds for
   `cliqueCNF G (kOf n)` under `BHKKMPPseudocalibrationStatement` (`bhkkmp_conditional_lower_bounds`),
   operating strictly below the spectral `√n` Planted Clique threshold (`bhkkmpCliqueSize_le_sqrt`);
2. Contrast with brute-force `TreeResProof` upper bound `≤ 2 (n + 1)^k` when `G` is `k`-clique-free
   (`clique_resolution_upper_bound`);
3. Equivalence `dksMaxEdges G k = Nat.choose k 2 ↔ HasClique G k` showing `DkS` embeds exact
   `k`-Clique detection (`HasClique`) as its completeness `= 1` density regime. -/
theorem dks_vs_bhkkmp_planted_clique_contrast :
    (∀ {good : ∀ n, SimpleGraphSpec n → Prop} {kOf DOf : ℕ → ℕ},
      BHKKMPPseudocalibrationStatement good kOf DOf →
      ∀ {n : ℕ} {G : SimpleGraphSpec n}, good n G →
      ∀ π : SoSProof (PNP.BISIndependentSetCNFCore.cliqueCNF G (kOf n)),
        DOf n < π.degree ∧
        (0 < kOf n * n → 4 ≤ DOf n →
          2 ^ (((DOf n - 2) / 4) ^ 2 / (2 * (kOf n * n + DOf n))) ≤ π.monomialSize)) ∧
    (∀ {n D c : ℝ}, 1 ≤ n → 0 ≤ c → bhkkmpCliqueSize n D c ≤ Real.sqrt n) ∧
    (∀ {n k : ℕ} (G : SimpleGraphSpec n), ¬ HasClique G k →
      ∃ t : TreeResProof (PNP.BISIndependentSetCNFCore.cliqueCNF G k), t.tree.size ≤ 2 * (n + 1) ^ k) ∧
    (∀ {N k : ℕ} (G : SimpleGraphSpec N), 2 ≤ k →
      (dksMaxEdges G k = Nat.choose k 2 ↔ HasClique G k)) :=
  ⟨fun hyp _ _ hG π => bhkkmp_conditional_lower_bounds hyp hG π,
    fun hn hc => bhkkmpCliqueSize_le_sqrt hn hc,
    fun G hno => clique_resolution_upper_bound G hno,
    fun G hk => dksMaxEdges_eq_clique_iff G hk⟩

/-- **Planted Clique / `DkS` `SoS` Scope Guard (`dks_planted_clique_sos_scope_guard`):**
Separates proof-system lower bounds (`SoS` pseudo-calibration) from worst-case `ETH` / `GapETH`
reductions: degree-`2` `cliqueDegreeTwoPseudo` forces `3 ≤ π.degree` on every `cliqueCNF G k`
(`n ≥ 2`), while on the `16`-vertex `4 × 4` rook graph naive `|I ∪ V(T)| ≤ 2` pseudocalibration
already fails PSD at `k = 3` (`rook_naive_not_psd`), whereas Feige–Krauthgamer moments remain PSD
up to the exact clique number `k = 4` (`rook_fk_psd`) and fail at `k = 5` (`rook_fk_not_psd`). -/
theorem dks_planted_clique_sos_scope_guard :
    (∀ (k : ℕ) {n : ℕ} (G : SimpleGraphSpec n), 2 ≤ n →
      ∀ π : SoSProof (PNP.BISIndependentSetCNFCore.cliqueCNF G k), 3 ≤ π.degree) ∧
    (∀ {p : ℚ}, 0 ≤ p → p ≤ 1 / 4 → ∀ (a : ℚ) (v : Fin 4 × Fin 4 → ℚ),
      0 ≤ fkForm p rookChi a v) ∧
    fkForm (5 / 16) rookChi 0 rookRect < 0 ∧
    (naiveForm (3 / 16) rookChi 0 rookRect < 0 ∧
      0 < fkForm (3 / 16) rookChi 0 rookRect ∧
      naiveForm (1 / 4) rookChi 1 0 < 0) :=
  ⟨fun k _ G hn π => clique_sos_degree_ge_three k G hn π,
    fun hp hp4 a v => rook_fk_psd hp hp4 a v,
    rook_fk_not_psd,
    rook_naive_not_psd⟩

end ContrastsAndScopeGuard

end PNP.Manurangsi17ETHDensestSubgraphCore
